//! This member as a relay source: its media's bytes (a file, or a
//! link's resolved tracks) served to the server's buffer over the
//! source channel (`ws://<host>/r/default/<token>/source`), a port
//! of Dart `RelaySource` (relay.dart:336-560) behind the `WsLink`
//! thread pattern (`sync/link.rs`).
//!
//! One dedicated thread owns the tungstenite socket: it dials,
//! sends `info` FIRST (the server closes with 4001 unless it
//! matches the swap's declared tracks — `relay_routes.dart`
//! `_channelInfo`), then reads server frames. Each `pull` runs on
//! its own worker thread, which reads the range from its
//! [`ByteSource`], frames it in [`RELAY_FRAME_BYTES`] binary
//! frames behind the adaptive [`RelayWindow`] (Dart's, relay.dart:
//! 198-267: in-flight budget from delivery rate × min RTT, fed by
//! the server's `ack`s), and ends with `end` — or `fail` with the
//! reason. A `cancel` marks the pull; workers check before every
//! frame and the socket thread drops queued frames of cancelled
//! pulls. Drops that are not the stop codes (4001/4002/4003)
//! reconnect after Dart's relay backoff ([`relay_backoff_ms`]) and
//! resend the identical `info`, so the server continues the same
//! buffer (relay_routes `_firstInfo`). The connected loop sends a
//! tungstenite Ping every [`PING_INTERVAL`] (Dart's
//! `ws.pingInterval`, relay.dart:420) and drops the channel when
//! no frame (Pong included) has arrived for [`SILENCE_SECS`] —
//! Dart's half-open detection is its missing pong
//! (relay.dart:418-420); the 15 s window is core's /sync silence
//! constant, belt-and-braces over the framework ping.
//!
//! Nothing here runs on the UI thread: `start`/`stop` are channel
//! sends, state comes back as [`SourceEvent`]s for the status line.
//! Piece and byte pulls share the same window. A mismatched pull is
//! ignored, as Dart's
//! `_onText` ignores one (relay.dart:473-475).

use std::collections::{HashMap, VecDeque};
use std::io::ErrorKind;
use std::net::{TcpStream, ToSocketAddrs};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, mpsc};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use rune::Waker;
use starsync_core::constants::{
    PING_INTERVAL_SECS, RELAY_FRAME_BYTES, RELAY_MAX_WINDOW_BYTES, RELAY_MIN_WINDOW_BYTES,
    SILENCE_SECS,
};
use starsync_core::relay::{
    DEFAULT_SID, SourceInfo, SourceTrackInfo, encode_binary_frame, is_relay_stop_code,
    parse_source_frame, source_frame_text,
};
use starsync_core::constants::CloseCodes;
use starsync_core::SourceFrame;
use tungstenite::client::IntoClientRequest;
use tungstenite::handshake::client::ClientHandshake;
use tungstenite::protocol::{CloseFrame, Message, WebSocket};

use super::source::ByteSource;

/// How often the source loop pings the server (`pingIntervalSecs`,
/// constants.dart:65; Dart sets it on the channel websocket,
/// relay.dart:420).
pub const PING_INTERVAL: Duration = Duration::from_secs(PING_INTERVAL_SECS as u64);

/// Inbound-silence window before the channel counts as half-open
/// and is closed for a redial: core's /sync silence constant
/// (`SILENCE_SECS`, constants.dart:71). Any frame — Pong included
/// — resets it; Dart's own detection is the missing pong to its
/// 5 s pings (relay.dart:418-420).
pub const SILENCE_WINDOW: Duration = Duration::from_secs(SILENCE_SECS as u64);

/// Dart `RelaySource`'s reconnect wait (relay.dart:362):
/// `min(8000, 500 * 2^min(attempt, 4))` ms, no jitter. `attempt`
/// is the loop counter reset to 0 on connect (relay.dart:422)
/// and post-incremented per failure (relay.dart:440), so the
/// waits run 500, 1000, 2000, 4000, 8000, 8000, …
pub fn relay_backoff_ms(attempt: i64) -> i64 {
    let shift = attempt.max(0).min(4) as u32;
    (500i64 << shift).min(8000)
}

#[derive(Clone)]
pub enum TrackSource {
    Bytes(Arc<dyn ByteSource>),
    Pieces(Arc<super::pieces::PieceReader>),
}

impl From<Arc<dyn ByteSource>> for TrackSource {
    fn from(source: Arc<dyn ByteSource>) -> Self {
        Self::Bytes(source)
    }
}

/// One track to serve: its kind (`""` for a single file held alone,
/// `video`/`audio` in a tracks media) and where its bytes live.
pub struct ServeTrack {
    pub kind: String,
    pub source: TrackSource,
}

/// Everything one serving run needs (the app builds it at claim
/// time from the swap's origin; this module never learns about
/// swaps, states or files beyond the specs).
pub struct ServeSpec {
    pub host: String,
    pub port: u16,
    pub token: String,
    pub name: String,
    pub duration: f64,
    pub tracks: Vec<ServeTrack>,
}

impl ServeSpec {
    /// The `info` this spec sends on every dial (sizes probed here,
    /// off the UI thread; Dart `RelaySource.start` relay.dart:384-404).
    /// `Err` is plain words for the Failed event.
    fn info(&self) -> Result<SourceInfo, String> {
        let mut tracks = Vec::with_capacity(self.tracks.len());
        for track in &self.tracks {
            tracks.push(match &track.source {
                TrackSource::Bytes(source) => SourceTrackInfo::new(&track.kind,
                    source.len().filter(|n| *n > 0)
                        .ok_or_else(|| "cannot read it here (its size is unknown)".to_owned())?),
                TrackSource::Pieces(source) => SourceTrackInfo {
                    kind: track.kind.clone(), size: 0, pieces: Some(source.pieces.list.clone()),
                },
            });
        }
        Ok(SourceInfo::tracks(tracks, &self.name, self.duration))
    }

    fn channel_url(&self) -> String {
        let host = if self.host.contains(':') && !self.host.starts_with('[') {
            format!("[{}]", self.host)
        } else {
            self.host.clone()
        };
        format!(
            "ws://{}:{}/r/{}/{}/source",
            host, self.port, DEFAULT_SID, self.token
        )
    }
}

/// What the source thread tells the app (in order).
#[derive(Debug, Clone, PartialEq)]
pub enum SourceEvent {
    /// Channel up, `info` sent (also after each reconnect).
    Serving,
    /// The media cannot be served (its size unknown, bad info):
    /// Dart's `RelayFailed` (`media_pipeline` announce path).
    Failed(String),
    /// The server ended this source for good (4001/4002/4003);
    /// `detail` is Dart's plain words for the code
    /// (relay.dart:428).
    Stopped { code: i64, detail: String },
}

enum SourceCmd {
    Start(ServeSpec),
    Stop,
}

enum Out {
    Text(String),
    Binary { id: u32, bytes: Vec<u8> },
}

/// Dart's per-connection in-flight budget (relay.dart:198-267):
/// 2 × (delivery rate × min RTT), clamped to
/// `RELAY_MIN_WINDOW_BYTES`..=`RELAY_MAX_WINDOW_BYTES`; the rate is
/// the max of the last 2 s of samples (BBR's max-filter), so a
/// pause or a burst of cancels does not collapse it. A cancelled
/// pull's unacked bytes are written off.
struct RelayWindow {
    state: Mutex<WindowState>,
    room: Condvar,
}

struct WindowState {
    window: u64,
    inflight: i64,
    min_rtt_us: u64,
    sent_total: u64,
    acked_total: u64,
    written_off: u64,
    start: Instant,
    send_times: VecDeque<(u64, u128)>,
    acks: VecDeque<(u128, u64)>,
    rates: VecDeque<(u128, f64)>,
}

impl RelayWindow {
    fn new() -> Self {
        Self {
            state: Mutex::new(WindowState {
                window: RELAY_MIN_WINDOW_BYTES as u64,
                inflight: 0,
                min_rtt_us: 1 << 40,
                sent_total: 0,
                acked_total: 0,
                written_off: 0,
                start: Instant::now(),
                send_times: VecDeque::new(),
                acks: VecDeque::new(),
                rates: VecDeque::new(),
            }),
            room: Condvar::new(),
        }
    }

    fn sent(&self, n: u64) {
        let mut st = self.state.lock().unwrap();
        st.sent_total += n;
        st.inflight += n as i64;
        let now = st.start.elapsed().as_micros();
        let total = st.sent_total;
        st.send_times.push_back((total, now));
    }

    fn acked(&self, n: u64) {
        let mut st = self.state.lock().unwrap();
        st.inflight -= n as i64;
        st.acked_total += n;
        let now = st.start.elapsed().as_micros();
        while let Some((cum, at)) = st.send_times.front().copied() {
            if cum <= st.acked_total + st.written_off {
                st.min_rtt_us = st.min_rtt_us.min(now.saturating_sub(at).min(u64::MAX as u128) as u64);
                st.send_times.pop_front();
            } else {
                break;
            }
        }
        let acked_total = st.acked_total;
        st.acks.push_back((now, acked_total));
        let horizon = (2 * st.min_rtt_us as u128).max(200_000);
        while st.acks.len() > 2 {
            match st.acks.front().copied() {
                Some((at, _)) if now.saturating_sub(at) > horizon => {
                    st.acks.pop_front();
                }
                _ => break,
            }
        }
        if st.acks.len() >= 2 && st.min_rtt_us < (1 << 40) {
            let (first_at, first_acked) = st.acks[0];
            let dt = now.saturating_sub(first_at) as f64 / 1e6;
            if dt > 0.02 {
                let rate = (st.acked_total - first_acked) as f64 / dt;
                st.rates.push_back((now, rate));
                while let Some((at, _)) = st.rates.front().copied() {
                    if now.saturating_sub(at) > 2_000_000 {
                        st.rates.pop_front();
                    } else {
                        break;
                    }
                }
                if let Some(max_rate) = st.rates.iter().map(|(_, r)| *r).fold(None, |acc: Option<f64>, r| {
                    Some(acc.map_or(r, |a: f64| a.max(r)))
                }) {
                    let want = 2.0 * max_rate * st.min_rtt_us as f64 / 1e6;
                    let lo = RELAY_MIN_WINDOW_BYTES as f64;
                    let hi = RELAY_MAX_WINDOW_BYTES as f64;
                    st.window = want.clamp(lo, hi) as u64;
                }
            }
        }
        drop(st);
        self.room.notify_all();
    }

    /// Bytes of a cancelled pull that will never be acked.
    fn write_off(&self, n: u64) {
        {
            let mut st = self.state.lock().unwrap();
            st.inflight -= n as i64;
            st.written_off += n;
        }
        self.room.notify_all();
    }

    /// Wait for in-flight room (`false` when [cancelled] lands).
    fn room(&self, cancelled: &AtomicBool) -> bool {
        let mut st = self.state.lock().unwrap();
        loop {
            if cancelled.load(Ordering::Acquire) {
                return false;
            }
            if st.inflight < st.window as i64 {
                return true;
            }
            let (guard, _) = self
                .room
                .wait_timeout(st, Duration::from_millis(5))
                .unwrap();
            st = guard;
        }
    }
}

/// One pull in flight (Dart `_Pull`, relay.dart:327-334).
struct PullState {
    cancelled: AtomicBool,
    finished: AtomicBool,
    sent: AtomicU64,
    acked: AtomicU64,
}

impl PullState {
    fn new() -> Self {
        Self {
            cancelled: AtomicBool::new(false),
            finished: AtomicBool::new(false),
            sent: AtomicU64::new(0),
            acked: AtomicU64::new(0),
        }
    }

    fn settled(&self) -> bool {
        self.cancelled.load(Ordering::Acquire)
            || (self.finished.load(Ordering::Acquire)
                && self.acked.load(Ordering::Acquire) >= self.sent.load(Ordering::Acquire))
    }
}

/// The app's handle on the source thread (mirrors `WsLink`).
pub struct RelaySourceHandle {
    cmd_tx: mpsc::Sender<SourceCmd>,
    event_rx: mpsc::Receiver<SourceEvent>,
    serving: bool,
    shutdown: Arc<AtomicBool>,
    join: Option<JoinHandle<()>>,
}

impl RelaySourceHandle {
    pub fn new(waker: Waker) -> Self {
        Self::new_inner(waker, PING_INTERVAL, SILENCE_WINDOW)
    }

    /// Shortened keepalive timings (tests: the silent-peer case in
    /// milliseconds instead of waiting out 5 s/15 s).
    fn new_inner(waker: Waker, ping_interval: Duration, silence: Duration) -> Self {
        let (cmd_tx, cmd_rx) = mpsc::channel::<SourceCmd>();
        let (event_tx, event_rx) = mpsc::channel::<SourceEvent>();
        let shutdown = Arc::new(AtomicBool::new(false));
        let thread_shutdown = Arc::clone(&shutdown);
        let join = std::thread::Builder::new()
            .name("starsync-relay-source".to_owned())
            .spawn(move || {
                source_thread(cmd_rx, event_tx, waker, thread_shutdown, ping_interval, silence)
            })
            .ok();
        Self {
            cmd_tx,
            event_rx,
            serving: false,
            shutdown,
            join,
        }
    }

    /// Serve [spec] (superseding anything serving now).
    pub fn start(&mut self, spec: ServeSpec) {
        self.serving = false;
        let _ = self.cmd_tx.send(SourceCmd::Start(spec));
    }

    /// Stop serving now (the thread survives for a later `start`).
    pub fn stop(&mut self) {
        self.serving = false;
        let _ = self.cmd_tx.send(SourceCmd::Stop);
    }

    /// Whether the channel is up and serving (per the events seen).
    pub fn is_serving(&self) -> bool {
        self.serving
    }

    /// Drain queued source events (non-blocking).
    pub fn poll_events(&mut self) -> Vec<SourceEvent> {
        let mut out = Vec::new();
        while let Ok(event) = self.event_rx.try_recv() {
            out.push(event);
        }
        for event in &out {
            match event {
                SourceEvent::Serving => self.serving = true,
                SourceEvent::Failed(_) | SourceEvent::Stopped { .. } => self.serving = false,
            }
        }
        out
    }
}

impl Drop for RelaySourceHandle {
    fn drop(&mut self) {
        self.shutdown.store(true, Ordering::Release);
        if let Some(join) = self.join.take() {
            let _ = join.join();
        }
    }
}

type Socket = WebSocket<TcpStream>;

struct Active {
    spec: ServeSpec,
    info_text: String,
    /// Bytes framed to the server (Dart `bytesSent`).
    bytes_sent: Arc<AtomicU64>,
    attempt: i64,
}

fn emit(tx: &mpsc::Sender<SourceEvent>, waker: &Waker, event: SourceEvent) {
    if tx.send(event).is_ok() {
        waker();
    }
}

fn stop_detail(code: i64) -> String {
    // Dart's log words (relay.dart:428), as a status note.
    match code {
        c if c == CloseCodes::RELAY_NOT_SOURCE => {
            "not the source any more — stopped passing it on".to_owned()
        }
        c if c == CloseCodes::RELAY_OTHER_MEDIA => {
            "another media than the relay's — stopped passing it on".to_owned()
        }
        _ => "replaced by a newer channel — stopped passing it on".to_owned(),
    }
}

fn cancel_pull(pull: &PullState, window: &RelayWindow) {
    if pull.cancelled.swap(true, Ordering::AcqRel) {
        return;
    }
    let unacked = pull
        .sent
        .load(Ordering::Acquire)
        .saturating_sub(pull.acked.load(Ordering::Acquire));
    window.write_off(unacked);
    pull.acked.store(pull.sent.load(Ordering::Acquire), Ordering::Release);
}

fn source_thread(
    cmd_rx: mpsc::Receiver<SourceCmd>,
    event_tx: mpsc::Sender<SourceEvent>,
    waker: Waker,
    shutdown: Arc<AtomicBool>,
    ping_interval: Duration,
    silence_window: Duration,
) {
    let (out_tx, out_rx) = mpsc::channel::<Out>();
    let window = Arc::new(RelayWindow::new());
    let mut pulls: HashMap<u32, Arc<PullState>> = HashMap::new();
    let mut active: Option<Active> = None;
    let mut socket: Option<Socket> = None;
    let mut reconnect_at: Option<Instant> = None;
    // Keepalive (connected branch only): last inbound frame and
    // the next outbound Ping instant.
    let mut last_rx: Option<Instant> = None;
    let mut next_ping: Option<Instant> = None;

    // Returns true when the thread should exit (shutdown / channel gone).
    macro_rules! take_cmd {
        () => {
            match cmd_rx.try_recv() {
                Ok(SourceCmd::Start(spec)) => {
                    cancel_all(&mut pulls, &window);
                    if let Some(sock) = socket.as_mut() {
                        let _ = sock.close(None);
                    }
                    socket = None;
                    reconnect_at = None;
                    match spec.info() {
                        Ok(info) => {
                            match info.to_json_text() {
                                Ok(info_text) => {
                                    active = Some(Active {
                                        spec,
                                        info_text,
                                        bytes_sent: Arc::new(AtomicU64::new(0)),
                                        attempt: 0,
                                    });
                                }
                                Err(e) => emit(&event_tx, &waker, SourceEvent::Failed(e)),
                            }
                        }
                        Err(e) => {
                            eprintln!("starsync: relay source cannot open its media: {e}");
                            active = None;
                            emit(&event_tx, &waker, SourceEvent::Failed(e));
                        }
                    }
                }
                Ok(SourceCmd::Stop) => {
                    cancel_all(&mut pulls, &window);
                    if let Some(sock) = socket.as_mut() {
                        let _ = sock.close(None);
                    }
                    socket = None;
                    active = None;
                    reconnect_at = None;
                }
                Err(mpsc::TryRecvError::Empty) => {}
                Err(mpsc::TryRecvError::Disconnected) => {
                    return;
                }
            }
        };
    }

    while !shutdown.load(Ordering::Acquire) {
        take_cmd!();

        if active.is_none() {
            // Idle: wait for a Start (or shutdown).
            match cmd_rx.recv_timeout(Duration::from_millis(100)) {
                Ok(SourceCmd::Start(spec)) => {
                    // Handled by requeueing through the channel would
                    // lose ordering with Stop; handle it here alike.
                    cancel_all(&mut pulls, &window);
                    match spec.info() {
                        Ok(info) => match info.to_json_text() {
                            Ok(info_text) => {
                                active = Some(Active {
                                    spec,
                                    info_text,
                                    bytes_sent: Arc::new(AtomicU64::new(0)),
                                    attempt: 0,
                                });
                            }
                            Err(e) => emit(&event_tx, &waker, SourceEvent::Failed(e)),
                        },
                        Err(e) => emit(&event_tx, &waker, SourceEvent::Failed(e)),
                    }
                }
                Ok(SourceCmd::Stop) => {
                    cancel_all(&mut pulls, &window);
                    active = None;
                    socket = None;
                }
                Err(mpsc::RecvTimeoutError::Timeout) => {}
                Err(mpsc::RecvTimeoutError::Disconnected) => break,
            }
            continue;
        }

        if socket.is_none() {
            // Backing off before a (re)dial?
            if let Some(at) = reconnect_at {
                let now = Instant::now();
                if now < at {
                    // Poll commands during the wait so Stop is prompt.
                    match cmd_rx.recv_timeout((at - now).min(Duration::from_millis(100))) {
                        Ok(cmd) => {
                            match cmd {
                                SourceCmd::Stop => {
                                    active = None;
                                    reconnect_at = None;
                                }
                                start @ SourceCmd::Start(_) => {
                                    // Restart now: run the same setup.
                                    if let SourceCmd::Start(spec) = start {
                                        cancel_all(&mut pulls, &window);
                                        match spec.info() {
                                            Ok(info) => match info.to_json_text() {
                                                Ok(info_text) => {
                                                    active = Some(Active {
                                                        spec,
                                                        info_text,
                                                        bytes_sent: Arc::new(AtomicU64::new(0)),
                                                        attempt: 0,
                                                    });
                                                    reconnect_at = None;
                                                }
                                                Err(e) => {
                                                    active = None;
                                                    emit(&event_tx, &waker, SourceEvent::Failed(e));
                                                }
                                            },
                                            Err(e) => {
                                                active = None;
                                                emit(&event_tx, &waker, SourceEvent::Failed(e));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        Err(mpsc::RecvTimeoutError::Timeout) => {}
                        Err(mpsc::RecvTimeoutError::Disconnected) => break,
                    }
                    continue;
                }
                reconnect_at = None;
            }
            // Dial (handshake by hand, like WsLink: our own stream
            // with a short read timeout for the command loop), then
            // info FIRST (relay.dart:423).
            let act = active.as_mut().expect("checked above");
            let url = act.spec.channel_url();
            match dial(&url) {
                Ok(mut sock) => {
                    let info = act.info_text.clone();
                    match sock.write(Message::Text(info.into())).and_then(|_| sock.flush()) {
                        Ok(()) => {
                            let act = active.as_mut().expect("checked above");
                            if act.attempt > 0 {
                                eprintln!(
                                    "starsync: relay channel up again (after {} retries)",
                                    act.attempt
                                );
                            }
                            act.attempt = 0;
                            socket = Some(sock);
                            let now = Instant::now();
                            last_rx = Some(now);
                            next_ping = Some(now + ping_interval);
                            emit(&event_tx, &waker, SourceEvent::Serving);
                        }
                        Err(e) => {
                            eprintln!("starsync: relay channel info failed: {e}");
                            schedule_reconnect(active.as_mut(), &mut reconnect_at);
                        }
                    }
                }
                Err(detail) => {
                    let attempt = active.as_ref().expect("checked above").attempt;
                    if attempt < 3 {
                        eprintln!("starsync: relay channel connection failed: {detail}");
                    }
                    schedule_reconnect(active.as_mut(), &mut reconnect_at);
                }
            }
            continue;
        }

        // Connected: drain outbound frames first, dropping queued
        // binary frames of pulls cancelled meanwhile…
        let mut dropped = false;
        while let Ok(out) = out_rx.try_recv() {
            let sock = socket.as_mut().expect("checked above");
            let result = match &out {
                Out::Text(text) => sock.write(Message::Text(text.clone().into())),
                Out::Binary { id, bytes } => {
                    let cancelled = pulls
                        .get(id)
                        .is_some_and(|p| p.cancelled.load(Ordering::Acquire));
                    if cancelled {
                        Ok(())
                    } else {
                        sock.write(Message::Binary(bytes.clone().into()))
                    }
                }
            };
            match result.and_then(|_| socket.as_mut().expect("checked").flush()) {
                Ok(()) => {}
                Err(e) => {
                    eprintln!("starsync: relay channel send failed: {e}");
                    dropped = true;
                    break;
                }
            }
        }
        if dropped {
            drop_socket(&mut socket, &mut pulls, &window, &mut active, &mut reconnect_at);
            continue;
        }

        // …commands, then one read (≤50 ms on the TCP timeout).
        take_cmd!();
        if active.is_none() || socket.is_none() {
            continue;
        }
        // Keepalive (relay.dart:418-420): a peer that has sent
        // nothing — no frame, no Pong — for the silence window is
        // half-open: close and redial instead of waiting forever.
        let now = Instant::now();
        if last_rx.is_some_and(|t| now.duration_since(t) > silence_window) {
            eprintln!(
                "starsync: relay channel silent for {:?}; reconnecting",
                now.duration_since(last_rx.expect("checked above"))
            );
            drop_socket(&mut socket, &mut pulls, &window, &mut active, &mut reconnect_at);
            continue;
        }
        if next_ping.is_some_and(|t| now >= t) {
            let sock = socket.as_mut().expect("checked above");
            match sock
                .write(Message::Ping(Vec::new().into()))
                .and_then(|_| sock.flush())
            {
                Ok(()) => next_ping = Some(now + ping_interval),
                Err(e) => {
                    eprintln!("starsync: relay channel ping failed: {e}; reconnecting");
                    drop_socket(&mut socket, &mut pulls, &window, &mut active, &mut reconnect_at);
                    continue;
                }
            }
        }
        let outcome = socket.as_mut().expect("checked above").read();
        if matches!(outcome, Ok(_)) {
            last_rx = Some(Instant::now());
        }
        match outcome {
            Ok(Message::Text(text)) => {
                handle_text(
                    &text,
                    &active,
                    &mut pulls,
                    &window,
                    &out_tx,
                );
            }
            Ok(Message::Ping(payload)) => {
                let _ = socket
                    .as_mut()
                    .expect("checked")
                    .write(Message::Pong(payload));
            }
            Ok(Message::Pong(_)) | Ok(Message::Binary(_)) | Ok(Message::Frame(_)) => {}
            Ok(Message::Close(frame)) => {
                let code = frame.as_ref().map(|f| i64::from(u16::from(f.code)));
                if let Some(code) = code.filter(|c| is_relay_stop_code(*c)) {
                    let sent = active
                        .as_ref()
                        .map(|a| a.bytes_sent.load(Ordering::Relaxed))
                        .unwrap_or(0);
                    eprintln!(
                        "starsync: relay channel: {}, stopping (sent {sent} bytes)",
                        stop_detail(code)
                    );
                    cancel_all(&mut pulls, &window);
                    socket = None;
                    active = None;
                    reconnect_at = None;
                    emit(
                        &event_tx,
                        &waker,
                        SourceEvent::Stopped {
                            code,
                            detail: stop_detail(code),
                        },
                    );
                } else {
                    eprintln!(
                        "starsync: relay channel down (code {}); reconnecting",
                        code.map_or_else(|| "-".to_owned(), |c| c.to_string())
                    );
                    drop_socket(&mut socket, &mut pulls, &window, &mut active, &mut reconnect_at);
                }
            }
            Err(tungstenite::Error::Io(e))
                if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut) => {}
            Err(tungstenite::Error::ConnectionClosed) => {
                drop_socket(&mut socket, &mut pulls, &window, &mut active, &mut reconnect_at);
            }
            Err(e) => {
                eprintln!("starsync: relay channel read failed: {e}; reconnecting");
                drop_socket(&mut socket, &mut pulls, &window, &mut active, &mut reconnect_at);
            }
        }
        pulls.retain(|_, p| !p.settled());
    }
}

fn cancel_all(pulls: &mut HashMap<u32, Arc<PullState>>, window: &RelayWindow) {
    let all: Vec<Arc<PullState>> = pulls.values().cloned().collect();
    pulls.clear();
    for pull in &all {
        cancel_pull(pull, window);
    }
}

fn schedule_reconnect(active: Option<&mut Active>, reconnect_at: &mut Option<Instant>) {
    if let Some(act) = active {
        // Dart: `backoff(attempt++)` (relay.dart:440) — wait on the
        // current attempt, then count the failure.
        let wait = relay_backoff_ms(act.attempt).max(0) as u64;
        act.attempt += 1;
        *reconnect_at = Some(Instant::now() + Duration::from_millis(wait));
    }
}

fn drop_socket(
    socket: &mut Option<Socket>,
    pulls: &mut HashMap<u32, Arc<PullState>>,
    window: &RelayWindow,
    active: &mut Option<Active>,
    reconnect_at: &mut Option<Instant>,
) {
    if let Some(mut sock) = socket.take() {
        let _ = sock.close(None);
    }
    cancel_all(pulls, window);
    schedule_reconnect(active.as_mut(), reconnect_at);
}

/// A server text frame: pull / ack / cancel (Dart `_onText`,
/// relay.dart:458-495).
fn handle_text(
    text: &str,
    active: &Option<Active>,
    pulls: &mut HashMap<u32, Arc<PullState>>,
    window: &Arc<RelayWindow>,
    out_tx: &mpsc::Sender<Out>,
) {
    let Some(act) = active.as_ref() else { return };
    let Some(frame) = parse_source_frame(text) else { return };
    let id = match &frame {
        SourceFrame::Pull { id, .. } => *id,
        SourceFrame::Ack { id, .. } => *id,
        SourceFrame::Cancel { id } => *id,
        _ => return,
    };
    match frame {
        SourceFrame::Pull {
            track,
            start,
            end,
            piece,
            ..
        } => {
            let Some(serve_track) = act.spec.tracks.get(track) else {
                return;
            };
            let mut end = end;
            if piece.is_some() != matches!(serve_track.source, TrackSource::Pieces(_)) {
                return;
            }
            if let TrackSource::Bytes(source) = &serve_track.source && let Some(len) = source.len() {
                if len == 0 || start >= len {
                    let _ = out_tx.send(Out::Text(
                        source_frame_text(&SourceFrame::Fail {
                            id,
                            reason: "range past the end".to_owned(),
                        })
                        .unwrap_or_default(),
                    ));
                    return;
                }
                end = end.min(len - 1);
            }
            if let Some(old) = pulls.remove(&id) {
                cancel_pull(&old, window);
            }
            let pull = Arc::new(PullState::new());
            pulls.insert(id, Arc::clone(&pull));
            let source = serve_track.source.clone();
            let worker_window = Arc::clone(window);
            let worker_out = out_tx.clone();
            let bytes_sent = Arc::clone(&act.bytes_sent);
            let spawned = std::thread::Builder::new()
                .name("starsync-relay-pull".to_owned())
                .spawn(move || serve_pull(source, pull, id, start, end, piece, worker_out, worker_window, bytes_sent));
            if spawned.is_err() {
                let _ = out_tx.send(Out::Text(
                    source_frame_text(&SourceFrame::Fail {
                        id,
                        reason: "cannot start the pull".to_owned(),
                    })
                    .unwrap_or_default(),
                ));
            }
        }
        SourceFrame::Ack { n, .. } => {
            let Some(pull) = pulls.get(&id) else { return };
            if pull.cancelled.load(Ordering::Acquire) {
                return;
            }
            pull.acked.fetch_add(n, Ordering::AcqRel);
            window.acked(n);
        }
        SourceFrame::Cancel { .. } => {
            if let Some(pull) = pulls.remove(&id) {
                cancel_pull(&pull, window);
            }
        }
        _ => {}
    }
}

/// One pull's worker: read the range, frame what fits the window,
/// then `end` (or `fail` with the reason) unless cancelled.
#[allow(clippy::too_many_arguments)]
fn serve_pull(
    source: TrackSource,
    pull: Arc<PullState>,
    id: u32,
    start: u64,
    end: u64,
    piece: Option<i64>,
    out_tx: mpsc::Sender<Out>,
    window: Arc<RelayWindow>,
    bytes_sent: Arc<AtomicU64>,
) {
    use std::io::{Cursor, Read};
    let result = (|| -> Result<(), String> {
        let (mut reader, mut remaining): (Box<dyn Read>, Option<u64>) = match source {
            TrackSource::Bytes(src) => (Box::new(Cursor::new(src.read_range(start, end)?)), None),
            TrackSource::Pieces(src) => src.open(piece.ok_or("missing piece")? as usize)?,
        };
        let mut buffer = vec![0; RELAY_FRAME_BYTES as usize];
        while !pull.cancelled.load(Ordering::Acquire) && remaining != Some(0) {
            let limit = remaining.unwrap_or(u64::MAX).min(buffer.len() as u64) as usize;
            let n = reader
                .read(&mut buffer[..limit])
                .map_err(|_| "media read failed")?;
            if n == 0 {
                if remaining.is_some() {
                    return Err("incomplete piece range".into());
                }
                break;
            }
            if let Some(left) = remaining.as_mut() {
                *left -= n as u64;
            }
            let chunk = &buffer[..n];

            if !window.room(&pull.cancelled) {
                break;
            }
            if pull.cancelled.load(Ordering::Acquire) {
                break;
            }

            let frame = encode_binary_frame(id, chunk);
            if out_tx.send(Out::Binary { id, bytes: frame }).is_err() {
                pull.cancelled.store(true, Ordering::Release);
                break;
            }
            pull.sent.fetch_add(chunk.len() as u64, Ordering::AcqRel);
            bytes_sent.fetch_add(chunk.len() as u64, Ordering::Relaxed);
            window.sent(chunk.len() as u64);
        }
        Ok(())
    })();
    match result {
        Ok(()) => {
            if !pull.cancelled.load(Ordering::Acquire) {
                let _ = out_tx.send(Out::Text(
                    source_frame_text(&SourceFrame::End { id }).unwrap_or_default(),
                ));
            }
        }
        Err(e) => {
            if !pull.cancelled.load(Ordering::Acquire) {
                eprintln!("starsync: relay read {id} failed: {e}");
                let _ = out_tx.send(Out::Text(
                    source_frame_text(&SourceFrame::Fail { id, reason: e }).unwrap_or_default(),
                ));
            }
        }
    }
    pull.finished.store(true, Ordering::Release);
}

/// Our own TCP stream (50 ms read timeout for the command loop),
/// handshake by hand — `WsLink`'s dial, minus the health gate and
/// hello (the source channel's first frame is `info`).
fn dial(url: &str) -> Result<Socket, String> {
    let request = url
        .into_client_request()
        .map_err(|e| format!("bad address: {e}"))?;
    let parsed = parse_ws_authority(url).ok_or_else(|| format!("bad address: {url}"))?;
    let addrs: Vec<std::net::SocketAddr> = (parsed.as_str(), request_port(url))
        .to_socket_addrs()
        .map_err(|e| format!("connect failed: {e}"))?
        .collect();
    let addr = addrs
        .first()
        .ok_or_else(|| "connect failed: no address".to_owned())?;
    let tcp = TcpStream::connect_timeout(addr, Duration::from_secs(10))
        .map_err(|e| format!("connect failed: {e}"))?;
    let _ = tcp.set_read_timeout(Some(Duration::from_millis(50)));
    let _ = tcp.set_write_timeout(Some(Duration::from_secs(5)));
    let mid = ClientHandshake::<TcpStream>::start(tcp, request, None)
        .map_err(|e| format!("connect failed: {e}"))?;
    match mid.handshake() {
        Ok((sock, _response)) => Ok(sock),
        Err(e) => Err(format!("connect failed: {e}")),
    }
}

/// `host` (unbracketed) of a `ws://host:port/...` URL.
fn parse_ws_authority(url: &str) -> Option<String> {
    let rest = url.split_once("://")?.1;
    let authority = rest.rsplit('@').next().unwrap_or(rest);
    let authority = authority.split('/').next().unwrap_or(authority);
    if let Some(v6) = authority.strip_prefix('[') {
        return v6.split(']').next().map(str::to_owned);
    }
    Some(
        authority
            .rsplit_once(':')
            .map(|(h, _)| h.to_owned())
            .unwrap_or_else(|| authority.to_owned()),
    )
}

fn request_port(url: &str) -> u16 {
    let rest = url.split_once("://").map(|(_, r)| r).unwrap_or(url);
    let authority = rest.rsplit('@').next().unwrap_or(rest);
    let authority = authority.split('/').next().unwrap_or(authority);
    if let Some(v6) = authority.strip_prefix('[') {
        if let Some(after) = v6.split(']').nth(1) {
            return after.strip_prefix(':').and_then(|p| p.parse().ok()).unwrap_or(80);
        }
        return 80;
    }
    authority
        .rsplit_once(':')
        .and_then(|(_, p)| p.parse().ok())
        .unwrap_or(80)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::net::TcpListener;
    use std::sync::atomic::AtomicUsize;

    fn waker() -> Waker {
        Arc::new(|| {}) as Waker
    }

    fn temp_bytes(name: &str, len: usize) -> (std::path::PathBuf, Vec<u8>) {
        let bytes: Vec<u8> = (0..len).map(|i| (i % 251) as u8).collect();
        let path = std::env::temp_dir().join(format!("starsync-relay-{name}-{}", std::process::id()));
        std::fs::write(&path, &bytes).unwrap();
        (path, bytes)
    }

    fn file_spec(port: u16, path: &std::path::Path, name: &str) -> ServeSpec {
        ServeSpec {
            host: "127.0.0.1".to_owned(),
            port,
            token: "tok1".to_owned(),
            name: name.to_owned(),
            duration: 0.0,
            tracks: vec![ServeTrack {
                kind: String::new(),
                source: TrackSource::Bytes(Arc::new(super::super::source::LocalFileSource::new(path))),
            }],
        }
    }

    /// A fake relay server: accepts source channels and hands each
    /// accepted socket to the test over a channel.
    struct FakeRelay {
        port: u16,
        conns: mpsc::Receiver<WebSocket<TcpStream>>,
        count: Arc<AtomicUsize>,
    }

    fn fake_relay() -> FakeRelay {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let (tx, rx) = mpsc::channel();
        let count = Arc::new(AtomicUsize::new(0));
        let thread_count = Arc::clone(&count);
        std::thread::spawn(move || {
            for stream in listener.incoming() {
                let Ok(stream) = stream else { break };
                thread_count.fetch_add(1, Ordering::SeqCst);
                let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
                match tungstenite::accept(stream) {
                    Ok(mut ws) => {
                        let _ = ws.get_mut().set_read_timeout(Some(Duration::from_millis(100)));
                        if tx.send(ws).is_err() {
                            break;
                        }
                    }
                    Err(_) => break,
                }
            }
        });
        FakeRelay {
            port,
            conns: rx,
            count,
        }
    }

    type ServerSocket = WebSocket<TcpStream>;

    fn send_text<S: AsRef<str>>(ws: &mut ServerSocket, text: S) {
        ws.write(Message::Text(text.as_ref().to_owned().into())).unwrap();
        ws.flush().unwrap();
    }

    fn next_conn(relay: &FakeRelay) -> ServerSocket {
        relay
            .conns
            .recv_timeout(Duration::from_secs(10))
            .expect("the source dialled the fake relay")
    }

    fn read_text(ws: &mut ServerSocket, what: &str) -> String {
        let deadline = Instant::now() + Duration::from_secs(10);
        loop {
            match ws.read() {
                Ok(Message::Text(text)) => return text.to_string(),
                Ok(Message::Ping(payload)) => {
                    let _ = ws.write(Message::Pong(payload));
                }
                Ok(Message::Pong(_)) | Ok(Message::Binary(_)) | Ok(Message::Frame(_)) => {}
                Ok(Message::Close(_)) => panic!("{what}: channel closed by the source"),
                Err(tungstenite::Error::Io(e))
                    if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut) =>
                {
                    assert!(Instant::now() < deadline, "{what}: timed out waiting");
                    std::thread::sleep(Duration::from_millis(5));
                }
                Err(e) => panic!("{what}: read failed: {e}"),
            }
        }
    }

    fn read_frame(ws: &mut ServerSocket, what: &str) -> Option<(u32, Vec<u8>, String)> {
        // (id, payload, _) for binary; ("", _, text) for text frames.
        let deadline = Instant::now() + Duration::from_secs(10);
        loop {
            match ws.read() {
                Ok(Message::Binary(bytes)) => {
                    let (id, payload) =
                        starsync_core::decode_binary_frame(&bytes).expect("binary frame");
                    return Some((id, payload.to_vec(), String::new()));
                }
                Ok(Message::Text(text)) => return Some((0, Vec::new(), text.to_string())),
                Ok(Message::Ping(payload)) => {
                    let _ = ws.write(Message::Pong(payload));
                }
                Ok(Message::Pong(_)) | Ok(Message::Frame(_)) => {}
                Ok(Message::Close(_)) => panic!("{what}: channel closed by the source"),
                Err(tungstenite::Error::Io(e))
                    if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut) =>
                {
                    assert!(Instant::now() < deadline, "{what}: timed out waiting");
                    std::thread::sleep(Duration::from_millis(5));
                }
                Err(e) => panic!("{what}: read failed: {e}"),
            }
        }
    }

    fn wait_serving(handle: &mut RelaySourceHandle) {
        let deadline = Instant::now() + Duration::from_secs(10);
        loop {
            let events = handle.poll_events();
            if events.iter().any(|e| matches!(e, SourceEvent::Serving)) {
                return;
            }
            assert!(Instant::now() < deadline, "serving never came up");
            std::thread::sleep(Duration::from_millis(10));
        }
    }

    #[test]
    fn pull_serves_file_slice_in_order_then_end() {
        let (path, bytes) = temp_bytes("pull", 200_000);
        let relay = fake_relay();
        let mut handle = RelaySourceHandle::new(waker());
        handle.start(file_spec(relay.port, &path, "clip.mp4"));
        wait_serving(&mut handle);

        let mut ws = next_conn(&relay);
        let info_text = read_text(&mut ws, "info");
        assert_eq!(
            serde_json::from_str::<serde_json::Value>(&info_text).unwrap(),
            json!({"t":"info","size":200000,"name":"clip.mp4"}),
            "info first, single-file form: {info_text}"
        );
        send_text(&mut ws, r#"{"t":"pull","id":7,"start":1000,"end":1999}"#);
        let mut got = Vec::new();
        loop {
            let (id, payload, text) = read_frame(&mut ws, "pull").unwrap();
            if !text.is_empty() {
                assert_eq!(serde_json::from_str::<serde_json::Value>(&text).unwrap(), json!({"t":"end","id":7}));
                break;
            }
            assert_eq!(id, 7);
            assert!(payload.len() <= RELAY_FRAME_BYTES as usize, "64 KiB frames");
            got.extend_from_slice(&payload);
        }
        assert_eq!(got, bytes[1000..=1999]);

        // A read past the end fails the pull, plainly.
        send_text(&mut ws, r#"{"t":"pull","id":8,"start":200000,"end":200010}"#);
        let (_, _, text) = read_frame(&mut ws, "fail").unwrap();
        assert_eq!(serde_json::from_str::<serde_json::Value>(&text).unwrap()["t"], json!("fail"), "{text}");
        assert!(text.contains(r#""id":8"#), "{text}");

        handle.stop();
        let _ = ws.close(None);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn acks_gate_the_window_and_tracks_dispatch() {
        // 700_000 bytes > the 256 KiB initial window: without acks
        // the source stalls; acking each frame lets it finish.
        let (vpath, vbytes) = temp_bytes("v", 700_000);
        let (apath, abytes) = temp_bytes("a", 3000);
        let relay = fake_relay();
        let mut handle = RelaySourceHandle::new(waker());
        let mut spec = file_spec(relay.port, &vpath, "Page");
        spec.tracks[0].kind = "video".to_owned();
        spec.tracks.push(ServeTrack {
            kind: "audio".to_owned(),
            source: TrackSource::Bytes(Arc::new(super::super::source::LocalFileSource::new(&apath))),
        });
        handle.start(spec);
        wait_serving(&mut handle);

        let mut ws = next_conn(&relay);
        let info_text = read_text(&mut ws, "info");
        assert_eq!(
            serde_json::from_str::<serde_json::Value>(&info_text).unwrap(),
            json!({"t":"info","tracks":[{"kind":"video","size":700000},{"kind":"audio","size":3000}],"name":"Page"}),
            "tracks form: {info_text}"
        );
        // Track 1 (audio), whole.
        send_text(&mut ws, r#"{"t":"pull","id":3,"track":1,"start":0,"end":2999}"#);
        let mut got = Vec::new();
        loop {
            let (id, payload, text) = read_frame(&mut ws, "audio pull").unwrap();
            if !text.is_empty() {
                assert_eq!(serde_json::from_str::<serde_json::Value>(&text).unwrap(), json!({"t":"end","id":3}));
                break;
            }
            assert_eq!(id, 3);
            got.extend_from_slice(&payload);
        }
        assert_eq!(got, abytes);

        // Track 0 whole file, acking every frame.
        send_text(&mut ws, r#"{"t":"pull","id":4,"track":0,"start":0,"end":699999}"#);
        let mut got = Vec::new();
        loop {
            let (id, payload, text) = read_frame(&mut ws, "video pull").unwrap();
            if !text.is_empty() {
                assert_eq!(serde_json::from_str::<serde_json::Value>(&text).unwrap(), json!({"t":"end","id":4}));
                break;
            }
            assert_eq!(id, 4);
            let n = payload.len();
            got.extend_from_slice(&payload);
            send_text(&mut ws, format!(r#"{{"t":"ack","id":4,"n":{n}}}"#));
        }
        assert_eq!(got, vbytes);

        handle.stop();
        let _ = ws.close(None);
        let _ = std::fs::remove_file(&vpath);
        let _ = std::fs::remove_file(&apath);
    }

    #[test]
    fn cancel_mid_pull_stops_frames_without_end() {
        let (path, _bytes) = temp_bytes("cancel", 1_000_000);
        let relay = fake_relay();
        let mut handle = RelaySourceHandle::new(waker());
        handle.start(file_spec(relay.port, &path, "big.mkv"));
        wait_serving(&mut handle);

        let mut ws = next_conn(&relay);
        let _ = read_text(&mut ws, "info");
        send_text(&mut ws, r#"{"t":"pull","id":9,"start":0,"end":999999}"#);
        // First frame in, then cancel (no acks: the 256 KiB window
        // bounds what can be in flight).
        let (id, first, _) = read_frame(&mut ws, "first frame").unwrap();
        assert_eq!(id, 9);
        let mut total = first.len();
        send_text(&mut ws, r#"{"t":"cancel","id":9}"#);
        // Collect to quiet: in-flight frames may land, but no end
        // and nowhere near the whole megabyte.
        let deadline = Instant::now() + Duration::from_millis(800);
        ws.get_mut()
            .set_read_timeout(Some(Duration::from_millis(50)))
            .unwrap();
        let mut ended = false;
        while Instant::now() < deadline {
            match ws.read() {
                Ok(Message::Binary(bytes)) => {
                    let (fid, payload) = starsync_core::decode_binary_frame(&bytes).unwrap();
                    assert_eq!(fid, 9);
                    total += payload.len();
                }
                Ok(Message::Text(text)) => {
                    assert!(!text.contains("\"end\""), "cancelled pull ends nothing: {text}");
                    ended = true;
                }
                Ok(Message::Ping(payload)) => {
                    let _ = ws.write(Message::Pong(payload));
                }
                Ok(_) => {}
                Err(tungstenite::Error::Io(e))
                    if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut) => {}
                Err(e) => panic!("cancel collect: {e}"),
            }
        }
        assert!(!ended);
        assert!(
            total <= 5 * RELAY_FRAME_BYTES as usize,
            "cancel bounded the pull (window + one in flight): {total} bytes"
        );
        assert!(total < 1_000_000);

        handle.stop();
        let _ = ws.close(None);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn close_4001_stops_for_good_without_reconnect() {
        let (path, _) = temp_bytes("stop", 1000);
        let relay = fake_relay();
        let mut handle = RelaySourceHandle::new(waker());
        handle.start(file_spec(relay.port, &path, "clip.mp4"));
        wait_serving(&mut handle);
        let first_count = relay.count.load(Ordering::SeqCst);

        let mut ws = next_conn(&relay);
        let _ = read_text(&mut ws, "info");
        let _ = ws.write(Message::Close(Some(CloseFrame {
            code: tungstenite::protocol::frame::coding::CloseCode::Library(4001),
            reason: "not the source".into(),
        })))
        ;
        let _ = ws.flush();
        // The Stopped event arrives and no second dial happens
        // (past the first reconnect backoff of 1 s).
        let deadline = Instant::now() + Duration::from_secs(5);
        let mut stopped = None;
        while Instant::now() < deadline && stopped.is_none() {
            for event in handle.poll_events() {
                if let SourceEvent::Stopped { code, detail } = event {
                    stopped = Some((code, detail));
                }
            }
            std::thread::sleep(Duration::from_millis(20));
        }
        let (code, detail) = stopped.expect("4001 surfaces as Stopped");
        assert_eq!(code, 4001);
        assert!(detail.contains("not the source"), "{detail}");
        assert!(!handle.is_serving());
        std::thread::sleep(Duration::from_millis(1_600));
        assert_eq!(
            relay.count.load(Ordering::SeqCst),
            first_count,
            "no reconnect after a stop code"
        );
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn drop_reconnects_and_resends_identical_info() {
        let (path, bytes) = temp_bytes("reconnect", 4000);
        let relay = fake_relay();
        let mut handle = RelaySourceHandle::new(waker());
        handle.start(file_spec(relay.port, &path, "clip.mp4"));
        wait_serving(&mut handle);

        let mut ws = next_conn(&relay);
        let info1 = read_text(&mut ws, "info 1");
        // Abrupt TCP drop (no close frame).
        ws.get_mut().shutdown(std::net::Shutdown::Both).unwrap();
        drop(ws);

        let mut ws = next_conn(&relay);
        let info2 = read_text(&mut ws, "info 2");
        assert_eq!(info1, info2, "identical info resent on reconnect");
        send_text(&mut ws, r#"{"t":"pull","id":5,"start":10,"end":19}"#);
        let mut got = Vec::new();
        loop {
            let (id, payload, text) = read_frame(&mut ws, "pull after reconnect").unwrap();
            if !text.is_empty() {
                assert_eq!(serde_json::from_str::<serde_json::Value>(&text).unwrap(), json!({"t":"end","id":5}));
                break;
            }
            assert_eq!(id, 5);
            got.extend_from_slice(&payload);
        }
        assert_eq!(got, bytes[10..=19]);

        handle.stop();
        let _ = ws.close(None);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn relay_backoff_matches_dart_schedule() {
        // Dart (relay.dart:362): min(8000, 500 * 2^min(a,4)) ms,
        // attempt reset on connect, post-incremented per failure —
        // no jitter anywhere in the formula.
        assert_eq!(relay_backoff_ms(0), 500);
        assert_eq!(relay_backoff_ms(1), 1000);
        assert_eq!(relay_backoff_ms(2), 2000);
        assert_eq!(relay_backoff_ms(3), 4000);
        assert_eq!(relay_backoff_ms(4), 8000);
        assert_eq!(relay_backoff_ms(5), 8000);
        assert_eq!(relay_backoff_ms(99), 8000);
        assert_eq!(relay_backoff_ms(-3), 500);
        assert_eq!(PING_INTERVAL, Duration::from_secs(5));
        assert_eq!(SILENCE_WINDOW, Duration::from_secs(15));
    }

    #[test]
    fn silent_peer_gets_pings_then_a_redial() {
        // Shortened keepalive (200 ms ping / 900 ms silence): the
        // fake server never Pongs and never sends; the client must
        // ping, notice the silence, close, and redial with the
        // identical info (relay.dart:418-420).
        let (path, _) = temp_bytes("silent", 1000);
        let relay = fake_relay();
        let mut handle =
            RelaySourceHandle::new_inner(waker(), Duration::from_millis(200), Duration::from_millis(900));
        handle.start(file_spec(relay.port, &path, "clip.mp4"));
        wait_serving(&mut handle);

        let mut ws = next_conn(&relay);
        let info1 = read_text(&mut ws, "info");
        // Observe pings without answering them.
        let mut saw_ping = false;
        let deadline = Instant::now() + Duration::from_secs(5);
        ws.get_mut()
            .set_read_timeout(Some(Duration::from_millis(100)))
            .unwrap();
        while Instant::now() < deadline && !saw_ping {
            match ws.read() {
                Ok(Message::Ping(_)) => saw_ping = true, // deliberately no Pong back
                Ok(Message::Pong(_)) => panic!("server never pongs in this test"),
                Ok(_) => {}
                Err(tungstenite::Error::Io(e))
                    if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut) => {}
                Err(_) => break,
            }
        }
        assert!(saw_ping, "client pinged the silent channel");
        // Silence window lapses: the client closes and redials.
        let mut ws2 = next_conn(&relay);
        let info2 = read_text(&mut ws2, "info after silent-peer redial");
        assert_eq!(info1, info2, "identical info resent");

        handle.stop();
        let _ = ws.close(None);
        let _ = ws2.close(None);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn url_and_stop_code_words() {
        let mut spec = file_spec(9000, std::path::Path::new("/tmp/x"), "x");
        spec.host = "srv.example".to_owned();
        assert_eq!(spec.channel_url(), "ws://srv.example:9000/r/default/tok1/source");
        spec.host = "::1".to_owned();
        assert_eq!(spec.channel_url(), "ws://[::1]:9000/r/default/tok1/source");
        assert!(stop_detail(4001).contains("not the source"));
        assert!(stop_detail(4002).contains("another media"));
        assert!(stop_detail(4003).contains("replaced"));
    }

    #[test]
    fn hls_and_dash_source_serve_indexed_pulls_without_disclosing_locations() {
        use crate::media::pieces::{PieceReader, probe};
        use std::io::{BufRead, BufReader, Write};
        let cdn = TcpListener::bind("127.0.0.1:0").unwrap();
        let base = format!("http://{}", cdn.local_addr().unwrap());
        let worker = std::thread::spawn(move || {
            for (path, range, body) in [
                (
                    "/video.m3u8",
                    false,
                    "#EXTM3U\n#EXT-X-MEDIA-SEQUENCE:7\n#EXT-X-MAP:URI=\"init\"\n#EXTINF:2.5,\n#EXT-X-BYTERANGE:4@3\nvideo?private=1\n#EXT-X-ENDLIST\n",
                ),
                ("/init", false, "INIT"),
                ("/video?private=1", true, "HLS!"),
                ("/video?private=1", true, "abcHLS!extra"),
                ("/audio.m4s", false, "DASH"),
            ] {
                let (mut stream, _) = cdn.accept().unwrap();
                let lines: Vec<_> = BufReader::new(&stream)
                    .lines()
                    .map(Result::unwrap)
                    .take_while(|l| !l.is_empty())
                    .collect();
                assert!(lines[0].starts_with(&format!("GET {path} ")));
                assert!(
                    lines
                        .iter()
                        .any(|l| l.eq_ignore_ascii_case("Cookie: private=1"))
                );
                assert_eq!(
                    lines
                        .iter()
                        .any(|l| l.eq_ignore_ascii_case("Range: bytes=3-6")),
                    range
                );
                let status = if range && body.len() == 4 {
                    "206 Partial Content\r\nContent-Range: bytes 3-6/20"
                } else {
                    "200 OK"
                };
                write!(
                    stream,
                    "HTTP/1.1 {status}\r\nConnection: close\r\nContent-Length: {}\r\n\r\n{body}",
                    body.len()
                )
                .unwrap();
            }
        });
        let track = |kind: &str, value: serde_json::Value| {
            let mut format = starsync_core::yt_dlp::YtDlpFormat::of(value.as_object().unwrap());
            format.headers.push(("Cookie".into(), "private=1".into()));
            let pieces = probe(&format).unwrap();
            ServeTrack {
                kind: kind.into(),
                source: TrackSource::Pieces(Arc::new(PieceReader::new(
                    pieces,
                    format.url,
                    format.headers,
                ))),
            }
        };
        let video = track(
            "video",
            json!({"protocol":"m3u8_native","url":format!("{base}/video.m3u8")}),
        );
        let audio = track(
            "audio",
            json!({"protocol":"http_dash_segments","url":format!("{base}/dir/index.mpd?x=/"),
                "fragments":[{"path":"init"},{"path":"../audio.m4s","duration":2.5}]}),
        );
        let relay = fake_relay();
        let mut handle = RelaySourceHandle::new(waker());
        handle.start(ServeSpec {
            host: "127.0.0.1".into(),
            port: relay.port,
            token: "test".into(),
            name: "Clip".into(),
            duration: 2.5,
            tracks: vec![video, audio],
        });
        wait_serving(&mut handle);
        let mut ws = next_conn(&relay);
        let info = read_text(&mut ws, "piece metadata");
        assert!(!info.contains(&base) && !info.contains("private"));
        assert_eq!(
            serde_json::from_str::<serde_json::Value>(&info).unwrap()["tracks"],
            json!([
                {"kind":"video","as":"pieces","seq":7,"pieces":[{"init":true},{"d":2.5,"map":0}]},
                {"kind":"audio","as":"pieces","pieces":[{"init":true},{"d":2.5,"map":0}]}
            ])
        );
        for (id, track, piece, expected) in [(1, 0, 0, "INIT"), (2, 0, 1, "HLS!"), (5, 0, 1, "HLS!"), (3, 1, 1, "DASH")] {
            send_text(
                &mut ws,
                json!({"t":"pull","id":id,"track":track,"piece":piece}).to_string(),
            );
            let mut got = Vec::new();
            loop {
                let (frame_id, bytes, text) = read_frame(&mut ws, "piece").unwrap();
                if !text.is_empty() {
                    assert_eq!(
                        serde_json::from_str::<serde_json::Value>(&text).unwrap(),
                        json!({"t":"end","id":id})
                    );
                    break;
                }
                assert_eq!(frame_id, id);
                got.extend(bytes);
            }
            assert_eq!(got, expected.as_bytes());
            send_text(
                &mut ws,
                json!({"t":"ack","id":id,"n":got.len()}).to_string(),
            );
        }
        send_text(&mut ws, r#"{"t":"pull","id":4,"track":0,"piece":99}"#);
        let fail = read_text(&mut ws, "out of range");
        assert_eq!(
            serde_json::from_str::<serde_json::Value>(&fail).unwrap()["t"],
            "fail"
        );
        worker.join().unwrap();
        handle.stop();
    }
}
