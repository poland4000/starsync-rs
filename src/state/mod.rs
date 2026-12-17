//! The app model: the mpv session slot, the local player counters and
//! the live sync side. `view/` builds trees from this; handlers call
//! the methods here (and the coordinator's) instead of growing logic
//! in builders.

use std::sync::Arc;

use leaf_pasteboard::Pasteboard;
use leaf_ui::{ToastPoll, ToastState};
use mpv_session::Session;
use rune::{TextEdit, Tx, Waker};
use starsync_core::{ClientMsg, InviteLink};

use starsync_core::{Presence, SpaceAction, SpaceGesture};

use crate::jellyfin::{
    AccountSnap, AccountsStore, AuthEvent, JellyfinAccount, JellyfinService, PlayerSnapshot,
    TrackPrefsStore, env_accounts,
};
use crate::media::relay_source::{RelaySourceHandle, ServeSpec, ServeTrack, SourceEvent};
use crate::media::source::{HttpRangeSource, LocalFileSource};
use crate::media::MediaOpener;
use crate::sync::coordinator::{Coordinator, PlayerSink, SourceAction};
use crate::sync::link::Link;
use crate::sync::session_sink::{JellyfinPlayback, RealBackend, SessionSink};
use crate::sync::{ConnIntent, Connection, ConnectParams, IdentityStore};

fn lock<T>(m: &std::sync::Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// Wall-clock seconds for the profile settle timers (Dart's
/// `Timer`s); the poll passes the same clock in tests.
pub(crate) fn wall_secs() -> f64 {
    crate::sync::now_ms() as f64 / 1000.0
}

/// Why [paths] can't go to mpv (a missing file, or a path holding
/// the list separator), or `None` when they can (Dart
/// `shaderPathsProblem`): mpv splits the value on the separator, so
/// a path containing it would silently become different files.
pub(crate) fn shader_paths_problem(paths: &[String]) -> Option<String> {
    let sep = starsync_core::settings_schema::shader_list_separator();
    for p in paths {
        let name = file_name_of(p);
        if p.contains(sep) {
            return Some(format!("\"{name}\" has \"{sep}\" in its path"));
        }
        if !std::path::Path::new(p).exists() {
            return Some(format!("\"{name}\" not found"));
        }
    }
    None
}

/// The shader choice as Dart's `_applyShaders` computes it: the
/// paths to put on mpv (empty when [problem] is `Some`) and why the
/// choice cannot run. Anime4K extraction failure is a problem, not
/// a silently shortened list.
pub(crate) fn shader_choice(settings: &ConnectSettings) -> (Vec<String>, Option<String>) {
    use starsync_core::settings_schema::ShaderPreset;
    match settings.shader_preset {
        ShaderPreset::Off => (Vec::new(), None),
        ShaderPreset::Custom => {
            if settings.custom_shaders.is_empty() {
                (Vec::new(), Some("no custom shader files picked".to_owned()))
            } else if let Some(problem) = shader_paths_problem(&settings.custom_shaders) {
                (Vec::new(), Some(problem))
            } else {
                (settings.custom_shaders.clone(), None)
            }
        }
        preset if preset.is_anime4k() => match settings.anime4k_paths_checked() {
            Some(paths) => (
                paths.iter().map(|p| p.to_string_lossy().into_owned()).collect(),
                None,
            ),
            None => (Vec::new(), Some("could not unpack the shaders".to_owned())),
        },
        _ => (Vec::new(), None),
    }
}

/// The `glsl-shaders` value for the current shader choice: the
/// choice's paths joined mpv-style; '' (off) for Off and whenever
/// the choice has a problem (see `shader_choice`). Open paths put
/// this on a fresh session; the live/open failure reporting (toast +
/// saved off) is `apply_player_settings_live` /
/// `shader_failure_at_open`.
pub(crate) fn glsl_shaders_value(settings: &ConnectSettings) -> String {
    let (paths, _problem) = shader_choice(settings);
    starsync_core::settings_schema::join_shader_paths(&paths)
}

/// Truncate an error for a log line (Dart `_short`,
/// accounts.dart:371-374: strip the exception prefix, cap at 160
/// chars with an ellipsis).
fn short_error(message: &str) -> String {
    let stripped = message.strip_prefix("JellyfinException: ").unwrap_or(message);
    if stripped.chars().count() > 160 {
        let cut: String = stripped.chars().take(160).collect();
        format!("{cut}…")
    } else {
        stripped.to_owned()
    }
}

pub(crate) mod art;
pub(crate) mod avatars;
pub(crate) mod diag;
pub(crate) mod notify;
pub(crate) mod screenshots;
pub(crate) mod sfx;
pub(crate) mod files;
pub(crate) mod handoff;
pub(crate) mod health;
pub(crate) mod player;
pub(crate) mod queue;
pub(crate) mod library;
pub(crate) mod settings;
pub(crate) use files::FilesPlace;
pub(crate) use library::{DetailsState, LibraryFake, LibrarySource};
pub(crate) use health::{FakeHealth, HealthProber, RecentHealth, health_key};
pub(crate) use settings::ConnectSettings;

/// Where a join offer came from (Dart `OfferSource`,
/// join_offers.dart).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum OfferSource {
    /// A clicked `starsync://` link (argv or forwarded handoff).
    Link,
    /// An invite found on the clipboard at startup/focus.
    Clipboard,
}

/// FNV-1a hash of clipboard text (Dart `_lastClip` is a hashCode;
/// session-local dedup only, never persisted).
fn clip_text_hash(text: &str) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash
}

/// The mini player's size and margin (Dart `AppShell.miniSize`
/// 384×216, `_miniMargin` 16, app_shell.dart:102-103).
pub(crate) const MINI_W: f32 = 384.0;
pub(crate) const MINI_H: f32 = 216.0;
pub(crate) const MINI_MARGIN: f32 = 16.0;

/// Where the player layer is drawn (Dart `PlayerMode`,
/// session_player.dart:49): nowhere, the floating mini, or full over
/// the body. Tabs stay reachable while mini (Dart `_selectTab`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) enum PlayerMode {
    None,
    Mini,
    #[default]
    Full,
}

/// The shell's tabs (Dart `ShellTab`, party_strip.dart:24-31) minus
/// Schedule: a deferred extra per the AGENTS MVP scope — the tab is
/// omitted, not faked.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) enum ShellTab {
    #[default]
    Library,
    Settings,
}

impl ShellTab {
    pub(crate) fn label(self) -> &'static str {
        match self {
            ShellTab::Library => "Library",
            ShellTab::Settings => "Settings",
        }
    }
}

/// The Settings tab's pages, in nav order (Dart `SettingsSection`,
/// settings_tab.dart:31-42; Ctrl+, opens the one last shown, Player
/// at first). Labels and keys mirror Dart's (`settings-<name>`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) enum SettingsSection {
    #[default]
    Player,
    Party,
    Notifications,
    Library,
    Updates,
    Help,
}

impl SettingsSection {
    pub(crate) fn label(self) -> &'static str {
        match self {
            SettingsSection::Player => "Player",
            SettingsSection::Party => "Party",
            SettingsSection::Notifications => "Notifications & sounds",
            SettingsSection::Library => "Library & accounts",
            SettingsSection::Updates => "Updates",
            SettingsSection::Help => "Help & about",
        }
    }

    /// Dart's `ValueKey('settings-${s.name}')` suffix / section id.
    pub(crate) fn id(self) -> &'static str {
        match self {
            SettingsSection::Player => "player",
            SettingsSection::Party => "party",
            SettingsSection::Notifications => "notifications",
            SettingsSection::Library => "library",
            SettingsSection::Updates => "updates",
            SettingsSection::Help => "help",
        }
    }

    pub(crate) const ALL: [SettingsSection; 6] = [
        SettingsSection::Player,
        SettingsSection::Party,
        SettingsSection::Notifications,
        SettingsSection::Library,
        SettingsSection::Updates,
        SettingsSection::Help,
    ];
}

/// The live connection side: transport + state machine + coordinator.
/// Created in `setup` when auto-join env/argv say so (see `sync_target`
/// in `main.rs`), or by the home screen's Connect action. The link is
/// a trait object so tests can inject a fake (`FakeLink`,
/// `RecordingLink`): `Link` is object-safe (all methods take
/// `&mut self`/`&self`), and neither the runtime nor the poll loop
/// asks for `Send` on the state, so no extra bound is needed.
pub(crate) struct SyncSide {
    pub(crate) link: Box<dyn Link>,
    pub(crate) conn: Connection,
    pub(crate) coord: Coordinator,
    pub(crate) waker: Waker,
    pub(crate) audio: bool,
    /// Page-link resolution (yt-dlp subprocess; tests inject a fake).
    pub(crate) opener: Box<dyn MediaOpener>,
    /// Jellyfin playback (own-account resolve + progress reports);
    /// `None` until `setup` wires the service (tests, headless
    /// `State::default`).
    pub(crate) jellyfin: Option<JellyfinPlayback>,
}

/// A Jellyfin-link swap in flight (`mediaForLink`): probed for its
/// ServerId and/or fetching its item title before the ref goes up.
#[derive(Clone)]
struct JfLinkPending {
    generation: u64,
    url: String,
    link: starsync_core::JellyfinLink,
    server_id: Option<String>,
}

/// The Jellyfin sign-in flow's steps (Dart `JellyfinSignInStep`,
/// sign_in.dart:8-20, minus Done — a finished flow closes the panel
/// like Dart's `onDone`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum JfSignInStep {
    Address,
    Probing,
    Method,
    QcWaiting,
    QcPolling,
    Password,
    SigningIn,
}

/// One add-server / reconnect flow in flight (Dart `JellyfinSignIn`:
/// address -> probe -> Quick Connect poll or username/password ->
/// linked). The username/password drafts live in the legacy
/// `settings_jf_username/password` fields (shared with the interim
/// form's submit path); the address draft lives here.
pub(crate) struct JfFlow {
    pub(crate) step: JfSignInStep,
    /// Reconnecting an expired account (server id): the address is
    /// prefilled and a different server is refused.
    pub(crate) reconnect: Option<String>,
    pub(crate) address: TextEdit,
    /// The probed server (shown on the method/password/QC steps).
    pub(crate) server: Option<starsync_core::ServerInfo>,
    pub(crate) base_url: String,
    pub(crate) probe_url: String,
    pub(crate) qc_available: bool,
    pub(crate) qc_code: Option<String>,
    pub(crate) qc_secret: Option<String>,
    pub(crate) generation: u64,
    /// Tx-clock seconds: next Quick Connect check + the 10 min code
    /// deadline (Dart `waitForQuickConnect`'s defaults).
    pub(crate) qc_next_poll: Option<f64>,
    pub(crate) qc_deadline: Option<f64>,
    pub(crate) error: Option<String>,
}

impl JfFlow {
    fn new(reconnect: Option<String>, address: &str, generation: u64) -> Self {
        Self {
            step: JfSignInStep::Address,
            reconnect,
            address: TextEdit::new(address),
            server: None,
            base_url: String::new(),
            probe_url: String::new(),
            qc_available: false,
            qc_code: None,
            qc_secret: None,
            generation,
            qc_next_poll: None,
            qc_deadline: None,
            error: None,
        }
    }
}

/// One fold's height animation (Dart `AnimatedSize`, 320 ms,
/// `fastEaseInToSlowEaseOut` — motion.dart `easeTime`/`ease`;
/// setting_rows.dart `SettingFold`): `from` is the eased progress
/// when the toggle landed, `to_open` the target. Progress is
/// computed against `State::ui_clock` (the poll clock).
#[derive(Debug, Clone, Copy)]
pub(crate) struct FoldAnim {
    pub start: f64,
    pub from: f32,
    pub to_open: bool,
}

/// Dart `easeTime` (motion.dart:9).
pub(crate) const FOLD_DURATION_SECS: f64 = 0.32;

pub(crate) struct State {
    pub(crate) session: Option<Session>,
    pub(crate) paused: bool,
    pub(crate) volume: f64,
    pub(crate) muted: bool,
    pub(crate) rate: f64,
    pub(crate) position: f64,
    pub(crate) duration: f64,
    pub(crate) buffered: f64,
    pub(crate) hwdec: String,
    pub(crate) hwdec_seen: String,
    pub(crate) ao: String,
    pub(crate) modifier: Option<u64>,
    pub(crate) error: Option<String>,
    pub(crate) status: String,
    pub(crate) video_size: (f32, f32),
    pub(crate) last_sample: f64,
    pub(crate) sync: Option<SyncSide>,
    /// Chat lines accumulated for the next slice's panel (the buffer
    /// itself lives in the coordinator).
    pub(crate) chat_count: usize,
    // -- home / connect screen --------------------------------------
    /// Waker from `setup`, kept for dialling a `WsLink` from a handler.
    pub(crate) waker: Option<Waker>,
    /// Whether sessions opened from here may open audio (headless
    /// tooling forces silent; set in `setup`). Defaults false:
    /// only the windowed `setup()` turns it on, so a bare
    /// `State::default()` (tests) can never open a device.
    pub(crate) audio_flag: bool,
    /// Test seam: sfx kinds play/preview would have played, recorded
    /// under `cfg(test)` instead of opening the audio device.
    pub(crate) sfx_test_intents: Vec<String>,
    /// The identity handed to the next `Connection` (taken on connect,
    /// returned on leave so `seq` keeps rising across connects).
    pub(crate) identity: Option<IdentityStore>,
    /// Test seam: the link the next connect uses instead of a `WsLink`.
    pub(crate) inject_link: Option<Box<dyn Link>>,
    /// Test seam: the opener the next connect uses instead of the
    /// yt-dlp subprocess resolver.
    pub(crate) inject_opener: Option<Box<dyn MediaOpener>>,
    pub(crate) settings: ConnectSettings,
    pub(crate) home_address: TextEdit,
    pub(crate) home_password: TextEdit,
    pub(crate) home_name: TextEdit,
    /// A cold-start invite link awaiting the user's Join/Not now.
    pub(crate) offer: Option<InviteLink>,
    /// Where the current offer came from (Dart `OfferSource`):
    /// a clicked/forwarded link, or the clipboard. Drives whether
    /// dismissing remembers the fingerprint.
    pub(crate) offer_source: Option<OfferSource>,
    /// Hash of the clipboard text last looked at (Dart `_lastClip`):
    /// the same text is not parsed twice in a row, and text this
    /// app copied itself is never offered back.
    pub(crate) clip_last_hash: Option<u64>,
    /// A clipboard offer check was requested (startup/focus) and
    /// not yet started by `poll` (which owns the `Tx`).
    pub(crate) clip_check_queued: bool,
    /// A `Tx::read_clipboard` request is in flight.
    pub(crate) clip_read_inflight: bool,
    /// Clipboard offer checks enabled (setup disables them under
    /// headless tooling, whose host never answers clipboard reads —
    /// a pending read blocks tooling completion; verified by A/B
    /// against main, which has no startup read).
    pub(crate) clip_checks_enabled: bool,
    /// The single-instance guard claimed in `main()` (lock + handoff
    /// listener); `None` in tests and when opted out.
    pub(crate) instance_guard: Option<crate::platform::InstanceGuard>,
    /// Outbound frames queued by handlers, flushed by `poll`.
    pub(crate) pending_out: Vec<ClientMsg>,
    /// A clip opened with no sync side (the spike's local-file mode)
    /// shows the session screen instead of home.
    pub(crate) local_clip_mode: bool,
    // -- session screen ---------------------------------------------
    pub(crate) space: SpaceGesture,
    /// `Tx::clock` stamp of the current Space press (hold timing).
    pub(crate) space_down_clock: Option<f64>,
    pub(crate) chat_open: bool,
    /// The chat field should take focus on the next poll (the
    /// panel just opened; Dart `ChatPanel.initState` requests it).
    pub(crate) chat_focus_pending: bool,
    /// The Ctrl+V handoff card's item, while it is up.
    pub(crate) handoff: Option<handoff::HandoffItem>,
    /// A clipboard read for Ctrl+V is in flight.
    pub(crate) paste_read_inflight: bool,
    /// The chat panel's Activity toggle (chat_panel.dart
    /// `showActivity`, default off): activity lines stay hidden
    /// until toggled on. Kept for the app's run, not persisted.
    pub(crate) show_activity: bool,
    pub(crate) chat_seen: usize,
    pub(crate) chat_draft: TextEdit,
    pub(crate) swap_open: bool,
    pub(crate) swap_url_text: TextEdit,
    /// The relay source channel handle (created on first serve;
    /// stopped on leave/cancel/new session).
    pub(crate) relay_source: Option<RelaySourceHandle>,
    /// Source-channel note for the status line (`passing it on…`,
    /// cannot-pass-on, stopped warnings), in plain words.
    pub(crate) source_note: Option<String>,
    /// `STARSYNC_PUT_UP_FILE` (spike wiring): a file to put up
    /// relayed as soon as the session is online, then cleared.
    pub(crate) put_up_pending: Option<String>,
    /// Through-me link probe in flight (its generation + URL);
    /// the coordinator decision routes link swaps here when not
    /// alone, and `poll_link_probes` lands the relayed swap.
    pub(crate) probe_seq: u64,
    pub(crate) probe_url: Option<String>,
    /// How links go up (Dart `MediaPickerController.linkRelay`,
    /// media_picker.dart:31; default Through me). Alone forces
    /// direct at the swap sites, as Dart does.
    pub(crate) link_relay: starsync_core::LinkRelay,
    /// The mode an in-flight through-mode probe was started under.
    pub(crate) probe_mode: starsync_core::LinkRelay,
    /// The in-flight swap probe came from the Library Link tab:
    /// its refusal note shows there, not on the player.
    pub(crate) probe_from_library: bool,
    /// "Other ways" expanded on the Link tab (Dart `_otherWays`).
    pub(crate) link_other_ways: bool,
    /// Member id whose person panel is open, if any.
    pub(crate) selected_member: Option<String>,
    /// The members card open (strip server label).
    pub(crate) members_open: bool,
    /// First-join name prompt open (Dart `askYourName`): a dial with
    /// no stored name waits here; OK saves + dials, Cancel drops it.
    pub(crate) name_prompt_open: bool,
    /// The What's-new card open (first start after an update, or
    /// Settings → About reopening it).
    pub(crate) whatsnew_open: bool,
    pub(crate) name_prompt_text: TextEdit,
    pub(crate) name_prompt_focused: bool,
    /// Members' names by id, kept after they leave (Dart
    /// `MemberNames` for the delivery source line).
    pub(crate) member_names: std::collections::HashMap<String, String>,
    pub(crate) member_names_event: i64,
    /// Local scrub preview position while the seek bar is dragged.
    pub(crate) scrub_pos: Option<f64>,
    /// Live scrub preview: seconds from the live window's start
    /// while the live band is dragged (the seek commits on release).
    pub(crate) live_scrub: Option<f64>,
    /// What mpv's demuxer cache holds, sampled with the meter
    /// (player time; the live bar/follow read it).
    pub(crate) cached_ranges: starsync_core::CachedRanges,
    /// Live facts refreshed per poll on the server clock (the view
    /// is pure; Dart's `liveBehind`/`liveBar` computeds).
    pub(crate) live_behind_cached: f64,
    pub(crate) live_top_cached: Option<f64>,
    pub(crate) live_seek_now_cached: Option<f64>,
    pub(crate) live_back_at_live_cached: bool,
    /// Last laid-out seek-bar width (positions the thumb knob).
    pub(crate) seek_width: f32,
    pub(crate) transport_visible: bool,
    // -- Minimal player (q6) -----------------------------------------
    /// Chapters sampled from the session (menus, marks, dots).
    pub(crate) chapters: Vec<mpv_session::Chapter>,
    /// Audio/subtitle tracks sampled from the session.
    pub(crate) tracks: Vec<mpv_session::Track>,
    /// Jellyfin media segments of the current item (marks).
    pub(crate) segments: Vec<starsync_core::MediaSegment>,
    /// (previous, next) episodes of the current Jellyfin item.
    pub(crate) jf_adjacent: Option<(Option<starsync_core::JellyfinItem>, Option<starsync_core::JellyfinItem>)>,
    /// Media id the adjacent fetch belongs to.
    pub(crate) jf_adjacent_for: Option<i64>,
    pub(crate) jf_adjacent_gen: u64,
    pub(crate) jf_adjacent_loading: bool,
    /// Poster image of the current Jellyfin item, when fetched.
    pub(crate) jf_poster: Option<rune::Image>,
    pub(crate) jf_poster_for: Option<i64>,
    // -- media art (state/art.rs) -------------------------------------
    /// The art fetch worker (same shape as the avatar fetcher;
    /// a second thread so generations never collide).
    pub(crate) art_fetcher: Option<avatars::AvatarFetcher>,
    /// Decoded art by content hash (Dart `ArtCache`, keep 8).
    pub(crate) art_images: std::collections::HashMap<String, rune::Image>,
    /// Raw art bytes by hash (the send side's queue-thumb reuse).
    pub(crate) art_bytes: std::collections::HashMap<String, Vec<u8>>,
    pub(crate) art_order: std::collections::VecDeque<String>,
    /// In-flight receive fetches: generation -> hash.
    pub(crate) art_recv_inflight: std::collections::HashMap<u64, String>,
    /// Failed receive fetches by hash (10 s retry, Dart `_retryAfter`).
    pub(crate) art_failed_at: std::collections::HashMap<String, i64>,
    pub(crate) art_gen: u64,
    /// Our last swap's art job, awaiting its state landing
    /// (Dart `_pendingArt`/`_maybeSendArt`).
    pub(crate) pending_art: Option<art::PendingArt>,
    /// In-flight send fetches: generation -> (media_id, slot).
    pub(crate) art_send_jobs: std::collections::HashMap<u64, (i64, art::ArtSlot)>,
    /// Send accumulation per media id until both slots resolve.
    pub(crate) art_send_accum: std::collections::HashMap<i64, art::ArtSendAccum>,
    /// Raw thumbnail jpeg bytes by path (landed via poll_thumbs;
    /// the file-art send source).
    pub(crate) thumb_bytes: std::collections::HashMap<String, Vec<u8>>,
    /// A track pick applied at open that may not have stuck yet:
    /// re-applied once the track list settles (the
    /// `waitForTracks` gate; see session_sink).
    pub(crate) pending_track_pick: Option<(Option<i64>, Option<i64>, bool)>,
    /// The ⋯ menu, a track menu or the chapter list is up.
    pub(crate) more_menu_open: bool,
    pub(crate) track_menu: Option<mpv_session::TrackKind>,
    pub(crate) chapters_menu_open: bool,
    /// The player settings panel (⚙) is open over the video.
    pub(crate) player_panel_open: bool,
    /// Folded player-panel sections (by key).
    pub(crate) panel_folded: Vec<&'static str>,
    /// The player-panel section last used (Dart `_lastUsed`):
    /// "All settings" opens its Settings page.
    pub(crate) panel_last_section: &'static str,
    /// Timeline hover fraction (the hover tip), if the pointer is there.
    pub(crate) timeline_hover: Option<f32>,
    /// Last primary press on the video picture (clock, x, y in the
    /// video area): Dart's double-click detector (`frame.dart`:
    /// <400 ms and <24 px apart, outside the bars) toggles fullscreen
    /// on the second press.
    pub(crate) video_click: Option<(f64, f32, f32)>,
    /// Accumulated wheel delta toward the next volume step (Dart
    /// `WheelSteps`, controls/volume.dart: a 50 px notch is one step;
    /// small smooth-scroll deltas add up).
    pub(crate) wheel_step_sum: f64,
    /// Seconds left of the advance countdown, refreshed in poll.
    pub(crate) countdown_secs: Option<i64>,
    /// Start-card state: media id + whether playback started on it.
    pub(crate) start_media_id: Option<i64>,
    pub(crate) start_started: bool,
    /// Skip-pill announce: kind seen last + 5 s window end (Tx clock).
    pub(crate) skip_kind_seen: Option<starsync_core::SkipKind>,
    pub(crate) skip_announce_until: f64,
    /// Whether the announce window is currently open (polled).
    pub(crate) skip_announce_active: bool,
    /// The Up next panel (from the NEXT chip) is open.
    pub(crate) queue_panel_open: bool,
    /// Queue add-link field open in the panel footer.
    pub(crate) queue_add_typing: bool,
    pub(crate) queue_add_text: TextEdit,
    /// Queue add-link probe in flight (generation counter + url).
    pub(crate) queue_add_seq: u64,
    pub(crate) queue_add_pending: Option<(u64, String, bool, starsync_core::LinkRelay)>,
    /// Plain-words note from the last queue add attempt.
    pub(crate) queue_add_note: Option<String>,
    /// Probe outcomes drained by the queue-add poll that belong to
    /// a swap probe (and vice versa): one drain, two consumers.
    pub(crate) probe_stash: Vec<(u64, crate::media::ProbeOutcome)>,
    /// Link tab preview (Dart `LibraryLinkSource` state): the URL
    /// being shown, its preview, debounce/probe bookkeeping, and a
    /// dedicated opener (the swap probes keep theirs in SyncSide).
    pub(crate) link_preview_seen_url: String,
    pub(crate) link_preview_changed_at: f64,
    pub(crate) link_preview_seq: u64,
    pub(crate) link_preview_url: String,
    pub(crate) link_preview: Option<crate::state::library::LinkPreviewState>,
    pub(crate) link_preview_at_ms: i64,
    pub(crate) link_preview_loading: bool,
    pub(crate) link_preview_inflight: bool,
    pub(crate) preview_opener: Option<Box<dyn crate::media::MediaOpener>>,
    /// Recent-link context menu open for this URL (the menu layer).
    pub(crate) link_menu_url: Option<String>,
    /// `Tx::clock` of the last pointer move over the session screen.
    pub(crate) last_pointer_at: Option<f64>,
    /// Window coords of the last stamped pointer move (the
    /// auto-hide re-stamp threshold reference).
    pub(crate) last_pointer_pos: Option<(f32, f32)>,
    pub(crate) fullscreen: bool,
    /// Last fullscreen value actually applied via `Tx` (polled).
    pub(crate) fullscreen_applied: bool,
    // -- jellyfin -----------------------------------------------------
    /// Linked Jellyfin accounts (file-backed after `setup`;
    /// ephemeral in `State::default`/tests).
    pub(crate) jellyfin_accounts: Option<Arc<std::sync::Mutex<AccountsStore>>>,
    /// The Jellyfin worker service (created in `setup`).
    pub(crate) jellyfin_service: Option<JellyfinService>,
    /// Per-viewer track carry-over store.
    pub(crate) jellyfin_prefs: Option<Arc<std::sync::Mutex<TrackPrefsStore>>>,
    /// Auth job counter (env seeding + startup validation).
    pub(crate) jf_auth_seq: u64,
    /// Jellyfin-link swap generation counter.
    pub(crate) jf_link_seq: u64,
    /// Jellyfin-link swap in flight, if any.
    pub(crate) jf_link_pending: Option<JfLinkPending>,
    // -- persistent shell -------------------------------------------
    /// The selected strip tab (Library/Settings; Schedule omitted).
    pub(crate) tab: ShellTab,
    /// The join popover is open over the body.
    pub(crate) join_open: bool,
    /// Transient toasts (copy/join feedback), from `leaf-ui`.
    pub(crate) toasts: ToastState<()>,
    /// The app-sound player holding the current cue (replaced per
    /// cue; dropped when the next one plays).
    pub(crate) sfx_player: Option<rune::AudioClipPlayer>,
    /// Clipboard copies with honest sizes, from `leaf-pasteboard`.
    pub(crate) pasteboard: Pasteboard<State>,
    // -- join popover -------------------------------------------------
    /// Address / port / password fields (Dart `JoinFields`): the
    /// address holds only the host; pasting `host:port` or an invite
    /// splits live (see `on_join_address_edited`).
    pub(crate) join_address: TextEdit,
    pub(crate) join_port: TextEdit,
    pub(crate) join_password: TextEdit,
    /// In-card error (plain words), cleared on edit (Dart clearError).
    pub(crate) join_error: Option<String>,
    /// Live `/health` per recent key (host:port), polled while the
    /// popover or an offer card is up.
    pub(crate) recent_health: std::collections::HashMap<String, RecentHealth>,
    pub(crate) health_prober: HealthProber,
    /// Test seam: synchronous fake health answers by key.
    pub(crate) health_fake: Option<FakeHealth>,
    /// Keys with a probe round in flight.
    pub(crate) health_inflight: Vec<String>,
    /// `Tx::clock` of the next 10 s poll round, if scheduled.
    pub(crate) health_next_poll: Option<f64>,
    /// The invite URI built by the last Invite press (test seam for
    /// the copy payload; the callback toasts on settle).
    pub(crate) last_invite_uri: Option<String>,
    // -- library ------------------------------------------------------
    pub(crate) library_source: LibrarySource,
    /// Selected Jellyfin account server id (None = store default).
    pub(crate) library_account: Option<String>,
    pub(crate) library_search: TextEdit,
    pub(crate) library_search_term: Option<String>,
    pub(crate) search_results: Vec<starsync_core::JellyfinItem>,
    pub(crate) search_loading: bool,
    pub(crate) home: Option<crate::jellyfin::HomeData>,
    pub(crate) home_loading: bool,
    pub(crate) home_error: Option<String>,
    /// Server the loaded/loading home belongs to.
    pub(crate) home_server: Option<String>,
    pub(crate) details: Option<DetailsState>,
    pub(crate) jf_home_gen: u64,
    pub(crate) jf_search_gen: u64,
    pub(crate) jf_details_gen: u64,
    pub(crate) jf_episodes_gen: u64,
    pub(crate) jf_browse_gen: u64,
    /// The Jellyfin browser's back stack (browse_scope.dart):
    /// `[Home, Library…]` — the top route is what the Library tab
    /// shows. Pages below the top keep their loaded state.
    pub(crate) browse_stack: Vec<library::BrowseRoute>,
    pub(crate) jf_image_gen: u64,
    /// Poster bytes cache by image URL (bounded, FIFO-evicting).
    pub(crate) images: library::ImageMap,
    pub(crate) image_order: library::ImageOrder,
    /// In-flight image jobs: generation -> URL.
    pub(crate) image_inflight: std::collections::HashMap<u64, String>,
    pub(crate) image_cache: Option<rune::ImageCache>,
    /// Library scroll trackers by viewport key ("" = the rows
    /// page, else a card row's key): `[offset_x, offset_y,
    /// viewport_w, viewport_h]`, fed by `El::on_scroll_offset`
    /// (the runebooru grid pattern — the callback cannot mutate
    /// state, so it writes a shared cell). Drives poster-fetch
    /// and card-mount virtualization (visible range + overscan).
    pub(crate) library_scroll: Arc<std::sync::Mutex<std::collections::HashMap<String, Arc<std::sync::Mutex<[f32; 4]>>>>>,
    /// Test seam: synchronous fake browse answers.
    pub(crate) library_fake: Option<Arc<LibraryFake>>,
    /// Marks landed (item id, played) — diagnostic/test record.
    pub(crate) jf_marks: Vec<(String, bool)>,
    /// Resume positions cleared by Remove from Continue (item ids,
    /// in order) — diagnostic/test record.
    pub(crate) jf_cleared_resume: Vec<String>,
    /// Link tab field + note (plain words when it cannot open).
    pub(crate) link_text: TextEdit,
    pub(crate) link_note: Option<String>,
    /// Sticky: media has been opened in this session (the player
    /// body owns the shell until Leave; see `player_open`).
    pub(crate) media_opened: bool,
    // -- files (local library) ---------------------------------------
    /// The Files page's open place (Library/Recent/folder).
    pub(crate) files_place: FilesPlace,
    /// Show open per place key (the Files page's inner page).
    pub(crate) files_open_shows: std::collections::HashMap<String, String>,
    /// The folder place's "show some" hidden-files expander.
    pub(crate) files_show_hidden: bool,
    /// Plain-words error banner text (Files page).
    pub(crate) files_error: Option<String>,
    /// Session scans by folder (Dart `_scans`).
    pub(crate) files_scans: std::collections::HashMap<String, crate::files::FolderScan>,
    /// In-flight scans: folder -> generation.
    pub(crate) files_scan_inflight: std::collections::HashMap<String, u64>,
    pub(crate) files_scan_gen: u64,
    pub(crate) files_scan_tx: Option<std::sync::mpsc::Sender<files::ScanLanding>>,
    pub(crate) files_scan_rx: Option<std::sync::mpsc::Receiver<files::ScanLanding>>,
    /// Test seam: synchronous fake scans by folder.
    pub(crate) files_scan_fake:
        Option<Arc<std::sync::Mutex<std::collections::HashMap<String, crate::files::FolderScan>>>>,
    /// Grouped library per place key (`_Library` cache).
    pub(crate) files_libs: std::collections::HashMap<String, starsync_core::library::LocalLibrary>,
    pub(crate) files_lib_dirty: bool,
    /// Device watch history for local files (persisted after setup).
    pub(crate) watch_store: crate::files::WatchStore,
    /// The thumbnail worker (created in `setup`; tests inject fakes).
    pub(crate) thumb_service: Option<crate::files::ThumbService>,
    /// Landed posters by file path.
    pub(crate) thumbs: std::collections::HashMap<String, files::ThumbEntry>,
    /// Poster requests queued/running (per path).
    pub(crate) thumbs_inflight: std::collections::HashSet<String>,
    /// The file-details subject's path (its poster is requested too).
    pub(crate) file_details_path: Option<String>,
    /// Local-only playback in flight (no room).
    pub(crate) local_play: Option<files::LocalPlay>,
    /// A local mpv open queued for the next poll.
    pub(crate) pending_local_open: Option<String>,
    /// Test seam: record local opens instead of opening mpv.
    pub(crate) local_open_fake: Option<Arc<std::sync::Mutex<Vec<String>>>>,
    /// This install's own file currently put up (tile playing state).
    pub(crate) now_playing_file: Option<String>,
    /// Show page season pick: None = unpicked (next's season);
    /// Some(None) = the absolute run; Some(Some(n)) = season n.
    pub(crate) files_season_pick: Option<Option<i32>>,
    // -- settings: jellyfin accounts ----------------------------------
    pub(crate) settings_jf_url: TextEdit,
    pub(crate) settings_jf_username: TextEdit,
    pub(crate) settings_jf_password: TextEdit,
    /// Plain-words note under the sign-in form (signing in…/signed
    /// in/failed), cleared when the form is edited.
    pub(crate) settings_jf_note: Option<String>,
    /// Sign-in job id awaiting its AuthEvent (UI sign-in only).
    pub(crate) jf_signin_pending: Option<u64>,
    /// Test seam: the next UI sign-in resolves with this instead of
    /// the worker service.
    pub(crate) jf_signin_fake: Option<Result<crate::jellyfin::client::AuthDone, crate::jellyfin::client::JellyfinError>>,
    // -- settings pages (8a) -------------------------------------------
    /// The open Settings page (Dart shell-owned `section`).
    pub(crate) settings_section: SettingsSection,
    /// Folded-under-"More" groups currently open, by fold id (Dart
    /// `SettingFold` starts closed).
    pub(crate) settings_open_folds: Vec<&'static str>,
    /// Last poll clock (seconds), stamped every `poll`; fold
    /// animations and other view-side tweens read it (the view fn
    /// gets no clock of its own).
    pub(crate) ui_clock: f64,
    /// Fold height animations in flight, by fold id (settings
    /// folds and player-panel folds share the namespace).
    pub(crate) fold_anims: std::collections::HashMap<&'static str, FoldAnim>,
    /// Measured natural heights of fold bodies, learned via
    /// `on_layout` so a closing/opening fold can clip to an
    /// explicit height mid-glide (Dart `AnimatedSize` behaviour).
    pub(crate) fold_measured: std::collections::HashMap<&'static str, f32>,
    /// `STARSYNC_NAME` when set: wins over the stored profile name
    /// in `profile_name` (documented precedence, pinned by tests).
    pub(crate) env_name: Option<String>,
    /// `STARSYNC_COLOR` when set and a valid wire colour: wins over
    /// the stored profile colour in hello.
    pub(crate) env_color: Option<String>,
    /// The hwdec Custom field's draft (committed to settings on edit).
    pub(crate) hwdec_custom_text: TextEdit,
    /// The config-address field's draft (committed when valid).
    pub(crate) config_address_text: TextEdit,
    // -- profile (Party → You) -----------------------------------------
    /// The profile name field's draft (committed trimmed on edit,
    /// pushed when it settles — Dart's 600 ms).
    pub(crate) party_name: TextEdit,
    /// The custom-colour hex field's draft.
    pub(crate) party_hex: TextEdit,
    /// The custom colour picker (hex field) is expanded.
    pub(crate) party_color_custom_open: bool,
    /// A plain-words error from the last picture pick.
    pub(crate) party_avatar_error: Option<String>,
    /// (value, wall-seconds deadline) of a name/colour push waiting
    /// to settle (Dart Profile's 600 ms / 250 ms timers).
    pub(crate) profile_pending_name: Option<(String, f64)>,
    pub(crate) profile_pending_color: Option<(String, f64)>,
    /// Your server port/password drafts + the password's show toggle.
    pub(crate) host_port_text: TextEdit,
    pub(crate) host_secret_text: TextEdit,
    pub(crate) host_secret_shown: bool,
    // -- avatars (own picture + member picture cache) -------------------
    /// Your decoded profile picture (refreshed when the stored
    /// base64 changes; keyed by [own_avatar_stamp]).
    pub(crate) own_avatar_image: Option<rune::Image>,
    pub(crate) own_avatar_stamp: String,
    /// Member pictures by content hash (bounded, Dart keep 32).
    pub(crate) member_avatars: std::collections::HashMap<String, rune::Image>,
    pub(crate) member_avatar_order: std::collections::VecDeque<String>,
    /// The picture fetch worker (created in `setup`).
    pub(crate) avatar_fetcher: Option<crate::state::avatars::AvatarFetcher>,
    /// In-flight picture fetches: generation -> hash.
    pub(crate) avatar_inflight: std::collections::HashMap<u64, String>,
    /// Hashes whose last fetch failed, with the wall instant.
    pub(crate) avatar_failed_at: std::collections::HashMap<String, std::time::Instant>,
    pub(crate) avatar_gen: u64,
    /// Test seam: synchronous fetch results drained before the
    /// worker's.
    pub(crate) avatar_fake_results: std::collections::VecDeque<(u64, Result<Vec<u8>, String>)>,
    // -- jellyfin sign-in flow (Library & accounts) ---------------------
    /// The add-server panel is open (Dart `JellyfinAccountsPanel._adding`).
    pub(crate) jf_adding: bool,
    /// The in-flight add/reconnect flow (Dart `JellyfinSignIn`).
    pub(crate) jf_flow: Option<JfFlow>,
    /// Flow generation counter (stale answers are dropped).
    pub(crate) jf_flow_gen: u64,
    /// Test seam: the next probe resolves with this synchronously.
    pub(crate) jf_probe_fake: Option<Result<crate::jellyfin::ProbeDoneData, crate::jellyfin::client::JellyfinError>>,
    /// Test seam: sign-in events drained before the worker's.
    pub(crate) jf_signin_fake_events: std::collections::VecDeque<crate::jellyfin::SignInEvent>,
    /// Sign-out awaiting its inline confirmation (server id).
    pub(crate) signout_confirm: Option<String>,
    /// yt-dlp as found at startup (Web links panel).
    pub(crate) ytdlp_path: Option<String>,
    pub(crate) ytdlp_version: Option<String>,
    /// A yt-dlp probe running on its thread (`--version` subprocess
    /// must not block a press handler); lands via `poll_ytdlp_probe`.
    pub(crate) ytdlp_probe_rx: Option<std::sync::mpsc::Receiver<(Option<String>, Option<String>)>>,
    /// Managed yt-dlp download in flight (its outcome lands here).
    pub(crate) ytdlp_download_rx: Option<std::sync::mpsc::Receiver<crate::media::ytdlp_download::DownloadOutcome>>,
    pub(crate) ytdlp_downloading: bool,
    pub(crate) ytdlp_last_error: Option<String>,
    pub(crate) ytdlp_update_toast_pending: bool,
    /// The Web links "Update now" press toasts the probe's result
    /// when it lands.
    pub(crate) ytdlp_probe_toast_pending: bool,
    /// The cookies summary line ("N cookies for …" / browser / none).
    pub(crate) cookies_summary: String,
    /// The browser-cookies dialog's browser pick (inline expander).
    pub(crate) cookies_browser_open: bool,
    pub(crate) cookies_browser_pick: String,
    pub(crate) cookies_profile_text: TextEdit,
    // -- diagnostics (Help & about) -------------------------------------
    /// The recent-log ring behind Copy diagnostics (redacted at
    /// push; fed by connection/sign-in/resolver/player error paths).
    pub(crate) diag_ring: diag::DiagRing,
    /// The on-disk log file (`<data dir>/logs/starsync.log`).
    pub(crate) diag_file: diag::DiagFile,
    /// The session-log uploader (`POST /l/<sid>/<token>` batches).
    pub(crate) diag_uploader: diag::DiagUploader,
    /// A mark (or leave) makes the next upload due at once.
    pub(crate) diag_force_flush: bool,
    /// The diag worker thread (batch POSTs + log-file appends off
    /// the UI thread); `None` until `setup` starts it (tests use
    /// the fake, or none — uploads then simply wait).
    pub(crate) diag_worker: Option<diag::DiagWorker>,
    /// The batch currently in flight on the worker, awaiting its
    /// result to settle (restore-on-refusal) in `poll`.
    pub(crate) diag_inflight: Option<diag::PendingBatch>,
    /// The Mark-a-problem note field.
    pub(crate) diag_note: TextEdit,
    /// The About licenses block is expanded.
    pub(crate) about_licenses_open: bool,
    /// Last connection label diagged (change detection in poll).
    pub(crate) last_conn_diag_label: String,
    // -- screenshots (8b) ----------------------------------------------
    /// The area-selection overlay over its frozen frame, if up.
    pub(crate) shot: Option<screenshots::ShotOverlayState>,
    /// Test seam: fixed frames `capture_shot` hands out instead of
    /// grabbing from mpv.
    pub(crate) shot_fake: Option<(screenshots::FrameData, Option<screenshots::FrameData>)>,
    /// Counter for grab temp files.
    pub(crate) shot_seq: u64,
    /// Test seam: screenshot folder override (else Pictures/Starsync).
    pub(crate) shot_folder_override: Option<std::path::PathBuf>,
    // -- AFK / window activity (8b) -------------------------------------
    /// The AFK watch (core `AfkWatch`); started lazily on the Tx
    /// clock's first stamp (setup has no Tx).
    pub(crate) afk: starsync_core::AfkWatch,
    pub(crate) afk_started: bool,
    /// Tx-clock ms of the last AFK tick (1 s cadence).
    pub(crate) afk_last_tick_ms: i64,
    /// Where the window stands for the notifier (Dart
    /// `Notifier.window`): focused/unfocused/minimised/hidden.
    pub(crate) window_activity: starsync_core::WindowActivity,
    /// Last `Tx::window_visible()` the poll saw (change detection).
    pub(crate) window_visible_track: Option<bool>,
    // -- notifier detectors (8b) ----------------------------------------
    /// Member errors already toasted (Dart `_memberErrors`).
    pub(crate) notice_member_errors: std::collections::HashMap<String, String>,
    /// Media ids seen held (PlaybackStarted needs held → playing).
    pub(crate) notice_seen_held: Vec<i64>,
    /// Media ids whose start already toasted.
    pub(crate) notice_started: Vec<i64>,
    /// System-notification pacing (Dart `SystemNotePacer`).
    pub(crate) system_pacer: crate::state::notify::SystemNotePacer,
    pub(crate) system_seq: u64,
    pub(crate) window_was_background: bool,
    // -- player layer (mini player, 8b) ---------------------------------
    /// The drawn player layer (Dart `_mode`); effective only while
    /// [`State::player_open`] (media up in a session).
    pub(crate) player_mode_field: PlayerMode,
    /// The next new media opens full (just joined / put up here).
    pub(crate) auto_full: bool,
    /// Last media id the layer logic saw (0 = none yet this connect).
    pub(crate) last_seen_media_id: i64,
    /// Mini top-left while dragging (body coords); None = snapped
    /// to `mini_corner`.
    pub(crate) mini_pos: Option<(f32, f32)>,
    /// Mini snap corner: (right, bottom); Dart starts bottom-right.
    pub(crate) mini_corner: (bool, bool),
    /// Grab offset inside the mini while dragging (set on Down).
    pub(crate) mini_grab: (f32, f32),
    /// A mini drag is live (Down seen, Up not yet): `mini_pos` only
    /// positions the mini while this holds (Dart `_drag` scope).
    pub(crate) mini_dragging: bool,
    /// The leave-server confirm (mini Esc, Dart `_confirmLeave`).
    pub(crate) leave_confirm_open: bool,
    /// The player's quick-chat box (Enter; Dart `_quickChatBox`).
    pub(crate) quick_chat_open: bool,
}

impl Default for State {
    fn default() -> Self {
        Self {
            session: None,
            paused: false,
            volume: 100.0,
            muted: false,
            rate: 1.0,
            position: 0.0,
            duration: 0.0,
            buffered: 0.0,
            hwdec: String::new(),
            hwdec_seen: String::new(),
            ao: String::new(),
            modifier: None,
            error: None,
            status: "0.0 / 0.0s · buffered 0.0s · hwdec: -".to_owned(),
            // 0 until the surface's on_layout reports: a stale
            // guessed size here fed the render fit at startup.
            video_size: (0.0, 0.0),
            last_sample: 0.0,
            sync: None,
            chat_count: 0,
            waker: None,
            audio_flag: false,
            sfx_test_intents: Vec::new(),
            identity: None,
            inject_link: None,
            inject_opener: None,
            settings: ConnectSettings::ephemeral(),
            home_address: TextEdit::new(""),
            home_password: TextEdit::new(""),
            home_name: TextEdit::new(""),
            offer: None,
            offer_source: None,
            clip_last_hash: None,
            clip_check_queued: false,
            clip_read_inflight: false,
            clip_checks_enabled: true,
            instance_guard: None,
            pending_out: Vec::new(),
            local_clip_mode: false,
            space: SpaceGesture::new(),
            space_down_clock: None,
            chat_open: false,
            chat_focus_pending: false,
            handoff: None,
            paste_read_inflight: false,
            show_activity: false,
            chat_seen: 0,
            chat_draft: TextEdit::new(""),
            swap_open: false,
            swap_url_text: TextEdit::new(""),
            relay_source: None,
            source_note: None,
            put_up_pending: None,
            probe_seq: 0,
            probe_url: None,
            link_relay: starsync_core::LinkRelay::Me,
            probe_mode: starsync_core::LinkRelay::Me,
            probe_from_library: false,
            link_other_ways: false,
            selected_member: None,
            members_open: false,
            name_prompt_open: false,
            whatsnew_open: false,
            name_prompt_text: TextEdit::new(""),
            name_prompt_focused: false,
            member_names: std::collections::HashMap::new(),
            member_names_event: -1,
            scrub_pos: None,
            live_scrub: None,
            cached_ranges: starsync_core::CachedRanges::default(),
            live_behind_cached: 0.0,
            live_top_cached: None,
            live_seek_now_cached: None,
            live_back_at_live_cached: false,
            seek_width: 0.0,
            last_pointer_at: None,
            last_pointer_pos: None,
            transport_visible: true,
            chapters: Vec::new(),
            tracks: Vec::new(),
            segments: Vec::new(),
            jf_adjacent: None,
            jf_adjacent_for: None,
            jf_adjacent_gen: 0,
            jf_adjacent_loading: false,
            jf_poster: None,
            art_fetcher: None,
            art_images: std::collections::HashMap::new(),
            art_bytes: std::collections::HashMap::new(),
            art_order: std::collections::VecDeque::new(),
            art_recv_inflight: std::collections::HashMap::new(),
            art_failed_at: std::collections::HashMap::new(),
            art_gen: 0,
            pending_art: None,
            art_send_jobs: std::collections::HashMap::new(),
            art_send_accum: std::collections::HashMap::new(),
            thumb_bytes: std::collections::HashMap::new(),
            jf_poster_for: None,
            pending_track_pick: None,
            more_menu_open: false,
            track_menu: None,
            chapters_menu_open: false,
            player_panel_open: false,
            panel_folded: vec!["troubleshooting", "over-video", "controls"],
            panel_last_section: "sound",
            timeline_hover: None,
            video_click: None,
            wheel_step_sum: 0.0,
            countdown_secs: None,
            start_media_id: None,
            start_started: false,
            skip_kind_seen: None,
            skip_announce_until: 0.0,
            skip_announce_active: false,
            queue_panel_open: false,
            queue_add_typing: false,
            queue_add_text: TextEdit::new(""),
            queue_add_seq: 1_000_000, // disjoint from swap-probe generations
            queue_add_pending: None,
            queue_add_note: None,
            probe_stash: Vec::new(),
            link_preview_seen_url: String::new(),
            link_preview_changed_at: -10.0,
            link_preview_seq: 2_000_000, // disjoint from swap/queue generations
            link_preview_url: String::new(),
            link_preview: None,
            link_preview_at_ms: 0,
            link_preview_loading: false,
            link_preview_inflight: false,
            preview_opener: None,
            link_menu_url: None,
            fullscreen: false,
            fullscreen_applied: false,
            jellyfin_accounts: Some(Arc::new(std::sync::Mutex::new(AccountsStore::ephemeral()))),
            jellyfin_service: None,
            jellyfin_prefs: Some(Arc::new(std::sync::Mutex::new(TrackPrefsStore::ephemeral()))),
            jf_auth_seq: 0,
            jf_link_seq: 0,
            jf_link_pending: None,
            tab: ShellTab::Library,
            join_open: false,
            toasts: ToastState::new(),
            sfx_player: None,
            pasteboard: Pasteboard::default(),
            join_address: TextEdit::new(""),
            join_port: TextEdit::new(""),
            join_password: TextEdit::new(""),
            join_error: None,
            recent_health: std::collections::HashMap::new(),
            health_prober: HealthProber::default(),
            health_fake: None,
            health_inflight: Vec::new(),
            health_next_poll: None,
            last_invite_uri: None,
            library_source: LibrarySource::Jellyfin,
            library_account: None,
            library_search: TextEdit::new(""),
            library_search_term: None,
            search_results: Vec::new(),
            search_loading: false,
            home: None,
            home_loading: false,
            home_error: None,
            home_server: None,
            details: None,
            jf_home_gen: 0,
            jf_search_gen: 0,
            jf_details_gen: 0,
            jf_episodes_gen: 0,
            jf_browse_gen: 0,
            browse_stack: vec![library::BrowseRoute::Home],
            jf_image_gen: 0,
            images: std::collections::HashMap::new(),
            image_order: std::collections::VecDeque::new(),
            image_inflight: std::collections::HashMap::new(),
            image_cache: Some(library::new_image_cache()),
            library_scroll: Arc::new(std::sync::Mutex::new(std::collections::HashMap::new())),
            library_fake: None,
            jf_marks: Vec::new(),
            jf_cleared_resume: Vec::new(),
            link_text: TextEdit::new(""),
            link_note: None,
            media_opened: false,
            files_place: FilesPlace::default(),
            files_open_shows: std::collections::HashMap::new(),
            files_show_hidden: false,
            files_error: None,
            files_scans: std::collections::HashMap::new(),
            files_scan_inflight: std::collections::HashMap::new(),
            files_scan_gen: 0,
            files_scan_tx: None,
            files_scan_rx: None,
            files_scan_fake: None,
            files_libs: std::collections::HashMap::new(),
            files_lib_dirty: true,
            watch_store: crate::files::WatchStore::ephemeral(),
            thumb_service: None,
            thumbs: std::collections::HashMap::new(),
            thumbs_inflight: std::collections::HashSet::new(),
            file_details_path: None,
            local_play: None,
            pending_local_open: None,
            local_open_fake: None,
            now_playing_file: None,
            files_season_pick: None,
            settings_jf_url: TextEdit::new(""),
            settings_jf_username: TextEdit::new(""),
            settings_jf_password: TextEdit::new(""),
            settings_jf_note: None,
            jf_signin_pending: None,
            jf_signin_fake: None,
            settings_section: SettingsSection::Player,
            settings_open_folds: Vec::new(),
            ui_clock: 0.0,
            fold_anims: std::collections::HashMap::new(),
            fold_measured: std::collections::HashMap::new(),
            env_name: None,
            env_color: None,
            hwdec_custom_text: TextEdit::new(""),
            config_address_text: TextEdit::new(""),
            party_name: TextEdit::new(""),
            party_hex: TextEdit::new(""),
            party_color_custom_open: false,
            party_avatar_error: None,
            profile_pending_name: None,
            profile_pending_color: None,
            host_port_text: TextEdit::new(""),
            host_secret_text: TextEdit::new(""),
            host_secret_shown: false,
            own_avatar_image: None,
            own_avatar_stamp: String::new(),
            member_avatars: std::collections::HashMap::new(),
            member_avatar_order: std::collections::VecDeque::new(),
            avatar_fetcher: None,
            avatar_inflight: std::collections::HashMap::new(),
            avatar_failed_at: std::collections::HashMap::new(),
            avatar_gen: 0,
            avatar_fake_results: std::collections::VecDeque::new(),
            jf_adding: false,
            jf_flow: None,
            jf_flow_gen: 0,
            jf_probe_fake: None,
            jf_signin_fake_events: std::collections::VecDeque::new(),
            signout_confirm: None,
            ytdlp_path: None,
            ytdlp_version: None,
            ytdlp_probe_rx: None,
            ytdlp_download_rx: None,
            ytdlp_downloading: false,
            ytdlp_last_error: None,
            ytdlp_update_toast_pending: false,
            ytdlp_probe_toast_pending: false,
            cookies_summary: String::new(),
            cookies_browser_open: false,
            cookies_browser_pick: String::new(),
            cookies_profile_text: TextEdit::new(""),
            diag_ring: diag::DiagRing::new(),
            diag_file: diag::DiagFile::none(),
            diag_uploader: diag::DiagUploader::new(format!(
                "Starsync {} on linux",
                crate::sync::APP_VERSION
            )),
            diag_force_flush: false,
            diag_worker: None,
            diag_inflight: None,
            diag_note: TextEdit::new(""),
            about_licenses_open: false,
            last_conn_diag_label: String::new(),
            shot: None,
            shot_fake: None,
            shot_seq: 0,
            shot_folder_override: None,
            afk: starsync_core::AfkWatch::new(0),
            afk_started: false,
            afk_last_tick_ms: 0,
            window_activity: starsync_core::WindowActivity::Focused,
            window_visible_track: None,
            notice_member_errors: std::collections::HashMap::new(),
            notice_seen_held: Vec::new(),
            notice_started: Vec::new(),
            system_pacer: crate::state::notify::SystemNotePacer::default(),
            system_seq: 0,
            window_was_background: false,
            player_mode_field: PlayerMode::Full,
            auto_full: false,
            last_seen_media_id: 0,
            mini_pos: None,
            mini_corner: (true, true),
            mini_grab: (0.0, 0.0),
            mini_dragging: false,
            leave_confirm_open: false,
            quick_chat_open: false,
        }
    }
}

/// Resolve the system yt-dlp and read its `--version` first line
/// (`(path, version)`; both `None` when absent). Runs on the probe
/// thread — the subprocess blocks until it exits.
fn probe_ytdlp() -> (Option<String>, Option<String>) {
    // Precedence: env > managed > PATH (media::ytdlp::locate_binary).
    let exe = crate::media::ytdlp::locate_binary();
    match exe {
        Some(exe) => {
            let path = exe.to_string_lossy().into_owned();
            let version = std::process::Command::new(&exe)
                .arg("--version")
                .stdin(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .output()
                .ok()
                .and_then(|out| String::from_utf8(out.stdout).ok())
                .map(|text| text.trim().lines().next().unwrap_or("").trim().to_owned())
                .filter(|v| !v.is_empty());
            (Some(path), version)
        }
        None => (None, None),
    }
}

/// `host:port` as typed (IPv6 in brackets); a bare host means the
/// invite-link default port. `None` for an empty/unusable address.
pub(crate) fn parse_address(text: &str) -> Option<(String, u16)> {
    let text = text.trim();
    if text.is_empty() {
        return None;
    }
    if let Some(rest) = text.strip_prefix('[') {
        let close = rest.find(']')?;
        let host = &rest[..close];
        if host.is_empty() {
            return None;
        }
        let after = &rest[close + 1..];
        if after.is_empty() {
            return Some((host.to_owned(), starsync_core::invite::DEFAULT_INVITE_PORT));
        }
        let port: u16 = after.strip_prefix(':')?.trim().parse().ok()?;
        if port == 0 {
            return None;
        }
        return Some((host.to_owned(), port));
    }
    match text.rsplit_once(':') {
        Some((host, port)) if !host.trim().is_empty() => {
            if let Ok(port) = port.trim().parse::<u16>() {
                if port == 0 {
                    return None;
                }
                return Some((host.trim().to_owned(), port));
            }
            Some((text.to_owned(), starsync_core::invite::DEFAULT_INVITE_PORT))
        }
        _ => Some((text.to_owned(), starsync_core::invite::DEFAULT_INVITE_PORT)),
    }
}

/// `host:port` split for the join address field (Dart `addressIn`):
/// only when an explicit valid port is present; the host keeps its
/// brackets for IPv6. A bare host is `None` (no split to do).
pub(crate) fn split_host_port(text: &str) -> Option<(String, u16)> {
    let text = text.trim();
    if let Some(rest) = text.strip_prefix('[') {
        let close = rest.find(']')?;
        let host = &text[..close + 2];
        let port: u16 = text[close + 2..].strip_prefix(':')?.trim().parse().ok()?;
        if port == 0 || host.len() <= 2 {
            return None;
        }
        return Some((host.to_owned(), port));
    }
    let (host, port) = text.rsplit_once(':')?;
    if host.trim().is_empty() || host.contains(':') {
        return None;
    }
    let port: u16 = port.trim().parse().ok()?;
    if port == 0 {
        return None;
    }
    Some((host.trim().to_owned(), port))
}

/// The file name of [path] (Dart `file.uri.pathSegments.last`):
/// after the last slash, else the whole text.
pub(crate) fn file_name_of(path: &str) -> String {
    let tail = path.rsplit(['/', '\\']).next().unwrap_or(path);
    if tail.is_empty() {
        path.to_owned()
    } else {
        tail.to_owned()
    }
}

/// A direct link's display name when no title came back (the
/// coordinator's swap_url tail rule).
fn link_swap_name(url: &str) -> String {
    let tail = url
        .split(['?', '#'])
        .next()
        .unwrap_or(url)
        .rsplit('/')
        .next()
        .unwrap_or("");
    if tail.is_empty() {
        url.to_owned()
    } else {
        tail.to_owned()
    }
}

/// The serve spec for a claimed origin (the app side of a
/// coordinator Start): a file reads locally; a link's tracks read
/// over HTTP ranges (their headers never leave this machine).
fn serve_spec(
    origin: &starsync_core::MediaOrigin,
    name: &str,
    duration: f64,
    host: &str,
    port: u16,
    token: &str,
) -> ServeSpec {
    use starsync_core::MediaOrigin;
    use crate::media::{relay_source::TrackSource, pieces::PieceReader};
    let tracks = match origin {
        MediaOrigin::File { path } => vec![ServeTrack {
            kind: String::new(),
            source: TrackSource::Bytes(std::sync::Arc::new(LocalFileSource::new(path))),
        }],
        MediaOrigin::Link { tracks, .. } => tracks
            .iter()
            .map(|t| ServeTrack {
                kind: t.kind.clone(),
                // known_size is swap metadata only; the source
                // re-probes the authoritative length for its info
                // (Dart HttpRelayBytes.size), exactly as at swap.
                source: match &t.pieces {
                    Some(pieces) => TrackSource::Pieces(Arc::new(PieceReader::new(
                        pieces.clone(), t.url.clone(), t.headers.clone(),
                    ))),
                    None => TrackSource::Bytes(Arc::new(HttpRangeSource::with_chunk(
                        t.url.clone(), t.headers.clone(), t.chunk_size,
                    ))),
                },
            })
            .collect(),
        // Pending fills the track after the own-account resolve.
        MediaOrigin::Jellyfin { .. } => Vec::new(),
    };
    ServeSpec {
        host: host.to_owned(),
        port,
        token: token.to_owned(),
        name: name.to_owned(),
        duration,
        tracks,
    }
}

impl State {
    /// The session screen shows while online (or reconnecting after
    /// having been online) and in local-clip mode; home shows while
    /// closed/connecting/refused so retry/cancel stay reachable.
    pub(crate) fn in_session(&self) -> bool {
        if self.local_clip_mode && self.sync.is_none() {
            return true;
        }
        match &self.sync {
            Some(side) => side.conn.state().online() || side.conn.state().retrying(),
            None => false,
        }
    }

    /// Media is up in a session (or a local clip plays): the player
    /// layer exists (full, mini or closed — Dart `_mode`).
    /// Connected-but-idle browses the Library (Dart shows its
    /// player layer only once media is up).
    pub(crate) fn player_open(&self) -> bool {
        self.local_clip_mode || (self.in_session() && self.media_opened)
    }

    /// The drawn layer mode (None when no media is up).
    pub(crate) fn player_mode(&self) -> PlayerMode {
        if self.player_open() {
            self.player_mode_field
        } else {
            PlayerMode::None
        }
    }

    /// The player is drawn somewhere (full body or mini corner).
    pub(crate) fn player_showing(&self) -> bool {
        self.player_mode() != PlayerMode::None
    }

    /// A strip tab press (Dart `_selectTab`): switching tabs while
    /// the player fills the window shrinks it to the mini player.
    pub(crate) fn select_tab(&mut self, tab: ShellTab) {
        self.tab = tab;
        if self.player_mode() == PlayerMode::Full {
            self.player_mode_field = PlayerMode::Mini;
        }
    }

    /// Expand the mini player to fill the body (Dart `_expand`).
    pub(crate) fn expand_player(&mut self) {
        if self.player_open() {
            self.player_mode_field = PlayerMode::Full;
        }
    }

    /// Shrink the full player to the mini (Dart `_collapse`, minus
    /// its fullscreen exit — Esc exits fullscreen first).
    pub(crate) fn collapse_player(&mut self) {
        if self.player_mode() == PlayerMode::Full {
            self.player_mode_field = PlayerMode::Mini;
        }
    }

    /// The mini player's × (Dart `_closePlayer`): out (stay in the
    /// server, nobody waits for you — `closed`) and the player
    /// closes. Local-only playback stops instead (no server here).
    pub(crate) fn close_player(&mut self) {
        if self.local_play.is_some() && self.sync.is_none() {
            self.leave_local_playback();
            self.player_mode_field = PlayerMode::None;
            return;
        }
        if let Some(side) = &mut self.sync {
            if !side.coord.own_presence().is_out() && side.coord.last_state().is_some() {
                let msgs = side.coord.set_out_self(Some(starsync_core::PresenceReason::Closed));
                self.send_msgs(msgs);
            }
        }
        self.player_mode_field = PlayerMode::None;
    }

    /// Mini Esc (Dart `_confirmLeave`): a friend's server asks
    /// first; local-only playback just closes.
    pub(crate) fn mini_escape(&mut self) {
        if self.local_play.is_some() && self.sync.is_none() {
            self.close_player();
        } else if self.sync.is_some() {
            self.leave_confirm_open = true;
        }
    }

    pub(crate) fn cancel_leave_confirm(&mut self) {
        self.leave_confirm_open = false;
    }

    pub(crate) fn confirm_leave(&mut self) {
        self.leave_confirm_open = false;
        self.leave_session();
    }

    /// Per-poll layer following (Dart's media effect): new media
    /// opens full right after joining or a put-up of ours, else
    /// mini when the player was closed; a media already showing
    /// stays where it is.
    pub(crate) fn poll_player_media(&mut self) -> bool {
        let Some(side) = &self.sync else { return false };
        let Some(state) = side.coord.last_state() else { return false };
        if state.media.is_none() {
            return false;
        }
        let media_id = state.media_id;
        if media_id == 0 || media_id == self.last_seen_media_id {
            return false;
        }
        let first = self.last_seen_media_id == 0;
        self.last_seen_media_id = media_id;
        let own = side.coord.own_member_id();
        let swap_by_self = state
            .media
            .as_ref()
            .and_then(|m| m.swap_by.as_deref())
            .is_some_and(|by| by == own && !own.is_empty());
        if self.auto_full || first || swap_by_self {
            self.player_mode_field = PlayerMode::Full;
        } else if self.player_mode_field == PlayerMode::None {
            self.player_mode_field = PlayerMode::Mini;
        }
        self.auto_full = false;
        true
    }

    /// Mini drag: pointer down inside the mini (element-local).
    /// Dart's `_drag` lives only between pan start and end; the
    /// resting position always derives from the snapped corner, so
    /// chat/details changes re-snap it (a stored drag position used
    /// to freeze the mini against the old body width).
    pub(crate) fn mini_drag_down(&mut self, x: f32, y: f32) {
        self.mini_grab = (x, y);
        self.mini_dragging = true;
    }

    /// Mini drag move (window coords), clamped to the body.
    pub(crate) fn mini_drag_move(&mut self, window_x: f32, window_y: f32, body_w: f32, body_h: f32) {
        if !self.mini_dragging {
            return;
        }
        let w = MINI_W.min(body_w.max(0.0));
        let h = MINI_H.min(body_h.max(0.0));
        let x = (window_x - self.mini_grab.0).clamp(0.0, (body_w - w).max(0.0));
        let y = (window_y - self.mini_grab.1).clamp(0.0, (body_h - h).max(0.0));
        self.mini_pos = Some((x, y));
    }

    /// Mini drag end (Dart `onPanEnd`): snap to the corner nearest
    /// the mini's centre.
    pub(crate) fn mini_drag_end(&mut self, body_w: f32, body_h: f32) {
        self.mini_dragging = false;
        if let Some((x, y)) = self.mini_pos.take() {
            let w = MINI_W.min(body_w.max(0.0));
            let h = MINI_H.min(body_h.max(0.0));
            self.mini_corner = (x + w / 2.0 >= body_w / 2.0, y + h / 2.0 >= body_h / 2.0);
        }
    }

    /// The mini's snapped position in a body of `body_w`×`body_h`
    /// (Dart `_cornerPos`, margin 16).
    pub(crate) fn mini_snapped_pos(&self, body_w: f32, body_h: f32) -> (f32, f32) {
        let w = MINI_W.min(body_w.max(0.0));
        let h = MINI_H.min(body_h.max(0.0));
        let x = if self.mini_corner.0 {
            (body_w - w - MINI_MARGIN).max(0.0)
        } else {
            MINI_MARGIN.min((body_w - w).max(0.0))
        };
        let y = if self.mini_corner.1 {
            (body_h - h - MINI_MARGIN).max(0.0)
        } else {
            MINI_MARGIN.min((body_h - h).max(0.0))
        };
        (x, y)
    }

    pub(crate) fn toggle_join_popover(&mut self) {
        self.join_open = !self.join_open;
    }

    pub(crate) fn close_join_popover(&mut self) {
        self.join_open = false;
    }

    /// Show a plain text toast at the given `Tx::clock` instant
    /// (seconds; the shell poll expires it on the same clock).
    pub(crate) fn show_toast_at(&mut self, now: f64, text: impl Into<String>) {
        self.toasts.show_text(text, now);
    }

    /// Expire the current toast on the caller clock; schedule the
    /// wake at its expiry so the pill comes down without a frame
    /// source. An expiry marks the commit animated so the pill's
    /// exit fade plays (leaf-ui/runebooru pattern).
    pub(crate) fn poll_toasts(&mut self, now: f64, tx: &mut Tx) -> bool {
        match self.toasts.poll(now) {
            ToastPoll::Idle => false,
            ToastPoll::Expired => {
                tx.animated();
                true
            }
            ToastPoll::Pending(left) => {
                tx.wake_after(std::time::Duration::from_secs_f64(left.clamp(0.01, 2.0)));
                false
            }
        }
    }

    /// Drain single-instance handoffs (a second start's invite or
    /// bare focus request): raise the window and offer the link
    /// (Dart `InstanceLock.handoffs` → `focus` + `fromArgs`). Keeps
    /// a 250 ms wake while listening so the next line lands promptly
    /// even from an idle shell.
    pub(crate) fn poll_instance(&mut self, tx: &mut Tx) -> bool {
        let Some(guard) = &mut self.instance_guard else {
            return false;
        };
        if !guard.listening() {
            return false;
        }
        tx.wake_after(std::time::Duration::from_millis(250));
        let lines = guard.poll_lines();
        let mut changed = false;
        for line in lines {
            tx.focus_window("main");
            let line = line.trim();
            if line.is_empty() {
                self.diag("single-instance: focus handoff (no invite)");
                eprintln!("starsync: single-instance handoff (focus only)");
                changed = true;
                continue;
            }
            match InviteLink::parse(line) {
                Some(link) => {
                    eprintln!("starsync: forwarded invite offer for {}", link.address());
                    self.diag(&format!(
                        "single-instance: forwarded invite {}",
                        link.address()
                    ));
                    self.try_offer(link, OfferSource::Link);
                    changed = true;
                }
                None => {
                    self.diag("single-instance: unparseable handoff dropped");
                }
            }
        }
        changed
    }

    /// Settle finished clipboard work (leaf-pasteboard worker jobs).
    pub(crate) fn poll_pasteboard(&mut self, tx: &mut Tx) -> bool {
        let mut board = std::mem::replace(&mut self.pasteboard, Pasteboard::default());
        let changed = board.poll(self, tx);
        self.pasteboard = board;
        changed
    }

    /// Queue outbound frames from a handler; `poll` flushes them.
    pub(crate) fn send_msgs(&mut self, msgs: Vec<ClientMsg>) {
        self.pending_out.extend(msgs);
    }

    /// Prefill the home fields from the persisted last-used values.
    pub(crate) fn prefill_from_settings(&mut self) {
        self.home_name = TextEdit::new(&self.settings.name.clone());
        self.home_address = TextEdit::new(&self.settings.address.clone());
        self.home_password = TextEdit::new(&self.settings.password.clone());
    }

    /// Start connecting with an explicit link (production handlers
    /// build a `WsLink` and route here via `connect_from_home`).
    pub(crate) fn begin_connect_with(
        &mut self,
        params: ConnectParams,
        link: Box<dyn Link>,
        waker: Waker,
    ) {
        // Joining a room ends any local-only playback (checkpointed).
        if self.local_play.is_some() {
            self.checkpoint_local();
            self.local_play = None;
            self.pending_local_open = None;
            self.local_clip_mode = false;
            self.session = None;
        }
        let identity = self
            .identity
            .take()
            .unwrap_or_else(IdentityStore::ephemeral);
        let audio = self.audio_flag;
        let mut opener: Box<dyn MediaOpener> = match self.inject_opener.take() {
            Some(opener) => opener,
            None => Box::new(crate::media::YtDlpResolver::new(waker.clone())),
        };
        // Settings → Library & accounts → Web links cookies ride
        // every resolver this connect builds (the env
        // STARSYNC_YTDLP_COOKIES stands until a setting replaces it).
        {
            let file = self.settings.ytdlp_cookies_file.trim();
            let file = (!file.is_empty() && std::path::Path::new(file).is_file())
                .then(|| std::path::PathBuf::from(file));
            let browser = self.settings.ytdlp_cookies_browser.trim();
            let browser = (!browser.is_empty()).then(|| {
                let profile = self.settings.ytdlp_cookies_profile.trim();
                if profile.is_empty() {
                    browser.to_owned()
                } else {
                    format!("{browser}:{profile}")
                }
            });
            opener.set_cookies(file, browser);
        }
        let jellyfin = self.jellyfin_service.clone().map(|service| {
            JellyfinPlayback::new(
                service,
                self.jellyfin_accounts
                    .clone()
                    .unwrap_or_else(|| Arc::new(std::sync::Mutex::new(AccountsStore::ephemeral()))),
                self.jellyfin_prefs
                    .clone()
                    .unwrap_or_else(|| Arc::new(std::sync::Mutex::new(TrackPrefsStore::ephemeral()))),
            )
        });
        let mut side = SyncSide {
            link,
            conn: Connection::new(params, identity),
            coord: Coordinator::new(),
            waker,
            audio,
            opener,
            jellyfin,
        };
        // Hello carries the stored profile (name rides ConnectParams;
        // picture + colour here, like Dart's every-hello profile) and
        // the coordinator starts from the stored auto-advance.
        side.conn
            .set_hello_profile(&self.hello_avatar(), Some(self.hello_color()));
        side.coord.set_auto_advance(self.settings.auto_advance);
        if let Some(params) = side.conn.params() {
            self.diag(&format!("connecting to {}:{} as {}", params.host, params.port, params.name));
        }
        let now = crate::sync::now_ms();
        for intent in side.conn.begin(now) {
            apply_conn_intent(&mut side, intent);
        }
        // A fresh watch per connection epoch (Dart constructs
        // AfkWatch with its coordinator); the Tx-clock domain is
        // re-stamped lazily by the first input/tick.
        self.afk_started = false;
        self.afk_last_tick_ms = 0;
        self.last_seen_media_id = 0;
        self.auto_full = true;
        self.player_mode_field = PlayerMode::Full;
        self.leave_confirm_open = false;
        // StatusWatch reset (Dart `reset` on a new session).
        self.notice_seen_held.clear();
        self.notice_started.clear();
        self.notice_member_errors.clear();
        self.sync = Some(side);
        self.refresh_resolve_capability();
        self.offer = None;
        refresh_status(self);
    }

    /// The home Connect button: parse the fields, persist them as
    /// last-used + newest recent, and dial. No usable address: the
    /// status line stays as it is (nothing dials).
    pub(crate) fn connect_from_home(&mut self) {
        let Some((host, port)) = parse_address(&self.home_address.text) else {
            return;
        };
        let name = self.home_name.text.trim();
        let name = if name.is_empty() {
            "Rune".to_owned()
        } else {
            name.to_owned()
        };
        let address = self.home_address.text.trim().to_owned();
        let password = self.home_password.text.clone();
        self.settings.record(&name, &address, &password);
        let params = ConnectParams {
            host,
            port,
            secret: password,
            name,
        };
        let waker = self
            .waker
            .clone()
            .unwrap_or_else(|| Arc::new(|| {}) as Waker);
        let link: Box<dyn Link> = match self.inject_link.take() {
            Some(link) => link,
            None => Box::new(crate::sync::link::WsLink::new(waker.clone())),
        };
        self.begin_connect_with(params, link, waker);
    }

    /// "Retry" after a refusal: the connection schedules its next
    /// attempt (Dart `retry`); `poll`/`tick` dials when it comes due.
    pub(crate) fn retry_connect(&mut self) {
        if let Some(side) = &mut self.sync {
            let now = crate::sync::now_ms();
            for intent in side.conn.retry(now) {
                apply_conn_intent(side, intent);
            }
        }
        refresh_status(self);
    }

    /// Cancel while connecting: drop the socket and the sync side,
    /// back to a clean home form (fields keep what was typed).
    pub(crate) fn cancel_connect(&mut self) {
        self.stop_source();
        if let Some(mut side) = self.sync.take() {
            for intent in side.conn.cancel() {
                apply_conn_intent(&mut side, intent);
            }
            self.identity = Some(side.conn.identity().clone());
        }
        refresh_status(self);
    }

    /// Leave the session: `bye` goes out now, the socket drops, the
    /// home fields come back prefilled with where we were.
    pub(crate) fn leave_session(&mut self) {
        // Session-log upload: what waits goes now (best effort).
        self.flush_diag_now();
        self.stop_source();
        if self.local_play.is_some() {
            self.checkpoint_local();
            self.local_play = None;
            self.pending_local_open = None;
        }
        self.now_playing_file = None;
        let Some(mut side) = self.sync.take() else {
            self.local_clip_mode = false;
            self.media_opened = false;
            self.tab = ShellTab::Library;
            return;
        };
        // The Jellyfin reporter's Stopped goes out on leave (Dart
        // stops it on swap/leave/close): enqueue it from the
        // sampled position before the side drops.
        if let Some(jf) = &mut side.jellyfin {
            let (aid, sid) = self
                .session
                .as_ref()
                .map_or((None, None), |s| s.current_track_ids());
            jf.stop_for_leave(PlayerSnapshot {
                position: self.position,
                paused: self.paused,
                aid,
                sid,
            });
        }
        for msg in side.coord.leave() {
            side.link.send(&msg);
        }
        for intent in side.conn.cancel() {
            apply_conn_intent(&mut side, intent);
        }
        self.identity = Some(side.conn.identity().clone());
        if let Some(params) = side.conn.params() {
            let address = if params.host.contains(':') {
                format!("[{}]:{}", params.host, params.port)
            } else {
                format!("{}:{}", params.host, params.port)
            };
            self.home_address = TextEdit::new(&address);
            self.home_password = TextEdit::new(&params.secret);
            self.home_name = TextEdit::new(&params.name);
        }
        self.pending_out.clear();
        self.chat_count = 0;
        self.chat_open = false;
        self.chat_seen = 0;
        self.selected_member = None;
        self.swap_open = false;
        self.scrub_pos = None;
        self.space_cancel();
        self.local_clip_mode = false;
        self.media_opened = false;
        self.details = None;
        self.tab = ShellTab::Library;
        self.join_open = false;
        refresh_status(self);
    }

    /// A cold-start invite link arrived: show the offer card (the
    /// fields are only prefilled on Join).
    pub(crate) fn offer_invite(&mut self, link: InviteLink) {
        self.try_offer(link, OfferSource::Link);
    }

    /// Whether [link] points at our own would-be server: this port
    /// has no embedded hosting yet, so the Dart `YourServer.isOwn`
    /// loopback arm maps to loopback at the stored host port
    /// (settings.host_port — where `Invite` would share). A
    /// loopback link at any other port is someone else's local
    /// server and is offered normally.
    fn is_own_link(&self, link: &InviteLink) -> bool {
        let local = matches!(link.host.to_ascii_lowercase().as_str(), "localhost" | "127.0.0.1" | "::1");
        local && self.settings.host_port.trim().parse::<u16>().ok() == Some(link.port)
    }

    /// Offer [link] unless Dart's `JoinOffers._offer` suppresses it:
    /// our own server, the server we are currently in
    /// (`navigation.place == friend && address == host:port`), or
    /// the link already on offer. Returns whether it was offered.
    pub(crate) fn try_offer(&mut self, link: InviteLink, source: OfferSource) -> bool {
        if self.is_own_link(&link) {
            return false;
        }
        let current = self
            .sync
            .as_ref()
            .and_then(|side| side.conn.params())
            .map(|p| (p.host.to_ascii_lowercase(), p.port));
        if current.is_some_and(|(host, port)| host == link.host.to_ascii_lowercase() && port == link.port) {
            return false;
        }
        if self.offer.as_ref().is_some_and(|shown| *shown == link) {
            return false;
        }
        self.offer = Some(link);
        self.offer_source = Some(source);
        true
    }

    /// The clipboard's text at startup/focus (Dart
    /// `JoinOffers.fromClipboard`): marked seen by hash first (the
    /// same text is never parsed twice), then offered unless its
    /// fingerprint was already asked about. Nothing here logs what
    /// the clipboard holds.
    pub(crate) fn offer_from_clipboard_text(&mut self, text: &str) -> bool {
        if text.is_empty() {
            return false;
        }
        let hash = clip_text_hash(text);
        if self.clip_last_hash == Some(hash) {
            return false;
        }
        self.clip_last_hash = Some(hash);
        let Some(link) = starsync_core::invite_in(text) else {
            return false;
        };
        if self.settings.seen_invite(&starsync_core::invite_fingerprint(&link)) {
            return false;
        }
        self.try_offer(link, OfferSource::Clipboard)
    }

    /// This app put [text] on the clipboard (Copy invite): never
    /// offered back to it (Dart `JoinOffers.copied`).
    pub(crate) fn note_clipboard_copied(&mut self, text: &str) {
        self.clip_last_hash = Some(clip_text_hash(text));
    }

    /// Queue a clipboard invite check (startup / focus gain). The
    /// read itself starts in `poll_clipboard_offer_check`, which
    /// owns a `Tx` (Dart reads on `WindowActivity.focused` and once
    /// after `runApp`).
    pub(crate) fn request_clipboard_offer_check(&mut self) {
        if self.clip_checks_enabled && !self.clip_read_inflight {
            self.clip_check_queued = true;
        }
    }

    /// Start a queued clipboard check via `Tx::read_clipboard`
    /// (pin API: callback delivers `ClipboardContent` off the event
    /// thread; empty clipboard answers empty). One in flight max.
    pub(crate) fn poll_clipboard_offer_check(&mut self, tx: &mut Tx) -> bool {
        if !self.clip_check_queued || self.clip_read_inflight {
            return false;
        }
        self.clip_check_queued = false;
        self.clip_read_inflight = true;
        self.diag("clipboard read requested (offer check)");
        tx.read_clipboard(|s: &mut State, content, _tx| {
            s.clip_read_inflight = false;
            let text = content.text().to_owned();
            s.diag(&format!(
                "clipboard read result (offer check): {} chars, {} files",
                text.chars().count(),
                content.files().len()
            ));
            s.offer_from_clipboard_text(&text);
        });
        true
    }

    /// Join from the offer card: prefill the join fields from the
    /// link (password else the stored recent's, Dart accept()), open
    /// the popover so a refusal lands in its card, and dial. The
    /// popover closes itself on arrival (`poll_health`).
    pub(crate) fn join_offer(&mut self) {
        let Some(link) = self.offer.take() else {
            return;
        };
        self.offer_source = None;
        // Joining remembers the fingerprint for either source
        // (Dart `accept`): the same invite is not offered again.
        self.settings
            .remember_invite(&starsync_core::invite_fingerprint(&link));
        let host = if link.host.contains(':') {
            format!("[{}]", link.host)
        } else {
            link.host.clone()
        };
        self.join_address = TextEdit::new(&host);
        self.join_port = TextEdit::new(link.port.to_string());
        let password = match &link.password {
            Some(password) if !password.is_empty() => password.clone(),
            _ => self
                .settings
                .recents
                .iter()
                .find(|r| parse_address(&r.address).is_some_and(|(h, p)| h == link.host && p == link.port))
                .map(|r| r.password.clone())
                .unwrap_or_default(),
        };
        self.join_password = TextEdit::new(&password);
        self.join_open = true;
        self.connect_from_join();
    }

    pub(crate) fn dismiss_offer(&mut self) {
        // Not now: a clipboard invite is not offered again; a
        // clicked-link offer stays offerable (Dart `dismiss`).
        if self.offer_source == Some(OfferSource::Clipboard) {
            if let Some(link) = &self.offer {
                let fingerprint = starsync_core::invite_fingerprint(link);
                self.settings.remember_invite(&fingerprint);
            }
        }
        self.offer = None;
        self.offer_source = None;
    }

    // -- join popover --------------------------------------------------

    /// The name a dial would carry, if one is already known.
    /// Precedence (pinned by tests): `STARSYNC_NAME` (env, when set)
    /// > the stored profile name > the typed home name.
    pub(crate) fn stored_name(&self) -> Option<String> {
        if let Some(env) = self.env_name.as_deref().map(str::trim).filter(|v| !v.is_empty()) {
            return Some(env.chars().take(32).collect());
        }
        let name = self.settings.name.trim();
        if !name.is_empty() {
            return Some(name.to_owned());
        }
        let name = self.home_name.text.trim();
        if !name.is_empty() {
            return Some(name.to_owned());
        }
        None
    }

    /// The display name for a dial: [`Self::stored_name`], else
    /// "Rune" (Dart's default; the join card itself has no name
    /// field — D17). A first join with no stored name is asked
    /// first (`connect_from_join`'s prompt gate), so the fallback
    /// only serves non-dial displays.
    pub(crate) fn profile_name(&self) -> String {
        self.stored_name().unwrap_or_else(|| "Rune".to_owned())
    }

    /// The name to offer someone who has none yet (Dart
    /// `suggestedName`, identity.dart:106-112): the computer's user
    /// name (USER, else USERNAME), first letter capitalised, capped
    /// at 32; empty for root/blank.
    pub(crate) fn suggested_name() -> String {
        let raw = std::env::var("USER")
            .ok()
            .filter(|v| !v.trim().is_empty())
            .or_else(|| std::env::var("USERNAME").ok())
            .unwrap_or_default();
        let raw = raw.trim();
        if raw.is_empty() || raw == "root" {
            return String::new();
        }
        let capped: String = raw.chars().take(32).collect();
        let mut chars = capped.chars();
        match chars.next() {
            Some(first) => first.to_uppercase().collect::<String>() + chars.as_str(),
            None => String::new(),
        }
    }

    /// Name prompt OK: save the name and continue the waiting join
    /// (`connect_from_join` re-runs its gate and dials).
    pub(crate) fn name_prompt_ok(&mut self) {
        let name = self.name_prompt_text.text.trim().to_owned();
        if name.is_empty() {
            return;
        }
        self.settings.set_profile_name(&name);
        self.name_prompt_open = false;
        self.name_prompt_focused = false;
        self.connect_from_join();
    }

    /// The bundled release notes (docs/CHANGELOG.md at build time;
    /// the manifest fetch is updater-deferred).
    pub(crate) fn whats_new_notes() -> &'static str {
        include_str!("../../docs/CHANGELOG.md")
    }

    /// Close What's new, remembering this version as seen.
    pub(crate) fn dismiss_whats_new(&mut self) {
        self.whatsnew_open = false;
        let notes = Self::whats_new_notes().to_owned();
        self.settings.set_whats_new_seen(crate::sync::APP_VERSION, &notes);
    }

    /// Name prompt Cancel/Esc/scrim: drop the waiting join (the
    /// join popover stays, as Dart's card does).
    pub(crate) fn name_prompt_cancel(&mut self) {
        self.name_prompt_open = false;
        self.name_prompt_focused = false;
    }

    /// The colour `hello.user` carries: `STARSYNC_COLOR` when set
    /// and valid, else the stored profile colour.
    pub(crate) fn hello_color(&self) -> String {
        if let Some(env) = &self.env_color {
            let cleaned = starsync_core::protocol::clean_member_color(env);
            if !cleaned.is_empty() {
                return cleaned;
            }
        }
        self.settings.profile_color.clone()
    }

    /// The avatar `hello.user` carries: the stored picture as sent
    /// (`avatarWireBase64`: as-is under the cap, else shrunk).
    pub(crate) fn hello_avatar(&self) -> String {
        match self.settings.avatar_png_bytes() {
            Some(png) => crate::state::settings::avatar_wire_base64(&png).unwrap_or_default(),
            None => String::new(),
        }
    }

    /// Open the join popover, prefilling untouched fields from the
    /// last-used settings (Dart `JoinFields` starts from the form).
    pub(crate) fn open_join_popover(&mut self) {
        if self.join_address.text.is_empty()
            && self.join_port.text.is_empty()
            && self.join_password.text.is_empty()
        {
            if let Some((host, port)) = parse_address(&self.settings.address) {
                self.join_address = TextEdit::new(&host);
                self.join_port = TextEdit::new(port.to_string());
            } else if !self.settings.address.trim().is_empty() {
                self.join_address = TextEdit::new(self.settings.address.trim());
            }
            self.join_password = TextEdit::new(&self.settings.password);
        }
        self.join_open = true;
    }

    /// Live invite/`host:port` splitting on address edit (Dart
    /// `_onAddress`, connect_cards.dart:143-156): an invite fills the
    /// port and password; a `host:port` fills host + port. Runs from
    /// the field's edit lens.
    pub(crate) fn on_join_address_edited(&mut self) {
        self.join_error = None;
        let value = self.join_address.text.clone();
        if let Some(link) = InviteLink::parse(&value) {
            let host = if link.host.contains(':') {
                format!("[{}]", link.host)
            } else {
                link.host.clone()
            };
            self.join_address = TextEdit::new(&host);
            self.join_port = TextEdit::new(link.port.to_string());
            if let Some(password) = &link.password {
                if !password.is_empty() {
                    self.join_password = TextEdit::new(password);
                }
            }
            return;
        }
        if let Some((host, port)) = split_host_port(&value) {
            if host != value.trim() {
                self.join_address = TextEdit::new(&host);
                self.join_port = TextEdit::new(port.to_string());
            }
        }
    }

    /// Join from the popover fields (or a recent row): record the
    /// recent, then dial — the version gate runs in the dial itself
    /// (`probe_health` in the link), refusals land back in the card.
    pub(crate) fn connect_from_join(&mut self) {
        let address = self.join_address.text.trim().to_owned();
        if address.is_empty() {
            self.join_error = Some("Add your friend's address first.".to_owned());
            return;
        }
        let Some((host, _)) = parse_address(&address) else {
            self.join_error = Some("That address doesn't look right — check the host.".to_owned());
            return;
        };
        let port = self
            .join_port
            .text
            .trim()
            .parse::<u16>()
            .ok()
            .filter(|p| *p > 0)
            .or_else(|| parse_address(&address).map(|(_, p)| p));
        let Some(port) = port else {
            self.join_error = Some("That port doesn't look right.".to_owned());
            return;
        };
        self.join_error = None;
        // First join with no name: ask first (Dart `_haveName`);
        // OK saves the name and re-enters here to dial.
        if self.stored_name().is_none() {
            self.name_prompt_text = TextEdit::new(&Self::suggested_name());
            self.name_prompt_open = true;
            self.name_prompt_focused = false;
            return;
        }
        let name = self.profile_name();
        let password = self.join_password.text.clone();
        let recorded = if host.contains(':') {
            format!("[{host}]:{port}")
        } else {
            format!("{host}:{port}")
        };
        self.settings.record(&name, &recorded, &password);
        // Mirror into the home fields: leave/cancel prefill and the
        // pre-popover paths read them until the home screen retires.
        self.home_name = TextEdit::new(&name);
        self.home_address = TextEdit::new(&recorded);
        self.home_password = TextEdit::new(&password);
        let waker = self
            .waker
            .clone()
            .unwrap_or_else(|| Arc::new(|| {}) as Waker);
        let link: Box<dyn Link> = match self.inject_link.take() {
            Some(link) => link,
            None => Box::new(crate::sync::link::WsLink::new(waker.clone())),
        };
        self.begin_connect_with(
            ConnectParams {
                host,
                port,
                secret: password,
                name,
            },
            link,
            waker,
        );
    }

    /// A recent row tap: join it (the whole row), filling the fields
    /// first (Dart `_joinRecent`).
    pub(crate) fn join_recent(&mut self, index: usize) {
        let Some(recent) = self.settings.recents.get(index).cloned() else {
            return;
        };
        if let Some((host, port)) = parse_address(&recent.address) {
            self.join_address = TextEdit::new(&host);
            self.join_port = TextEdit::new(port.to_string());
        }
        self.join_password = TextEdit::new(&recent.password);
        self.connect_from_join();
    }

    /// Forget a recent (×): settings drop it; its health entry goes.
    pub(crate) fn forget_recent(&mut self, index: usize) {
        let Some(recent) = self.settings.recents.get(index).cloned() else {
            return;
        };
        if let Some((host, port)) = parse_address(&recent.address) {
            self.recent_health.remove(&health_key(&host, port));
        }
        self.settings.forget_recent(index);
    }

    /// The strip's Invite: connected — copy this server's invite
    /// link (name from its health when known, password when the
    /// server has one) and toast on settle; not connected — open
    /// the join popover (we have no embedded own server to invite
    /// to; Dart's always-available Invite is the flagged deviation).
    pub(crate) fn invite_pressed(&mut self, tx: &mut Tx) {
        let params = self.sync.as_ref().and_then(|side| side.conn.params().cloned());
        let Some(params) = params else {
            self.open_join_popover();
            self.show_toast_at(
                tx.clock(),
                "Join a server first — Invite copies its link once you're in",
            );
            return;
        };
        let name = match self.recent_health.get(&health_key(&params.host, params.port)) {
            Some(RecentHealth::Online { name, .. }) if !name.is_empty() => Some(name.clone()),
            _ => None,
        };
        let link = InviteLink {
            host: params.host.clone(),
            port: params.port,
            name,
            password: (!params.secret.is_empty()).then(|| params.secret.clone()),
        };
        let uri = link.to_uri();
        self.last_invite_uri = Some(uri.clone());
        // Our own copy is never offered back (Dart `copied`).
        self.note_clipboard_copied(&uri);
        self.pasteboard.copy_text(
            tx,
            uri,
            Box::new(|s: &mut State, res, tx| {
                let text = if res.is_ok() {
                    "Invite link copied"
                } else {
                    "Couldn't copy the invite link"
                };
                s.show_toast_at(tx.clock(), text);
            }),
        );
    }

    /// Health rounds while the popover or an offer card is up:
    /// drain answers, send a round every 10 s (Dart
    /// `healthPollEvery`). Returns true on any visible change.
    pub(crate) fn poll_health(&mut self, now: f64, tx: &mut Tx) -> bool {
        let mut changed = false;
        // Arrival closes the popover (Dart `_CloseInFriends`).
        if self.join_open
            && self
                .sync
                .as_ref()
                .is_some_and(|side| side.conn.state().online())
        {
            self.join_open = false;
            changed = true;
        }
        if !self.join_open && self.offer.is_none() {
            self.health_next_poll = None;
            return changed;
        }
        let mut wanted: Vec<(String, String, u16)> = Vec::new();
        for recent in &self.settings.recents {
            if let Some((host, port)) = parse_address(&recent.address) {
                wanted.push((health_key(&host, port), host, port));
            }
        }
        if let Some(offer) = &self.offer {
            let key = health_key(&offer.host, offer.port);
            if !wanted.iter().any(|(k, _, _)| *k == key) {
                wanted.push((key, offer.host.clone(), offer.port));
            }
        }
        if let Some(fake) = &self.health_fake {
            let answers = lock(fake);
            for (key, _, _) in &wanted {
                if self.recent_health.contains_key(key) {
                    continue;
                }
                let result = answers.get(key).cloned().unwrap_or_else(|| {
                    Err(crate::sync::HealthFail {
                        code: String::new(),
                        message: "host offline — check address and port".to_owned(),
                    })
                });
                self.recent_health.insert(key.clone(), RecentHealth::from_result(&result));
                changed = true;
            }
        } else {
            for (key, result) in self.health_prober.drain() {
                self.health_inflight.retain(|k| k != &key);
                self.recent_health.insert(key, RecentHealth::from_result(&result));
                changed = true;
            }
            let due = self.health_next_poll.is_none_or(|t| now >= t);
            if due && self.health_inflight.is_empty() && self.health_prober.is_started() && !wanted.is_empty() {
                for (key, _, _) in &wanted {
                    if !self.recent_health.contains_key(key) {
                        self.recent_health.insert(key.clone(), RecentHealth::Checking);
                        changed = true;
                    }
                }
                self.health_inflight = wanted.iter().map(|(k, _, _)| k.clone()).collect();
                self.health_prober.probe(wanted);
                self.health_next_poll = Some(now + health::HEALTH_POLL_SECS);
            }
        }
        if let Some(next) = self.health_next_poll {
            let wait = (next - now).clamp(0.05, health::HEALTH_POLL_SECS);
            tx.wake_after(std::time::Duration::from_secs_f64(wait));
        } else if self.health_fake.is_none() && self.health_prober.is_started() {
            tx.wake_after(std::time::Duration::from_millis(250));
        }
        changed
    }

    /// The health entry for a recent (Checking until first answer).
    pub(crate) fn health_for(&self, host: &str, port: u16) -> RecentHealth {
        self.recent_health
            .get(&health_key(host, port))
            .cloned()
            .unwrap_or(RecentHealth::Checking)
    }

    /// A recent row was picked: fill the form from it.
    pub(crate) fn apply_recent(&mut self, index: usize) {
        let Some(recent) = self.settings.recents.get(index).cloned() else {
            return;
        };
        self.home_name = TextEdit::new(&recent.name);
        self.home_address = TextEdit::new(&recent.address);
        self.home_password = TextEdit::new(&recent.password);
    }

    /// Plain-words status for the home screen: connection state (plus
    /// the last non-terminal error), never the password.
    pub(crate) fn connect_status_text(&self) -> String {
        match &self.sync {
            None => "not connected".to_owned(),
            Some(side) => match side.conn.last_error() {
                Some(error) if !error.is_empty() => {
                    format!("{} · {error}", side.conn.state().label())
                }
                _ => side.conn.state().label(),
            },
        }
    }
}

/// Apply one `Connection` intent to a side's link.
pub(crate) fn apply_conn_intent(side: &mut SyncSide, intent: ConnIntent) {
    match intent {
        ConnIntent::Dial(msg) => {
            if let Some(params) = side.conn.params() {
                side.link.connect(&params.host.clone(), params.port, &msg);
            }
        }
        ConnIntent::Drop => side.link.disconnect(),
    }
}

/// The connection segment appended to the status line: state, member
/// count, media name, who the group waits for, the pending-media note.
pub(crate) fn sync_status_text(s: &State) -> Option<String> {
    let side = s.sync.as_ref()?;
    let mut parts = vec![side.conn.state().label()];
    if side.conn.state().online() {
        if let Some(transport) = side.coord.transport() {
            parts.push(transport.to_owned());
        }
        let count = side.coord.member_count();
        parts.push(format!("{count} member{}", if count == 1 { "" } else { "s" }));
        if let Some(name) = side.coord.media_name() {
            parts.push(name.to_owned());
        }
        let waiting = side.coord.waiting_names();
        if !waiting.is_empty() {
            parts.push(format!("waiting for {}", waiting.join(", ")));
        }
    }
    if let Some(note) = side.coord.pending_media_note() {
        parts.push(note.to_owned());
    }
    if let Some(note) = &s.source_note {
        parts.push(note.clone());
    }
    Some(parts.join(" · "))
}

pub(crate) fn status_text(s: &State) -> String {
    if let Some(error) = &s.error {
        return format!("error: {error}");
    }
    let hwdec = if s.hwdec.is_empty() {
        "-"
    } else {
        s.hwdec.as_str()
    };
    let ao = if s.ao.is_empty() { "-" } else { s.ao.as_str() };
    let modifier = match s.modifier {
        Some(modifier) => format!(" · mod {modifier:#x}"),
        None => String::new(),
    };
    let base = format!(
        "{:.1} / {:.1}s · buffered {:.1}s · hwdec: {} · ao: {} · {}{}",
        s.position,
        s.duration,
        s.buffered,
        hwdec,
        ao,
        if s.paused { "paused" } else { "playing" },
        modifier
    );
    match sync_status_text(s) {
        Some(segment) => format!("{base} · {segment}"),
        // Local-only playback says so honestly (no room, no relay).
        None if s.local_play.is_some() => format!("{base} · local file — not in a room"),
        None => base,
    }
}

pub(crate) fn refresh_status(s: &mut State) -> bool {
    let text = status_text(s);
    if text != s.status {
        s.status = text;
        true
    } else {
        false
    }
}

pub(crate) fn toggle_play(s: &mut State) {
    s.paused = !s.paused;
    if let Some(session) = &mut s.session {
        if s.paused {
            session.pause();
        } else {
            session.play();
        }
    }
    // Progress is saved on pause (local-only watches; Dart's
    // tracker checkpoints the same way).
    if s.paused && s.local_play.is_some() {
        s.checkpoint_local();
    }
}

pub(crate) fn adjust_volume(s: &mut State, delta: f64) {
    let prev = s.volume;
    s.volume = (s.volume + delta).clamp(0.0, 150.0);
    if let Some(session) = &mut s.session {
        session.set_volume(s.volume);
    }
    // The video volume is kept (Dart `playerVolume`): every start
    // begins there. Dart debounces the write 400 ms; here the write
    // lands when the whole-percent value changes (a drag's
    // sub-percent steps don't rewrite the file).
    if s.volume.round() != prev.round() {
        s.settings.set_player_volume(s.volume);
    }
}

pub(crate) fn toggle_mute(s: &mut State) {
    s.muted = !s.muted;
    if let Some(session) = &mut s.session {
        session.set_muted(s.muted);
    }
}

/// One coordinator seek call for `run_sync_seek`.
enum SyncSeek {
    /// Player-time user seek (the VOD gate path).
    User(f64),
    /// Stream-time live seek.
    Live(f64),
    /// Back to the live point.
    GoLive,
    /// Relative nudge (arrow keys).
    Nudge(f64),
}

impl State {
    /// Duration for the seek bar: the sampled player duration, else
    /// the broadcast media's.
    pub(crate) fn effective_duration(&self) -> f64 {
        if self.duration > 0.0 {
            return self.duration;
        }
        self.sync
            .as_ref()
            .map_or(0.0, |side| side.coord.media_duration())
    }

    /// What the seek bar shows: the scrub preview while dragging,
    /// else the sampled position.
    pub(crate) fn display_position(&self) -> f64 {
        self.scrub_pos.unwrap_or(self.position)
    }

    /// The playing fast path: fold a fresh position/duration sample
    /// in and report whether either moved (the seek bar and time
    /// labels repaint). Dart's position signal updates continuously
    /// while playing; the pre-fix 250 ms sampler made the bar step
    /// at 4 Hz (owner's "capped/steppy" feel).
    pub(crate) fn note_position_sample(&mut self, position: Option<f64>, duration: Option<f64>) -> bool {
        let mut changed = false;
        if let Some(p) = position {
            if (p - self.position).abs() > 0.001 {
                self.position = p;
                changed = true;
            }
        }
        if let Some(d) = duration {
            if (d - self.duration).abs() > 0.001 {
                self.duration = d;
                changed = true;
            }
        }
        changed
    }

    /// The play/pause button: group intent through the coordinator
    /// when syncing, the local toggle in local-clip mode.
    pub(crate) fn toggle_play_group(&mut self) {
        if let Some(side) = &mut self.sync {
            let now = crate::sync::now_ms();
            let msgs = side.coord.user_play_pause(now);
            self.send_msgs(msgs);
        } else {
            toggle_play(self);
        }
    }

    /// A committed user seek (arrow keys, seek-bar release): the
    /// coordinator's gate path when syncing (local preview now, one
    /// debounced group seek from its tick), a plain local seek else.
    /// Live: player time is no group time — inert here (Dart
    /// `_userSeek` returns on live; live seeks go through
    /// `seek_live_to`/`keyboard_seek`'s nudge).
    pub(crate) fn user_seek_to(&mut self, position: f64, scale: f32) {
        if self.sync.is_some() && self.is_live() {
            return;
        }
        let position = position.max(0.0);
        let duration = self.effective_duration();
        let position = if duration > 0.0 {
            position.min(duration)
        } else {
            position
        };
        if self.sync.is_some() {
            let msgs = self.run_sync_seek(SyncSeek::User(position), scale);
            self.send_msgs(msgs);
        } else if let Some(session) = &self.session {
            session.seek(position);
        }
        self.position = position;
        refresh_status(self);
    }

    /// The live band's committed seek (Dart `seekLive`): the
    /// coordinator clamps it into the window everyone can rewind to
    /// (or back to live at/past the top) and moves this player at
    /// once; the sampled position follows next poll.
    pub(crate) fn seek_live_to(&mut self, stream_secs: f64, scale: f32) {
        if self.sync.is_some() {
            let msgs = self.run_sync_seek(SyncSeek::Live(stream_secs), scale);
            self.send_msgs(msgs);
        }
        self.live_scrub = None;
        refresh_status(self);
    }

    /// Go live: the group back to the live point (Dart `goLive`).
    pub(crate) fn go_live_now(&mut self, scale: f32) {
        if self.sync.is_some() {
            let msgs = self.run_sync_seek(SyncSeek::GoLive, scale);
            self.send_msgs(msgs);
        }
        self.live_scrub = None;
        refresh_status(self);
    }

    /// One sync seek/nudge call through a fresh sink over the
    /// session slot (the drain the coordinator's seek paths need).
    fn run_sync_seek(&mut self, seek: SyncSeek, scale: f32) -> Vec<ClientMsg> {
        let mut slot = self.session.take();
        let msgs = {
            let side = self.sync.as_mut().expect("sync checked by callers");
            let target = (
                (self.video_size.0 * scale).round().max(0.0) as u32,
                (self.video_size.1 * scale).round().max(0.0) as u32,
            );
            let backend = RealBackend {
                session: &mut slot,
                target,
                waker: side.waker.clone(),
                audio: side.audio,
                sharp: self.settings.screen_res_video,
                live: false,
                sub_scale: self.settings.sub_scale,
                hwdec: self.settings.effective_hwdec(),
                glsl_shaders: glsl_shaders_value(&self.settings),
            };
            let mut sink = SessionSink::new(backend, &mut *side.opener, side.jellyfin.as_mut());
            sink.set_live_hint(side.coord.is_live());
            let now = crate::sync::now_ms();
            match seek {
                SyncSeek::User(position) => side.coord.user_seek(position, now, &mut sink),
                SyncSeek::Live(stream_secs) => side.coord.seek_live(stream_secs, now, &mut sink),
                SyncSeek::GoLive => side.coord.go_live(now, &mut sink),
                SyncSeek::Nudge(delta) => side.coord.nudge(delta, now, &mut sink),
            }
        };
        self.session = slot;
        msgs
    }

    /// Arrow-key seek from what the bar shows now (Dart `nudge(±10)`,
    /// `session_player.dart:449-458`). Live: relative to the group's
    /// point (or a seek still in flight), clamped into the window.
    pub(crate) fn keyboard_seek(&mut self, delta: f64, scale: f32) {
        if self.sync.is_some() && self.is_live() {
            let msgs = self.run_sync_seek(SyncSeek::Nudge(delta), scale);
            self.send_msgs(msgs);
            return;
        }
        let target = self.display_position() + delta;
        self.user_seek_to(target, scale);
    }

    /// Shift+→ "Skip 1:30" (Dart `skipForward`, `session_coordinator.dart`
    /// — a +90 s nudge through the user-seek path, relative to any seek
    /// in flight, so it starts from the displayed position). Off when
    /// the duration is unknown or the media is live: there is no fixed
    /// end to clamp to.
    pub(crate) fn skip_forward_90(&mut self, scale: f32) {
        let duration = self.effective_duration();
        let live = self
            .sync
            .as_ref()
            .and_then(|side| side.coord.last_state())
            .and_then(|state| state.media.as_ref())
            .is_some_and(|media| media.live);
        if duration <= 0.0 || live {
            return;
        }
        let target = (self.display_position() + 90.0).min(duration);
        self.user_seek_to(target, scale);
    }

    pub(crate) fn set_volume_to(&mut self, volume: f64) {
        adjust_volume(self, volume - self.volume);
    }

    // -- Space gesture (core SpaceGesture -> coordinator) ----------
    fn space_context(&self) -> (Presence, bool, bool) {
        match &self.sync {
            Some(side) => {
                let own = side.coord.own_member_id();
                let others_brb = side
                    .coord
                    .members()
                    .iter()
                    .any(|m| m.presence_parsed() == Presence::Brb && m.id != own);
                let playing = side
                    .coord
                    .last_state()
                    .is_some_and(|state| state.wants_play());
                (side.coord.own_presence(), others_brb, playing)
            }
            None => (Presence::In, false, !self.paused),
        }
    }

    fn apply_space_actions(&mut self, actions: Vec<SpaceAction>) {
        if actions.is_empty() {
            return;
        }
        if self.sync.is_some() {
            let side = self.sync.as_mut().expect("checked above");
            let mut out = Vec::new();
            for action in actions {
                out.extend(side.coord.apply_space_action(action));
            }
            self.send_msgs(out);
        } else {
            for action in actions {
                match action {
                    SpaceAction::Play if self.paused => toggle_play(self),
                    SpaceAction::Pause if !self.paused => toggle_play(self),
                    _ => {}
                }
            }
        }
    }

    /// Space went down at `clock` (never while typing; the caller
    /// guards with `tx.text_focused()`).
    pub(crate) fn space_down(&mut self, clock: f64) {
        if self.space.down() {
            return;
        }
        let (presence, others_brb, playing) = self.space_context();
        self.space_down_clock = Some(clock);
        let actions = self.space.key_down(presence, others_brb, playing);
        self.apply_space_actions(actions);
    }

    /// Polled while held: a hold past its threshold fires from here
    /// (BRB at 600 ms plain, continue-without at 2 s while others BRB).
    pub(crate) fn space_tick(&mut self, clock: f64) {
        let Some(down) = self.space_down_clock else {
            return;
        };
        if !self.space.down() {
            return;
        }
        let held_ms = ((clock - down) * 1000.0) as i64;
        let actions = self.space.tick(held_ms);
        self.apply_space_actions(actions);
        // Recovery: a key-up eaten by a focused control (Rune routes
        // it there before the root handler) would leave the press
        // down forever. Once the gesture is Done its key-up is a
        // no-op, so dropping an orphaned Done press is safe.
        if held_ms > 3_000 && self.space.down() && self.space.hold().is_none() {
            self.space_cancel();
        }
    }

    /// Space went up at `clock`: a tap lands here (play when paused,
    /// BRB-too/back while others BRB).
    pub(crate) fn space_up(&mut self, clock: f64) {
        let Some(down) = self.space_down_clock.take() else {
            self.space.cancel();
            return;
        };
        if !self.space.down() {
            return;
        }
        let held_ms = ((clock - down) * 1000.0).max(0.0) as i64;
        let actions = self.space.key_up(held_ms);
        self.apply_space_actions(actions);
    }

    pub(crate) fn space_cancel(&mut self) {
        self.space.cancel();
        self.space_down_clock = None;
    }

    // -- chat --------------------------------------------------------
    pub(crate) fn unread_chat(&self) -> usize {
        if self.chat_open {
            return 0;
        }
        let total = self
            .sync
            .as_ref()
            .map_or(self.chat_count, |side| side.coord.chat_lines().len());
        total.saturating_sub(self.chat_seen)
    }

    /// Bookkeeping after each sync drain: while the panel is open
    /// everything is seen.
    pub(crate) fn sync_chat_seen(&mut self) {
        if self.chat_open {
            self.chat_seen = self.chat_count;
        }
    }

    pub(crate) fn toggle_chat(&mut self) {
        self.chat_open = !self.chat_open;
        if self.chat_open {
            self.chat_seen = self.chat_count;
            // The field takes focus on open (chat_panel.dart:44);
            // poll applies it once the panel is mounted.
            self.chat_focus_pending = true;
        } else {
            self.chat_focus_pending = false;
        }
    }

    pub(crate) fn close_chat(&mut self) {
        self.chat_open = false;
        self.chat_focus_pending = false;
    }

    /// Enter in the full player opens the quick-chat box (Dart
    /// `_quickChatBox`): not while sitting out, shared draft with
    /// the panel.
    pub(crate) fn open_quick_chat(&mut self) {
        let out = self
            .sync
            .as_ref()
            .is_some_and(|side| side.coord.own_presence().is_out());
        if self.sync.is_some() && !out {
            self.quick_chat_open = true;
        }
    }

    pub(crate) fn close_quick_chat(&mut self) {
        self.quick_chat_open = false;
    }

    /// Enter in the box sends (and closes), Esc closes it.
    pub(crate) fn submit_quick_chat(&mut self) {
        self.send_chat_draft();
        self.quick_chat_open = false;
    }

    /// Send the draft (Enter in the field or the Send button); the
    /// coordinator drops blanks and cuts at 500 chars. The draft
    /// clears either way, so a double fire ships at most one line.
    pub(crate) fn send_chat_draft(&mut self) {
        let text = self.chat_draft.text.clone();
        if let Some(side) = &mut self.sync {
            let msgs = side.coord.send_chat(&text);
            self.send_msgs(msgs);
        }
        self.chat_draft = TextEdit::new("");
    }

    // -- person panel ------------------------------------------------
    pub(crate) fn select_member(&mut self, id: &str) {
        self.selected_member = Some(id.to_owned());
    }

    pub(crate) fn close_person(&mut self) {
        self.selected_member = None;
    }

    pub(crate) fn person_wait_for(&mut self, id: &str) {
        if let Some(side) = &mut self.sync {
            let msgs = side.coord.wait_for(id);
            self.send_msgs(msgs);
        }
    }

    pub(crate) fn person_dont_wait(&mut self, id: &str) {
        if let Some(side) = &mut self.sync {
            let msgs = side.coord.dont_wait_for(id);
            self.send_msgs(msgs);
        }
    }

    /// Back (self only: `in` on others is forbidden by the protocol).
    pub(crate) fn person_back_self(&mut self) {
        if let Some(side) = &mut self.sync {
            // BRB -> in via set_brb(false); out/afk -> in via join_self.
            let msgs = if side.coord.own_presence().is_out() {
                side.coord.join_self()
            } else {
                side.coord.set_brb(false, false)
            };
            self.send_msgs(msgs);
        }
    }

    pub(crate) fn person_set_out(&mut self, id: &str) {
        if let Some(side) = &mut self.sync {
            let msgs = side.coord.set_out(Some(id));
            self.send_msgs(msgs);
        }
    }

    /// Join back in (Dart coordinator `join`): presence In again.
    pub(crate) fn join_self(&mut self) {
        if let Some(side) = &mut self.sync {
            let msgs = side.coord.join_self();
            self.send_msgs(msgs);
        }
    }

    pub(crate) fn person_nudge(&mut self, id: &str) {
        if let Some(side) = &mut self.sync {
            let msgs = side.coord.nudge_member(id);
            self.send_msgs(msgs);
        }
    }

    // -- change video --------------------------------------------------
    pub(crate) fn toggle_swap(&mut self) {
        self.swap_open = !self.swap_open;
    }

    pub(crate) fn submit_swap(&mut self) {
        let url = self.swap_url_text.text.trim().to_owned();
        if !url.is_empty() {
            // A recognised Jellyfin link becomes a ref before any
            // page/direct routing (Dart `mediaForLink` ahead of
            // `swapLink`'s probe): its ServerId comes from the link
            // or a `/System/Info/Public` probe; a failed probe
            // falls through to the plain link handling below.
            if let Some(link) = starsync_core::parse_jellyfin_link(&url) {
                self.begin_jellyfin_link_swap(url.clone(), link);
            } else {
                self.fallthrough_link_swap(&url);
            }
        }
        self.swap_open = false;
        self.swap_url_text = TextEdit::new("");
    }

    /// Whether the dialled server has a password (Dart
    /// `serverHasPassword`, session_coordinator.dart:116): an open
    /// server refuses server-fetch (`server_hub.dart:796-797`).
    pub(crate) fn server_has_password(&self) -> bool {
        self.sync
            .as_ref()
            .and_then(|side| side.conn.params())
            .is_some_and(|p| !p.secret.is_empty())
    }

    /// The plain link routing a non-Jellyfin (or unresolvable
    /// Jellyfin) swap takes, by the picker's mode (`link_relay`):
    /// alone always direct; with others present every mode probes
    /// first (Dart `swapLink` probes before routing), and
    /// `poll_link_probes` lands the mode's swap shape.
    fn fallthrough_link_swap(&mut self, url: &str) {
        let alone = self
            .sync
            .as_ref()
            .is_none_or(|side| side.coord.link_goes_direct(false));
        if alone {
            if let Some(side) = &mut self.sync {
                let msgs = side.coord.swap_url(url);
                self.send_msgs(msgs);
                self.remember_put_up_link(url);
                // Send-side art: the resolved thumbnail once the
                // opener lands it (Dart `_probeFor(link).thumbnail`).
                self.note_pending_art(crate::state::art::ArtKind::LinkPage(url.to_owned()));
            }
            return;
        }
        self.probe_mode = self.link_relay;
        self.probe_seq += 1;
        self.probe_url = Some(url.to_owned());
        if let Some(side) = &mut self.sync {
            side.opener.start_probe(url, self.probe_seq);
        }
    }

    /// Start a Jellyfin-link swap: ServerId from the link when it
    /// carried one, else a probe on the worker (6 s, Dart's
    /// `mediaForLink` timeout); the item fetch for its title rides
    /// `poll_jellyfin_link`.
    fn begin_jellyfin_link_swap(&mut self, url: String, link: starsync_core::JellyfinLink) {
        self.jf_link_seq += 1;
        let generation = self.jf_link_seq;
        let server_id = link.server_id.clone().filter(|s| !s.is_empty());
        self.jf_link_pending = Some(JfLinkPending {
            generation,
            url: url.clone(),
            link: link.clone(),
            server_id: server_id.clone(),
        });
        if let Some(server_id) = server_id {
            self.resolve_jellyfin_link(generation, &server_id);
            return;
        }
        match (self.jellyfin_service.clone(), self.jellyfin_accounts.clone()) {
            (Some(service), Some(store)) => {
                let info = lock(&store).client_info();
                service.start_probe(generation, &link.base_url, info);
            }
            _ => {
                self.jf_link_pending = None;
                self.fallthrough_link_swap(&url);
            }
        }
    }

    /// ServerId known: with our own account there, fetch the item
    /// for its title (Dart `mediaForLink`); without, the bare ref
    /// (plus any valid `mediaSourceId` the link carried) goes up
    /// at once.
    fn resolve_jellyfin_link(&mut self, generation: u64, server_id: &str) {
        let Some(pending) = self.jf_link_pending.as_mut() else { return };
        if pending.generation != generation {
            return;
        }
        pending.server_id = Some(server_id.to_owned());
        let item_id = pending.link.item_id.clone();
        let snap = match self.jellyfin_accounts.clone() {
            Some(store) => {
                let store = lock(&store);
                store.account(server_id).filter(|a| !a.expired).map(|a| AccountSnap {
                    server_id: a.server_id.clone(),
                    base_url: a.base_url().to_owned(),
                    token: a.token.clone(),
                    user_id: a.user_id.clone(),
                    client_info: store.client_info(),
                })
            }
            None => None,
        };
        match (snap, self.jellyfin_service.clone()) {
            (Some(snap), Some(service)) => {
                service.start_fetch_item(generation, snap, &item_id);
            }
            _ => {
                let ref_ = self.bare_link_ref(generation);
                if let Some(ref_) = ref_ {
                    self.finish_jellyfin_link_swap(generation, ref_, None);
                }
            }
        }
    }

    /// The bare ref for a pending link swap: ids only, plus a
    /// `mediaSourceId` carried by the URL's query when it is a
    /// plain source token other than the item itself
    /// (session_media.dart:100-105).
    fn bare_link_ref(&self, generation: u64) -> Option<starsync_core::JellyfinRef> {
        let pending = self.jf_link_pending.as_ref()?;
        if pending.generation != generation {
            return None;
        }
        let server_id = pending.server_id.clone()?;
        let query = pending.url.split_once('?').map(|(_, q)| q).unwrap_or("");
        let src = query.split('&').find_map(|pair| {
            let (k, v) = pair.split_once('=')?;
            (k == "mediaSourceId").then(|| v.to_owned())
        });
        let media_source_id = src.filter(|s| {
            !s.is_empty()
                && s.len() <= 64
                && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
                && s != &pending.link.item_id
        });
        Some(starsync_core::JellyfinRef {
            server_id,
            item_id: pending.link.item_id.clone(),
            media_source_id,
            title: String::new(),
            subtitle: None,
            runtime_secs: None,
        })
    }

    /// Put the ref up (Dart `mediaForLink`'s result into
    /// `swapLink`'s jellyfin branch): the coordinator's
    /// `swap_jellyfin`, keyed by the pasted link.
    fn finish_jellyfin_link_swap(
        &mut self,
        generation: u64,
        ref_: starsync_core::JellyfinRef,
        item: Option<&starsync_core::JellyfinItem>,
    ) {
        let pending = self.jf_link_pending.take();
        let Some(pending) = pending.filter(|p| p.generation == generation) else {
            return;
        };
        if let Some(side) = &mut self.sync {
            let msgs = side.coord.swap_jellyfin(&ref_, Some(&pending.url));
            self.send_msgs(msgs);
            self.remember_put_up_link(&pending.url);
        }
        // Send-side art when the item fetch gave us its refs.
        if let Some(item) = item {
            if let Some((poster, banner)) = self.jellyfin_art_urls(&ref_.server_id, item) {
                if poster.is_some() || banner.is_some() {
                    self.note_pending_art(crate::state::art::ArtKind::Urls { poster, banner });
                }
            }
        }
    }

    /// Land finished ServerId probes / item fetches for Jellyfin
    /// link swaps (called from `poll`). A failed probe or an empty
    /// ServerId falls through to the plain link handling with the
    /// original URL (Dart `mediaForLink`'s `plain`).
    pub(crate) fn poll_jellyfin_link(&mut self) {
        let Some(service) = self.jellyfin_service.clone() else { return };
        for (generation, result) in service.poll_probes() {
            let pending = match &self.jf_link_pending {
                Some(p) if p.generation == generation => p.clone(),
                _ => continue,
            };
            match result {
                Ok(info) if !info.id.is_empty() => {
                    self.resolve_jellyfin_link(generation, &info.id);
                }
                _ => {
                    self.jf_link_pending = None;
                    self.fallthrough_link_swap(&pending.url.clone());
                }
            }
        }
        for (generation, result) in service.poll_items() {
            let server_id = match &self.jf_link_pending {
                Some(p) if p.generation == generation => p.server_id.clone(),
                _ => continue,
            };
            match result {
                Ok(item) => {
                    let ref_ = starsync_core::JellyfinRef::from_item(&item, server_id.as_deref().unwrap_or_default());
                    self.finish_jellyfin_link_swap(generation, ref_, Some(&item));
                }
                Err(e) => {
                    if e.is_unauthorized() {
                        if let (Some(store), Some(sid)) = (self.jellyfin_accounts.clone(), server_id.clone()) {
                            lock(&store).mark_expired(&sid);
                        }
                    }
                    // The bare ref still goes up (Dart keeps it;
                    // only a 401 additionally marks expired).
                    if let Some(ref_) = self.bare_link_ref(generation) {
                        self.finish_jellyfin_link_swap(generation, ref_, None);
                    }
                }
            }
        }
    }

    // -- jellyfin accounts --------------------------------------------

    /// Startup seeding (called from `setup`): validate every stored
    /// token in the background, and authenticate each
    /// `STARSYNC_JELLYFIN` env entry (`<baseUrl>|<user>|<password>`,
    /// `;`-separated — see `jellyfin::accounts`). Failures are
    /// logged in plain words, never with credentials (Dart's
    /// `_short`, accounts.dart:371-374).
    pub(crate) fn seed_jellyfin_env(&mut self, service: &JellyfinService) {
        let info = match &self.jellyfin_accounts {
            Some(store) => lock(store).client_info(),
            None => return,
        };
        if let Ok(text) = std::env::var("STARSYNC_JELLYFIN") {
            for entry in env_accounts(&text) {
                self.jf_auth_seq += 1;
                service.start_authenticate(
                    self.jf_auth_seq,
                    &entry.base_url,
                    &entry.username,
                    &entry.password,
                    info.clone(),
                );
            }
        }
        if let Some(store) = &self.jellyfin_accounts {
            let store = lock(store);
            for account in store.accounts() {
                service.start_validate(
                    &account.server_id,
                    &account.urls,
                    &account.token,
                    &account.user_id,
                    info.clone(),
                );
            }
        }
    }

    /// Land finished sign-ins/validations (called from `poll`
    /// every frame, sync or not): store the account, or mark it
    /// expired on a 401. An unreachable server leaves the token
    /// alone (it may still be fine — Dart's `offline`).
    /// Store one finished sign-in (shared by the worker landing
    /// and the Settings form's fake seam).
    fn store_authenticated(store: &mut AccountsStore, done: crate::jellyfin::client::AuthDone) -> Option<String> {
        let server_id = if !done.auth.server_id.is_empty() {
            done.auth.server_id.clone()
        } else {
            done.server.id.clone()
        };
        if server_id.is_empty() {
            return None;
        }
        let mut urls = vec![done.base_url.clone()];
        if let Some(old) = store.account(&server_id) {
            for u in &old.urls {
                if !urls.contains(u) {
                    urls.push(u.clone());
                }
            }
        }
        let display = if done.server.name.is_empty() {
            done.base_url.clone()
        } else {
            done.server.name.clone()
        };
        store.upsert(JellyfinAccount {
            server_id,
            server_name: done.server.name,
            server_version: done.server.version,
            urls,
            user_id: done.auth.user.id,
            user_name: done.auth.user.name,
            user_image_tag: done.auth.user.primary_image_tag,
            token: done.auth.access_token,
            expired: false,
        });
        Some(display)
    }

    pub(crate) fn poll_jellyfin_auth(&mut self) {
        let Some(service) = self.jellyfin_service.clone() else { return };
        let events = service.poll_auth();
        for event in events {
            match event {
                AuthEvent::Authenticated { id, result } => match result {
                    Ok(done) => {
                        let flow_active = self.jf_flow.as_ref().is_some_and(|f| f.step == JfSignInStep::SigningIn);
                        match self.link_done(done) {
                            Some(display) => {
                                if self.jf_signin_pending == Some(id) {
                                    self.jf_signin_pending = None;
                                    if flow_active {
                                        self.finish_jf_flow();
                                    } else {
                                        self.settings_jf_note = Some(format!("Signed in to {display}"));
                                        self.settings_jf_password = TextEdit::new("");
                                    }
                                }
                            }
                            None => {
                                eprintln!("starsync: jellyfin sign-in gave no server id");
                                if self.jf_signin_pending == Some(id) {
                                    self.jf_signin_pending = None;
                                    if flow_active {
                                        self.jf_flow_error("Sign-in failed: no token in the answer", JfSignInStep::Password);
                                    } else {
                                        self.settings_jf_note = Some("That sign-in didn't come back with a server. Try again.".to_owned());
                                    }
                                }
                            }
                        }
                    }
                    Err(e) => {
                        eprintln!("starsync: jellyfin sign-in failed: {}", short_error(&e.message));
                        if self.jf_signin_pending == Some(id) {
                            self.jf_signin_pending = None;
                            let flow_active = self.jf_flow.as_ref().is_some_and(|f| f.step == JfSignInStep::SigningIn);
                            if flow_active {
                                let message = if e.is_unauthorized() {
                                    "Wrong username or password".to_owned()
                                } else {
                                    format!("Sign-in failed: {}", short_error(&e.message))
                                };
                                self.jf_flow_error(&message, JfSignInStep::Password);
                            } else {
                                self.settings_jf_note = Some(short_error(&e.message));
                            }
                        }
                    }
                },
                AuthEvent::Validated { server_id, result } => {
                    let Some(store_arc) = self.jellyfin_accounts.clone() else { continue };
                    let mut store = lock(&store_arc);
                    match result {
                        Ok(done) => match done.user {
                            Some(user) => {
                                if let Some(url) = done.url_used {
                                    store.apply_validated(
                                        &server_id,
                                        &url,
                                        Some(&user.name.clone()),
                                        user.primary_image_tag.clone(),
                                    );
                                }
                            }
                            None => store.mark_expired(&server_id),
                        },
                        Err(_) => {}
                    }
                }
            }
        }
    }

    /// Link a finished sign-in (Dart `JellyfinAccounts.link`): store
    /// the account, and best-effort revoke the replaced token on the
    /// server. Returns the display name.
    pub(crate) fn link_done(&mut self, done: crate::jellyfin::client::AuthDone) -> Option<String> {
        let server_id = if !done.auth.server_id.is_empty() {
            done.auth.server_id.clone()
        } else {
            done.server.id.clone()
        };
        let new_token = done.auth.access_token.clone();
        let old_snap = self.account_snap(&server_id);
        let old_token = old_snap.as_ref().map(|s| s.token.clone());
        let display = {
            let store_arc = self.jellyfin_accounts.as_ref()?;
            let mut store = lock(store_arc);
            Self::store_authenticated(&mut store, done)?
        };
        if let (Some(snap), Some(old)) = (old_snap, old_token) {
            if old != new_token {
                if let Some(service) = &self.jellyfin_service {
                    service.start_logout(snap);
                }
            }
        }
        Some(display)
    }

    fn jf_flow_error(&mut self, message: &str, step: JfSignInStep) {
        self.diag(&format!("jellyfin sign-in: {message}"));
        if let Some(flow) = &mut self.jf_flow {
            flow.error = Some(message.to_owned());
            flow.step = step;
        }
    }

    /// A finished sign-in flow: the panel closes (Dart `onDone`).
    fn finish_jf_flow(&mut self) {
        self.jf_flow = None;
        self.jf_adding = false;
        self.settings_jf_password = TextEdit::new("");
    }

    /// The interim Settings form's Sign in (kept for the env/legacy
    /// path and its tests): without an open sign-in flow it reads the
    /// legacy fields; with one it submits the flow's password step.
    pub(crate) fn submit_jellyfin_signin_form(&mut self) {
        if self.jf_flow.is_some() {
            self.submit_jf_password();
            return;
        }
        let url = self.settings_jf_url.text.trim().to_owned();
        let username = self.settings_jf_username.text.trim().to_owned();
        let password = self.settings_jf_password.text.clone();
        if url.is_empty() || username.is_empty() {
            self.settings_jf_note = Some("Add the server address and username first.".to_owned());
            return;
        }
        self.begin_password_signin(&url, &username, &password);
    }

    /// The flow's password step (Dart `JellyfinSignIn.signIn`): an
    /// empty username is its own error; outcomes land in the flow
    /// (poll_jellyfin_auth) or synchronously through the fake seam.
    pub(crate) fn submit_jf_password(&mut self) {
        let Some(flow) = &self.jf_flow else { return };
        let username = self.settings_jf_username.text.trim().to_owned();
        if username.is_empty() {
            self.jf_flow_error("Enter your Jellyfin username", JfSignInStep::Password);
            return;
        }
        let url = flow.base_url.clone();
        let password = self.settings_jf_password.text.clone();
        self.begin_password_signin(&url, &username, &password);
    }

    /// Start a username/password sign-in against [url] (worker job;
    /// the fake seam resolves synchronously). With an open flow the
    /// outcome lands in the flow; without one, in the legacy note.
    fn begin_password_signin(&mut self, url: &str, username: &str, password: &str) {
        let flow_active = self.jf_flow.is_some();
        if let Some(fake) = self.jf_signin_fake.take() {
            match fake {
                Ok(done) => match self.link_done(done) {
                    Some(display) => {
                        if flow_active {
                            self.finish_jf_flow();
                        } else {
                            self.settings_jf_note = Some(format!("Signed in to {display}"));
                            self.settings_jf_password = TextEdit::new("");
                        }
                    }
                    None => {
                        if flow_active {
                            self.jf_flow_error("Sign-in failed: no token in the answer", JfSignInStep::Password);
                        } else {
                            self.settings_jf_note = Some("That sign-in didn't come back with a server. Try again.".to_owned());
                        }
                    }
                },
                Err(e) => {
                    if flow_active {
                        let message = if e.is_unauthorized() {
                            "Wrong username or password".to_owned()
                        } else {
                            format!("Sign-in failed: {}", short_error(&e.message))
                        };
                        self.jf_flow_error(&message, JfSignInStep::Password);
                    } else {
                        self.settings_jf_note = Some(short_error(&e.message));
                    }
                }
            }
            return;
        }
        let Some(service) = self.jellyfin_service.clone() else {
            if flow_active {
                self.jf_flow_error("Sign-in isn't available right now.", JfSignInStep::Password);
            } else {
                self.settings_jf_note = Some("Sign-in isn't available right now.".to_owned());
            }
            return;
        };
        let info = match &self.jellyfin_accounts {
            Some(store) => lock(store).client_info(),
            None => {
                if flow_active {
                    self.jf_flow_error("Sign-in isn't available right now.", JfSignInStep::Password);
                } else {
                    self.settings_jf_note = Some("Sign-in isn't available right now.".to_owned());
                }
                return;
            }
        };
        self.jf_auth_seq += 1;
        let id = self.jf_auth_seq;
        self.jf_signin_pending = Some(id);
        if flow_active {
            if let Some(flow) = &mut self.jf_flow {
                flow.step = JfSignInStep::SigningIn;
                flow.error = None;
            }
        } else {
            self.settings_jf_note = Some("Signing in…".to_owned());
        }
        service.start_authenticate(id, url, username, password, info);
    }

    /// Remove a linked account (Settings): forgets it locally; if
    /// the Library was browsing it, fall back to the default.
    pub(crate) fn remove_jellyfin_account_at(&mut self, server_id: &str, now: f64) {
        if let Some(store) = &self.jellyfin_accounts {
            lock(store).remove(server_id);
        }
        if self.library_account.as_deref() == Some(server_id) {
            self.library_account = None;
            self.home = None;
            self.home_server = None;
        }
        self.show_toast_at(now, "Account removed");
    }

    // -- jellyfin sign-in flow (Dart JellyfinSignIn) --------------------

    fn next_jf_generation(&mut self) -> u64 {
        self.jf_flow_gen += 1;
        self.jf_flow_gen
    }

    fn jf_client_info(&self) -> Option<starsync_core::JellyfinClientInfo> {
        self.jellyfin_accounts.as_ref().map(|store| lock(store).client_info())
    }

    /// Open the add-server panel (a fresh flow at the address step).
    pub(crate) fn open_jf_add(&mut self) {
        let generation = self.next_jf_generation();
        self.jf_flow = Some(JfFlow::new(None, "", generation));
        self.jf_adding = true;
    }

    /// Close the panel; in-flight answers are dropped (generation).
    pub(crate) fn close_jf_add(&mut self) {
        self.next_jf_generation();
        self.jf_flow = None;
        self.jf_adding = false;
    }

    /// Reconnect an expired account: address + username prefilled
    /// and probed at once (Dart's panel does the same on open).
    pub(crate) fn open_jf_reconnect(&mut self, server_id: &str) {
        let Some(account) = self
            .jellyfin_accounts
            .as_ref()
            .and_then(|store| lock(store).account(server_id).cloned())
        else {
            return;
        };
        let generation = self.next_jf_generation();
        self.settings_jf_username = TextEdit::new(&account.user_name);
        self.jf_flow = Some(JfFlow::new(Some(server_id.to_owned()), &account.base_url(), generation));
        self.jf_adding = true;
        self.jf_probe();
    }

    /// Probe the typed address (Dart `probe`): normalize, ask the
    /// server who it is and whether Quick Connect is on.
    pub(crate) fn jf_probe(&mut self) {
        let Some(flow) = &self.jf_flow else { return };
        let input = flow.address.text.clone();
        let Some(url) = starsync_core::normalize_server_url(&input) else {
            self.jf_flow_error("Enter the server address, e.g. jellyfin.example.com", JfSignInStep::Address);
            return;
        };
        let generation = self.next_jf_generation();
        if let Some(flow) = &mut self.jf_flow {
            flow.generation = generation;
            flow.probe_url = url.clone();
            flow.step = JfSignInStep::Probing;
            flow.error = None;
        }
        if let Some(fake) = self.jf_probe_fake.take() {
            self.handle_probe_done(generation, fake, wall_secs());
            return;
        }
        let (Some(service), Some(info)) = (self.jellyfin_service.clone(), self.jf_client_info()) else {
            self.jf_flow_error("Sign-in isn't available right now.", JfSignInStep::Address);
            return;
        };
        service.start_signin_probe(generation, &url, info);
    }

    fn handle_probe_done(
        &mut self,
        generation: u64,
        result: Result<crate::jellyfin::ProbeDoneData, crate::jellyfin::client::JellyfinError>,
        _now: f64,
    ) {
        let Some(flow) = &self.jf_flow else { return };
        if flow.generation != generation {
            return;
        }
        let probe_url = flow.probe_url.clone();
        let reconnect = flow.reconnect.clone();
        match result {
            Ok(data) => {
                if let Some(want) = &reconnect {
                    if data.server.id != *want {
                        self.jf_flow_error(
                            &format!("That address is a different Jellyfin server ({}).", data.server.name),
                            JfSignInStep::Address,
                        );
                        return;
                    }
                }
                if let Some(flow) = &mut self.jf_flow {
                    flow.server = Some(data.server);
                    flow.base_url = data.base_url;
                    flow.qc_available = data.quick_connect;
                    flow.error = None;
                    flow.step = JfSignInStep::Method;
                }
            }
            Err(e) => {
                let message = format!("No Jellyfin server at {probe_url} ({})", short_error(&e.message));
                self.jf_flow_error(&message, JfSignInStep::Address);
            }
        }
    }

    /// Start Quick Connect (Dart `startQuickConnect`): the code
    /// shows when the initiate lands; approval polls every 3 s.
    pub(crate) fn start_qc(&mut self) {
        let generation = self.next_jf_generation();
        let Some(flow) = &mut self.jf_flow else { return };
        if flow.server.is_none() {
            return;
        }
        flow.generation = generation;
        flow.qc_code = None;
        flow.qc_secret = None;
        flow.qc_next_poll = None;
        flow.qc_deadline = None;
        flow.error = None;
        flow.step = JfSignInStep::QcWaiting;
        let base_url = flow.base_url.clone();
        let (Some(service), Some(info)) = (self.jellyfin_service.clone(), self.jf_client_info()) else {
            return;
        };
        service.start_qc_initiate(generation, &base_url, info);
    }

    /// Stop waiting for the code (Dart `cancel`): back to the method
    /// step (or the address when no server was probed).
    pub(crate) fn cancel_qc(&mut self) {
        let generation = self.next_jf_generation();
        if let Some(flow) = &mut self.jf_flow {
            flow.generation = generation;
            flow.qc_code = None;
            flow.qc_secret = None;
            flow.qc_next_poll = None;
            flow.qc_deadline = None;
            flow.step = if flow.server.is_some() { JfSignInStep::Method } else { JfSignInStep::Address };
        }
    }

    pub(crate) fn use_jf_password(&mut self) {
        if let Some(flow) = &mut self.jf_flow {
            flow.step = JfSignInStep::Password;
            flow.error = None;
        }
    }

    /// Back to the address field (Dart `changeAddress`); a reconnect
    /// flow keeps its server (the panel offers no Change there).
    pub(crate) fn change_jf_address(&mut self) {
        let generation = self.next_jf_generation();
        if let Some(flow) = &mut self.jf_flow {
            flow.generation = generation;
            flow.server = None;
            flow.qc_code = None;
            flow.qc_secret = None;
            flow.qc_next_poll = None;
            flow.qc_deadline = None;
            flow.step = JfSignInStep::Address;
            flow.error = None;
        }
    }

    fn jf_qc_error_message(e: &crate::jellyfin::client::JellyfinError) -> String {
        if e.is_unauthorized() {
            "Quick Connect is turned off on this server. Use your password.".to_owned()
        } else if e.status == Some(404) {
            "The code expired. Try again.".to_owned()
        } else {
            format!("Quick Connect failed: {}", short_error(&e.message))
        }
    }

    /// Drain sign-in events and drive the Quick Connect poll on the
    /// Tx clock (Dart's `waitForQuickConnect`: check, then wait 3 s,
    /// 10 minutes total). Returns true on a visible change.
    pub(crate) fn poll_jellyfin_signin_at(&mut self, now: f64, tx: &mut Tx) -> bool {
        let mut changed = false;
        let mut events: Vec<crate::jellyfin::SignInEvent> = Vec::new();
        events.extend(self.jf_signin_fake_events.drain(..));
        if let Some(service) = &self.jellyfin_service {
            events.extend(service.poll_signin_events());
        }
        for event in events {
            self.handle_signin_event(event, now);
            changed = true;
        }
        // The poll tick: due checks go out on the worker; the
        // deadline expires the code back to the method step.
        let due = {
            let Some(flow) = &self.jf_flow else { return changed };
            flow.step == JfSignInStep::QcPolling
                && flow.qc_next_poll.is_some_and(|at| now >= at)
        };
        if due {
            if let Some(flow) = &self.jf_flow {
                if flow.qc_deadline.is_some_and(|deadline| now > deadline) {
                    let generation = self.next_jf_generation();
                    if let Some(flow) = &mut self.jf_flow {
                        flow.generation = generation;
                        flow.qc_code = None;
                        flow.qc_secret = None;
                        flow.qc_next_poll = None;
                        flow.qc_deadline = None;
                    }
                    self.jf_flow_error("The code expired. Try again.", JfSignInStep::Method);
                    return true;
                }
            }
            let (generation, base_url, secret) = {
                let flow = self.jf_flow.as_ref().expect("due checked");
                (flow.generation, flow.base_url.clone(), flow.qc_secret.clone().unwrap_or_default())
            };
            if let Some(flow) = &mut self.jf_flow {
                flow.qc_next_poll = Some(now + 3.0);
            }
            tx.wake_after(std::time::Duration::from_secs(3));
            if let (Some(service), Some(info)) = (&self.jellyfin_service, self.jf_client_info()) {
                service.start_qc_check(generation, &base_url, info, &secret);
            }
            changed = true;
        }
        changed
    }

    fn handle_signin_event(&mut self, event: crate::jellyfin::SignInEvent, now: f64) {
        use crate::jellyfin::SignInEvent;
        match event {
            SignInEvent::ProbeDone { generation, result } => {
                self.handle_probe_done(generation, result, now);
            }
            SignInEvent::QcInitiated { generation, result } => {
                let Some(flow) = &self.jf_flow else { return };
                if flow.generation != generation {
                    return;
                }
                match result {
                    Ok(session) => {
                        if let Some(flow) = &mut self.jf_flow {
                            flow.qc_code = Some(session.code);
                            flow.qc_secret = Some(session.secret);
                            flow.step = JfSignInStep::QcPolling;
                            flow.qc_deadline = Some(now + 600.0);
                            flow.qc_next_poll = Some(now);
                        }
                    }
                    Err(e) => {
                        let message = Self::jf_qc_error_message(&e);
                        self.jf_flow_error(&message, JfSignInStep::Method);
                    }
                }
            }
            SignInEvent::QcChecked { generation, result } => {
                let Some(flow) = &self.jf_flow else { return };
                if flow.generation != generation || flow.step != JfSignInStep::QcPolling {
                    return;
                }
                match result {
                    Ok(session) if session.authenticated => {
                        let (base_url, secret) = {
                            let flow = self.jf_flow.as_ref().expect("checked");
                            (flow.base_url.clone(), flow.qc_secret.clone().unwrap_or_default())
                        };
                        if let (Some(service), Some(info)) = (&self.jellyfin_service, self.jf_client_info()) {
                            service.start_qc_authenticate(generation, &base_url, info, &secret);
                        }
                    }
                    Ok(_) => {}
                    Err(e) => {
                        let message = Self::jf_qc_error_message(&e);
                        self.jf_flow_error(&message, JfSignInStep::Method);
                    }
                }
            }
            SignInEvent::QcAuthenticated { generation, result } => {
                let Some(flow) = &self.jf_flow else { return };
                if flow.generation != generation {
                    return;
                }
                match result {
                    Ok(done) => match self.link_done(done) {
                        Some(_) => self.finish_jf_flow(),
                        None => {
                            self.jf_flow_error("Sign-in failed: no token in the answer", JfSignInStep::Method);
                        }
                    },
                    Err(e) => {
                        let message = Self::jf_qc_error_message(&e);
                        self.jf_flow_error(&message, JfSignInStep::Method);
                    }
                }
            }
            SignInEvent::LoggedOut { .. } => {}
        }
    }

    // -- jellyfin accounts: sign out (revoke + unlink) -----------------

    /// First Sign-out press arms the inline confirmation; the
    /// panel's Confirm (or a second press path) calls confirm.
    pub(crate) fn request_jf_signout(&mut self, server_id: &str) {
        self.signout_confirm = Some(server_id.to_owned());
    }

    pub(crate) fn cancel_jf_signout(&mut self) {
        self.signout_confirm = None;
    }

    /// Sign out (Dart `signOut`): revoke the token on the server
    /// best-effort, then forget the account locally either way.
    pub(crate) fn confirm_jf_signout(&mut self, server_id: &str, now: f64) {
        let snap = self.account_snap(server_id);
        let display = snap
            .as_ref()
            .map(|_| {
                self.jellyfin_accounts
                    .as_ref()
                    .and_then(|store| lock(store).account(server_id).map(|a| a.display_name()))
                    .unwrap_or_default()
            })
            .unwrap_or_default();
        if let (Some(service), Some(snap)) = (&self.jellyfin_service, snap) {
            service.start_logout(snap);
        }
        if let Some(store) = &self.jellyfin_accounts {
            lock(store).remove(server_id);
        }
        if self.library_account.as_deref() == Some(server_id) {
            self.library_account = None;
            self.home = None;
            self.home_server = None;
        }
        self.signout_confirm = None;
        self.show_toast_at(now, format!("Signed out of {display}"));
    }

    /// Refresh the Web links cookies summary from the stored source
    /// (Dart `YtDlpCookieSettings._summary`): a picked file's cookie
    /// count + sites (Netscape or JSON export, bounded read), the
    /// browser pick, or none. Called on pick/clear and at setup.
    pub(crate) fn refresh_cookies_summary(&mut self) {
        self.cookies_summary = cookies_summary_for(
            &self.settings.ytdlp_cookies_file.clone(),
            &self.settings.ytdlp_cookies_browser.clone(),
            &self.settings.ytdlp_cookies_profile.clone(),
        );
    }

    /// A cookies file was picked: keep its path (the resolver reads
    /// it directly; Dart filters a private copy by site — flagged),
    /// refresh the summary.
    pub(crate) fn on_cookies_file_picked(&mut self, path: &std::path::Path) {
        self.settings.set_ytdlp_cookies_file(&path.to_string_lossy());
        self.refresh_cookies_summary();
    }

    pub(crate) fn save_cookies_browser(&mut self, browser: &str, profile: &str) {
        self.settings.set_ytdlp_cookies_browser(browser, profile);
        self.cookies_browser_open = false;
        self.refresh_cookies_summary();
    }

    pub(crate) fn remove_cookies(&mut self) {
        self.settings.clear_ytdlp_cookies();
        self.refresh_cookies_summary();
    }

    /// (Re)probe the located yt-dlp for the Web links panel
    /// (env > managed > PATH, `--version` first line).
    pub(crate) fn refresh_ytdlp_probe(&mut self) {
        // The `--version` subprocess runs on its own thread (it was
        // a blocking `output()` inside the Update-now press); the
        // result lands in `poll_ytdlp_probe`. A failed spawn falls
        // back to the synchronous probe.
        let (tx, rx) = std::sync::mpsc::channel();
        let waker = self.waker.clone();
        let spawned = std::thread::Builder::new()
            .name("starsync-ytdlp-probe".to_owned())
            .spawn(move || {
                let result = probe_ytdlp();
                let _ = tx.send(result);
                if let Some(wake) = waker {
                    wake();
                }
            })
            .is_ok();
        if spawned {
            self.ytdlp_probe_rx = Some(rx);
        } else {
            let (path, version) = probe_ytdlp();
            self.ytdlp_path = path;
            self.ytdlp_version = version;
        }
    }

    /// Land a finished yt-dlp probe (called from `poll`).
    pub(crate) fn poll_ytdlp_probe(&mut self, now: f64) -> bool {
        let Some(rx) = &self.ytdlp_probe_rx else { return false };
        let landed = rx.try_recv();
        match landed {
            Ok((path, version)) => {
                self.ytdlp_probe_rx = None;
                self.ytdlp_path = path;
                self.ytdlp_version = version;
                if std::mem::take(&mut self.ytdlp_probe_toast_pending) {
                    let text = match &self.ytdlp_version {
                        Some(v) => format!("yt-dlp {v}"),
                        None => crate::media::ytdlp::NOT_FOUND_TEXT.to_owned(),
                    };
                    self.show_toast_at(now, text);
                }
                true
            }
            Err(std::sync::mpsc::TryRecvError::Empty) => false,
            Err(std::sync::mpsc::TryRecvError::Disconnected) => {
                self.ytdlp_probe_rx = None;
                true
            }
        }
    }

    /// Start the managed yt-dlp download/update worker (Dart
    /// `YtDlp.ensure`/`update`): a non-forced run respects the daily
    /// stamp. With `STARSYNC_YTDLP` set the env binary is the app's
    /// and nothing downloads.
    pub(crate) fn start_ytdlp_update(&mut self, force: bool) {
        if self.ytdlp_downloading {
            return;
        }
        if std::env::var("STARSYNC_YTDLP").ok().is_some_and(|v| !v.trim().is_empty()) {
            self.refresh_ytdlp_probe();
            return;
        }
        let Some(cfg) = crate::media::ytdlp_download::production_config() else {
            return;
        };
        let (tx, rx) = std::sync::mpsc::channel();
        let waker = self.waker.clone();
        let spawned = std::thread::Builder::new()
            .name("starsync-ytdlp-download".to_owned())
            .spawn(move || {
                let outcome = crate::media::ytdlp_download::run_download(
                    &cfg,
                    force,
                    crate::sync::now_ms(),
                    &|path: &std::path::Path| {
                        std::process::Command::new(path)
                            .arg("--version")
                            .stdin(std::process::Stdio::null())
                            .stderr(std::process::Stdio::null())
                            .output()
                            .ok()
                            .filter(|out| out.status.success())
                            .and_then(|out| String::from_utf8(out.stdout).ok())
                            .map(|text| text.trim().lines().next().unwrap_or("").trim().to_owned())
                            .filter(|v| !v.is_empty())
                    },
                );
                let _ = tx.send(outcome);
                if let Some(wake) = waker {
                    wake();
                }
            })
            .is_ok();
        if spawned {
            self.ytdlp_download_rx = Some(rx);
            self.ytdlp_downloading = true;
        }
    }

    /// Land a finished yt-dlp download (called from `poll`): a fresh
    /// managed binary invalidates the resolvers' cached paths.
    pub(crate) fn poll_ytdlp_download(&mut self, now: f64) -> bool {
        let Some(rx) = &self.ytdlp_download_rx else { return false };
        match rx.try_recv() {
            Ok(outcome) => {
                self.ytdlp_download_rx = None;
                self.ytdlp_downloading = false;
                use crate::media::ytdlp_download::DownloadOutcome;
                match outcome {
                    DownloadOutcome::Ready { version, path } => {
                        self.ytdlp_last_error = None;
                        self.ytdlp_version = Some(version.clone());
                        self.ytdlp_path = Some(path.to_string_lossy().into_owned());
                        self.invalidate_ytdlp_binaries();
                        self.refresh_resolve_capability();
                        self.diag(&format!("yt-dlp {version} ready"));
                        if std::mem::take(&mut self.ytdlp_update_toast_pending) {
                            self.show_toast_at(now, format!("yt-dlp {version}"));
                        }
                    }
                    DownloadOutcome::UpToDate { version } => {
                        self.ytdlp_last_error = None;
                        self.ytdlp_version = Some(version.clone());
                        if std::mem::take(&mut self.ytdlp_update_toast_pending) {
                            self.show_toast_at(now, format!("yt-dlp {version}"));
                        }
                    }
                    DownloadOutcome::Failed(error) => {
                        self.ytdlp_last_error = Some(error.clone());
                        self.diag(&format!("yt-dlp download: {error}"));
                        if std::mem::take(&mut self.ytdlp_update_toast_pending) {
                            self.show_toast_at(now, error);
                        }
                        self.refresh_ytdlp_probe();
                    }
                }
                true
            }
            Err(std::sync::mpsc::TryRecvError::Empty) => false,
            Err(std::sync::mpsc::TryRecvError::Disconnected) => {
                self.ytdlp_download_rx = None;
                self.ytdlp_downloading = false;
                true
            }
        }
    }

    /// Remember members' names by id (Dart `MemberNames.observe`):
    /// the delivery source line names a source that left.
    pub(crate) fn observe_member_names(&mut self) {
        let Some(side) = &self.sync else { return };
        let Some(state) = side.coord.last_state() else { return };
        if state.event_id == self.member_names_event {
            return;
        }
        self.member_names_event = state.event_id;
        if self.member_names.len() > 256 {
            self.member_names.clear();
        }
        for m in &state.members {
            self.member_names.insert(m.id.clone(), m.name.clone());
        }
    }

    /// Refresh caps.resolve + the coordinator's page-resolving
    /// predicate from binary presence (Dart `_checkResolve` at
    /// each connect; ours also on a download landing).
    pub(crate) fn refresh_resolve_capability(&mut self) {
        let on = crate::media::ytdlp::locate_binary().is_some();
        if let Some(side) = &mut self.sync {
            side.conn.set_resolve_capability(on);
            side.coord.set_can_resolve_pages(on);
        }
    }

    fn invalidate_ytdlp_binaries(&mut self) {
        if let Some(side) = &mut self.sync {
            side.opener.invalidate_binary();
        }
        if let Some(opener) = &mut self.preview_opener {
            opener.invalidate_binary();
        }
    }

    // -- diagnostics (Help & about) -------------------------------------

    /// Every secret this build holds, for scrubbing log lines
    /// (passwords, tokens, the client id rides `hello.client` —
    /// covered by the name rules; literals here are belt-and-braces).
    fn diag_secrets(&self) -> Vec<String> {
        let mut secrets = vec![
            self.settings.password.clone(),
            self.settings.host_secret.clone(),
        ];
        for recent in &self.settings.recents {
            secrets.push(recent.password.clone());
        }
        if let Some(side) = &self.sync {
            if let Some(params) = side.conn.params() {
                secrets.push(params.secret.clone());
            }
            secrets.push(side.conn.token().to_owned());
        }
        if let Some(store) = &self.jellyfin_accounts {
            for account in lock(store).accounts() {
                secrets.push(account.token.clone());
            }
        }
        secrets
    }

    /// Append one redacted line to the diagnostics ring, the log
    /// file, and (sharing on) the upload queue.
    pub(crate) fn diag(&mut self, line: &str) {
        self.diag_line(line, true);
    }

    /// Like [`State::diag`] but never queued for upload (the local
    /// copy of a problem mark, Dart's `problem` logger).
    pub(crate) fn diag_local(&mut self, line: &str) {
        self.diag_line(line, false);
    }

    fn diag_line(&mut self, line: &str, upload: bool) -> String {
        let secrets = self.diag_secrets();
        let clean = self.diag_ring.push(line, &secrets);
        // The file append runs on the diag worker (the per-line
        // open/write here was synchronous UI-thread IO); without a
        // worker (tests) the in-memory file handle is used directly.
        match &self.diag_worker {
            Some(worker) => worker.log_line(clean.clone()),
            None => self.diag_file.write_line(&clean),
        }
        if upload && self.settings.share_diagnostics {
            self.diag_uploader.add_line(diag::DiagLine {
                t_ms: crate::sync::now_ms(),
                level: "INFO".to_owned(),
                logger: "app".to_owned(),
                message: clean.clone(),
            });
        }
        clean
    }

    /// Mark a problem (Ctrl+Shift+B / Help & about): a starred line
    /// in the ring at this moment, with the optional note, plus a
    /// session-log mark queued for the next upload (due at once;
    /// marks go out even with sharing off).
    pub(crate) fn mark_problem(&mut self, note: &str, now: f64) {
        let note = note.trim();
        if note.is_empty() {
            self.diag_local("*** PROBLEM MARKED ***");
        } else {
            self.diag_local(&format!("*** PROBLEM MARKED: {note} ***"));
        }
        self.diag_uploader.mark_problem(note, crate::sync::now_ms());
        self.diag_force_flush = true;
        self.show_toast_at(now, "Problem marked");
    }

    /// The upload target: the dialled server (http form of the ws
    /// address — this port dials plain wsockets), the member token
    /// from the last welcome, and the clock offset.
    fn diag_target(&self, now_ms: i64) -> Option<diag::DiagTarget> {
        let side = self.sync.as_ref()?;
        let params = side.conn.params()?;
        let token = side.coord.own_token();
        if token.is_empty() {
            return None;
        }
        Some(diag::DiagTarget {
            base: format!("http://{}:{}", params.host, params.port),
            token: token.to_owned(),
            offset_ms: side.coord.server_now_ms(now_ms) - now_ms,
        })
    }

    /// Per-poll upload tick (10 s cadence, or forced by a mark):
    /// settles the in-flight batch from the worker's results, then
    /// queues the next batch on the diag worker thread — no HTTP
    /// on this thread ever (it was the measured 304 ms `poll`
    /// block). Without a worker nothing sends (tests/default).
    pub(crate) fn poll_diag_upload(&mut self, now_ms: i64) -> bool {
        self.diag_uploader.set_share(self.settings.share_diagnostics);
        let mut changed = false;
        if let Some(worker) = &self.diag_worker {
            for ok in worker.drain_results() {
                if let Some(pending) = self.diag_inflight.take() {
                    self.diag_uploader.settle_batch(pending, ok);
                    changed = true;
                }
            }
        }
        if self.diag_inflight.is_some() {
            return changed;
        }
        let Some(worker) = self.diag_worker.clone() else {
            return changed;
        };
        if !self.diag_uploader.flush_due(now_ms, self.diag_force_flush) {
            return changed;
        }
        let Some(target) = self.diag_target(now_ms) else {
            return changed;
        };
        if let Some(batch) = self.diag_uploader.take_batch(now_ms, &target) {
            self.diag_force_flush = false;
            worker.enqueue(batch.url.clone(), batch.body.clone());
            self.diag_inflight = Some(batch);
            changed = true;
        }
        changed
    }

    /// Best-effort final flush on leave (Dart `DiagUploader.stop`):
    /// queue one batch on the worker now (the target/token are
    /// captured before the sync side drops) and return at once —
    /// the `bye` that follows must not wait on HTTP (it was the
    /// 61 ms leave block). The result settles in a later poll if
    /// the app is still running; on refusal the lines simply wait
    /// for the next connection's tick, as before.
    pub(crate) fn flush_diag_now(&mut self) {
        if self.sync.is_none() || self.diag_inflight.is_some() {
            return;
        }
        let Some(worker) = self.diag_worker.clone() else {
            return;
        };
        let now_ms = crate::sync::now_ms();
        self.diag_uploader.set_share(self.settings.share_diagnostics);
        let Some(target) = self.diag_target(now_ms) else {
            return;
        };
        if let Some(batch) = self.diag_uploader.take_batch(now_ms, &target) {
            self.diag_force_flush = false;
            worker.enqueue(batch.url.clone(), batch.body.clone());
            self.diag_inflight = Some(batch);
        }
    }

    /// The Copy-diagnostics text (Dart `diagnosticsText`, app_log.dart):
    /// versions, then the recent ring and the log file's tail (256 KiB),
    /// redacted as a whole.
    pub(crate) fn diagnostics_text(&self) -> String {
        let os = if cfg!(target_os = "linux") {
            "linux"
        } else if cfg!(target_os = "windows") {
            "windows"
        } else if cfg!(target_os = "macos") {
            "macos"
        } else {
            "unknown"
        };
        let mpv = match &self.session {
            Some(session) => {
                let hwdec = session.hwdec_current();
                if hwdec.is_empty() {
                    "no player yet".to_owned()
                } else {
                    format!("system libmpv (hwdec: {hwdec})")
                }
            }
            None => "no player yet".to_owned(),
        };
        let cookies = if self.settings.ytdlp_cookies_file.trim().is_empty()
            && self.settings.ytdlp_cookies_browser.trim().is_empty()
        {
            "none"
        } else {
            "set"
        };
        let ytdlp = match &self.ytdlp_version {
            Some(version) => format!("{version}, cookies: {cookies}"),
            None => format!("not ready, cookies: {cookies}"),
        };
        let log_dir = self
            .settings
            .dir()
            .map(|d| d.to_string_lossy().into_owned())
            .unwrap_or_else(|| "none (console only)".to_owned());
        let ring = self.diag_ring.text();
        let tail = self.diag_file.tail(256 * 1024);
        let tail_part = if tail.trim().is_empty() {
            String::new()
        } else {
            format!("\n--- log file (tail) ---\n{tail}")
        };
        let mut text = format!(
            "Starsync {}\nOS: {os}\nmpv: {mpv}\nyt-dlp: {ytdlp}\nLog: {log_dir}\n--- recent log ---\n{ring}{tail_part}",
            crate::sync::APP_VERSION,
        );
        text = diag::scrub_secrets(&text, &self.diag_secrets());
        diag::redact_log(&text)
    }

    /// Copy diagnostics to the clipboard (toast on settle).
    pub(crate) fn copy_diagnostics(&mut self, tx: &mut Tx) {
        let text = self.diagnostics_text();
        self.pasteboard.copy_text(
            tx,
            text,
            Box::new(|s: &mut State, res, tx| {
                let text = if res.is_ok() {
                    "Diagnostics copied"
                } else {
                    "Couldn't copy the diagnostics"
                };
                s.show_toast_at(tx.clock(), text);
            }),
        );
    }

    /// Open a URL in the system browser (Linux `xdg-open` /
    /// Windows `explorer`; Dart `openLink`).
    pub(crate) fn open_url_external(&mut self, url: &str) {
        #[cfg(target_os = "linux")]
        {
            if std::process::Command::new("xdg-open")
                .arg(url)
                .stdin(std::process::Stdio::null())
                .stdout(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .spawn()
                .is_ok()
            {
                return;
            }
        }
        #[cfg(windows)]
        {
            if std::process::Command::new("explorer").arg(url).spawn().is_ok() {
                return;
            }
        }
        self.diag(&format!("open in browser failed for {url}"));
    }

    /// Open the logs/data folder (Linux `xdg-open` / Windows
    /// `explorer` the data dir; elsewhere the path is copied with
    /// Dart's fallback words).
    pub(crate) fn open_logs_folder(&mut self, tx: &mut Tx) {
        let Some(dir) = self.settings.dir().map(|d| d.to_path_buf()) else {
            return;
        };
        #[cfg(target_os = "linux")]
        {
            if std::process::Command::new("xdg-open")
                .arg(&dir)
                .stdin(std::process::Stdio::null())
                .stdout(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .spawn()
                .is_ok()
            {
                return;
            }
        }
        #[cfg(windows)]
        {
            if std::process::Command::new("explorer")
                .arg(&dir)
                .stdin(std::process::Stdio::null())
                .stdout(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .spawn()
                .is_ok()
            {
                return;
            }
        }
        let path = dir.to_string_lossy().into_owned();
        self.pasteboard.copy_text(
            tx,
            path,
            Box::new(|s: &mut State, _res, tx| {
                s.show_toast_at(tx.clock(), "Couldn't open it — folder path copied");
            }),
        );
    }

    /// Land finished through-me probes (called from `poll`): a
    /// probed link goes up relayed (or direct when live, refused
    /// when nothing relayable came back). Failures ride the status note and no
    /// swap goes up (Dart returns the error text instead,
    /// session_coordinator.dart:1709-1711).
    pub(crate) fn poll_link_probes(&mut self) {
        enum Landed {
            Send(Vec<ClientMsg>, Option<String>, String),
            Note(String),
        }
        let mut landed: Vec<Landed> = Vec::new();
        if let Some(side) = &mut self.sync {
            let mut outcomes = std::mem::take(&mut self.probe_stash);
            outcomes.extend(side.opener.poll_probes());
            for (generation, outcome) in outcomes {
                if generation != self.probe_seq {
                    // Another consumer's probe (queue add): keep it
                    // for that poll (it runs first next frame).
                    self.probe_stash.push((generation, outcome));
                    continue;
                }
                let Some(url) = self.probe_url.take() else {
                    continue;
                };
                use crate::media::ProbeOutcome;
                // The mode the probe was started under (Dart
                // `swapLink`'s relay branches): live goes direct in
                // every mode; a page this app knows it cannot relay
                // is refused for Server too (relayProblem).
                let mode = self.probe_mode;
                match outcome {
                    ProbeOutcome::Failed(text) => {
                        landed.push(Landed::Note(match mode {
                            starsync_core::LinkRelay::Me => format!("cannot pass this on: {text}"),
                            _ => text,
                        }));
                    }
                    ProbeOutcome::Probed(link) => {
                        if link.is_live {
                            // A live stream is never passed on
                            // (session_coordinator.dart:1666-1672).
                            landed.push(Landed::Send(side.coord.swap_url(&url), link.thumbnail.clone(), url.clone()));
                        } else if mode == starsync_core::LinkRelay::Direct {
                            landed.push(Landed::Send(side.coord.swap_url(&url), link.thumbnail.clone(), url.clone()));
                        } else if mode == starsync_core::LinkRelay::Server {
                            if link.tracks.is_empty() {
                                landed.push(Landed::Note(
                                    "cannot pass this link on: This page has no video a relay can \
                                     read. Choose 'Everyone fetches it' instead."
                                        .to_owned(),
                                ));
                            } else {
                                let name = if !link.title.is_empty() {
                                    link.title.clone()
                                } else {
                                    link_swap_name(&url)
                                };
                                let size: i64 =
                                    link.tracks.iter().map(|t| t.size.unwrap_or(0) as i64).sum();
                                landed.push(Landed::Send(
                                    side.coord.swap_link_server_fetch(&url, &name, size, None),
                                    link.thumbnail.clone(),
                                    url.clone(),
                                ));
                            }
                        } else if link.tracks.is_empty() {
                            landed.push(Landed::Note(
                                "cannot pass this link on: This page has no video a relay can \
                                 read. Choose 'Everyone fetches it' instead."
                                    .to_owned(),
                            ));
                        } else if let Some(problem) = link.tracks.iter().find_map(|t| t.pieces.as_ref()?.as_ref().err()) {
                            landed.push(Landed::Note(format!("cannot pass this on: {problem}")));
                        } else {
                            let name = if !link.title.is_empty() {
                                link.title.clone()
                            } else {
                                link_swap_name(&url)
                            };
                            let size: i64 = link
                                .tracks
                                .iter()
                                .map(|t| t.size.unwrap_or(0) as i64)
                                .sum();
                            let tracks: Vec<starsync_core::LinkTrackSource> = link
                                .tracks
                                .iter()
                                .map(|t| starsync_core::LinkTrackSource {
                                    kind: t.kind.clone(),
                                    url: t.url.clone(),
                                    headers: t.headers.clone(),
                                    chunk_size: t.chunk_size,
                                    known_size: t.size,
                                    pieces: t.pieces.as_ref().and_then(|p| p.as_ref().ok()).cloned(),
                                })
                                .collect();
                            landed.push(Landed::Send(
                                side.coord.swap_link_relayed(&url, &name, size, &tracks),
                                link.thumbnail.clone(),
                                url.clone(),
                            ));
                        }
                    }
                }
            }
        }
        for item in landed {
            match item {
                Landed::Send(msgs, thumb_url, sent_url) => {
                    self.probe_from_library = false;
                    self.remember_put_up_link(&sent_url);
                    self.send_msgs(msgs);
                    // Send-side art: the probe's thumbnail
                    // (Dart `_sendArt`'s web-link branch).
                    if let Some(thumb) = thumb_url.filter(|u| !u.is_empty()) {
                        self.note_pending_art(crate::state::art::ArtKind::ThumbUrl(thumb));
                    }
                }
                Landed::Note(note) => {
                    self.diag(&format!("link probe: {note}"));
                    if self.probe_from_library {
                        self.link_note = Some(note);
                    } else {
                        self.source_note = Some(note);
                    }
                    self.probe_from_library = false;
                }
            }
        }
    }

    /// Stop the relay source (leave/cancel/session end) and forget
    /// its note.
    pub(crate) fn stop_source(&mut self) {
        if let Some(handle) = &mut self.relay_source {
            handle.stop();
        }
        self.source_note = None;
    }

    /// Drain the coordinator's serve actions into the source
    /// channel (called from `poll` after each sync drain). A Start
    /// with no dialled server/token yet is dropped with a note —
    /// claims only arrive from states, which follow welcome, so
    /// this is a guard, not an expected path.
    pub(crate) fn drain_source_actions(&mut self) {
        let Some(side) = &mut self.sync else { return };
        let actions = side.coord.take_source_actions();
        if actions.is_empty() {
            return;
        }
        let host_port = side
            .conn
            .params()
            .map(|p| (p.host.clone(), p.port));
        let token = side.coord.own_token().to_owned();
        let waker = side.waker.clone();
        for action in actions {
            match action {
                SourceAction::Start {
                    origin,
                    name,
                    duration,
                } => {
                    let Some((host, port)) = host_port.clone() else {
                        continue;
                    };
                    if token.is_empty() {
                        self.source_note =
                            Some("cannot pass this on: not connected yet".to_owned());
                        continue;
                    }
                    let spec = serve_spec(&origin, &name, duration, &host, port, &token);
                    let handle = self
                        .relay_source
                        .get_or_insert_with(|| RelaySourceHandle::new(waker.clone()));
                    handle.start(spec);
                }
                SourceAction::Stop => {
                    if let Some(handle) = &mut self.relay_source {
                        handle.stop();
                    }
                }
            }
        }
    }

    /// Fold source-channel events into the status note (the only
    /// surface this slice adds: Dart's RelayStarted/RelayFailed
    /// toasts ride the status line until the toast slice).
    pub(crate) fn poll_source_events(&mut self) {
        let Some(handle) = &mut self.relay_source else {
            return;
        };
        for event in handle.poll_events() {
            self.source_note = Some(match event {
                SourceEvent::Serving => "passing it on through the server".to_owned(),
                SourceEvent::Failed(e) => format!("cannot pass this on: {e}"),
                SourceEvent::Stopped { detail, .. } => detail,
            });
        }
    }

    /// Put a local file up, relayed (the Open-file button and the
    /// env hook share this): Dart `swapFile`'s plain error when the
    /// file is not there.
    pub(crate) fn swap_file_path(&mut self, path: &std::path::Path) {
        let path_text = path.to_string_lossy().into_owned();
        let name = file_name_of(&path_text);
        match std::fs::metadata(path) {
            Ok(meta) if meta.is_file() => {
                if let Some(side) = &mut self.sync {
                    let msgs = side.coord.swap_file(&path_text, &name, meta.len() as i64);
                    self.send_msgs(msgs);
                    // Send-side art: the cached thumbnail bytes
                    // (Dart's `given` art for a file swap).
                    self.note_pending_art(crate::state::art::ArtKind::FilePath(path_text.clone()));
                }
            }
            _ => {
                self.source_note = Some("file not found — check the path".to_owned());
            }
        }
        self.swap_open = false;
    }

    /// `STARSYNC_PUT_UP_FILE`: once online (welcome seen), put that
    /// file up relayed and start serving it (spike wiring for the
    /// two-process live check; fired at most once per process).
    pub(crate) fn put_up_file_if_ready(&mut self) {
        let Some(path) = self.put_up_pending.clone() else {
            return;
        };
        // "Online" here is welcome-seen (the token only arrives
        // with a welcome): the connection state machine may sit in
        // retrying through a drop while the swap rightly waits in
        // the outbound queue for the next welcome.
        let ready = self
            .sync
            .as_ref()
            .is_some_and(|side| !side.coord.own_token().is_empty());
        if !ready {
            return;
        }
        self.put_up_pending = None;
        self.swap_file_path(std::path::Path::new(&path));
    }

    // -- chrome --------------------------------------------------------
    /// Flip the desired fullscreen state; `poll` applies it through
    /// `Tx::set_full_screen` (the pinned Rune has no press-with-Tx
    /// handler, so the button and the F key share this path).
    pub(crate) fn toggle_fullscreen(&mut self) {
        self.fullscreen = !self.fullscreen;
        // Dart: fullscreen always shows the full player.
        if self.fullscreen && self.player_open() {
            self.player_mode_field = PlayerMode::Full;
        }
    }

    pub(crate) fn exit_fullscreen(&mut self) {
        self.fullscreen = false;
    }

    /// A primary press on the video picture. Dart's double-click
    /// (`controls/frame.dart:228-248`): a second press <400 ms and
    /// <24 pt from the first, outside the top/bottom bars while the
    /// controls are up, toggles fullscreen; single presses do
    /// nothing (app code defines no single-click-on-picture action).
    pub(crate) fn video_primary_press(&mut self, tx: &rune::Tx) {
        let Some(point) = tx.press_point() else {
            return;
        };
        let (top, bottom) = if self.transport_visible {
            (72.0, 90.0)
        } else {
            (0.0, 0.0)
        };
        if point.y < top || point.y > self.video_size.1 - bottom {
            self.video_click = None;
            return;
        }
        let now = tx.clock();
        if let Some((at, x, y)) = self.video_click {
            if now - at < 0.4 && (point.x - x).hypot(point.y - y) < 24.0 {
                self.video_click = None;
                self.toggle_fullscreen();
                return;
            }
        }
        self.video_click = Some((now, point.x, point.y));
    }

    /// Wheel over the video steps the volume (Dart `VolumeWheel`,
    /// session_player.dart:514-518 + `WheelSteps` volume.dart:25-58:
    /// vertical only, a ≥50 pt notch is one step, smaller deltas
    /// accumulate same-sign). Overlays/menus claim their own wheel
    /// first in Dart; here an open overlay's wheel never steps.
    /// Returns whether the wheel was claimed.
    pub(crate) fn video_wheel(&mut self, ev: &rune::WheelEvent) -> bool {
        if self.player_mode() != PlayerMode::Full
            || self.any_overlay_open()
            || self.quick_chat_open
            || self.shot.is_some()
        {
            return false;
        }
        let dy = f64::from(ev.dy);
        if dy == 0.0 || dy.abs() <= f64::from(ev.dx).abs() {
            return false;
        }
        const NOTCH: f64 = 50.0;
        let step = if dy.abs() >= NOTCH {
            self.wheel_step_sum = 0.0;
            if dy < 0.0 { 1 } else { -1 }
        } else {
            if self.wheel_step_sum != 0.0 && self.wheel_step_sum.signum() != dy.signum() {
                self.wheel_step_sum = 0.0;
            }
            self.wheel_step_sum += dy;
            if self.wheel_step_sum.abs() < NOTCH {
                0
            } else {
                let step = if self.wheel_step_sum < 0.0 { 1 } else { -1 };
                self.wheel_step_sum = 0.0;
                step
            }
        };
        if step != 0 {
            let next = (self.volume + f64::from(step) * 5.0).clamp(0.0, 150.0);
            self.set_volume_to(next);
        }
        true
    }

    /// Pointer activity restarts the 3 s auto-hide clock — but
    /// only on a real move (>2pt from the last stamped position,
    /// window coords): the root move handler otherwise re-stamps
    /// on synthetic moves the runtime delivers while the pointer
    /// is stationary (layout churn under a resting cursor), which
    /// was why the controls never hid in windowed use. Real
    /// pointer use anywhere is also AFK-watch activity.
    pub(crate) fn note_pointer(&mut self, clock: f64, x: f32, y: f32) {
        let moved = match self.last_pointer_pos {
            None => true,
            Some((lx, ly)) => (x - lx).hypot(y - ly) > 2.0,
        };
        if !moved {
            return;
        }
        self.last_pointer_pos = Some((x, y));
        self.last_pointer_at = Some(clock);
        self.transport_visible = true;
        self.mark_input_clock(clock);
    }

    // -- AFK / window activity (Dart AfkWatch wiring) -------------------

    fn afk_ensure(&mut self, now_ms: i64) {
        if !self.afk_started {
            self.afk = starsync_core::AfkWatch::new(now_ms);
            self.afk_started = true;
            self.afk_last_tick_ms = now_ms;
        }
    }

    /// Keyboard, mouse or any action (Dart `markInput`): stamps the
    /// AFK watch and, once AFK, ticks at once so the way back is
    /// not held to the next second.
    pub(crate) fn mark_input_at(&mut self, now_ms: i64) {
        self.afk_ensure(now_ms);
        self.afk.input(now_ms);
        let is_afk = self
            .sync
            .as_ref()
            .is_some_and(|side| side.coord.own_presence() == Presence::Afk);
        if is_afk {
            self.tick_afk_at(now_ms);
        }
    }

    pub(crate) fn mark_input_clock(&mut self, secs: f64) {
        self.mark_input_at((secs * 1000.0) as i64);
    }

    /// The window's focus or visibility changed (Dart
    /// `windowActivity`): feeds the watch and the notifier's
    /// background context.
    pub(crate) fn window_activity_at(&mut self, activity: starsync_core::WindowActivity, now_ms: i64) {
        self.afk_ensure(now_ms);
        self.afk.window(activity, now_ms);
        self.window_activity = activity;
    }

    /// `App::on_visibility` adapter. The pin cannot tell minimised
    /// from hidden or fully occluded (one visible bool); `AfkWatch`
    /// treats minimised and hidden identically, and the notifier's
    /// background is `!= focused` either way — so `Minimised` here
    /// is behavior-identical (flagged deviation).
    pub(crate) fn on_visibility_clock(&mut self, visible: bool, secs: f64) {
        self.window_visible_track = Some(visible);
        let activity = if visible {
            starsync_core::WindowActivity::Unfocused
        } else {
            starsync_core::WindowActivity::Minimised
        };
        self.window_activity_at(activity, (secs * 1000.0) as i64);
    }

    /// `App::on_focus` adapter: focused counts as input and clears
    /// the minimised clock (Dart `window(Focused)`); unfocused
    /// clears the minimised clock too (Dart's quirk, preserved).
    pub(crate) fn on_focus_clock(&mut self, focused: bool, secs: f64) {
        let activity = if focused {
            starsync_core::WindowActivity::Focused
        } else {
            starsync_core::WindowActivity::Unfocused
        };
        self.window_activity_at(activity, (secs * 1000.0) as i64);
        if focused {
            // Coming to the front looks for an invite on the
            // clipboard (Dart `watchActivity` on focused).
            self.request_clipboard_offer_check();
        }
    }

    /// One AFK tick (Dart `_tickAfk`): the session's standing,
    /// whether the group plays and whether alone, into the watch;
    /// the step out as a presence intent.
    pub(crate) fn tick_afk_at(&mut self, now_ms: i64) -> bool {
        self.afk_ensure(now_ms);
        let Some(side) = &mut self.sync else { return false };
        let self_presence = if side.conn.state().online() {
            side.coord
                .last_state()
                .and_then(|state| {
                    state
                        .members
                        .iter()
                        .find(|m| m.id == side.coord.own_member_id() && !side.coord.own_member_id().is_empty())
                })
                .and_then(|me| (!me.gone()).then(|| me.presence_parsed()))
        } else {
            None
        };
        let playing = side.coord.transport() == Some("playing");
        let alone = side.coord.is_alone();
        let step = self.afk.tick(now_ms, self_presence, playing, alone);
        let msgs = match step {
            starsync_core::AfkStep::Afk => side.coord.set_afk_self(),
            starsync_core::AfkStep::OutMinimised => {
                side.coord.set_out_self(Some(starsync_core::PresenceReason::Minimised))
            }
            starsync_core::AfkStep::Back => side.coord.join_self(),
            starsync_core::AfkStep::Stay => Vec::new(),
        };
        if step != starsync_core::AfkStep::Stay {
            let line = match step {
                starsync_core::AfkStep::Afk => "afk: no input while nothing plays",
                starsync_core::AfkStep::OutMinimised => "out: minimised while it plays",
                starsync_core::AfkStep::Back => "afk: back",
                starsync_core::AfkStep::Stay => "",
            };
            self.diag(line);
            self.send_msgs(msgs);
            true
        } else {
            false
        }
    }

    /// Per-poll AFK work on the Tx clock: visibility safety net
    /// (`Tx::window_visible` transitions the hook may have missed)
    /// and the 1 s tick.
    pub(crate) fn poll_afk(&mut self, now_secs: f64, tx: &mut Tx) -> bool {
        let now_ms = (now_secs * 1000.0) as i64;
        let visible = tx.window_visible();
        match self.window_visible_track {
            None => {
                self.window_visible_track = Some(visible);
                if !visible {
                    self.on_visibility_clock(false, now_secs);
                }
            }
            Some(prev) if prev != visible => {
                self.on_visibility_clock(visible, now_secs);
            }
            _ => {}
        }
        self.afk_ensure(now_ms);
        if now_ms - self.afk_last_tick_ms >= 1000 {
            self.afk_last_tick_ms = now_ms;
            return self.tick_afk_at(now_ms);
        }
        false
    }

    /// Auto-hide: while playing with no move for 3 s (and no scrub
    /// running) the transport row hides; paused or scrubbing always
    /// shows. Simple version — see the slice report.
    /// The mpv `sub-pos` for the current lift state (Dart
    /// `subtitleLiftPos`): bottom subtitles above the control bar
    /// while it is up, when the setting is on; 100 (the file's own
    /// placement) otherwise. The stepped 4-frame glide of Dart's
    /// SubtitleLifter is not reproduced — the value steps at once.
    pub(crate) fn current_sub_pos(&self) -> f64 {
        if self.settings.lift_subtitles && self.transport_visible && self.player_mode() == PlayerMode::Full {
            // The Minimal bar covers the bottom 90 logical px while
            // shown (session.rs bottom_h); the view is the picture
            // here (no letterbox term — the fitted size is not
            // tracked separately, flagged in the slice report).
            starsync_core::settings_schema::subtitle_lift_pos(
                f64::from(self.video_size.0),
                f64::from(self.video_size.1),
                f64::from(self.video_size.0),
                f64::from(self.video_size.1),
                90.0,
                8.0,
            )
        } else {
            100.0
        }
    }

    /// Push the current `sub-pos` onto [session] (live lift changes
    /// and fresh opens).
    pub(crate) fn apply_sub_pos_to(&self, session: &Session) {
        session.set_sub_pos(self.current_sub_pos());
    }

    /// Dart `_turnShadersOff`: save the preset off and say why.
    fn turn_shaders_off(&mut self, now: f64, message: String) {
        self.settings.set_shader_preset(starsync_core::ShaderPreset::Off);
        self.show_toast_at(now, message);
    }

    /// Apply the player's settings to the live session (Dart's
    /// `applyShaders(announce: true)` plus the sub-scale/hwdec/lift
    /// live applies): subtitle size, decoder, then the shader
    /// choice with read-back verification. A problem (missing file,
    /// separator in a path, no custom files, unpack failure, or mpv
    /// not taking the list) turns shaders off — saved — with a
    /// toast; success announces `Shaders: <label>`. With no player
    /// the choice is only stored (Dart's early return), and the
    /// open-time check reports a bad saved choice once media opens.
    pub(crate) fn apply_player_settings_live(&mut self, now: f64) {
        let Some(session) = &self.session else { return };
        session.set_sub_scale(self.settings.sub_scale);
        session.set_hwdec(&self.settings.effective_hwdec());
        let label = starsync_core::settings_schema::shader_label(
            self.settings.shader_preset,
            self.settings.shader_quality,
        );
        let (paths, mut problem) = shader_choice(&self.settings);
        let value = starsync_core::settings_schema::join_shader_paths(&paths);
        let got = session.set_glsl_shaders(&value);
        if problem.is_none()
            && !starsync_core::settings_schema::shader_list_matches(&paths, got.as_deref())
        {
            let _ = session.set_glsl_shaders("");
            problem = Some("mpv did not take them".to_owned());
        }
        self.apply_sub_pos_to(session);
        match problem {
            Some(problem) => {
                self.turn_shaders_off(now, format!("{label} failed: {problem} — turned off"))
            }
            None => self.show_toast_at(now, format!("Shaders: {label}")),
        }
    }

    /// The saved shader choice cannot run (see `shader_choice`):
    /// turn it off (saved) with Dart's failure toast. Called from
    /// poll while a player exists, so a bad choice persisted from
    /// an earlier session is reported once, at the first open that
    /// would have used it. True when it turned shaders off.
    pub(crate) fn shader_failure_at_open(&mut self, now: f64) -> bool {
        let (_paths, Some(problem)) = shader_choice(&self.settings) else {
            return false;
        };
        let label = starsync_core::settings_schema::shader_label(
            self.settings.shader_preset,
            self.settings.shader_quality,
        );
        self.turn_shaders_off(now, format!("{label} failed: {problem} — turned off"));
        true
    }

    /// mpv logged a render error while shaders are on (Dart
    /// `_onLog`): clear them on the session, save off, toast. The
    /// caller drains `Session::take_shader_error` after each poll.
    pub(crate) fn shader_log_failed(&mut self, text: &str, now: f64) {
        if self.settings.shader_preset == starsync_core::ShaderPreset::Off {
            return;
        }
        if let Some(session) = &self.session {
            let _ = session.set_glsl_shaders("");
        }
        self.turn_shaders_off(
            now,
            format!("Shaders failed in mpv ({text}) — turned off"),
        );
    }

    pub(crate) fn update_transport_visibility(&mut self, now: f64) -> bool {
        let show = self.paused
            || self.scrub_pos.is_some()
            || self.more_menu_open
            || self.track_menu.is_some()
            || self.chapters_menu_open
            || self.player_panel_open
            || self.queue_panel_open
            || self
                .last_pointer_at
                .is_none_or(|at| now - at < 3.0);
        if show != self.transport_visible {
            self.transport_visible = show;
            true
        } else {
            false
        }
    }
    // Every change applies right away (GUIDE Settings): these methods
    // persist via the store and push the value onto the live session
    // / gesture / coordinator where Dart does.

    pub(crate) fn select_settings_section(&mut self, section: SettingsSection) {
        self.settings_section = section;
    }

    pub(crate) fn toggle_settings_fold(&mut self, fold: &'static str, now: f64) {
        let was_open = self.settings_fold_open(fold);
        let from = self.fold_progress(fold, was_open);
        if was_open {
            self.settings_open_folds.retain(|f| *f != fold);
        } else {
            self.settings_open_folds.push(fold);
        }
        self.fold_anims.insert(fold, FoldAnim { start: now, from, to_open: !was_open });
    }

    pub(crate) fn settings_fold_open(&self, fold: &'static str) -> bool {
        self.settings_open_folds.contains(&fold)
    }

    /// Toggle a player-panel fold section (inverted storage:
    /// `panel_folded` lists the closed ones), starting its height
    /// animation from the current eased progress.
    /// "All settings" (Dart `settingsPageFor`, session_player.dart:
    /// over-video → Notifications, the rest → Player): close the
    /// panel and open that Settings page (the full player shrinks
    /// to the mini, as Dart's `_selectTab`).
    pub(crate) fn open_panel_all_settings(&mut self) {
        let section = if self.panel_last_section == "over-video" {
            SettingsSection::Notifications
        } else {
            SettingsSection::Player
        };
        self.player_panel_open = false;
        self.settings_section = section;
        self.select_tab(ShellTab::Settings);
    }

    pub(crate) fn toggle_panel_fold(&mut self, section: &'static str, now: f64) {
        self.panel_last_section = section;
        let was_folded = self.panel_folded.contains(&section);
        let from = self.fold_progress(section, !was_folded);
        if was_folded {
            self.panel_folded.retain(|f| *f != section);
        } else {
            self.panel_folded.push(section);
        }
        self.fold_anims.insert(section, FoldAnim { start: now, from, to_open: was_folded });
    }

    /// Eased 0..1 open progress for [fold] against the target
    /// [open] (Dart `AnimatedSize` over `easeTime`): no animation
    /// recorded settles at the target.
    pub(crate) fn fold_progress(&self, fold: &str, open: bool) -> f32 {
        match self.fold_anims.get(fold) {
            None => if open { 1.0 } else { 0.0 },
            Some(a) => {
                let t = ((self.ui_clock - a.start) / FOLD_DURATION_SECS).clamp(0.0, 1.0) as f32;
                if t >= 1.0 {
                    return if a.to_open { 1.0 } else { 0.0 };
                }
                let eased = rune::Easing::cubic(0.4, 0.0, 0.2, 1.0).eval(t);
                let target = if a.to_open { 1.0 } else { 0.0 };
                a.from + (target - a.from) * eased
            }
        }
    }

    /// Whether any fold animation is still running (poll keeps
    /// waking while true so the glide lands without input).
    pub(crate) fn fold_animating(&self) -> bool {
        self.fold_anims
            .values()
            .any(|a| self.ui_clock - a.start < FOLD_DURATION_SECS)
    }

    pub(crate) fn set_fold_measured(&mut self, fold: &'static str, height: f32) {
        if height > 0.0 {
            self.fold_measured.insert(fold, height);
        }
    }

    pub(crate) fn fold_measured_h(&self, fold: &str) -> f32 {
        self.fold_measured.get(fold).copied().unwrap_or(0.0)
    }

    /// Subtitle size (mpv `sub-scale`): stored and live.
    pub(crate) fn set_sub_scale_live(&mut self, value: f64) {
        self.settings.set_sub_scale(value);
        if let Some(session) = &self.session {
            session.set_sub_scale(self.settings.sub_scale);
        }
    }

    /// Subtitles above the controls (mpv `sub-pos`): stored and live.
    pub(crate) fn set_lift_subtitles_live(&mut self, on: bool) {
        self.settings.set_lift_subtitles(on);
        if let Some(session) = &self.session {
            self.apply_sub_pos_to(session);
        }
    }

    /// Hardware-decoding mode: stored and live (`SYNC_RELAY_HWDEC`
    /// still wins, in `effective_hwdec`).
    pub(crate) fn set_hwdec_mode_live(&mut self, mode: starsync_core::HwdecMode) {
        self.settings.set_hwdec_mode(mode);
        if let Some(session) = &self.session {
            session.set_hwdec(&self.settings.effective_hwdec());
        }
    }

    /// The hwdec Custom text on edit: stored (Dart stores on change;
    /// Enter applies it live).
    pub(crate) fn on_hwdec_custom_edited(&mut self) {
        let value = self.hwdec_custom_text.text.clone();
        self.settings.set_hwdec_custom(&value);
    }

    pub(crate) fn apply_hwdec_custom_live(&mut self) {
        if let Some(session) = &self.session {
            session.set_hwdec(&self.settings.effective_hwdec());
        }
    }

    /// Shader preset/quality: stored and put on the running player
    /// (Dart `applyShaderChoice` announces the result — the missing-
    /// file toast when the custom files are gone).
    pub(crate) fn set_shader_preset_live(&mut self, preset: starsync_core::ShaderPreset, now: f64) {
        self.settings.set_shader_preset(preset);
        self.apply_player_settings_live(now);
    }

    pub(crate) fn set_shader_quality_live(&mut self, quality: starsync_core::ShaderQuality, now: f64) {
        self.settings.set_shader_quality(quality);
        self.apply_player_settings_live(now);
    }

    /// Custom shader files picked (Dart `CustomShaderFiles._addFiles`):
    /// appended deduped; when Custom is the choice they go on live.
    pub(crate) fn add_custom_shader_files(&mut self, paths: Vec<String>, now: f64) {
        self.settings.add_custom_shaders(&paths);
        if self.settings.shader_preset == starsync_core::ShaderPreset::Custom {
            self.apply_player_settings_live(now);
        }
    }

    pub(crate) fn remove_custom_shader_live(&mut self, index: usize, now: f64) {
        self.settings.remove_custom_shader(index);
        if self.settings.shader_preset == starsync_core::ShaderPreset::Custom {
            self.apply_player_settings_live(now);
        }
    }

    /// BRB / continue-without holds: stored and into the gesture now
    /// (Dart: the next press uses them).
    pub(crate) fn set_brb_hold_live(&mut self, ms: i64) {
        self.settings.set_brb_hold(ms);
        self.space.timing = self.settings.space_timing();
    }

    pub(crate) fn set_continue_hold_live(&mut self, ms: i64) {
        self.settings.set_continue_hold(ms);
        self.space.timing = self.settings.space_timing();
    }

    /// Sharp video (screen-res rendering): stored and onto the live
    /// session's render cap.
    pub(crate) fn set_screen_res_video_live(&mut self, on: bool) {
        self.set_screen_res_video(on);
    }

    /// The config-address field on edit: stored when it is a web
    /// address (or empty); invalid text stays in the field with the
    /// error line (Dart `ConfigAddressSetting`).
    pub(crate) fn on_config_address_edited(&mut self) {
        let value = self.config_address_text.text.clone();
        if config_address_valid(&value) {
            self.settings.set_config_address(&value);
        }
    }

    // -- profile edits (Party → You; Dart Profile) ---------------------

    /// The name field on edit: stored trimmed at once (Dart's signal
    /// updates live); the push waits 600 ms for the typing to settle.
    pub(crate) fn on_party_name_edited(&mut self) {
        let value = self.party_name.text.clone();
        if self.settings.set_profile_name(&value) {
            self.profile_pending_name = Some((self.settings.name.clone(), wall_secs() + 0.6));
        }
    }

    /// A colour pick (swatch or typed hex): shows at once; goes out
    /// (and is stored) once it settles (Dart's 250 ms).
    pub(crate) fn on_party_color_picked(&mut self, wire: &str) {
        let cleaned = starsync_core::protocol::clean_member_color(wire);
        if cleaned.is_empty() || cleaned == self.settings.profile_color {
            return;
        }
        self.settings.set_profile_color_wire(&cleaned);
        self.profile_pending_color = Some((cleaned, wall_secs() + 0.25));
    }

    /// The hex field on a valid typed colour: applies it (Dart
    /// `ColorPicker._typed` sends on every valid parse).
    pub(crate) fn on_party_hex_edited(&mut self) {
        if let Some(wire) = starsync_core::settings_schema::color_from_hex(&self.party_hex.text) {
            self.on_party_color_picked(&wire);
        }
    }

    /// Settle due profile pushes (called from `poll` on the wall
    /// clock): one `profile` frame per settled field, like Dart's
    /// timers. Returns true when a frame went out. An empty pending
    /// name (field cleared) never pushes (Dart ignores empties).
    pub(crate) fn poll_profile_pushes_at(&mut self, now_secs: f64) -> bool {
        let mut changed = false;
        if let Some((name, deadline)) = self.profile_pending_name.clone() {
            if now_secs >= deadline {
                self.profile_pending_name = None;
                if !name.trim().is_empty() {
                    if let Some(side) = &mut self.sync {
                        let msgs = side.coord.profile_intent(Some(&name), None, None);
                        self.send_msgs(msgs);
                        changed = true;
                    }
                }
            }
        }
        if let Some((color, deadline)) = self.profile_pending_color.clone() {
            if now_secs >= deadline {
                self.profile_pending_color = None;
                if let Some(side) = &mut self.sync {
                    let msgs = side.coord.profile_intent(None, None, Some(&color));
                    self.send_msgs(msgs);
                    changed = true;
                }
            }
        }
        changed
    }

    /// A picture picked in the file dialog: shrunk/capped per Dart's
    /// avatar rules, stored, pushed at once (Dart `setPicture`).
    /// Errors land in [party_avatar_error] in Dart's words.
    pub(crate) fn on_avatar_file_picked(&mut self, path: &std::path::Path, scale: f32) {
        match crate::state::settings::encode_avatar_file(&path.to_string_lossy()) {
            Ok(b64) => {
                self.party_avatar_error = None;
                self.settings.set_avatar_b64(b64.clone());
                self.refresh_own_avatar_image(scale);
                if let Some(side) = &mut self.sync {
                    let msgs = side.coord.profile_intent(None, Some(&b64), None);
                    self.send_msgs(msgs);
                }
            }
            Err(message) => self.party_avatar_error = Some(message),
        }
    }

    /// Remove the profile picture: stored clear + pushed `""`.
    pub(crate) fn remove_profile_picture(&mut self) {
        self.settings.clear_avatar();
        self.own_avatar_image = None;
        self.own_avatar_stamp = avatar_stamp("");
        self.party_avatar_error = None;
        if let Some(side) = &mut self.sync {
            let msgs = side.coord.profile_intent(None, Some(""), None);
            self.send_msgs(msgs);
        }
    }

    /// Decode the stored profile picture into the strip's image when
    /// it changed (the stamp is a cheap FNV-1a of the base64).
    pub(crate) fn refresh_own_avatar_image(&mut self, scale: f32) {
        let stamp = avatar_stamp(&self.settings.avatar_png_b64);
        if stamp == self.own_avatar_stamp {
            return;
        }
        self.own_avatar_stamp = stamp;
        self.own_avatar_image = match self.settings.avatar_png_bytes() {
            Some(bytes) => self
                .image_cache
                .as_ref()
                .map(|cache| cache.load_scaled(bytes, 128.0, scale)),
            None => None,
        };
    }

    /// Your decoded picture when ready (the strip falls back to the
    /// initial on your colour until — or unless — it decodes).
    pub(crate) fn own_avatar(&self) -> Option<&rune::Image> {
        self.own_avatar_image
            .as_ref()
            .filter(|img| img.is_ready() && img.error().is_none())
    }

    /// A member's fetched picture by content hash, when it landed.
    pub(crate) fn member_avatar(&self, hash: &str) -> Option<&rune::Image> {
        if hash.is_empty() {
            return None;
        }
        self.member_avatars
            .get(hash)
            .filter(|img| img.is_ready() && img.error().is_none())
    }

    /// Drain picture fetches, fetch hashes the latest state wants
    /// (ahead of use, Dart PictureCache), and refresh the own
    /// picture. Bounded cache (32, Dart `keep`); failures retry
    /// after 10 s. Returns true on a visible change.
    pub(crate) fn poll_avatars(&mut self, tx: &mut Tx) -> bool {
        let mut changed = false;
        let scale = tx.scale();
        self.refresh_own_avatar_image(scale);
        let mut results: Vec<(u64, Result<Vec<u8>, String>)> = Vec::new();
        results.extend(self.avatar_fake_results.drain(..));
        if let Some(fetcher) = &self.avatar_fetcher {
            results.extend(fetcher.drain());
        }
        // Live hashes from the latest state (for eviction + wants).
        let live: Vec<String> = self
            .sync
            .as_ref()
            .map(|side| {
                side.coord
                    .members()
                    .iter()
                    .filter_map(|m| m.avatar_hash.clone())
                    .filter(|h| !h.is_empty())
                    .collect()
            })
            .unwrap_or_default();
        for (generation, result) in results {
            let Some(hash) = self.avatar_inflight.remove(&generation) else {
                continue;
            };
            match result {
                Ok(bytes) => {
                    if let Some(cache) = &self.image_cache {
                        let image = cache.load_scaled(bytes, 96.0, scale);
                        self.insert_member_avatar(hash.clone(), image, &live);
                        self.avatar_failed_at.remove(&hash);
                        changed = true;
                    }
                }
                Err(_) => {
                    self.avatar_failed_at.insert(hash, std::time::Instant::now());
                }
            }
        }
        // Want every live hash we do not have (Dart fetches ahead).
        let Some(side) = &self.sync else { return changed };
        let token = side.conn.token().to_owned();
        let endpoint = side.conn.params().map(|p| (p.host.clone(), p.port));
        let (Some((host, port)), fetcher) = (endpoint, self.avatar_fetcher.clone()) else {
            return changed;
        };
        if token.is_empty() {
            return changed;
        }
        for hash in &live {
            if self.member_avatars.contains_key(hash) || self.avatar_inflight.values().any(|h| h == hash) {
                continue;
            }
            if let Some(at) = self.avatar_failed_at.get(hash) {
                if at.elapsed() < std::time::Duration::from_secs(10) {
                    continue;
                }
            }
            self.avatar_gen += 1;
            let generation = self.avatar_gen;
            self.avatar_inflight.insert(generation, hash.clone());
            match &fetcher {
                Some(fetcher) => fetcher.fetch(generation, &avatars::avatar_url(&host, port, &token, hash)),
                None => {
                    // No worker (tests): the want is recorded; a fake
                    // result can still land for this generation.
                    let _ = generation;
                }
            }
        }
        changed
    }

    fn insert_member_avatar(&mut self, hash: String, image: rune::Image, live: &[String]) {
        const KEEP: usize = 32;
        if !self.member_avatars.contains_key(&hash) {
            self.member_avatar_order.push_back(hash.clone());
            while self.member_avatars.len() >= KEEP {
                // Evict the oldest picture not in the latest state
                // (Dart PictureCache), else the oldest outright.
                let victim = self
                    .member_avatar_order
                    .iter()
                    .find(|h| !live.contains(h))
                    .cloned()
                    .or_else(|| self.member_avatar_order.front().cloned());
                match victim {
                    Some(victim) => {
                        self.member_avatars.remove(&victim);
                        self.member_avatar_order.retain(|h| h != &victim);
                    }
                    None => break,
                }
            }
        }
        self.member_avatars.insert(hash, image);
    }

    /// Your server fields on edit: the port stores only when it is a
    /// number in 1..=65535 (the field shows Dart's error until then);
    /// the password stores as typed.
    pub(crate) fn on_host_port_edited(&mut self) {
        let value = self.host_port_text.text.clone();
        if host_port_valid(&value) {
            self.settings.set_host_port(&value);
        }
    }

    pub(crate) fn on_host_secret_edited(&mut self) {
        let value = self.host_secret_text.text.clone();
        self.settings.set_host_secret(&value);
    }

}

/// Dart `_ConfigAddressSettingState._valid`: empty, or an http(s)
/// URL with a host.
pub(crate) fn config_address_valid(value: &str) -> bool {
    let value = value.trim();
    if value.is_empty() {
        return true;
    }
    let Some((scheme, rest)) = value.split_once("://") else {
        return false;
    };
    if scheme != "https" && scheme != "http" {
        return false;
    }
    let host = rest.split(['/', '?', '#']).next().unwrap_or("");
    !host.is_empty()
}

/// FNV-1a stamp of the stored avatar base64 (change detection for
/// the decoded strip image).
fn avatar_stamp(b64: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in b64.bytes() {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    format!("{}:{hash:016x}", b64.len())
}

/// Dart `YourServerPanel.portProblem`: a number from 1 to 65535.
pub(crate) fn host_port_valid(value: &str) -> bool {
    match value.trim().parse::<i64>() {
        Ok(n) => (1..=65535).contains(&n),
        Err(_) => false,
    }
}


/// The cookies summary line for a stored source (settings_tab.dart
/// `_summary`): Netscape/JSON file counts are read bounded; the
/// browser names itself; nothing is "No cookies: …".
fn cookies_summary_for(file: &str, browser: &str, profile: &str) -> String {
    if !browser.trim().is_empty() {
        let who = browser.trim();
        let cap = who.chars().next().map(|c| c.to_uppercase().collect::<String>() + &who[c.len_utf8()..]).unwrap_or_else(|| who.to_owned());
        return if profile.trim().is_empty() {
            format!("From {cap}")
        } else {
            format!("From {cap} (profile {})", profile.trim())
        };
    }
    if file.trim().is_empty() {
        return "No cookies: yt-dlp visits sites as a guest".to_owned();
    }
    use std::io::Read as _;
    let Ok(mut handle) = std::fs::File::open(file.trim()) else {
        return "No cookies: yt-dlp visits sites as a guest".to_owned();
    };
    let mut text = String::new();
    let _ = handle.take(1024 * 1024).read_to_string(&mut text);
    let (count, mut sites) = count_cookies(&text);
    sites.sort();
    sites.dedup();
    if count == 0 {
        return "No cookies: yt-dlp visits sites as a guest".to_owned();
    }
    let noun = if count == 1 { "cookie" } else { "cookies" };
    if sites.len() <= 3 {
        format!("{count} {noun} for {}", sites.join(", "))
    } else {
        format!("{count} {noun} for {} sites", sites.len())
    }
}

/// Count cookies + sites in a Netscape cookies.txt or a JSON export
/// (Dart `parseCookies`, cookies.dart): Netscape lines are
/// tab-separated with the domain first; JSON exports are arrays of
/// objects with a `domain` string.
fn count_cookies(text: &str) -> (usize, Vec<String>) {
    let trimmed = text.trim();
    if trimmed.starts_with('[') {
        if let Ok(serde_json::Value::Array(list)) = serde_json::from_str::<serde_json::Value>(trimmed) {
            let mut sites = Vec::new();
            let mut count = 0;
            for entry in &list {
                if let Some(domain) = entry.get("domain").and_then(|v| v.as_str()) {
                    count += 1;
                    sites.push(domain.trim_start_matches('.').to_owned());
                }
            }
            return (count, sites);
        }
    }
    let mut count = 0;
    let mut sites = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        // `#HttpOnly_` lines are real cookies (Dart parseCookies).
        let line = line.strip_prefix("#HttpOnly_").map(|rest| {
            // Rebuild the tab-separated fields after the prefix.
            // (The prefix glued onto the domain; keep it simple:
            // count the line as a cookie line.)
            rest
        }).unwrap_or(line);
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut parts = line.split('\t');
        if let Some(domain) = parts.next() {
            // Netscape: domain, tailmatch, path, secure, expiry, name, value.
            if parts.next().is_some() && parts.nth(4).is_some() {
                count += 1;
                sites.push(domain.trim_start_matches('.').to_owned());
            }
        }
    }
    (count, sites)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cookies_count_netscape_and_json() {
        let netscape = "# Netscape HTTP Cookie File\n.example.com\tTRUE\t/\tTRUE\t1893456000\tsid\tabc\n\
                        .youtube.com\tTRUE\t/\tFALSE\t1893456000\tVISITOR\txyz\n\
                        #HttpOnly_.example.com\tTRUE\t/\tTRUE\t1893456000\th\tv\n";
        let (count, mut sites) = count_cookies(netscape);
        assert_eq!(count, 3, "#HttpOnly_ lines are real cookies; the header comment is not");
        sites.sort();
        sites.dedup();
        assert_eq!(sites, ["example.com", "youtube.com"]);

        let json = r#"[{"domain":".bilibili.com","name":"a"},{"domain":"x.com"}]"#;
        let (count, mut sites) = count_cookies(json);
        assert_eq!(count, 2);
        sites.sort();
        assert_eq!(sites, ["bilibili.com", "x.com"]);

        assert_eq!(count_cookies(""), (0, Vec::new()));
        assert_eq!(count_cookies("garbage line\n"), (0, Vec::new()));
    }

    #[test]
    fn cookies_summary_sources() {
        assert_eq!(cookies_summary_for("", "", ""), "No cookies: yt-dlp visits sites as a guest");
        assert_eq!(cookies_summary_for("", "firefox", ""), "From Firefox");
        assert_eq!(cookies_summary_for("", "chrome", "work"), "From Chrome (profile work)");
        assert_eq!(cookies_summary_for("/nonexistent/cookies.txt", "", ""), "No cookies: yt-dlp visits sites as a guest");
    }

    #[test]
    fn host_port_and_config_address_validation() {
        assert!(host_port_valid("8080"));
        assert!(host_port_valid(" 1 "));
        assert!(host_port_valid("65535"));
        assert!(!host_port_valid("0"));
        assert!(!host_port_valid("65536"));
        assert!(!host_port_valid("abc"));
        assert!(!host_port_valid(""));
        assert!(config_address_valid(""));
        assert!(config_address_valid("https://cfg.example.com/x.json"));
        assert!(config_address_valid("http://localhost:9000"));
        assert!(!config_address_valid("cfg.example.com"));
        assert!(!config_address_valid("ftp://x.example"));
        assert!(!config_address_valid("https://"));
    }
}