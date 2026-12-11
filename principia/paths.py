"""Repository paths shared by every subcommand: repo root, log/, caches and state files."""
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
TOOLS = ROOT / "tools"
LOG = ROOT / "log"
NOTES_MD = ROOT / "NOTES.md"
LIBRARY = ROOT / "work" / "library"

# caches (gitignored)
NOTES_CACHE = LOG / "notes_cache"
FEED_CACHE = LOG / "feed_cache.json"
TRACKER_CACHE = LOG / "tracker_cache.json"
NOTE_INDEX = LOG / "note_index.json"

# watcher state and logs
WATCH_STATE = LOG / "watch_state.json"
CHAT_DIGEST = LOG / "chat_digest.log"
PARTS_STATE = LOG / "parts_state.json"
PARTS_CHANGES = LOG / "parts_changes.log"
SKIP_PARTS = LOG / "skip_parts.txt"
ACTIVE = LOG / "active.md"
WATCH_JSON = LOG / "watch.json"
LINES_JSON = LOG / "lines.json"
BACKLOG_JSON = LOG / "backlog.json"
WORKERS_JSONL = LOG / "workers.jsonl"
DIGEST_MD = LOG / "digest.md"



def sessions():
    """Claude Code transcripts of this project (begin/finish/logrun, pj find); from principia.toml."""
    from principia import config
    return config.get().sessions_dir
