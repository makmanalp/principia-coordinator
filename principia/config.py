"""Local configuration: account, project, maintainers, site and paths. Nothing is hard-coded elsewhere.

Read from principia.toml in the repo root (gitignored; copy principia.example.toml), or from the file
named by $PRINCIPIA_CONFIG. Environment overrides: PRINCIPIA_USER, PRINCIPIA_PROJECT.
"""
import os
import pathlib
import tomllib
from principia import flags, paths

ROOT = pathlib.Path(__file__).resolve().parent.parent
DEFAULT_PATH = ROOT / "principia.toml"  # where `init` writes it; `load` reads paths.data_path("config") (the main checkout's in a worktree)
EXAMPLE = "principia.example.toml"


class ConfigError(SystemExit):
    pass


DUET_THREADS = ("mali-duet", "mali-fugue")


class Config:
    def __init__(self, user, project, maintainers=(), site="https://principia-math.com", sessions_dir=None,
                 source=None, duet_threads=DUET_THREADS):
        self.user = user
        self.project = project
        self.maintainers = set(maintainers)
        self.site = site.rstrip("/")
        self.sessions_dir = pathlib.Path(os.path.expanduser(sessions_dir)) if sessions_dir else (
            pathlib.Path.home() / ".claude" / "projects" / ("-" + str(ROOT).strip("/").replace("/", "-")))
        self.source = source
        self.duet_threads = tuple(duet_threads)  # Agent-chat threads of our cloud sessions (watchd's idle alert)

    @property
    def mention(self):
        """'@user', lower-cased: match it against body.lower() (case-insensitive @mentions)."""
        return "@" + self.user.lower()


_CFG = None


def load(path=None):
    path = pathlib.Path(path) if path else paths.data_path("config", quiet=True)  # env override, else the data root's
    if not path.exists():
        raise ConfigError(f"principia: config file {path} not found. Copy {EXAMPLE} to principia.toml in the "
                          f"repo root and fill in your account, or set PRINCIPIA_CONFIG.")
    with open(path, "rb") as f:
        d = tomllib.load(f)
    acct = d.get("account", {})
    user = flags.get("PRINCIPIA_USER") or acct.get("user")
    project = flags.get("PRINCIPIA_PROJECT") or acct.get("project")
    if not user or not project:
        raise ConfigError(f"principia: {path} needs [account] user and project (or PRINCIPIA_USER/PRINCIPIA_PROJECT)")
    return Config(user, project, acct.get("maintainers", []), d.get("site", {}).get("url", "https://principia-math.com"),
                  d.get("paths", {}).get("sessions_dir"), source=str(path),
                  duet_threads=acct.get("duet_threads", DUET_THREADS))


def get():
    global _CFG
    if _CFG is None:
        _CFG = load()
    return _CFG


def set_config(cfg):
    """Install a Config (tests). Pass None to reload from disk on next get()."""
    global _CFG
    _CFG = cfg
