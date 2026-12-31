"""Code freshness for people running a clone of the public repo (makmanalp/principia-coordinator).

  daily()                the ONE once-a-day check (release manifest vs this code), shared with unified_export.maybe_refresh
  nudge(argv)            after `./p lit` / `./p prior`: REQUIRED line (release needs newer code; prints even if silenced) or
                         OPTIONAL line (checkout behind main)
  commits_behind(sha)    how many commits HEAD is behind `sha` (or main), via GitHub's compare API; None when unknown
  is_public_checkout()   True only when `origin` points at the public repo (our private coordinator checkout: False)

Never runs `git pull`, never raises, silent offline. Silence: PRINCIPIA_NO_UPDATE_CHECK=1. The daily stamp lives in the
snapshot cache dir (unified_export.cache_dir()/code_check.json). Machine output (--json) is never touched.
"""
import json
import os
import subprocess
import sys
import time
import urllib.request

from principia import flags, paths, publish_config
from principia.litkit import net

REPO = publish_config.repo()  # principia/publish_config.py
API = f"https://api.github.com/repos/{REPO}/compare/%s...main"
UA = "principia-cli (update check)"
EVERY = 86400


def disabled():
    return flags.get("PRINCIPIA_NO_UPDATE_CHECK")


def _git(*args):
    try:
        r = subprocess.run(["git", "-C", str(paths.ROOT), *args], capture_output=True, text=True, timeout=5,
                           env=dict(os.environ, GIT_TERMINAL_PROMPT="0"))
        return r.stdout.strip() if r.returncode == 0 else ""
    except (OSError, subprocess.SubprocessError):
        return ""


def is_public_checkout():
    """A git checkout whose origin is the public repo. Our private coordinator repo (other or no origin) is not."""
    url = _git("remote", "get-url", "origin").lower().removesuffix(".git").rstrip("/")
    return bool(url) and url.endswith(("github.com/" + REPO, "github.com:" + REPO))


def head():
    return _git("rev-parse", "HEAD")


def _api(url, timeout=4):
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "application/vnd.github+json"})
    with net.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read())


def commits_behind(target="main"):
    """Commits in `target` (a sha or 'main') that HEAD lacks; 0 when up to date or ahead; None when unknown
    (offline, rate limited, HEAD not in the public repo, not a git checkout)."""
    h = head()
    if not h:
        return None
    try:
        d = _api(f"https://api.github.com/repos/{REPO}/compare/{h}...{target}")
        return int(d["ahead_by"])  # compare base...head: "ahead_by" = commits the target has beyond HEAD
    except Exception:  # noqa: BLE001  offline, 404 (unpublished local commits), 403 (rate limit), bad JSON
        return None


def _state_path():
    from principia import unified_export
    return unified_export.cache_dir() / "code_check.json"


def due(now=None):
    try:
        return (now or time.time()) - json.loads(_state_path().read_text()).get("checked", 0) >= EVERY
    except (OSError, ValueError):
        return True


def _stamp(**kw):
    try:
        _state_path().parent.mkdir(parents=True, exist_ok=True)
        _state_path().write_text(json.dumps(dict(kw, checked=time.time())))
    except OSError:
        pass


def _memo():
    from principia import unified_export
    return unified_export._STATE  # per process; tests reset it with the rest of the snapshot state


def daily():
    """THE once-a-day check, shared by the snapshot refresh and the nudge: fetches the release manifest once and
    decides whether this code can read it. -> None when a check already happened within a day, else
    dict(manifest=<dict|None when offline/disabled>, incompatible=<Incompatible|None>). Memoised per process."""
    m = _memo()
    if "daily" in m:
        return m["daily"]
    r = None
    if due():
        from principia import unified_export as X
        man = None
        if not X.disabled():
            try:
                man = X.fetch_manifest()
            except Exception:  # noqa: BLE001  offline: silent
                pass
        inc = X.compat(man) if man else None
        if inc:
            inc.manifest = man
        _stamp(required=bool(inc))
        r = dict(manifest=man, incompatible=inc)
    m["daily"] = r
    return r


def report_incompatible(inc, log, have=None):
    """The REQUIRED / older line, once per process. A newer snapshot (code must be pulled) prints even when the
    update check is silenced, since otherwise the user stays stale without knowing."""
    m = _memo()
    if m.get("reported"):
        return
    if inc.kind == "newer" or not disabled():
        from principia import unified_export as X
        m["reported"] = True
        log(X.explain(inc, getattr(inc, "manifest", None), have))


def message(n):
    return f"principia: your checkout is {n} commit{'s' * (n != 1)} behind main; `git pull` in {paths.ROOT} for the latest fixes"


def nudge(argv=(), out=None):
    """After `./p lit` / `./p prior`: the one daily message, at two levels. REQUIRED: the release needs newer code
    (the index cannot update until `git pull`). OPTIONAL: compatible snapshot but the checkout is behind main.
    Returns the line printed or None."""
    out = out or sys.stderr
    if "--json" in argv or not (is_public_checkout() or _memo().get("daily")):
        return None
    r = daily()
    if not r:
        return None
    lines = []
    if r["incompatible"]:
        report_incompatible(r["incompatible"], lines.append)
    elif not disabled() and is_public_checkout():
        n = commits_behind()
        if n:
            lines.append(message(n))
    for l in lines:
        print(l, file=out)
    return lines[0] if lines else None
