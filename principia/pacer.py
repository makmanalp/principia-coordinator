"""Per-host request pacing shared by every process, and the loop that runs the fresh-search sources side by side.

State (log/pace.json, paths "pace") holds, per host, when the next request may start and any backoff after a
429/503. `./p lit`, the nightly and a light refresh read and write the same file under a lock, so they take turns.
Pacing comes from the sources' entries in docs/LIT-SEARCH.md; HOSTS and USERS below are the one table of it in code.
"""

from __future__ import annotations

import email.utils
import json
import threading
import time
import urllib.parse
from collections.abc import Callable, Mapping
from pathlib import Path
from typing import Any, TypeVar

from principia import fileio, paths

# minimum seconds between two request starts, per host
HOSTS: dict[str, float] = {
    "export.arxiv.org": 3.1,  # arXiv's terms ask for 3 s
    "api.semanticscholar.org": 1.1,
    "zenodo.org": 2.0,
    "api.archives-ouvertes.fr": 2.0,
    "hexagonmath.org": 1.0,
    "api.zbmath.org": 1.0,
    "api.crossref.org": 1.0,
    "api.osf.io": 0.5,
    "api.figshare.com": 0.5,
    "api.openalex.org": 0.35,
}
# the other fetchers: name -> (host, their own minimum seconds between request starts, #556). Same state and backoff as
# HOSTS, so they take turns with the lit sources on the same host.
USERS: dict[str, tuple[str, float]] = {
    "zenodo_lean": ("zenodo.org", 3.0),
    "zenodo_links": ("zenodo.org", 1.2),
    "latex_stmts": ("ar5iv.labs.arxiv.org", 3.1),  # arXiv's terms: one request per 3 s
    "fringe": ("api.openalex.org", 0.25),  # keyless polite pool
    "oa": ("api.openalex.org", 0.35),  # work/corpus/oa.py
}
SHARED_PATH: Path | None = None  # tests point this away from the live log/pace.json
# lit.py names some hosts by source key
ALIASES = {
    "arxiv": "export.arxiv.org",
    "s2": "api.semanticscholar.org",
    "zenodo": "zenodo.org",
    "openalex-oa": "api.openalex.org",
    "hex": "hexagonmath.org",
}
T = TypeVar("T")
CAP = 600.0  # longest backoff, and longest Retry-After honoured
MIN_BACKOFF = 5.0  # first 429/503 without Retry-After; doubles while they keep coming
FORGET = 900.0  # seconds without a 429/503 after which the doubling starts over


def host_of(key_or_url: str) -> str:
    """The host a URL, a netloc or a lit pacing key stands for."""
    if "://" in key_or_url:
        key_or_url = urllib.parse.urlsplit(key_or_url).netloc
    return ALIASES.get(key_or_url, key_or_url)


def retry_after(headers: Any, now: float | None = None) -> float | None:
    """Seconds from a Retry-After header (a number or an HTTP date); None when absent or unreadable."""
    raw = str((headers.get("Retry-After") if headers else None) or "").strip()
    if raw.isdigit():
        return float(raw)
    try:
        when = email.utils.parsedate_to_datetime(raw).timestamp()
    except (TypeError, ValueError):
        return None
    return max(0.0, when - (time.time() if now is None else now))


class Pacer:
    """One view of the shared state file. Times are wall clock, so that processes can compare them."""

    def __init__(
        self,
        path: Path | None = None,
        clock: Callable[[], float] | None = None,
        sleep: Callable[[float], None] | None = None,
    ) -> None:
        self._path = path
        self.clock = clock or time.time
        self.sleep = sleep or time.sleep
        self._memory: dict[str, dict[str, float]] = {}  # used if the file fails

    @property
    def path(self) -> Path:
        return self._path or paths.data_path("pace")

    def _read(self) -> dict[str, dict[str, float]]:
        try:
            data = json.loads(self.path.read_text(encoding="utf-8"))
            return data if isinstance(data, dict) else {}
        except (OSError, ValueError):
            return dict(self._memory)

    def _update(
        self, change: Callable[[dict[str, dict[str, float]]], float | None]
    ) -> float | None:
        """Locked read-modify-write. A state file that can't be locked or written never fails a fetch."""
        try:
            with fileio.locked(self.path):
                state = self._read()
                out = change(state)
                self._memory = state
                fileio.atomic_write(self.path, json.dumps(state))
                return out
        except (OSError, TimeoutError):
            return change(self._memory)

    def penalised(self, host: str) -> bool:
        return self._read().get(host, {}).get("until", 0.0) > self.clock()

    def wait(
        self, host: str, gap: float | None = None, deadline: float | None = None
    ) -> bool:
        """Sleep until `host` has a free slot and take it. False (nothing taken) if that is after `deadline`."""
        step = HOSTS.get(host, 0.0) if gap is None else gap
        slept_to = 0.0
        while True:
            due: list[float] = []

            def claim(
                state: dict[str, dict[str, float]],
                slept_to: float = slept_to,
                due: list[float] = due,
            ) -> float | None:
                now = self.clock()
                e = state.get(host, {})
                # capped, so a damaged file or a clock change can't stall anyone
                at = min(max(e.get("next", 0.0), e.get("until", 0.0)), now + CAP)
                if deadline is not None and max(at, now) >= deadline:
                    return None
                if at > max(now, slept_to):
                    due[:] = [at, at - now]
                    return 0.0
                state[host] = {**e, "next": max(now, slept_to) + step}
                return 1.0

            got = self._update(claim)
            if got is None:
                return False
            if got:
                return True
            self.sleep(due[1])
            slept_to = due[0]

    def penalise(self, host: str, seconds: float | None = None) -> float:
        """A 429/503 from `host`: push its next slot out (Retry-After or doubling, capped). -> the delay."""

        def push(state: dict[str, dict[str, float]]) -> float:
            now = self.clock()
            e = state.get(host, {})
            strikes = e.get("strikes", 0) if now - e.get("at", 0.0) < FORGET else 0
            base = max(HOSTS.get(host, 0.0), MIN_BACKOFF)
            delay = min(CAP, max(seconds or 0.0, base * 2 ** min(strikes, 10)))
            until = max(e.get("until", 0.0), now + delay)
            state[host] = {**e, "until": until, "strikes": strikes + 1, "at": now}
            return delay

        return self._update(push) or 0.0

    def ok(self, host: str) -> None:
        """`host` answered: the next 429 starts from the short backoff again."""
        if self._read().get(host, {}).get("strikes"):

            def clear(state: dict[str, dict[str, float]]) -> None:
                state.get(host, {}).pop("strikes", None)

            self._update(clear)


def shared(sleep: Callable[[float], None] | None = None) -> Pacer:
    return Pacer(SHARED_PATH, sleep=sleep)


def take(
    user: str,
    gap: float | None = None,
    sleep: Callable[[float], None] | None = None,
) -> str:
    """Wait for `user`'s next slot on its host and take it. -> the host (for penalise/ok). gap overrides USERS'."""
    host, step = USERS[user]
    shared(sleep).wait(host, step if gap is None else gap)
    return host


def paced(
    user: str,
    call: Callable[[], T],
    gap: float | None = None,
    sleep: Callable[[float], None] | None = None,
) -> T:
    """call() in `user`'s next slot. A 429/503 pushes the host's slot back for every process; the error still raises."""
    host = take(user, gap, sleep)
    try:
        out = call()
    except Exception as e:
        if getattr(e, "code", None) in (429, 503):
            shared().penalise(host, retry_after(getattr(e, "headers", None)))
        raise
    shared().ok(host)
    return out


def run_each(
    tasks: Mapping[str, Callable[[float | None], None]],
    seconds: Callable[[str], float],
) -> dict[str, bool]:
    """Run every task in its own thread, so a source waiting on a slow or backing-off host delays nobody else.
    Each gets its deadline (wall clock; None when seconds(name) <= 0). -> name -> finished by its deadline; one
    that didn't is left behind (daemon thread), and the caller must not wait for what it does later."""
    threads: dict[str, tuple[threading.Thread, float | None]] = {}
    for name, task in tasks.items():
        limit = seconds(name)
        deadline = time.time() + limit if limit > 0 else None
        t = threading.Thread(target=task, args=(deadline,), daemon=True)
        t.start()
        threads[name] = (t, deadline)
    done = {}
    for name, (t, deadline) in threads.items():
        t.join(None if deadline is None else max(0.0, deadline - time.time()))
        done[name] = not t.is_alive()
    return done
