"""A change to the unified index's signals()/quality() must bump unified.SIGNALS_VERSION (backlog #613).

The version is part of every source's srcsig; without a bump the incremental build skips sources whose input did not
change, so new signals or labels never reach them (the #610 merge changed signals() and the corpus kept the old labels
until the s6 bump). This test fingerprints the code that computes signals and quality and pins it to the version in
tests/fixtures/signals_version.json; it fails until both the version and the fixture are updated together.
"""

from __future__ import annotations

import hashlib
import inspect
import json
from pathlib import Path

from principia import unified
from principia.litkit import credibility

FIXTURE = Path(__file__).parent / "fixtures" / "signals_version.json"

FUNCS = (
    unified.Builder.signals,
    unified.Builder.nominal_venues,
    unified.paper_signals,
    unified.paper_title,
    unified.work_credibility,
    unified.red_flags,
    unified.quality,
    unified.group_member_signals,
)
CONSTS = (
    "TIER_Q",
    "TRUST_Q",
    "FLAG_PENALTY",
    "NOMINAL_Q",
    "NOMINAL_FLAG",
    "TRIAGE_PENALTY",
)


def _norm(src: str) -> str:
    """Source without blank lines and trailing spaces (re-wrapping a line is still a change: bump, it is cheap)."""
    return "\n".join(ln.rstrip() for ln in src.splitlines() if ln.strip())


def fingerprint() -> str:
    h = hashlib.sha256()
    for f in FUNCS:
        h.update(
            f.__qualname__.encode()
            + b"\0"
            + _norm(inspect.getsource(f)).encode()
            + b"\0"
        )
    for c in CONSTS:
        h.update(f"{c}={getattr(unified, c)!r}\0".encode())
    h.update(
        _norm(inspect.getsource(credibility)).encode()
    )  # claims_full_proof, venue_class, nominal_key, ...
    return h.hexdigest()[:16]


def test_signals_change_bumps_version() -> None:
    want = json.loads(FIXTURE.read_text())
    now, ver = fingerprint(), unified.SIGNALS_VERSION
    if now != want["hash"] and ver == want["version"]:
        raise AssertionError(
            f"unified signals()/quality() (or litkit/credibility.py, or their constants) changed but SIGNALS_VERSION is "
            f"still {ver!r}: bump SIGNALS_VERSION in principia/unified.py so the incremental index re-ingests every "
            f'source, then set {FIXTURE.name} to {{"version": <new version>, "hash": "{now}"}}.'
        )
    assert (now, ver) == (want["hash"], want["version"]), (
        f'update {FIXTURE.name} to {{"version": "{ver}", "hash": "{now}"}} (version and code must move together)'
    )


def test_fingerprint_sees_a_change(monkeypatch) -> None:
    """The guard itself: editing a constant the quality weight reads changes the fingerprint."""
    before = fingerprint()
    monkeypatch.setattr(unified, "FLAG_PENALTY", unified.FLAG_PENALTY + 0.01)
    assert fingerprint() != before
