"""watchd's Duet idle alert against real post phrasings (backlog #573: false alerts while the Duet was busy)."""

import json
from collections.abc import Iterator
from pathlib import Path

import pytest

from principia import watch, watchd

T0 = 1_800_000_000.0
MIN = 60

BUSY = [
    "Note posted; take a look and otherwise wait for your call. "
    "Meanwhile I'm back on think-052e1242413a (case III).",
    "Sites landed. Now transporting the remaining fields: the Site filters…",
    "Switch scratch check 14ec069c is queued; I'll dry-run and land on pass.",
    "Landed. Two checks running for the next file.",
    "Job 3 done. Now working on job 4.",
    "Time on the part: about 1 h 45 min. Starting job 44 (queue Lean parts) now.",
    "Ready for the next job after this one. Meanwhile I'm back on case III.",
]
ASKING = [
    "Job 11 done. Ready for the next job.",
    "Waiting for a job.",
    "Waiting for a job; no checks running, nothing queued.",
    "I’ll wait here. Ready for the next job.",
    # real reports that mention finished checks before asking
    "The build server was busy: the dry run waited about 15 min in queue. Waiting for the next job.",
    "Both checks were queued about 26 min; landed on retry. Waiting for the next job.",
]
QUIET = "Posted the note; over to you."


@pytest.fixture
def inbox_file(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> Iterator[Path]:
    monkeypatch.setattr(watchd, "MODE_FILE", tmp_path / "mode")
    monkeypatch.setattr(watchd, "INBOX", tmp_path / "inbox.jsonl")
    watch.TOPICS.clear()
    yield tmp_path / "inbox.jsonl"
    watch.TOPICS.clear()


def post(monkeypatch: pytest.MonkeyPatch, body: str) -> list[str]:
    """One Duet post at T0 in mali-duet; returns the list of thread reads."""
    reads: list[str] = []
    m = {"id": "d1", "via": "Claude · Opus 5.5", "body": body, "created_at": T0 * 1000}

    def fetch(room: str, thread: str = "general", limit: int = 100) -> list[dict]:
        reads.append(thread)
        return [m]

    monkeypatch.setattr(watch, "fetch", fetch)
    watch.TOPICS["mali-duet"] = {"last_at": T0 * 1000}
    return reads


def alerts(path: Path) -> list[str]:
    lines = path.read_text().splitlines() if path.exists() else []
    return [json.loads(line)["text"] for line in lines]


@pytest.mark.parametrize("body", BUSY)
def test_busy_duet_is_flagged_only_after_3_h_of_silence(
    body: str, inbox_file: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    reads = post(monkeypatch, body)
    state: dict = {}
    assert [watchd.check_duet(state, T0 + t * MIN) for t in (21, 46, 120, 179)] == [
        0,
        0,
        0,
        0,
    ]
    assert (
        alerts(inbox_file) == [] and len(reads) == 1
    )  # not re-read while it counts as busy
    # silence is not good news: a busy Duet quiet for 3 h may have stopped (coordinator, 24 Dec)
    assert watchd.check_duet(state, T0 + 181 * MIN) == 1
    assert "session may have stopped" in alerts(inbox_file)[0]
    assert watchd.check_duet(state, T0 + 600 * MIN) == 0


@pytest.mark.parametrize("body", ASKING)
def test_asking_for_a_job_is_flagged_after_20_min(
    body: str, inbox_file: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    post(monkeypatch, body)
    state: dict = {}
    assert watchd.check_duet(state, T0 + 19 * MIN) == 0
    assert watchd.check_duet(state, T0 + 21 * MIN) == 1
    assert "(waiting for a job)" in alerts(inbox_file)[0]


def test_other_posts_wait_45_min_and_are_read_twice(
    inbox_file: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    reads = post(monkeypatch, QUIET)
    state: dict = {}
    assert [watchd.check_duet(state, T0 + t * MIN) for t in (21, 30, 44)] == [0, 0, 0]
    assert len(reads) == 1  # not re-read every poll while the longer delay runs
    assert watchd.check_duet(state, T0 + 46 * MIN) == 1
    assert watchd.check_duet(state, T0 + 50 * MIN) == 0 and len(reads) == 2
