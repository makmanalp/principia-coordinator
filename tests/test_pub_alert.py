"""#491: a refused `./p pub` leaves exactly one URGENT inbox line (no matched text); success leaves none."""

import json
import pathlib
import subprocess
from typing import Any

import pytest

from principia import index_release, pub, watchd

WORD = "sec" + "ret"  # built at runtime so this file passes the export check itself
VALUE = "hunter2-do-not-repeat"


def stub(
    monkeypatch: pytest.MonkeyPatch, sync_rc: int = 0, out: str = "", push_rc: int = 0
) -> None:
    """Replace every subprocess pub starts: the pubsync script and each git call."""

    def fake(cmd: list[str], **kw: Any) -> subprocess.CompletedProcess[str]:
        rc, text = 0, ""
        if cmd[0] == "bash":
            rc, text = sync_rc, out
        elif "config" in cmd:
            text = "Pub Bot\n"
        elif "--quiet" in cmd:
            rc = 1  # there is something to commit
        elif "push" in cmd:
            rc = push_rc
        return subprocess.CompletedProcess(cmd, rc, text, "")

    monkeypatch.setattr(pub.subprocess, "run", fake)
    monkeypatch.setattr(index_release, "check_start", lambda: ("abc123", ""))
    monkeypatch.setattr(index_release, "check_unchanged", lambda head: "")


def publish(tmp_path: pathlib.Path) -> int:
    (tmp_path / "export" / ".git").mkdir(parents=True, exist_ok=True)
    return pub.main(["my commit message", "--dir", str(tmp_path / "export")])


def inbox() -> list[dict[str, Any]]:
    if not watchd.INBOX.exists():
        return []
    return [json.loads(x) for x in watchd.INBOX.read_text().splitlines()]


@pytest.mark.parametrize(
    "sync_rc,push_rc,out,reason,where",
    [
        (
            2,
            0,
            f"docs/a.md:7:{WORD} = {VALUE}\ndocs/b.md:1:{VALUE}\nPRIVACY CHECK HIT: x\n",
            "privacy hit",
            "docs/a.md:7",
        ),
        (
            3,
            0,
            "secrets hit at work/n.md:3\nPRIVACY CHECK HIT: a value\n",
            "secrets hit",
            "work/n.md:3",
        ),
        (
            4,
            0,
            "forbidden path: work/x.pdf\nFORBIDDEN PATH: never\n",
            "forbidden path",
            "work/x.pdf",
        ),
        (0, 1, "", "push failed", ""),
        (1, 0, f"rsync broke {VALUE}\n", "pubsync failed", ""),
    ],
)
def test_refusal_writes_one_urgent_line_without_the_matched_text(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: pathlib.Path,
    sync_rc: int,
    push_rc: int,
    out: str,
    reason: str,
    where: str,
) -> None:
    stub(monkeypatch, sync_rc, out, push_rc)
    assert publish(tmp_path) == 1
    [event] = inbox()
    assert event["kind"] == "pub" and event["urgent"] is True
    text = event["text"]
    assert (
        text.startswith("URGENT: pub refused")
        and reason in text
        and "my commit message" in text
    )
    assert where in text and VALUE not in text and f"{WORD} =" not in text


def test_success_writes_nothing(
    monkeypatch: pytest.MonkeyPatch, tmp_path: pathlib.Path
) -> None:
    stub(monkeypatch)
    assert publish(tmp_path) == 0
    assert inbox() == []


def test_dirty_source_and_crash_are_reported(
    monkeypatch: pytest.MonkeyPatch, tmp_path: pathlib.Path
) -> None:
    stub(monkeypatch)
    monkeypatch.setattr(
        index_release, "check_start", lambda: ("", "refused: uncommitted code changes")
    )
    assert publish(tmp_path) == 1
    assert len(inbox()) == 1

    def boom() -> tuple[str, str]:
        raise FileNotFoundError("git")

    monkeypatch.setattr(index_release, "check_start", boom)
    with pytest.raises(FileNotFoundError):
        publish(tmp_path)
    assert "crashed: FileNotFoundError" in inbox()[-1]["text"]
