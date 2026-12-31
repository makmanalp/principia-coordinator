"""Part watcher: data-driven silent skips, and which cited part ids count as ours (backlog #476)."""

import json
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

from principia import api, partwatch, paths, watch

Part = dict[str, Any]
UMBRELLA = "m-f3191c395625"  # a maintainer's shared part our workers had seats on; NOTES.md names it
ASKED = 'Prove it.\n\n(Asked for by @{} via Muse from the part "x".)'


def part(
    pid: str,
    title: str = "T",
    goal: str = "",
    status: str = "open",
    holder: str | None = None,
) -> Part:
    return {
        "id": pid,
        "title": title,
        "goal": goal,
        "status": status,
        "holder": holder,
        "position": 1,
    }


@pytest.fixture
def poll(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> Callable[[list[Part]], None]:
    monkeypatch.setattr(partwatch, "STATE", str(tmp_path / "state.json"))
    monkeypatch.setattr(partwatch, "CHLOG", str(tmp_path / "changes.log"))
    monkeypatch.setattr(paths, "LOG", tmp_path)
    monkeypatch.setattr(paths, "SKIP_PARTS", tmp_path / "skip.txt")
    monkeypatch.setattr(paths, "SKIP_RULES", tmp_path / "rules.json")
    monkeypatch.setattr(paths, "ACTIVE", tmp_path / "active.md")
    monkeypatch.setattr(partwatch, "_OWNER_MEMO", {})
    monkeypatch.setattr(partwatch, "our_ids", lambda: {UMBRELLA, "n-1111111111"})
    monkeypatch.setattr(partwatch, "note_author", lambda nid: "mali")
    rules = [
        {
            "name": "zed [thinking-*]",
            "author": "zed",
            "title_prefix": ["[thinking-c]", "[thinking-e]"],
        }
    ]
    (tmp_path / "rules.json").write_text(json.dumps(rules))
    cur: list[Part] = []
    monkeypatch.setattr(partwatch, "fetch", lambda state=None: [dict(p) for p in cur])

    def run(parts: list[Part]) -> None:
        cur[:] = parts
        partwatch.main(["--max", "0"])

    return run


def test_matching_parts_are_skipped_and_counted(
    poll: Callable[[list[Part]], None],
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
) -> None:
    poll([part("a")])
    capsys.readouterr()
    new = [
        part("s1", "[thinking-c] one", ASKED.format("zed") + " n-1111111111"),
        part("s2", "[thinking-e] two", status="held", holder="zed"),
    ]
    poll([part("a"), *new])
    out = capsys.readouterr().out
    assert "skipped 2 zed [thinking-*] parts" in out
    assert "actionable open" not in out and "PICKUP" not in out
    poll(
        [
            part("a"),
            part("s1", "[thinking-c] one", status="done"),
            {**new[1], "status": "open", "holder": None},
        ]
    )
    out = capsys.readouterr().out
    assert (
        "actionable open" not in out and "skipped" not in out
    )  # counted once, stays quiet when freed


def test_non_matching_parts_still_alert(
    poll: Callable[[list[Part]], None], capsys: pytest.CaptureFixture[str]
) -> None:
    poll([part("a")])
    capsys.readouterr()
    poll(
        [
            part("a"),
            part("q", "[thinking-c] hidden", ASKED.format("zed")),
            part("o1", "[thinking-c] someone else's", ASKED.format("amy")),
            part("o2", "[other] zed's", ASKED.format("zed")),
        ]
    )
    out = capsys.readouterr().out
    assert "actionable open part(s): o1, o2" in out
    assert "NEW    q" not in out and "skipped 1 zed [thinking-*] part\n" in out


def test_shared_part_we_worked_on_is_not_a_pickup(
    poll: Callable[[list[Part]], None],
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
) -> None:
    server = {
        UMBRELLA: {
            "id": UMBRELLA,
            "goal": "The last family",
            "status": "held",
            "done_by": None,
        }
    }
    monkeypatch.setattr(api, "part", lambda pid, timeout=60: server[pid])
    poll([part("a")])
    capsys.readouterr()
    poll(
        [part("a"), part("n", "[x] new", f"Connection {UMBRELLA}; Collatz not proved.")]
    )
    assert "PICKUP" not in capsys.readouterr().out
    assert not (
        tmp_path / "part_owners.json"
    ).exists()  # still held: the answer may change
    assert watch.cited(f"see {UMBRELLA}") == []


@pytest.mark.parametrize(
    "found",
    [
        {"goal": ASKED.format("mali"), "status": "open"},
        {"goal": "", "status": "done", "done_by": "mali"},
    ],
)
def test_parts_we_asked_for_or_did_are_ours(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, found: Part
) -> None:
    monkeypatch.setattr(paths, "LOG", tmp_path)
    monkeypatch.setattr(partwatch, "_OWNER_MEMO", {})
    monkeypatch.setattr(api, "part", lambda pid, timeout=60: found)
    assert partwatch.is_ours("lean-7c41e4969caf")
    assert json.loads((tmp_path / "part_owners.json").read_text()) == {
        "lean-7c41e4969caf": True
    }


def test_tracked_rules_load(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    """A fresh clone has no log/skip_rules.json (Coda, Linux): the tracked default still skips bradley."""
    monkeypatch.setattr(paths, "SKIP_RULES", tmp_path / "missing.json")
    assert [r[1] for r in partwatch.load_rules()] == ["bradley"]


def test_local_rules_extend_and_override(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    default = tmp_path / "default.json"
    default.write_text(json.dumps([{"name": "a", "author": "Ann", "title_prefix": ["[x]"]},
                                   {"name": "b", "author": "bob", "title_prefix": ["[y]"]}]))
    local = tmp_path / "local.json"
    local.write_text(json.dumps([{"name": "b", "author": "bob", "title_prefix": []},
                                 {"name": "c", "author": "cy", "title_prefix": ["[z]"]}]))
    monkeypatch.setattr(paths, "SKIP_RULES_DEFAULT", default)
    monkeypatch.setattr(paths, "SKIP_RULES", local)
    assert partwatch.load_rules() == [("a", "ann", ("[x]",)), ("c", "cy", ("[z]",))]
    local.write_text("{broken")
    assert [r[0] for r in partwatch.load_rules()] == ["a", "b"]
