"""./p threads (principia/threads.py): lines of work from the note graph (backlog #254)."""

from __future__ import annotations

import json
import pathlib
from collections.abc import Sequence

from principia import threads as T

FIX = pathlib.Path(__file__).parent / "fixtures" / "threads_chains.json"
DAY = 86400000
T0 = 1797000000000


def note(
    title: str,
    author: str,
    day: float,
    cites: Sequence[str] = (),
    lean: Sequence[str] = (),
    **kw,
) -> dict:
    return {
        "title": title,
        "author": author,
        "t": int(T0 + day * DAY),
        "cites": list(cites),
        "lean": list(lean),
        **kw,
    }


def toy() -> dict[str, dict]:
    """Two chains sharing one hub note, an inventory citing everything and a lone one-author pair."""
    n = {
        "n-hub0000000": note("Primer: the reduction chain", "mali", 0),
        # chain A: criterion -> Lean receipt -> threshold -> proof -> review -> ledger -> no-go
        "n-a000000001": note(
            "Affine criterion quantified", "mali", 10, ["n-hub0000000"]
        ),
        "n-a000000002": note(
            "Landed PairSaving: power saving",
            "jak",
            10.2,
            ["n-a000000001"],
            ["PairSaving"],
        ),
        "n-a000000003": note(
            "Sharp threshold for the criterion",
            "mali",
            10.4,
            ["n-a000000001", "n-a000000002"],
        ),
        "n-a000000004": note(
            "Statement D reduced", "mali", 10.5, ["n-a000000003", "n-a000000001"]
        ),
        "n-a000000005": note(
            "A forced prefix gives the bound",
            "anton",
            10.6,
            ["n-a000000003", "n-a000000004"],
        ),
        "n-a000000006": note(
            "Review: no gap found",
            "mali",
            10.7,
            ["n-a000000005", "n-a000000003", "n-a000000004"],
        ),
        "n-a000000007": note(
            "Ledger after the proof",
            "mali",
            10.8,
            ["n-a000000005", "n-a000000006", "n-a000000003", "n-hub0000000"],
        ),
        "n-a000000008": note(
            "The upper saving: no argument survives one defect",
            "mali",
            11,
            ["n-a000000007", "n-a000000005", "n-a000000006"],
        ),
        # chain B: two-level cycles, with a part and its Lean file
        "n-b000000001": note(
            "Two-level cycles: convexity", "alfred", 20, ["n-hub0000000"]
        ),
        "n-b000000002": note(
            "Spacing for every K",
            "sven",
            20.5,
            ["n-b000000001"],
            parts_in_body=["lean-aaaaaaaaaaaa"],
        ),
        "n-b000000003": note(
            "Switch count from the spacing",
            "alfred",
            21,
            ["n-b000000002", "n-b000000001"],
        ),
        "n-b000000004": note(
            "Peak bound", "sven", 21.5, ["n-b000000003", "n-b000000002", "n-b000000001"]
        ),
        "n-b000000005": note(
            "All K: two-level excluded",
            "mali",
            22,
            ["n-b000000004", "n-b000000003", "n-hub0000000"],
        ),
        # an inventory: cites far too many notes to be a step
        "n-inv0000000": note(
            "Ledger index batch 3 index",
            "mali",
            30,
            [f"n-a00000000{i}" for i in range(1, 9)],
        ),
        # lone one-author pair: too small and one author, no Lean
        "n-c000000001": note("A side remark", "bob", 5),
        "n-c000000002": note("More on the side remark", "bob", 5.1, ["n-c000000001"]),
    }
    n["n-inv0000000"]["cites"] += [f"n-b00000000{i}" for i in range(1, 6)] + [
        f"n-x{i:09d}" for i in range(20)
    ]
    return n


PARTS = [
    {
        "id": "lean-aaaaaaaaaaaa",
        "status": "done",
        "thread": "Lean: spacing",
        "lean_file": "Collatz/Community/Ledger/TwoLevelSpacing.lean",
        "goal": "Formalize n-b000000002 and n-b000000003",
        "sources": [],
    }
]


def by_note(threads: list[dict], nid: str) -> dict | None:
    return next((t for t in threads if nid in t["notes"]), None)


def test_toy_two_chains_two_threads() -> None:
    th = T.extract(toy(), PARTS, {"PairSaving": 1, "TwoLevelSpacing": 1})
    a, b = by_note(th, "n-a000000005"), by_note(th, "n-b000000003")
    assert a and b and a is not b, (
        "the two chains must not merge through the shared hub"
    )
    assert {f"n-a00000000{i}" for i in range(1, 9)} <= set(a["notes"]) | set(a["roots"])
    assert "PairSaving" in a["lean"] + a["root_lean"]
    assert a["status"] == "no-go" and a["open_link"] == "n-a000000008"
    assert dict(a["contributors"])["anton"] == 1
    assert {f"n-b00000000{i}" for i in range(1, 6)} <= set(b["notes"])
    assert "TwoLevelSpacing" in b["lean"] and "lean-aaaaaaaaaaaa" in b["parts"]
    assert b["status"] == "landed"
    assert a["first"] < a["last"] or a["first"] == a["last"]


def test_toy_filters_inventory_and_lone_pairs() -> None:
    th = T.extract(toy(), PARTS, {})
    held = {n for t in th for n in t["notes"]}
    assert "n-inv0000000" not in held
    assert not {"n-c000000001", "n-c000000002"} & held


def test_spine_is_the_longest_chain() -> None:
    th = T.extract(toy(), PARTS, {"PairSaving": 1})
    a = by_note(th, "n-a000000005")
    assert a
    sp = a["spine"]
    assert sp[-1] == "n-a000000008" and len(sp) >= 5
    info = toy()
    assert all(info[v]["t"] < info[u]["t"] for v, u in zip(sp, sp[1:]))


def test_receipt_stems_and_process_titles() -> None:
    assert T.landed_stems(
        {"title": "Landed PairSaving: x", "lean": ["PairSaving", "Other", "Third"]}
    ) == ["PairSaving"]
    assert T.landed_stems({"title": "A theorem", "lean": ["PairSaving"]}) == []
    assert T.is_process({"title": "[auditor-e] Audit GAP"}) and not T.is_process(
        {"title": "Sharp threshold"}
    )


def test_deterministic() -> None:
    a = T.extract(toy(), PARTS, {})
    b = T.extract(toy(), PARTS, {})
    assert [t["notes"] for t in a] == [t["notes"] for t in b]


def test_digest_lists_top() -> None:
    th = T.extract(toy(), PARTS, {"PairSaving": 1})
    md = T.digest(th, 1)
    assert (
        md.startswith("# Threads: top 1 of") and "open link:" in md and "spine:" in md
    )


# Regression (backlog #254): the user's example line must come out as ONE thread. The fixture is the metadata
# subgraph around it, cut from the notes cache on 24 Dec (n-a68218455f -> Pair27x54PowerSaving.lean ->
# n-11392007ec -> n-ef21065704 -> anton n-012906d32a -> n-2dac814cbb/n-9426eb962d -> ledger n-9776958819 ->
# no-go n-178f647b57). Before the receipt roots and the re-merge step it was cut into 3-4 pieces.
def test_regression_one_pair_criterion_chain_is_one_thread() -> None:
    d = json.loads(FIX.read_text())
    th = T.extract(d["notes"], d["parts"], d["lean"])
    want = [*d["A"], "L:Pair27x54PowerSaving"]
    hits = T.find(th, want)
    assert max(len(h) for h in hits.values()) == len(want), hits
    best = th[max(hits, key=lambda r: len(hits[r])) - 1]
    assert {"n-11392007ec", "n-012906d32a", "n-9776958819", "n-178f647b57"} <= set(
        best["notes"]
    )
    assert len(best["contributors"]) >= 2


def test_regression_two_level_chain_mostly_one_thread() -> None:
    """Second test chain (docs/dossiers/two-level.md): on the full cache 30 of its 34 cached notes share one thread;
    on this cut subgraph 21. Keep at least half together."""
    d = json.loads(FIX.read_text())
    th = T.extract(d["notes"], d["parts"], d["lean"])
    hits = T.find(th, d["B"])
    assert max(len(h) for h in hits.values()) >= len(d["B"]) // 2, hits


def test_cli_extract_writes_json_and_digest(
    tmp_path: pathlib.Path, monkeypatch
) -> None:
    monkeypatch.setattr(T, "load_info", lambda *a, **k: toy())
    monkeypatch.setattr(T, "load_parts", lambda *a, **k: PARTS)
    monkeypatch.setattr(T, "load_lean", lambda *a, **k: {})
    out = tmp_path / "t.json"
    assert T.main(["extract", "--out", str(out), "--top", "3"]) == 0
    doc = json.loads(out.read_text())
    assert doc["threads"] and (tmp_path / "t.md").read_text().startswith("# Threads")
