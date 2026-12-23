"""principia/children.py and its place in the unified index (#523): statement children of notes, oam manuscripts and
work/ files are found by their own words, collapse into their parent, never reach the public export and leave the
scores of every other record alone."""

import gzip
import json
from pathlib import Path

import pytest

from principia import children, unified as U, unified_export as X
from principia.litsrc.base import record

NOTE = """## Growth of things

**Theorem 2 (summary).** A short line naming the zyzzyva count of a cycle word.

## Theorem 2: the count

Intro words.

**Theorem 2.** For every L the quorvax blocks at low positions are pairwise distinct, so p(L) is large.

Proof. Trivial.

As shown in Theorem 2, nothing else.
"""

LEAN = """/- header, mentions theorem fake_one -/
import Mathlib

/-- **Row merger.** Two residues meet after h steps of the frobnicated map. -/
theorem row_merge (h : ℕ) (hv : 0 < h) : meet h = true := by
  sorry

-- lemma commented_out : False
private lemma helper_two : 1 + 1 = 2 := rfl
"""


def test_md_pieces_one_child_per_statement_with_heading_and_body():
    pieces = children.md_pieces(NOTE)
    assert [p[0] for p in pieces] == ["Theorem-2"]
    assert "quorvax" in pieces[0][2] and "zyzzyva" in pieces[0][2]


def test_lean_pieces_name_docstring_statement():
    pieces = children.lean_pieces(LEAN)
    assert [(p[0], p[1]) for p in pieces] == [
        ("row_merge", "theorem"),
        ("helper_two", "lemma"),
    ]
    assert "Row merger" in pieces[0][2] and "meet h = true" in pieces[0][2]
    assert "sorry" not in pieces[0][2] and "Row merger" not in pieces[1][2]


def test_literature_stubs_are_not_split():
    """A stub restating a paper's theorem counted as a second copy of the paper (Bernstein-Lagarias eval row)."""
    assert children.file_pieces("work/lean-stubs/Stubs2.lean", LEAN) == []
    assert children.file_pieces("work/mine/A.lean", LEAN)


def test_oam_tex_inputs_are_relative_to_the_build_folder(tmp_path: Path):
    """The manuscripts keep main.tex in build/ and \\input paths are relative to it: all theorems were missed."""
    build = tmp_path / "build"
    (build / "sections").mkdir(parents=True)
    (build / "paper.tex").write_text(
        "\\documentclass{article}\n\\newtheorem{lemma}{Lemma}\n\\begin{document}\n\\input{sections/a}\n\\end{document}"
    )
    (build / "sections" / "a.tex").write_text(
        "\\begin{lemma}[Periodic hitting sets] There is an open periodic set of small measure.\\end{lemma}"
    )
    pieces = children.oam_pieces(tmp_path)
    assert [p[0] for p in pieces] == ["Lemma-1"] and "Periodic hitting" in pieces[0][2]


@pytest.fixture
def built(tmp_path: Path, monkeypatch: pytest.MonkeyPatch):
    work = tmp_path / "work"
    work.mkdir()
    (work / "Merge.lean").write_text(LEAN)
    monkeypatch.setenv("PRINCIPIA_UNIFIED_WORK", str(work))
    monkeypatch.setenv("PRINCIPIA_SNAPSHOT_DIR", str(tmp_path / "cache"))
    path = tmp_path / "u.sqlite"
    b = U.Builder(path, log=lambda m: None)
    note = record(
        "notes",
        "n-0123456789",
        "internal",
        "note",
        trust="unreviewed",
        title="A long note",
        text="Prose about growth.",  # as when the statement lies past what the note's row holds
        local_only=True,
    )
    b.insert(note)
    for kid in children.make(note, children.md_pieces(NOTE)):
        b.insert(kid)
    for i in range(30):
        b.insert(
            record(
                "corpus",
                f"F{i}",
                "work",
                "paper",
                trust="refereed",
                title=f"Filler {i}",
            )
        )
    b.sync_work()
    b.close()
    return path, work


def test_child_is_found_and_collapses_into_its_parent(built):
    path, _ = built
    hits = U.local_search("quorvax blocks low positions distinct", 5, path=path)[0]
    assert hits[0]["parent"] == "notes:n-0123456789"
    assert [h["parent"] or h["id"] for h in hits].count("notes:n-0123456789") == 1
    lean = U.local_search(
        "row_merge residues meet frobnicated map", 5, path=path, filters={}
    )[0]
    assert "work:Merge.lean#row_merge" in [lean[0]["id"], *lean[0]["also"]]


def test_parent_scores_do_not_move_when_children_are_added(tmp_path: Path):
    def scores(with_children: bool) -> dict[str, float]:
        path = tmp_path / f"{with_children}.sqlite"
        b = U.Builder(path, log=lambda m: None)
        note = record(
            "notes", "n-1", "internal", "note", title="Note", text="quorvax " + NOTE
        )
        b.insert(note)
        for i in range(30):
            b.insert(
                record("corpus", f"F{i}", "work", "paper", title=f"F {i}", text="x y")
            )
        if with_children:
            for kid in children.make(note, children.md_pieces(NOTE)):
                b.insert(kid)
        b.close()
        ix = U.Index(path)
        try:
            return ix.parent_scores(["quorvax", "cycle"], {}, 50)
        finally:
            ix.db.close()

    assert scores(True) == scores(False)


def test_children_go_with_their_parent_and_stay_out_of_the_export(
    built, tmp_path: Path
):
    path, work = built
    out = tmp_path / "pub" / X.BLOB
    X.export(out, path, log=lambda m: None)
    ids = [json.loads(line)["id"] for line in gzip.open(out, "rt")]
    assert "notes:n-0123456789" in ids and not [i for i in ids if "#" in i]
    b = U.Builder(path, log=lambda m: None)
    (work / "Merge.lean").unlink()
    b.sync_work()
    b.delete_ids(["notes:n-0123456789"])
    left = b.db.execute("SELECT count(*) FROM records WHERE parent IS NOT NULL")
    assert left.fetchone()[0] == 0
    assert b.db.execute("SELECT count(*) FROM cfts").fetchone()[0] == 0
    b.close()


def test_a_short_topical_query_ranks_the_paper_above_a_child_of_another_document(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
):
    # 23 Dec: "tao collatz paper" put one-line Lean lemmas above Tao 2022 (cfts scores are not comparable with fts)
    path = tmp_path / "u.sqlite"
    b = U.Builder(path, log=lambda m: None)
    lean = record(
        "work", "T.lean", "internal", "lean-file", title="T.lean", text="import Mathlib"
    )
    b.insert(lean)
    lemmas = [("tao_collatz_paper", "lemma", "tao collatz paper bound")]
    lemmas += [(f"filler_{i}", "lemma", "x y z") for i in range(30)]
    for kid in children.make(lean, lemmas, lean=True):
        b.insert(kid)
    b.insert(
        record(
            "corpus",
            "TAO",
            "work",
            "paper",
            trust="refereed",
            title="Tao collatz paper: almost all orbits",
            text="Terence Tao paper on collatz orbits",
        )
    )
    for i in range(30):
        b.insert(record("corpus", f"F{i}", "work", "paper", title=f"F {i}", text="x y"))
    b.close()

    def order() -> list[str]:
        return [h["id"] for h in U.local_search("tao collatz paper", 5, path=path)[0]]

    child = "work:T.lean#tao_collatz_paper"
    assert order()[:2] == ["corpus:TAO", child]
    monkeypatch.setattr(U, "CHILD_W", 1.0)  # the unweighted child wins: the bug
    assert order()[:2] == [child, "corpus:TAO"]
