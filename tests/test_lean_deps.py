"""lean deps: source-level dependency graph over three synthetic ledger files."""

import json
from pathlib import Path

import pytest

from principia import leandeps as D, leanfiles as L

BASE = """namespace Foo
def base (n : Nat) : Nat := n
theorem base_pos : 0 < base 1 := by decide
structure Pt where
  x : Nat
end Foo

def Top.root : Nat := 0
"""

MID = """import Collatz.Base
open Foo

/-- uses `Foo.base_pos` only in a comment -/
theorem useOpen : base 2 = 2 := by simp [base]

namespace Foo.Inner
def inner := base 3
theorem viaNs : inner = base 3 := by rfl
theorem viaDot (p : Pt) : p.x = p.x := rfl
theorem viaRoot : _root_.Top.root = 0 := rfl
end Foo.Inner

section
open Foo.Inner in
theorem withIn : inner = inner := rfl
end
theorem noOpen : inner = inner := rfl
"""

TOP = """import Collatz.Mid
import Collatz.Base

theorem top1 : Foo.Inner.viaNs = Foo.Inner.viaNs := by exact Foo.base_pos.le
theorem top2 : True := by have := useOpen; trivial
theorem top3 : True := Foo.Inner.inner.foo
def base := 5
theorem sameFile : base = 5 := rfl
"""
FILES = {"Collatz/Base.lean": BASE, "Collatz/Mid.lean": MID, "Collatz/Top.lean": TOP}


@pytest.fixture
def graph(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> tuple[list[dict], D.Graph]:
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(tmp_path / "data"))
    files = [
        {"path": p, "sha": f"sha{i}", "size": len(t), "sorries": 0, "updated_at": 1}
        for i, (p, t) in enumerate(FILES.items())
    ]
    for f, t in zip(files, FILES.values()):
        lp = L.local_path(f)
        lp.parent.mkdir(parents=True, exist_ok=True)
        lp.write_text(t)
    return files, D.build_graph(files)


def edges(g: D.Graph, src: str) -> set[str]:
    return set(g["edges"].get(src, []))


def test_namespace_open_dotted_root(graph: tuple[list[dict], D.Graph]) -> None:
    _, g = graph
    assert edges(g, "Foo.base_pos") == {"Foo.base"}
    assert edges(g, "useOpen") == {
        "Foo.base"
    }  # `open Foo`; the comment mention is ignored
    assert edges(g, "Foo.Inner.inner") == {
        "Foo.base"
    }  # namespace Foo.Inner sees Foo.base via the parent prefix
    assert edges(g, "Foo.Inner.viaNs") == {"Foo.Inner.inner", "Foo.base"}
    assert edges(g, "Foo.Inner.viaDot") == {
        "Foo.Pt"
    }  # `p.x` -> p unresolved, `Pt` resolved, x not an edge
    assert edges(g, "Foo.Inner.viaRoot") == {
        "Top.root"
    }  # _root_ skips the namespace prefix


def test_open_in_is_scoped_to_next_declaration(
    graph: tuple[list[dict], D.Graph],
) -> None:
    _, g = graph
    assert edges(g, "withIn") == {"Foo.Inner.inner"}
    assert edges(g, "noOpen") == set()  # `open ... in` and the section ended


def test_cross_file_dotted_and_duplicates(graph: tuple[list[dict], D.Graph]) -> None:
    _, g = graph
    assert edges(g, "top1") == {
        "Foo.Inner.viaNs",
        "Foo.base_pos",
    }  # `Foo.base_pos.le` falls back to its prefix
    assert edges(g, "top2") == {"useOpen"}
    assert edges(g, "top3") == {"Foo.Inner.inner"}
    assert "base@Top" in g["nodes"] or any(
        n["q"] == "base" for n in g["nodes"].values()
    )
    assert edges(g, "sameFile") == {"base"}


def test_closure_rdeps_compare_export(
    graph: tuple[list[dict], D.Graph], tmp_path: Path
) -> None:
    files, g = graph
    sel = D.select(g, "top1", files)
    assert set(D.closure(g["edges"], sel)) == {
        "top1",
        "Foo.Inner.viaNs",
        "Foo.base_pos",
        "Foo.Inner.inner",
        "Foo.base",
    }
    assert D.closure(g["edges"], sel, 1)[
        "Foo.Inner.viaNs"
    ] == 1 and "Foo.base" not in D.closure(g["edges"], sel, 1)
    assert "Foo.base_pos" in D.closure(D.reverse(g), D.select(g, "Foo.base", files))
    r = D.compare(g, D.select(g, "top1", files), D.select(g, "useOpen", files))
    assert r["shared"] == ["Foo.base"] and r["a_only"] and r["b_only"] == ["useOpen"]
    assert r["jaccard"] == pytest.approx(1 / 6)
    assert r["b_in_a"] == pytest.approx(1 / 2)
    # files and comma lists select unions
    assert D.select(g, "Collatz/Base.lean", files) >= {"Foo.base", "Foo.Pt"}
    assert D.select(g, "Base,useOpen", files) >= {"Foo.base", "useOpen"}
    out = tmp_path / "e.jsonl"
    n = D.export(g, str(out))
    rows = [json.loads(x) for x in out.read_text().splitlines()]
    assert (
        n == len(rows)
        and {"src": "lean:collatz:top2", "dst": "lean:collatz:useOpen"} in rows
    )
    with pytest.raises(SystemExit):
        D.select(g, "nonexistentThing", files)


def test_cache_keyed_by_shas(graph: tuple[list[dict], D.Graph]) -> None:
    files, _ = graph
    g1 = D.load_graph(files)
    cached = sorted(L.cache_dir().glob("deps-*.json"))
    assert len(cached) == 1 and g1["nodes"]
    assert D.load_graph(files) == g1  # second call reads the cache
    files2 = [
        dict(f, sha="new" + f["sha"]) if f["path"].endswith("Top.lean") else f
        for f in files
    ]
    lp = L.local_path(files2[2])
    lp.write_text(TOP + "theorem extra : True := trivial\n")
    D.load_graph(files2)
    after = sorted(L.cache_dir().glob("deps-*.json"))
    assert len(after) == 1 and after != cached  # new key, the stale graph is removed


def test_cli(
    graph: tuple[list[dict], D.Graph],
    capsys: pytest.CaptureFixture[str],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    files, _ = graph
    monkeypatch.setattr(L, "load_index", lambda refresh=False: files)
    assert L.main(["deps", "top1", "--depth", "1"]) == 0
    out = capsys.readouterr().out
    assert "Foo.Inner.viaNs" in out and "depth 1" in out
    L.main(["deps", "--rdeps", "Foo.base"])
    assert "useOpen" in capsys.readouterr().out
    L.main(["deps", "--compare", "top1", "useOpen"])
    assert "jaccard" in capsys.readouterr().out


PRINTED = """theorem helperA : True := trivial
theorem helperB : True := trivial
theorem usesA : True := helperA
#print axioms usesA
#print axioms helperB
#check helperB
example : True := helperB

/-! module doc mentioning helperB -/
open Foo in
set_option maxHeartbeats 1000 in
theorem last : True := trivial
#eval helperA
"""


def test_trailing_commands_are_not_part_of_body(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # #415: `#print axioms ...` lines after a declaration were read as its dependencies
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(tmp_path / "data"))
    f = {"path": "Collatz/P.lean", "sha": "s", "size": 1, "sorries": 0, "updated_at": 1}
    lp = L.local_path(f)
    lp.parent.mkdir(parents=True, exist_ok=True)
    lp.write_text(PRINTED)
    g = D.build_graph([f])
    assert edges(g, "usesA") == {"helperA"}
    assert edges(g, "last") == set()


# ---------------------------------------------------------------- dropped references (Pandoro203, 20 Dec)
DOT = """namespace S
structure St where
  n : Nat
theorem St.mass_le (s : St) : s.n = s.n := rfl
theorem St.ambig_lemma : True := trivial
theorem Other.ambig_lemma : True := trivial
def St.map (s : St) : Nat := s.n
end S

theorem
  nextLine_name (U : S.St) : U.n = U.n := by
  exact U.mass_le

private lemma
  priv_next (U : S.St) : True := by
  have := U.ambig_lemma
  have := U.map
  trivial

theorem usesNext : True := by
  have := nextLine_name
  have := priv_next
  trivial
"""


def _dot_graph(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> D.Graph:
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(tmp_path / "data"))
    f = {
        "path": "Collatz/Dot.lean",
        "sha": "d",
        "size": 1,
        "sorries": 0,
        "updated_at": 1,
    }
    lp = L.local_path(f)
    lp.parent.mkdir(parents=True, exist_ok=True)
    lp.write_text(DOT)
    return D.build_graph([f])


def test_name_on_line_after_keyword(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    g = _dot_graph(tmp_path, monkeypatch)
    assert "nextLine_name" in g["nodes"] and "priv_next" in g["nodes"]
    assert edges(g, "usesNext") == {"nextLine_name", "priv_next"}


def test_dot_notation_suffix_edges(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    g = _dot_graph(tmp_path, monkeypatch)
    # `U.mass_le` with U : S.St -> unique declaration ending in `.mass_le`
    assert "S.St.mass_le" in edges(g, "nextLine_name")
    assert g["suffix_edges"]["nextLine_name"] == ["S.St.mass_le"]
    # two declarations end in `.ambig_lemma`: no edge, counted; plain `U.map` is left alone
    assert edges(g, "priv_next") == {"S.St"}  # the type only
    assert g["ambiguous"]["priv_next"] == ["U.ambig_lemma"]
    assert "U.map" in g["unresolved"]["priv_next"]


def test_export_marks_suffix_edges(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    g = _dot_graph(tmp_path, monkeypatch)
    out = tmp_path / "e.jsonl"
    D.export(g, str(out))
    rows = [json.loads(x) for x in out.read_text().splitlines()]
    assert {
        "src": "lean:collatz:nextLine_name",
        "dst": "lean:collatz:S.St.mass_le",
        "resolved_by": "suffix",
    } in rows


@pytest.mark.network  # real cache (opt in: -m network)
def test_erdos_closure_reaches_dropped_lemmas() -> None:
    """Pandoro203's closure of generalTarget_predecessors_positive_lower_density (needs the main cache)."""
    files = L.load_index()
    if not any(
        f["path"].startswith("Erdos1135/ND/") and L.local_path(f).exists()
        for f in files
    ):
        pytest.skip("Erdos1135 files not cached")
    g = D.load_graph(files)
    root = D.select(g, "generalTarget_predecessors_positive_lower_density", files)
    qs = {g["nodes"][k]["q"] for k in D.closure(g["edges"], root)}
    assert any(q.endswith(".ndCommonZEdgeDefect_nonneg") for q in qs)
    assert any(q.endswith("_source_mul_atom_le_root") for q in qs)
