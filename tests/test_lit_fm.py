"""anthropics/formal-math source (`fm`): md/tex snapshot, one hit per project folder, CURIE fm:<project>."""

from pathlib import Path

import pytest

from principia import lit, litsrc


@pytest.fixture
def fm(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> Path:
    monkeypatch.setenv("PRINCIPIA_EXT_DIR", str(tmp_path))
    root = tmp_path / "formal-math"
    (root / "vp-vnp" / "docs").mkdir(parents=True)
    (root / "zeta23").mkdir()
    (root / "README.md").write_text("# formal-math\nLean projects\n")
    (root / "vp-vnp" / "README.md").write_text(
        "# VP vs VNP\nValiant determinant permanent formalised\n"
    )
    (root / "vp-vnp" / "docs" / "NOTES.md").write_text("more about permanent\n")
    (root / "zeta23" / "README.md").write_text("# Zeta\nzeros of the zeta function\n")
    monkeypatch.setattr(lit, "autosync", lambda *a, **k: None)
    return root


def test_keep_is_md_tex_only() -> None:
    assert lit.fm_keep("vp-vnp/README.md") and lit.fm_keep("a/paper.tex")
    assert (
        not lit.fm_keep("vp-vnp/Foo.lean")
        and not lit.fm_keep("a/p.pdf")
        and not lit.fm_keep(".github/x.md")
    )


def test_search_groups_by_project(fm: Path) -> None:
    hits = lit.src_fm("permanent determinant", 5, {})
    assert [h["title"].split(":")[0] for h in hits] == ["vp-vnp"]
    assert (
        hits[0]["source"] == "fm" and "formal-math/blob/main/vp-vnp" in hits[0]["url"]
    )


def test_registered_and_records(fm: Path) -> None:
    assert "fm" in lit.SOURCES and "fm" in litsrc.ORDER
    ids = sorted(
        str(getattr(r, "id", None) or r["id"]) for r in litsrc.get("fm").records()
    )
    assert len(ids) == 2 and ids[0].endswith("vp-vnp")


def test_missing_snapshot_is_unavailable(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setenv("PRINCIPIA_EXT_DIR", str(tmp_path))
    with pytest.raises(lit.Unavailable):
        lit.src_fm("x", 3, {})
