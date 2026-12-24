"""principia/parsememo.py and the other repeated work of the unified build (#553)."""

import os
import sqlite3
from pathlib import Path

import pytest

from principia import children, corpus, parsememo, unified

TEX = r"\begin{theorem}Every odd integer of the set has a smaller odd successor.\end{theorem}"


def test_parse_is_remembered_between_builds_and_pruned(tmp_path: Path) -> None:
    memo, calls = tmp_path / "u.sqlite.memo", []

    def parse(x: str) -> list[str]:
        calls.append(x)
        return [x.upper()]

    for _ in range(2):
        with parsememo.active(memo):
            assert parsememo.get("k", ["a"], lambda: parse("a")) == ["A"]
    assert calls == ["a"]
    with parsememo.active(memo):
        parsememo.get("k", ["b"], lambda: parse("b"))
    db = sqlite3.connect(memo)  # "a" was not asked for in that build
    assert db.execute("SELECT count(*) FROM memo").fetchone()[0] == 1
    db.close()
    assert parsememo.get("k", ["b"], lambda: parse("b")) == ["B"]  # inactive: parses
    assert calls == ["a", "b", "b"]


def test_a_parser_change_forgets_the_memo(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    memo = tmp_path / "m"
    with parsememo.active(memo):
        assert parsememo.get("k", ["a"], lambda: 1) == 1
    monkeypatch.setattr(parsememo, "_CODE", "another parser")
    with parsememo.active(memo):
        assert parsememo.get("k", ["a"], lambda: 2) == 2


def test_oam_pieces_are_the_same_from_the_memo(tmp_path: Path) -> None:
    unit = tmp_path / "unit"
    unit.mkdir()
    (unit / "main.tex").write_text(TEX)
    plain = children.oam_pieces(unit)
    assert plain
    for _ in range(2):
        with parsememo.active(tmp_path / "m"):
            assert children.oam_pieces(unit) == plain


def test_corpus_signature_follows_content_not_mtime(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Every refresh rewrites papers.tsv: the mtime rebuilt 14k records with nothing changed."""
    monkeypatch.setattr(corpus, "corpus_file", lambda n: tmp_path / n)
    (tmp_path / "papers.tsv").write_text("a\t1\n")
    sig = unified.Builder._extra_sig(None, "corpus")  # ty: ignore[invalid-argument-type]
    os.utime(tmp_path / "papers.tsv", ns=(1, 1))
    assert unified.Builder._extra_sig(None, "corpus") == sig  # ty: ignore[invalid-argument-type]
    (tmp_path / "papers.tsv").write_text("a\t2\n")
    assert unified.Builder._extra_sig(None, "corpus") != sig  # ty: ignore[invalid-argument-type]
