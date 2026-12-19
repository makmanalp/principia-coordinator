"""principia/latex_stmts.py (#301 step 1): theorem environments and constants from LaTeX source / ar5iv, safe unpacking,
the store overlay on the corpus. No network."""

import gzip
import io
import json
import tarfile
from pathlib import Path

import pytest

from principia import corpus, latex_stmts as L

TEX = r"""
\documentclass{article}
\newtheorem{thm}{Theorem}[section]
\newtheorem{lem}[thm]{Lemma}
\newtheorem*{conjstar}{Conjecture}
\newtheorem{remark}{Remark}
\begin{document}
% \begin{thm} commented out, must not count \end{thm}
\begin{thm}[Terras]\label{thm:main}
For almost all $n$, the stopping time is at most $\frac{1}{2}\log_2 n + 0.6309\, n^{2}$ and $x \ge 10^{20}$.
\end{thm}
\begin{lem}\label{lem:a} Every orbit below $2^{68}$ reaches $1$ (verified up to 295147905179352825856). \end{lem}
\begin{conjstar} For all $n\in\mathbb{N}$ the orbit of $n$ reaches one under $T$. \end{conjstar}
\begin{remark} This remark is not a theorem-like statement at all, sorry. \end{remark}
\input{extra}
\end{document}
"""
EXTRA = r"\begin{thm} Included by \input: the map T is surjective onto the integers. \end{thm}"

AR5IV = """<html><body><div id="S1.Thmtheorem1" class="ltx_theorem ltx_theorem_conjecture">
<h6 class="ltx_title ltx_runin ltx_title_theorem"><span class="ltx_tag"><span>Conjecture 1.1</span></span><span>.</span></h6>
<div class="ltx_para"><p class="ltx_p"><span>For all <math alttext="n\\in\\mathbb{N}^{+}" display="inline"><semantics><mi>n</mi>
<annotation encoding="application/x-tex">n\\in\\mathbb{N}^{+}</annotation></semantics></math>, the orbit reaches 1; the bound is
<math alttext="C^{k}(n)=0.6309" display="inline"><semantics><mn>1</mn></semantics></math>.</span></p></div></div>
<div class="ltx_proof"><p>Proof text that must not be taken.</p></div>
<div id="S0.Thmr1" class="ltx_theorem ltx_theorem_r1"><h6 class="ltx_title_theorem">Remark 1.</h6><p>Not a statement of ours at all.</p></div>
<div id="S1.Thmr2" class="ltx_theorem ltx_theorem_r2"><h6 class="ltx_title_theorem">Proposition 1.2.</h6><p>A custom environment name (r2) still reads as a proposition.</p></div>
<div id="S2.Thmtheorem2" class="ltx_theorem ltx_theorem_lem"><h6 class="ltx_title_theorem">Lemma 2.3 (Name).</h6>
<div><p>Nested div content stays in the lemma and ends with it.</p></div></div></body></html>"""


def tgz(members: list[tuple[str, bytes, bytes | None]]) -> bytes:
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w:gz") as t:
        for name, blob, link in members:
            ti = tarfile.TarInfo(name)
            if link is not None:
                ti.type = tarfile.SYMTYPE
                ti.linkname = link.decode()
                t.addfile(ti)
            else:
                ti.size = len(blob)
                t.addfile(ti, io.BytesIO(blob))
    return buf.getvalue()


def test_parse_tex_kinds_labels_and_inputs():
    st = L.parse_tex({"main.tex": TEX, "extra.tex": EXTRA})
    kinds = [s["kind"] for s in st]
    assert kinds == [
        "Theorem",
        "Lemma",
        "Conjecture",
        "Theorem",
    ]  # remark skipped, comment skipped, \input inlined, \newtheorem* kept
    assert (
        st[0]["label"] == "thm:main"
        and st[0]["name"] == "Terras"
        and st[0]["src"] == "latex-src"
    )
    assert (
        "$\\frac{1}{2}" in st[0]["tex"]
        and "(1)/(2)" in st[0]["text"]
        and "n^2" in st[0]["text"]
    )
    assert "\\label" not in st[0]["tex"]


def test_constants_decimals_powers_big_ints():
    st = L.parse_tex({"main.tex": TEX, "extra.tex": EXTRA})
    c = L.constants_of(*[s["tex"] for s in st])
    assert {"0.6309", "10^20", "2^68", "295147905179352825856"} <= set(c)
    assert "2026" not in L.constants_of("in 2026 we 1999 saw 12345")
    assert "3e8" in L.constants_of(r"about $3 \times 10^{8}$ cases")


def test_unpack_refuses_unsafe_members(tmp_path):
    data = tgz(
        [
            ("../evil.tex", b"x", None),
            ("/abs.tex", b"x", None),
            ("ok/main.tex", b"\\begin{thm} a b c d e f g h i j \\end{thm}", None),
            ("link.tex", b"", b"/etc/passwd"),
            ("big.sh", b"rm -rf /", None),
        ]
    )
    got = L.unpack(data, tmp_path / "d")
    assert [p.name for p in got] == ["ok__main.tex"]
    assert L.unpack_notes() == 4
    assert not (tmp_path / "evil.tex").exists()
    with pytest.raises(L.Unsafe):  # a directory that already has files is never reused
        L.unpack(data, tmp_path / "d")


def test_unpack_single_gzip_and_junk(tmp_path):
    p = L.unpack(gzip.compress(TEX.encode()), tmp_path / "g")
    assert p[0].name == "main.tex"
    with pytest.raises(L.Unsafe):
        L.unpack(b"not an archive", tmp_path / "h")
    with pytest.raises(L.Unsafe):
        L.unpack(gzip.compress(b"%PDF-1.5 ..."), tmp_path / "i")


def test_parse_ar5iv_keeps_tex_and_skips_proofs():
    st = L.parse_ar5iv(AR5IV)
    assert [s["kind"] for s in st] == [
        "Conjecture",
        "Proposition",
        "Lemma",
    ]  # remark skipped; kind from the heading, not the class
    c = st[0]
    assert c["num"] == "1.1" and c["label"] == "S1.Thmtheorem1" and c["src"] == "ar5iv"
    assert (
        "$n\\in\\mathbb{N}^{+}$" in c["tex"]
        and "n in N^+" in c["text"]
        and "0.6309" in c["text"]
    )
    assert (
        "Proof text" not in c["text"]
        and st[2]["name"] == "Name"
        and st[2]["num"] == "2.3"
    )


def test_overlay_replaces_regex_statements_and_tags_provenance(tmp_path):
    store = tmp_path / "latex_statements.jsonl"
    store.write_text(
        json.dumps(L.record_of("A", "1.1", "ar5iv", L.parse_ar5iv(AR5IV))) + "\n"
    )
    recs = [
        {"key": "A", "statements": [{"kind": "Theorem", "num": "1", "text": "regex"}]},
        {
            "key": "B",
            "statements": [{"kind": "Lemma", "num": "2", "text": "regex too"}],
        },
    ]
    out = list(L.overlay(recs, store))
    assert [s["src"] for s in out[0]["statements"]] == ["ar5iv"] * 3
    assert out[1]["statements"][0]["src"] == "pdf-regex"
    assert recs[0]["statements"][0]["text"] == "regex"  # the input is not changed


def test_corpus_load_uses_store_next_to_index(tmp_path, monkeypatch):
    idx = tmp_path / "INDEX.jsonl"
    idx.write_text(
        json.dumps(
            {
                "key": "A",
                "citation": "X (2020) Orbits",
                "ids": {"arxiv": "1.1"},
                "abstract": "",
                "statements": [
                    {"kind": "Theorem", "num": "1", "text": "old regex garbage"}
                ],
                "constants": [],
            }
        )
        + "\n"
    )
    (tmp_path / "latex_statements.jsonl").write_text(
        json.dumps(L.record_of("A", "1.1", "ar5iv", L.parse_ar5iv(AR5IV))) + "\n"
    )
    monkeypatch.setenv("PRINCIPIA_CORPUS_INDEX", str(idx))
    monkeypatch.setenv("PRINCIPIA_CORPUS_LIBRARY", str(tmp_path / "lib"))
    monkeypatch.setenv("PRINCIPIA_CORPUS_AUTOBUILD", "0")
    corpus._CACHE.clear()
    r = corpus.load().recs[0]
    assert [s["src"] for s in r["statements"]] == ["ar5iv"] * 3
    monkeypatch.setenv(
        "PRINCIPIA_LATEX_STATEMENTS", "0"
    )  # switched off: the regex statements stay
    corpus._CACHE.clear()
    assert corpus.load().recs[0]["statements"][0]["src"] == "pdf-regex"


def test_run_is_resumable_and_records_missing_pages(tmp_path, monkeypatch):
    idx = tmp_path / "INDEX.jsonl"
    idx.write_text(
        "".join(
            json.dumps({"key": k, "ids": {"arxiv": a}}) + "\n"
            for k, a in [("A", "1.1v2"), ("B", "2.2"), ("C", "")]
        )
    )
    calls: list[str] = []

    def fake(aid: str, cache: Path, wait: float = 0) -> tuple[str, bool]:
        calls.append(aid)
        return (
            AR5IV.replace("<html>", '<html class="ltx_document">')
            if aid == "1.1"
            else "<html>abstract page only</html>"
        ), True

    monkeypatch.setattr(L, "fetch_page", fake)
    out = tmp_path / "s.jsonl"
    s = L.run(str(idx), str(out), log=lambda *_: None)
    assert (s["papers"], s["with_statements"], s["statements"], s["no_page"]) == (
        2,
        1,
        3,
        1,
    ) and calls == ["1.1", "2.2"]
    L.run(str(idx), str(out), log=lambda *_: None)
    assert calls == ["1.1", "2.2"]  # nothing fetched twice
