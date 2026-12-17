"""stacks: tags, tex statements, Lean @[stacks] extraction, history, cards, search, what's-new diff (hand-made fixtures)."""
import io
import tarfile

from principia import stacks

TAGS = "# header\n00AA,algebra-lemma-foo\n00AB,more-algebra-definition-bar\n00AC,algebra-section-intro\n00AD,etale-cohomology-theorem-smooth-base-change\n"
TEX = {"algebra": r"""\section{Intro}
\label{section-intro}
\begin{lemma}
\label{lemma-foo}
Let $R \to S$ be a ring map. Then $S \otimes_R S \to S$ is \emph{surjective}. See Lemma \ref{lemma-bar}.
\end{lemma}
\begin{proof} no </proof>""",
       "more-algebra": "\\begin{definition}\n\\label{definition-bar}\nA ring is 'etale.\n\\end{definition}",
       "etale-cohomology": "\\begin{theorem}[Smooth base change]\n\\label{theorem-smooth-base-change}\nBase change holds.\n\\end{theorem}"}
LEAN = r'''namespace AlgebraicGeometry
section
/-- doc with ] bracket -/
@[simp, stacks 00AA "part (1)"]
theorem Scheme.foo_surj : True := trivial
end
@[stacks 00AB]
protected def bar : Nat := 0
@[stacks_fixed 00AD, stacks 00AA]
lemma _root_.Other.baz : True := trivial
end AlgebraicGeometry
'''


def test_tags_and_tex():
    tags = stacks.parse_tags(TAGS, ["algebra", "more-algebra", "etale-cohomology"])
    assert [(t[0], t[1], t[2]) for t in tags] == [("00AA", "algebra", "lemma"), ("00AB", "more-algebra", "definition"),
                                                  ("00AC", "algebra", "section"), ("00AD", "etale-cohomology", "theorem")]
    tex = stacks.parse_tex(TEX["algebra"])
    assert tex["lemma-foo"][0] == "lemma" and tex["section-intro"] == ("section", "Intro", 1) and tex["lemma-foo"][2] == 3
    txt = stacks.strip_tex(tex["lemma-foo"][1])
    assert "S ⊗_R S → S" in txt and "surjective" in txt and "\\" not in txt and "$" not in txt
    assert "Smooth" not in stacks.parse_tex(TEX["etale-cohomology"])["theorem-smooth-base-change"][1]


def test_extract_decls():
    r = stacks.extract_decls(LEAN, "StacksCore/AG/Foo.lean")
    got = {(x["tag"], x["decl"], x["kind"], x["side"]) for x in r}
    assert ("00AA", "AlgebraicGeometry.Scheme.foo_surj", "theorem", "Core") in got
    assert ("00AB", "AlgebraicGeometry.bar", "def", "Core") in got
    assert ("00AD", "Other.baz", "lemma", "Core") in got and ("00AA", "Other.baz", "lemma", "Core") in got
    assert [x["comment"] for x in r if x["decl"].endswith("foo_surj")] == ["part (1)"]
    assert all(x["module"] == "StacksCore.AG.Foo" for x in r)
    assert stacks.extract_decls("no attrs here", "StacksCore/X.lean") == []


def test_history_promotion():
    log = ("C\ta\t2026-11-03T10:00:00+00:00\tAnn\nA\tStacksFrontier/X.lean\nA\tStacksCore/Y.lean\n"
           "C\tb\t2026-12-01T10:00:00+00:00\tBo\nR100\tStacksFrontier/X.lean\tStacksCore/X.lean\nM\tStacksCore/Y.lean\n")
    h = stacks.parse_history(log)
    assert h["StacksCore/X.lean"]["promoted_on"] == "2026-12-01" and h["StacksCore/X.lean"]["first_added"] == "2026-11-03"
    assert h["StacksCore/Y.lean"]["commits"] == 2 and h["StacksCore/Y.lean"]["last_modified"] == "2026-12-01"


def _cards():
    chapters = ["algebra", "more-algebra", "etale-cohomology"]
    tags = stacks.parse_tags(TAGS, chapters)
    tex = {c: stacks.parse_tex(t) for c, t in TEX.items()}
    lean = stacks.extract_decls(LEAN, "StacksCore/AG/Foo.lean") + stacks.extract_decls(LEAN.replace("00AB", "00AD"), "StacksFrontier/AG/Bar.lean")
    hist = {"StacksCore/AG/Foo.lean": {"first_added": "2026-11-03", "last_modified": "2026-12-01"}}
    return stacks.build_cards(tags, tex, lean, hist)


def test_build_and_search():
    cards, full, allc = _cards()
    by = {c["tag"]: c for c in cards}
    assert len(allc) == 4 and by["00AB"]["status"] == "Core" and by["00AD"]["status"] == "Core+Frontier"
    assert by["00AA"]["first_added"] == "2026-11-03" and by["00AA"]["lean"][0][1] == "AG.Foo"
    assert stacks.full_module(by["00AA"]["lean"][0]) == "StacksCore.AG.Foo"
    assert "00AC" in by and "surjective" in full["00AA"]
    # Lean name finds its tag; accents fold; status filter
    assert stacks.search_cards(cards, ["scheme.foo_surj"], 1)[0]["tag"] == "00AA"
    assert "00AB" in {c["tag"] for c in stacks.search_cards(cards, ["étale"], 1)}
    assert [c["tag"] for c in stacks.search_cards(cards, ["base", "change"], 1, "unformalized")] == []
    assert {c["tag"] for c in stacks.search_cards(cards, ["intro"], 1, "section")} == {"00AC"}
    assert [c["tag"] for c in stacks.search_cards(cards, ["foo"], 1, "frontier")] == ["00AA", "00AD"]
    assert stacks.search_cards(cards, ["intro"], 1, "frontier") == []


def test_diff_and_report():
    _, full, allc = _cards()
    new = stacks.snapshot(allc, full)
    old = {t: dict(v) for t, v in new.items()}
    old["00AD"]["s"] = "Frontier"          # was Frontier-only, now Core+Frontier -> promoted
    old["00AA"]["s"] = ""                  # newly formalized in Core
    del old["00AC"]                        # new tag
    d = stacks.diff_state(old, new)
    assert d["promoted"] == ["00AD"] and d["new_core"] == ["00AA"] and d["new_tags"] == ["00AC"]
    rep = stacks.new_report(d, {c["tag"]: c for c in allc}, "2026-12-16")
    assert "1 promoted" in rep and "0 newly formalized in Frontier" in rep and "tag/00AD" in rep
    assert "Baseline" in stacks.new_report(d, {}, "2026-12-16", first=True)


def test_stream_tar():
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w:gz") as tf:
        for name, data in (("top/tags/tags", b"x"), ("top/algebra.tex", b"y")):
            ti = tarfile.TarInfo(name)
            ti.size = len(data)
            tf.addfile(ti, io.BytesIO(data))
    buf.seek(0)
    seen = {}
    stacks.stream_tar(buf, lambda p, b: seen.__setitem__(p, b))
    assert seen == {"tags/tags": b"x", "algebra.tex": b"y"}
