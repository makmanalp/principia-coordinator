"""work/corpus/library_link.py and extract.py: joining library folders to corpus records, statement headings, extras."""
import importlib.util
import json
import sys
from pathlib import Path

CORPUS = Path(__file__).resolve().parents[1] / "work" / "corpus"


def load(name):
    sys.path.insert(0, str(CORPUS))
    spec = importlib.util.spec_from_file_location(name, CORPUS / f"{name}.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


extract = load("extract")
ll = load("library_link")

BODY = "Let n be a positive integer such that the orbit of n under the Collatz map reaches one. " * 3


def test_extract_uppercase_and_foreign_headings():
    t = ("THEOREM 1.1 (Remainder representation). " + BODY + "\n\nCOROLLARY l. " + BODY +
         "\n\nTeorema 2. " + BODY + "\n\nLemme 3.4 " + BODY + "\n\nPROPOSITION IV. " + BODY)
    got = {(s["kind"], s["num"]) for s in extract.statements(t)}
    assert got == {("Theorem", "1.1"), ("Corollary", "1"), ("Theorem", "2"), ("Lemma", "3.4"), ("Proposition", "IV")}


def test_extract_ocr_split_unnumbered_and_section_headings():
    t = ("T HEOREM 2. " + BODY + "\n\nL EMMA 3.1 " + BODY + "\n\nTheorem l " + BODY +
         "\n\nTheorem. " + BODY + "\n\nLemma (Divisibility). " + BODY + "\n\nLemma \u00a71.2 (Uniform). " + BODY)
    got = [(s["kind"], s["num"]) for s in extract.statements(t)]
    assert got == [("Theorem", "2"), ("Lemma", "3.1"), ("Theorem", "1"), ("Theorem", ""), ("Lemma", ""), ("Lemma", "1.2")]


def test_extract_ignores_running_text_and_short_refs():
    t = "by theorem 3 we get that " + BODY + "\ntheorem 4 is used\nTheorem 5.\nLemma 2 shows"
    assert extract.statements(t) == []
    assert extract.statements("Thanks. " + BODY + "\nTheorem. short") == []


def mk_lib(tmp, name, summary, text="x " * 2000):
    d = tmp / "lib" / name
    d.mkdir(parents=True)
    (d / "summary.md").write_text(summary)
    (d / "text.txt").write_text(text)


def rec(key, cit, **kw):
    r = {"key": key, "citation": cit, "year": 2000, "refereed": "y", "ids": {"oa": key}, "abstract": "", "statements": []}
    r.update(kw)
    return r


def test_link_by_doi_title_and_guards(tmp_path):
    mk_lib(tmp_path, "eliahou1993", "# eliahou1993\n\nS. Eliahou (1993) The 3x+1 problem: new lower bounds on nontrivial cycle lengths. Discrete Math. doi:10.1016/0012-365x(93)90052-u\n")
    mk_lib(tmp_path, "crossref", '# crossref\n\n**Citation.** C. Cadogan, "The 3x+1 problem: towards a solution", Caribb. J. (2000). Lagarias bib II (arXiv:math/0608208) entry 20.\n')
    mk_lib(tmp_path, "arxiv-1909.03562", "# t\n\nTao, \"Almost all orbits of the Collatz map attain almost bounded values\".\n")
    mk_lib(tmp_path, "stub", "# stub\n\nS. Eliahou (1993) The 3x+1 problem: new lower bounds on nontrivial cycle lengths.\n", text="short")
    recs = [rec("W1", "Shalom Eliahou (1993) The 3x+1 problem: new lower bounds on nontrivial cycle lengths. Discrete Math",
                ids={"oa": "W1", "doi": "10.1016/0012-365x(93)90052-u"}),
            rec("W2", "Jeffrey C. Lagarias (2006) The 3x+1 problem: an annotated bibliography, II (2000-2009). arXiv", ids={"oa": "W2", "arxiv": "math/0608208"}),
            rec("W3", "Terence Tao (2022) Almost all orbits of the Collatz map attain almost bounded values. Forum Math Pi", library_key="oa-w3")]
    matches, unmatched, skipped, dups = ll.match_folders(recs, str(tmp_path / "lib"))
    assert {d: r["key"] for d, (r, how) in matches.items()} == {"eliahou1993": "W1"}  # cadogan's arXiv cross-reference is not a match
    assert [d for d, _ in skipped] == ["stub"]
    assert [(d, r["key"]) for d, r in dups] == [("arxiv-1909.03562", "W3")]
    assert {d for d, _ in unmatched} >= {"crossref"}


def test_apply_writes_link_and_extras_idempotent(tmp_path):
    mk_lib(tmp_path, "e", "# e\n\nS. Eliahou (1993) The 3x+1 problem: new lower bounds on nontrivial cycle lengths. Discrete Math.\n",
           text="THEOREM 2.1. " + BODY + "\n" + "pad " * 2000)
    idx = tmp_path / "INDEX.jsonl"
    idx.write_text(json.dumps(rec("W1", "Shalom Eliahou (1993) The 3x+1 problem: new lower bounds on nontrivial cycle lengths. Discrete Math")) + "\n")
    args = ["all", "--index", str(idx), "--library", str(tmp_path / "lib")]
    ll.main(args)
    assert "library_key" not in json.loads(idx.read_text())  # dry run writes nothing
    ll.main(args + ["--apply"])
    rows = [json.loads(x) for x in idx.read_text().splitlines()]
    assert rows[0]["library_key"] == "e" and rows[0]["fulltext"] == "y" and rows[0]["statements"][0]["num"] == "2.1"
    keys = {r["key"] for r in rows}
    assert {"W2013547425", "W7248892298", "W7249337711", "W7248939990", "W2150780437", "web:tao-2011-collatz-littlewood-offord"} <= keys
    blog = next(r for r in rows if r["key"].startswith("web:tao"))
    assert blog["kind"] == "blog" and blog["ids"]["url"].startswith("https://terrytao.wordpress.com/2011/08/25/") and blog["abstract"]
    ll.main(args + ["--apply"])
    assert len(idx.read_text().splitlines()) == len(rows)


def test_abstract_helpers_and_importance():
    assert ll.inverted({"b": [1], "a": [0], "c": [2]}) == "a b c"
    assert ll.clean_jats("<jats:p>Abstract. We prove <i>x</i> done.</jats:p>") == "We prove x done."
    assert ll.important({"seed": True}) and ll.important({"cited_by_count": 12}) and not ll.important({"cited_by_count": 2})
