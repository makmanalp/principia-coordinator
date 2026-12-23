import pathlib
import csv
import io
import json

from principia import rosetta

FIXTURE = """# Rosetta

Intro prose line with | pipes in it? no.

| Project term / result | External equivalent | Status | Source (ours) | Source (external) |
|---|---|---|---|---|
| **Basic objects** | | | | |
| 2-adic classes / cylinders n mod 2^k | parity vectors (Terras) | Same | n-aaaaaaaaaa | Terras 1976 (REF) |
| rank / price (well-founded measure)<br>★ price | ranking function / termination measure | Cousin; survey says more | `Rank.rank` | [Applegate-Lagarias](http://x.org/a) (REF); Checked by Bob, 14 Dec: Verified. |
| broken row with only | three cells | here |
| Shield, marked (Mark), unmarked, owner<br>★<br>Plain: A membership test on a catalogue that a Source must pass; 2<sup>k</sup> rays, <i>roughly</i>. | (no external match found) | New (no external match after search) | `Shield` | |
| helper (cheaper caller) | induction hypothesis at a smaller element | Special case | n-bbbbbbbbbb | Monks (REF) |
**Techniques**

- **Krasikov difference inequalities** (REF). They bound counts by LP.

| Project term / result | External equivalent | Status | Source (ours) | Source (external) |
|---|---|---|---|---|
| contact T^i x = T^j y, clocks | coalescence with `a | b` stopping times | Same | n-cccccccccc | LaDue (UNREF) |
"""


def rows():
    return rosetta.parse_text(FIXTURE)[0]


def test_parse_skips_malformed_keeps_prose():
    rs, skipped = rosetta.parse_text(FIXTURE)
    assert len(skipped) == 1 and "broken row" in skipped[0][1]
    kinds = [r["kind"] for r in rs]
    assert kinds.count("row") == 5 and kinds.count("prose") == 1
    r = next(r for r in rs if r["term"].startswith("rank"))
    assert r["grade"] == "Cousin" and r["section"] == "Basic objects"
    assert "http" not in r["source_external"] and "Applegate-Lagarias" in r["source_external"]
    assert any(c.startswith("Checked by Bob") for c in r["caveats"])
    # pipe inside a backtick span stays in its cell
    assert "a | b" in next(r for r in rs if r["term"].startswith("contact"))["external"]


def test_lookup_exact_alias_fuzzy_reverse():
    rs = rows()
    assert rosetta.lookup(rs, "shield")[0][1]["term"].startswith("Shield")
    assert rosetta.lookup(rs, "Mark")[0][1]["term"].startswith("Shield")
    assert rosetta.lookup(rs, "price")[0][1]["term"].startswith("rank")
    assert rosetta.lookup(rs, "fee")[0][1]["term"].startswith("rank")  # alias of price
    assert rosetta.lookup(rs, "ball")[0][1]["term"].startswith("2-adic")  # alias cylinder
    assert rosetta.lookup(rs, "helpr")[0][1]["term"].startswith("helper")  # fuzzy
    assert rosetta.lookup(rs, "zzzzqq") == []
    hit = rosetta.lookup(rs, "Terras", external=True)
    assert hit and hit[0][1]["term"].startswith("2-adic")
    assert len(rosetta.lookup(rs, "caller")) <= 3


def test_dump_formats():
    rs = rows()
    d = json.loads(rosetta.dump(rs, "json"))
    assert len(d) == 6 and {"term", "external", "grade", "source_ours"} <= set(d[0])
    cs = list(csv.reader(io.StringIO(rosetta.dump(rs, "csv"))))
    assert cs[0][2] == "term" and len(cs) == 7
    md = rosetta.dump(rs, "md")
    assert md.splitlines()[0].startswith("| id") and "helper" in md
    only = json.loads(rosetta.dump(rs, "json", grade="cousin"))
    assert [r["term"][:4] for r in only] == ["rank"]
    assert len(json.loads(rosetta.dump(rs, "json", grade="Special case"))) == 1


def test_plain_words_and_key_flag():
    rs = rows()
    sh = next(r for r in rs if r["term"].startswith("Shield"))
    assert sh["term"] == "Shield, marked (Mark), unmarked, owner"  # extras are not part of the term or its keys
    assert not any("membership" in k for k in sh["keys"])
    assert sh["key"] and sh["key_label"] == "Shield, marked (Mark), unmarked, owner"  # bare ★: label = term
    assert sh["plain"] == "A membership test on a catalogue that a Source must pass; 2^k rays, roughly."
    rk = next(r for r in rs if r["term"].startswith("rank"))
    assert rk["key"] and rk["key_label"] == "price" and rk["plain"] == ""
    hp = next(r for r in rs if r["term"].startswith("helper"))
    assert not hp["key"] and hp["key_label"] == "" and hp["plain"] == ""
    assert all(r["key"] is False for r in rs if r["kind"] == "prose")
    assert rosetta.split_term("x <br/> **Plain:** a b <BR> ★ y") == ("x", "y", "a b")
    assert rosetta.split_term("x<br>stray line") == ("x stray line", None, "")
    assert rosetta.plain_text("3<sup>j</sup>w and 2<sup>k−2</sup> and T<sub>d</sub>(n) &amp; <b>z</b>") == \
        "3^(j)w and 2^(k−2) and T_d(n) & z"
    out = rosetta.fmt_row(sh)
    assert "plain: A membership test" in out and "★ key term" in out


def test_dump_and_lint_carry_plain_words():
    rs = rows()
    d = json.loads(rosetta.dump(rs, "json"))
    assert {"key", "key_label", "plain"} <= set(d[0])
    cs = list(csv.reader(io.StringIO(rosetta.dump(rs, "csv"))))
    assert cs[0][3:5] == ["key_label", "plain"]
    assert any("membership test" in c for row in cs for c in row)
    assert "membership test" in rosetta.dump(rs, "md")
    f = lint("The Shield blocks it.")[0]
    assert f["plain"].startswith("A membership test") and "in plain words: A membership test" in f["suggestion"]
    assert "in plain words" in rosetta.fmt_flags([f], "x")[0]


def lint(text):
    return rosetta.lint_text(text, rows())


def test_lint_unglossed_vs_glossed():
    assert [f["canonical"] for f in lint("The Shield blocks it.")] == ["Shield"]
    f = lint("The Shield blocks it.")[0]
    assert f["line"] == 1 and f["col"] == 5
    assert lint("The Shield (a membership test) blocks it.") == []
    assert lint("The helper, i.e. an induction hypothesis at a smaller element, works.") == []
    assert lint("Each price is a ranking function here.") == []
    assert lint("**Shield** a landed test.\nLater the Shield returns.") == []
    assert lint("Shield: a landed test.\nThe Shield again.") == []


def test_lint_case_code_urls_first_use():
    assert lint("the shield of a knight") == []      # capitalised terms are case-sensitive
    assert lint("A Mark here") and lint("price tag here")  # lowercase terms match any case
    assert lint("Use `Shield` and ```Shield``` here") == []
    assert lint("```\nShield\n```\nplain") == []
    assert lint("see https://x.org/Shield and [t](http://x.org/Shield)") == []
    assert lint("Marking is fine, Shielded too, shieldwall") == []   # whole words only
    # first glossed use silences later ones; an unglossed first use does not
    assert lint("Shield (a test). Then the Shield again. And Shield.") == []
    assert len(lint("The Shield. The Shield.")) == 2
    assert len(rosetta.collapse(lint("The Shield. The Shield."))) == 1


def test_lint_exit_codes_and_cli(tmp_path, capsys, monkeypatch):
    tab = tmp_path / "R.md"
    tab.write_text(FIXTURE)
    bad, good = tmp_path / "bad.md", tmp_path / "good.md"
    bad.write_text("The Shield and the helper.\n")
    good.write_text("The Shield (a test) and the helper (induction hypothesis).\n")
    assert rosetta.main(["lint", str(bad), "--table", str(tab)]) == 1
    out = capsys.readouterr().out
    assert "Shield" in out and "2 flag(s)" in out
    assert rosetta.main(["lint", str(good), "--table", str(tab)]) == 0
    assert rosetta.main(["lint", str(bad), "--json", "--table", str(tab)]) == 1
    capsys.readouterr()
    assert rosetta.main(["lint", str(bad), "--json", "--table", str(tab)]) == 1
    assert len(json.loads(capsys.readouterr().out)) == 2
    monkeypatch.setattr("sys.stdin", io.StringIO("The Shield."))
    assert rosetta.main(["lint", "-", "--table", str(tab)]) == 1
    assert rosetta.main(["lookup", "shield", "--table", str(tab)]) == 0
    assert rosetta.main(["lookup", "nothingatall", "--table", str(tab)]) == 1
    assert rosetta.main(["dump", "--csv", "--grade", "Same", "--table", str(tab)]) == 0


def test_real_table_smoke():
    rs, skipped = rosetta.parse_text(pathlib.Path(rosetta.ROSETTA).read_text(encoding="utf-8"))
    assert len(rs) >= 80
    assert sum(r["kind"] == "row" for r in rs) >= 75
    assert not skipped
    assert all(r["grade"] for r in rs if r["kind"] == "row")
    assert rosetta.lookup(rs, "Shield")[0][1]["grade"] == "New"
    assert rosetta.lookup(rs, "forest")
    keys = [r for r in rs if r["key"]]
    assert len(keys) >= 8 and all(r["key_label"] for r in keys)
    for t in ("rung", "K partner", "witnesses", "thread point", "Shield", "caller", "helper", "world"):
        assert rosetta.lookup(rs, t)[0][1]["plain"], t
    assert rosetta.lookup(rs, "rung")[0][1]["grade"] == "Internal"
    assert not any("<br>" in r["term"] or "Plain:" in r["term"] for r in rs)


def test_lint_suggestion_only_from_own_row():
    f = lint("The Shield blocks it.")[0]  # own row (first term of its cell)
    assert "membership test" in f["suggestion"] and "shared row" not in f["suggestion"]
    f = lint("The helper works.")[0]
    assert "induction hypothesis" in f["suggestion"]
    # secondary term of a grouped row: gloss comes with a shared-row caveat
    f = lint("The owner pays.")[0]
    assert "shared row" in f["suggestion"] and "membership test" in f["suggestion"]
    # flagged term with no row: no borrowed text
    f = lint("A pair state appears.")[0]
    assert f["suggestion"].startswith("no Rosetta row yet") and f["plain"] == "" and f["row"] == ""
    # term only mentioned inside another row's text (Shield's plain text says 'rays' and 'Source')
    f = lint("The Source is large.")[0]
    assert f["suggestion"].startswith("no Rosetta row yet") and "membership" not in f["suggestion"]
    f = lint("The buyer pays.")[0]
    assert f["row"] == "" and "membership" not in f["suggestion"]


def test_short_row_padded_not_skipped():
    txt = "| T | E | Cousin (x). Sources: y |\\n".replace("\\n", "\n")
    rs, skipped = rosetta.parse_text(txt)
    assert not skipped and rs[0]["grade"] == "Cousin"


def test_concept_lines_parse_and_dump():
    rs = rosetta.parse_text("| Project term / result | E | S | O | X |\n|---|---|---|---|---|\n"
                            "| contact<br>Concept: coalescence, concept:sufficient-sets<br>★ contact | coalescence | Same | n-a | |\n")[0]
    assert rs[0]["concepts"] == ["coalescence", "sufficient-sets"] and rs[0]["key"] and rs[0]["term"] == "contact"
    assert "concept:coalescence, concept:sufficient-sets" in rosetta.fmt_row(rs[0])
    assert json.loads(rosetta.dump(rs, "json"))[0]["concepts"] == ["coalescence", "sufficient-sets"]


SEARCH_TABLE = """
| Project term / result | External equivalent | Status | Source (ours) | Source (external) |
|---|---|---|---|---|
| returns<br>Search: return words, return counts => Christoffel, Stern-Brocot | x | Cousin | a | b |
| rotation<br>Search: rotation + word => cyclic shift<br>Plain: a turn. | y | Same | a | b |
"""


def test_search_lines_parse_and_stay_out_of_the_term():
    groups = rosetta.search_groups(SEARCH_TABLE)
    assert groups == [
        ([["return words"], ["return counts"]], ["Christoffel", "Stern-Brocot"]),
        ([["rotation", "word"]], ["cyclic shift"]),
    ]
    rows, skipped = rosetta.parse_text(SEARCH_TABLE)
    assert [r["term"] for r in rows] == ["returns", "rotation"] and not skipped
    assert rows[1]["plain"] == "a turn."


def test_expand_query(tmp_path, monkeypatch):
    table = tmp_path / "ROSETTA.md"
    table.write_text(SEARCH_TABLE, encoding="utf-8")
    monkeypatch.setattr(rosetta, "ROSETTA", table)
    assert rosetta.expand_query("two Return Counts here").endswith(
        " Christoffel Stern-Brocot"
    )
    # '+' needs every word; whole words only
    assert rosetta.expand_query("irrational rotation") == "irrational rotation"
    assert rosetta.expand_query("rotation of words") == "rotation of words"
    assert rosetta.expand_query("rotation of a word").endswith(" cyclic shift")


def test_real_table_has_search_groups():
    assert rosetta.search_groups()
