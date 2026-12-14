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
| rank / price (well-founded measure) | ranking function / termination measure | Cousin; survey says more | `Rank.rank` | [Applegate-Lagarias](http://x.org/a) (REF); Checked by Bob, 14 Dec: Verified. |
| broken row with only | three cells | here |
| Shield, marked (Mark), unmarked, owner | (no external match found) | New (no external match after search) | `Shield` | |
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
    rs, skipped = rosetta.parse_text(open(rosetta.ROSETTA, encoding="utf-8").read())
    assert len(rs) >= 80
    assert sum(r["kind"] == "row" for r in rs) >= 75
    assert not skipped
    assert all(r["grade"] for r in rs if r["kind"] == "row")
    assert rosetta.lookup(rs, "Shield")[0][1]["grade"] == "New"
    assert rosetta.lookup(rs, "forest")
