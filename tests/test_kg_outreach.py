"""work/kg/outreach.py: invitee paper matching (hand-curated spellings, homonyms) and banner wording."""
import os
import pathlib
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "work", "kg"))
import outreach  # noqa: E402


def _inv(slug):
    return next(i for i in outreach.invitees() if i["slug"] == slug)


def test_gu_is_qiyuan_only():
    C = outreach.corpus()
    ps = outreach.papers_of(_inv("gu-qiyuan"), C)
    assert ps and all("Zhi-Ming" not in C[k]["au"] for k in ps)
    assert any("25225225" in (C[k]["ids"].get("doi") or "") for k in ps)


def test_said_duran_last_first_spelling():
    C = outreach.corpus()
    ps = outreach.papers_of(_inv("said-duran"), C)
    assert any(C[k]["au"].startswith("Said Duran, Omar Javier") for k in ps)
    assert all("Volkan" not in C[k]["au"] for k in ps)


def test_name_rules_skip_homonyms():
    lee, chang = _inv("lee-byoungwoo")["rx"], _inv("chang")["rx"]
    assert not lee.search("credits Justin Alick / Lee Marshall")
    assert lee.search("Byoungwoo Lee's triple coalescences")
    assert not chang.search("Kung-Ching Chang on positive operators")


def test_match_by_zenodo_number_and_title():
    C = outreach.corpus()
    bodies = {"n-0000000001": "see Redero Zenodo 23885956 Cor 4",
              "n-0000000002": "Leen, Exact rates in Collatz synchronization, Thm 2",
              "n-0000000003": "nothing relevant; Lee Marshall checker"}
    _, _, res = outreach.match(bodies, C)
    assert "n-0000000001" in set().union(*res["redero"]["papers"].values())
    assert "n-0000000002" in set().union(*res["leen"]["papers"].values())
    assert not res["lee-byoungwoo"]["papers"] and not res["lee-byoungwoo"]["name"]


def test_banner_wording():
    inv = {"name": "A. Person"}
    line, sub = outreach.banner(inv, 1, 3, 3, 1, 0)
    assert line == "A. Person's papers in the Collatz project: 1 paper · cited in 3 project notes · 1 Lean file"
    assert "Lean accepts" in sub and "most connected" not in sub
    line, _ = outreach.banner(inv, 0, 2, 2, 0, 1)
    assert "cited by name in 2 project notes" in line
    assert outreach.banner(inv, 0, 0, 0, 0, 0) == ("", "")


# ---- plain-hash links (the claude.ai host passes only #letters-digits-hyphens to the page)
import re  # noqa: E402

IDS = ["R:9", "L:PartitionLeafBound", "n-9e1770b73d", "X:arXiv:1709.07609", "X:doi:10.5281/zenodo.23268750",
       "c:other#where-a-collatz-orbit-first-lands", "A:said-duran", "P:a_b(c)=d", "two words", "Gonçalves", "\U0001d53d"]


def test_hash_enc_round_trip_and_alphabet():
    for s in IDS:
        h = outreach.hash_enc(s)
        assert re.fullmatch(r"[A-Za-z0-9-]+", h), h
        assert outreach.hash_dec(h) == s
    assert outreach.hash_enc("R:9") == "R--9"
    assert outreach.hash_enc("n-9e1770b73d") == "n-h9e1770b73d"
    assert outreach.hash_dec("R-q9") is None and outreach.hash_dec("bad=") is None and outreach.hash_dec("x-") is None


def test_js_hash_table_matches_python():
    src = pathlib.Path(os.path.dirname(__file__), "..", "work", "kg", "index.src.html").read_text(encoding="utf-8")
    m = re.search(r"const HESC=\{(.*?)\}", src)
    js = dict(re.findall(r"'(.)':'(.)'", m.group(1)))
    assert js == outreach.HASH_ESC


def test_author_links_use_plain_hash():
    assert outreach.author_url("said-duran").endswith("#author-said-duran")
    assert outreach.node_url("R:9").endswith("#node-R--9")


def _rows():
    invs = outreach.invitees()
    ent = {"bn": "X's papers in the Collatz project: 2 papers · cited in 3 project notes"}
    return [(inv, None if inv["slug"] == "kolpakov" else ent, 3) for inv in invs]


def test_fill_markers_touches_only_marker_interiors():
    txt = ("hand text <!-- kg:link leen -->old<!-- /kg:link --> more\n| a | <!-- kg:link merle --><!-- /kg:link --> |\n"
           "- <!-- kg:line leen -->stale line<!-- /kg:line --> tail\n<!-- kg:line nobody -->keep<!-- /kg:line -->\n")
    texts = {inv["slug"]: outreach.link_texts(inv, ent) for inv, ent, _ in _rows()}
    new, seen = outreach.fill_markers(txt, texts)
    assert outreach.strip_markers(new) == outreach.strip_markers(txt)
    assert "#author-leen" in new and "stale line" not in new and "keep" in new
    assert seen == {"leen", "merle", "nobody"}
    assert outreach.fill_markers(new, texts)[0] == new  # idempotent


def test_list_md_rebuild_identical_outside_markers(tmp_path):
    src = outreach.LIST_MD
    with open(src, encoding="utf-8") as fh:
        txt = fh.read()
    p = tmp_path / "LIST.md"
    p.write_text(txt, encoding="utf-8")
    outreach.write_list(_rows(), path=str(p))
    new = p.read_text(encoding="utf-8")
    assert outreach.strip_markers(new) == outreach.strip_markers(txt)
    assert new != txt or "#author-" in txt
    # every invitee has at least one marker, so the 16 Dec additions and near misses get links too
    slugs = set(re.findall(r"<!-- kg:(?:link|line) ([a-z0-9-]+) -->", txt))
    assert {inv["slug"] for inv in outreach.invitees()} <= slugs


def test_every_invitee_has_a_tier_and_cue_regex_guards_homonyms():
    invs = outreach.invitees()
    assert all(i["tier"] in ("central", "fringe") for i in invs)
    rees = _inv("rees")["rx"]
    assert not rees.search("Rees was a frequent visitor")
    assert rees.search("Rees arXiv:2404.12279 conjectures")
