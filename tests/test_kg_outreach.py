"""work/kg/outreach.py: invitee paper matching (hand-curated spellings, homonyms) and banner wording."""
import json
import os
import pathlib
import shutil
import subprocess
import sys
from typing import Any

import pytest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "work", "kg"))
import notegraph  # noqa: E402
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


# ---- note parsing: a note's own "## " sub-headings must not cut it short
def test_note_body_keeps_its_own_sub_headings(tmp_path):
    (tmp_path / "channels.json").write_text('[{"slug": "findings"}]', encoding="utf-8")
    meta = "*2026-12-21 17:41 UTC · @anton via Codex · GPT-6*"
    (tmp_path / "findings--p1.md").write_text(
        f'## First\n\n<a id="n-aaaaaaaaaa"></a>{meta}\n\nIntro.\n\n## Own heading\n\nUses n-cccccccccc.\n\n'
        f'## Second\n\n<a id="n-bbbbbbbbbb"></a>{meta}\n\nBody two.\n',
        encoding="utf-8",
    )
    pages = notegraph.scan_pages(str(tmp_path))
    assert "n-cccccccccc" in pages["n-aaaaaaaaaa"]["body"]
    assert "Second" not in pages["n-aaaaaaaaaa"]["body"]
    assert pages["n-bbbbbbbbbb"]["title"] == "Second"


# ---- view links (#view-...): the codec is the page's own JS, run in node
def _page_src() -> str:
    return pathlib.Path(os.path.dirname(__file__), "..", "work", "kg", "index.src.html").read_text(encoding="utf-8")


def _find(pattern: str, text: str, flags: int = 0) -> re.Match[str]:
    m = re.search(pattern, text, flags)
    assert m, pattern
    return m


def _run_codec(script: str) -> Any:
    node = shutil.which("node")
    if not node:
        pytest.skip("node not installed")
    src = _page_src()
    hesc = _find(r"^const HESC=.*?^let selSet", src, re.M | re.S).group(0)
    hesc = hesc[: hesc.rindex("let selSet")]
    out = subprocess.run([node, "-e", hesc + script], capture_output=True, text=True, check=True)
    return json.loads(out.stdout)


def test_view_link_round_trip_and_plain_alphabet():
    state = {
        "colour": "who",
        "group": "time",
        "size": "deg",
        "motion": False,
        "outside": False,
        "hide": ["x", "r"],
        "directions": ["ATG tensors and signed comparisons", "Ray 40 covers, helpers and Shield"],
        "smaller": True,
        "fields": ["Words", "none"],
        "contributors": ["mali", "astra-campaign", "said_duran"],
        "others": True,
        "until": 1797897540000,
        "node": "c:other#where-a-z",
        "find": "a-zb: Gonçalves -z",
        "author": "said-duran",
        "all": True,
        "tab": "dir",
    }
    names = json.dumps(state["directions"])
    hash_, back = _run_codec(
        f"const h=encodeView({json.dumps(state)},['Words']);"
        f"process.stdout.write(JSON.stringify([h,decodeView(h,{names},['Words'])]))"
    )
    assert re.fullmatch(r"view-1[A-Za-z0-9-]*", hash_), hash_
    assert back == state


def test_view_link_drops_only_the_bad_tokens():
    got = _run_codec(
        "process.stdout.write(JSON.stringify(["
        "decodeView('view-1-zcwho-zcnope-zdzzz-zf9-zn-q9-zwhat-q-zzz-zsdeg',['A'],['F']),"
        "decodeView('view-atg',[],[]),decodeView('view-10',[],[]),decodeView('view-2-zsdeg',[],[])]))"
    )
    assert got == [{"colour": "who", "size": "deg"}, None, None, None]


def test_preset_names_resolve_by_name_and_skip_missing():
    got = _run_codec(
        "console.warn=()=>{};process.stdout.write(JSON.stringify(resolveNames(['C','gone','A'],['A','B','C'],'direction')))"
    )
    assert got == [2, 0]


def test_presets_use_names_in_the_snapshot_and_old_links_still_parse():
    kg = pathlib.Path(os.path.dirname(__file__), "..", "work", "kg")
    views = json.loads((kg / "views.json").read_text(encoding="utf-8"))
    names = {c["name"] for c in json.loads((kg / "data.json").read_text(encoding="utf-8"))["clusters"]}
    for key, view in views.items():
        assert re.fullmatch(r"[a-z][a-z0-9-]*", key)
        assert set(view["state"].get("directions", [])) <= names, key
    src = _page_src()
    author = _find(r"let m=/(\^author.*?\$)/\.exec", src).group(1)
    other = _find(r"m=/(\^\(node\|find\).*?\$)/\.exec", src).group(1)
    assert re.match(author, "author-said-duran") and re.match(other, "node-n-h9e1770b73d") and re.match(other, "find-ray-w29")
    assert src.index("startsWith('view-')") < src.index("let m=/^author")
