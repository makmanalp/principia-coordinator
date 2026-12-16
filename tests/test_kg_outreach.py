"""work/kg/outreach.py: invitee paper matching (hand-curated spellings, homonyms) and banner wording."""
import os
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
