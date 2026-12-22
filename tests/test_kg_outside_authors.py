"""work/kg/outside_authors.py: conservative name merging and the per-author counts of the "Outside authors" view."""

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

KG = Path(__file__).resolve().parent.parent / "work" / "kg"
sys.path.insert(0, str(KG))
import outside_authors as oa  # noqa: E402  # ty: ignore[import-not-found]


def test_merges_case_accents_initials_and_comma_form() -> None:
    m = oa.merge_names(
        ["Jeffrey C. Lagarias", "J. C. Lagarias", "J. Lagarias", "Lagarias, Jeffrey"]
    )
    assert set(m.values()) == {"Jeffrey C. Lagarias"}
    m = oa.merge_names(["Jean-Louis Verger-Gaugry", "J.‐L. Verger‐Gaugry"])
    assert len(set(m.values())) == 1
    m = oa.merge_names(
        ["EL JAOUHARI, Naoufal", "El Jaouhari, Naoufal", "N. El Jaouhari"]
    )
    assert set(m.values()) == {"Naoufal El Jaouhari"}
    assert len(set(oa.merge_names(["Štefan Znám", "Stefan Znam"]).values())) == 1
    assert (
        len(
            set(
                oa.merge_names(
                    ["Benne de Weger", "de Weger, Benne", "B. de Weger"]
                ).values()
            )
        )
        == 1
    )


@pytest.mark.parametrize(
    "a,b",
    [
        (
            "Kenneth Monks",
            "Keenan Monks",
        ),  # same family, same initial, different first names
        ("John Smith", "Jane Smith"),
        ("Jeffrey A. Smith", "Jeffrey C. Smith"),
        ("Zhi-Ming Gu", "Qiyuan Gu"),
        ("Tao", "Terence Tao"),  # a surname alone is never enough
        ("Alex Gu", "Gu, Qiyuan (Alex)"),
    ],
)
def test_different_people_stay_apart(a: str, b: str) -> None:
    m = oa.merge_names([a, b])
    assert m[a] != m[b]


def test_ambiguous_initial_joins_nobody() -> None:
    m = oa.merge_names(["John Smith", "Jane Smith", "J. Smith"])
    assert len(set(m.values())) == 3
    assert oa.merge_names(["et al."]) == {}


def test_split_citation_keeps_one_family_given_together() -> None:
    assert oa.split_citation("Rajab, Raouf") == ["Rajab, Raouf"]
    assert oa.split_citation("EL JAOUHARI, Naoufal") == ["EL JAOUHARI, Naoufal"]
    assert oa.split_citation("Yasuaki Ito, Koji Nakano") == [
        "Yasuaki Ito",
        "Koji Nakano",
    ]


def _corpus(tmp: Path) -> dict[str, dict[str, Any]]:
    rows = [
        {
            "key": "p1",
            "citation": "Jeffrey C. Lagarias (1985) The 3x+1 problem. Monthly",
            "ids": {"arxiv": "1111.1111", "doi": "10.1/x"},
        },
        {
            "key": "p2",
            "citation": "J. Lagarias, Terence Tao (2000) Another. J",
            "ids": {"doi": "10.2/y"},
        },
        {
            "key": "p3",
            "citation": "Solo Author (2001) Third. J",
            "ids": {"doi": "10.3/z"},
        },
    ]
    (tmp / "index_public.jsonl").write_text(
        "".join(json.dumps(r) + "\n" for r in rows), encoding="utf-8"
    )
    return oa.load_papers(str(tmp))


def test_aggregate_counts_each_note_once(tmp_path: Path) -> None:
    papers = _corpus(tmp_path)
    cites: list[oa.Citation] = [
        # two Lagarias papers, one note
        ("n1", "ann", 0, 500, ["arXiv:1111.1111", "doi:10.2/y"]),
        ("n2", "ann", 0, 200, ["doi:10.1/X"]),  # the DOI of an arXiv paper, any case
        ("n3", "bob", 1, 0, ["doi:10.48550/arXiv.1111.1111"]),  # undated
        # undrawn note: counted, dated, no direction
        ("n4", "bob", None, 100, ["doi:10.2/y", "doi:10.9/unknown"]),
    ]
    people = {p.name: p for p in oa.aggregate(cites, papers)}
    lag, tao = people["Jeffrey C. Lagarias"], people["Terence Tao"]
    assert (len(lag.notes), dict(lag.dirs), dict(lag.who), lag.first) == (
        4,
        {0: 2, 1: 1},
        {"ann": 2, "bob": 2},
        100,
    )
    assert sorted(lag.papers) == ["p1", "p2"]
    assert (len(tao.notes), dict(tao.dirs), tao.first) == (2, {0: 1}, 100)
    assert "Solo Author" not in people
    nodes: list[dict[str, Any]] = [
        {"k": "n", "id": "n1", "c": 0, "f": 5, "f2": [5]},
        {"k": "n", "id": "n3", "c": 1, "f": 5, "f2": [5]},
        {
            "k": "x",
            "id": "X:arXiv:1111.1111",
            "c": 4,
            "f": 2,
            "f2": [2, 3],
            "u": "https://arxiv.org/abs/1111.1111",
        },
    ]
    pay = oa.payload(list(people.values()), nodes)
    row = pay["a"][0]
    assert row[0] == "Jeffrey C. Lagarias" and row[1] == 4 and row[3] == [0, 2, 1, 1]
    assert [pay["w"][w] for w in row[4][::2]] == ["ann", "bob"]
    assert 2 in [p[3] for p in pay["p"]]
    # main direction by citing notes, fields from the drawn paper, earliest date, drawn citing notes
    assert row[5:] == [0, 2, [2, 3], 100, [0, 1]]
    # no drawn paper (Tao's only paper is not drawn): fields come from the citing notes
    assert pay["a"][1][5:] == [0, 5, [5], 100, [0]]
    assert oa.co_cited(list(people.values()), {"n1", "n4"}, ["J. Lagarias"]) == [
        ["Terence Tao", 2]
    ]


def test_payload_direction_falls_back_to_papers(tmp_path: Path) -> None:
    cites: list[oa.Citation] = [
        (n, "a", None, 0, ["arXiv:1111.1111"]) for n in ("u1", "u2")
    ]
    people = oa.aggregate(cites, _corpus(tmp_path))
    paper = {
        "k": "x",
        "id": "X",
        "c": 4,
        "f": -1,
        "u": "https://arxiv.org/abs/1111.1111",
    }
    assert oa.payload(people, [paper])["a"][0][5:] == [4, -1, [], 0, []]
    assert oa.payload(people, [])["a"][0][5] == -1


def test_payload_cut(tmp_path: Path) -> None:
    people = oa.aggregate([("n1", "a", 0, 1, ["doi:10.3/z"])], _corpus(tmp_path))
    assert oa.payload(people, [])["a"] == []  # one citing note is below MIN_NOTES


@pytest.mark.skipif(shutil.which("node") is None, reason="no node")
def test_view_codec_outside_authors() -> None:
    src = (KG / "index.src.html").read_text(encoding="utf-8")
    codec = src[src.index("const HESC=") : src.index("// </view-codec>")]
    js = codec + (
        "const h=encodeView({group:'cluster',colour:'dir',outside:'authors',hide:['a']},[]);"
        "console.log(JSON.stringify([h,decodeView(h,[],[]),decodeView('view-1-zcdir-zgoa',[],[]),"
        "decodeView('view-1-zgtime-zx0',[],[])]))"
    )
    out = subprocess.run(
        ["node", "-e", js], capture_output=True, text=True, check=True, env=os.environ
    ).stdout
    h, back, old, inline = json.loads(out)
    assert "-zx2" in h
    assert back == {
        "colour": "dir",
        "group": "cluster",
        "outside": "authors",
        "hide": ["a"],
    }
    assert old == {"colour": "dir", "group": "cluster", "outside": "authors"}
    assert inline == {"group": "time", "outside": False}
    presets = json.loads((KG / "views.json").read_text(encoding="utf-8"))
    assert presets["outside-authors"]["state"] == old | {"colour": "dir"}


@pytest.mark.skipif(shutil.which("node") is None, reason="no node")
def test_author_nodes_go_through_the_normal_node_controls() -> None:
    """Colour-by, the time cut and a direction filter once ignored the separate author mode."""
    src = (KG / "index.src.html").read_text(encoding="utf-8")

    def line(start: str) -> str:
        return next(x for x in src.splitlines() if x.startswith(start)) + "\n"

    def block(start: str, end: str) -> str:
        i = src.index(start)
        return src[i : src.index(end, i)]

    js = (
        "let cmode='dir',cut=Infinity,AV=null,xmode='as';const NDIR=12,PAL=['p0','p1','p2'],GREY='g';"
        "const kindOn={x:true,a:true},F={d:new Set(),m:new Set(),w:new Set()};"
        "const KN={a:['a','A','ka']},wcol=i=>'w'+i,AUT=['ann','bob'],N=[{k:'x',c:0},{k:'n'}],adj=[[],[]],E=[];"
        "const D={oa:{w:['ann','zed','yan'],a:["
        "['Early',3,[],[0,3],[0,2,1,1],0,1,[1],100,[1]],['Late',2,[],[1,2],[0,1,1,1,2,1],1,2,[2],900,[]]]}};"
        + line("const modeHidden=")
        + line("const visible=")
        + line("const passL=")
        + block("function colorOf(n){", "const visible=")
        + block("function addAuthors(){", "// the side-panel block")
        + "addAuthors();const A=N.filter(n=>n.k==='a'),out={};"
        "for(const m of ['dir','field','who']){cmode=m;out[m]=A.map(colorOf)}"
        "out.paper=visible(N[0]);cut=500;out.cut=A.map(visible);"
        "cut=Infinity;F.d.add(1);out.filter=A.map(passL);out.links=E;console.log(JSON.stringify(out))"
    )
    run = subprocess.run(["node", "-e", js], capture_output=True, text=True)
    assert run.returncode == 0, run.stderr
    assert json.loads(run.stdout) == {
        "dir": ["p0", "p1"],
        "field": ["p1", "p2"],
        "who": ["w0", "w-1"],  # Late: two unnamed contributors outweigh ann
        "paper": False,
        "cut": [True, False],
        "filter": [False, True],
        "links": [[1, 2, "ocite"]],
    }
