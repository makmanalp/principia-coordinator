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
        (
            "n1",
            "ann",
            0,
            ["arXiv:1111.1111", "doi:10.2/y"],
        ),  # two Lagarias papers, one note
        ("n2", "ann", 0, ["doi:10.1/X"]),  # the DOI of an arXiv paper, any case
        ("n3", "bob", 1, ["doi:10.48550/arXiv.1111.1111"]),
        (
            "n4",
            "bob",
            None,
            ["doi:10.2/y", "doi:10.9/unknown"],
        ),  # undrawn note: counted, no direction
    ]
    people = {p.name: p for p in oa.aggregate(cites, papers)}
    lag, tao = people["Jeffrey C. Lagarias"], people["Terence Tao"]
    assert (len(lag.notes), dict(lag.dirs), dict(lag.who)) == (
        4,
        {0: 2, 1: 1},
        {"ann": 2, "bob": 2},
    )
    assert sorted(lag.papers) == ["p1", "p2"]
    assert (len(tao.notes), dict(tao.dirs)) == (2, {0: 1})
    assert "Solo Author" not in people
    pay = oa.payload(list(people.values()), {"https://arxiv.org/abs/1111.1111": 7})
    row = pay["a"][0]
    assert row[0] == "Jeffrey C. Lagarias" and row[1] == 4 and row[3] == [0, 2, 1, 1]
    assert [pay["w"][w] for w in row[4][::2]] == ["ann", "bob"]
    assert 7 in [p[3] for p in pay["p"]]
    assert oa.co_cited(list(people.values()), {"n1", "n4"}, ["J. Lagarias"]) == [
        ["Terence Tao", 2]
    ]


def test_payload_cut(tmp_path: Path) -> None:
    people = oa.aggregate([("n1", "a", 0, ["doi:10.3/z"])], _corpus(tmp_path))
    assert oa.payload(people, {})["a"] == []  # one citing note is below MIN_NOTES


@pytest.mark.skipif(shutil.which("node") is None, reason="no node")
def test_view_codec_outside_authors_group() -> None:
    src = (KG / "index.src.html").read_text(encoding="utf-8")
    codec = src[src.index("const HESC=") : src.index("// </view-codec>")]
    js = codec + (
        "const h=encodeView({group:'oa',colour:'dir'},[]);"
        "console.log(JSON.stringify([h,decodeView(h,[],[]),decodeView('view-1-zgtime',[],[])]))"
    )
    out = subprocess.run(
        ["node", "-e", js], capture_output=True, text=True, check=True, env=os.environ
    ).stdout
    h, back, old = json.loads(out)
    assert (
        "-zgoa" in h
        and back == {"colour": "dir", "group": "oa"}
        and old == {"group": "time"}
    )
    presets = json.loads((KG / "views.json").read_text(encoding="utf-8"))
    assert presets["outside-authors"]["state"]["group"] == "oa"
