"""aac: parsers for the Alpoge-Anonymous-Claude verification pages (fixtures written by hand)."""
import gzip
import json

from principia import aac

MAIN = ('<h2>The 41 statements</h2><table><tr><th></th></tr>'
        '<tr><td>1</td><td><a href="x/statements/AbcInequalityRationals.lean"><code class="name">AbcInequalityRationals</code></a></td>'
        '<td><a href="projects/11-abc-roth/index.html#AbcInequalityRationalsProved"><code>AbcInequalityRationals.Statement</code></a></td></tr>'
        '</table><h2>The 15 projects</h2><td><a href="projects/11-abc-roth/index.html">11-abc-roth</a></td>')
FURTHER = ('<h2 id="12-four-term-equation">12-four-term-equation</h2><table><tr><th>x</th></tr>'
           '<tr><td><a href="r/blob/main/further/statements/SevenFullSums.lean"><code class="name">SevenFullSums</code></a><br>'
           '<span class="stamp">in the source: <a href="p"><code>Foo.bar</code></a> (<a href="../explorer/explore.html?s=FourTermEquation#d=Foo.bar">explore</a>)</span></td>'
           '<td>Bounds a 7th-power sum with <b>ack 13</b> constants; abc-type.</td><td>40</td><td>ok</td></tr></table>')
BRIDGES = ('<table><tr><th>File</th></tr><tr><td><a href="BuchiBridge.lean">BuchiBridge.lean</a></td><td><code>t1</code></td>'
           '<td><a href="u"><code class="name">SevenFullSums</code></a></td>'
           '<td><a href="v"><code>Buchi.buchi_problem</code></a><br><span class="stamp">Wikipedia/Buchi.lean; marked open there</span></td>'
           '<td><span class="ok">the statement</span></td></tr></table>')


def test_parse_main_and_further_and_bridges():
    st, pr = aac.parse_main(MAIN)
    assert st[0]["name"] == "AbcInequalityRationals" and st[0]["projects"] == ["11"] and pr == {"11": "11-abc-roth"}
    fr = aac.parse_further(FURTHER)
    assert fr[0]["name"] == "SevenFullSums" and fr[0]["project"] == "12-four-term-equation"
    assert fr[0]["source_name"] == "Foo.bar" and fr[0]["lines"] == 40 and "ack 13" in fr[0]["description"]
    br = aac.parse_bridges(BRIDGES)
    assert br["BuchiBridge.lean"]["hypotheses"] == ["SevenFullSums"] and br["BuchiBridge.lean"]["decls"][0]["decl"] == "Buchi.buchi_problem"


def test_rank_structures_by_direct_references():
    graph = {"kinds": ["def", "structure", "class"], "kind": [1, 0, 2, 1], "name": ["A.S", "A.f", "A.C", "A.T_InProof"],
             "files": [{"path": "P/x/S"}, {"path": "P/x/f"}], "file": [0, 1, 0, 1], "tusers": [5, 5, 5, 5],
             "deps": [[1, 0, 2, 0], [0, 0], [0, 0, 1, 0], [0, 0, 2, 0, 1, 0]]}
    atlas = {"views": [{"base": "V1"}, {"base": "V2"}], "files": [["P/x/S", 10, "0", "3", 1, 1, 1]]}
    out = aac.rank_structures(graph, atlas, top=5, names={"A.S": ["structure", "x", "A thing."]})
    assert [o["name"] for o in out] == ["A.S", "A.C"]  # 3 and 2 direct references; the InProof helper is skipped
    assert out[0]["refs"] == 3 and out[0]["proofs"] == 2 and out[0]["statements"] == ["V1", "V2"] and out[0]["described"] == "A thing."


def test_cards_tags_and_search(tmp_path):
    st, pr = aac.parse_main(MAIN)
    fr = aac.parse_further(FURTHER)
    br = aac.parse_bridges(BRIDGES)
    cards = aac.build_cards(st, fr, br, [], pr)
    kinds = sorted(c["kind"] for c in cards)
    assert kinds == ["bridge", "further", "statement"]
    stmt = next(c for c in cards if c["kind"] == "statement")
    assert "abc" in stmt["tags"] and "tower-bounds" in stmt["tags"] and "exponential-diophantine" not in stmt["tags"]
    assert stmt["links"]["explorer"].endswith("explore.html?s=AbcInequalityRationals")
    fu = next(c for c in cards if c["kind"] == "further")
    assert "tower-bounds" in fu["tags"] and "formal-conjectures-bridge" in fu["tags"] and fu["links"]["bridge"]
    path = tmp_path / "c.jsonl"
    aac.write_cards(cards, path)
    back = aac.read_cards(path)
    assert [c["id"] for c in back] == [c["id"] for c in cards]
    assert aac.search_cards(back, ["abc"], 1, n=5)[0]["kind"] in ("statement", "further")
    assert aac.search_cards(back, ["abc"], 1, kind="bridge") == []
    assert aac.read_cards(tmp_path / "nope.jsonl") == []


def test_keyword_tags_no_false_positives():
    assert "linear-forms-in-logs" not in aac.keyword_tags("a system of linear forms inequality")
    assert "tower-bounds" not in aac.keyword_tags("a stack of things, back 5")
    assert "tower-bounds" in aac.keyword_tags("bound ack 28 (b+5)")


def test_gunzip_json():
    assert aac.gunzip_json(gzip.compress(json.dumps({"a": 1}).encode())) == {"a": 1}
    assert aac.gunzip_json(b'{"a": 2}') == {"a": 2}
