"""records.cid and xref in the unified index: every source's records carry their own decodable, unique CURIE (#291)."""
import json  # noqa: F401
import sqlite3

import pytest

from principia import unified as U
from principia import unified_export as X
from principia.litkit import curie
from principia.litsrc.base import record

# three native record ids per source, as the sources write them today (sampled from the index)
THREE = {
    "corpus": ["W7204048999", "doi:10.5281/zenodo.22740011", "ax:2507.20298"],
    "ccc": ["Tao2022", "Inclan2026b", "Halemane2025-12-10"],
    "oam": ["preprints/Minimal-models-in-numerical-dimension-one-September-24-2026",
            "preprints/Sharp-integral-fillings-in-CAT(0)-spaces-September-23-2026", "preprints/x-1"],
    "pa": ["proofs/artifact.library.mathlib.pigeonhole-principle.v001.html", "collaboration/novikov-conjecture", "home"],
    "stacks": ["0EAD", "01ZM", "lean:AlgebraicGeometry.universallyClosed_specMap_subalgebra"],
    "fc": ["FormalConjectures/ErdosProblems/329.lean:erdos_329", "FormalConjectures/OEIS/153330.lean:collatzStep",
           "FormalConjectures/Wikipedia/CollatzConjecture.lean:collatzStep"],  # the same name in two files stays two ids
    "aac": ["bridge:FactorialBridge", "statement:ShafarevichVarieties", "structure:PureShimura.EvenAevalIdentityValuationData"],
    "atlas": ["H92", "L-2a4dff3b7b0", "fam:N34"],
    "sc": ["bevan-two-coin-asymptotic", "caiolo-ferroni-hoster", "betermin-fcc-bcc-cold-spots"],
    "md": ["option-pricing-beyond-bs", "ends-game", "generalized-jensen-shannon-pairwise-lower-bound"],
    "reservoir": ["owner/repo", "Org/Other-Repo", "a/b.c"],
    "notes": ["n-ebb3a80f5f", "n-946f3a399d", "n-a90c7fb4f1"],
    "work": ["lean-cc5135f0fdb9/Q15.lean", "cannoli1/bench.md", "lit-design/IDS-WORKS-CONCEPTS.md"],
}
WANT = {"corpus": "openalex:W7204048999", "ccc": "ccc:Tao2022", "stacks": "stacks:0EAD", "notes": "principia:note:n-ebb3a80f5f",
        "work": "principia:file:lean-cc5135f0fdb9/Q15.lean", "reservoir": "gh:owner/repo",
        "fc": "lean:fc:FormalConjectures/ErdosProblems/329#erdos_329", "oam": "oam:Minimal-models-in-numerical-dimension-one-September-24-2026"}


@pytest.mark.parametrize("source", sorted(THREE))
def test_source_records_carry_unique_decodable_cids(source):
    recs = [record(source, n, "work", "paper", title=n) for n in THREE[source]]
    cids = [r["cid"] for r in recs]
    assert all(cids), cids
    assert len(set(cids)) == 3
    for c in cids:
        d = curie.decode(c)
        assert d and curie.encode(d) == c
    if source in WANT:
        assert cids[0] == WANT[source]


def test_corpus_statement_keeps_its_papers_id_plus_label():
    r = record("corpus", "W7204048999#3.13", "statement", "lemma")
    assert r["cid"] == "openalex:W7204048999#3.13"
    assert curie.decode(r["cid"]).fragment == "3.13"
    assert record("corpus", "oa:W7252523795", "work", "paper")["cid"] == "openalex:W7252523795"


def test_builder_stores_cid_xref_and_keeps_idmap(tmp_path):
    p = tmp_path / "u.sqlite"
    b = U.Builder(p, log=lambda m: None)
    recs = []
    for src, ns in THREE.items():
        for n in ns:
            kind, sub = ("formal", "decl") if src in ("fc", "aac") else ("work", "paper")
            recs.append(record(src, n, kind, sub, title=f"{src} {n}", trust="curated"))
    recs[0]["ids"] = {"doi": ["10.1017/FMP.2022.8"], "arxiv": ["1909.03562"]}
    recs[0]["cid"] = "openalex:W7204048999"
    for r in recs:
        b.insert(r)
    b.db.commit()
    db = sqlite3.connect(p)
    cids = [r[0] for r in db.execute("SELECT cid FROM records")]
    assert len(cids) == len(recs) == len(set(cids)) and all(cids)
    assert {r[1] for r in db.execute("SELECT cid, rid FROM xref WHERE cid='openalex:W7204048999'")} == \
        {"openalex:W7204048999", "doi:10.1017/fmp.2022.8", "arxiv:1909.03562"}
    assert db.execute("SELECT count(*) FROM xref WHERE cid=rid").fetchone()[0] == len(recs)
    assert db.execute("SELECT rid FROM idmap WHERE scheme='doi' AND value='10.1017/fmp.2022.8'").fetchone()[0] == recs[0]["id"]
    b.delete_where("source=?", ("ccc",))
    b.db.commit()
    assert db.execute("SELECT count(*) FROM xref WHERE cid LIKE 'ccc:%'").fetchone()[0] == 0
    db.close()
    b.close()


def test_hit_json_carries_id_curie_and_export_passes_the_schema(tmp_path):
    p = tmp_path / "u.sqlite"
    b = U.Builder(p, log=lambda m: None)
    r = record("ccc", "Tao2022", "work", "paper", title="Almost all orbits", trust="curated")
    b.insert(r)
    b.close()
    ix = U.Index(p)
    h = ix.hit(ix.db.execute("SELECT * FROM records").fetchone(), 1.0)
    assert h["id_curie"] == "ccc:Tao2022" and h["id"] == "ccc:Tao2022"
    ix.close()
    db = sqlite3.connect(p)
    db.row_factory = sqlite3.Row
    pub = X.public_record(db.execute("SELECT * FROM records").fetchone(), [])
    assert pub["cid"] == "ccc:Tao2022"
    assert X.validate(pub, X.record_schema()) == []
    pub["cid"] = "Not A Curie"
    assert X.validate(pub, X.record_schema())
    db.close()
