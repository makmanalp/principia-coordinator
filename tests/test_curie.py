"""principia/litkit/curie.py: the canonical id grammar (work/lit-design/IDS-WORKS-CONCEPTS.md sec. 1)."""
from pathlib import Path

import pytest

from principia.litkit import curie as C
from principia.litsrc.base import cid_of

# was {("corpus", "hal:")} (an empty HAL key, no id at all); since 31 Dec such keys get principia:corpus:<key>
NO_CID: set[tuple[str, str]] = set()
FIXTURE = Path(__file__).parent / "data" / "curie_fixture.tsv"


@pytest.mark.parametrize("raw,want", [
    ("arXiv:1909.03562v2", "arxiv:1909.03562"),
    ("https://arxiv.org/pdf/1909.03562v3.pdf", "arxiv:1909.03562"),
    ("doi:10.48550/arXiv.1909.03562", "arxiv:1909.03562"),
    ("math.NT/0309224", "arxiv:math.nt/0309224"),
    ("https://doi.org/10.1017/FMP.2022.8", "doi:10.1017/fmp.2022.8"),
    ("10.20944/preprints202503.0929.v7", "doi:10.20944/preprints202503.0929"),
    ("10.21203/rs.3.rs-123/v3", "doi:10.21203/rs.3.rs-123"),
    ("oa:W2972077893", "openalex:W2972077893"),
    ("openalex:w2972077893", "openalex:W2972077893"),
    ("zbl:0820.11006", "zbl:0820.11006"),
    ("Zbl 0820.11006", "zbl:0820.11006"),
    ("n-ad11718588", "principia:note:n-ad11718588"),  # agents keep writing n-...; it decodes to the internal form
    ("principia:note:n-ad11718588", "principia:note:n-ad11718588"),
    ("n:n-ad11718588", "principia:note:n-ad11718588"),
    ("think-0123456789ab", "principia:part:think-0123456789ab"),
    ("principia:file:work/lit-design/IDS.md", "principia:file:work/lit-design/IDS.md"),
    ("stacks:01zm", "stacks:01ZM"),
    ("hexagon:2612.03291", "hexagon:2612.03291"),
    ("PALOMAR-2026-12-13-000034", "palomar:2026-12-13-000034"),
    ("palomar:PALOMAR-2026-12-13-000034", "palomar:2026-12-13-000034"),
    ("lean:fc:collatz_conjecture", "lean:fc:collatz_conjecture"),
    ("lean:palomar:some-repo:Foo.bar", "lean:palomar:some-repo:Foo.bar"),
    ("concept:Collatz-Conjecture", "concept:collatz-conjecture"),
    ("wd:q837314", "wikidata:Q837314"),
    ("ccc:Tao2022", "ccc:Tao2022"),
    ("num:0.8400", "num:n0p84"),
    ("num:n0p84", "num:n0p84"),
    ("openalex:W7204048999#3.13", "openalex:W7204048999#3.13"),
    ("aac:bridge:FactorialBridge", "aac:bridge:FactorialBridge"),
    ("github:Foo/Bar", "gh:foo/bar"),
    ("isbn:0-306-40615-2", "isbn:9780306406157"),
    ("https://example.com/a?utm_source=x", "url:https://example.com/a"),
    ("2611.39424", "arxiv:2611.39424"),  # typed alone, a bare arXiv id
])
def test_decode_encode(raw, want):
    c = C.decode(raw)
    assert c and C.encode(c) == want
    assert C.decode(want) == c._replace(version="")  # round trip: decode(encode(c)) == c


def test_versions_are_not_identity():
    c = C.decode("arXiv:1909.03562v2")
    assert (c.local, c.version) == ("1909.03562", "v2")
    assert C.encode(c) == "arxiv:1909.03562" and C.encode(c, version=True) == "arxiv:1909.03562v2"
    d = C.decode("10.20944/preprints202503.0929.v7")
    assert C.encode(d, version=True) == "doi:10.20944/preprints202503.0929.v7"


@pytest.mark.parametrize("junk", ["0.84", "foo:bar", "1234", "W", "", "theorem: 3.5", "lean:collatzStep", "concept:Bad Slug",
                                  "doi:foo", "work:lean-cc5135f0fdb9/Q15.lean", "n-123", "arxiv:2611", "ccc:", "see 1909.03562 here"])
def test_junk_is_not_an_id(junk):
    assert C.decode(junk) is None


def test_url_and_display_and_kind():
    assert C.url(C.decode("doi:10.1017/FMP.2022.8")) == "https://doi.org/10.1017/fmp.2022.8"
    assert C.url(C.decode("arxiv:1909.03562")) == "https://arxiv.org/abs/1909.03562"
    assert C.url(C.decode("work:4k2m9qx")) is None
    assert C.display(C.decode("principia:note:n-ad11718588")) == "n-ad11718588"
    assert C.display(C.decode("arxiv:1909.03562")) == "arxiv:1909.03562"
    assert C.kind(C.decode("work:4k2m9qx")) == "work" and C.kind(C.decode("concept:collatz-conjecture")) == "concept"


def _fixture():
    rows = [l.rstrip("\n").split("\t") for l in FIXTURE.read_text(encoding="utf-8").splitlines() if l and not l.startswith("#")]
    return [r for r in rows if len(r) == 3]


def test_fixture_is_big_enough():
    rows = _fixture()
    assert len(rows) > 1500 and {r[0] for r in rows} == {"rec", "idm"}


def test_roundtrip_over_idmap_sample():
    n = 0
    for kind, sch, val in _fixture():
        if kind != "idm":
            continue
        text = val if sch == "principia" else f"{ {'zbmath': 'zbl', 'github': 'gh'}.get(sch, sch) }:{val}"
        c = C.decode(text)
        assert c, (sch, val)
        assert C.decode(C.encode(c)) == c._replace(version=""), (sch, val)
        n += 1
    assert n > 900


def test_every_sampled_record_has_a_decodable_unique_cid():
    seen = {}
    for kind, src, native in _fixture():
        if kind != "rec":
            continue
        cid = cid_of(src, native)
        if (src, native) in NO_CID:
            assert cid is None
            continue
        assert cid, (src, native)
        c = C.decode(cid)
        assert c and C.encode(c) == cid, (src, native, cid)
        assert cid not in seen, (cid, seen[cid], native)
        seen[cid] = native
    assert len(seen) > 800


def test_spans_find_ids_in_running_text_and_mask_blanks_them():
    t = "see zbl:0820.11006, arXiv:2611.39424v2 (doi:10.1017/fmp.2022.8) and n-ad11718588 PALOMAR-2026-12-13-000034 hexagon:2612.03291; x^0.84"
    got = [C.encode(c) for _, _, c in C.spans(t)]
    assert got == ["zbl:0820.11006", "arxiv:2611.39424", "doi:10.1017/fmp.2022.8", "principia:note:n-ad11718588",
                   "palomar:2026-12-13-000034", "hexagon:2612.03291"]
    m = C.mask(t)
    assert len(m) == len(t) and "0.84" in m and "2611" not in m and "000034" not in m and "0820" not in m


def test_spans_leave_prose_alone():
    t = "Theorem: 3.5 holds for x = 1234.5678 and work: 3x+1, see Section 4: 2.5 and n: 12345."
    assert C.spans(t) == []


# ---------------------------------------------------------------------- ids are masked before numbers are read (#291)
@pytest.mark.parametrize("text", [
    "Collatz 1991 zbl:0726.65102 (eigenvalue paper)",      # leaked the constant 0726.65102 into 4 notes
    "see arXiv:2611.39424 for details", "https://arxiv.org/abs/2611.39424v2", "arxiv.org/pdf/2611.39424.pdf",
    "PALOMAR-2026-12-13-000034 is the registry id", "hexagon:2613.03291 (month 13 is not a bare arXiv id)",
    "doi:10.1017/fmp.2022.8 and Zbl 0820.11006", "OEIS A000045 and tag 0A3G",
])
def test_ids_are_never_constants(text):
    from principia import corpus
    assert corpus.constants_of(text) == []


def test_a_real_constant_survives_the_ids_beside_it():
    from principia import corpus, numtok
    t = "the exponent 0.8892 (zbl:0726.65102, arXiv:2611.39424) and 1.58496"
    assert corpus.constants_of(t) == ["0.8892", "1.58496"]
    assert "n0p8892" in numtok.tokens(t) and not any("0726" in x or "2611" in x for x in numtok.tokens(t))


def test_note_consts_and_key_terms_use_the_mask():
    from principia import internal_prior
    body = "Collatz 1991 zbl:0726.65102, PALOMAR-2026-12-13-000034 and 3.14159265 hold."
    assert internal_prior.sig_consts(body) == ["3.14159265"]


# ---- the public prefix table (docs/DATASET.md, docs/dataset/prefixes.json, manifest `prefixes`): generated from the registry ----

def test_every_prefix_is_documented_with_a_canonical_example():
    assert set(C.DOCS) == {p.name for p in C.REGISTRY}
    for r in C.prefix_table():
        c = C.decode(r["example"])
        assert c and C.encode(c) == r["example"] and c.prefix == r["prefix"], r
        assert r["meaning"]


def test_prefix_files_match_curie_py():
    docs = Path(__file__).resolve().parents[1] / "docs"
    fix = "stale: .venv/bin/python -m principia.litkit.curie --write-all"
    md = (docs / "DATASET.md").read_text(encoding="utf-8")
    assert C.with_prefix_table(md) == md, "docs/DATASET.md prefix table " + fix
    assert (docs / "dataset" / "prefixes.json").read_text(encoding="utf-8") == C.prefixes_json(), "prefixes.json " + fix


def test_chat_and_part_prefixes():
    assert C.encode(C.decode("principia:chat:c-424e1f004651")) == "principia:chat:c-424e1f004651"
    assert C.decode("c-424e1f004651") is None  # bare chat ids could be prose
    for h in ("lean-0022263023cb", "m-00f5894b9736", "think-000600f034cb"):
        assert C.encode(C.decode(f"principia:part:{h}")) == f"principia:part:{h}"


def test_legacy_part_ids_and_route_prefix():
    for pid in ("prove-cycle-long-words", "step-3a", "tripling"):
        c = f"principia:part:{pid}"
        if "-" in pid:
            assert C.encode(C.decode(c)) == c
    assert C.decode("principia:part:Prove Cycle") is None
    assert C.encode(C.decode("principia:route:tripling")) == "principia:route:tripling"
    assert C.decode("principia:route:Bad Slug") is None
    assert C.OUR_ID.findall("see prove-cycle-long-words") == []  # running text still matches only hex ids


@pytest.mark.parametrize("pid", ["lean-f6f26490b647", "think-2b0996b55ddf", "explore-gcd-period", "step-ef3c6f2bb28b55"])
def test_part_ids_from_the_campaign_dataset(pid):
    """real part_id values of principia-math/collatz-campaign (hex of 12 or 14 digits, kebab names)"""
    assert C.encode(C.decode(f"principia:part:{pid}")) == f"principia:part:{pid}"


def test_campaign_lean_tree_forms():
    f = "principia:lean:Collatz/Community/Ledger/A1ExactFormulas.lean"
    assert C.encode(C.decode(f)) == f
    assert C.encode(C.decode("Collatz/Community/Ledger/A1ExactFormulas.lean")) == f  # bare path
    assert C.encode(C.decode("principia:file:Collatz/Community/Ledger/A1ExactFormulas.lean")) == f  # the old clash
    assert C.encode(C.decode("principia:file:work/lit/concepts.jsonl")) == "principia:file:work/lit/concepts.jsonl"
    d = "lean:collatz:CollatzConjecture.ActualBlockCertificates.denominator_pos"
    assert C.encode(C.decode(d)) == d
    for row in ("collatz-ledger-12", "collatz-community-CollatzConjecture.foo", "collatz-goal-X.y", "collatz-cert-ActualBlockCertificates"):
        assert C.encode(C.decode(f"campaign:{row}")) == f"campaign:{row}"
    assert C.decode("campaign:other-12") is None


def test_every_source_record_gets_a_cid():
    """31 Dec outside check: 67 exported records had no cid (corpus bib:/title:/hexagon:/hal:/web: keys, erd pages,
    Reservoir names with spaces), though links join on cid."""
    from principia.litsrc.base import cid_of

    cases = {
        ("corpus", "bib:cadogan-2000-towards-a-solution"): "principia:corpus:bib:cadogan-2000-towards-a-solution",
        ("corpus", "title:sevenalignedparityblocksinacollatzorbit"): "principia:corpus:title:sevenalignedparityblocksinacollatzorbit",
        ("corpus", "hal:"): "principia:corpus:hal:",
        ("corpus", "hexagon:2612.02864"): "hexagon:2612.02864",
        ("corpus", "W2972077893"): "openalex:W2972077893",
        ("corpus", "doi:10.1080/00029890.1985.11971528"): "doi:10.1080/00029890.1985.11971528",
        ("erd", "integer_sequences/E1134/claims/2016_09_28_lagarias"): "erd:integer_sequences/E1134/claims/2016_09_28_lagarias",
        ("erd", "library/number_theory/terras_1976_stopping_time_problem"): "erd:library/number_theory/terras_1976_stopping_time_problem",
        ("reservoir", "Seasawher/Lean Book"): "url:https://reservoir.lean-lang.org/@Seasawher/Lean%20Book",
        ("reservoir", "leanprover-community/mathlib4"): "gh:leanprover-community/mathlib4",
    }
    for (src, native), want in cases.items():
        got = cid_of(src, native)
        assert got == want, (src, native, got)
        assert C.encode(C.decode(got)) == got
