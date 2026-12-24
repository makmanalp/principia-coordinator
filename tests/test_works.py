"""principia/works.py: the offline works linker, guards, fuzzy tier, overrides and the ledger (backlog #291 steps 4-5)."""

from pathlib import Path

from principia import works as W

T0 = "2026-12-19"


def M(
    mid: str,
    title: str,
    year: int | None,
    au: list[str],
    ids: dict | None = None,
    src: str = "corpus",
    sub: str = "paper",
) -> W.Manif:
    return W.make_manif(mid, src, title, year, au, ids or {}, sub)


def groups(res: W.Result) -> set[frozenset[str]]:
    g: dict[str, set[str]] = {}
    for mid, root in res.cluster.items():
        g.setdefault(root, set()).add(mid)
    return {frozenset(v) for v in g.values()}


def same(res: W.Result, a: str, b: str) -> bool:
    return res.cluster[a] == res.cluster[b]


LONG = "A very long and specific title about the structure of Collatz predecessor trees"


def test_strong_doi_joins_and_version_stripped() -> None:
    a = M("a", LONG, 2021, ["X Y"], {"doi": ["10.20944/preprints202503.0929.v1"]})
    b = M(
        "b",
        "Something wholly different here",
        2022,
        ["Q R"],
        {"doi": ["10.20944/preprints202503.0929.v7"]},
    )
    res = W.link([a, b])
    assert same(res, "a", "b")
    assert res.edges[0].how.startswith("strong:doi:10.20944/preprints202503.0929")


def test_arxiv_doi_is_not_a_doi_key() -> None:
    assert W.strong({"doi": ["10.48550/arxiv.1909.03562"]}) == []


def test_guard_part_one_two() -> None:
    a = M(
        "a",
        "Predecessor counting in the Collatz tree, Part I",
        1995,
        ["Applegate", "Lagarias"],
    )
    b = M(
        "b",
        "Predecessor counting in the Collatz tree, Part II",
        1995,
        ["Applegate", "Lagarias"],
    )
    res = W.link([a, b])
    assert not same(res, "a", "b")
    assert W.title_sim(a.title, b.title) == 0.0


def test_guard_numbered_series_and_exponents() -> None:
    a = M("a", "Collatz sequences XII: orbits of record length", 2020, ["Lee"])
    b = M("b", "Collatz sequences IX: orbits of record length", 2020, ["Lee"])
    c = M(
        "c", "Verification of the Collatz conjecture up to 10^10", 2019, ["Roosendaal"]
    )
    d = M(
        "d", "Verification of the Collatz conjecture up to 10^11", 2019, ["Roosendaal"]
    )
    res = W.link([a, b, c, d])
    assert not same(res, "a", "b") and not same(res, "c", "d")


def test_guard_companion_code_and_data() -> None:
    paper = M("a", "On the 3n+p generalization of the Collatz problem", 2024, ["Z Zed"])
    comp = M(
        "b",
        "Code and data for: On the 3n+p generalization of the Collatz problem",
        2024,
        ["Z Zed"],
    )
    comp2 = M(
        "c",
        'Computational supplement to "On the 3n+p generalization of the Collatz problem"',
        2024,
        ["Z Zed"],
    )
    res = W.link([paper, comp, comp2])
    assert not same(res, "a", "b") and not same(res, "a", "c")
    assert {q.kind for q in res.queue} <= {"review"}
    assert W.guard(paper, comp).startswith("companion") and W.guard(
        paper, comp2
    ).startswith("companion")


def test_guard_two_publisher_dois_but_not_repository_dois() -> None:
    a = M("a", LONG, 2020, ["Smith J"], {"doi": ["10.4064/aa-1-2-3"]})
    b = M("b", LONG, 2020, ["Smith J"], {"doi": ["10.1090/s0000-1"]})
    res = W.link([a, b])
    assert not same(res, "a", "b")
    assert any("different publisher DOIs" in q.why for q in res.queue)
    c = M("c", LONG, 2020, ["Smith J"], {"doi": ["10.4064/aa-1-2-3"]})
    z = M("z", LONG, 2020, ["Smith J"], {"doi": ["10.5281/zenodo.123"]})
    assert same(
        W.link([c, z]), "c", "z"
    )  # a Zenodo deposit may differ from the publisher DOI
    j = M("j", LONG, 2020, ["Smith J"], {"doi": ["10.2307/2325000"]})
    assert same(W.link([c, j]), "c", "j")  # JSTOR is an alias registrant


def test_withheld_title_is_no_title() -> None:
    a = M("a", "(title withheld by zbMATH licence)", 2001, ["Ke"], {})
    b = M("b", "(title withheld by zbMATH licence)", 2001, ["Ke"], {})
    assert a.withheld and W.toks(a.title) == []
    assert not same(W.link([a, b]), "a", "b")
    # but a strong id still joins them, and the conflict check does not flag a withheld title
    c = M("c", "(title withheld by zbMATH licence)", 2001, ["Ke"], {"doi": ["10.1/x"]})
    d = M("d", LONG, 2001, ["Ke"], {"doi": ["10.1/x"]})
    res = W.link([c, d])
    assert same(res, "c", "d") and not res.queue


def test_reprint_ignores_year_gap_and_gets_role() -> None:
    a = M(
        "a",
        "The 3x+1 problem and its generalizations, a long survey of the field",
        1985,
        ["Lagarias"],
    )
    b = M(
        "b",
        "The 3x+1 problem and its generalizations, a long survey of the field (Reprint)",
        1997,
        ["Lagarias"],
    )
    res = W.link([a, b])
    assert same(res, "a", "b") and res.roles["b"] == "reprint"
    c = M(
        "c",
        "The 3x+1 problem and its generalizations, a long survey of the field",
        1997,
        ["Lagarias"],
    )
    assert not same(
        W.link([a, c]), "a", "c"
    )  # same title 12 years apart, no reprint mark: queue, not auto


def test_notices_stripped() -> None:
    m = M("a", "RETRACTED ARTICLE: " + LONG, 2020, ["X"])
    assert m.title == LONG and "retracted" in m.flags


def test_id_conflict_flagged_not_trusted() -> None:
    a = M(
        "a",
        "Applegate Lagarias predecessor trees part one analysis",
        1995,
        ["A"],
        {"doi": ["10.1/dup"]},
    )
    b = M(
        "b",
        "Entirely unrelated title about prime gaps in arithmetic progressions",
        1995,
        ["A"],
        {"doi": ["10.1/dup"]},
    )
    res = W.link([a, b])
    assert [q.kind for q in res.queue] == ["conflict"]


YOLCU_A = "An Automated Approach to the Collatz Conjecture and its Rewriting Systems"
YOLCU_B = "A Rewriting Systems Approach to Automated Proofs of the Collatz Conjecture"


def test_fuzzy_true_pair_yolcu_reworded() -> None:
    a = M(
        "arxiv:2105.14697",
        YOLCU_A,
        2021,
        ["Emre Yolcu", "Scott Aaronson", "Marijn Heule"],
        {"arxiv": ["2105.14697"]},
        src="live",
    )
    b = M(
        "corpus:Wjournal",
        YOLCU_B,
        2023,
        ["Emre Yolcu", "Scott Aaronson"],
        {"doi": ["10.1007/s10817-022-09658-8"]},
    )
    assert W.pair_score(a, b)[0] != "auto"  # not caught by the strict pass
    res = W.link([a, b])
    assert not same(res, a.mid, b.mid)  # fuzzy is queue only: never an automatic merge
    assert [q.kind for q in res.queue] == ["fuzzy"]
    assert not res.edges
    assert same(
        W.link([a, b], W.parse_overrides(f"same {a.mid} {b.mid}\n")), a.mid, b.mid
    )
    assert not W.link([a, b], fuzzy=False).queue


def test_fuzzy_false_pair_same_author_year_different_paper() -> None:
    a = M(
        "a", "Cycle lengths of the Collatz map modulo prime powers", 2020, ["Jane Roe"]
    )
    b = M(
        "b",
        "Density of stopping times for generalized Collatz maps",
        2020,
        ["Jane Roe"],
    )
    res = W.link([a, b])
    assert not same(res, "a", "b") and not res.queue
    c = M(
        "c", "Cycle lengths of the Collatz map modulo prime powers", 2020, ["Joe Roe"]
    )
    assert not W.fuzzy_pair(
        a,
        M(
            "d",
            "Cycle lengths of the Collatz map modulo prime powers",
            2025,
            ["Jane Roe"],
        ),
    )[0]  # year window
    assert W.fuzzy_pair(a, c)[0] is False or W.surnames(a.au) & W.surnames(c.au)


def test_fuzzy_never_over_a_guard() -> None:
    a = M(
        "a",
        "Collatz sequences of record length part one extended abstract form",
        2020,
        ["J Roe"],
    )
    b = M(
        "b",
        "Collatz sequences of record length part two extended abstract form",
        2020,
        ["J Roe"],
    )
    assert not same(W.link([a, b]), "a", "b")


def test_overrides_same_and_differ() -> None:
    a = M("a", "Totally one title about Collatz orbits and trees", 2001, ["A B"])
    b = M("b", "Quite another heading regarding parity vectors", 2005, ["C D"])
    ov = W.parse_overrides("same a b  because   # human 2026-12-19\n")
    assert same(W.link([a, b], ov), "a", "b")
    assert W.link([a, b], ov).edges[0].how == "override:same"
    # differ splits a strong-id cluster
    c = M("c", LONG, 2020, ["X"], {"doi": ["10.9/z"]})
    d = M("d", LONG, 2020, ["X"], {"doi": ["10.9/z"]})
    assert same(W.link([c, d]), "c", "d")
    assert not same(
        W.link([c, d], W.parse_overrides("differ c d wrong merge\n")), "c", "d"
    )
    # a differ also stops a fuzzy or scored merge, and drops the pair from the queue
    res = W.link([c, d], W.parse_overrides("differ c d\n"))
    assert not res.queue


def test_override_names_resolve_by_strong_id_and_role() -> None:
    a = M(
        "corpus:Wa",
        "One heading about Collatz orbits and trees",
        2001,
        ["A B"],
        {"doi": ["10.1/aa"]},
    )
    b = M("ccc:B2001", "Other heading on parity vectors in numbers", 2001, ["C D"])
    res = W.link(
        [a, b],
        W.parse_overrides("same doi:10.1/aa ccc:B2001\nrole ccc:B2001 reprint\n"),
    )
    assert same(res, a.mid, b.mid) and res.roles["ccc:B2001"] == "reprint"


def test_determinism_same_input_same_tsv(tmp_path: Path) -> None:
    ms = [
        M("a", LONG, 2020, ["X Y"], {"doi": ["10.1/a"]}),
        M("b", LONG + " (Reprint)", 2021, ["X Y"]),
        M(
            "c",
            "Another long paper title about stopping times of Collatz",
            2019,
            ["Z W"],
        ),
    ]
    p1, p2 = tmp_path / "1", tmp_path / "2"
    W.build(ms, p1, today=T0)
    W.build(list(reversed(ms)), p2, today=T0)
    for f in ("works.tsv", "works-queue.tsv", "works-redirects.tsv"):
        assert (p1 / f).read_text() == (p2 / f).read_text()


def test_ledger_ids_survive_rebuild_merge_redirect_and_split(tmp_path: Path) -> None:
    a = M(
        "a", "First long title about Collatz predecessor trees analysis", 2001, ["A B"]
    )
    b = M("b", "Second heading regarding parity vectors and residues", 2002, ["C D"])
    c = M(
        "c", "Third thing on stopping time distributions modulo powers", 2003, ["E F"]
    )
    W.build([a, b, c], tmp_path, today=T0)
    ids = {r.rid: r.work for r in W.read_ledger(tmp_path / "works.tsv")}
    assert len(set(ids.values())) == 3
    W.build([c, b, a], tmp_path, today="2027-01-01")  # rebuild: same ids, `at` kept
    rows = W.read_ledger(tmp_path / "works.tsv")
    assert {r.rid: r.work for r in rows} == ids and {r.at for r in rows} == {T0}
    # a new record only mints a new id
    d = M("d", "Fourth subject concerning two-adic extension of the map", 2004, ["G H"])
    W.build([a, b, c, d], tmp_path, today="2027-01-01")
    ids2 = {r.rid: r.work for r in W.read_ledger(tmp_path / "works.tsv")}
    assert all(ids2[k] == v for k, v in ids.items()) and ids2["d"] not in ids.values()
    # merge: one id survives, the other redirects
    (tmp_path / "works-overrides.txt").write_text("same a b\n")
    W.build([a, b, c, d], tmp_path, today="2027-01-01")
    ids3 = {r.rid: r.work for r in W.read_ledger(tmp_path / "works.tsv")}
    assert ids3["a"] == ids3["b"] and ids3["a"] in (ids["a"], ids["b"])
    gone = ({ids["a"], ids["b"]} - {ids3["a"]}).pop()
    red = W.read_redirects(tmp_path / "works-redirects.tsv")
    assert W.resolve(gone, red) == ids3["a"]
    # split again: both ids are back with their own members; no stale redirect hides a live id
    (tmp_path / "works-overrides.txt").write_text("same a b\ndiffer a b\n")
    W.build([a, b, c, d], tmp_path, today="2027-01-01")
    ids4 = {r.rid: r.work for r in W.read_ledger(tmp_path / "works.tsv")}
    assert ids4["a"] != ids4["b"] and ids4["c"] == ids["c"]
    red = W.read_redirects(tmp_path / "works-redirects.tsv")
    assert ids4["a"] not in red and ids4["b"] not in red


def test_how_chain_in_ledger(tmp_path: Path) -> None:
    a = M("a", LONG, 2020, ["X Y"], {"doi": ["10.1/a"]})
    b = M("b", LONG, 2020, ["X Y"], {"doi": ["10.1/a"]})
    c = M("c", LONG, 2021, ["X Y"], {"arxiv": ["2001.00001"]}, sub="preprint")
    _res, rows = W.build([a, b, c], tmp_path, today=T0)
    by = {r.rid: r for r in rows}
    assert (
        by["a"].how == "founder"
        and by["b"].how == "strong:doi:10.1/a"
        and by["c"].how.startswith("score:")
    )
    assert by["c"].role == "preprint"


def test_cli_merge_split_show_queue(tmp_path: Path, monkeypatch, capsys) -> None:
    a = M("a", LONG, 2020, ["X Y"], {"doi": ["10.1/a"]})
    b = M("b", LONG, 2020, ["X Y"], {"doi": ["10.1/a"]})
    monkeypatch.setattr(W, "lit_dir", lambda: tmp_path)
    W.build([a, b], tmp_path, today=T0)
    assert (
        W.main(["show", "doi:10.1/a"]) == 1
    )  # strong ids are not in the ledger; record ids are
    assert W.main(["why", "b"]) == 0
    out = capsys.readouterr().out
    assert "strong:doi:10.1/a" in out
    assert W.main(["split", "a", "b", "wrong"]) == 0
    assert "differ" in (tmp_path / "works-overrides.txt").read_text()
    assert W.main(["queue"]) == 0


def E8(mid: str, title: str) -> W.Manif:
    return M(
        mid, f"{title} \u2014 E8 Intelligence Research", 2026, ["Andrew Stewart Caldin"]
    )


# real titles of one author's machine-generated Zenodo series (judged "differ": separate reports, reworded titles)
E8_SERIES = [
    E8("e8a", "Unsolved: The Mysterious Collatz Conjecture in Number Theory"),
    E8("e8b", "Collatz Conjecture: Unsolved Simplicity in Number Theory"),
    E8(
        "e8c",
        "A Compilation of Unsolved and Solved Math Problems from Collatz to Millennium",
    ),
    E8(
        "e8d",
        "Collatz Conjecture Unresolved: No New Insights from Non-Technical Summaries",
    ),
]


def test_series_suffix_detected_and_vetoes_pair() -> None:
    ser = W.series_suffixes(E8_SERIES)
    assert ("caldin", "e8 intelligence research") in ser
    a, b = E8_SERIES[0], E8_SERIES[1]
    assert W.fuzzy_pair(a, b)[
        0
    ]  # without the series list the title overlap looks like a match
    ok, _, why = W.fuzzy_pair(a, b, ser)
    assert not ok and why == "series suffix"
    res = W.link(E8_SERIES)
    assert not any(q.kind == "fuzzy" for q in res.queue)
    assert len(groups(res)) == len(E8_SERIES)


def test_series_suffix_needs_three_records() -> None:
    assert not W.series_suffixes(E8_SERIES[:2])


def test_fuzzy_abstracts_differ_downgrades_to_review() -> None:
    t1 = "Mersenne Block Dynamics: A Framework for the Collatz Conjecture"
    t2 = "Mersenne Block Dynamics: A Deterministic Framework for the Collatz Conjecture"
    a = M("c25", t1, 2025, ["Campbell, Stephen"])  # paper 2025 vs monograph 2026
    b = M("c26", t2, 2026, ["Campbell, Stephen"])
    assert W.fuzzy_pair(a, b)[1] > 0.7  # title alone: a plain fuzzy pair
    a.abstract = (
        "We prove bounds on Mersenne blocks " * 12 + "alpha beta gamma delta epsilon"
    )
    b.abstract = (
        "A monograph developing deterministic orbit machinery spectral graphs invariants "
        * 6
    )
    assert (
        W.abstract_jaccard(a, b) is not None
        and W.abstract_jaccard(a, b) < W.ABSTRACT_DIFFER
    )
    ok, sc, why = W.fuzzy_pair(a, b)
    assert ok and "abstracts differ" in why and sc < 0.5
    res = W.link([a, b])
    assert not any(q.kind == "fuzzy" for q in res.queue) and not same(res, "c25", "c26")
    assert any("abstracts differ" in q.why for q in res.queue)
    # similar abstracts, or one side missing, keep the plain fuzzy row
    b.abstract = a.abstract
    assert any(q.kind == "fuzzy" for q in W.link([a, b]).queue)
    b.abstract = ""
    assert W.abstract_jaccard(a, b) is None


def test_cerda_explicit_vs_improved_bounds_not_merged() -> None:
    a = M(
        "z1",
        "Cotas explícitas para la longitud de los bloques de exponentes unitarios en los ciclos no triviales del problema 3x+1",
        2026,
        ["Cerdá Bennassar, Miguel"],
    )
    b = M(
        "z2",
        "Cotas efectivas mejoradas para la concentración de los bloques de exponentes unitarios en los ciclos no triviales del problema 3x+1",
        2026,
        ["Cerdá Bennassar, Miguel"],
    )
    assert not same(W.link([a, b]), "z1", "z2")


def test_verification_scripts_companion_is_not_the_paper() -> None:
    a = M(
        "v1",
        "Verification scripts for Fixed-time small-value counts for Collatz-type maps (V5)",
        2026,
        ["David H. Millner"],
    )
    b = M(
        "v2",
        "Fixed-time small-value counts for Collatz-type maps",
        2026,
        ["David Millner"],
    )
    assert W.guard(a, b).startswith("companion")
    assert not W.fuzzy_pair(a, b)[0]
    assert not same(W.link([a, b]), "v1", "v2")


def test_true_fuzzy_pairs_stay_queue_items() -> None:
    """Judged SAME, but the title evidence is weak: they wait in the queue for a `same` override."""
    wir = [
        M(
            "ccc:Wirsching1998a",
            "The Dynamical System Generated by the $3n + 1$ Function",
            1998,
            ["Günther J. Wirsching"],
            src="ccc",
        ),
        M(
            "corpus:W1024242765",
            "The dynamical system on the natural numbers generated by the 3n + 1 function",
            1996,
            ["Günther J. Wirsching"],
        ),
    ]
    kel = [
        M(
            "ccc:Keller1999",
            "Finite cycles of certain periodically linear functions",
            1999,
            ["Timothy P. Keller"],
            src="ccc",
        ),
        M(
            "corpus:W2982169368",
            "Finite Cycles of Certain Periodically Linear Permutations",
            1999,
            ["Timothy P. Keller"],
        ),
    ]
    for pair in (wir, kel):
        a, b = pair
        res = W.link(pair)
        assert not same(res, a.mid, b.mid)
        assert any(
            q.kind == "fuzzy" and {q.a, q.b} == {a.mid, b.mid} for q in res.queue
        )
        ov = W.parse_overrides(f"same {a.mid} {b.mid}  # judge\n")
        assert same(W.link(pair, ov), a.mid, b.mid)
        assert not W.link(pair, ov).queue


def test_ccc_card_without_doi_joins_corpus_record_by_score() -> None:
    """The ccc index has no DOI for these cards (the DOI sits on the OpenAlex side only), so strong ids cannot join
    them; the scored pass does (same title, author, year)."""
    pairs = [
        (
            M(
                "ccc:Mignosi1995",
                "On a Generalization of the $3x + 1$ Problem",
                1995,
                ["Filippo Mignosi"],
                src="ccc",
            ),
            M(
                "corpus:W2474394141",
                "Filippo Mignosi (1995) On a Generalization of the 3x + 1 Problem. Journal of Number Theory",
                1995,
                [],
                {"doi": ["10.1006/jnth.1995.1125"]},
            ),
        ),
        (
            M(
                "ccc:Venturini1997",
                "On a Generalization of the $3x + 1$ problem",
                1997,
                ["Giovanni Venturini"],
                src="ccc",
            ),
            M(
                "corpus:W2463169724",
                "G. Venturini (1997) On a Generalization of the 3x+ 1 Problem. Advances in Applied Mathematics",
                1997,
                [],
                {"doi": ["10.1006/aama.1996.0496"]},
            ),
        ),
    ]
    res = W.link([m for p in pairs for m in p])
    for a, b in pairs:
        assert same(res, a.mid, b.mid)
    assert not same(res, "ccc:Mignosi1995", "ccc:Venturini1997")
    assert {e.tier for e in res.edges} == {"score"}


def test_ccc_card_with_doi_joins_by_strong_id() -> None:
    a = M(
        "ccc:X2001",
        "A title wholly unlike the other one",
        2001,
        ["A Xu"],
        {"doi": ["10.1006/jnth.1995.1125"]},
        src="ccc",
    )
    b = M(
        "corpus:W1",
        "Quite another heading regarding parity vectors",
        1995,
        ["B Yu"],
        {"doi": ["10.1006/JNTH.1995.1125"]},
    )
    assert same(W.link([a, b]), a.mid, b.mid)


# ---- Farmhand duplicates (24 Dec): one paper as ccc card, corpus record and cited stubs
TERRAS = "A stopping time problem on the positive integers"


def common_title_filler(n: int = 70) -> list[W.Manif]:
    """Enough records sharing the Terras title's words that none of them is rare (document frequency > 60)."""
    return [
        M(
            f"f{i:03d}",
            f"Stopping time problem positive integers note {i}",
            2000,
            [f"Au{i} Fill"],
        )
        for i in range(n)
    ]


def test_terras_ccc_card_joins_corpus_and_doi_copy() -> None:
    ccc = M("ccc:Terras1976", TERRAS, 1976, ["Riho Terras"], src="ccc")
    cor = M(
        "corpus:W2151214850",
        f"Riho Terras (1976) {TERRAS}. Acta Arithmetica",
        1976,
        [],
        {"doi": ["10.4064/aa-30-3-241-252"]},
    )
    erd = M(
        "erd:terras",
        TERRAS,
        1976,
        ["R. Terras"],
        {"doi": ["10.4064/aa-30-3-241-252"]},
        src="erd",
    )
    res = W.link([ccc, cor, erd, *common_title_filler()])
    assert same(res, "ccc:Terras1976", "corpus:W2151214850") and same(
        res, "ccc:Terras1976", "erd:terras"
    )


def test_wild_and_wooley_three_records_one_work() -> None:
    """A short title, a ccc card (2006), an arXiv stub (2004) and a journal stub (2006): preprint vs journal is 2 years."""
    au = ["Jeffrey C. Lagarias"]
    ccc = M("ccc:Lagarias2006", "Wild and Wooley Numbers", 2006, au, src="ccc")
    arx = M(
        "missing:openalex:W4394671713",
        "Wild and Wooley Numbers",
        2004,
        au,
        {"arxiv": ["math/0411141"]},
        src="missing",
    )
    jnl = M(
        "missing:openalex:W2107593258", "Wild and Wooley Numbers", 2006, au,
        {"doi": ["10.1080/00029890.2006.11920285", "10.2307/27641862"]}, src="missing",
    )  # fmt: skip
    res = W.link([ccc, arx, jnl])
    assert len(groups(res)) == 1
    assert (
        res.roles["missing:openalex:W4394671713"] == "stub"
        and res.roles["ccc:Lagarias2006"] == "card"
    )


def test_same_title_different_authors_do_not_merge() -> None:
    a = M("a", "On the 3x+1 problem", 1989, ["G. Venturini"])
    b = M("b", "On the 3x+1 problem", 1989, ["S. Kuttler"])
    assert not same(W.link([a, b]), "a", "b")


def test_part_one_and_two_by_one_author_do_not_merge() -> None:
    a = M("a", 'On the "Qx+1" problem, Q odd', 1981, ["R. P. Steiner"], src="ccc")
    b = M(
        "b", 'On the "Qx+1" problem, Q odd II', 1981, ["R. P. Steiner"], src="missing"
    )
    assert not same(W.link([a, b]), "a", "b")


def test_card_matching_two_distinct_columns_joins_neither() -> None:
    """Gardner's monthly "Mathematical Games" columns: a ccc card cannot tell which one it is (no chaining through it)."""
    au = ["Martin Gardner"]
    card = M("ccc:Gardner1972", "Mathematical Games", 1972, au, src="ccc")
    jun = M(
        "s1",
        "Mathematical Games",
        1972,
        au,
        {"doi": ["10.1038/scientificamerican0672-114"]},
        src="missing",
    )
    aug = M(
        "s2",
        "Mathematical Games",
        1972,
        au,
        {"doi": ["10.1038/scientificamerican0872-106"]},
        src="missing",
    )
    res = W.link([card, jun, aug])
    assert len(groups(res)) == 3
    assert any("ambiguous" in q.why for q in res.queue)


def test_truncated_sici_doi_is_not_a_work_id() -> None:
    """Three 1983 hail papers share the DOI stem "10.1175/1520-0469(1983)040" (cut at its "<"): not one work."""
    d = {"doi": ["10.1175/1520-0469(1983)040"]}
    a = M(
        "a",
        "Hail growth in an Oklahoma multicell storm",
        1983,
        ["Ziegler"],
        d,
        src="missing",
    )
    b = M(
        "b",
        "The influence of storm flow structure on hail growth",
        1983,
        ["Nelson"],
        d,
        src="missing",
    )
    assert W.doi_work("10.1175/1520-0469(1983)040") is None
    assert not same(W.link([a, b]), "a", "b")


def test_title_extended_by_a_subtitle_is_still_compared() -> None:
    """Erdos-Graham 1979 has rarer subtitle words than the 1980 title it extends: the pair must still be a candidate."""
    au = ["Paul Erdos", "R. L. Graham"]
    t = "Old and new problems and results in combinatorial number theory"
    a = M(
        "ccc:EG1979",
        t + ": van der Waerden's theorem and related topics",
        1979,
        au,
        src="ccc",
    )
    b = M("ccc:EG1980", t, 1980, au, src="ccc")
    assert same(W.link([a, b]), "ccc:EG1979", "ccc:EG1980")


def test_paper_never_joins_a_repo_doc_by_title() -> None:
    a = M("a", LONG, 2024, ["X Y"])
    b = M("github:x/README.md", LONG, 2024, ["X Y"], src="github", sub="repo-doc")
    c = M("pa:page", LONG, 2024, ["X Y"], src="pa", sub="webpage")
    res = W.link([a, b, c])
    assert len(groups(res)) == 3


def test_core_card_heads_a_work_over_its_fringe_copy() -> None:
    """Baker 1966: the ccc card and the fringe copy are one work (same DOI); the core card heads it, so a Collatz query's
    top 10 shows no fringe record (eval row local:8590824ca1 broke when the fringe copy headed, 24 Dec)."""
    card = M("ccc:Baker1966", "Linear forms in the logarithms of algebraic numbers", 1966, ["A. Baker"], {"doi": ["10.1112/s0025579300003971"]}, src="ccc")
    fr = M("fringe:W2169851573", "Linear forms in the logarithms of algebraic numbers", 1966, ["Alan Baker"], {"doi": ["10.1112/s0025579300003971"]}, src="fringe")
    res = W.link([card, fr])
    assert same(res, "ccc:Baker1966", "fringe:W2169851573")
    rows, _ = W.assign(res, [], {}, T0)
    mem = W.Membership(rows)
    assert mem.rank("ccc:Baker1966") < mem.rank("fringe:W2169851573")
