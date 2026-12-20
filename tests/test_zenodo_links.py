"""principia/zenodo_links.py and its use in works.link: concept/version DOIs merge, translations only link (#401, #394)."""

from pathlib import Path

from principia import works as W
from principia import zenodo_links as Z


def rec(
    n: int,
    concept: int,
    title: str,
    date: str,
    au: str = "Leen, David",
    desc: str = "",
    rel: list | None = None,
) -> dict:
    return {
        "id": n,
        "doi": f"10.5281/zenodo.{n}",
        "conceptdoi": f"10.5281/zenodo.{concept}",
        "metadata": {
            "title": title,
            "publication_date": date,
            "creators": [{"name": au}],
            "description": desc,
            "related_identifiers": rel or [],
        },
    }


def M(mid: str, title: str, doi: str, au: str) -> W.Manif:
    return W.make_manif(mid, "corpus", title, 2026, [au], {"doi": [doi]}, "paper")


ES = "<p>Cotas efectivas: constantes 0,4978 y 0,6870, 58,4207, 73,3795 y 82,6255 (0,8198).</p>"
EN = "<p>Effective bounds: constants 0.4978 and 0.6870, 58.4207, 73.3795 and 82.6255 (0.8198).</p>"


def test_concept_and_version_doi_become_one_link_leen() -> None:
    r = rec(23268751, 23268750, "Exact rates in Collatz synchronization", "2026-10-09")
    got = Z.derive([r])
    assert got == [
        (
            "version",
            "10.5281/zenodo.23268750",
            "10.5281/zenodo.23268751",
            "zenodo conceptdoi",
        )
    ]
    r2 = rec(
        23268832, 23268831, "Tilted 3-adic Syracuse laws", "2026-10-09"
    )  # anton cites ...832, the library held ...831
    assert Z.derive([r2])[0][1:3] == (
        "10.5281/zenodo.23268831",
        "10.5281/zenodo.23268832",
    )


def test_known_filter_drops_links_whose_ends_are_not_in_the_corpus() -> None:
    r = rec(23268751, 23268750, "T", "2026-10-09")
    assert Z.derive([r], known={"10.5281/zenodo.23268751"}) == []


def test_link_merges_concept_and_version_records_and_respects_differ() -> None:
    a = M(
        "corpus:W1",
        "Exact rates in Collatz synchronization",
        "10.5281/zenodo.23268750",
        "Leen, David",
    )
    b = M(
        "corpus:W2",
        "Exact rates in Collatz synchronization",
        "10.5281/zenodo.23268751",
        "Leen, David",
    )
    z = [("version", "10.5281/zenodo.23268750", "10.5281/zenodo.23268751", "")]
    res = W.link([a, b], fuzzy=False, zlinks=z)
    assert res.cluster["corpus:W1"] == res.cluster["corpus:W2"]
    assert any(e.how == "zenodo:version" for e in res.edges)
    ov = W.parse_overrides("differ corpus:W1 corpus:W2\n")
    res = W.link([a, b], ov, fuzzy=False, zlinks=z)
    assert res.cluster["corpus:W1"] != res.cluster["corpus:W2"]


def test_explicit_identical_relation_merges_but_translation_relation_only_links() -> (
    None
):
    r = rec(
        5,
        4,
        "A",
        "2026-01-01",
        rel=[
            {"relation": "isIdenticalTo", "identifier": "10.5281/zenodo.7"},
            {"relation": "isTranslationOf", "identifier": "10.5281/zenodo.9"},
        ],
    )
    kinds = {(k, b) for k, a, b, _ in Z.derive([r])}
    assert ("identical", "10.5281/zenodo.7") in kinds and (
        "translation_of",
        "10.5281/zenodo.9",
    ) in kinds


def test_cerda_spanish_english_pair_is_a_translation_link_not_a_merge() -> None:
    es = rec(
        25413722,
        25413721,
        "Cotas efectivas para la concentración",
        "2026-12-19",
        "Cerdá Bennassar, Miguel",
        ES,
    )
    en = rec(
        25414143,
        25414142,
        "Effective bounds for the concentration",
        "2026-12-19",
        "Cerdá Bennassar, Miguel",
        EN,
    )
    got = Z.derive([es, en])
    assert [g[0] for g in got if g[0] == "translation_of"] == ["translation_of"]
    assert not [
        g
        for g in got
        if g[0] in Z.MERGE_KINDS
        and "25413722" in g[1] + g[2]
        and "25414143" in g[1] + g[2]
    ]
    a = M(
        "corpus:A",
        "Cotas efectivas para la concentración",
        "10.5281/zenodo.25413722",
        "Cerdá Bennassar, Miguel",
    )
    b = M(
        "corpus:B",
        "Effective bounds for the concentration",
        "10.5281/zenodo.25414143",
        "Cerdá Bennassar, Miguel",
    )
    res = W.link([a, b], fuzzy=False, zlinks=got)
    assert res.cluster["corpus:A"] != res.cluster["corpus:B"]
    assert [q.kind for q in res.queue] == ["translation"]


def test_heuristic_needs_same_day_same_authors_and_shared_numbers() -> None:
    es = rec(1, 10, "x", "2026-12-19", "Cerdá, M", ES)
    other_day = rec(2, 20, "y", "2026-12-20", "Cerdá, M", EN)
    other_au = rec(3, 30, "z", "2026-12-19", "Someone, Else", EN)
    no_nums = rec(
        4,
        40,
        "w",
        "2026-12-19",
        "Cerdá, M",
        "<p>Different paper about 3x+1 with 12 and 345.</p>",
    )
    for r in (other_day, other_au, no_nums):
        assert not [g for g in Z.derive([es, r]) if g[0] == "translation_of"]


def test_links_file_round_trip_and_works_build_reads_it(tmp_path: Path) -> None:
    links = [("version", "10.5281/zenodo.1", "10.5281/zenodo.2", "zenodo conceptdoi")]
    Z.write_links(tmp_path / "zenodo-links.tsv", links)
    assert Z.read_links(tmp_path / "zenodo-links.tsv") == links
    assert Z.read_links(tmp_path / "missing.tsv") == []


def test_fetch_all_batches_and_reads_both_fields() -> None:
    urls: list[str] = []

    def get(u: str) -> dict:
        urls.append(u)
        return {
            "hits": {
                "hits": [rec(1, 0, "t", "2026-01-01")] if "conceptrecid" in u else []
            }
        }

    got = Z.fetch_all([str(i) for i in range(30)], get=get, sleep=0)
    assert len(urls) == 4 and len(got) == 1


def test_same_series_in_one_language_is_not_a_translation() -> None:
    """594 false links on the first live run: one author's same-day English series shares numbers and words."""
    a = rec(1, 10, "x", "2026-12-19", "Cerdá, M", EN)
    b = rec(
        2,
        20,
        "y",
        "2026-12-19",
        "Cerdá, M",
        EN.replace("Effective bounds", "Effective estimates"),
    )
    assert not [g for g in Z.derive([a, b]) if g[0] == "translation_of"]
    assert Z.word_overlap(ES, EN) < 0.25 < Z.word_overlap(EN, EN)


def test_library_index_lists_each_concept_version_pair_once() -> None:
    """#401: leen2026-* and the oa-w... / zenodo-... stubs were separate rows for one Zenodo deposit."""
    root = Path(__file__).resolve().parent.parent
    rows = [
        x
        for x in (root / "work/library/INDEX.md")
        .read_text(encoding="utf-8")
        .splitlines()
        if x.startswith("| ")
    ]
    links = Z.read_links(root / "work/lit/zenodo-links.tsv")
    assert links, "work/lit/zenodo-links.tsv is empty: run ./p lit works zenodo --write"
    for kind, a, b, _ in links:
        if kind in Z.MERGE_KINDS:
            held = [
                r.split("|")[1].strip()
                for r in rows
                if a in r.lower() or b in r.lower()
            ]
            assert len(held) <= 1, (
                f"{a} / {b} listed twice in work/library/INDEX.md: {held}"
            )


def test_committed_links_cover_the_known_pairs() -> None:
    root = Path(__file__).resolve().parent.parent
    got = {(k, a, b) for k, a, b, _ in Z.read_links(root / "work/lit/zenodo-links.tsv")}
    assert ("version", "10.5281/zenodo.23268831", "10.5281/zenodo.23268832") in got
    assert (
        "translation_of",
        "10.5281/zenodo.25413722",
        "10.5281/zenodo.25414143",
    ) in got
