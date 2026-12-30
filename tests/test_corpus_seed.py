"""./p corpus seed (principia/corpus_seed.py, #298): id parsing, resolve fallbacks, edges, idempotency, staged install. No network."""
import json
from pathlib import Path
import os

import pytest

from principia import corpus_refresh as cr  # noqa: F401
from principia import corpus_seed as cs


class FakeOA:
    KEY = None
    SEL = "id"

    @staticmethod
    def short(w):
        return dict(oa=w["id"].split("/")[-1], title=w["title"], year=w["year"], doi=w["doi"], arxiv=w.get("arxiv", ""), authors=["A B"],
                    venue="", type="preprint", cited=3, pdf="", oa_url="", is_oa=True, abstract=w.get("abstract", ""), refs=w.get("refs", []))


def rec(key, **kw):
    return {**dict(key=key, citation=f"A (2026) Title {key}", year=2026, ids={}, hop=4, abstract="x", access="abstract-only:no-oa-link",
                   statements=[]), **kw}


@pytest.fixture
def root(tmp_path):
    c = tmp_path / "work" / "corpus"
    c.mkdir(parents=True)
    (c / "snow.json").write_text(json.dumps({"nodes": {"W1": {"hop": 0, "doi": "10.1111/old", "arxiv": "2001.00001"}, "W7": {"hop": 1}},
                                             "edges": [["W7", "W1", "cites"]], "done": []}))
    (c / "INDEX.jsonl").write_text(json.dumps(rec("W1", ids={"doi": "10.1111/old", "arxiv": "2001.00001"})) + "\n" + json.dumps(rec("W7")) + "\n")
    (c / "graph.tsv").write_text("from\tto\trelation\n")
    (c / "added.tsv").write_text("")
    (c / "papers.tsv").write_text("old\n")
    (c / "fresh_state.json").write_text("{}")
    return tmp_path


def fake_get(urls, calls=None):
    def get(u):
        if calls is not None:
            calls.append(u)
        for frag, body in urls.items():
            if frag in u:
                return (body if isinstance(body, bytes) else json.dumps(body).encode()), ""
        return b"", "HTTP Error 404"
    return get


def oa_work(doi, wid="W99", refs=("W1", "Wnope"), abstract="We study Collatz."):
    return {"results": [dict(id="https://openalex.org/" + wid, title="Seeded paper", year=2021, doi="https://doi.org/" + doi,
                             abstract=abstract, refs=list(refs))]}


def fake_run(fail=None, calls=None):
    def run(cmd, cwd, timeout=0):
        name = os.path.basename(cmd[2]) if str(cmd[2]).endswith(".py") else cmd[0]
        if calls is not None:
            calls.append(name)
        if name == fail:
            return 3, "boom"
        cor = os.path.join(str(cwd), "work", "corpus")
        if name == "build_index.py":
            st = json.loads(Path(cor, "snow.json").read_text())
            with open(os.path.join(cor, "INDEX.jsonl"), "w") as f:
                for k in st["nodes"]:
                    f.write(json.dumps(rec(k, ids={"doi": st["nodes"][k].get("doi", "")} if st["nodes"][k].get("doi") else {})) + "\n")
            Path(cor, "graph.tsv").write_text("from\tto\trelation\n" + "".join(f"{a}\t{b}\tcites\n" for a, b, _ in st["edges"]))
        if name == "build_public.py":
            Path(cor, "papers.tsv").write_text("new\n")
            return 0, "papers.tsv written"
        if name == "new_digest.py":
            Path(cor, "NEW.md").write_text("digest\n")
        return 0, ""
    return run


@pytest.mark.parametrize("raw,want", [
    ("2105.14697", ("arxiv", "2105.14697")), ("arXiv:2105.14697v3", ("arxiv", "2105.14697")),
    ("https://arxiv.org/abs/2105.14697v2", ("arxiv", "2105.14697")), ("math/0309001", ("arxiv", "math/0309001")),
    ("10.48550/arXiv.2105.14697", ("arxiv", "2105.14697")),
    ("10.5281/zenodo.17000000", ("zenodo", "17000000")), ("https://zenodo.org/records/17000000", ("zenodo", "17000000")),
    ("zenodo:17000000", ("zenodo", "17000000")), ("17000000", ("zenodo", "17000000")),
    ("https://doi.org/10.1007/S00222-020-01", ("doi", "10.1007/s00222-020-01")), ("doi:10.1090/proc/1.", ("doi", "10.1090/proc/1")),
])
def test_classify(raw, want):
    assert cs.classify(raw) == want


def test_classify_rejects_junk():
    with pytest.raises(ValueError):
        cs.classify("collatz paper")


def test_resolve_openalex_then_fallbacks():
    oa = FakeOA
    n, src = cs.resolve(oa, fake_get({"api.openalex.org": oa_work("10.48550/arxiv.2105.14697")}), "arxiv", "2105.14697")
    assert src == "openalex" and n["oa"] == "W99" and n["arxiv"] == "2105.14697" and n["hop"] == 4
    atom = (b'<feed xmlns="http://www.w3.org/2005/Atom"><entry><title>An  Automated\n Approach</title><published>2021-05-31T00:00:00Z</published>'
            b'<summary>Rewriting  systems.</summary><author><name>X Y</name></author></entry></feed>')
    n, src = cs.resolve(oa, fake_get({"export.arxiv.org": atom}), "arxiv", "2105.14697")
    assert src == "arxiv" and n["oa"] == "ax:2105.14697" and n["title"] == "An Automated Approach" and n["year"] == 2021
    zen = {"doi": "10.5281/zenodo.5", "metadata": {"title": "Z", "publication_date": "2026-01-02", "creators": [{"name": "Q"}], "description": "<p>d</p>"}}
    n, src = cs.resolve(oa, fake_get({"zenodo.org/api/records/5": zen}), "zenodo", "5")
    assert src == "zenodo" and n["oa"] == "doi:10.5281/zenodo.5" and n["abstract"] == "d"
    cr_ = {"message": {"title": ["T"], "issued": {"date-parts": [[2010]]}, "author": [{"given": "A", "family": "B"}], "abstract": "<jats:p>abs</jats:p>"}}
    n, src = cs.resolve(oa, fake_get({"api.crossref.org": cr_}), "doi", "10.1111/x")
    assert src == "crossref" and n["year"] == 2010 and n["authors"] == ["A B"] and n["abstract"] == "abs"
    assert cs.resolve(oa, fake_get({}), "doi", "10.1111/x")[0] is None


def test_openalex_node_without_abstract_gets_it_from_arxiv():
    atom = (b'<feed xmlns="http://www.w3.org/2005/Atom"><entry><title>T</title><published>2021-05-31T00:00:00Z</published>'
            b'<summary>From arXiv.</summary></entry></feed>')
    get = fake_get({"api.openalex.org": oa_work("10.48550/arxiv.2105.14697", abstract=""), "export.arxiv.org": atom})
    n, _ = cs.resolve(FakeOA, get, "arxiv", "2105.14697")
    assert n["abstract"] == "From arXiv." and n["oa"] == "W99"


def test_seed_adds_record_edges_triage_and_is_idempotent(root, tmp_path, capsys):
    urls = {"filter=doi": oa_work("10.48550/arxiv.2105.14697"),
            "filter=cites": {"results": [{"id": "https://openalex.org/W7"}, {"id": "https://openalex.org/W555"}]}}
    calls = []
    s = cs.seed(root, ["2105.14697"], today="2026-12-18", run=fake_run(calls=calls), get=fake_get(urls), free_gb=lambda: 50,
                tmp_base=str(tmp_path), oa=FakeOA)
    assert s["seeded"] == ["2105.14697"] and not s["failed"]
    snow = json.loads((root / "work/corpus/snow.json").read_text())
    assert snow["nodes"]["W99"]["hop"] == 4 and snow["nodes"]["W99"]["arxiv"] == "2105.14697"
    edges = {tuple(e) for e in snow["edges"]}
    assert ("W99", "W1", "cites") in edges and ("W7", "W99", "cites") in edges   # refs and cited-by, known ends only
    assert not any("Wnope" in e or "W555" in e for e in edges)
    assert json.loads((root / "work/corpus/triage.json").read_text()) == {"W99": {"state": "untriaged", "first_seen": "2026-12-18"}}
    assert "W99" in (root / "work/corpus/INDEX.jsonl").read_text() and (root / "work/corpus/papers.tsv").read_text() == "new\n"
    assert "2105.14697\t2026-12-18" in (root / "work/corpus/added.tsv").read_text()
    assert calls.index("fetch.py") < calls.index("build_index.py") < calls.index("build_public.py")
    assert not list(tmp_path.glob("corpus-seed-*"))
    # second run: same ids in other spellings change nothing and hit no network
    before = {p.name: p.read_bytes() for p in (root / "work/corpus").iterdir()}
    net = []
    s = cs.seed(root, ["arXiv:2105.14697v3", "10.48550/arxiv.2105.14697", "W99"][:2], today="2026-12-19", run=fake_run(), get=fake_get({}, net),
                free_gb=lambda: 50, tmp_base=str(tmp_path), oa=FakeOA)
    assert len(s["present"]) == 2 and not s["seeded"] and net == []
    assert {p.name: p.read_bytes() for p in (root / "work/corpus").iterdir()} == before
    assert "already there" in capsys.readouterr().out


def test_present_by_old_snow_node_and_by_resolved_ids(root, tmp_path):
    s = cs.seed(root, ["10.1111/OLD", "2001.00001"], run=fake_run(), get=fake_get({}), free_gb=lambda: 50, tmp_base=str(tmp_path), oa=FakeOA)
    assert len(s["present"]) == 2
    # an id whose resolved OpenAlex work is already indexed under another spelling
    get = fake_get({"filter=doi": oa_work("10.9999/other", wid="W1")})
    s = cs.seed(root, ["10.9999/other"], run=fake_run(), get=get, free_gb=lambda: 50, tmp_base=str(tmp_path), oa=FakeOA)
    assert s["present"] == ["10.9999/other"] and not s["seeded"]


@pytest.mark.parametrize("fail", ["build_index.py", "build_public.py"])
def test_failed_step_leaves_real_files_unchanged(root, tmp_path, fail):
    before = {p.name: p.read_bytes() for p in (root / "work/corpus").iterdir()}
    s = cs.seed(root, ["2105.14697"], run=fake_run(fail=fail), get=fake_get({"filter=doi": oa_work("10.48550/arxiv.2105.14697")}),
                free_gb=lambda: 50, tmp_base=str(tmp_path), oa=FakeOA)
    assert s["seeded"] == [] and s["failed"]
    assert {p.name: p.read_bytes() for p in (root / "work/corpus").iterdir()} == before
    assert not list(tmp_path.glob("corpus-seed-*"))


def test_unresolved_dry_run_and_disk_guard_write_nothing(root, tmp_path):
    before = {p.name: p.read_bytes() for p in (root / "work/corpus").iterdir()}
    s = cs.seed(root, ["2105.14697", "not an id"], run=fake_run(), get=fake_get({}), free_gb=lambda: 50, tmp_base=str(tmp_path), oa=FakeOA)
    assert s["unresolved"] == ["2105.14697", "not an id"] and not s["seeded"]
    s = cs.seed(root, ["2105.14697"], dry_run=True, run=fake_run(), get=fake_get({"filter=doi": oa_work("10.48550/arxiv.2105.14697")}),
                free_gb=lambda: 50, tmp_base=str(tmp_path), oa=FakeOA)
    assert s["would_seed"] == ["W99"] and not s["seeded"]
    assert cs.seed(root, ["2105.14697"], run=fake_run(), get=fake_get({}), free_gb=lambda: 0.1, oa=FakeOA)["refused"] == "disk"
    assert {p.name: p.read_bytes() for p in (root / "work/corpus").iterdir()} == before
    assert not (root / "log").exists()


def test_cli_dispatch_and_generic_ua():
    assert cs.UA == "collatz-corpus-script/1.0" and "@" not in cs.UA


# ---- Hexagon ids (hexagon:<id>, hexagonmath.org/<id>), backlog #593
HEX_WORK = {"identifier": "2612.05621", "title": "A Hexagon  Collatz paper", "abstract": "We study 3x+1.", "publishedAt": "2026-12-20T10:00:00Z",
            "authors": [{"name": "Ada Q"}], "authorshipMode": "ai", "humanUnderstanding": "none", "comments": "Lean: 10.5281/zenodo.123456"}


def hex_get(calls=None):
    return fake_get({"hexagonmath.org/api/v1/works/2612.05621": {"work": HEX_WORK}}, calls)


@pytest.mark.parametrize("raw", ["hexagon:2612.05621", "Hexagon: 2612.05621v2", "https://hexagonmath.org/2612.05621", "https://www.hexagonmath.org/2612.05621/"])
def test_classify_hexagon(raw):
    assert cs.classify(raw) == ("hexagon", "2612.05621")


def test_classify_error_names_hexagon():
    with pytest.raises(ValueError, match="Hexagon"):
        cs.classify("not an id")


def test_resolve_hexagon_gives_nightly_record_shape():
    n, src = cs.resolve(FakeOA, hex_get(), "hexagon", "2612.05621")
    assert src == "hexagon" and n["oa"] == "hexagon:2612.05621" and n["hop"] == 4 and n["unreviewed"]
    assert n["title"] == "A Hexagon Collatz paper" and n["authors"] == ["Ada Q"] and n["url"] == "https://hexagonmath.org/2612.05621"
    assert n["links"] == ["10.5281/zenodo.123456"] and "authorship=ai" in n["provenance"] and n["year"] == 2026


def test_resolve_hexagon_falls_back_to_collatz_listing():
    get = fake_get({"works?q=collatz": {"works": [HEX_WORK], "page": {}}})
    n, _ = cs.resolve(FakeOA, get, "hexagon", "2612.05621")
    assert n["oa"] == "hexagon:2612.05621"


def test_seed_hexagon_mixed_with_arxiv_and_unresolved(root, tmp_path, capsys):
    urls = {"hexagonmath.org/api/v1/works/2612.05621": {"work": HEX_WORK}, "filter=doi": oa_work("10.48550/arxiv.2105.14697")}
    s = cs.seed(root, ["hexagon:2612.05621", "2105.14697", "hexagon:9999.00000"], run=fake_run(), get=fake_get(urls), free_gb=lambda: 50,
                tmp_base=str(tmp_path), oa=FakeOA)
    assert s["seeded"] == ["hexagon:2612.05621", "2105.14697"] and s["unresolved"] == ["hexagon:9999.00000"] and not s["failed"]
    snow = json.loads((root / "work/corpus/snow.json").read_text())
    assert snow["nodes"]["hexagon:2612.05621"]["unreviewed"] and "W99" in snow["nodes"]
    assert "unresolved: hexagon:9999.00000" in capsys.readouterr().out
    # idempotent: seeding it again is a no-op with no network
    net = []
    s = cs.seed(root, ["https://hexagonmath.org/2612.05621"], run=fake_run(), get=fake_get({}, net), free_gb=lambda: 50, tmp_base=str(tmp_path), oa=FakeOA)
    assert s["present"] == ["https://hexagonmath.org/2612.05621"] and not s["seeded"] and net == []


def test_hexagon_dry_run_writes_nothing(root, tmp_path):
    before = {p.name: p.read_bytes() for p in (root / "work/corpus").iterdir()}
    s = cs.seed(root, ["hexagon:2612.05621"], dry_run=True, get=hex_get(), free_gb=lambda: 50, tmp_base=str(tmp_path), oa=FakeOA)
    assert s["would_seed"] == ["hexagon:2612.05621"] and not s["unresolved"]
    assert {p.name: p.read_bytes() for p in (root / "work/corpus").iterdir()} == before


def test_zenodo_version_doi_finds_the_record_held_under_its_concept_doi(root, tmp_path, capsys):
    """#594: Allikvere's record is held as zenodo.21728792 (concept), its page shows 21728793 (version): seeding either is a no-op."""
    c = root / "work" / "corpus"
    (c / "INDEX.jsonl").write_text(
        json.dumps(rec("W7172098832", ids={"doi": "10.5281/zenodo.21728792"})) + "\n"
    )
    (root / "work" / "lit").mkdir(parents=True)
    (root / "work" / "lit" / "id-aliases.tsv").write_text("# scheme\tvalue\tcorpus key\ndoi\t10.5281/zenodo.21728793\tW7172098832\n")
    snow = json.loads((c / "snow.json").read_text())
    snow["nodes"]["W7172098832"] = {"hop": 4, "doi": "10.5281/zenodo.21728792"}
    (c / "snow.json").write_text(json.dumps(snow))
    # 1. the version DOI is known only through the alias table: found before any network call
    calls: list[str] = []
    s = cs.seed(root, ["10.5281/zenodo.21728793"], run=fake_run(), get=fake_get({}, calls), free_gb=lambda: 50, oa=FakeOA)
    assert s["present"] == ["10.5281/zenodo.21728793"] and not calls and "id_aliases" in capsys.readouterr().out
    # 2. no alias row: Zenodo's own record names the concept DOI, which is what we hold
    (root / "work" / "lit" / "id-aliases.tsv").write_text("# scheme\tvalue\tcorpus key\n")
    from principia import id_aliases
    id_aliases._CACHE.clear()
    zen = {"doi": "10.5281/zenodo.21728793", "conceptdoi": "10.5281/zenodo.21728792",
           "metadata": {"title": "Z", "publication_date": "2026-12-01", "creators": [{"name": "Q"}], "description": "d"}}
    get = fake_get({"api.openalex.org": oa_work("10.5281/zenodo.21728793", wid="W555"), "zenodo.org/api/records/21728793": zen})
    s = cs.seed(root, ["zenodo.21728793"], run=fake_run(), get=get, free_gb=lambda: 50, oa=FakeOA)
    assert s["present"] == ["zenodo.21728793"] and not s["seeded"]
    assert "W7172098832" in capsys.readouterr().out


def test_lookup_uses_arxiv_aliases_too():
    assert cs.lookup({}, "arxiv", "2101.00001", aliases={("arxiv", "2101.00001"): ["W5"]}) == ("W5", "id_aliases")
    assert cs.lookup({}, "arxiv", "2101.00002", aliases={("arxiv", "2101.00001"): ["W5"]}) is None
