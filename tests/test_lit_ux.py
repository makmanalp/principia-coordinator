"""lit UX bundle: shared fold, stacks links, coverage footer, local, sync, json schema."""
import json
import os

from principia import aac, lit, lit_cover, stacks, textfold

TEX = "\\section{Intro}\n\\label{section-intro}\n\\begin{theorem}\n\\label{theorem-pe}\nPro-\\'etale base change holds.\n\\end{theorem}\n"
TAGS = "0AAA,proetale-theorem-pe\n0AAB,proetale-section-intro\n"
LEAN = "namespace A\n\n@[stacks 0AAA]\ntheorem pro_etale_bc : True := trivial\nend A\n"


def _cards():
    tags = stacks.parse_tags(TAGS, ["proetale"])
    lean = stacks.extract_decls(LEAN, "StacksCore/A/B.lean")
    return stacks.build_cards(tags, {"proetale": stacks.parse_tex(TEX)}, lean)[0]


def test_fold_variants():
    for q in ("pro-etale", "pro-étale", "Pro\u2013Étale", "pro etale", "proetale", "PRO\u2010ETALE"):
        body = textfold.index_text("The pro-\u00e9tale topology and Proetale cohomology")
        assert all(textfold.has(t, body) for t in lit.terms_of(q)), q
    assert textfold.has("proetale", textfold.index_text("pro-etale")) and textfold.has("pro-etale", textfold.index_text("proetale"))
    assert not textfold.has("proetale", textfold.index_text("pro etalx"))


def test_cards_match_all_spellings():
    cards = _cards()
    for q in ("pro-etale", "pro-\u00e9tale", "pro etale", "proetale"):
        assert stacks.search_cards(cards, lit.terms_of(q), 1)[0]["tag"] == "0AAA", q
    a = [{"id": "aac:x", "kind": "statement", "name": "ProEtale-thing", "statement": "pro-\u00e9tale site", "tags": []}]
    assert aac.search_cards(a, ["pro-etale"], 1) and aac.search_cards(a, ["proetale"], 1)


def test_stacks_links_and_lines():
    cards = _cards()
    c = {c["tag"]: c for c in cards}["0AAA"]
    assert c["ln"] == 3 and c["lean"][0][4] == 4
    L = stacks.links(c, {"sp_sha": "abc", "ax_sha": "def"})
    assert L["tex"] == "https://github.com/stacks/stacks-project/blob/abc/proetale.tex#L3"
    assert L["tex_blame"].startswith("https://github.com/stacks/stacks-project/blame/abc/proetale.tex#L3")
    assert L["lean"][0]["blame"] == "https://github.com/AxiomMath/Stacks/blame/def/StacksCore/A/B.lean#L4"
    old = dict(c, lean=[["x", "A.B", "C", "theorem"]])  # card from before line numbers
    old.pop("ln")
    assert "#L" not in stacks.links(old)["tex"] and "#L" not in stacks.links(old)["lean"][0]["blob"]


def test_coverage_footer_and_json_shape(tmp_path, monkeypatch):
    monkeypatch.setattr(lit, "STACKS_CARDS", tmp_path / "none.jsonl")
    monkeypatch.setattr(lit, "AAC_CARDS", tmp_path / "none2.jsonl")
    res = lit_cover.records({"arxiv": 3, "stacks": 0}, [{"source": "zbmath", "code": "rate-limited", "text": "rate-limited"}])
    cov = lit_cover.coverage(lit, res, "all")
    assert [r["source"] for r in cov["scanned"]] == ["arxiv", "stacks"]
    ns = {r["source"]: r for r in cov["not_scanned"]}
    assert ns["zbmath"]["fix"] == "retry with --slow" and ns["aac"]["code"] == "not-synced" and "sync --only aac" in ns["aac"]["fix"]
    assert ns["mo"]["code"] == "not-in-set"
    lines = lit_cover.footer_lines(cov)
    assert lines[0] == "scanned: arxiv 3, stacks 0" and lines[1].startswith("not scanned:")
    assert len(lit_cover.footer_lines(cov, brief=True)) == 1
    assert "results" in cov and cov["results"][0]["source"] == "arxiv"


def test_stale_detected(tmp_path, monkeypatch):
    f = tmp_path / "aac.jsonl"
    f.write_text("{}\n")
    old = os.stat(f).st_mtime - 10 * 86400
    os.utime(f, (old, old))
    monkeypatch.setattr(lit, "AAC_CARDS", f)
    monkeypatch.setattr(lit, "_aac_dir", lambda: tmp_path / "nodir")
    # only aac is under test: the other local sources must not depend on this machine's own caches
    real = lit_cover.status
    monkeypatch.setattr(lit_cover, "status", lambda l, s, *a, **k: real(l, s, *a, **k) if s == "aac" else {"state": "ok", "age_days": 0, "ttl_days": 7})
    st = lit_cover.status(lit, "aac")
    assert st["state"] == "stale" and 9.5 < st["age_days"] < 10.5
    cov = lit_cover.coverage(lit, [], "single")
    assert [r["source"] for r in cov["stale"]] == ["aac"]
    assert any("stale: aac 10 d" in l for l in lit_cover.footer_lines(cov))


def test_json_single_source_and_local(monkeypatch, capsys, tmp_path):
    monkeypatch.setitem(lit.SOURCES, "arxiv", lambda q, n, o: [lit.hit("arxiv", "P", id="a1")])
    assert lit.main(["arxiv", "x", "--json", "--no-enrich"]) == 0
    d = json.loads(capsys.readouterr().out)
    assert d["source"] == "arxiv" and d["hits"][0]["id"] == "a1" and d["hits"][0]["links"] == {} and "year" in d["hits"][0]
    assert {"scanned", "not_scanned", "stale", "query"} <= set(d)
    monkeypatch.setattr(lit, "local_search", lambda *a, **k: [dict(lit.hit("LOCAL", "t", id="f:1"), corpus="library")])
    monkeypatch.setattr(lit, "AAC_CARDS", tmp_path / "none")
    assert lit.main(["local", "x", "--json"]) == 0
    d = json.loads(capsys.readouterr().out)
    assert d["scanned"][0] == {"source": "library", "hits": 1} and any(r["source"] == "aac" and r["code"] == "not-synced" for r in d["not_scanned"])


def test_local_includes_stacks_and_aac_offline(monkeypatch, capsys, tmp_path):
    cf = tmp_path / "s.jsonl"
    stacks.write_cards(_cards(), cf)
    monkeypatch.setattr(lit, "STACKS_CARDS", cf)
    monkeypatch.setattr(lit, "STACKS_META", tmp_path / "s.meta.json")
    monkeypatch.setattr(lit, "local_search", lambda *a, **k: [])
    assert lit.main(["local", "pro-etale", "--json"]) == 0
    d = json.loads(capsys.readouterr().out)
    assert "stacks" in d["sources"] and any(h["source"] == "stacks" for h in d["hits"])
    assert lit.OFFLINE[0] is False


def test_sync_only_skip_and_refuse(monkeypatch, capsys):
    calls = []
    monkeypatch.setattr(lit_cover, "_run_step", lambda lit_, s, say: (calls.append(s) or s != "aac", f"{s}: done"))
    assert lit.main(["sync", "--only", "aac,stacks", "--skip", "stacks", "--json"]) == 0
    d = json.loads(capsys.readouterr().out)
    assert calls == ["aac"] and d["not_scanned"][0]["source"] == "aac" and "free_gb_before" in d["sync"]
    assert lit.main(["sync", "--only", "nope"]) == 2
    monkeypatch.setattr(lit_cover, "FLOOR_GB", 10**9)
    calls.clear()
    assert lit.main(["sync", "--only", "aac"]) == 1 and calls == []
