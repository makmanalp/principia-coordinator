import json
import urllib.error

import pytest

from principia import leanfiles as L, paths

SRC = """import Mathlib
import Collatz.Foo

/-- doc of a -/
theorem a_thm (n : Nat) : n = n := by
  rfl

namespace Row314

/-- the graph -/
@[simp]
def compFiveGraph (n : Nat) : Nat :=
  n + 1

lemma helper : True := trivial  -- comment

/- block theorem fake : True -/
structure S where
  x : Nat

end Row314

instance : Inhabited Nat := ⟨0⟩
theorem _root_.Top.x : True := trivial
"""


class Fake:
    def __init__(self, files, texts):
        self.files, self.texts, self.calls = files, texts, []

    def __call__(self, url, headers=None):
        self.calls.append(url)
        if url.endswith("/files"):
            return json.dumps(self.files).encode(), {"ETag": "e1"}
        path = url.split("path=")[1].split("&")[0]
        return self.texts[path].encode(), {}


@pytest.fixture
def fake(tmp_path, monkeypatch):
    monkeypatch.setattr(paths, "LOG", tmp_path)
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(tmp_path / "data"))  # the lean cache is local data, found via the data root
    files = [{"path": "Collatz/Community/Ledger/Row314CompFiveGraph.lean", "sha": "s1", "size": 10, "sorries": 0, "updated_at": 1700000000000},
             {"path": "Collatz/Other/Row314Other.lean", "sha": "s2", "size": 5, "sorries": 2, "updated_at": "2026-01-01T00:00:00Z"},
             {"path": "Collatz/A/Dup.lean", "sha": "s3", "size": 1, "sorries": 0, "updated_at": 1},
             {"path": "Collatz/B/Dup.lean", "sha": "s4", "size": 1, "sorries": 0, "updated_at": 1}]
    f = Fake(files, {files[0]["path"]: SRC, files[1]["path"]: "theorem t : True := trivial\n"})
    monkeypatch.setattr(L, "_get", f)
    return f


def test_parse_decls():
    ds = L.parse(SRC)
    got = [(d["kind"], d["qname"]) for d in ds]
    assert got == [("theorem", "a_thm"), ("def", "Row314.compFiveGraph"), ("lemma", "Row314.helper"),
                   ("structure", "Row314.S"), ("instance", "(anonymous)"), ("theorem", "Top.x")]
    d = L.find_decl(ds, "compFiveGraph")
    assert d["body"][0].startswith("/-- the graph")
    assert "lemma helper" not in "\n".join(d["body"])
    assert ds[0]["line"] == 5


def test_index_cache_and_resolve(fake):
    files = L.load_index()
    L.load_index()
    assert len([c for c in fake.calls if c.endswith("/files")]) == 1  # fresh cache, no refetch
    L.load_index(refresh=True)
    assert len([c for c in fake.calls if c.endswith("/files")]) == 2
    assert L.resolve("Row314CompFiveGraph", files)["sha"] == "s1"
    with pytest.raises(SystemExit) as e:
        L.resolve("Dup", files)
    assert "ambiguous" in str(e.value)


def test_index_etag_304_and_offline(fake, monkeypatch):
    L.load_index()
    idx = L._index_path()
    d = json.loads(idx.read_text()); d["fetched"] = 0; idx.write_text(json.dumps(d))

    def nm(url, headers=None):
        assert headers["If-None-Match"] == "e1"
        raise urllib.error.HTTPError(url, 304, "Not Modified", {}, None)
    monkeypatch.setattr(L, "_get", nm)
    assert len(L.load_index()) == 4
    d["fetched"] = 0; idx.write_text(json.dumps(d))
    monkeypatch.setattr(L, "_get", lambda u, h=None: (_ for _ in ()).throw(urllib.error.URLError("down")))
    assert len(L.load_index()) == 4  # stale cache used


def test_get_cached_by_sha(fake, capsys):
    L.main(["get", "Row314CompFiveGraph"])
    p = capsys.readouterr().out.strip()
    assert p.endswith("s1.lean")
    L.main(["get", "Row314CompFiveGraph", "--print"])
    assert "theorem a_thm" in capsys.readouterr().out
    assert len([c for c in fake.calls if "file?path" in c]) == 1


def test_cli_decls_show_ls_grep(fake, capsys, tmp_path):
    L.main(["decls", "Row314CompFiveGraph", "--kind", "def,lemma"])
    out = capsys.readouterr().out
    assert "Row314.compFiveGraph" in out and "a_thm" not in out
    L.main(["show", "Row314CompFiveGraph", "Row314.helper"])
    assert "lemma helper" in capsys.readouterr().out
    L.main(["show", "Row314CompFiveGraph", "a_thm", "--max-lines", "1"])
    assert "more lines" in capsys.readouterr().out
    L.main(["ls", "Row314", "--sorries"])
    out = capsys.readouterr().out
    assert "Row314Other" in out and "CompFive" not in out
    L.main(["imports", "Row314CompFiveGraph"])
    assert capsys.readouterr().out.split() == ["import", "Mathlib", "import", "Collatz.Foo"]
    L.main(["grep", "compFive", "--files", "*Row314*", "--fetch"])
    out = capsys.readouterr().out
    assert "Row314CompFiveGraph.lean:12:" in out
    L.main(["get", "Row314Other", "--out", str(tmp_path / "o.lean")])
    assert (tmp_path / "o.lean").read_text().startswith("theorem t")


def test_grep_bad_regex_and_fixed(fake, capsys):
    # '(2^' crashed with a re.PatternError traceback (#270)
    with pytest.raises(SystemExit) as e:
        L.main(["grep", "(2^", "--files", "*Row314*", "--fetch"])
    assert "not a valid regex" in str(e.value) and "--fixed" in str(e.value)
    L.main(["grep", "compFive(", "--fixed", "--files", "*Row314*", "--fetch"])
    capsys.readouterr()  # literal match: no crash, whatever it finds


def test_show_follows_definition_into_defining_file(fake, capsys):
    # #403: `lean show <File> <decl>` said NOTFOUND when <decl> is defined in another cached file
    L.main(["get", "Row314CompFiveGraph"])
    L.main(["get", "Row314Other"])
    capsys.readouterr()
    L.main(["show", "Row314Other", "a_thm"])
    out = capsys.readouterr().out
    assert "defined in Collatz/Community/Ledger/Row314CompFiveGraph.lean" in out and "theorem a_thm" in out
    with pytest.raises(SystemExit, match="no declaration"):
        L.main(["show", "Row314Other", "nowhere_at_all"])


def _http_err(code):
    return urllib.error.HTTPError("http://x", code, "err", {}, None)  # type: ignore[arg-type]


def test_get_falls_back_to_ledger_root_on_500(fake, monkeypatch, capsys):
    """#449: the indexed path 500s (HLScopeScore), the Collatz/Ledger path works."""
    fake.files.append({"path": "Collatz/Community/Ledger/HLScopeScore.lean", "sha": "s9", "size": 1, "sorries": 0, "updated_at": 1})
    calls = []

    def g(url, headers=None):
        calls.append(url)
        if url.endswith("/files"):
            return json.dumps(fake.files).encode(), {}
        if "path=Collatz/Ledger/HLScopeScore.lean" in url:
            return b"theorem t : True := trivial\n", {}
        raise _http_err(500)

    monkeypatch.setattr(L, "_get", g)
    L.main(["get", "HLScopeScore", "--print"])
    cap = capsys.readouterr()
    assert "theorem t" in cap.out
    assert "Collatz/Ledger/HLScopeScore.lean instead" in cap.err
    assert sum("file?path" in c for c in calls) == 2


def test_get_all_candidates_fail_names_paths(fake, monkeypatch):
    fake.files.append({"path": "Collatz/Community/Ledger/HLScopeLagScore.lean", "sha": "s8", "size": 1, "sorries": 0, "updated_at": 1})

    def g(url, headers=None):
        if url.endswith("/files"):
            return json.dumps(fake.files).encode(), {}
        raise _http_err(500)

    monkeypatch.setattr(L, "_get", g)
    with pytest.raises(SystemExit) as e:
        L.main(["get", "HLScopeLagScore"])
    msg = str(e.value)
    assert "Collatz/Community/Ledger/HLScopeLagScore.lean (HTTP 500)" in msg
    assert "Collatz/Ledger/HLScopeLagScore.lean (HTTP 500)" in msg
