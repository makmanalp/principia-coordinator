"""principia/flags.py: every PRINCIPIA_* variable is declared, read only there, parsed and validated."""
import ast
import json
import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

from principia import flags

ROOT = Path(__file__).resolve().parent.parent
NAME_RE = re.compile(r"PRINCIPIA_[A-Z0-9_]+")


def _files(exts):
    for top in ("principia", "tools"):
        for p in sorted((ROOT / top).rglob("*")):
            if p.suffix in exts and "__pycache__" not in p.parts:
                yield p
    yield ROOT / "principia.py"


def _is_environ_read(node):
    """os.environ.get('PRINCIPIA_X'), os.getenv('PRINCIPIA_X'), os.environ['PRINCIPIA_X'], env.get('PRINCIPIA_X')."""
    def lit(n):
        return isinstance(n, ast.Constant) and isinstance(n.value, str) and NAME_RE.fullmatch(n.value)
    if isinstance(node, ast.Call) and node.args and lit(node.args[0]):
        f = node.func
        if isinstance(f, ast.Attribute) and (f.attr == "getenv" or (f.attr in ("get", "pop", "setdefault")
                                                                    and "env" in ast.unparse(f.value).lower())):
            return True
    if isinstance(node, ast.Subscript) and lit(node.slice) and "environ" in ast.unparse(node.value):
        return True
    if isinstance(node, ast.Compare) and lit(node.left) and any("environ" in ast.unparse(c) for c in node.comparators):
        return True
    return False


@pytest.mark.parametrize("src,hit", [
    ('os.environ.get("PRINCIPIA_WORKER")', True), ('os.getenv("PRINCIPIA_WORKER")', True), ('os.environ["PRINCIPIA_WORKER"]', True),
    ('env.get("PRINCIPIA_WORKER")', True), ('"PRINCIPIA_WORKER" in os.environ', True),
    ('flags.get("PRINCIPIA_WORKER")', False), ('os.environ.get("HOME")', False)])
def test_guard_detects_reads(src, hit):
    """The guard itself: a regression case for each way a read can sneak back in."""
    assert any(_is_environ_read(n) for n in ast.walk(ast.parse(src))) is hit


def test_no_environment_read_outside_flags():
    """The guard: only principia/flags.py touches PRINCIPIA_* in os.environ / os.getenv / an env mapping."""
    bad = []
    for p in _files({".py"}):
        if p.name == "flags.py" and p.parent.name == "principia":
            continue
        tree = ast.parse(p.read_text(), str(p))
        for node in ast.walk(tree):
            if _is_environ_read(node):
                bad.append(f"{p.relative_to(ROOT)}:{node.lineno}")
            elif isinstance(node, ast.Call) and any(k.arg and NAME_RE.fullmatch(k.arg) for k in node.keywords) and \
                    ast.unparse(node.func) == "dict" and node.args and "environ" in ast.unparse(node.args[0]):
                bad.append(f"{p.relative_to(ROOT)}:{node.lineno} (dict(os.environ, PRINCIPIA_X=...))")
    assert not bad, "read PRINCIPIA_* through principia.flags.get / override / environ, not os.environ: " + ", ".join(bad)


def test_every_name_in_code_is_declared():
    """Any PRINCIPIA_* token in principia/, tools/ (code, comments, docstrings, shell) must be a declared flag."""
    undeclared = {}
    for p in _files({".py", ".sh"}):
        if p == ROOT / "principia" / "flags.py":  # its docstring uses PRINCIPIA_X as a placeholder
            continue
        for name in set(NAME_RE.findall(p.read_text())):
            if name not in flags.NAMES:
                undeclared.setdefault(name, []).append(str(p.relative_to(ROOT)))
    assert not undeclared, f"undeclared PRINCIPIA_* names (add to principia/flags.py FLAGS): {undeclared}"


def test_flags_get_calls_use_declared_names():
    bad = []
    for p in _files({".py"}):
        for node in ast.walk(ast.parse(p.read_text(), str(p))):
            if isinstance(node, ast.Call) and ast.unparse(node.func) in ("flags.get", "flags.override", "flags.source", "flags.is_set") \
                    and node.args and isinstance(node.args[0], ast.Constant) and node.args[0].value not in flags.NAMES:
                bad.append(f"{p.relative_to(ROOT)}:{node.lineno} {node.args[0].value!r}")
    assert not bad, bad


def test_declarations_are_complete():
    for f in flags.FLAGS:
        assert f.name.startswith("PRINCIPIA_") and f.help and f.owner_module and f.kind in ("config", "experiment"), f.name
        assert f.added == "unknown" or re.fullmatch(r"\d{4}-\d\d-\d\d", f.added), f.name
        if f.kind == "experiment":
            assert f.decision in ("winner", "undecided", "loser-kept"), f.name
            assert f.item.startswith("#") and f.retire_when and f.evidence, f"{f.name}: an experiment declares its item, retire_when and evidence"
            assert f.review_by is None or re.fullmatch(r"\d{4}-\d\d-\d\d", f.review_by), f.name
            if f.decision == "loser-kept":
                assert f.why_kept, f"{f.name}: a kept loser needs why_kept"
        if f.type == "choice":
            assert f.default in f.choices, f.name
        assert not (ROOT / f.owner_module).is_dir() and (ROOT / f.owner_module).exists(), f"{f.name}: owner {f.owner_module} missing"
    assert len(flags.NAMES) == len(flags.FLAGS), "duplicate flag name"


def test_defaults_and_env(monkeypatch):
    n = "PRINCIPIA_SYNC_MARGIN_GB"
    monkeypatch.delenv(n, raising=False)
    assert flags.get(n) == 1.0 and flags.source(n) == "default"
    monkeypatch.setenv(n, "0.1")
    assert flags.get(n) == 0.1 and flags.source(n) == "env"
    assert flags.get(n, env={n: "0"}) == 0.0  # an explicit env mapping wins


def test_unknown_flag_raises_keyerror_naming_it():
    with pytest.raises(KeyError, match="PRINCIPIA_NOPE"):
        flags.get("PRINCIPIA_NOPE")


@pytest.mark.parametrize("name,bad", [("PRINCIPIA_SYNC_MARGIN_GB", "lots"), ("PRINCIPIA_INDEX", "mean"),
                                      ("PRINCIPIA_NO_SNAPSHOT", "maybe"), ("PRINCIPIA_LIT_FUSION", "x")])
def test_bad_value_raises_valueerror_naming_flag_value_and_allowed(monkeypatch, name, bad):
    monkeypatch.setenv(name, bad)
    with pytest.raises(ValueError) as e:
        flags.get(name)
    assert name in str(e.value) and repr(bad) in str(e.value) and "allowed" in str(e.value)


def test_bool_choice_and_empty_parsing(monkeypatch):
    monkeypatch.setenv("PRINCIPIA_NO_SNAPSHOT", "")
    assert flags.get("PRINCIPIA_NO_SNAPSHOT") is False
    for v, want in (("1", True), ("yes", True), ("0", False), ("No", False), ("false", False)):
        monkeypatch.setenv("PRINCIPIA_NO_SNAPSHOT", v)
        assert flags.get("PRINCIPIA_NO_SNAPSHOT") is want
    monkeypatch.setenv("PRINCIPIA_CORPUS_AUTOBUILD", "0")
    assert flags.get("PRINCIPIA_CORPUS_AUTOBUILD") is False
    monkeypatch.delenv("PRINCIPIA_CORPUS_AUTOBUILD")
    assert flags.get("PRINCIPIA_CORPUS_AUTOBUILD") is True
    monkeypatch.setenv("PRINCIPIA_LIT_ENGINE", "OLD")
    assert flags.get("PRINCIPIA_LIT_ENGINE") == "old"  # case-folded choice
    f = flags.Flag("PRINCIPIA_X", "experiment", float, 0.7, "x", "principia/flags.py", empty=0.0)
    assert flags._parse(f, "") == 0.0 and flags._parse(f, "0.2") == 0.2  # `empty`: the value of a set-but-empty variable
    monkeypatch.setenv("PRINCIPIA_SEEN", "")
    assert flags.get("PRINCIPIA_SEEN") == ""  # str keeps an empty value: litsrc/seen.py reads it as "off"


def test_override_and_environ(monkeypatch):
    monkeypatch.delenv("PRINCIPIA_INDEX", raising=False)
    flags.override("PRINCIPIA_INDEX", "v2")
    assert os.environ["PRINCIPIA_INDEX"] == "v2"
    flags.override("PRINCIPIA_INDEX", None)
    assert "PRINCIPIA_INDEX" not in os.environ
    with pytest.raises(ValueError):
        flags.override("PRINCIPIA_LIT_FUSION", "bogus")
    env = flags.environ({"PRINCIPIA_JOB_LOG": "/x"}, base={"A": "1"})
    assert env == {"A": "1", "PRINCIPIA_JOB_LOG": "/x"}


def test_experiments_line(monkeypatch):
    for f in flags.FLAGS:
        monkeypatch.delenv(f.name, raising=False)
    assert flags.experiments_line() == ""
    monkeypatch.setenv("PRINCIPIA_PARTS_NUMPRIOR", "1")  # set, but equal to the default
    monkeypatch.setenv("PRINCIPIA_WORKER", "x")  # config flags are never listed
    assert flags.experiments_line() == ""
    monkeypatch.setenv("PRINCIPIA_PARTS_NUMPRIOR", "0")
    monkeypatch.setenv("PRINCIPIA_LIT_FUSION", "fit")
    assert flags.experiments_line() == "experiments active: PRINCIPIA_PARTS_NUMPRIOR=False, PRINCIPIA_LIT_FUSION=fit"


def test_stale(monkeypatch):
    names = {f.name for f, _ in flags.stale()}
    assert "PRINCIPIA_PARTS_NUMPRIOR" not in names  # undecided, but with evidence
    assert "PRINCIPIA_UNIFIED_TUNE" not in names  # winner with evidence
    from datetime import date
    late = {f.name for f, _ in flags.stale(today=date(2030, 1, 1))}
    assert "PRINCIPIA_UNIFIED_TUNE" not in late and "PRINCIPIA_INDEX" in late  # past review_by


def test_retired_flag_prints_one_line_and_is_ignored(monkeypatch, capsys):
    monkeypatch.setitem(flags.RETIRED, "PRINCIPIA_GONE", "pinned at 1 (docs/LIT-SEARCH.md)")
    monkeypatch.setenv("PRINCIPIA_GONE", "7")
    monkeypatch.setattr(flags, "_SAID", {})
    flags.announce()
    flags.announce()
    err = capsys.readouterr().err
    assert err.count("PRINCIPIA_GONE is retired and ignored") == 1 and "pinned at 1" in err
    assert flags.active_experiments() == {}


def _p(*args, env=None):
    e = dict(os.environ, **(env or {}))
    return subprocess.run([sys.executable, "-I", str(ROOT / "principia.py"), *args], capture_output=True, text=True, env=e, cwd=ROOT)


def test_cli_flags_json_and_stale():
    r = _p("flags", "--json", env={"PRINCIPIA_PARTS_NUMPRIOR": "0"})
    assert r.returncode == 0, r.stderr
    d = json.loads(r.stdout)
    by = {x["name"]: x for x in d["flags"]}
    assert set(by) == set(flags.NAMES)
    assert by["PRINCIPIA_PARTS_NUMPRIOR"]["value"] is False and by["PRINCIPIA_PARTS_NUMPRIOR"]["source"] == "env"
    assert by["PRINCIPIA_UNIFIED_TUNE"]["source"] == "default" and by["PRINCIPIA_UNIFIED_TUNE"]["decision"] == "winner"
    assert "PRINCIPIA_DF_MAX" not in by
    assert d["experiments_active"] == {"PRINCIPIA_PARTS_NUMPRIOR": False}
    r = _p("flags", "--stale")
    assert r.returncode == 0 and "no stale experiments" in r.stdout
    r = _p("flags")
    assert r.returncode == 0 and "PRINCIPIA_LIT_ENGINE" in r.stdout and "decision=loser-kept" in r.stdout


def test_lit_prints_experiments_active_line(tmp_path):
    """`./p lit sources` (offline, instant) prints the one stderr line when an experiment is off its default, and only then."""
    r = _p("lit", "sources", env={"PRINCIPIA_LIT_FUSION": "fit", "PRINCIPIA_NO_UPDATE_CHECK": "1"})
    assert "experiments active: PRINCIPIA_LIT_FUSION=fit" in r.stderr, r.stderr
    assert r.stderr.count("experiments active") == 1
    r = _p("lit", "sources", env={"PRINCIPIA_NO_UPDATE_CHECK": "1", "PRINCIPIA_LIT_FUSION": ""})
    assert "experiments active" not in r.stderr


def test_retired_df_max_is_a_constant_and_the_env_var_only_prints_a_line():
    """#351: PRINCIPIA_DF_MAX (0 = off, 0.1 ...) used to change claim searches; now it must be ignored, with one stderr line."""
    r = _p("lit", "sources", env={"PRINCIPIA_DF_MAX": "0.1", "PRINCIPIA_NO_UPDATE_CHECK": "1"})
    assert r.returncode == 0 and r.stderr.count("PRINCIPIA_DF_MAX is retired and ignored") == 1, r.stderr
    r = subprocess.run([sys.executable, "-I", "-c", "import sys; sys.path.insert(0, %r); from principia import unified; print(unified.DF_MAX)" % str(ROOT)],
                       capture_output=True, text=True, env=dict(os.environ, PRINCIPIA_DF_MAX="0"))
    assert r.stdout.strip() == "0.3", r.stdout + r.stderr


def test_retired_bm25f_env_var_prints_a_line_and_changes_nothing():
    """#351: PRINCIPIA_BM25F=variant=bm25f used to switch the scorer; now it is only reported as retired."""
    r = _p("lit", "sources", env={"PRINCIPIA_BM25F": "variant=bm25f", "PRINCIPIA_NO_UPDATE_CHECK": "1"})
    assert r.returncode == 0 and r.stderr.count("PRINCIPIA_BM25F is retired and ignored") == 1, r.stderr


def test_retired_parts_notes_env_var_prints_a_line():
    r = _p("lit", "sources", env={"PRINCIPIA_PARTS_NOTES": "1", "PRINCIPIA_NO_UPDATE_CHECK": "1"})
    assert r.returncode == 0 and r.stderr.count("PRINCIPIA_PARTS_NOTES is retired and ignored") == 1, r.stderr


def test_retired_parts_merge_env_var_prints_a_line_and_cov_is_the_only_merge(monkeypatch):
    r = _p("lit", "sources", env={"PRINCIPIA_PARTS_MERGE": "raw", "PRINCIPIA_NO_UPDATE_CHECK": "1"})
    assert r.returncode == 0 and r.stderr.count("PRINCIPIA_PARTS_MERGE is retired and ignored") == 1, r.stderr
    from principia import unified_parts as P
    monkeypatch.setenv("PRINCIPIA_PARTS_MERGE", "raw")  # no longer read: a population's scores are divided by its attainable score
    out = P.merge({"stmt": {1: 2.0}, "paper": {2: 8.0}}, 10, {"stmt": 2.0, "paper": 16.0})
    assert out == {1: 8.0, 2: 4.0}


def test_retired_parts_blend_env_var_prints_a_line_and_blend_stays_0_7():
    r = _p("lit", "sources", env={"PRINCIPIA_PARTS_BLEND": "0", "PRINCIPIA_NO_UPDATE_CHECK": "1"})
    assert r.returncode == 0 and r.stderr.count("PRINCIPIA_PARTS_BLEND is retired and ignored") == 1, r.stderr
    r = subprocess.run([sys.executable, "-I", "-c", "import sys; sys.path.insert(0, %r); from principia import unified_parts as P; print(P.BLEND)" % str(ROOT)],
                       capture_output=True, text=True, env=dict(os.environ, PRINCIPIA_PARTS_BLEND="0"))
    assert r.stdout.strip() == "0.7", r.stdout + r.stderr


def test_engine_fallback_says_so(monkeypatch, capsys):
    """unified.engine() falling back to the old path is announced on stderr (once), with the reason."""
    from principia import unified, unified_export
    monkeypatch.delenv("PRINCIPIA_LIT_ENGINE", raising=False)
    monkeypatch.setattr(unified_export, "ensure", lambda *a, **k: False)
    monkeypatch.setattr(unified, "_ENGINE_SAID", [False])
    assert unified.engine() == "old"
    err = capsys.readouterr().err
    assert err.count("old engine") == 1 and "unified index" in err
    unified.engine()
    assert "old engine" not in capsys.readouterr().err  # not repeated
    monkeypatch.setattr(unified, "_ENGINE_SAID", [False])
    monkeypatch.setenv("PRINCIPIA_LIT_ENGINE", "old")
    assert unified.engine() == "old"
    assert "old engine" not in capsys.readouterr().err  # asked for: no fallback notice
