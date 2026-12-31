"""`principia controls` map/reduce and resource guards (the 14 Dec incident: one `run all` at 2.55 GB RSS).

Golden results (tests/data/controls_golden.jsonl) were produced by the single-process harness before the
map/reduce rewrite, on the cases of controls_golden_cases.json; every chunking must reproduce them exactly."""
import json
import os  # noqa: F401
import pathlib
import subprocess
import sys

import pytest

from principia import guard, jobs, paths
from principia.controls import adapters as A, cli, mapred, registry as R

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = ROOT / "tests" / "data"
CASES = {c["name"]: c for c in json.loads((DATA / "controls_golden_cases.json").read_text())}
GOLD = {}
for _l in (DATA / "controls_golden.jsonl").read_text().splitlines():
    _d = json.loads(_l)
    GOLD[(_d["case"], _d["result"]["control"])] = _d["result"]


@pytest.fixture(autouse=True)
def _cwd(monkeypatch):
    monkeypatch.chdir(ROOT)          # case inputs are repo-relative
    yield
    for c in R.CONTROLS.values():
        c._world = None


def _small_chunk(kind):
    return {"identity": 1, "chain": 7, "pair": 37, "density": 1500}[kind]


@pytest.mark.parametrize("name", sorted(CASES))
@pytest.mark.parametrize("chunked", [False, True])
def test_chunked_reduce_equals_single_run(name, chunked):
    case = CASES[name]
    cand = A.load(case["input"], case["kind"], case.get("meta"))
    for c in [c for c in R.CONTROLS.values() if (name, c.id) in GOLD]:   # worlds added later have no gold
        r = A.run(c, case["kind"], cand, chunk=_small_chunk(case["kind"]) if chunked else None, **case["kw"])
        assert json.loads(json.dumps(r)) == GOLD[(name, c.id)], (name, c.id)
        c._world = None


@pytest.mark.parametrize("name,ids,chunk", [("chain-s1", "collatz,w5,plant5", 23),
                                            ("dens-reach-ge", "5x+1,w-1", 3000),
                                            ("pair-a6", "w5,matthews", 100),
                                            ("id-forest3", "collatz,w13", 2)])
def test_subprocess_map_reduce_equals_single_run(name, ids, chunk, tmp_path, capsys):
    case = CASES[name]
    kw = case["kw"]
    argv = ["run", ids, "--kind", case["kind"], "--input", case["input"], "--chunk", str(chunk), "--jobs", "2",
            "--out", str(tmp_path), "--json"]
    for k in ("samples", "depth", "mode", "label"):
        if k in kw:
            argv += ["--" + k, str(kw[k])]
    assert cli.main(argv) == 0
    cap = capsys.readouterr()
    got = [json.loads(l) for l in cap.out.splitlines()]
    assert [r["control"] for r in got] == ids.split(",")
    assert all(r == GOLD[(name, r["control"])] for r in got)
    assert "peak RSS per cell" in cap.err
    lines = mapred.read_lines(tmp_path / (ids.split(",")[0] + ".jsonl"))
    assert len(lines) >= 2 and lines[-1]["done"] and all(ln["rss_mb"] > 0 for ln in lines)
    assert cli.main(["reduce", str(tmp_path), "--json"]) == 0           # reduce from disk: same verdicts
    again = {json.loads(l)["control"]: json.loads(l) for l in capsys.readouterr().out.splitlines()}
    assert all(again[r["control"]] == r for r in got)


def test_reduce_refuses_incomplete_or_gappy_cells():
    case = CASES["chain-s1"]
    cand = A.load(case["input"], "chain")
    ctl = R.get("w5")
    a = A.map_cell(ctl, "chain", cand, 0, 10, {}, samples=30)
    b = A.map_cell(ctl, "chain", cand, 10, 100, A.prior_of([a]), samples=30)
    assert A.reduce_cell([b, a]) == A.run(ctl, "chain", cand, samples=30)   # any order
    with pytest.raises(ValueError, match="incomplete"):
        A.reduce_cell([a])
    b2 = A.map_cell(ctl, "chain", cand, 11, 100, A.prior_of([a]), samples=30)
    with pytest.raises(ValueError, match="gap"):
        A.reduce_cell([a, b2])


def test_world_cache_is_bounded():
    w = R.get("5x+1").world
    w.cache_max = 1000
    for n in range(1, 200):
        w.cycle_of(n)
        assert len(w._cache) <= 1000 + w.max_steps
    assert len(w._cache) < 1000 + 5000


# ---------------------------------------------------------------- guards

LEAK = ("import sys; sys.path.insert(0, sys.argv[1]); from principia import guard\n"
        "w = guard.Watch(max_mb=50, min_gb=0, every=4, label='leaky dummy'); hog = []\n"
        "try:\n"
        "    for i in range(2000):\n"
        "        hog.append(bytearray(1 << 20)); w()\n"
        "except guard.MemoryCap as e:\n"
        "    print(e); sys.exit(3)\n"
        "print('never aborted'); sys.exit(0)\n")


def test_rss_watchdog_aborts_a_leaky_dummy():
    r = subprocess.run([sys.executable, "-I", "-c", LEAK, str(ROOT)], capture_output=True, text=True, timeout=60)
    assert r.returncode == 3, r.stdout + r.stderr
    assert "leaky dummy: memory cap exceeded (RSS" in r.stdout and "--max-mem-mb 50" in r.stdout


def test_map_process_aborts_cleanly_under_a_tiny_cap(tmp_path):
    """5x+1 orbits run to 2^256: the (bounded) cycle cache alone passes 50 MB within a few hundred starts."""
    inp = tmp_path / "d.json"
    inp.write_text('{"quantity": "fail", "bound": "<=", "f": "x", "xmin": 16384}')
    r = subprocess.run([sys.executable, "-I", str(ROOT / "principia.py"), "controls", "run", "5x+1", "--kind",
                        "density", "--input", str(inp), "--samples", "1", "--max-mem-mb", "50",
                        "--out", str(tmp_path / "o")], capture_output=True, text=True, timeout=120, cwd=str(ROOT))
    assert r.returncode == 3, r.stdout + r.stderr
    assert "5x+1 chunk at 0" in r.stderr and guard.MEMORY_CAP in r.stderr


@pytest.fixture
def low_disk(monkeypatch):
    du = type("DU", (), {"total": 500 << 30, "used": 499 << 30, "free": 1 << 30})()
    monkeypatch.delenv("PRINCIPIA_TEST_FREE_GB", raising=False)
    monkeypatch.setattr(guard.shutil, "disk_usage", lambda p: du)


def test_disk_guard_refuses(low_disk, tmp_path, capsys):
    with pytest.raises(guard.DiskLow, match="1.00 GB free"):
        guard.check_disk(str(tmp_path), 2)
    guard.check_disk(str(tmp_path), 0.5)
    case = CASES["chain-s1"]
    assert cli.main(["run", "collatz", "--kind", "chain", "--input", case["input"], "--in-process",
                     "--min-free-gb", "2"]) == 3
    assert cli.main(["run", "collatz", "--kind", "chain", "--input", case["input"], "--out", str(tmp_path),
                     "--min-free-gb", "2"]) == 3
    assert "refusing to start" in capsys.readouterr().err
    w = guard.Watch(max_mb=0, min_gb=2, every=1)
    with pytest.raises(guard.DiskLow, match="aborted mid-run"):
        w()


def test_jobs_run_refuses_below_min_free(low_disk, tmp_path, monkeypatch):
    monkeypatch.setattr(paths, "LOG", tmp_path / "log")
    (tmp_path / "log").mkdir()
    with pytest.raises(SystemExit, match="refusing to start"):
        jobs.run("big", ["sleep", "1"], owner="t", cwd=str(tmp_path), min_gb=2)
    assert jobs.load("big") is None
    with pytest.raises(SystemExit, match="refusing to start"):
        jobs.main(["run", "big2", "--owner", "t", "--min-free-gb", "2", "--", "sleep", "1"])


def test_run_all_refuses_large_input_without_chunk(tmp_path, capsys):
    from principia.controls import cli
    inp = tmp_path / "big.json"
    inp.write_text('{"quantity": "fail", "bound": "<=", "f": "x", "xmin": 1024, "step": 1}')
    argv = ["run", "all", "--kind", "density", "--input", str(inp), "--samples", "30", "--in-process"]
    assert cli.main(argv) == 2
    err = capsys.readouterr().err
    assert "refusing" in err and "--chunk" in err


def test_small_input_not_refused_and_mem_gb_flag_sets_cap(tmp_path):
    from principia.controls import cli
    from principia import guard
    ns = cli.argparse.Namespace(chunk=None, cmd="run", controls="all", kind="density", input="x", meta=None, samples=None)
    inp = tmp_path / "s.json"
    inp.write_text('{"quantity": "fail", "bound": "<=", "f": "x", "xmin": 16, "step": 1}')
    ns.input = str(inp)
    cli._refuse_large([0] * 6, ns)          # 12 samples from 16: tiny, no exception
    assert guard.mem_mb_from_gb(0) == 0 and guard.mem_mb_from_gb(1.5) == 1500


def test_mem_gb_flag_tiny_cap_is_reported(tmp_path):
    inp = tmp_path / "d.json"
    inp.write_text('{"quantity": "fail", "bound": "<=", "f": "x", "xmin": 16384}')
    r = subprocess.run([sys.executable, "-I", str(ROOT / "principia.py"), "controls", "run", "5x+1", "--kind",
                        "density", "--input", str(inp), "--samples", "1", "--mem-gb", "0.05",
                        "--out", str(tmp_path / "o")], capture_output=True, text=True, timeout=120, cwd=str(ROOT))
    assert r.returncode == 3, r.stdout + r.stderr
    assert guard.MEMORY_CAP in r.stderr


def test_rlimit_memory_error_says_memory_cap(monkeypatch, capsys):
    """Linux: RLIMIT_AS raises a bare MemoryError; its message shares the RSS poll's prefix (Coda's 3.13 run)."""
    monkeypatch.setattr(cli, "_run_all", lambda *a, **k: (_ for _ in ()).throw(MemoryError()))
    inp = CASES["chain-s1"]["input"]
    assert cli.main(["run", "all", "--kind", "chain", "--input", inp, "--in-process", "--max-mem-mb", "64"]) == 3
    err = capsys.readouterr().err
    assert guard.MEMORY_CAP in err and "RLIMIT_AS 64 MB" in err
    assert guard.rlimit_message(0).startswith(guard.MEMORY_CAP + " (RLIMIT_AS)")
