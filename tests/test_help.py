import subprocess
import sys
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
CMDS = ["init", "watch", "chatwatch", "wait", "note", "notes", "feed", "tracker", "lines", "backlog",
        "watchlist", "stale", "pj", "begin", "finish", "logrun", "cost", "pubsync", "pub", "parts", "parts watch",
        "parts show", "parts precheck", "lib add", "lit", "affine", "lean", "controls"]


def test_every_subcommand_help_prints_and_never_runs():
    for c in CMDS:
        r = subprocess.run([sys.executable, "-I", str(ROOT / "principia.py"), *c.split(), "--help"],
                           capture_output=True, text=True, timeout=10)
        assert r.returncode == 0, (c, r.stdout, r.stderr)
        out = r.stdout.strip()
        assert out and "UNKNOWN" not in out and "not found" not in out, (c, out[:200])
