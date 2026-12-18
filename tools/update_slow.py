#!/usr/bin/env python3
"""Regenerate tests/slow_tests.txt: every test that took over THRESHOLD seconds (default 1.0) in a serial run.

  .venv/bin/python tools/update_slow.py [--threshold 1.0] [--dry-run]

Runs `pytest -m "not network and not heavy" --durations=0` (setup+call+teardown summed per test, parametrized variants share the
worst one), keeps the ones over the threshold, and rewrites the file that tests/conftest.py reads to mark them `slow`.
Run it when the quick suite (`-m "not slow"`) feels slow. Tests that are slow on purpose (affine/jobs) stay in the list.
"""
import argparse
import collections
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LINE = re.compile(r"^\s*([\d.]+)s\s+(setup|call|teardown)\s+(\S+)")


def parse_durations(text):
    """pytest --durations output -> {'test_x.py::test_name': total seconds of its slowest variant (setup+call+teardown)}."""
    per = collections.defaultdict(float)  # full node id -> seconds
    for line in text.splitlines():
        m = LINE.match(line)
        if m:
            per[m.group(3)] += float(m.group(1))
    best = {}
    for nid, s in per.items():
        path, _, name = nid.partition("::")
        key = f"{os.path.basename(path)}::{name.split('[')[0]}"
        best[key] = max(best.get(key, 0.0), s)
    return best


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--threshold", type=float, default=1.0)
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--from-file", help="parse a saved `pytest --durations=0` output instead of running the suite")
    a = ap.parse_args(argv)
    if a.from_file:
        text = open(a.from_file).read()
    else:
        r = subprocess.run([sys.executable, "-m", "pytest", "-q", "-m", "not network and not heavy", "--durations=0", "-p", "no:cacheprovider"],
                           capture_output=True, text=True, cwd=ROOT)
        text = r.stdout
    slow = sorted(k for k, s in parse_durations(text).items() if s > a.threshold)
    if not slow:
        print("no durations found (did the run fail?)", file=sys.stderr)
        return 1
    print(f"{len(slow)} tests over {a.threshold:g} s")
    if not a.dry_run:
        with open(os.path.join(ROOT, "tests", "slow_tests.txt"), "w") as f:
            f.write("# tests over ~1 s, marked `slow` by tests/conftest.py. Regenerate: .venv/bin/python tools/update_slow.py\n")
            f.write("\n".join(slow) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
