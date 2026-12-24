"""Fetch a seeded uniform random sample of uncached current ledger files (for the census's second stratum).
Usage: python3 -I sample_fetch.py <n> <seed>   (uses ./p lean get, which is politely paced and cached)"""

from __future__ import annotations

import json
import os
import random
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]


def main() -> None:
    n, seed = int(sys.argv[1]), int(sys.argv[2])
    idx = json.loads((ROOT / "log/lean_cache/index.json").read_text())["files"]
    have = {f[:-5] for f in os.listdir(ROOT / "log/lean_cache/files")}
    pool = sorted(
        f["path"] for f in idx if f["sha"] not in have and f["path"].endswith(".lean")
    )
    pick = random.Random(seed).sample(pool, n)
    (Path(__file__).with_name("sample_paths.json")).write_text(
        json.dumps({"seed": seed, "pool": len(pool), "paths": pick})
    )
    for i in range(0, n, 10):
        subprocess.run(
            [str(ROOT / "p"), "lean", "get", *pick[i : i + 10]],
            cwd=ROOT,
            check=False,
            capture_output=True,
        )
        print(i + 10, flush=True)


if __name__ == "__main__":
    main()
