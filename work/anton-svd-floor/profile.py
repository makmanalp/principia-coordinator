"""Singular-value decay profile sigma_i / sigma_1 (Pandoro251, 20 Dec 2026).

Usage: profile.py K   -> one JSON line per label (3x+1, 3x-1, random, shuffled) at L = 3X.
Benchmark: Beckermann-Townsend (arXiv 1609.09494): positive definite real Hankel has
sigma_j <= C rho^(-j / log n) sigma_1 (geometric decay); random labels stay flat.
"""

from __future__ import annotations

import json
import math
import sys

import numpy as np
from svd_floor import gram, labels, spectrum


def profile(a: np.ndarray, k: int) -> dict[str, float]:
    X, N = 1 << k, 1 << (k - 5)
    s = np.sqrt(spectrum(gram(a, X, N)))
    idx = [2, 3, 5, 10, 20, N // 16, N // 8, N // 4, N // 2, N]
    return {str(i): float(s[i - 1] / s[0]) for i in idx}


def main() -> None:
    k = int(sys.argv[1])
    rng = np.random.default_rng(7)
    a = labels("3x+1", k)["3X"]
    rows = {
        "3x+1": a,
        "3x-1": labels("3x-1", k)["3X"],
        "random": (rng.random(len(a)) < float(a.mean())).astype(np.int64),
        "shuffled": rng.permutation(a),
    }
    for name, b in rows.items():
        print(
            json.dumps(
                {"label": name, "k": k, "log2n": math.log2(1 << k), **profile(b, k)}
            )
        )


if __name__ == "__main__":
    main()
