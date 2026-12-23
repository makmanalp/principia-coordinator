"""Pandoro342: crossover X where the note's bound T/B reaches 1 and 2 (bisection), and a small eta scan.
Run: python3 -I thresh.py"""
from __future__ import annotations
import os, sys
from decimal import Decimal, getcontext
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bound  # noqa: E402
getcontext().prec = 30
S, K, n = 114208327604, 72057431991, 42
P = Decimal(K) / (3 * Decimal("5.5108e-12")); U = 1 + Decimal("1e-11"); A = Decimal("0.72135")
def ratio(X: Decimal, eta: Decimal, tau: Decimal) -> Decimal:
    B = bound.B_bound(K, n, eta, X, P, A)
    return bound.T_bound(S, K, n, eta, tau, X, P, U) / B if B > 0 else Decimal("Infinity")
def cross(target: int, eta: str, tau: str, lo: float, hi: float) -> Decimal:
    e, t = Decimal(eta), Decimal(tau); lo_, hi_ = Decimal(lo), Decimal(hi)
    for _ in range(14):
        mid = (lo_ + hi_) / 2
        if ratio(mid, e, t) < target: hi_ = mid
        else: lo_ = mid
    return hi_
for eta, tau in (("3.2", "0.15"), ("2.5", "0.15"), ("4", "0.15"), ("3.2", "0.25")):
    try:
        print(eta, tau, "T/B<1 from X =", f"{cross(1, eta, tau, 2.60e21, 2.80e21):.5e}",
              " T/B<2 from X =", f"{cross(2, eta, tau, 2.60e21, 2.80e21):.5e}", flush=True)
    except AssertionError as ex:
        print(eta, tau, "box fails", ex)
