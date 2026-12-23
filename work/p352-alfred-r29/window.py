"""Pandoro352: which window lengths n make (*) fail (i.e. give the contradiction), at the part-28 pair and
across K in [1e10,1e200] with worst-case K*Lambda, plus extreme S. (*) : K-2L-n <= (7/9)^k (D0 + (n+1)3^n)."""
from __future__ import annotations

from decimal import Decimal as Dm, getcontext

getcontext().prec = 400
LN2, LN3 = Dm(2).ln(), Dm(3).ln()


def d0_bound(K: Dm, lam: Dm) -> Dm:
    # D0 <= 2M(2^{1/K}-e^{-Lam}),  M(1-e^{-Lam}) <= (3K+1)/12  (exact form, no 0.70 rounding)
    M = (3 * K + 1) / 12 / (1 - (-lam).exp())
    return 2 * M * (Dm(2) ** (1 / K) - (-lam).exp())


def good_n(K: Dm, lam: Dm, sigma: Dm, L: int, D0: Dm | None = None, nmax: int = 120) -> tuple[list[int], int, Dm]:
    if D0 is None:
        D0 = d0_bound(K, lam)
    ok, best, bestr = [], 0, Dm(10) ** 9
    for n in range(1, nmax + 1):
        k = int(((n - 1) * (2 - sigma)).to_integral_value(rounding="ROUND_FLOOR"))
        rhs = (Dm(7) / 9) ** k * (D0 + (n + 1) * Dm(3) ** n)
        lhs = K - 2 * L - n
        if rhs < lhs:
            ok.append(n)
        r = rhs / lhs
        if r < bestr:
            best, bestr = n, r
    return ok, best, bestr


def ranges(xs: list[int]) -> str:
    if not xs:
        return "none"
    out, a = [], xs[0]
    for p, c in zip(xs, xs[1:] + [None]):
        if c != p + 1:
            out.append(f"{a}-{p}" if a != p else f"{a}")
            if c is not None:
                a = c
    return ",".join(out)


def main() -> None:
    K, S = 205632218873398596256, 325919355854421968365
    Kd, Sd = Dm(K), Dm(S)
    lam = Sd * LN2 - Kd * LN3
    sig = Sd / Kd
    D0 = d0_bound(Kd, lam)
    print("pair: K*Lam=%.6f  D0/K bound=%.4f (claimed <21)  log3(4Z)=%.3f" % (float(Kd * lam), float(D0 / Kd), float((4 * Kd / (3 * lam)).ln() / LN3)))
    ok, best, r = good_n(Kd, lam, sig, 90, D0=21 * Kd)
    print("  with D0=21K, L=90: n giving contradiction:", ranges(ok), " best n=%d ratio=%.4f" % (best, float(r)))
    n, k = 40, 16
    rhs = (Dm(7) / 9) ** k * (21 * Kd + (n + 1) * Dm(3) ** n)
    print("  n=40,k=16 RHS =", int(rhs), " LHS =", K - 220)
    ok, best, r = good_n(Kd, lam, sig, 90)
    print("  with exact D0 bound: ", ranges(ok), " best n=%d ratio=%.4f" % (best, float(r)))
    # across range: worst K*Lam per row (exact record minima from arith.out), sigma upper 1.586 for k
    worst = {10: Dm("0.1012"), 15: Dm("0.0603"), 20: Dm("0.01243"), 100: Dm("0.000284")}
    for e in [10, 12, 15, 18, 20, 30, 50, 75, 99, 100, 150, 167, 200]:
        kl = worst[10 if e < 15 else 15 if e < 20 else 20 if e < 100 else 100]
        Kd = Dm(10) ** e
        lam = kl / Kd
        ok, best, r = good_n(Kd, lam, Dm("1.586"), 900, nmax=200)
        # extreme S: Lam at the max allowed (1+ln K)/3
        lamx = (1 + Kd.ln()) / 3
        okx, bx, rx = good_n(Kd, lamx, Dm("1.586"), 900, nmax=200)
        print("K=1e%d worst KLam=%s: n ok %s (best %d, ratio %.3f) | max-S Lam=%.1f: n ok %s (best %d, %.3f)" % (
            e, kl, ranges(ok), best, float(r), float(lamx), ranges(okx), bx, float(rx)))


if __name__ == "__main__":
    main()
