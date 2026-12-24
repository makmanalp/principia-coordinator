"""Explicit H0 for Rhin 1987, Proposition (8): |u0 + u1 log2 + u2 log3| >= H^-mu for H >= H0.

Pandoro449, 24 Dec 2026. Run: uv run --with mpmath python -I work/p449-rhin-h0/rhin_h0.py
Reconstruction and argument: REPORT.md in this folder. All bounds are upper bounds computed
with mpmath (50 digits) plus explicit safety margins; the max of F and the integrals K_i are
bounded by interval subdivision (branch and bound), not by sampling.
"""

from __future__ import annotations

import heapq
import sys
from collections.abc import Callable

from mpmath import mp, mpf, log, sqrt, exp, findroot

mp.dps = 50
MARGIN = mpf(10) ** -30  # additive safety margin on every log-constant

B: list[mpf] = [mpf(s) for s in ("0.704324", "0.552418", "0.447582", "0.109072", "0.038934", "0.054368")]
# Q_i(x) = c2 x^2 + c1 x + c0
QC: list[tuple[int, int, int]] = [(0, 1, -3), (0, 1, -2), (0, 1, -4), (0, 5, -12), (17, -102, 144), (19, -108, 144)]
LOG12_7 = 7 * log(mpf(12))


def qval(i: int, x: mpf) -> mpf:
    c2, c1, c0 = QC[i]
    return c2 * x * x + c1 * x + c0


def qabs_max(i: int, s: mpf, t: mpf) -> mpf:
    """Upper bound for |Q_i| on [s, t] (exact max of a linear/quadratic, times 1+1e-40)."""
    c2, c1, _ = QC[i]
    cands = [abs(qval(i, s)), abs(qval(i, t))]
    if c2 != 0:
        v = mpf(-c1) / (2 * c2)
        if s < v < t:
            cands.append(abs(qval(i, v)))
    return max(cands) * (1 + mpf(10) ** -40)


def logF(x: mpf) -> mpf:
    return sum(B[i] * log(abs(qval(i, x))) for i in range(6)) - log(x)


def logF_upper(s: mpf, t: mpf) -> mpf:
    us = [qabs_max(i, s, t) for i in range(6)]
    if min(us) == 0:
        return mpf("-inf")
    return sum(B[i] * log(us[i]) for i in range(6)) - log(s)


def max_logF(lo: int, hi: int, rtol: mpf = mpf(10) ** -13) -> tuple[mpf, mpf]:
    """Rigorous upper bound a+ for max log F on [lo, hi] by branch and bound; also a lower value."""
    best_low = mpf("-inf")
    heap: list[tuple[float, str, str]] = []
    n0 = 256
    for k in range(n0):
        s = lo + (hi - lo) * mpf(k) / n0
        t = lo + (hi - lo) * mpf(k + 1) / n0
        u = logF_upper(s, t)
        heapq.heappush(heap, (-float(u), str(s), str(t)))
    while True:
        _, ss, ts = heapq.heappop(heap)
        s, t = mpf(ss), mpf(ts)
        u = logF_upper(s, t)
        m = (s + t) / 2
        try:
            best_low = max(best_low, logF(m))
        except ValueError:
            pass
        if u <= best_low + rtol:
            return u + MARGIN, best_low
        for a, b in ((s, m), (m, t)):
            heapq.heappush(heap, (-float(logF_upper(a, b)), str(a), str(b)))


def K_integral(lo: int, hi: int, m: int = 26, pieces: int = 4096) -> mpf:
    """Upper bound for int_lo^hi prod max(|Q_i|^{m b_i}, |Q_i|^{m b_i - 1}) x^{-m-1} dx (Riemann upper sum)."""
    assert all(m * bi >= 1 for bi in B)
    tot = mpf(0)
    for k in range(pieces):
        s = lo + (hi - lo) * mpf(k) / pieces
        t = lo + (hi - lo) * mpf(k + 1) / pieces
        g = mpf(1)
        for i in range(6):
            u = qabs_max(i, s, t)
            e = m * B[i]
            g *= max(u**e, u ** (e - 1))
        tot += g / s ** (m + 1) * (t - s)
    return tot * (1 + mpf(10) ** -30)


def logG(r: mpf) -> mpf:
    """log of prod |Q_i(-r)|^{b_i} / r."""
    return sum(B[i] * log(abs(qval(i, -r))) for i in range(6)) - log(r)


def phi(r: mpf) -> mpf:
    """d log G / d log r + 1 = sum_i b_i psi_i(r), psi_i(r) = sum over roots rho of Q_i of r/(r+rho)."""
    tot = mpf(0)
    for i in range(6):
        c2, c1, c0 = QC[i]
        if c2 == 0:
            rho = mpf(-c0) / c1
            tot += B[i] * r / (r + rho)
        else:
            disc = sqrt(mpf(c1 * c1 - 4 * c2 * c0))
            for rho in ((-c1 + disc) / (2 * c2), (-c1 - disc) / (2 * c2)):
                tot += B[i] * r / (r + rho)
    return tot


def logE(r: mpf) -> mpf:
    return sum(log(abs(qval(i, -r))) for i in range(6))


# ---- explicit Chebyshev psi bound -------------------------------------------------------
# Buthe, Math. Comp. 87 (2018), (1.5): |psi(x) - x| <= 0.94 sqrt(x) for 11 < x <= 10^19.
# Broadbent-Kadiri-Lumley-Ng-Wilk, Math. Comp. 90 (2021), Cor. 15.1 with Table 8:
#   |psi(x) - x| <= 1.93378e-8 x for x >= 10^19.
X19 = mpf(10) ** 19
EPS19 = mpf("1.93378e-8")


def psi_upper(n: mpf) -> mpf:
    if n <= 11:
        raise ValueError("small n not used")
    if n <= X19:
        return n + mpf("0.94") * sqrt(n)
    return n * (1 + EPS19)


class Consts:
    def __init__(self, n0: int = 200) -> None:
        a23, low23 = max_logF(2, 3)
        a34, low34 = max_logF(3, 4)
        self.a_plus = max(a23, a34)
        self.a_low = max(low23, low34)
        self.K = max(K_integral(2, 3), K_integral(3, 4))
        s = findroot(lambda s: phi(exp(s)) - 1, log(mpf("2.81")))
        self.r0 = exp(s)
        self.b_plus = logG(self.r0) + MARGIN  # |c_n| <= 12^7 exp(b_plus n), valid for any r0
        self.n0 = n0
        R = findroot(lambda r: phi(r) - 1 - mpf(8) / n0, mpf(3))
        self.R = R
        self.logE_R = logE(R) + MARGIN
        self.logG_R = logG(R) + MARGIN
        self.n_min = max(27, n0 + 2)

    def log_ell(self, n: mpf) -> mpf:
        """log of an upper bound for max_i |L_{i,n}| = d_n |J_i|, n >= 26."""
        return psi_upper(n) + LOG12_7 + log(self.K) + (n - 26) * self.a_plus

    def log_Q(self, n: mpf) -> mpf:
        """log of an upper bound for |q_n| = d_n |c_n|."""
        return psi_upper(n) + LOG12_7 + self.b_plus * n

    def log_Rq(self, n: mpf) -> mpf:
        """log of an upper bound for |q_n| / |q_{n-1}| (n - 1 >= n0)."""
        return log(n) + log(2 * n - 1) + self.logE_R + self.logG_R

    def lam(self, N: mpf) -> mpf:
        """lambda_N: f2(N) >= 0 iff log H >= lambda_N."""
        return -(log(mpf(10)) + self.log_ell(N - 1) + self.log_Rq(N))

    def V(self, N: mpf) -> mpf:
        return (log(mpf(2)) + self.log_Q(N)) / self.lam(N)


def sup_V_cert(c: Consts, N0: mpf, N1: mpf, target: mpf) -> bool:
    """Certify sup_{N in [N0, N1]} V(N) <= target, using monotonicity of numerator and lambda in N within
    a psi regime; lambda* (the min of lambda over N' >= N) only differs from lambda for N within 10^12 of
    10^19, handled by using lam at the regime-B start as a floor."""
    lamB = c.lam(X19 + 1)
    stack: list[tuple[mpf, mpf]] = []
    # split at the regime boundary
    if N0 <= X19 < N1:
        stack += [(N0, X19), (X19 + 1, N1)]
    else:
        stack.append((N0, N1))
    count = 0
    while stack:
        a, b = stack.pop()
        lam_a = c.lam(a)
        if a <= X19:
            lam_a = min(lam_a, lamB)
        ub = (log(mpf(2)) + c.log_Q(b)) / lam_a
        count += 1
        if ub <= target:
            continue
        if b - a < 2:
            return False
        m = mp.floor((a + b) / 2)
        stack += [(a, m), (m + 1, b)]
        if count > 2_000_000:
            raise RuntimeError("too many cells")
    return True


def tail_ok(c: Consts, Nbig: mpf, target: mpf) -> bool:
    """For N >= Nbig (> 10^19): V(N) = (A + sigma N)/(rho N - C - log(N(2N-1))) with explicit constants.
    Check V(Nbig) <= target and dV/dN < 0 for all N >= Nbig (sign of the numerator of the derivative)."""
    sigma = 1 + EPS19 + c.b_plus
    rho = -(c.a_plus + 1 + EPS19)
    A = log(mpf(2)) + LOG12_7
    # lam(N) = rho (N-1) - [log10 + LOG12_7 + log K - 25 a_plus... ] - log Rq(N); write lam = rho N - C - log(N(2N-1))
    C = log(mpf(10)) + LOG12_7 + log(c.K) - 27 * c.a_plus + (1 + EPS19) * (-1) + c.logE_R + c.logG_R
    C = -(-C)  # keep sign explicit
    # check representation matches lam
    test = rho * Nbig - C - log(Nbig) - log(2 * Nbig - 1)
    assert abs(test - c.lam(Nbig)) < mpf(10) ** -20, (test, c.lam(Nbig))
    # d/dN [num/den] < 0  <=>  sigma*den - num*den' < 0, den' = rho - 1/N - 2/(2N-1) < rho
    # sufficient: sigma*den - num*(rho - 2/N) < 0 for N >= Nbig, i.e. -sigma*(C + log(N(2N-1))) - A*rho + 2*num/N < 0
    # 2*num/N = 2A/N + 2 sigma <= 2A/Nbig + 2 sigma; C + log(...) increasing in N. So check at Nbig:
    deriv_ok = -sigma * (C + log(Nbig) + log(2 * Nbig - 1)) - A * rho + 2 * A / Nbig + 2 * sigma < 0
    return bool(c.V(Nbig) <= target and deriv_ok and sigma / rho < target)


def find_N0(c: Consts, target: mpf, Nbig: mpf) -> mpf:
    """Smallest N0 (to within a factor 1.001, by float bisection then certification) with sup_{N>=N0} V <= target."""
    lo, hi = mpf(c.n_min), Nbig
    if not sup_V_cert(c, hi / 2, hi, target):
        raise RuntimeError("target not reached below Nbig")
    # bisection in log N on the certified predicate
    for _ in range(60):
        mid = mp.floor(sqrt(lo * hi))
        if hi / lo < mpf("1.001"):
            break
        if sup_V_cert(c, mid, Nbig, target):
            hi = mid
        else:
            lo = mid
    return hi


def main() -> None:
    c = Consts()
    out: Callable[[str], None] = lambda s: print(s, flush=True)  # noqa: E731
    sigma0 = 1 + c.b_plus
    rho0 = -(1 + c.a_plus)
    out(f"a+ (max log F on [2,4], upper)      = {mp.nstr(c.a_plus, 20)}   (lower value {mp.nstr(c.a_low, 20)})")
    out(f"b+ (log G(r0), r0 = {mp.nstr(c.r0, 15)}) = {mp.nstr(c.b_plus, 20)}")
    out(f"K  (n0=26 integral, max of [2,3],[3,4]) = {mp.nstr(c.K, 12)}")
    out(f"R(n0={c.n0}) = {mp.nstr(c.R, 12)}, log E(R) = {mp.nstr(c.logE_R, 12)}, log G(R) = {mp.nstr(c.logG_R, 12)}")
    out(f"asymptotic exponent sigma/rho = {mp.nstr(sigma0 / rho0, 15)}  (Rhin: 7.616)")
    Nbig = mpf(10) ** 30
    targets = [mpf(t) for t in sys.argv[1:]] or [mpf(t) for t in ("7.616", "7.62", "7.65", "7.7", "7.8", "8", "8.5", "9")]
    out("target_mu  N0  log10(H0)  [H >= H0 => |Lambda| >= H^-target]")
    for tgt in targets:
        if not tail_ok(c, Nbig, tgt):
            out(f"{tgt}: tail check failed")
            continue
        N0 = find_N0(c, tgt, Nbig)
        L0 = c.lam(N0)
        out(f"{mp.nstr(tgt, 6)}  {mp.nstr(N0, 8)}  {mp.nstr(L0 / log(mpf(10)), 10)}")


if __name__ == "__main__":
    main()
