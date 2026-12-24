"""Rigorous (decimal, correctly rounded ln/exp, outward margins) piecewise enclosures of
I_1 = int_35^40 F dx and I_2 = int_40^42 F dx, F = exp(P f(z))/(1225-z), z=(x-35)^2."""
import decimal as dm
from decimal import Decimal as D
dm.getcontext().prec = 50
EPS = D("1e-40")
w1, w2, w3 = D(507) / 1024, D(512) / 1024, D(517) / 1024

def f(z: D) -> D:
    return w1 * abs(z - 49).ln() + w2 * abs(z - 25).ln() + w3 * z.ln() - (1225 - z).ln()
def fp(z: D) -> D:
    return w1 / (z - 49) + w2 / (z - 25) + w3 / z + 1 / (1225 - z)

def logsumexp(xs):
    m = max(xs)
    return m + sum((x - m).exp() for x in xs).ln()

def enclose(P: int, xa: D, xb: D, n: int):
    """returns (log lower, log upper) of int_xa^xb F dx, with z monotone in x on the cell."""
    los, his = [], []
    h = (xb - xa) / n
    for i in range(n):
        a, b = xa + i * h, xa + (i + 1) * h
        za, zb = (a - 35) ** 2, (b - 35) ** 2
        zl, zr = min(za, zb), max(za, zb)
        edge_l = zl in (D(0), D(25), D(49)); edge_r = zr in (D(0), D(25), D(49))
        fl = None if edge_l else f(zl); fr = None if edge_r else f(zr)
        # upper bound of f on [zl,zr] by concavity
        if edge_l: fmax = fr  # f increasing away from the singular left end?  check sign
        elif edge_r: fmax = fl
        else:
            gl, gr = fp(zl), fp(zr)
            if gl <= 0: fmax = fl
            elif gr >= 0: fmax = fr
            else: fmax = fl + gl * (zr - zl)
        if edge_l: assert fp(zr) > 0, "need f increasing on singular-left piece"
        if edge_r: assert fp(zl) < 0, "need f decreasing on singular-right piece"
        his.append(P * (fmax + EPS) + h.ln() - (1225 - zr).ln() + EPS)
        if fl is not None and fr is not None:
            los.append(P * (min(fl, fr) - EPS) + h.ln() - (1225 - zl).ln() - EPS)
    return logsumexp(los) - EPS, logsumexp(his) + EPS

def logpsi(P: int) -> D:
    sieve = bytearray([1]) * (P + 1); sieve[0:2] = b"\x00\x00"
    for i in range(2, int(P ** 0.5) + 1):
        if sieve[i]: sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    s = D(0)
    for p in range(2, P + 1):
        if sieve[p]:
            q = p
            while q * p <= P: q *= p
            s += D(q).ln()
    return s

L2, L3 = D(2).ln(), D(3).ln()
for P in (2048, 16384, 34816):
    lo1, hi1 = enclose(P, D(35), D(40), 4000)
    lo2, hi2 = enclose(P, D(40), D(42), 4000)
    s1 = -(D(240)).ln() - D("2.77") * P
    s2 = -(D(588)).ln() - D("2.769") * P
    s3 = -(D(122500)).ln() - D("2.7692") * P
    logM = D(70).ln() + logpsi(P) + D(527 * P) / 1024 * L2 + D(5 * P) / 1024 * L3
    print(f"P={P}: log I1 in [{lo1:.6f},{hi1:.6f}]  stated upper {s1:.6f}  OK={hi1 < s1}")
    print(f"        log I2 in [{lo2:.6f},{hi2:.6f}]  stated upper {s2:.6f} OK={hi2 < s2}; stated lower {s3:.6f} OK={lo2 > s3}")
    print(f"        log(I2/I1) > {lo2 - hi1:.4f} (need > log 1/2 = {D(0.5).ln():.4f})")
    print(f"        log(M I2) < {logM + hi2:.4f};  stated (5/42)e^(-9P/7): {(D(5)/42).ln() - D(9)*P/7:.4f}  OK={logM + hi2 < (D(5)/42).ln() - D(9)*P/7};  psi(P)/P={logpsi(P)/P:.5f}")
