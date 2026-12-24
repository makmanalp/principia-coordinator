"""Rigorous rational log enclosures (exact Fractions, explicit tail), stdlib only."""
from fractions import Fraction as Fr

TERMS = 60

def _log_s(s: Fr) -> tuple[Fr, Fr]:
    """Enclosure of log s for s in [1,2): 2*sum y^(2j+1)/(2j+1) with y=(s-1)/(s+1) <= 1/3."""
    y = (s - 1) / (s + 1)
    y2 = y * y
    acc = Fr(0)
    p = y
    for j in range(TERMS):
        acc += p / (2 * j + 1)
        p *= y2
    lo = 2 * acc
    tail = 2 * p / ((2 * TERMS + 1) * (1 - y2))
    return lo, lo + tail

def _round_out(lo: Fr, hi: Fr, bits: int = 400) -> tuple[Fr, Fr]:
    s = 1 << bits
    return Fr((lo.numerator * s) // lo.denominator, s), Fr(-((-hi.numerator * s) // hi.denominator), s)

LOG2 = _round_out(*_log_s(Fr(2)) ) if False else None

def _log2_enc() -> tuple[Fr, Fr]:
    # log 2 = 2 atanh(1/3): use s with y = 1/3, i.e. s = 2
    y = Fr(1, 3); y2 = y * y; acc = Fr(0); p = y
    for j in range(TERMS):
        acc += p / (2 * j + 1); p *= y2
    lo = 2 * acc
    return _round_out(lo, lo + 2 * p / ((2 * TERMS + 1) * (1 - y2)))

LOG2 = _log2_enc()

def log(R: Fr | int) -> tuple[Fr, Fr]:
    R = Fr(R)
    assert R > 0
    e = 0
    while R >= 2:
        R /= 2; e += 1
    while R < 1:
        R *= 2; e -= 1
    lo, hi = _round_out(*_log_s(R))
    if e >= 0:
        return lo + e * LOG2[0], hi + e * LOG2[1]
    return lo + e * LOG2[1], hi + e * LOG2[0]

def add(*xs): return sum(x[0] for x in xs), sum(x[1] for x in xs)
def scale(c: Fr, x):
    return (c * x[0], c * x[1]) if c >= 0 else (c * x[1], c * x[0])
def neg(x): return (-x[1], -x[0])
