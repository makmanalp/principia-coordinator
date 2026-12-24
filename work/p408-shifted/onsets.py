"""Effective-onset estimates for n-56b1ac5f3c (paper constants plugged in). Floats in log space. Pandoro408."""

from math import exp, floor, log, sqrt


def colour_exponent(lnK: float) -> float | None:
    """log_K(#colours) for the section 4 construction, with P = K^3.001."""
    lnB = sqrt(lnK)  # B = ceil(exp(sqrt(ln K)))
    t = floor(lnB)
    l = floor(sqrt(lnB))
    lnu = lnB / l  # u = floor(B^(1/l)), ignoring the floor
    if lnu < log(16 * t) or t < 1:
        return None  # digit set empty: u/(16t) < 1
    q = lnu - log(16 * t)
    lnA = l * (q if q > 30 else log(floor(exp(q)))) - (log(l) + 2 * lnu)
    ntrans = log(2) + lnB - lnA + log(lnB) + 1e-9  # ln((2B/|A|) ln B)
    ndig = (3.001 * lnK + log(2)) / lnB + 1
    return ndig * ntrans / lnK


def divisor_exponent(lnK: float) -> float:
    """log_K tau(I)^3 with Nicolas-Robin ln tau(n) <= 1.5379 ln2 ln n / lnln n, I <= (2P)^4, P = K^3.001."""
    lnI = 4 * (3.001 * lnK + log(2))
    return 3 * 1.5379 * log(2) * lnI / log(lnI) / lnK


if __name__ == "__main__":
    print("ln K      colours: log_K(#colours)   divisor: log_K tau(I)^3")
    for e in [3, 4, 6, 8, 10, 12, 16, 20, 24, 30, 40]:
        lnK = 10.0**e
        ce = colour_exponent(lnK)
        print(f"1e{e:<3d}    {('empty set' if ce is None else f'{ce:.6f}'):>12}            {divisor_exponent(lnK):.6f}")
    # where does the divisor exponent drop below the margins .0015 (section 4 deletion) and .000585 (z=1.88)?
    for margin in (0.0015, 0.000585):
        # solve 3*1.5379*ln2*12.004/ln(12.004 lnK) < margin roughly
        L = 3 * 1.5379 * log(2) * 12.004 / margin
        print(f"divisor bound below {margin}: needs ln(12 ln K) > {L:.0f}, i.e. ln K > e^{L:.0f}/12")
