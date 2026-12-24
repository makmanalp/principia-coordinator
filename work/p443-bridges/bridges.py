"""Constant "lightning-bolt" detector: identify decimal constants against named constants and small closed forms.

Usage:  uv run --with mpmath python work/p443-bridges/bridges.py [constants.tsv] [--controls K] [--seed S]

For each constant (printed decimal string; its significant digits fix the tolerance as +-2 units in the last place):
  named   : T(x) equals a library constant (other fields, see LIB) for a transform T in TRANSFORMS (interval test)
  rational: x = p/q, small q (continued fractions)
  mobius  : x = (a+bL)/(c+dL), L = log2 3 (Collatz-internal forms)
  linear  : integer relation among (x, 1, b1, b2), b_i from BASIS (mpmath.pslq)
  mult    : log x = rational combination of log 2, log 3, log pi, 1 (pslq)
  alg     : minimal polynomial of degree 2..4 (mpmath.findpoly)
Each fit gets cost = digits needed to write its coefficients (+ log10 of the number of candidates tried in that
method); excess = (significant digits) - cost. The control runs the same pipeline on random decimals with the
same digit count and magnitude and reports how often each method "hits" at each excess level.
A fit is Computed evidence of a closed form, never a proof.
"""

from __future__ import annotations

import itertools
import math
import random
import sys
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

import mpmath  # ty: ignore[import-not-found]
from mpmath import mp, mpf  # ty: ignore[import-not-found]
from mpmath.libmp.libhyper import NoConvergence  # ty: ignore[import-not-found]

mp.dps = 40
L2, L3 = mpmath.log(2), mpmath.log(3)
LG = L3 / L2  # log2 3


def h2(p: mpf) -> mpf:
    return -(p * mpmath.log(p) + (1 - p) * mpmath.log(1 - p)) / L2


# name -> (value, home, distance from Collatz: 0 internal, 1 Diophantine/(2,3) number theory, 2 other maths, 3 other field)
LIB: dict[str, tuple[mpf, str, int]] = {
    "pi": (mpmath.pi, "geometry", 2),
    "e": (mpmath.e, "analysis", 2),
    "gamma_Euler": (mpmath.euler, "analytic NT", 2),
    "zeta3": (mpmath.zeta(3), "analytic NT", 2),
    "Catalan_G": (mpmath.catalan, "combinatorics/analysis", 2),
    "phi_golden": ((1 + mpmath.sqrt(5)) / 2, "Fibonacci/quasicrystals", 2),
    "plastic": (mpmath.findroot(lambda x: x**3 - x - 1, 1.3), "Padovan/Pisot", 2),
    "tribonacci": (
        mpmath.findroot(lambda x: x**3 - x**2 - x - 1, 1.8),
        "k-bonacci/RLL codes",
        2,
    ),
    "tetranacci": (
        mpmath.findroot(lambda x: x**4 - x**3 - x**2 - x - 1, 1.9),
        "k-bonacci/RLL codes",
        2,
    ),
    "silver": (1 + mpmath.sqrt(2), "Pell", 2),
    "Feigenbaum_delta": (
        mpf("4.669201609102990671853203820466"),
        "dynamics (period doubling)",
        3,
    ),
    "Feigenbaum_alpha": (
        mpf("2.502907875095892822283902873218"),
        "dynamics (period doubling)",
        3,
    ),
    "Khinchin": (mpf("2.685452001065306445309714835481"), "continued fractions", 2),
    "Levy_beta": (mpmath.pi**2 / (12 * L2), "continued fractions", 2),
    "Levy": (mpmath.exp(mpmath.pi**2 / (12 * L2)), "continued fractions", 2),
    "Gauss_Kuzmin_Wirsing": (
        mpf("0.3036630028987326586974481219015"),
        "continued fractions (transfer operator)",
        2,
    ),
    "Lochs": (6 * L2 * mpmath.log(10) / mpmath.pi**2, "continued fractions", 2),
    "Glaisher": (mpmath.glaisher, "analysis", 2),
    "Euler_Gompertz": (
        mpf("0.5963473623231940743410784993692"),
        "analysis/probability",
        2,
    ),
    "Omega": (mpmath.lambertw(1).real, "analysis", 2),
    "Dottie": (mpmath.findroot(lambda x: mpmath.cos(x) - x, 0.7), "analysis", 2),
    "Conway_lookandsay": (
        mpf("1.303577269034296391257099112153"),
        "combinatorics on words",
        2,
    ),
    "Landau_Ramanujan": (mpf("0.7642236535892206629906987312500"), "analytic NT", 2),
    "Mertens": (mpf("0.2614972128476427837554268386086"), "analytic NT", 2),
    "twin_prime_C2": (mpf("0.6601618158468695739278121100145"), "analytic NT", 2),
    "Artin": (mpf("0.3739558136192022880547280543464"), "analytic NT", 2),
    "Hafner_Sarnak_McCurley": (
        mpf("0.3532363718549959845435165504326"),
        "analytic NT",
        2,
    ),
    "Golomb_Dickman": (
        mpf("0.6243299885435508709929363831008"),
        "permutations/factorisation",
        2,
    ),
    "Cahen": (mpf("0.6434105462883380261822543077575"), "Sylvester sequence", 2),
    "Gauss_agm": (1 / mpmath.agm(1, mpmath.sqrt(2)), "elliptic integrals", 2),
    "lemniscate": (mpf("2.622057554292119810464839589891"), "elliptic integrals", 2),
    "Laplace_limit": (
        mpf("0.6627434193491815809747420971019"),
        "celestial mechanics",
        3,
    ),
    "Feller_Tornier": (mpf("0.6613170494696223352897658462741"), "analytic NT", 2),
    "Erdos_Borwein": (mpf("1.606695152415291763783301523190"), "series", 2),
    "Backhouse": (mpf("1.456074948582689671399595351116"), "power series", 2),
    "Komornik_Loreti": (mpf("1.787231650182965933013274890337"), "beta-expansions", 2),
    "Porter": (mpf("1.467078079433975472897798481129"), "Euclid algorithm", 2),
    "Niven": (mpf("1.705211140105367764288551453434"), "multiplicative NT", 2),
    "Fransen_Robinson": (mpf("2.807770242028519365221501186557"), "Gamma function", 2),
    "Somos_quadratic": (mpf("1.661687949633594121295818601396"), "recurrences", 2),
    "Renyi_parking": (mpf("0.7475979202534114351787309255474"), "random packing", 3),
    "Thue_Morse": (mpf("0.4124540336401075977833613682584"), "automatic sequences", 2),
    "Champernowne": (mpf("0.1234567891011121314151617181920"), "normal numbers", 2),
    "Copeland_Erdos": (mpf("0.2357111317192329313741434753596"), "normal numbers", 2),
    "Kepler_Bouwkamp": (mpf("0.1149420448532962007010401574695"), "geometry", 2),
    "Mills": (mpf("1.306377883863080690468614492602"), "prime-generating", 2),
    "Ramanujan_Soldner": (
        mpf("1.451369234883381050283968485892"),
        "logarithmic integral",
        2,
    ),
    "Bernstein": (mpf("0.2801694990238691330364364912307"), "approximation theory", 2),
    "Gelfond": (mpmath.exp(mpmath.pi), "transcendence", 2),
    "Gelfond_Schneider": (mpf(2) ** mpmath.sqrt(2), "transcendence", 2),
    "Lieb_square_ice": (
        (mpf(4) / 3) ** mpf(1.5),
        "statistical mechanics (six-vertex)",
        3,
    ),
    "hard_hexagon": (
        mpf("1.395485972479302735049084700924"),
        "statistical mechanics",
        3,
    ),
    "SAW_honeycomb": (
        mpmath.sqrt(2 + mpmath.sqrt(2)),
        "statistical mechanics (self-avoiding walks)",
        3,
    ),
    "SAW_square_mu": (
        mpf("2.63815853032790"),
        "statistical mechanics (self-avoiding walks)",
        3,
    ),
    "site_perc_square": (mpf("0.59274605079210"), "percolation", 3),
    "bond_perc_honeycomb": (1 - 2 * mpmath.sin(mpmath.pi / 18), "percolation", 3),
    "Ising_Tc_square": (
        2 / mpmath.log(1 + mpmath.sqrt(2)),
        "statistical mechanics (Ising)",
        3,
    ),
    "Ising_Kc_square": (
        mpmath.log(1 + mpmath.sqrt(2)) / 2,
        "statistical mechanics (Ising)",
        3,
    ),
    "Ising_Kc_honeycomb": (
        mpmath.log(2 + mpmath.sqrt(3)) / 2,
        "statistical mechanics (Ising)",
        3,
    ),
    "Ising_Kc_triangular": (L3 / 4, "statistical mechanics (Ising)", 3),
    "dimer_entropy_G_over_pi": (
        mpmath.catalan / mpmath.pi,
        "statistical mechanics (dimers)",
        3,
    ),
    "Madelung_NaCl": (mpf("1.747564594633182190636212035544"), "crystal physics", 3),
    "Koch_dim": (2 * L2 / L3, "fractal geometry", 2),
    "Menger_dim": (mpmath.log(20) / L3, "fractal geometry", 2),
    "carpet_dim": (3 * L2 / L3, "fractal geometry", 2),
    "Apollonian_dim": (mpf("1.305686729"), "fractal geometry", 2),
    "Viswanath_random_Fibonacci": (mpf("1.131988248794"), "random matrix products", 3),
    "Embree_Trefethen": (mpf("0.70258"), "random recurrences", 3),
    "Wilbraham_Gibbs": (mpf("1.851937051982466170361053370158"), "Fourier analysis", 2),
    "Wallis_root": (
        mpmath.findroot(lambda x: x**3 - 2 * x - 5, 2.09),
        "numerical analysis",
        2,
    ),
    "golden_angle": (mpmath.pi * (3 - mpmath.sqrt(5)), "phyllotaxis", 3),
    "universal_parabolic": (
        mpmath.sqrt(2) + mpmath.log(1 + mpmath.sqrt(2)),
        "geometry",
        2,
    ),
    "Alladi_Grinstead": (mpf("0.8093940205406391634026783775"), "factorisation", 2),
    "Robbins": (mpf("0.6617071822671762351558311332484"), "geometric probability", 2),
    "Lehmer_Mahler": (
        mpf("1.176280818259917506544070338474"),
        "Mahler measure/Salem numbers",
        2,
    ),
    "Paris": (mpf("1.098076211353315940291169863236"), "golden-ratio radicals", 2),
    "Stephens": (mpf("0.5759599688929454"), "analytic NT (Artin-type)", 2),
    "Cohen_Lenstra_eta": (mpf("0.7544581722"), "arithmetic statistics", 2),
    "Erdos_Tenenbaum_Ford": (
        1 - (1 + mpmath.log(L2)) / L2,
        "multiplication table problem",
        2,
    ),
    "Polya_RW_3D": (mpf("0.3405373295508730"), "random walks", 3),
    "gauss_density": (1 / mpmath.sqrt(2 * mpmath.pi), "probability", 2),
    "H2_one_third": (h2(mpf(1) / 3), "information theory", 3),
    "log2_phi_RLL": (
        mpmath.log((1 + mpmath.sqrt(5)) / 2) / L2,
        "constrained coding capacity",
        3,
    ),
    "Brun_B2": (mpf("1.902160583104"), "analytic NT", 2),
    "Masser_Gramain": (mpf("1.819290"), "Diophantine/complex analysis", 2),
    # Collatz-internal forms (distance 0): a match here is an internal identification, not a bridge
    "H2(log_3 2)": (h2(1 / LG), "Collatz-internal (critical entropy)", 0),
    "1-H2(log_3 2)": (1 - h2(1 / LG), "Collatz-internal", 0),
    "2^(H2(1/L)-1)": (mpf(2) ** (h2(1 / LG) - 1), "Collatz-internal", 0),
    "2/ln(4/3)": (2 / mpmath.log(mpf(4) / 3), "Collatz-internal (stopping time)", 0),
    "1/ln(4/3)": (1 / mpmath.log(mpf(4) / 3), "Collatz-internal", 0),
    "ln(2/sqrt3)": (mpmath.log(2 / mpmath.sqrt(3)), "Collatz-internal", 0),
    "log_3(3/2)": (mpmath.log(mpf(3) / 2) / L3, "Collatz-internal", 0),
    "cos15": (mpmath.cos(mpmath.pi / 12), "trig (Collatz use: (1+sqrt3)/(2sqrt2))", 0),
}

TRANSFORMS: dict[str, Callable[[mpf], mpf]] = {
    "x": lambda x: x,
    "1/x": lambda x: 1 / x,
    "x^2": lambda x: x * x,
    "sqrt": mpmath.sqrt,
    "2x": lambda x: 2 * x,
    "x/2": lambda x: x / 2,
    "3x": lambda x: 3 * x,
    "x/3": lambda x: x / 3,
    "x-1": lambda x: x - 1,
    "1-x": lambda x: 1 - x,
    "x+1": lambda x: x + 1,
    "ln": mpmath.log,
    "exp": mpmath.exp,
}

BASIS: dict[str, mpf] = {
    "pi": mpmath.pi,
    "e": mpmath.e,
    "ln2": L2,
    "ln3": L3,
    "sqrt2": mpmath.sqrt(2),
    "sqrt3": mpmath.sqrt(3),
    "sqrt5": mpmath.sqrt(5),
    "zeta3": mpmath.zeta(3),
    "G": mpmath.catalan,
    "gamma": mpmath.euler,
    "pi^2": mpmath.pi**2,
    "ln5": mpmath.log(5),
}


@dataclass
class Fit:
    method: str
    form: str
    cost: float
    excess: float
    home: str
    distance: int


def sig_digits(s: str) -> int:
    return len(s.replace(".", "").replace("-", "").lstrip("0"))


def half_width(s: str) -> mpf:
    """Two units in the last printed place (printed values may be truncated, or float reprs off by ~1 ulp)."""
    dec = len(s.split(".")[1]) if "." in s else 0
    return 2 * mpf(10) ** (-dec)


def digits_cost(coeffs: list[int]) -> float:
    return sum(math.log10(abs(c)) for c in coeffs if abs(c) > 1) + 0.3 * sum(
        1 for c in coeffs if c
    )


def interval_hit(f: Callable[[mpf], mpf], x: mpf, w: mpf, c: mpf) -> bool:
    try:
        a, b = f(x - w), f(x + w)
    except (ValueError, ZeroDivisionError):
        return False
    lo, hi = (a, b) if a <= b else (b, a)
    return bool(lo <= c <= hi)


def m_named(x: mpf, w: mpf, d: int) -> list[Fit]:
    out = []
    base = math.log10(len(LIB) * len(TRANSFORMS))
    for (tn, f), (name, (c, home, dist)) in itertools.product(
        TRANSFORMS.items(), LIB.items()
    ):
        if x - w > 0 or tn not in ("ln", "sqrt"):
            if interval_hit(f, x, w, c):
                out.append(
                    Fit("named", f"{tn}(x) = {name}", base, d - base, home, dist)
                )
    return out


def m_rational(x: mpf, w: mpf, d: int) -> list[Fit]:
    # smallest-denominator p/q in [x-w, x+w] via Stern-Brocot / continued fraction convergents
    lo, hi = x - w, x + w
    for q in range(1, 2000):
        p = math.ceil(lo * q)
        if p <= hi * q:
            cost = digits_cost([p, q])
            return [Fit("rational", f"{p}/{q}", cost, d - cost, "rational", 0)]
    return []


def m_mobius(x: mpf, w: mpf, d: int) -> list[Fit]:
    best: list[Fit] = []
    rel = pslq_safe([x, x * LG, mpf(1), LG], w)
    if rel and (rel[0] or rel[1]) and (rel[2] or rel[3]):
        a, b, c, e = rel
        val = -(c + e * LG) / (a + b * LG)
        if abs(val - x) <= w:
            cost = digits_cost(rel) + 0.5
            best.append(
                Fit(
                    "mobius",
                    f"x = -({c}+{e}L)/({a}+{b}L), L=log2 3",
                    cost,
                    d - cost,
                    "Collatz-internal",
                    0,
                )
            )
    return best


def m_quadL(x: mpf, w: mpf, d: int) -> list[Fit]:
    """x = (a L^2 + b L + c)/(e L + f), and log x = a log2 + b log3 + c L log3: Collatz-internal forms."""
    out: list[Fit] = []
    rel = pslq_safe([x * LG, x, LG**2, LG, mpf(1)], w, maxcoeff=1000)
    if rel and (rel[0] or rel[1]) and any(rel[2:]):
        val = -(rel[2] * LG**2 + rel[3] * LG + rel[4]) / (rel[0] * LG + rel[1])
        if abs(val - x) <= w:
            cost = digits_cost(rel) + 0.5
            out.append(
                Fit(
                    "quadL",
                    f"rel {rel} on (xL, x, L^2, L, 1)",
                    cost,
                    d - cost,
                    "Collatz-internal",
                    0,
                )
            )
    if x > 0:
        lx, wl = mpmath.log(x), w / x
        rel = pslq_safe(
            [lx, L2, L3, LG * L3], wl, maxcoeff=1000
        )  # L ln2 = ln3, so L ln2 is not a new basis element
        if rel and rel[0] and any(rel[1:]):
            val = -(rel[1] * L2 + rel[2] * L3 + rel[3] * LG * L3) / rel[0]
            if abs(val - lx) <= wl:
                cost = digits_cost(rel) + 0.5
                out.append(
                    Fit(
                        "expL",
                        f"rel {rel} on (ln x, ln2, ln3, L ln3)",
                        cost,
                        d - cost,
                        "Collatz-internal",
                        0,
                    )
                )
    return out


def pslq_safe(vec: list[mpf], w: mpf, maxcoeff: int = 10**4) -> list[int] | None:
    tol = max(w * 2, mpf(10) ** (-35))
    try:
        r = mpmath.pslq(vec, tol=tol, maxcoeff=maxcoeff, maxsteps=20000)
    except (ValueError, ZeroDivisionError):
        return None
    return [int(v) for v in r] if r else None


def m_linear(x: mpf, w: mpf, d: int) -> list[Fit]:
    out: list[Fit] = []
    names = list(BASIS)
    subsets = [(n,) for n in names] + list(itertools.combinations(names, 2))
    extra = math.log10(len(subsets))
    for sub in subsets:
        vec = [x, mpf(1)] + [BASIS[n] for n in sub]
        rel = pslq_safe(vec, w)
        if not rel or rel[0] == 0 or not any(rel[2:]):
            continue
        val = (
            -(rel[1] + sum(r * BASIS[n] for r, n in zip(rel[2:], sub, strict=True)))
            / rel[0]
        )
        if abs(val - x) > w:
            continue
        cost = digits_cost(rel) + extra
        terms = " + ".join(f"{r}*{n}" for r, n in zip(rel[2:], sub, strict=True) if r)
        out.append(
            Fit(
                "linear",
                f"{rel[0]}x + {rel[1]} + {terms} = 0",
                cost,
                d - cost,
                "+".join(sub),
                2,
            )
        )
    return sorted(out, key=lambda f: -f.excess)[:1]


def m_mult(x: mpf, w: mpf, d: int) -> list[Fit]:
    if x <= 0:
        return []
    lx = mpmath.log(x)
    wl = w / x
    out: list[Fit] = []
    for names, vec in (
        ("2,3", [L2, L3]),
        ("2,3,pi", [L2, L3, mpmath.log(mpmath.pi)]),
        ("2,3,e", [L2, L3, mpf(1)]),
        ("2,3,5", [L2, L3, mpmath.log(5)]),
    ):
        rel = pslq_safe([lx] + vec, wl, maxcoeff=1000)
        if not rel or rel[0] == 0 or not any(rel[1:]):
            continue
        val = -sum(r * v for r, v in zip(rel[1:], vec, strict=True)) / rel[0]
        if abs(val - lx) > wl:
            continue
        cost = digits_cost(rel) + math.log10(4)
        dist = 0 if names == "2,3" else 2
        out.append(
            Fit(
                "mult",
                f"x^{rel[0]} = prod base^{[-r for r in rel[1:]]} over ({names})",
                cost,
                d - cost,
                names,
                dist,
            )
        )
    return sorted(out, key=lambda f: -f.excess)[:1]


def m_alg(x: mpf, w: mpf, d: int) -> list[Fit]:
    out: list[Fit] = []
    for deg in (2, 3, 4):
        try:
            with mp.workdps(max(15, d + 2)):
                poly = mpmath.findpoly(x, deg, maxcoeff=10**4, tol=float(w * 2))
        except (ValueError, ZeroDivisionError):
            poly = None
        if poly and poly[0] != 0:
            try:
                roots = mpmath.polyroots(
                    [int(c) for c in poly], maxsteps=200, extraprec=60
                )
            except NoConvergence:
                continue
            if any(abs(mpmath.re(r) - x) <= w and abs(mpmath.im(r)) < w for r in roots):
                cost = digits_cost([int(c) for c in poly]) + math.log10(3)
                out.append(
                    Fit("alg", f"poly {list(poly)}", cost, d - cost, "algebraic", 2)
                )
                break
    return out


METHODS = (m_named, m_rational, m_mobius, m_quadL, m_linear, m_mult, m_alg)


def identify(s: str) -> list[Fit]:
    x, w, d = mpf(s), half_width(s), sig_digits(s)
    fits: list[Fit] = []
    for m in METHODS:
        fits.extend(m(x, w, d))
    return sorted(fits, key=lambda f: -f.excess)


def random_like(s: str, rng: random.Random) -> str:
    intpart, _, dec = s.partition(".")
    lead = int(intpart) if intpart else 0
    digits = "".join(rng.choice("0123456789") for _ in dec)
    if lead == 0:  # keep the same number of leading zeros, then a nonzero digit
        z = len(dec) - len(dec.lstrip("0"))
        digits = "0" * z + rng.choice("123456789") + digits[z + 1 :]
    return f"{lead}.{digits}"


def main(argv: list[str]) -> int:
    path = (
        Path(argv[0])
        if argv and not argv[0].startswith("--")
        else Path(__file__).with_name("constants.tsv")
    )
    k = int(argv[argv.index("--controls") + 1]) if "--controls" in argv else 10
    rng = random.Random(
        int(argv[argv.index("--seed") + 1]) if "--seed" in argv else 264
    )
    rows = [
        ln.split("\t")
        for ln in path.read_text().splitlines()
        if ln and not ln.startswith("#")
    ]
    print(
        "value\tdigits\tsource\tclass\tbest_fit\tmethod\tcost\texcess\thome\tdistance\tn_fits_excess>=2"
    )
    for v, src, cls, _meaning in rows:
        fits = identify(v)
        good = [f for f in fits if f.excess >= 2]
        b = fits[0] if fits else None
        bf = (
            (
                b.form,
                b.method,
                f"{b.cost:.1f}",
                f"{b.excess:.1f}",
                b.home,
                str(b.distance),
            )
            if b
            else ("-",) * 6
        )
        print("\t".join([v, str(sig_digits(v)), src, cls, *bf, str(len(good))]))
        for f in good[1:4]:
            print(
                "\t".join(
                    [
                        "",
                        "",
                        "",
                        "",
                        f.form,
                        f.method,
                        f"{f.cost:.1f}",
                        f"{f.excess:.1f}",
                        f.home,
                        str(f.distance),
                        "",
                    ]
                )
            )
    # control: random decimals of the same shape
    print("\n# CONTROL: random decimals, same digit count and magnitude, same pipeline")
    hits: dict[str, list[int]] = {}
    total = 0
    for v, *_ in rows:
        for _ in range(k):
            fits = identify(random_like(v, rng))
            total += 1
            for thr in (1, 2, 3, 4):
                key = f"excess>={thr}"
                hits.setdefault(key, [0, 0])
                if any(f.excess >= thr for f in fits):
                    hits[key][0] += 1
                if any(f.excess >= thr and f.distance >= 2 for f in fits):
                    hits[key][1] += 1
    for key, (a, b) in hits.items():
        print(
            f"# {key}: any fit {a}/{total} = {a / total:.3f}; fit with distance>=2 {b}/{total} = {b / total:.3f}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
