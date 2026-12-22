"""Pandoro293: cut-state identity on splits w = X Y^n, exact integers / Fractions, stdlib only.

Checks on every rotation and every split v = X Y^n (n >= 1, Y any period of a suffix) of actual cycles of
x -> (3x+c)/2 (odd), x/2 (even):
  (a) Pandoro292's identity  c*Delta(X,Y)*G(Y,n) = D*(s'-s)     (s before X, s' before Y^n)
  (b) stretch lemma  q := (D_Y s' - c R_Y)/2^(n|Y|) = (D_Y s - c R_Y)/3^(n k_Y) is a nonzero integer,
      s - s' = -G(Y,n) q,  hence c*Delta(X,Y) = D*q  and  |s'-s| >= G(Y,n)
  (c) the "height exclusion" 2^(n|Y|) > |D_Y| x_max + |c| R_Y never fires (it would contradict (b)).
"""
from fractions import Fraction
import sys


def RkD(U: str) -> tuple[int, int, int]:
    R, s, k = 0, 0, 0
    for ch in U:
        if ch == "1":
            R = 3 * R + 2**s
            k += 1
        s += 1
    return R, s, k


def DU(U: str) -> int:
    return 2 ** len(U) - 3 ** U.count("1")


def delta(X: str, Y: str) -> int:
    return RkD(X)[0] * DU(Y) - RkD(Y)[0] * DU(X)


def G(Y: str, n: int) -> int:
    a, b = 2 ** len(Y), 3 ** Y.count("1")
    return sum(a**j * b ** (n - 1 - j) for j in range(n))


def orbit(x0, c):
    xs, x = [], x0
    while True:
        xs.append(x)
        x = (3 * x + c) / 2 if (x % 2 if isinstance(x, int) else x.denominator == 1 and x.numerator % 2) else x / 2
        if isinstance(x0, int):
            x = int(x)
        if x == x0:
            return xs, "".join("1" if (y % 2 == 1) else "0" for y in xs)


def int_orbit(x0: int, c: int):
    xs, x = [], x0
    while True:
        xs.append(x)
        x = (3 * x + c) // 2 if x % 2 else x // 2
        if x == x0:
            return xs, "".join("1" if y % 2 else "0" for y in xs)


def splits(v: str):
    """All (cut, |Y|, n) with v = X Y^n, X nonempty, n >= 1."""
    S = len(v)
    for cut in range(1, S):
        suf = v[cut:]
        L = len(suf)
        for p in range(1, L + 1):
            if L % p == 0 and suf == suf[:p] * (L // p):
                yield cut, p, L // p


def check_cycle(states, w, c, verbose=False):
    S, K = len(w), w.count("1")
    D = 2**S - 3**K
    xmax = max(abs(x) for x in states)
    st = {"splits": 0, "n>=2": 0, "a_fail": 0, "q_nonint": 0, "q_zero": 0, "b_fail": 0, "ge_G_fail": 0,
          "excl_fires": 0, "min_ratio_n2": None, "max_n": 0}
    for r in range(S):
        v = w[r:] + w[:r]
        for cut, p, n in splits(v):
            X, Y = v[:cut], v[cut:cut + p]
            s, s2 = states[r], states[(r + cut) % S]  # s before X, s2 = s' before Y^n
            g = G(Y, n)
            st["splits"] += 1
            st["n>=2"] += n >= 2
            st["max_n"] = max(st["max_n"], n)
            if c * delta(X, Y) * g != D * (s2 - s):
                st["a_fail"] += 1
            RY, _, kY = RkD(Y)
            dY = DU(Y)
            q2 = Fraction(dY * s2 - c * RY, 2 ** (n * p))
            q3 = Fraction(dY * s - c * RY, 3 ** (n * kY))
            if q2.denominator != 1:
                st["q_nonint"] += 1
            if q2 == 0:
                st["q_zero"] += 1
            if not (q2 == q3 and s - s2 == -g * q2 and c * delta(X, Y) == D * q2):
                st["b_fail"] += 1
            if abs(s2 - s) < g:
                st["ge_G_fail"] += 1
            if 2 ** (n * p) > abs(dY) * xmax + abs(c) * RY:
                st["excl_fires"] += 1
            if n >= 2:
                rat = Fraction(abs(s2 - s), g)
                if st["min_ratio_n2"] is None or rat < st["min_ratio_n2"][0]:
                    st["min_ratio_n2"] = (rat, X, Y, n)
    return st


def lap_states(w: str, c: int):
    R, S, K = RkD(w)
    x = Fraction(c * R, 2**S - 3**K)
    out = []
    for ch in w:
        out.append(x)
        x = (3 * x + c) / 2 if ch == "1" else x / 2
    assert x == out[0]
    return out


def fmt(st):
    m = st["min_ratio_n2"]
    mm = f"min|s'-s|/G over n>=2 = {float(m[0]):.4g} (Y={m[2]}, n={m[3]})" if m else "no n>=2 split"
    return (f"splits {st['splits']} (n>=2: {st['n>=2']}, max n {st['max_n']}); identity(a) fails {st['a_fail']}; "
            f"q non-integer {st['q_nonint']}, q=0 {st['q_zero']}; (b) fails {st['b_fail']}; |s'-s|<G {st['ge_G_fail']}; "
            f"height-exclusion fires {st['excl_fires']}; {mm}")


if __name__ == "__main__":
    print("== integer cycles (positive and negative), map (3x+c)/2, x/2")
    for x0, c in [(187, 5), (347, 5), (19, 5), (17, -1), (1, 1), (-1, 1), (-5, 1), (-17, 1), (5, -1)]:
        xs, w = int_orbit(x0, c)
        st = check_cycle(xs, w, c)
        print(f"c={c:>2} min={x0:>4} S={len(w)} K={w.count('1')} w={w}\n   {fmt(st)}")
    print("\n== rational 3x+1 loops (c=1, Fraction states): 187/5, 347/5 and the c-model scaled back")
    for x0 in (187, 347):
        xs, w = int_orbit(x0, 5)
        st = check_cycle([Fraction(x, 5) for x in xs], w, 1)
        print(f"187-type loop x0={x0}/5 as c=1 rational: {fmt(st)}")
    print("\n== broken input (must be rejected): 3x+5 cycle states fed with c mutated to 1")
    xs, w = int_orbit(187, 5)
    st = check_cycle(xs, w, 1)
    print(f"   {fmt(st)}")
    # explicit witness
    v = w
    for cut, p, n in splits(v):
        X, Y = v[:cut], v[cut:cut + p]
        if c_fail := (1 * delta(X, Y) * G(Y, n) != (2 ** len(w) - 3 ** w.count('1')) * (xs[cut] - xs[0])):
            print(f"   witness: rotation 0, X={X}, Y={Y}, n={n}: 1*Delta*G = {delta(X, Y) * G(Y, n)} != D(s'-s) = "
                  f"{(2 ** len(w) - 3 ** w.count('1')) * (xs[cut] - xs[0])}")
            break
    print("\n== random rational 3x+1 laps: (a) and q=(D_Y s'-R_Y)/2^(n|Y|) relation, denominators")
    import random
    rng = random.Random(293)
    tot_a = tot_b = 0
    for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 150):
        S = rng.randint(4, 24)
        w = "".join(rng.choice("01") for _ in range(S))
        if 3 ** w.count("1") == 2**S or "1" not in w:
            continue
        st = check_cycle(lap_states(w, 1), w, 1)
        tot_a += st["a_fail"]
        tot_b += st["b_fail"]
    print(f"   identity (a) failures {tot_a}; relation (b) failures {tot_b} (q rational there; integrality is what makes |q|>=1)")
