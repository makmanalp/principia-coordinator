"""Riding automaton for pure train words x = 1^{L1} a1 1^{L2} a2 ... (all trains long).
State at a common train moment: y+1 = mu*(x+1), mu = mu' * 2^(-kap), mu' a 2-adic unit, kap >= 0.
Transition on the host exit gap a: visitor exits kap steps earlier with gap a', then walks a word W
(|W| = kap+n) and is back on the train n steps after the host's next train starts:
   mu'*(2^(a-1)-1) + 3^kap = 2^(a'-1) * (2^beta(W) + r(W)) / 3^n,   kap2 = a' + beta - a - n >= 0.
Exhaustive inside the stated bounds; exact integers / Fractions; stdlib.  python3 -I riding.py"""
from fractions import Fraction
from itertools import product
from collections import defaultdict

KMAX, AMAX, NMAX, GMAX = 5, 9, 3, 7

def r_of(word: tuple[int, ...]) -> int:
    p, t, r = len(word), 0, 0
    for m, e in enumerate(word):
        r += 3 ** (p - 1 - m) * (1 << t)
        t += e
    return r

def is_pow3(q: Fraction) -> bool:
    n, d = q.numerator, q.denominator
    while n % 3 == 0: n //= 3
    while d % 3 == 0: d //= 3
    return n == 1 and d == 1

def main() -> None:
    trans: dict[Fraction, set] = defaultdict(set)
    for kap in range(KMAX + 1):
        for n in range(NMAX + 1):
            for W in product(range(1, GMAX + 1), repeat=kap + n):
                beta, rW = sum(W), r_of(W)
                tot = (1 << beta) + rW
                if tot % 3 ** n:
                    continue
                for a in range(2, AMAX + 1):
                    for kap2 in range(KMAX + 1):
                        ap = kap2 + a + n - beta
                        if ap < 2:
                            continue
                        num = (1 << (ap - 1)) * (tot // 3 ** n) - 3 ** kap
                        mu = Fraction(num, (1 << (a - 1)) - 1)
                        if mu <= 0 or mu.numerator % 2 == 0 or mu.denominator % 2 == 0:
                            continue
                        trans[mu].add((kap, a, ap, W, kap2))
    out = []
    for mu, ts in trans.items():
        if is_pow3(mu):
            continue
        # keep states on cycles: iteratively drop states with no outgoing edge to a kept state
        states = {t[0] for t in ts}
        changed = True
        while changed:
            changed = False
            for s in list(states):
                if not any(t[0] == s and t[4] in states for t in ts):
                    states.discard(s); changed = True
        if states:
            live = sorted(t for t in ts if t[0] in states and t[4] in states)
            out.append((mu, live))
    out.sort(key=lambda z: (z[0].numerator * z[0].denominator, z[0]))
    print("mu' with an infinite path:", len(out))
    for mu, live in out[:60]:
        cheap = [t for t in live if mu < 2 ** t[0]]
        print(f"mu'={mu}  edges={len(live)}  states={sorted({t[0] for t in live})}  cheaper-state edges={len(cheap)}")
        for t in live[:6]:
            print("     kap", t[0], "a", t[1], "-> a'", t[2], "W", "".join(map(str, t[3])), "kap2", t[4])

main()
