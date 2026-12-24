"""Riding loops kap -> kap on a constant exit a (host (1^L a)^N), found from the transition equation
   mu'(2^(a-1)-1) + 3^kap = 2^(a'-1) (2^beta(W) + r(W)) / 3^n,  a' + beta - a - n = kap,
and each one re-checked by exact simulation (Fractions) on random hosts.  python3 -I catalogue.py"""
from fractions import Fraction as F
from itertools import product
import random

def v2(n): return (n & -n).bit_length() - 1
def r_of(word):
    p, t, r = len(word), 0, 0
    for m, e in enumerate(word):
        r += 3 ** (p - 1 - m) * (1 << t); t += e
    return r, t
def orbit(q, n):
    xs, gs = [q], []
    for _ in range(n):
        m = 3 * q + 1; g = v2(m.numerator); q = m / (1 << g); xs.append(q); gs.append(g)
    return xs, gs
def host(blocks):
    word = [e for L, a in blocks for e in [1] * L + [a]]
    r, t = r_of(word)
    return word, F(r, (1 << t) - 3 ** len(word))

def is_pow3(q):
    n, d = q.numerator, q.denominator
    while n % 3 == 0: n //= 3
    while d % 3 == 0: d //= 3
    return n == 1 and d == 1

def simulate(a, mu, rnd):
    blocks = [(rnd.randint(14, 30), a) for _ in range(4)]
    word, x = host(blocks); xs, _ = orbit(x, len(word))
    y = mu * (x + 1) - 1
    if y.numerator % 2 == 0: return False, ""
    ys, gy = orbit(y, len(word)); i = 0
    for L, _ in blocks:
        if not any(ys[j] + 1 == mu * (xs[j] + 1) for j in range(i, i + L)): return False, ""
        i += L + 1
    return True, "".join(map(str, gy[blocks[0][0] - 8: blocks[0][0] + 6]))

def main():
    rnd = random.Random(11); rows = {}
    for kap in range(0, 6):
        for n in range(0, 3):
            for W in product(range(1, 8), repeat=kap + n):
                if n and W[-1] == 1: continue
                rW, beta = r_of(W) if W else (0, 0); tot = (1 << beta) + rW
                if tot % 3 ** n: continue
                for a in range(2, 10):
                    ap = kap + a + n - beta
                    if ap < 2: continue
                    mu1 = F((1 << (ap - 1)) * (tot // 3 ** n) - 3 ** kap, (1 << (a - 1)) - 1)
                    if mu1 <= 0 or mu1.numerator % 2 == 0 or mu1.denominator % 2 == 0 or is_pow3(mu1): continue
                    rows[(a, mu1, kap)] = (ap, W, n)
    print("a | mu = K(y)/K(x) | lam/(D 2^c) | visitor exit a', W | simulation | cheaper | integer visitor (D=1)")
    cnt = {"all": 0, "sim_ok": 0, "cheaper": 0, "cheaper_int": 0}
    for (a, mu1, kap), (ap, W, n) in sorted(rows.items(), key=lambda kv: (kv[0][0], kv[0][1] / 2 ** kv[0][2])):
        mu = mu1 / 2 ** kap; ok, _ = simulate(a, mu, rnd)
        cnt["all"] += 1; cnt["sim_ok"] += ok; cnt["cheaper"] += ok and mu < 1; cnt["cheaper_int"] += ok and mu < 1 and mu1.denominator == 1
        if ok and mu < 1 and (mu1.denominator == 1 or kap == 0):
            print(f"{a} | {mu} | {mu1.numerator}/({mu1.denominator}*2^{kap}) | {ap}, {''.join(map(str, W)) or '-'} (n={n}) | ok | {'yes' if mu < 1 else 'no'} | {'yes' if mu1.denominator == 1 else 'no'}")
    print(cnt)

main()
