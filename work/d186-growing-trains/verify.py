"""Exact checks for the growing-train note (stdlib, Fractions).  python3 -I verify.py
A finite host word B is tested on its periodic 2-adic point x* = r(B)/(2^t - 3^p) (word B^infinity);
every identity checked is local, so this tests the block identities exactly.  Not a proof."""
from fractions import Fraction as F
import random

def v2(n: int) -> int:
    return (n & -n).bit_length() - 1

def r_of(word):
    p, t, r = len(word), 0, 0
    for m, e in enumerate(word):
        r += 3 ** (p - 1 - m) * (1 << t); t += e
    return r, t

def step(q: F):
    """one accelerated step on a rational with odd denominator; returns (next, gap)"""
    n = 3 * q + 1
    g = v2(n.numerator)
    return n / (1 << g), g

def orbit(q: F, n: int):
    xs, gs = [q], []
    for _ in range(n):
        q, g = step(q); xs.append(q); gs.append(g)
    return xs, gs

def host(blocks):
    word = [e for L, a in blocks for e in [1] * L + [a]]
    r, t = r_of(word)
    return word, F(r, (1 << t) - 3 ** len(word))

def check_family(a, mu, visitor_block, lag_bits, trials=200, seed=1):
    """host 1^L a ...; claim: visitor y = mu(x+1)-1 has word visitor_block(L) per block and
    y_i+1 = mu(x_i+1) at every host train start."""
    rnd = random.Random(seed); bad = 0
    for _ in range(trials):
        blocks = [(rnd.randint(2, 40), a) for _ in range(rnd.randint(2, 6))]
        word, x = host(blocks)
        xs, gx = orbit(x, len(word)); assert gx == word
        y = mu * (x + 1) - 1
        if y.denominator % 2 == 0 or y.numerator % 2 == 0: bad += 1; continue
        ys, gy = orbit(y, len(word))
        # predicted visitor word: first block from the riding state, later blocks cyclic
        pred = []
        for L, _ in blocks: pred += visitor_block(L)
        pred = pred[lag_bits:] + pred[:lag_bits] if lag_bits else pred
        i = 0; ok = gy == pred
        for L, _ in blocks:
            ok = ok and ys[i] + 1 == mu * (xs[i] + 1); i += L + 1
        bad += not ok
    return trials, bad

def main() -> None:
    # T1 done by direct orbit comparison (the visitor word is 1^{L1} 2 3 1^{L2-1} 2 3 ...)
    rnd = random.Random(7); bad = 0; n = 0
    for _ in range(300):
        blocks = [(rnd.randint(2, 40), 4) for _ in range(rnd.randint(2, 6))]
        word, x = host(blocks); xs, gx = orbit(x, len(word)); assert gx == word
        y = F(5, 7) * (x + 1) - 1; ys, gy = orbit(y, len(word))
        pred = [1] * blocks[0][0]
        for L, _ in blocks[1:]: pred += [2, 3] + [1] * (L - 1)
        pred += [2]                                    # last exit; the gap 3 falls in the next period
        # c = 2 normal form: 28 y_j = 20 x_j - 8 (i.e. 7(y+1) = 5(x+1)) at every index except the one
        # right after a host exit, where 7 y_j = 20 x_j - 1
        i = 0; ok = gy == pred
        for L, _ in blocks:
            first = i if i == 0 else i + 1
            ok = ok and all(28 * ys[j] == 20 * xs[j] - 8 for j in range(first, i + L + 1))
            ok = ok and 7 * ys[i + L + 1] == 20 * xs[i + L + 1] - 1; i += L + 1
        n += 1; bad += not ok
    print(f"T1  host (1^L 4)*, L in 2..40: {n} random words, failures {bad}")
    # smallest trains
    for L in (1, 2, 3):
        word, x = host([(L, 4)] * 4); xs, gx = orbit(x, len(word))
        y = F(5, 7) * (x + 1) - 1; ys, gy = orbit(y, len(word))
        print(f"    L={L}: host {''.join(map(str, gx))} visitor {''.join(map(str, gy))}",
              "7(y+1)=5(x+1) one step into each train:", all(7 * (ys[i] + 1) == 5 * (xs[i] + 1) for i in range(L + 2, len(word), L + 1)))
    # anton's {1,3} visitor z+4 (D=3): 6(y+1) = 7(x+1) at every index, any word over {1,3}
    bad = 0
    for _ in range(300):
        word = [rnd.choice([1, 1, 1, 3]) for _ in range(rnd.randint(6, 30))]
        r, t = r_of(word)
        if (1 << t) == 3 ** len(word): continue
        x = F(r, (1 << t) - 3 ** len(word)); xs, gx = orbit(x, len(word))
        y = (7 * x + 1) / 3; y = y / (1 << v2(y.numerator)); ys, gy = orbit(y, len(word))
        bad += not all((6 if word[i] == 1 else 12) * ys[i] == 7 * xs[i] + 1 for i in range(len(word)))
    print("C0  {1,3} words, 3*2^(e_i)... y_i = (7x_i+1)/6 (gap 1) or /12 (gap 3), anton's z+4: failures", bad)
    # negative control 1: mutate the exit 4 -> 5 or 3, or the ratio 5/7 -> 5/9: relation must break
    for a, mu in ((4, F(5, 7)), (5, F(5, 7)), (3, F(5, 7)), (4, F(5, 9)), (4, F(3, 7))):
        word, x = host([(9, a), (11, a), (13, a)]); xs, _ = orbit(x, len(word))
        y = mu * (x + 1) - 1; ys, gy = orbit(y, len(word))
        i = 11                                         # one step into the 2nd train
        print(f"NC1 exit {a}, mu {mu}: relation one step into the 2nd train holds? {ys[i] + 1 == mu * (xs[i] + 1)}",
              f"(y_11+1)/(x_11+1) = {(ys[i] + 1) / (xs[i] + 1)}")
    # negative control 2 (norm budget): y = 1 against x = 27; sigma_i = (2^c N_i - lam S_i)/3^i does not tend to 0
    for lam, c in ((5, 9),):
        x, t, yv, w = 27, 0, 1, 0; out = []
        for i in range(41):
            S, N = (1 << t) * x, (1 << (c + w)) * yv
            out.append(float(F(N - lam * S, 3 ** i)))
            g = v2(3 * x + 1); x = (3 * x + 1) >> g; t += g
            if x == 1 and len(out) < 41: pass
            w += 2
        print("NC2 x=27, y=1, lam=5, c=9: sigma_i at i=0,10,20,30,40:", [round(out[i], 3) for i in (0, 10, 20, 30, 40)])
    # degenerate control: x = -1 (pure train), y = -5: rho_i * U_i -> 0 although y is not on the orbit (both scores 0)
    x, y, t, w = F(-1), F(-5), 0, 0; vals = []
    for i in range(60):
        rho = (1 << (w - t)) * y - 3 * x       # lam = 3, D = 1, c = 0
        U = 3 * F(2, 3) ** i
        if i % 20 == 0: vals.append(float(abs(rho) * U))
        x, g = step(x); t += g; y, g = step(y); w += g
    print("NC3 x=-1, y=-5 (lam=3): |rho_i| U_i at i=0,20,40:", vals)


if __name__ == "__main__":
    main()
