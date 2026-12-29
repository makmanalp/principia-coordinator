# Own control (Sonata) for the referee of M. Hart's n-44c27443c7. Shortcut T: O(x) = (3x+1)/2, E(x) = x/2. H_h = O^h E.
# A random word in the free language on a set of run lengths codes x in Z_2; its first N letters fix x mod 2^N.
# For a rational affine y = (a x + b)/c with c odd (so y is integral at two) the first N output letters are those of the integer
# y mod 2^N. Theorem 1 predicts, for at least three consecutive lengths, either a formal merger or output letters that are
# asymptotically fair and independent of the input; for two lengths {2,3} the link F(x) + 5 = (17/36)(x + 5) is a counterexample.
import random, sys, math
from collections import Counter
def T(x): return x // 2 if x % 2 == 0 else (3*x + 1)//2
def coded(word):
    x0 = 0; x = 0
    # incremental: maintain current value of T^t(x0) as an affine function of the unknown high part; simple method: fix bits one by one
    num, J = 0, 0                                   # T^t(x0) = (3^J x0 + num)/2^t exactly; choose bit t of x0 to get the wanted parity
    for t, ch in enumerate(word):
        cur = (3**J * x0 + num) >> t
        if (cur & 1) != (ch == "O"): x0 += 1 << t; cur = (3**J * x0 + num) >> t
        if ch == "O": num = 3*num + (1 << t); J += 1
    return x0
def word_of(y, n):
    out = []
    for _ in range(n): out.append("O" if y & 1 else "E"); y = T(y)
    return "".join(out)
def trial(lengths, weights, a, b, c, N, rng, need=None):
    while True:
        w = ""
        while len(w) < N: w += "O"*rng.choices(lengths, weights)[0] + "E"
        w = w[:N]; x = coded(w)
        if need is None or need(x): break
    assert word_of(x, 200) == w[:200]
    y = ((a*x + b) * pow(c, -1, 1 << N)) % (1 << N)
    return w, word_of(y, N - 40)
def summarize(name, lengths, a, b, c, N, reps, rng, maxent=True, need=None):
    if maxent:                                      # weights z^(h+1) with sum 1
        lo, hi = 0.0, 1.0
        for _ in range(80):
            z = (lo + hi)/2
            if sum(z**(h + 1) for h in lengths) > 1: hi = z
            else: lo = z
        weights = [z**(h + 1) for h in lengths]
    else: weights = [1]*len(lengths)
    fo = []; fin = []; joint = Counter(); tail = []
    for _ in range(reps):
        w, v = trial(lengths, weights, a, b, c, N, rng, need)
        n = len(v); fo.append(v.count("O")/n); fin.append(w[:n].count("O")/n)
        tail.append(v[n//2:].count("O")/(n - n//2))
        joint.update(zip(w[:n], v))
    tot = sum(joint.values()); pin = (joint[("O", "O")] + joint[("O", "E")])/tot
    dep = max(abs(joint[(i, o)]/tot - (pin if i == "O" else 1 - pin)*0.5) for i in "OE" for o in "OE")
    mo = sum(fo)/reps; mt = sum(tail)/reps
    print("%-46s lengths %s: input odd freq %.4f ; output odd freq %.4f (second half %.4f) ; largest |joint - input x fair| at lag 0: %.4f ; (3^J/2^n)^(1/n) on output %.4f" % (
        name, lengths, sum(fin)/reps, mo, mt, dep, 3**mo/2))
rng = random.Random(4); N = 3000
print("predicted limit sqrt(3)/2 = %.4f" % (math.sqrt(3)/2))
summarize("y+5 = (17/36)(x+5), needs 4 | x+5", [2, 3], 17, 17*5 - 5*36, 36//4, N, 40, rng, need=lambda x: (x + 5) % 4 == 0) if False else None
# 17(x+5)/36 - 5 = (17x + 85 - 180)/36 = (17x - 95)/36: integral at two iff 4 | 17x - 95 iff x = 3 mod 4. Write y = ((17x - 95)/4)/9.
def link17(lengths, reps, maxent=True):
    lo, hi = 0.0, 1.0
    for _ in range(80):
        z = (lo + hi)/2
        if sum(z**(h + 1) for h in lengths) > 1: hi = z
        else: lo = z
    weights = [z**(h + 1) for h in lengths] if maxent else [1]*len(lengths)
    fo = []; fin = []; tail = []
    for _ in range(reps):
        w = ""
        while len(w) < N: w += "O"*rng.choices(lengths, weights)[0] + "E"
        w = w[:N]; x = coded(w); assert x % 4 == 3
        y = (((17*x - 95)//4) * pow(9, -1, 1 << (N - 2))) % (1 << (N - 2))
        v = word_of(y, N - 60); n = len(v)
        fo.append(v.count("O")/n); fin.append(w[:n].count("O")/n); tail.append(v[n//2:].count("O")/(n - n//2))
    mo = sum(fo)/reps
    print("%-46s lengths %s: input odd freq %.4f ; output odd freq %.4f (second half %.4f) ; (3^J/2^n)^(1/n) on output %.4f" % ("y+5 = (17/36)(x+5)", lengths, sum(fin)/reps, mo, sum(tail)/reps, 3**mo/2))
link17([2, 3], 1000); link17([2, 3, 4], 1000); link17([2, 3, 4, 5, 6], 300)
for name, a, b, c in (("y = x + 16", 1, 16, 1), ("y = 3x + 1", 3, 1, 1), ("y = (43x - 352)/243", 43, -352, 243), ("y = 5x", 5, 0, 1), ("y = (x - 1)/3", 1, -1, 3)):
    summarize(name, [2, 3, 4], a, b, c, N, 200, rng)
summarize("y = x + 16 (control: two lengths)", [2, 3], 1, 16, 1, N, 200, rng)
summarize("y = x + 16 (uniform weights)", [2, 3, 4], 1, 16, 1, N, 200, rng, maxent=False)
