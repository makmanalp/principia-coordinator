# Own code (Sonata), part m-369cf00fd134: the general form behind n-11a64d064e. For a set S of disjoint 01 occurrences of a period word W,
# C(W) - C(W_S) = sum_{i in S} 2^i 3^(ones after the pair) = 3^(K-1) * sum_{i in S} 2^i / 3^(ones before i)  (mod D(W)),
# and the swapped rational cycle is strictly below the original at every date that is not between two swapped bits.
import random, importlib.util, io, contextlib
from fractions import Fraction as Fr
spec = importlib.util.spec_from_file_location("tpl", "" + __import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "templates.py") + "")
tpl = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()): spec.loader.exec_module(tpl)
CD, orbit = tpl.CD, tpl.orbit
random.seed(3); tested = bad_id = bad_ord = bad_mod = 0
for _ in range(20000):
    N = random.randrange(4, 18); W = "".join(random.choice("01") for _ in range(N)); C, D, _, K = CD(W)
    occ = [i for i in range(N - 1) if W[i:i + 2] == "01"]
    if D <= 1 or not occ: continue
    S = [i for i in occ if random.random() < 0.5]
    if not S: continue
    w = list(W)
    for i in S: w[i], w[i + 1] = "1", "0"
    W2 = "".join(w); C2 = CD(W2)[0]; tested += 1
    if C - C2 != sum(2**i*3**W[i + 2:].count("1") for i in S): bad_id += 1
    if (C - C2 - 3**(K - 1)*sum(2**i*pow(3, -W[:i].count("1"), D) for i in S)) % D: bad_mod += 1
    xs = orbit(Fr(C, D), W); ys = orbit(Fr(C2, D), W2)
    if any(ys[t] >= xs[t] for t in range(N) if (t - 1) not in S): bad_ord += 1
print("general form: %d random words and sets S: failures of the difference formula %d, of its form modulo D %d, of strict order away from the swapped pairs %d" % (tested, bad_id, bad_mod, bad_ord))
