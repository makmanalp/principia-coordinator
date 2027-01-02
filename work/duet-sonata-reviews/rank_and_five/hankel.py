# Own code (Sonata), part m-aff7975e0eb6, item (2): the step "the first n by n square has rank n - o(n)" in n-eab9ddb6d3 section 4.
# Lemma tested: for a sequence a_0..a_{2n-2}, if the tall Hankel block (a_{i+j}), j < 2n - r, i < r, has full column rank r,
# then the square block (a_{i+j}), i, j < n, has rank at least r.  (Deleting rows alone does not give this: see the n by r block.)
from fractions import Fraction as Fr
import random, importlib.util, os
spec = importlib.util.spec_from_file_location("rk", os.path.join(os.path.dirname(os.path.abspath(__file__)), "rank.py"))
import io, contextlib
rk = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()): spec.loader.exec_module(rk)
rank = rk.rank
random.seed(5); tested = viol = nr_drop = 0
for _ in range(6000):
    n = random.randrange(3, 9); r = random.randrange(1, n + 1); kind = random.randrange(4)
    if kind == 0: a = [random.randrange(-3, 4) for _ in range(2*n - 1)]
    elif kind == 1:                                   # low-order recurrence, then a break
        d = random.randrange(1, n); c = [random.randrange(-2, 3) for _ in range(d)]; a = [random.randrange(-2, 3) for _ in range(d)]
        while len(a) < 2*n - 1: a.append(sum(ci*ai for ci, ai in zip(c, a[-d:])))
        for _ in range(random.randrange(0, 3)): a[random.randrange(2*n - 1)] += random.randrange(1, 3)
    elif kind == 2: a = [0]*(2*n - 1); a[random.randrange(2*n - 1)] = 1; a[random.randrange(2*n - 1)] += random.randrange(0, 2)
    else: a = [2**random.randrange(0, 3)*(i % 3 + 1) for i in range(2*n - 1)]
    tall = [[a[i + j] for i in range(r)] for j in range(2*n - r)]
    if rank(tall) < r: continue
    tested += 1
    sq = [[a[i + j] for i in range(n)] for j in range(n)]
    if rank(sq) < r: viol += 1
    if rank([[a[i + j] for i in range(r)] for j in range(n)]) < r: nr_drop += 1
print("Hankel lemma: %d sequences with a full-rank tall block ; square of rank below r: %d ; cases where the n by r block (rows deleted) has rank below r: %d" % (tested, viol, nr_drop))
