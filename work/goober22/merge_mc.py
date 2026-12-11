"""Same-clock merger time of the two arms (B, 9B-1) for H1 parents B = 82+576q.
Sampling = Haar measure on 2-adic digits (random 3000-bit q), clocks up to N=1500, so no orbit gets near 1.
Classes: 'all' = every even h; others = top R1 gate classes B = r mod 663552 (n-6c3d1cf737).
Prints the unmerged fraction u(N) at checkpoints. Exact integers; sampling error ~ 1/sqrt(samples)."""
import random, sys
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
NS = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
CK = [10, 20, 50, 100, 200, 400, 800, 1500]
def T(n): return n >> 1 if n & 1 == 0 else (3 * n + 1) >> 1
def mt(B, N=1500):
    x, y = B, 9 * B - 1
    for t in range(N + 1):
        if x == y: return t
        x, y = T(x), T(y)
    return None
def run(name, gen):
    ts = [mt(gen()) for _ in range(NS)]
    row = [sum(1 for t in ts if t is None or t > c) / NS for c in CK]
    print(name.ljust(22), ' '.join('%.4f' % r for r in row), flush=True)
print('class'.ljust(22), ' '.join(('N=%d' % c).rjust(6) for c in CK))
run('all H1 (82 mod 576)', lambda: 82 + 576 * random.getrandbits(3000))
for r in (157330, 599698, 304786, 525970):
    assert r % 576 == 82
    run('B=%d mod 663552' % r, lambda r=r: r + 663552 * random.getrandbits(3000))
