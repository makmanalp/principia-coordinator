"""Anatomy of the open bush below a checkpoint: per depth, open nodes by number of open children, and the buyer pair
state (m, delta) (z = 3^m y + delta, y,z = the two arms after equal clocks) of each open node.
Usage: python3 -I bush.py LEAVES A S CDEPTH CRESIDUE [FROMDEPTH]"""
import sys, collections
A, S, cd, cr = map(int, sys.argv[2:6]); fd = int(sys.argv[6]) if len(sys.argv) > 6 else cd
below = [tuple(map(int, l.split())) for l in open(sys.argv[1])]
below = [(r, d) for r, d in below if d > cd and r % (1 << cd) == cr]
dmax = max(d for _, d in below)
op = [None] * (dmax + 1)
for j in range(cd, dmax): op[j] = {r % (1 << j) for r, d in below if d > j}
def norm(a, s):
    c = 0
    while s % 2 == 0:
        if a % 2: a, s = 3*a+1, 3*s
        a //= 2; s //= 2; c += 1
    k = 0
    while s % 3 == 0: s //= 3; k += 1
    assert s == 1
    return a, k, c
def state(res, depth):
    y = norm(A, S); z = norm(9*A-1, 9*S); assert y[2] == z[2]
    y, z = y[:2], z[:2]; wy = []; wz = []
    for d in range(depth):
        b = (res >> d) & 1
        out = []
        for (x, k), w in ((y, wy), (z, wz)):
            v = x + 3**k if b else x
            if v & 1: out.append(((3*v+1) >> 1, k+1)); w.append("1")
            else: out.append((v >> 1, k)); w.append("0")
        y, z = out
    m = z[1] - y[1]
    dl = z[0] - 3**m * y[0] if m >= 0 else y[0] - 3**(-m) * z[0]
    return m, dl, "".join(wy), "".join(wz)
if __name__ == "__main__":
    for j in range(fd, dmax):
        nodes = sorted(op[j]); cnt = collections.Counter()
        for r in nodes:
            c = sum(1 for b in (0, 1) if j + 1 < dmax and (r | (b << j)) in op[j+1]); cnt[c] += 1
        print("depth %d: %d open; open children 0/1/2: %d/%d/%d" % (j, len(nodes), cnt[0], cnt[1], cnt[2]))
        sts = collections.Counter()
        for r in nodes:
            m, dl, wy, wz = state(r, j); sts[(m, dl)] += 1
        print("    states (m,delta):count ", " ".join("(%d,%d):%d" % (m, dl, c) for (m, dl), c in sorted(sts.items())))
