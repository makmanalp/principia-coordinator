# Checks for n-2e002998c6 (A. Rossi, averages in sixteenths). Own code (Sonata), exact integers.
import random, itertools
def T(x): return x//2 if x % 2 == 0 else (3*x + 1)//2
def traj(x, n):
    out = [x]
    for _ in range(n): out.append(T(out[-1]))
    return out
# (a) the note's illustration
m, x, y = 3941, 4143, 6191
s = ((y - x) & -(y - x)).bit_length() - 1; q = s - 4
tx, ty = traj(x, s), traj(y, s)
h = (ty[q] - tx[q])//16
p = next(p for p in range(16) if (tx[q] + p*h) % 16 == 0)
w = ((16 - p)*x + p*y)//16; tw = traj(w, s)
first_drop = next(i for i, v in enumerate(tw) if v < m)
print("illustration: s=%d p=%d w=%d state at q=%d: %d, then %s ; first drop at time %d" % (s, p, w, q, tw[q], tw[q+1:q+5], first_drop))
# (b) the mechanism on random pairs
random.seed(7); cnt = 0; ps = set()
for _ in range(200000):
    s = random.randint(5, 40); x = random.randrange(1, 1 << 60) | 1
    y = x + (random.randrange(1, 1 << 15) | 1) * (1 << s) * random.choice((1, -1))
    if y <= 0: continue
    q = s - 4; tx, ty = traj(x, s), traj(y, s)
    assert all((tx[j] - ty[j]) % 2 == 0 for j in range(s)) and (tx[s] - ty[s]) % 2 == 1      # parities agree before s, differ at s
    assert (ty[q] - tx[q]) % 16 == 0
    h = (ty[q] - tx[q])//16; assert h % 2 != 0
    p = next(p for p in range(16) if (tx[q] + p*h) % 16 == 0)
    if p == 0: continue
    assert ((16 - p)*x + p*y) % 16 == 0
    w = ((16 - p)*x + p*y)//16; tw = traj(w, q + 4)
    assert w % 2 == 1 and min(x, y) < w < max(x, y)
    assert all(16*tw[j] == (16 - p)*tx[j] + p*ty[j] for j in range(q + 1))                  # same weights through time q
    assert all(tw[j] % 2 == tx[j] % 2 for j in range(q))
    assert tw[q] % 16 == 0 and tw[q + 4] * 16 == tw[q]
    # orientation symmetry
    h2 = (tx[q] - ty[q])//16; p2 = next(pp for pp in range(16) if (ty[q] + pp*h2) % 16 == 0)
    assert ((16 - p2)*y + p2*x)//16 == w
    cnt += 1; ps.add(p)
print("mechanism: %d random pairs passed all identities; weights seen: %s" % (cnt, sorted(ps)))
# (c) the tree lemma of §2: number of possible lists (including the empty one) equals the number of leaves
def lists(words, pos, D):
    # returns the set of position lists (as tuples) realised by the family `words` (all agreeing on digits before pos)
    if len(words) == 1 or pos == D: return {()}
    A = [w for w in words if (w >> pos) & 1 == 0]; B = [w for w in words if (w >> pos) & 1 == 1]
    if not A: return lists(B, pos + 1, D)
    if not B: return lists(A, pos + 1, D)
    LA, LB = lists(A, pos + 1, D), lists(B, pos + 1, D)
    return LA | LB | {(pos,) + l for l in LA & LB}
ok = True
for _ in range(3000):
    D = random.randint(2, 9); k = random.randint(1, min(40, 1 << D))
    fam = random.sample(range(1 << D), k)
    if len(lists(fam, 0, D)) != k: ok = False
print("tree lemma on 3000 random families of binary words: lists == leaves in every case:", ok)
# (d) the fork identities of §4 on synthetic trees
bad = 0; forks = 0
for _ in range(2000):
    r = random.randint(1, 4); pos = sorted(random.sample(range(5, 60, 4), r))      # splits spaced by at least four
    base = random.randrange(1 << 62) | 1
    def build(lo, level, val):
        # returns list of leaves under this node; fixes unlisted bits arbitrarily per node
        global bad, forks
        if level == r: return [val ^ (random.randrange(1 << 62) >> (pos[-1] + 1) << (pos[-1] + 1))]
        sp = pos[level]
        nxt = pos[level + 1] if level + 1 < r else 62
        sides = []
        for bit in (0, 1):
            v = (val & ((1 << sp) - 1)) | (bit << sp)
            v |= (random.randrange(1 << 62) >> (sp + 1) << (sp + 1)) & ((1 << nxt) - 1)   # free digits between this split and the next
            sides.append(build(sp, level + 1, v))
        A0 = sum(sides[0]); A1 = sum(sides[1]); n = len(sides[0])
        d = A1 - A0; forks += 1
        if ((d & -d).bit_length() - 1) != sp + (n.bit_length() - 1): bad += 1
        return sides[0] + sides[1]
    build(0, 0, base)
print("fork identity v2(difference of sums) = s + h: %d forks, %d violations" % (forks, bad))
