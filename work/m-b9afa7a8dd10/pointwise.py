# Own pointwise check with exact integers: for a concrete R, are B(R) and 9B(R)-1 joined by
# ordinary shortcut orbits plus the links f(R) ~ 9f(R)-1 over the 5135 helpers, each with f(R) < 2^30*B(R)?
import sys, json, random
B0, B1 = 27023769890578, 21134460321792
t, m, cols = json.load(open(sys.argv[1]))
H = [(d + (2**i*3**j*B0)//B1, 2**i*3**j) for i, j, d, _ in zip(*cols)]
def check(R, steps):
    B = B0 + B1*R
    vals = [B, 9*B-1]; links = []
    for a, s in H:
        f = a + s*R
        assert 0 < f < 2**30*B and f % 9 == 1 and f % 2304 == 2098 and f % 9437184 != 6010930
        links.append((len(vals), len(vals)+1)); vals += [f, 9*f-1]
    par = list(range(len(vals)))
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for x, y in links: par[find(x)] = find(y)
    seen = {}
    for i, v in enumerate(vals):
        for _ in range(steps):
            j = seen.get(v)
            if j is None: seen[v] = i
            else:
                a_, b_ = find(i), find(j)
                if a_ != b_: par[a_] = b_
                if j != i: break
            v = (3*v+1)//2 if v & 1 else v//2
    return find(0) == find(1)
random.seed(20261212)
Rs = list(range(0, 12)) + [random.getrandbits(60) for _ in range(4)]
deep = [int(x) for x in sys.argv[2:]]
for r in deep: Rs += [r, r + (1 << 47) * random.getrandbits(20)]
bad = [R for R in Rs if not check(R, 160)]
print('tested', len(Rs), 'values of R; not joined within 160 shortcut steps:', bad)
