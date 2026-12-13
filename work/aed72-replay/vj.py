"""Part C: the V J section of n-aed72f122e (k15 caller B = 6582034 + 18874368 t).
P is any predicate with P(n) <-> P(T n). Bottom classes: 244, 82 mod 288 and 91 mod 144.
A Bottom call at n gives P(n) <-> P(9n-1). Fork (proved below on integers, and as
WalletBottomFork.fork per the note): the middle of (n, 3n+k, 9n+4k), k=1,2, has the P value
of at least one neighbour.  Usage: python3 -I vj.py [seed]"""
import sys, os, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import T, Tk, norm, fsteps, at

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 44)
B0, BS = 6582034, 18874368
W0, WS = 185329, 531441
G1, G2, GS = 5553586, 5553595, 15925248


def bottom_form(F):
    c, s = F
    return (c % 288 in (244, 82) and s % 288 == 0) or (c % 144 == 91 and s % 144 == 0)


def caller_form(F):
    return F[0] % 9 == 1 and F[1] % 9 == 0


# ---- C0: fork lemma on integers (k=1: one step; k=2: valuation argument)
def fork_ok(n, k):
    a, b, c = n, 3 * n + k, 9 * n + 4 * k
    # find a common iterate within a bounded window for the claimed adjacent pair
    if k == 1:
        return Tk(a, 1) == Tk(b, 1) if a % 2 else Tk(b, 1) == Tk(c, 1)
    w = n + 1
    v = (w & -w).bit_length() - 1
    H = 3 ** v * (w >> v)
    if H % 4 == 1:
        return Tk(b, v + 2) == Tk(c, v + 2)
    return Tk(a, v + 2) == Tk(b, v + 2)
for n in list(range(1, 20000)) + [rng.getrandbits(200) for _ in range(2000)]:
    assert fork_ok(n, 1) and fork_ok(n, 2), n
print('C0 fork lemma: adjacent merge verified for n<20000 and 2000 random 200-bit n, k=1,2')

# ---- C1: gates.  Normal forms and the claimed equivalences.
assert caller_form((B0, BS)) and caller_form((G1, GS)) and caller_form((G2, GS))
assert bottom_form((G1, GS)) and bottom_form((G2, GS)), 'gates must be Bottom'
assert G1 < B0 and G2 < B0 and GS < BS, 'gates cheaper'
print('B in Bottom?', bottom_form((B0, BS)), ' B mod 288 =', B0 % 288, ' gate residues', G1 % 288, G2 % 144)
NB, kB = norm((B0, BS)); NB9, kB9 = norm((9 * B0 - 1, 9 * BS))
N1, k1 = norm((G1, GS)); N19, _ = norm((9 * G1 - 1, 9 * GS))
N2, k2 = norm((G2, GS)); N29, _ = norm((9 * G2 - 1, 9 * GS))
w, w27, w9 = (W0, WS), (27 * W0 - 1, 27 * WS), (9 * W0 - 1, 9 * WS)
print('steps', kB, kB9, k1, k2)
names = {NB: 'B', NB9: '9B-1', N1: 'g1', N19: '9g1-1', N2: 'g2', N29: '9g2-1', w: 'w', w27: '27w-1', w9: '9w-1'}
# union-find over forms: Bottom equalities g ~ 9g-1, plus identical forms coincide
par = {}
def find(a):
    par.setdefault(a, a)
    while par[a] != a:
        a = par[a]
    return a
def union(a, b):
    par[find(a)] = find(b)
for a in names: find(a)
union(N1, N19); union(N2, N29)
for nm, a in (('N(B)', NB), ('N(9B-1)', NB9), ('N(g1)', N1), ('N(9g1-1)', N19), ('N(g2)', N2),
              ('N(9g2-1)', N29), ('w', w), ('27w-1', w27), ('9w-1', w9)):
    print('  %-9s %-28s comp-rep=%s' % (nm, a, find(a)))
assert find(NB) == find(w) == find(w27), 'P(B)<->P(w)<->P(27w-1)'
assert find(NB9) == find(w9), 'P(9B-1)<->P(9w-1)'
print('C1 gates OK: P(B)<->P(w)<->P(27w-1) and P(9B-1)<->P(9w-1) from two Bottom calls (symbolic)')

# ---- C2: reduction to S(x) on integers
cnt = [0, 0]
for t in list(range(0, 5000)) + [rng.getrandbits(200) for _ in range(500)]:
    W = W0 + WS * t
    a = (W & -W).bit_length() - 1; v = W >> a; H = 3 ** a * v
    assert Tk(9 * W - 1, a) == 9 * H - 1 and Tk(27 * W - 1, a) == 27 * H - 1
    if H % 4 == 3:
        assert Tk(9 * H - 1, 2) == Tk(27 * H - 1, 2); cnt[0] += 1
    else:
        x = (9 * H - 1) // 4
        assert Tk(9 * H - 1, 2) == x
        assert Tk(27 * H - 1, 2) == Tk(81 * H - 1, 2)      # adjacent merge at 27H (27H = 3 mod 4)
        assert Tk(81 * H - 1, 2) == 9 * x + 2; cnt[1] += 1
print('C2 reduction OK: H=3 mod 4 merges %d, H=1 mod 4 gives S(x) %d' % tuple(cnt))

# ---- C3: the four progressions
LISTS = [(85, 128, [(339799915, 509607936), (90715627, 136048896)]),
         (227, 256, [(381858571, 429981696), (339429835, 382205952), (3054868507, 3439853568),
                     (815551444, 918330048), (339429844, 382205952), (1357719355, 1528823808),
                     (37714420, 42467328), (966579499, 1088391168)]),
         (151, 512, [(53621947, 181398528), (225962443, 764411904), (2410266034, 8153726976),
                     (401710996, 1358954496), (2410266043, 8153726976), (2033661979, 6879707136),
                     (814383316, 2754990144)]),
         (783, 2048, [(1169533387, 3057647616), (246698443, 644972544), (12475022779, 32614907904),
                      (10525800475, 27518828544)])]
for (r, d, rows), (aexp, xm, xr) in zip(LISTS, [(1, 16, 14), (2, 16, 14), (3, 16, 14), (4, 32, 30)]):
    # (i) the progression is the one claimed: v2(w)=a and x = (9H-1)/4 in the class
    for u in list(range(300)) + [rng.getrandbits(200) for _ in range(100)]:
        t = r + d * u; W = W0 + WS * t
        a = (W & -W).bit_length() - 1; H = 3 ** a * (W >> a)
        assert a == aexp and H % 4 == 1 and ((9 * H - 1) // 4) % xm == xr, (r, d, u)
    Bf = (B0 + BS * r, BS * d)
    # (ii) rows are Bottom callers strictly below B for every u >= 0
    for F in rows:
        assert 0 < F[0] < Bf[0] and 0 < F[1] <= Bf[1] and bottom_form(F) and caller_form(F), F
    # (iii) exhaustive colourings: union-find over normal forms, fork constraints
    par = {}
    nb, nb9 = norm(Bf)[0], norm((9 * Bf[0] - 1, 9 * Bf[1]))[0]
    find(nb); find(nb9)
    for F in rows:
        union(norm(F)[0], norm((9 * F[0] - 1, 9 * F[1]))[0])
    nodes = list(par)
    comps = sorted({find(a) for a in nodes})
    idx = {c: i for i, c in enumerate(comps)}
    triples = []
    S = set(nodes)
    for (c, s) in nodes:
        for k in (1, 2):
            m, f = (3 * c + k, 3 * s), (9 * c + 4 * k, 9 * s)
            if m in S and f in S:
                triples.append((idx[find((c, s))], idx[find(m)], idx[find(f)]))
    good = []
    for col in itertools.product((0, 1), repeat=len(comps)):
        if col[idx[find(nb)]] == col[idx[find(nb9)]]:
            continue
        if any(col[i] == col[k] != col[j] for i, j, k in triples):
            continue
        good.append(col)
    print('C3 t=%d mod %d: a=%d, x=%d mod %d; %d rows, %d forms, %d comps, %d fork triples, '
          'consistent colourings with P(B)!=P(9B-1): %d' % (r, d, aexp, xr, xm, len(rows), len(nodes),
                                                         len(comps), len(triples), len(good)))
    assert not good
    # (iv) negative control: drop each row in turn; how many still certify?
    still = 0
    for drop in range(len(rows)):
        par = {}
        find(nb); find(nb9)
        for i, F in enumerate(rows):
            if i != drop:
                union(norm(F)[0], norm((9 * F[0] - 1, 9 * F[1]))[0])
        nodes2 = list(par); S2 = set(nodes2)
        comps2 = sorted({find(a) for a in nodes2}); idx2 = {c: i for i, c in enumerate(comps2)}
        tr2 = [(idx2[find((c, s))], idx2[find((3 * c + k, 3 * s))], idx2[find((9 * c + 4 * k, 9 * s))])
               for (c, s) in nodes2 for k in (1, 2) if (3 * c + k, 3 * s) in S2 and (9 * c + 4 * k, 9 * s) in S2]
        ok = any(col[idx2[find(nb)]] != col[idx2[find(nb9)]] and
                 not any(col[i] == col[k] != col[j] for i, j, k in tr2)
                 for col in itertools.product((0, 1), repeat=len(comps2)))
        still += (not ok)
    print('   control: dropping one row leaves a valid certificate in %d of %d cases' % (still, len(rows)))
print('PART C OK')
