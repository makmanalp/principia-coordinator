"""Independent replay of anton's Bottom-interval certificates (n-bcad0ea3fb).

Stdlib only, exact integers. Written from the README as a format spec; imports and runs
nothing from the archive.  Usage:
    python3 -I replay.py FILE.json [--samples K] [--cover N] [--mutate KIND] [--seed S]
--mutate KIND (negative controls): 'const' (perturb one helper constant), 'modulus'
(perturb one row modulus), 'drop' (drop one row), 'stop' (perturb a stop intercept).

Symbolic check: a form is (X, S) meaning X + S*t, t >= 0.  One shortcut step is affine on
the whole progression iff S is even (then every member has the parity of X).  norm(form)
applies such steps while S is even; it stops at the first odd S (parity of members no
longer fixed).  P shortcut-invariant => P(F(t)) = P(norm(F)(t)) for every t.
"""
import sys, json, random, hashlib
from fractions import Fraction
from math import gcd
from collections import Counter, defaultdict

BOTTOM = ((244, 288), (82, 288), (91, 144))


def T(n):
    return (3 * n + 1) // 2 if n & 1 else n // 2


def norm(F):
    X, S = F
    if not (X > 0 and S > 0):
        raise AssertionError('nonpositive form %r' % (F,))
    k = 0
    while S % 2 == 0:
        if X % 2:
            X, S = (3 * X + 1) // 2, (3 * S) // 2
        else:
            X, S = X // 2, S // 2
        k += 1
    return (X, S), k


def at(F, t):
    return F[0] + F[1] * t


MASKS = {1: ((244, 288),), 3: ((244, 288), (91, 144))}
ALLOWED = [BOTTOM]  # set per file from the optional 'mask' field


def bottom_uniform(C):
    c, d = C
    return any(c % M == r and d % M == 0 for r, M in ALLOWED[0])


def check_row(R, row, counts, stats):
    (a, b), proof = row
    assert type(a) is int and type(b) is int
    assert 0 < a < b and a % 4 == 3 and b % 4 == 0, 'row form'
    nF = (a, b)
    lab, _ = norm(nF)
    known = {lab: ('start',)}
    s0 = proof[0]
    assert s0[1] == 0 and s0[2][0] == 'start' and tuple(s0[0]) == lab, 'start label'
    steps = []
    for v, side, (why, src, gate) in proof[1:-1]:
        assert side == 0
        end = tuple(v)
        start = tuple(src)
        assert start in known, 'source not yet known'
        if why == 'hop':
            C = tuple(gate)
            c, d = C
            assert type(c) is int and type(d) is int
            assert 0 < c < R * a and 0 < d <= R * b, 'helper size'
            assert bottom_uniform(C), 'helper not uniformly in allowed classes'
            assert c % 9 == 1 and d % 9 == 0
            lc, _ = norm(C)
            l9, _ = norm((9 * c - 1, 9 * d))
            assert {lc, l9} == {start, end} and lc != l9, 'hop labels'
            stats['ratio'] = max(stats['ratio'], Fraction(c, a), Fraction(d, b))
            stats['cratio'] = max(stats['cratio'], Fraction(c, a))
            stats['dratio'] = max(stats['dratio'], Fraction(d, b))
            stats['prof'][next(r for r, M in BOTTOM if c % M == r)] += 1
            counts['hops'] += 1
            steps.append(('hop', start, end, C))
        elif why in (1, 2):
            h = why
            assert gate == 0
            outer = (9 * start[0] + 4 * h, 9 * start[1])
            assert outer in known, 'fork outer label unknown'
            assert end == (3 * start[0] + h, 3 * start[1]), 'fork middle'
            counts['fork%d' % h] += 1
            steps.append(('fork', h, start, end))
        else:
            raise AssertionError('unknown deduction %r' % (why,))
        known[end] = steps[-1]
    v, side, (why, src, y) = proof[-1]
    assert side == 1 and why == 'stop' and src is None
    yF = tuple(y)
    u, w = yF
    assert 0 < u < a and 0 < w <= b, 'stop size'
    ly, _ = norm(yF)
    assert ly == tuple(v) and ly in known, 'stop label'
    counts['rows'] += 1
    counts['longest'] = max(counts['longest'], len(proof) - 2)
    return steps, yF, lab


def pointwise(R, row, steps, yF, lab, t):
    """Check the row on the single member n = a + b t with plain integer iteration."""
    (a, b), _ = row
    n = a + b * t
    labk = norm((a, b))[1]
    x = n
    for _ in range(labk):
        x = T(x)
    assert x == at(lab, t)
    for st in steps:
        if st[0] == 'hop':
            _, s, e, C = st
            Cv = at(C, t)
            assert 0 < Cv < R * n and Cv % 9 == 1
            assert any(Cv % M == r for r, M in ALLOWED[0])
            for base, F in ((Cv, norm(C)), (9 * Cv - 1, norm((9 * C[0] - 1, 9 * C[1])))):
                z = base
                for _ in range(F[1]):
                    z = T(z)
                assert z == at(F[0], t)
        else:
            _, h, s, e = st
            m = at(s, t)
            trip = [m, 3 * m + h, 9 * m + 4 * h]
            # the middle merges with an outer value at a common clock
            for k in range(10 ** 4):
                if trip[1] == trip[0] or trip[1] == trip[2]:
                    break
                trip = [T(z) for z in trip]
            else:
                raise AssertionError('fork no merge')
    yv = at(yF, t)
    assert 0 < yv < n
    ly, k = norm(yF)
    z = yv
    for _ in range(k):
        z = T(z)
    assert z == at(ly, t)


def partition_checks(rows, plan, cover):
    cells = [tuple(r[0]) for r in rows]
    assert len(set(cells)) == len(cells), 'duplicate row'
    # (i) density sum exactly 1/4 (relative density 1 inside 3 mod 4)
    tot = sum((Fraction(1, b) for a, b in cells), Fraction())
    kraft_ok = (tot == Fraction(1, 4))
    # moduli are 4 * 2^i * 3^j
    for a, b in cells:
        q = b // 4
        while q % 2 == 0:
            q //= 2
        while q % 3 == 0:
            q //= 3
        assert q == 1 and b % 4 == 0, 'modulus not 4*2^i*3^j'
    # (ii) full pairwise disjointness: a1 + b1 s = a2 + b2 t solvable iff a1 = a2 mod gcd(b1,b2)
    byb = defaultdict(set)
    for a, b in cells:
        byb[b].add(a)
    mods = sorted(byb)
    clash = 0
    for i, b1 in enumerate(mods):
        for b2 in mods[i:]:
            g = gcd(b1, b2)
            if b1 == b2:
                continue  # same modulus: distinct residues < b already
            r1 = {x % g for x in byb[b1]}
            r2 = {x % g for x in byb[b2]}
            clash += len(r1 & r2)
    disjoint_ok = (clash == 0)
    # (iii) own rebuild of the plan tree (ternary/binary splits from (3,4))
    tree_ok = None
    if plan is not None:
        left = set(cells)
        stack = [(3, 4, 0)]
        ok = True
        while stack:
            a, b, j = stack.pop()
            if (a, b) in left:
                left.discard((a, b))
                continue
            if j >= len(plan):
                ok = False
                break
            m = int(plan[j])
            stack.extend((a + i * b, m * b, j + 1) for i in range(m))
        tree_ok = ok and not left
    # (iv) empirical: each n = 3 mod 4, n <= cover, in exactly one row
    multi = 0
    for n in range(3, cover + 1, 4):
        hits = sum(1 for b in mods if (n % b) in byb[b] and n >= (n % b))
        if hits != 1:
            multi += 1
    return dict(kraft=kraft_ok, density=str(tot), disjoint=disjoint_ok, pair_clashes=clash,
                tree=tree_ok, cover_bad=multi, moduli=len(mods))


def main():
    args = sys.argv[1:]
    path = args[0]
    opt = dict(zip(args[1::2], args[2::2]))
    samples = int(opt.get('--samples', '3'))
    cover = int(opt.get('--cover', '1000000'))
    mut = opt.get('--mutate')
    rng = random.Random(int(opt.get('--seed', '1')))
    raw = open(path, 'rb').read()
    data = json.loads(raw)
    R = data['rate']
    rows = data['leaves']
    assert not data['frontier']
    if mut == 'mask1':
        data['mask'] = 1  # relabel: helpers outside mask 1 must now be refused
    if 'mask' in data:
        ALLOWED[0] = MASKS[data['mask']]
    if mut == 'const':
        for r in rows:
            for st in r[1][1:-1]:
                if st[2][0] == 'hop':
                    st[2][2][0] += 288  # stays Bottom, changes the helper
                    break
            else:
                continue
            break
    elif mut == 'modulus':
        rows[100][0][1] *= 2
    elif mut == 'drop':
        rows.pop(len(rows) // 2)
    elif mut == 'overlap':
        a0, b0 = rows[5][0]
        rows.append([[a0 + b0, 2 * b0], rows[5][1]])
    elif mut == 'stop':
        rows[0][1][-1][2][2][0] += 4
    counts = Counter()
    stats = {'ratio': Fraction(0), 'cratio': Fraction(0), 'dratio': Fraction(0), 'prof': Counter()}
    fails = []
    for i, row in enumerate(rows):
        try:
            steps, yF, lab = check_row(R, row, counts, stats)
            ts = [0, 1, 2, 3] + [rng.getrandbits(64) for _ in range(samples)] + \
                 [rng.getrandbits(200) for _ in range(samples)]
            for t in ts:
                pointwise(R, row, steps, yF, lab, t)
                counts['members'] += 1
        except AssertionError as e:
            fails.append((i, str(e)))
    part = partition_checks(rows, data.get('plan'), cover)
    ok = not fails and part['kraft'] and part['disjoint'] and part['tree'] and part['cover_bad'] == 0
    print(json.dumps(dict(file=path, mask=data.get('mask'), allowed=ALLOWED[0], sha256=hashlib.sha256(raw).hexdigest(), mutate=mut, R=R,
                          counts=dict(counts), max_ratio=str(stats['ratio']),
                          max_c_over_a=float(stats['cratio']), max_d_over_b=str(stats['dratio']), c_lt_Ra_strict=stats['cratio'] < R, helpers_by_profile=dict(stats['prof']), partition=part,
                          row_failures=len(fails), first_failures=fails[:3],
                          VERDICT='ACCEPT' if ok else 'REJECT')))


if __name__ == '__main__':
    main()
