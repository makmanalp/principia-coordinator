#!/usr/bin/env python3
"""Cell 3: structural Mark on the never-t of the (2,18) families of nodes 2143 and 2526.  Dingus75, stdlib, exact integers.
Reuses (ours): ../k16-challenge/pick.py (selector), ../k16-challenge/keep.py (catalogue reader, part before FAM),
../sieve2k-sweep/packets.py (Used), lib.py + the pool files of ../sieve2k-sweep (floor pools), the clock test of cover.py.
Landed definitions used (text read, nothing built):
  Mark c = OwnOne c and exists h: Guard h, Residual h, h%8 = 7, terminal h c, stock(parent h) <= stock c   (Row314CostlyTerminalLift.Costly)
  terminal h c = pick(h/8) = some z, Used z.index z.parameter c, c <= z.claim.fee * parent h                (Row314CostedPointed)
  Residual h = Tight Shield Keep h, h%32768 != 20871, not Six h, not Paid(oldWeight) h, not Extra h;  h%8 = 7 branch of Tight: Keep(parent h)
  Keep b <-> Foot b or LowDonors b or (b = parent(127+288u), Foot(parent(226+512u))) or Image(Foot or LowDonors) b   (protected_five_iff)
  Foot b = exists CompanionBook list, gate g in it, b = g.constant mod g.slope    (Row314FootRank.Foot: a pure congruence, exact here)
  Guard = Live314; OwnOne b = b%576 = 82 and b%147456 != 65170; Six: six explicit progressions.
EVALUATED: everything above except  not Paid(oldWeight) h  and  not Extra h (only its explicit ray H is tested).  "structural Mark" = the rest.
Keep is bracketed: EXACT lower set = Foot, 127 ray, Image Foot;  SUPERSET = keep.py's (all Foot lists, Cheap, Interior, Direct, congruences only).
Usage: python3 -I mark18.py LEDGER_DIR KEEP_LEAN_DIR [PER_CLASS]"""
import sys, os, re, gzip
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'k16-challenge')); sys.path.insert(0, os.path.join(here, '..', 'sieve2k-sweep'))
import pick as PK, packets as PA
from lib import labels
LED, KD = sys.argv[1], sys.argv[2]; PER = int(sys.argv[3]) if len(sys.argv) > 3 else 300
src = open(os.path.join(here, '..', 'k16-challenge', 'keep.py')).read().split('\nFAM = ')[0]
G = {}; sys.argv = ['keep.py', KD]
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()): exec(compile(src, 'keep.py', 'exec'), G)
comp = set(re.findall(r'\| of\w+ : CompanionBook (\w+)', open(os.path.join(KD, 'Row314FootData.lean')).read()))
CATS = G['CAT']; CATX = {'Foot': [g for g in CATS['Foot'] if g[0] in comp], 'Cheap': [], 'Interior': [], 'Direct': []}
print('Foot: %d CompanionBook lists of %d Foot lists; %d of %d gates' % (len(comp), len({g[0] for g in CATS['Foot']}), len(CATX['Foot']), len(CATS['Foot'])))
def classes(o, s, exact):
    G['CAT'] = CATX if exact else CATS
    return sorted({(h[4], h[3]) for h in G['keep_superset'](o, s)}), G['keep_superset'](o, s)
S = PK.load(LED); H, PG = PA.load(LED)
def six(h): return any(h >= a and (h - a) % m == 0 for a, m in ((226, 512), (307, 2048), (4775, 8192), (6661, 9216), (3921, 20736), (937, 73728)))
def live314(h):
    b = 82 + 288 * h
    if (46 + 162 * h) % 64 == 0 or (56 + 216 * h) % 128 == 0: return False
    g = 0
    while 4 ** (g + 11) <= 3 * b:
        q, r = divmod(3 * b - 278, 4 ** (g + 11))
        if r == 0 and (3 ** (g + 8) * q) % 32 == 19: return False
        g += 1
    return True
def Hray(b):
    q, r = divmod(b - 8683214126995215154, 398899581594900627456)
    return r == 0 and q >= 29990 and (q - 29990) % 131072 == 0
def never(L, nc, t):
    """clock test of cover.py for one integer t: True iff the arms are never joined (no leaf of any depth contains t)"""
    v = [a + 3 ** k * t for a, k, c in L]; kk = [k for a, k, c in L]; par = list(range(nc)); clock = [None] * len(L); d = 0
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    while True:
        seen = {}
        for i in range(len(L)):
            j = seen.setdefault((v[i], kk[i]), i)
            if j != i:
                a, b = find(L[i][2]), find(L[j][2])
                if a != b: par[a] = b
            if v[i] == 1 and clock[i] is None: clock[i] = 2 * kk[i] - d
        if find(0) == find(1): return False
        if all(c is not None for c in clock): return True
        for i in range(len(L)):
            if v[i] & 1: v[i] = (3 * v[i] + 1) >> 1; kk[i] += 1
            else: v[i] >>= 1
        d += 1
def joined_by(L, nc, t, D):
    """True iff at the integer t (< 2^D) the arms are joined by (value, exponent) equalities within D shortcut steps"""
    assert t < 2 ** D
    v = [a + 3 ** k * t for a, k, c in L]; kk = [k for a, k, c in L]; par = list(range(nc))
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for d in range(D + 1):
        seen = {}
        for i in range(len(L)):
            j = seen.setdefault((v[i], kk[i]), i)
            if j != i:
                a, b = find(L[i][2]), find(L[j][2])
                if a != b: par[a] = b
        if find(0) == find(1): return True
        for i in range(len(L)):
            if v[i] & 1: v[i] = (3 * v[i] + 1) >> 1; kk[i] += 1
            else: v[i] >>= 1
    return False
FAM = {'n2143': (2143, 541234, 1119744, 189174935314, 391378894848), 'n2526': (2526, 21597490, 35831808, 1791382286098, 2972033482752)}
for name, (node, OA, OS, BA, BS) in FAM.items():
    print('== %s: owner %d + %d t, buyer %d + %d t' % (name, OA, OS, BA, BS))
    pc = PK.pick(S, (OA - 2098) // 2304, OS // 2304)
    print('  pick on the whole owner progression: %s' % ['t=%d+%dj -> node %d, z=%d+%dj' % p for p in pc])
    assert len(pc) == 1 and pc[0][:2] == ((OA - 2098) // 2304, OS // 2304); _, _, i, z0, z1 = pc[0]
    ts = list(PA.terminals(H, PG, i, z0, z1)); hit = [p for p, c in ts if c == (BA, BS)]
    fee = S[0][i][2]
    print('  selected node %d (raw node %d): %d Used terminal forms, buyer is terminal %s; fee bound B <= fee*parent h for all t: %s' % (i, node, len(ts), hit, BA <= fee * OA and BS <= fee * OS))
    pool = [(int(w[1]), int(w[2])) for w in (l.split('\t') for l in open(os.path.join(here, '..', 'sieve2k-sweep', name + '.pool.tsv')) if not l.startswith('#'))]
    L, nc, idx = labels(BA, BS, pool)
    nev = [int(l.split('\t')[0]) for l in gzip.open(os.path.join(here, '..', 'sieve2k-sweep', name + '_floor.cover.tsv.gz'), 'rt') if '\tnever' in l]
    assert all(never(L, nc, t) for t in nev[:40]) and not never(L, nc, 1)        # my clock test = the sweep file
    cx, hx = classes(OA, OS, True); cs, hs = classes(OA, OS, False)
    dens = lambda cl: sum(1.0 / m for m, r in cl)
    print('  Keep classes in t: EXACT lower set (Foot / 127 ray / Image Foot) %d classes, density <= %.5f; SUPERSET %d classes, density <= %.5f; smallest modulus %d' % (len(cx), dens(cx), len(cs), dens(cs), min(m for m, r in cs)))
    inx = lambda t: any(t % m == r for m, r in cx); ins = lambda t: any(t % m == r for m, r in cs)
    def struct(t):
        h = (OA + OS * t - 82) // 288; b = BA + BS * t
        return dict(h7=h % 8 == 7, guard=live314(h), n20871=h % 32768 != 20871, notsix=not six(h), ownone=b % 576 == 82 and b % 147456 != 65170, notH=not Hray(OA + OS * t))
    print('  floor-pool never-t below 30000 (sweep file): %d; in the Keep SUPERSET: %d %s; in the EXACT lower set: %d %s' % (len(nev), sum(map(ins, nev)), [t for t in nev if ins(t)][:8], sum(map(inx, nev)), [t for t in nev if inx(t)][:8]))
    for t in nev[:6]:
        st = struct(t)
        print('    t = %d: selected node %d at z = %d; owner %d; buyer %d; Keep superset %s -> structural Mark %s (other conjuncts: %s)' % (t, i, z0 + z1 * t, OA + OS * t, BA + BS * t, ins(t), ins(t) and all(st.values()), 'all hold' if all(st.values()) else st))
    # each exact Keep class t = r mod m: (a) inside a leaf of the SIEVE-pool forest (helpers Marked by unshielded_mark; valid for
    # a Middle owner too)?  class r mod 2^d is a leaf at depth d iff at the integer r mod 2^d the arms are joined within d steps.
    # (b) else: first never-t for the FLOOR pool (the largest same-owner pool, so never for every sub-pool), at most PER members.
    spool = [(int(w[1]), int(w[2])) for w in (l.split('\t') for l in open(os.path.join(here, '..', 'sieve2k-sweep', name + '.pool.tsv')) if not l.startswith('#')) if int(w[5]) == 0]
    Ls, ncs, _ = labels(BA, BS, spool)
    leaf = []; found = []; und = []; tried = 0
    for m, r in cx:
        e = (m & -m).bit_length() - 1
        d = next((d for d in range(1, e + 1) if joined_by(Ls, ncs, r % 2 ** d, d)), None)
        if d is not None: leaf.append((m, r, d)); continue
        for j in range(PER):
            t = r + m * j; tried += 1
            if never(L, nc, t): found.append((t, m, r, j)); break
        else: und.append((m, r))
    found.sort()
    assert all(not never(L, nc, r + m * j) for m, r, d in leaf for j in range(5))
    print('  EXACT Keep classes: %d; inside one leaf of the sieve-pool forest (%d helpers): %d (leaf depths %s); with a never-t for the floor pool (%d helpers): %d (%d clock tests, largest member index needed %d); undecided: %d %s'
          % (len(cx), len(spool), len(leaf), sorted({d for m, r, d in leaf}), len(pool), len(found), tried, max(j for t, m, r, j in found), len(und), und[:4]))
    print('    density in t: covered by a leaf %.5f, blocked %.5f, undecided %.5f' % (dens([(m, r) for m, r, d in leaf]), dens([(m, r) for t, m, r, j in found]), dens(und)))
    for t, m, r, j in found[:3]:
        st = struct(t); lab = [h[:3] for h in hx if (h[4], h[3]) == (m, r)]
        print('    never-t t = %d (class %d mod %d, %s): node %d at z = %d, owner %d, buyer %d; structural conjuncts: %s' % (t, r, m, lab[0], i, z0 + z1 * t, OA + OS * t, BA + BS * t, 'all hold' if all(st.values()) else st))
    print('    of these %d never-t, all other structural conjuncts hold at %d' % (len(found), sum(1 for t, m, r, j in found if all(struct(t).values()))))
    for m, r, d in leaf[:2]: print('    covered class example: t = %d mod %d lies in the leaf t = %d mod 2^%d' % (r, m, r % 2 ** d, d))
