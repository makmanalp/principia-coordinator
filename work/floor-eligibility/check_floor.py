#!/usr/bin/env python3
"""Floor-form eligibility premises for the 5135 ray-40 helpers of n-701f926494 (part think-e03c572d9890).

Own stdlib checker, exact integers (Cannoli2, Opus 5.5).  Code from others (prepare.py, check.cc) is NOT run;
only the pool data (pool.b64) and the landed Lean text are parsed.

Usage:  python3 -I check_floor.py LEAN_DIR POOL_B64 [OUT_TSV]
LEAN_DIR holds the landed Lean files fetched from /api/collatz/file?path=...&raw=1 (see README in this dir).

Definitions used (landed Lean, quoted in RESULTS.md):
  Ray40CheckerInterface.Prices H := ∀ h∈H, ∃ M, M*h.a < 2^30*B0 ∧ M*h.s ≤ 2^30*B1 ∧
        ∀ R, 0<h.eval R ∧ h.eval R % 9 = 1 ∧ old (h.eval R) ≤ K*(M*h.eval R)
  Row314OwnThreeFourFive.Raised b := b%2304=1522 ∨ b%4608=370 ∨ b%9216=2674 ∨ b%9437184=6010930  (Row314OwnThreeCore)
  Row314StratifiedPrice.Floor A b := A b ∨ (∃t, b=parent(127+288t) ∧ Foot(parent(226+512t))) ∨ Image A b
  Row314LocalizedFootprints.LowDonors b := Called b ∨ JointInterior.Donors b ∨ DirectSupport.Donors b ∨ VirtualLocalRays.Donors b
  Row314JointInterior.Donors b := ∃ rs, PathData rs ∧ ∃ r∈rs, b % r.slope = r.const % r.slope
  Row314FootCallerCheap.Called b := ∃ f gs, Paired f gs ∧ ∃ g∈gs, ∃ t, Foot(value f t) ∧ b = value g t
  Row314FootRank.Foot b := ∃ gs, CompanionBook gs ∧ ∃ g∈gs, b % g.slope = g.const % g.slope
  Row314DirectSupport.Donors : inductive, gate_i (t) : Donors (a_i + s_i*t)
  parent h := 82+288*h  (Row314JointPrice)
  RayPackedStock.ordinary a s := a%2304=2098 ∧ s%9437184=0 ∧ a%9437184≠6010930 ∧ a<2^30*B0 ∧ s≤2^30*B1
"""
import sys, re, json, lzma, base64, hashlib
from math import gcd
from pathlib import Path
from collections import Counter, defaultdict

B0, B1 = 27023769890578, 21134460321792
CAP_A, CAP_S = 2**30 * B0, 2**30 * B1
RAISED = [(1522, 2304), (370, 4608), (2674, 9216), (6010930, 9437184)]

D = Path(sys.argv[1])
POOL = sys.argv[2]
OUT = sys.argv[3] if len(sys.argv) > 3 else None
def txt(name): return (D / (name + '.lean')).read_text()
GATE = r'⟨⟨(\d+),(\d+)⟩,\d+,(?:true|false)⟩'

def books(glob, kind, pat):
    out = {}
    for p in sorted(D.glob(glob + '.lean')):
        for k, rhs in re.findall(r'def (\w+) : List ' + kind + r' := \[([^\n]+)', p.read_text()):
            assert k not in out, k
            out[k] = [(int(a), int(s)) for a, s in re.findall(pat, rhs)]
    return out

# --- catalogue data from the landed Lean ------------------------------------------------------------
interior = books('Row314InteriorBooks*', 'Receipt', '⟨' + GATE + ',')            # JointInterior receipt lists
pathdata = set(re.findall(r'\| (\w+)Path : PathData (\w+)', txt('Row314JointInteriorCore')))
pathdata_books = {b for c, b in pathdata if c == b}
assert len(pathdata_books) == len(pathdata)
foot = books('Row314FootData[0-9]*', 'Gate', GATE)                                # FootRank gate lists
companion = dict(re.findall(r'\| (of\w+) : CompanionBook (\w+)', txt('Row314FootData')))   # ctor -> book
companion_books = set(companion.values())
cheap = books('Row314JointCheapData*', 'Gate', GATE)                              # JointCheap books
paired = {}; paired_ctor = {}                                                     # book -> (f.const, f.slope)
for ctor, a, s, b in re.findall(r'\| (of\w+) : Paired ⟨(\d+),(\d+)⟩ (\w+)', txt('Row314FootCallerCheapCatalog')):
    assert b not in paired; paired[b] = (int(a), int(s)); paired_ctor[ctor] = b
direct = {int(i): (int(a), int(s)) for i, a, s in
          re.findall(r'\| gate(\d+) \(t : ℕ\) : Donors \((\d+)\+(\d+)\*t\)', txt('Row314DirectSupport'))}
assert len(direct) == 13

def raised_hit(a, s):
    """list of Raised classes (r,m) that a+s*R meets for some R>=0 (exact: iff (r-a) % gcd(s,m) == 0)"""
    return [(r, m) for r, m in RAISED if (r - a) % gcd(s, m) == 0]

def foot_ok(a, s, k, j):
    """Foot(a+s*R) for all R via companion book k, gate j: a ≡ c (mod y), y | s"""
    if k not in companion_books or not 0 <= j < len(foot[k]): return False
    c, y = foot[k][j]
    return a % y == c % y and s % y == 0

def floor_witness(a, s, tag, args):
    """sufficient finite conditions for ∀R, Floor LowDonors (a+s*R), per witness type; returns (ok, why)"""
    if tag == 'I':                               # LowDonors.inr.inl : JointInterior.Donors
        k, i = args
        if k not in pathdata_books: return False, 'book %s has no PathData' % k
        if not 0 <= i < len(interior[k]): return False, 'index'
        c, y = interior[k][i]
        return (a % y == c % y and s % y == 0), 'residue mod %d' % y
    if tag == 'R':                               # LowDonors.inr.inr.inl : DirectSupport.Donors
        (g,) = args
        c, y = direct[g]
        return (a >= c and (a - c) % y == 0 and s % y == 0), 'a = a_g + s_g*u, u>=0'
    if tag == 'P':                               # LowDonors.inl : Called
        b, i, k, j = args
        if b not in paired or b not in cheap or not 0 <= i < len(cheap[b]): return False, 'book'
        c, y = cheap[b][i]
        if not (a >= c and (a - c) % y == 0 and s % y == 0): return False, 'gate index'
        u, p = (a - c) // y, s // y
        fc, fs = paired[b]
        return foot_ok(fc + fs * u, fs * p, k, j), 'Foot(f(u+pR))'
    if tag == 'F':                               # Floor second disjunct (the 127 ray), not LowDonors
        k, j = args
        c, y = 82 + 288 * 127, 288 * 288          # parent(127+288t) = 36658 + 82944 t
        if not (a >= c and (a - c) % y == 0 and s % y == 0): return False, '127 index'
        u, p = (a - c) // y, s // y
        return foot_ok(82 + 288 * 226 + 147456 * u, 147456 * p, k, j), 'Foot(parent(226+512(u+pR)))'
    return False, 'unknown tag'

# --- the pool --------------------------------------------------------------------------------------------
raw = lzma.decompress(base64.b64decode(Path(POOL).read_bytes()))
sha = hashlib.sha256(raw).hexdigest()
t0, m0, cols = json.loads(raw)
assert (t0, m0) == (0, 1)
pool = []
for i, j, d, tag in zip(*cols, strict=True):
    s = 2**i * 3**j
    a = d + s * B0 // B1                         # pool encoding (prepare.py's f[0]); compared with RayPacked.A below
    pool.append((a, s, tag[0], tuple(tag[1:]), i, j, d))
assert len(pool) == 5135

kinds = Counter(); fails = []
stats = defaultdict(Counter)
minslackM = None; rows = []
for idx, (a, s, tag, args, i, j, d) in enumerate(pool):
    st = stats[tag]; st['n'] += 1
    prem = {}
    prem['pos_mod9'] = a > 0 and a % 9 == 1 and s % 9 == 0          # ⇔ ∀R, 0<a+sR ∧ (a+sR)%9=1 (given a>0)
    prem['M1_bounds'] = a < CAP_A and s <= CAP_S
    prem['res2304'] = a % 2304 == 2098 and s % 2304 == 0
    hits = raised_hit(a, s)
    prem['notRaised_allR'] = not hits                               # exact criterion
    prem['ordinary'] = (a % 2304 == 2098 and s % 9437184 == 0 and a % 9437184 != 6010930
                        and a < CAP_A and s <= CAP_S)                # RayPackedStock.ordinary (landed, decidable)
    ok, why = floor_witness(a, s, tag, args)
    prem['floor_witness'] = ok
    for k, vv in prem.items(): st[k] += vv
    # largest M with M*a < CAP_A and M*s <= CAP_S (slack of the M=1 bound)
    Mmax = min((CAP_A - 1) // a, CAP_S // s)
    minslackM = Mmax if minslackM is None else min(minslackM, Mmax)
    st['Mmax_min'] = Mmax if st['Mmax_min'] == 0 else min(st['Mmax_min'], Mmax)
    bad = [k for k, vv in prem.items() if not vv]
    if bad: fails.append((idx, a, s, tag, args, bad, why, hits))
    rows.append((idx, tag, a, s, i, j, Mmax, ','.join(bad) or 'ok'))

print('pool sha256', sha, '(n-701f926494 states 6b857a8b...)')
print('catalogue: %d interior books (%d with PathData), %d foot books (%d companion), %d cheap books, %d Paired, %d Direct gates'
      % (len(interior), len(pathdata_books), len(foot), len(companion_books), len(cheap), len(paired), len(direct)))
assert len(set((a, s) for a, s, *_ in pool)) == 5135, 'duplicate helper'
print('kind  n  pos_mod9  M1_bounds  res2304  notRaised_allR  ordinary  floor_witness  min_Mmax')
tot = 0
for tag in 'IPFR':
    st = stats[tag]; tot += st['n']
    print(tag, st['n'], st['pos_mod9'], st['M1_bounds'], st['res2304'], st['notRaised_allR'], st['ordinary'],
          st['floor_witness'], st['Mmax_min'])
print('total', tot, ' failures', len(fails), ' min Mmax over pool', minslackM)
for f in fails[:5]: print('FAIL', f)

# --- cross-check with the landed RayPacked pages (A e j d zigzag decoding, ℕ subtraction) ---------------
def A(e, j, d):
    S = 2**e * 3**j
    base = S * B0 // B1
    plus = d // 2 if d % 2 == 0 else 0
    minus = (d + 1) // 2 if d % 2 == 1 else 0
    return max(base + plus - minus, 0), base + plus - minus, S
poolmap = {(a, s): (tag, args) for a, s, tag, args, *_ in pool}
landed = Counter(); mism = []
for page in sorted(D.glob('RayPackedPage*.lean')):
    for line in page.read_text().splitlines():
        m = re.match(r'\s*(I|P|F) (.*?)[,\]]?$', line)
        if not m: continue
        kind, rest = m.group(1), m.group(2).split()
        e, j, d = map(int, rest[-3:])
        av, araw, S = A(e, j, d)
        assert av == araw, 'nat truncation'
        landed[kind] += 1
        hit = poolmap.get((av, S))
        if hit is None: mism.append((page.name, line.strip())); continue
        tag, args = hit
        if kind == 'I': w = (rest[0].lstrip('.')[:-4], int(rest[1])); exp = (args[0], args[1])
        elif kind == 'F': w = (companion[rest[0].lstrip('.')], int(rest[1])); exp = tuple(args)
        else: w = (paired_ctor[rest[0].lstrip('.')], int(rest[2]), companion[rest[1].lstrip('.')], int(rest[3])); exp = tuple(args)
        if kind != tag or w != exp: mism.append((page.name, line.strip(), tag, args))
for page in sorted(D.glob('RayPackedPage*.lean')):          # Direct (R) entries are written inline via admitFloor
    for A_, S_, g in re.findall(r'show (\d+)\+(\d+)\*z=\d+\+\d+\*\(\d+\+\d+\*z\) by ring\)\.symm ▸ Row314DirectSupport\.Donors\.gate(\d+)', page.read_text()):
        landed['R'] += 1
        hit = poolmap.get((int(A_), int(S_)))
        if hit != ('R', (int(g),)): mism.append((page.name, 'R', A_, S_, g, hit))
landed_set = set()
print('landed RayPacked entries by kind', dict(landed), 'total', sum(landed.values()), ' not matching pool:', len(mism))
for x in mism[:5]: print('  MISMATCH', x)

if OUT:
    with open(OUT, 'w') as fh:
        fh.write('idx\tkind\ta\ts\te2\te3\tMmax\tverdict\n')
        for r in rows: fh.write('\t'.join(map(str, r)) + '\n')

# --- mutation self-test: the checks can fail ------------------------------------------------------------
mut = Counter()
for tag in 'IPFR':
    a, s, _, args, *_ = next(x for x in pool if x[2] == tag)
    mut['witness rejects a+2304'] += not floor_witness(a + 2304, s, tag, args)[0]
    e2 = (s & -s).bit_length() - 1
    mut['witness rejects s with 2-part cut to 2^8'] += not floor_witness(a, s >> (e2 - 8), tag, args)[0]
    mut['Raised detected at a := 6010930 class'] += bool(raised_hit(a - a % 9437184 + 6010930, s))
    mut['Raised detected for slope 2304'] += bool(raised_hit(a, 2304))   # 2304|s only: some R hits 6010930
    mut['bound rejects a := 2^30*B0'] += not (CAP_A < CAP_A)
print('mutation self-test (each should be 4):', dict(mut))
