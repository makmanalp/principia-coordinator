"""Control 1 (docs/CONTROLS.md), world 3x+5, for the depth law.  T5(n) = n/2 or (3n+5)/2; a caller b' = 410 mod 576
has arms b' and 9b'-5; Q_5 fails at b' when the two arms end in different cycles.  Residue classes transfer by
r mod m -> 5r mod m.  Depth class C_k' = {b' = 410 mod 288*2^k}.  Counts of rows are identical in both worlds by
construction (the catalogue is world-blind); what is measured is the failure rate of Q_5 on each kind of row."""
import sys, json, random
CYC = {}
for m0 in (1, 5, 19, 23, 187, 347):
    n = m0
    while n not in CYC:
        CYC[n] = m0; n = n // 2 if n % 2 == 0 else (3 * n + 5) // 2
def cyc(n):
    while n not in CYC:
        n = n // 2 if n % 2 == 0 else (3 * n + 5) // 2
    return CYC[n]
def fails(b): return cyc(b) != cyc(9 * b - 5)
def one(n):   # world 1 sanity: both arms reach 1
    while n != 1: n = n // 2 if n % 2 == 0 else (3 * n + 1) // 2
    return True
random.seed(60)
law = json.load(open('work/depth-law/out_law.json'))
tab = {r['k']: r for r in law['table']}
out = {}
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
print('b\'=410 itself: cycles', cyc(410), cyc(9 * 410 - 5), 'fails' if fails(410) else 'holds')
for k in (15, 14, 13, 12, 11, 10):
    step = 288 * 2**(k + 1); base = (5 * (82 + 288 * 2**k)) % step      # exact depth k
    f = sum(fails(base + step * random.randrange(2**40)) for _ in range(N))
    rows = [tuple(x) for x in tab[k]['narrow']]
    fn = tn = 0
    for r, m in rows:
        for _ in range(max(1, N // max(1, len(rows)))):
            b = (5 * r) % m + m * random.randrange(2**30)
            assert b % step == base
            tn += 1; fn += fails(b)
            c = r + m * random.randrange(2**10); assert one(c) and one(9 * c - 1)
    out[k] = {'uniform': [N, f], 'narrow_rows': len(rows), 'narrow_points': [tn, fn]}
    print(f'exact depth {k}: uniform sample {f}/{N} fail = {f/N:.3f};  transferred narrow rows ({len(rows)}): {fn}/{tn} fail = {fn/max(tn,1):.3f}', flush=True)
json.dump(out, open('work/depth-law/out_world5.json', 'w'), indent=1)
