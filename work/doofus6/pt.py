# pointwise census: two-arm helpers c<H of H(w) (any price), equal lag, meets above 2^24
import sys, random, json
sys.path.insert(0, '<repo>/work/doofus6')
from hop import TIERS, H0, HS
from collections import Counter
random.seed(int(sys.argv[1])); N = int(sys.argv[2]); BITS = int(sys.argv[3]); A = int(sys.argv[4])
words = [(0, 8), (18, 32), (10, 64), (90, 128), (186, 256), (14, 16), (61, 256), (3, 4)]
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
def orb(x, n):
    o = [x]
    for _ in range(n): x = T(x); o.append(x)
    return o
def tier(c):
    if c % 2304 == 2098 and c % 9437184 != 6010930:
        for t in 'IE':
            for S, Cs in TIERS[t].items():
                if c % S in Cs: return t
        return '5'   # companion five, not in list
    for S, Cs in TIERS['F'].items():
        if c % S in Cs: return 'F'
    return 'o'
K = 110; J = 70; FLOORV = 1 << 24
stat = Counter(); lagc = Counter(); n = 0; ex = []
while n < N:
    w = random.getrandbits(BITS)
    if any(w % m == a for a, m in words): continue
    H = H0 + HS * w; n += 1
    OH = orb(H, K + J); ON = orb(9 * H - 1, K + J)
    mer = any(OH[i] == ON[i] and OH[i] > FLOORV for i in range(K))
    if mer: stat['merged'] += 1; continue
    best = set()
    for orient, src, oth in (('d', OH, ON), ('x', ON, OH)):
        for k in range(1, K):
            if src[k] < FLOORV: break
            # backward tree depth <= min(A,k)
            st = [(src[k], 0)]
            while st:
                c, a = st.pop()
                if c % 288 == 82 and c < H and not (a == 0 and orient == 'd' and False):
                    L = k - a
                    oc = orb(9 * c - 1, J)
                    for j in range(J):
                        if oc[j] < FLOORV or oth[j + L] < FLOORV: break
                        if oc[j] == oth[j + L]:
                            best.add((orient, k, a, j, tier(c), c)); break
                if a < min(A, k):
                    if not (a == 0 and False): st.append((2 * c, a + 1))
                    if (2 * c - 1) % 3 == 0 and ((2 * c - 1) // 3) % 2 == 1: st.append(((2 * c - 1) // 3, a + 1))
    # drop c on own orbit duplicates
    cs = {}
    for o, k, a, j, t, c in best: cs.setdefault(c, (o, k, a, j, t))
    stat['has_any' if cs else 'none'] += 1
    ts = {v[4] for v in cs.values()}
    for t in ts: stat['has_' + t] += 1
    stat['helpers'] += len(cs)
    for c, (o, k, a, j, t) in cs.items(): lagc[(o, a == 0)] += 1
    if cs and len(ex) < 6: ex.append((w, [(c, v) for c, v in sorted(cs.items())[:3]]))
print(dict(stat)); print(dict(lagc))
for e in ex: print(e)
