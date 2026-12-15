# ana.py -- Dingus115. Reads pair.c output blocks and S_haar.txt; prints per-k summary.
import sys, math, re
S = {}
for line in open('S_haar.txt'):
    m, s = line.split(); S[int(m)] = float(s)
d = 2 - math.log2(3)
def blocks(fn):
    cur = None
    for line in open(fn):
        if line.startswith('world'):
            if cur: yield cur
            g = re.search(r'k=(\d+) (\w+) n=(\d+)\s+noBalMerge=(\d+).*hneg=(\d+)', line)
            cur = dict(k=int(g.group(1)), mode=g.group(2), n=int(g.group(3)), nE=int(g.group(4)), nEm=int(g.group(5)), tab={}, head=line.split(' k=')[0])
        elif line.startswith('  P='):
            g = re.match(r'\s+P=(\d+) Q=(\d+)\s+all=(\d+)\s+E=(\d+)\s+Eminus=(\d+)', line)
            cur['tab'][(int(g.group(1)), int(g.group(2)))] = (int(g.group(3)), int(g.group(4)), int(g.group(5)))
    if cur: yield cur
for fn in sys.argv[1:]:
    for b in blocks(fn):
        k, n = b['k'], b['n']; labs = sorted({a for a, _ in b['tab']} | {c for _, c in b['tab']})
        rho = {}
        for a in labs:
            p = sum(v[0] for (x, y), v in b['tab'].items() if x == a) / n
            q = sum(v[0] for (x, y), v in b['tab'].items() if y == a) / n
            rho[a] = (p + q) / 2
        dis = sum(v[0] for (x, y), v in b['tab'].items() if x != y) / n
        Sk = b['nE'] / n; bino = math.comb(k, k // 2) / 2 ** k
        tau = int(round(2 * (k + math.log2(27)) / d))
        one = 1 - sum(r * r for r in rho.values())
        print("%s k=%d %s  S(k)=%.4f  P(hneg)=%.4f >= C(k,k/2)/2^k=%.4f : %s" % (b['head'], k, b['mode'], Sk, b['nEm'] / n, bino, b['nEm'] / n >= bino))
        print("   rho: " + " ".join("%d:%.4f" % (a, rho[a]) for a in labs) + "   P(dis)=%.4f  P(dis|E_k)=%.4f  P(dis)/(1-sum rho^2)=%.4f  S_haar(tau=%d)=%s" % (dis, dis / Sk, dis / one, tau, ("%.4f" % S[tau]) if tau in S else "n/a"))
        for a in labs:
            for c in labs:
                if a == c or (a, c) not in b['tab']: continue
                v = b['tab'][(a, c)]
                print("   (P in %d, Q in %d): count=%d  share=%.5f  sqrt(k)*share=%.4f  share/(rho*rho')=%.4f  P(.|E_k)=%.4f  P(.|E-)=%.4f vs rho*rho'=%.4f" % (
                    a, c, v[0], v[0] / n, math.sqrt(k) * v[0] / n, v[0] / n / (rho[a] * rho[c]), v[1] / b['nE'], v[2] / b['nEm'] if b['nEm'] else 0, rho[a] * rho[c]))
