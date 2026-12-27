# Replay for n-5ace30358e §2 (own code, Sonata): return words at L = 146 and the fourth-moment totals Z_W.
import sys, math, itertools
from collections import defaultdict, Counter
T = {'S': (4, 3, (0, 1)), 'P': (8, 9, (0, 2, 5))}
def rows(t):
    E = T[t][2]; return sorted({(b-a, a-2*b+c) for a in E for b in E for c in E})
F = {t: Counter(z for _, z in rows(t)) for t in T}       # f(z)
def fl(k): return (3**k).bit_length()-1 if k >= 0 else -((3**(-k)).bit_length())
def enum(L=146, ntiles=72):
    out = {}
    for b in range(0, L+1):
        w = "".join(str(fl(i-b)-fl(i-1-b)) for i in range(1, L+1))
        if not w.startswith("22"): continue
        tiles = w.replace("21", "P").replace("2", "S")
        out.setdefault(tiles[:ntiles], []).append(b)
    return out
def Zdp(word):
    st = {(0, 0, 0, 0): 1}
    for t in reversed(word):
        p, M, _ = T[t]; f = F[t]
        opt = [[[(z, m) for z, m in f.items() if (M*xr + z) % p == r] for r in range(p)] for xr in range(p)]
        new = defaultdict(int)
        for x, w in st.items():
            for r in range(p):
                o = [opt[xi % p][r] for xi in x]
                if not all(o): continue
                for c in itertools.product(*o):
                    y = sorted((M*xi + z - r)//p for xi, (z, _) in zip(x, c))
                    m0 = y[0]
                    new[(0, y[1]-m0, y[2]-m0, y[3]-m0)] += w*c[0][1]*c[1][1]*c[2][1]*c[3][1]
        st = new
    return len(st), sum(st.values())
def Zbrute(word):
    # C_W(y): records with final rise y, reverse steps integral; periodic mod D_W
    Dw = 1
    for t in word: Dw *= T[t][0]
    tot = 0
    for y in range(Dw):
        cur = {y: 1}
        for t in reversed(word):
            p, M, _ = T[t]; nxt = defaultdict(int)
            for e, w in cur.items():
                for z, m in F[t].items():
                    if (M*e + z) % p == 0: nxt[(M*e + z)//p] += w*m
            cur = nxt
        tot += sum(cur.values())**4
    return tot
A = "SPPSPPSPPPSPPSPPPSPPSPPP"; B = "SPPSPPSPPPSPPSPPPSPPSPPPSPPSPPP"
if __name__ == "__main__":
    if sys.argv[1] == "enum":
        e = enum(); print("distinct 72-tile strings:", len(e))
        marker = "SPPSPPSPPP"; offs = set(); rets = set()
        for s in e:
            pos = [i for i in range(len(s)) if s.startswith(marker, i)]
            offs.add(pos[0])
            if pos[0] == 0:
                # successive markers that are true returns: parse with A/B greedily (B first)
                i = 0; seq = []
                while True:
                    if s.startswith(B, i) and (len(s) < i+len(B)+10 or s.startswith(marker, i+len(B))): seq.append("B"); i += len(B)
                    elif s.startswith(A, i): seq.append("A"); i += len(A)
                    else: break
                rets.add("".join(seq) + " | parsed to tile %d of 72" % i)
        print("first marker offsets:", sorted(offs)); print("strings starting at a marker parse as:", sorted(rets))
        d = lambda w: sum(2 if c == 'P' else 1 for c in w)
        print("dates A, B, AB, BB:", d(A), d(B), d(A+B), d(B+B))
        for w in ("S", "P", "SP", "SPP", "PSP"): print(w, "Z brute", Zbrute(w), "Z dp", Zdp(w)[1])
    else:
        w = {"AB": A+B, "BA": B+A, "BB": B+B}[sys.argv[1]]
        s = sum(2 if c == 'P' else 1 for c in w); n, Z = Zdp(w)
        print(sys.argv[1], "dates", s, "states", n, "Z", Z, "log3(Z)/s = %.6f (claim < %.5f)" % (math.log(Z)/math.log(3)/s, 9657/3125), "exact:", Z**3125 < 3**(9657*s), flush=True)
