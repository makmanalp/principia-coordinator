"""Link game G(v): P(9v-1) => P(27v-1), class-wide on v = v0 + 2^p t.  Extension of work/four-bit/game.py.
Forms (A,B) = A*t+B.  Moves inside one merge class: forward T (class-wide parity), backward E (n->2n),
backward O (n->(2n-1)/3, needs 3|A, B=2 mod 3, result odd).  Call: N=9g-1 -> 3N+2, legal iff
W(g) < W(v) for every t>=1, where W(x) = mu(class of x) * x (mu<=1; mu=1 outside closed helper classes).
 mode 'base' : E-only menus (m, m+6 doublings), mu==1            (= four-bit/game.py)
 mode 'back' : backward words of E/O up to depth D, mu==1         (bidirectional / planning move)
 mode 'rank' : 'back' + levels mu(class) from already closed classes (ranking-function synthesis)
Exact integers / Fractions only."""
import sys, json, time
from fractions import Fraction as Fr
EPS = Fr(1, 1 << 30)
def orbit(A, B, maxlen=400):
    out = [(A, B)]
    while A % 2 == 0 and len(out) < maxlen:
        if B % 2 == 0: A, B = A // 2, B // 2
        else: A, B = 3 * A // 2, (3 * B + 1) // 2
        out.append((A, B))
        if A == 0 and B in (1, 2): break
    return out
def backtree(A, B, D, Amax):
    """all (A',B',word) reachable by <=D backward moves; word applied left to right"""
    out = [(A, B, "")]
    stack = [(A, B, "", 0)]
    while stack:
        a, b, w, d = stack.pop()
        if d == D: continue
        r = D - d - 1
        # E
        a2, b2 = 2 * a, 2 * b
        if b2 % 3 and a2 * 2 ** r <= Amax * 3 ** r:
            out.append((a2, b2, w + "E")); stack.append((a2, b2, w + "E", d + 1))
        # O
        if a % 3 == 0 and b % 3 == 2:
            a3, b3 = 2 * a // 3, (2 * b - 1) // 3
            if b3 % 2 == 1 and b3 % 3 and b3 > 0:
                out.append((a3, b3, w + "O")); stack.append((a3, b3, w + "O", d + 1))
    return out
class Game:
    def __init__(self, mode, D=10, lift=1 << 12):
        self.mode, self.D = mode, D
        self.level = {}          # (q, c0) -> Fraction mu  (helper-closed classes only)
        self.lift = lift if mode == 'rank' else 1
    def mu_of(self, gA, gB):
        if self.mode != 'rank' or gA == 0: return Fr(1), None
        e = (gA & -gA).bit_length() - 1
        for q in range(1, e + 1):
            m = self.level.get((q, gB % (1 << q)))
            if m is not None: return m, (q, gB % (1 << q))
        return Fr(1), None
    def solve(self, v0, p, K):
        M = 1 << p
        goal = set(orbit(27 * M, 27 * v0 - 1))
        start = (9 * M, 9 * v0 - 1)
        frontier = [(start, (), Fr(0))]
        seen = {start}
        Amax = 9 * M * self.lift
        for lvl in range(K + 1):
            nxt = []
            for f, hist, worst in frontier:
                orb = orbit(*f)
                for s, ab in enumerate(orb):
                    if ab in goal: return hist + (('meet', s),), worst
                if lvl == K: continue
                for s, (A, B) in enumerate(orb):
                    if B % 3 == 0: continue
                    if self.mode == 'base':
                        m = 0
                        while (B << m) % 9 != 8: m += 1
                        cands = [(A << mm, B << mm, "E" * mm) for mm in (m, m + 6)]
                    else:
                        cands = backtree(A, B, self.D, Amax)
                    for NA, NB, w in cands:
                        if NB % 9 != 8 or NA % 9: continue
                        gA, gB = NA // 9, (NB + 1) // 9
                        mu, cls = self.mu_of(gA, gB)
                        r1 = mu * (gA + gB) / (M + v0); rinf = mu * gA / M
                        if not (r1 < 1 and rinf <= 1): continue
                        nf = (3 * NA, 3 * NB + 2)
                        if nf in seen: continue
                        seen.add(nf)
                        nxt.append((nf, hist + ((s, w, (gA, gB), cls),), max(worst, r1, rinf)))
            frontier = nxt
        return None
    def close(self, v0, p, chain, worst):
        if len(chain) > 1:
            self.level[(p, v0)] = min(Fr(1), worst * (1 + EPS)) if self.mode == 'rank' else Fr(1)
def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def replay(v0, p, chain, N):
    """independent numeric replay; returns list of (v, [g...]) for the rank check"""
    out = []
    for t in range(N):
        v = v0 + (t << p); cur = 9 * v - 1; gs = []
        for s, w, _, _ in chain[:-1]:
            for _ in range(s): cur = T(cur)
            for c in w:
                if c == 'E': cur = 2 * cur
                else:
                    assert (2 * cur - 1) % 3 == 0; nn = (2 * cur - 1) // 3
                    assert nn % 2 == 1 and T(nn) == cur; cur = nn
            assert cur % 9 == 8 and cur > 0
            gs.append((cur + 1) // 9); cur = 3 * cur + 2
        for _ in range(chain[-1][1]): cur = T(cur)
        y = 27 * v - 1; ok = False
        for _ in range(p + 12):
            if y == cur: ok = True; break
            y = T(y)
        assert ok, (v0, p, t)
        out.append((v, gs))
    return out
if __name__ == "__main__":
    mode = sys.argv[1]; P = int(sys.argv[2]); K = int(sys.argv[3]); D = int(sys.argv[4]) if len(sys.argv) > 4 else 10
    tcap = float(sys.argv[5]) if len(sys.argv) > 5 else 1500
    G = Game(mode, D); t0 = time.time()
    openc = [1, 2]; tot = 0.0; toth = 0.0; rows = []; direct = []
    prog = open(f"prog_{mode}_P{P}_K{K}_D{D}.txt", "w")
    for p in range(1, P + 1):
        still = []; n = nd = 0
        for v0 in openc:
            if time.time() - t0 > tcap: print("TIMECAP", file=prog, flush=True); sys.exit(1)
            r = G.solve(v0, p, K)
            if r is None: still.append(v0); continue
            chain, worst = r
            n += 1; tot += 2.0 ** -p
            if len(chain) > 1:
                G.close(v0, p, chain, worst); rows.append((p, v0, chain, str(G.level[(p, v0)]))); toth += 2.0 ** -p
            else: nd += 1; direct.append((p, v0))
        print(f"p={p} new {n} direct {nd} helper {n-nd} open {len(still)} share {tot:.5f} helper-share {toth:.5f} helper-classes {len(rows)} t={time.time()-t0:.0f}s", file=prog, flush=True)
        openc = still + [v + (1 << p) for v in still]
    json.dump({"rows": rows, "direct": direct, "open": openc, "P": P, "mode": mode, "K": K, "D": D}, open(f"res_{mode}_P{P}_K{K}_D{D}.json", "w"))
    print("DONE", file=prog, flush=True)
