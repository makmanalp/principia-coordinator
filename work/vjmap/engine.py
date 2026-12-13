#!/usr/bin/env python3
"""Face-price forest at V J (WalletBottomFork grammar), exact integers, stdlib only.

Buyer cylinder B(z) = A + S z, z >= 0.  Labels are normal forms: apply T while the slope is even.
Helper = Bottom form c(z) = c0 + c1 z (c0 % 288 in {244, 82} and 288 | c1, or c0 % 144 = 91 and 144 | c1)
with 0 < c0 < A and c1 <= S (WalletBottomFork.Less), edge norm(c) -- norm(9c-1).  At V J every Bottom caller
has face price (WalletBottomFork.face), so each such helper is cheaper than the buyer for every z.
A cylinder is
  merged : norm(B) = norm(9B-1)                      (Q holds outright, no helper)
  paid   : a path of helper edges joins the two arms (WalletBottomFork.path shape; AffineHelperChain.Chain)
  fork   : arm label X = norm(3w-1) and both norm(w-1), norm(9w-1) are joined to the other arm
           (WalletBottomFork.fork / cell18 shape)
  open   : none of the above within the search budget (labels expanded per side <= M)
All helpers with an arm normalising to a label X are found by the complete backward enumeration from X
(predecessors 2f and (2f-1)/3 as integer forms), so 'open' with an exhausted frontier is exact for this grammar.

Usage: python3 -I engine.py ROWNAME A S MAXDEPTH M OUT.tsv [TIMECAP_s]
"""
import sys, time, collections

def norm(a, s):
    j = 0
    while s % 2 == 0:
        if a % 2: a, s = 3*a + 1, 3*s
        a //= 2; s //= 2; j += 1
    return (a, s), j

def bottom(a, s):
    r = a % 288
    if s % 288 == 0 and (r == 244 or r == 82): return True
    return s % 144 == 0 and a % 144 == 91

def least(s):
    """least slope reachable from slope s by backward steps (each odd step is x2/3 and uses one factor 3)."""
    while s % 3 == 0: s = 2*s//3
    return s

def back(X, smax):
    """all integer forms f with slope <= smax whose forced T-steps reach X; yields (a, s, j)."""
    stack = [(X[0], X[1], 0)]
    while stack:
        a, s, j = stack.pop()
        yield a, s, j
        if least(2*s) <= smax: stack.append((2*a, 2*s, j + 1))
        if s % 3 == 0 and (2*a - 1) % 3 == 0:
            b = (2*a - 1)//3
            if b % 2 and least(2*s//3) <= smax: stack.append((b, 2*s//3, j + 1))

def neighbours(X, A, S):
    """helper edges at label X: (other label, (c0, c1, backwards)) and fork candidates (w, Y1, Y2)."""
    out, forks = [], []
    for a, s, j in back(X, 9*S):
        if j and s <= S and 0 < a < A and bottom(a, s):            # X = norm(c): cross to 9c-1
            out.append((norm(9*a - 1, 9*s)[0], (a, s, False)))
        if j and (a + 1) % 9 == 0 and s % 9 == 0:                  # X = norm(9c-1): cross to c
            c0, c1 = (a + 1)//9, s//9
            if 0 < c0 < A and c1 <= S and bottom(c0, c1):
                out.append((norm(c0, c1)[0], (c0, c1, True)))
        if (a + 1) % 3 == 0 and s % 3 == 0:                        # f = 3w-1
            w0, w1 = (a + 1)//3, s//3
            if w0 > 1: forks.append(((w0, w1), norm(w0 - 1, w1)[0], norm(9*w0 - 1, 9*w1)[0]))
    return out, forks

def solve(A, S, M):
    """returns (status, evidence, stats)."""
    L = [norm(A, S)[0], norm(9*A - 1, 9*S)[0]]
    if L[0] == L[1]: return 'merged', '', (0, 0)
    par = [{L[0]: None}, {L[1]: None}]
    q = [collections.deque([L[0]]), collections.deque([L[1]])]
    forks = [[], []]; done = [0, 0]
    def path(side, X):
        hops = []
        while par[side][X] is not None:
            Xp, h = par[side][X]; hops.append(h); X = Xp
        return hops[::-1]                                          # from the arm label outwards
    def fmt(hs): return ' '.join('%d+%dz%s' % (c0, c1, '<' if bw else '>') for c0, c1, bw in hs)
    while (q[0] and done[0] < M) or (q[1] and done[1] < M):
        for side in (0, 1):
            if not q[side] or done[side] >= M: continue
            X = q[side].popleft(); done[side] += 1
            nb, fk = neighbours(X, A, S)
            for w, Y1, Y2 in fk: forks[side].append((X, w, Y1, Y2))
            for Y, h in nb:
                if Y in par[side]: continue
                par[side][Y] = (X, h); q[side].append(Y)
                if Y in par[1 - side]:
                    p0, p1 = path(0, Y), path(1, Y)
                    # chain from the B arm to the 9B-1 arm: p0 forward, then p1 reversed with hops flipped
                    hs = p0 + [(c0, c1, not bw) for c0, c1, bw in p1[::-1]]
                    return 'paid', fmt(hs), (len(hs), done[0] + done[1])
    for side in (0, 1):
        for X, w, Y1, Y2 in forks[side]:
            if Y1 in par[1 - side] and Y2 in par[1 - side]:
                ev = 'fork w=%d+%dz side=%d | to3w-1: %s | w-1: %s | 9w-1: %s' % (
                    w[0], w[1], side, fmt(path(side, X)), fmt(path(1 - side, Y1)), fmt(path(1 - side, Y2)))
                return 'fork', ev, (0, done[0] + done[1])
    exhausted = not q[0] or not q[1]   # one side's component fully explored (forks aside)
    return ('open-exhausted' if exhausted else 'open'), 'labels %d/%d' % (len(par[0]), len(par[1])), (0, done[0] + done[1])

def main():
    name, A, S, D, M, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
    cap = float(sys.argv[7]) if len(sys.argv) > 7 else 1e9
    t0 = time.time(); f = open(out, 'w')
    f.write('# row\tdepth\tresidue\tB_const\tB_slope\tstatus\thops\tevidence\n')
    level = [(0, 0)]; rd = []
    for d in range(D + 1):
        nxt = []; cnt = collections.Counter()
        for i, (r, _) in enumerate(level):
            a, s = A + S*r, S << d
            if time.time() - t0 > cap:
                st, ev, stt = 'open-timeout', '', (0, 0)
            else:
                st, ev, stt = solve(a, s, M)
            cnt[st] += 1
            if st.startswith('open'):
                if d < D and st != 'open-timeout': nxt += [(r, 0), (r + (1 << d), 0)]
                else: f.write('%s\t%d\t%d\t%d\t%d\t%s\t\t%s\n' % (name, d, r, a, s, st, ev))
            else:
                f.write('%s\t%d\t%d\t%d\t%d\t%s\t%s\t%s\n' % (name, d, r, a, s, st, stt[0] or '', ev))
        rd.append((d, len(level), dict(cnt)))
        print(name, 'depth', d, 'cylinders', len(level), dict(cnt), '%.0fs' % (time.time() - t0), flush=True)
        f.flush(); level = nxt
        if not level: break
    f.write('# R_d: ' + '; '.join('%d:%d' % (d, sum(v for k, v in c.items() if k.startswith('open'))) for d, n, c in rd) + '\n')
    f.close()

if __name__ == '__main__':
    main()
