"""Row 303 at exact height a (272 + 432 i = 2^a n, n odd, B = 91 + 144 i = (1 + 2^a n)/3), original Three rank,
bottom-helper dyadic tree (erichou's wlow/wsplit format).  Class n = r + 54*2^V m (n = r27 mod 27, n odd).
B = B0 + 2^A 9 m, A = a+1+V;  9B-1 = (9 B0 - 1) + 2^A 81 m.  Labels as roots: L = root(B), U = root(9B-1).
Uses Nitwit's helpers() from work/row224-low/treelib.py unchanged."""
import importlib.util, os
_p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "row224-low", "treelib.py")
spec = importlib.util.spec_from_file_location("treelib", _p)
T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
run = T.run; helpers = T.helpers

def r27_of(a): return 2 * pow(pow(2, a, 27), -1, 27) % 27
def r0_of(a):
    r = r27_of(a)
    return r if r % 2 else r + 27

def roots(a, r, V):
    A = a+1+V
    B0, rem = divmod(1 + (1 << a)*r, 3)
    assert rem == 0 and B0 % 144 == 91, (a, r, B0)
    L = run(B0, A); L = (L[0], L[1]+2)
    U = run(9*B0-1, A); U = (U[0], U[1]+4)
    return L, U, B0, A

def close(a, r, V, cap):
    L, U, B0, A = roots(a, r, V)
    if L == U: return [], 0
    par = {L: None, U: None}; side = {L: 0, U: 1}
    fr = [[L], [U]]; n = 0
    while fr[0] and fr[1]:
        s = 0 if len(fr[0]) <= len(fr[1]) else 1
        nxt = []
        for root in fr[s]:
            n += 1
            if n > cap: return None, n
            for (al, aa, b, sd, other) in helpers(root[0], root[1], B0, A):
                if other in par:
                    if side[other] != s:
                        def path(x):
                            p = []
                            while par[x] is not None:
                                x, h = par[x]; p.append(h)
                            return p
                        p1 = path(root); p2 = path(other)
                        ch = (p1[::-1] + [(al, aa, b)] + p2) if s == 0 else (p2[::-1] + [(al, aa, b)] + p1)
                        return ch, n
                    continue
                par[other] = (root, (al, aa, b)); side[other] = s
                nxt.append(other)
        fr[s] = nxt
    return None, -n      # one side's component exhausted: dead for this class (finer classes may differ)
