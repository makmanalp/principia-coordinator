"""Row 314 at exact height a: dyadic tree (erichou's wlow/wsplit method), class n = r + 162*2^V m.
L = 1 + 2^a n = L0 + 2^(a+1+V) 81 m,  U = 1 + 2^(a+4) n = U0 + 2^(a+5+V) 81 m,  B = (U+1)/9 = B0 + 2^(a+5+V) 9 m.
Uses Nitwit's helpers() from work/row224-low/treelib.py unchanged."""
import importlib.util, os
_p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "row224-low", "treelib.py")
spec = importlib.util.spec_from_file_location("treelib", _p)
T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
run = T.run; helpers = T.helpers

def r81_of(a): return 46 * pow(pow(2, a, 81), -1, 81) % 81
def r0_of(a):
    r = r81_of(a)
    return r if r % 2 else r + 81

def roots(a, r, V):
    AL = a+1+V; AU = a+5+V
    L0 = 1 + (1 << a)*r; U0 = 1 + (1 << (a+4))*r
    assert (U0+1) % 9 == 0
    B0 = (U0+1)//9
    assert B0 % 288 == 82
    L = run(L0, AL); L = (L[0], L[1]+4)
    U = run(U0, AU); U = (U[0], U[1]+4)
    return L, U, B0, AU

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
