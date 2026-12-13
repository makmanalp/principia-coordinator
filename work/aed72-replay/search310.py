"""Part B (discovery): own implementation of the finite exact reduction of n-aed72f122e.
Classes x = r + 2^e t (1 <= r <= 2^e, t >= 0), e = 1..12, binary splitting, accepted classes
are not split. Accept if T^e x == T^e (9x+2) identically ('eq'), or if for an orientation (A,B)
of the normalized pair there are j < e and a positive affine Y with T^j Y = A and
T^j (9Y+2) = B identically (every step with even slope). Writes rows310.json.
Usage: python3 -I search310.py [EMAX]"""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import fsteps, fstep, at, Tk, first_hit

EMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12


def preimages(F):
    c, s = F
    out = [(2 * c, 2 * s)]
    if c % 3 == 2 and s % 3 == 0 and c >= 2:
        out.append(((2 * c - 1) // 3, 2 * s // 3))
    return out


def partners(A, B, e):
    """all (j, Y) with j < e, T^j Y = A, T^j(9Y+2) = B, checked forward symbolically."""
    found = []
    level = [A]
    for j in range(e):
        for Y in level:
            if Y[0] < 1:
                continue
            try:
                ok = fsteps(Y, j) == A and fsteps((9 * Y[0] + 2, 9 * Y[1]), j) == B
            except ValueError:
                ok = False
            if ok:
                found.append((j, Y))
        level = [P for Y in level for P in preimages(Y)]
    return found


def small_contacts_ok(r, e, A, B):
    """t >= 0 with a contact value <= 2: check S(x) directly (both arms reach 1)."""
    bad = []
    t = 0
    while min(at(A, t), at(B, t)) <= 2:
        x = r + 2 ** e * t
        first_hit(x); first_hit(9 * x + 2)
        bad.append(t)
        t += 1
    return bad


rows, residual = [], []
cls = [(1, 1), (2, 1)]
for e in range(1, EMAX + 1):
    nxt = []
    for (r, ee) in cls:
        s = 2 ** e
        U = fsteps((r, s), e)
        V = fsteps((9 * r + 2, 9 * s), e)
        row = None
        if U == V:
            row = dict(e=e, r=r, kind='eq', small=small_contacts_ok(r, e, U, V))
        else:
            for orient, (A, B) in (('xy', (U, V)), ('swap', (V, U))):
                P = partners(A, B, e)
                if P:
                    j, Y = P[0]
                    big = any(Yp[1] > s for _, Yp in P)
                    row = dict(e=e, r=r, kind='big' if Y[1] > s else 'other', orient=orient,
                               j=j, Y=list(Y), any_big=big, npartners=len(P),
                               small=small_contacts_ok(r, e, A, B))
                    break
        if row:
            row['weight'] = 2 ** (EMAX - e)
            rows.append(row)
        elif e < EMAX:
            nxt += [(r, e + 1), (r + s, e + 1)]
        else:
            residual.append(r)
    cls = nxt

w = {'eq': 0, 'big': 0, 'other': 0}
for R in rows:
    w[R['kind']] += R['weight']
anybig = sum(R['weight'] for R in rows if R['kind'] != 'eq' and R.get('any_big'))
print('rows', len(rows), 'weights', w, 'residual', len(residual),
      'sum', sum(w.values()) + len(residual))
print('non-eq rows with SOME partner of larger slope (weight):', anybig)
print('rows needing small-contact direct checks:', sum(1 for R in rows if R['small']))
json.dump(dict(EMAX=EMAX, rows=rows, residual=residual), open(
    os.path.join(os.path.dirname(os.path.abspath(__file__)), 'rows310.json'), 'w'), indent=0)
