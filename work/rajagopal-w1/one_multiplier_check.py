"""Replay of n-34155177ac (one multiplier, 449/595 meetings). Stdlib, exact integers; none of the author's code run.
Usage: python3 one_multiplier_check.py [part...]  parts: mult tab meet neg indep
Model (from the note): T^H L_j = y_j + 3^l_j Z, H=r+3, r=4w+i, l_j=N_j+p_j-2w, (y_j,p_j)=tag(3^N_j-1,H),
N_j=808+66c-j, Z = 9^w((1+2^H V)^q-1)/2^H = 9^w q V mod 2^(H-1)  (higher binomial terms carry 2^H),
V=(3^(66*2^r)-1)/2^H.  Meeting: first d with equal affine states of the two arms (j=0, j=4) stepped along the bits of Z.
"""
import sys, os, random
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from w1lib import tag

MOD = 595
TARGET = 983559

_VC = {}
def Vmod(r, d):
    if (r, d) not in _VC: _VC[(r, d)] = _Vmod(r, d)
    return _VC[(r, d)]

def _Vmod(r, d):
    """V=(3^(66*2^r)-1)/2^(r+3) mod 2^d, by r squarings mod 2^(r+3+d)."""
    mask = (1 << (r + 3 + d)) - 1
    x = pow(3, 66, 1 << (r + 3 + d))
    for _ in range(r):
        x = (x * x) & mask
    return ((x - 1) >> (r + 3)) % (1 << d)

def qpoly(w):
    return TARGET * sum((-8) ** j * comb(w + j - 1, j) for j in range(199))

def centre(c, j, H):
    """(y, p) = tag(3^N-1, H) for N=808+66c-j, exact (small number, H large: use cycle once at 1)."""
    N = 808 + 66 * c - j
    x = 3 ** N - 1; h = o = 0
    while x != 1 and h < H:
        if x & 1: x = (3 * x + 1) >> 1; o += 1
        else: x >>= 1
        h += 1
    if h == H and x != 1:
        return N, x, o, h          # not yet at 1 after H steps
    rem = H - h                      # at 1: 1 ->(odd) 2 -> 1
    return N, 1 + rem % 2, o + (rem + 1) // 2, h

def arms(c, w, i):
    r = 4 * w + i; H = r + 3
    out = []
    for j in (0, 4):
        N, y, p, h = centre(c, j, H)
        out.append((y, N + p - 2 * w, h))
    return out

def run(arm_list, z, maxd):
    """step both arms (y,l) on bits of z; return first d with equal affine state, plus trajectories"""
    st = [[y, l, 3 ** l] for y, l in arm_list]   # value = a + P*(z>>s); e=l
    traj = [[], []]
    for s in range(maxd):
        w0 = (z >> s) & 1
        for k in (0, 1):
            a, e, P = st[k]
            if (a + w0) & 1:
                P *= 3; e += 1; na = (3 * a + 1 + (P if w0 else 0)) // 2
            else:
                na = (a + (P if w0 else 0)) // 2
            st[k] = [na, e, P]
            traj[k].append((na, e))
        if st[0][0] == st[1][0] and st[0][1] == st[1][1]:
            return s + 1, traj
    return None, traj

def zvalue(c, w, i, q, d):
    r = 4 * w + i; H = r + 3
    V = Vmod(r, d)
    return pow(9, w, 1 << d) * (q % (1 << d)) * V % (1 << d)

def cases(w_list, qfun, d=1400, label=''):
    for w in w_list:
        for c in (5, 8):
            res = []
            for i in range(4):
                (y0, l0, h0), (y4, l4, h4) = arms(c, w, i)
                if l0 < 0 or l4 < 0:
                    res.append('l<0'); continue
                r = 4 * w + i
                z = zvalue(c, w, i, qfun(w, i), d)
                m, _ = run([(y0, l0), (y4, l4)], z, d)
                res.append((m, y0, l0, y4, l4) if label == 'v' else m)
            print(f"{label} w={w} c={c} meetings(i=0..3)={res} H>=h: {[ (4*w+i+3)>=max(h0,h4) for i in range(4)]}")

def part_mult():
    print("== multiplier: 9^w q(w) mod 2^595 == 983559 ; q(w) integer; alternative q = q(w)+k 2^595")
    for w in (2773, 2774, 2775, 2776, 2800, 5000, 20000, 123457):
        q = qpoly(w)
        ok = pow(9, w, 1 << MOD) * q % (1 << MOD) == TARGET
        ok2 = pow(9, w, 1 << MOD) * (q + 12345 * 2 ** 595) % (1 << MOD) == TARGET
        # also direct check the exact big-int identity 9^w q = 983559 (mod 2^595) w/o mod-reduction of 9^w
        ok3 = (9 ** w * q - TARGET) % (1 << MOD) == 0 if w < 6000 else None
        print(w, 'q>0' if q > 0 else 'q<=0', ok, ok2, ok3)

def part_tab():
    print("== arms (y0,l0),(y4,l4) vs note table, at w=2773..2776 (i=0..3)")
    note = {5: [((1 + i % 2, 1172 + (i + 1) // 2), (2 - i % 2, 1148 + i // 2)) for i in range(4)],
            8: [((1 + i % 2, 1454 + (i + 1) // 2), (1 + i % 2, 1404 + (i + 1) // 2)) for i in range(4)]}
    for c in (5, 8):
        for i in range(4):
            (y0, l0, h0), (y4, l4, h4) = arms(c, 2773, i)
            # note's l is as a function of i only after subtracting 2w; our l already includes -2w
            ours = ((y0, l0), (y4, l4)); print(c, i, ours, 'note', note[c][i], 'OK' if ours == note[c][i] else 'DIFF', 'h', h0, h4)

def part_meet():
    print("== meetings with q=q(w) (expect 449 for c=5, 595 for c=8), w=2773,2774,2800,20021 (r up to 80k)")
    cases([2773, 2774, 2800, 20021], lambda w, i: qpoly(w), label='ok')
    print("== same with q = q(w)+k*2^595 (k random)")
    random.seed(1)
    cases([2773, 2801], lambda w, i: qpoly(w) + random.randrange(1, 10 ** 6) * 2 ** 595, label='shift')

def part_neg():
    print("== violating q (q = q(w)+2^300, q=1, q=q(w)+1)  at w=2773, 3000")
    cases([2773, 3000], lambda w, i: qpoly(w) + 2 ** 300, label='q+2^300')
    cases([2773, 3000], lambda w, i: 1, label='q=1')
    cases([2773, 3000], lambda w, i: qpoly(w) + 1, label='q+1')
    print("== w below 2773 with the congruence satisfied; arms use the true tag (may not have reached 1)")
    for w in (2772, 2771, 2760, 2000, 1000, 100):
        for c in (5, 8):
            row = []
            for i in range(4):
                H = 4 * w + i + 3
                (y0, l0, h0), (y4, l4, h4) = arms(c, w, i)
                if h0 > H or h4 > H or l0 < 0 or l4 < 0 or not isinstance(y0, int):
                    row.append(('H<h' if (h0 > H or h4 > H) else 'l<0')); continue
                z = zvalue(c, w, i, qpoly(w), 1400)
                m, _ = run([(y0, l0), (y4, l4)], z, 1400)
                row.append(m)
            print(f"w={w} c={c} {row}  (h0,h4)={(h0,h4)}")

def part_indep():
    print("== affine-state coincidences with k != m (independent clocks), up to the meeting time")
    for c, w, i in ((5, 2773, 0), (5, 2774, 2), (8, 2773, 1), (8, 2800, 3)):
        (y0, l0, _), (y4, l4, _) = arms(c, w, i)
        z = zvalue(c, w, i, qpoly(w), 1400)
        m, tr = run([(y0, l0), (y4, l4)], z, 1400)
        s1 = {t: k for k, t in enumerate(tr[1][:m + 5])}
        coin = [(k, s1[t]) for k, t in enumerate(tr[0][:m + 5]) if t in s1 and s1[t] != k]
        # slope-exponent gap per k: e0(k)-e4(k)
        print(c, w, i, 'meet', m, 'k!=m coincidences', coin, 'exp gaps first/last', tr[0][0][1]-tr[1][0][1], tr[0][m-1][1]-tr[1][m-1][1] if m else None)

if __name__ == '__main__':
    parts = sys.argv[1:] or ['mult', 'tab', 'meet', 'neg', 'indep']
    for p in parts: globals()['part_' + p]()
