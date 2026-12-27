"""Coda: sanity replay for erichou msg 4113cc67 (stdlib, exact Fractions).
(1) V_j(w) = 2^t T^t(w) / 3^j after the j-th odd step (t = date just after it); equal (rank,date,integer) => equal V thereafter.
(2) For an anchor Z and starts w<z sharing a node before both thresholds, a_w <= a_z."""
from fractions import Fraction as Fr
import random

def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2

def hist(w, steps):
    """list of (date t, rank j, state, V_j) at each odd departure and the running V."""
    x, j, V, out = w, 0, Fr(w), []
    for t in range(steps):
        if x % 2 == 1:
            V += Fr(2 ** t, 3 ** (j + 1)); j += 1
            x = T(x)
            assert V == Fr(2 ** (t + 1) * x, 3 ** j), (w, t)
            out.append((t + 1, j, x, V))
        else:
            x = T(x)
    return out

random.seed(1)
checked = 0; ordered = 0; viol = 0
for _ in range(400):
    Z = random.randrange(10 ** 6, 2 * 10 ** 6)
    hZ = hist(Z, 200)
    VZ = {j: V for (_, j, _, V) in hZ}
    # starts below Z that share a node (date, rank, state) with each other
    starts = random.sample(range(Z // 2, Z), 300)
    nodes = {}
    for w in starts:
        for (t, j, x, V) in hist(w, 200):
            nodes.setdefault((t, j, x), []).append((w, V))
    for key, lst in nodes.items():
        if len(lst) < 2: continue
        Vs = {V for _, V in lst}
        assert len(Vs) == 1  # equal node => equal V
        checked += 1
    # threshold ordering for pairs merged at a node
    for key, lst in nodes.items():
        if len(lst) < 2: continue
        t0, j0, _ = key
        ws = sorted(w for w, _ in lst)
        def a(w):
            h = {j: V for (_, j, _, V) in hist(w, 200)}
            for j in range(0, 120):
                Vw = h.get(j, Fr(w)) if j else Fr(w)
                if j not in VZ and j: break
                if 3 * ((VZ[j] if j else Fr(Z)) - Vw) <= 2 * (Z - w): return j
            return None
        aa = [a(w) for w in ws]
        for (w1, a1), (w2, a2) in zip(zip(ws, aa), zip(ws[1:], aa[1:])):
            if a1 is None or a2 is None or a1 < j0 + 1 or a2 < j0 + 1: continue  # need both thresholds after the shared node
            ordered += 1
            if a1 > a2: viol += 1
        break
print("V identity asserted on every odd step; equal-node pairs with equal V:", checked)
print("ordered pairs tested (both thresholds after the shared node):", ordered, " violations of a_w <= a_z:", viol)
