#!/usr/bin/env python3
"""Independent exact checker for Kudeba's growth-free Fixed170 numerics (Pandoro119, 15 Dec 2026).
Reads Lean files AS DATA ONLY (regex extraction of integer arrays). Stdlib only, exact Fractions.
usage: python3 -I check_fixed170.py <canonical PairPotentialGrowth.lean> <canonical Paper206Prefix.lean>
                                   <his Native170SharperGrowth.lean> <his Native170GrowthFree.lean>
"""
import re, sys, math
from fractions import Fraction as Fr

ppg, p206, sharp, gfree = [open(f, encoding='utf-8').read() for f in sys.argv[1:5]]

def arr1(txt, name):
    m = re.search(r'def ' + name + r' : Array ℕ := #\[(.*?)\]', txt, re.S)
    return [int(x) for x in re.findall(r'\d+', m.group(1))]
def arr2(txt, name):
    m = re.search(r'def ' + name + r' : Array \(Array ℕ\) := #\[(.*?)\]\]', txt, re.S)
    rows = m.group(1).split('],')
    return [[int(x) for x in re.findall(r'\d+', r)] for r in rows]

# ---- canonical edge data (Cap169PairWeights, landed) ----
cw = ppg[ppg.index('namespace CollatzConjecture.Cap169PairWeights'):]
src = arr1(cw, 'sourceTable'); cut = arr2(cw, 'cutTable'); lev = arr1(cw, 'levelTable')
assert len(src) == 32 and len(cut) == 32 and all(len(r) == 32 for r in cut) and len(lev) == 16
def code(i, j, k): return (cut[i][j] >> (4 * k)) % 16
EN = [[[min(src[i] * src[j], lev[code(i, j, k)] if code(i, j, k) < 16 else 0) for k in range(32)]
       for j in range(32)] for i in range(32)]
# ---- his weights ----
W = arr2(sharp, 'weightTable'); assert len(W) == 32 and all(len(r) == 32 for r in W)
mu = Fr(3641, 2500); C = Fr(151, 125); D = Fr(263, 200); theta = Fr(317, 200)
out = []
def P(*a): print(*a); out.append(' '.join(map(str, a)))

# 1. 32768 edge comparisons, exact
worst = None; viol = 0
for i in range(32):
    for j in range(32):
        for k in range(32):
            lhs = 2500**2 * EN[i][j][k] * W[j][k]; rhs = 400000000 * 3641**2 * W[i][j]
            if lhs > rhs: viol += 1
            r = Fr(lhs, rhs)
            if worst is None or r > worst[0]: worst = (r, i, j, k)
P('edge comparisons: 32768 checked, violations', viol, '; tightest lhs/rhs =', float(worst[0]), 'at', worst[1:],
  '; exact tight' if worst[0] == 1 else '')
zlo = min(map(min, W)); zhi = max(map(max, W))
P('weight range', zlo, zhi, ' stated 1000000000000 1229522000692 ->', zlo == 10**12 and zhi == 1229522000692)
# 2. side conditions
g_l = theta**2 * zhi; g_r = C**2 * mu**2 * zlo
P('guard theta^2 zhi <= C^2 mu^2 zlo:', g_l <= g_r, ' ratio', float(g_l / g_r))
P('  smallest C allowed by guard =', math.sqrt(float(g_l / (mu**2 * zlo))), ' (C used 1.208)')
conds = {'1<=mu': (1, mu), '1<=D': (1, D), 'C<=D': (C, D), 'C*theta<=D*mu': (C * theta, D * mu),
         'Hstar<=F': (20000, 22000), 'theta*Hstar<=mu*F': (theta * 20000, mu * 22000), '1<=C': (1, C)}
for n, (a, b) in conds.items():
    P(' ', n, a <= b, ' margin', float(b - a), ' ratio', float(Fr(a) / b))

# 3. budgets
def caps(name): return arr1(p206, name)
budgets = [('345', 98, 95, 1721039188200292347893905, 66318138875505520153733),
           ('96', 111, 108, 7736332199829210068325, 500015672040975738897),
           ('81', 114, 111, 205632218873398596256, 161860771459974925206),
           ('76', 116, 113, 77692117359936589403, 76309791230247717992)]
def budget(u, t, a, M=169, mu_=mu, D_=D):
    s = Fr(0)
    for j in range(M):
        s += Fr(u[j], 10**9) if j < t else D_ * mu_**(j - a) * Fr(u[a], 10**9)
    return s
for name, t, a, cap, claimed in budgets:
    u = caps('caps' + name)
    assert len(u) >= t, (name, len(u))
    # also the stated theorem form must match his Lean file text
    assert re.search(r'budget%s : \(∑ j∈range 169,profile Paper206Prefix.certifiedCaps%s %d %d j\)<\s*\(%d:ℚ\)' % (name, name, t, a, cap), gfree)
    b = budget(u, t, a)
    ceil = -((-b.numerator) // b.denominator)
    P('budget', name, 't=%d anchor=%d' % (t, a), 'len(caps)=%d' % len(u), 'u0=%d' % u[0],
      'floor u_anchor>=22e12:', u[a] >= 22 * 10**12,
      '| ceil(sum)=%d claimed=%d match=%s | cap=%d | holds=%s ratio=%.9f margin=%.4e'
      % (ceil, claimed, ceil == claimed, cap, b < cap, float(b / cap), float(cap - b)))
    # anchor optimality
    best = min(((budget(u, t, aa), aa) for aa in range(t) if u[aa] >= 22 * 10**12), default=None)
    P('   best anchor over a<t:', best[1], 'ratio %.9f' % float(best[0] / cap))
    # prefix vs tail share
    pre = sum(Fr(x, 10**9) for x in u[:t]); P('   prefix share %.4f' % float(pre / b))
    # M=170 probe (same cap, same constants) -- necessary-condition probe only
    b170 = budget(u, t, a, M=170)
    P('   with 170 summands (same cap): ratio %.6f holds=%s' % (float(b170 / cap), b170 < cap))
    # largest rate mu' (D fixed) for which the budget still holds, by bisection on rationals
    lo, hi = Fr(14, 10), Fr(15, 10)
    for _ in range(40):
        mid = (lo + hi) / 2
        if budget(u, t, a, mu_=mid) < cap: lo = mid
        else: hi = mid
    P('   budget holds for all mu <= %.8f (D=263/200 fixed)' % float(lo))
    lo, hi = Fr(1), Fr(2)
    for _ in range(40):
        mid = (lo + hi) / 2
        if budget(u, t, a, D_=mid) < cap: lo = mid
        else: hi = mid
    P('   budget holds for all D <= %.6f (mu fixed)' % float(lo))
open(sys.argv[5] if len(sys.argv) > 5 else '/dev/null', 'w').write('\n'.join(out) + '\n')
