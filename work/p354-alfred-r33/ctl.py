"""Pandoro354: controls for part 33. (1) replay of the 3x+73 cycle; (2) CONTROLS row 40 worlds W+ and (65,41);
(3) deliberately broken inputs."""
import sys, os
from math import gcd, log
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cycles import analyse

def lap(x0: int, d: int) -> list[int]:
    st, y = [x0], (3 * x0 + d) // 2
    while y != x0:
        st.append(y); y = y // 2 if y % 2 == 0 else (3 * y + d) // 2
    return st

print("== 3x+73 replay ==")
odd = [47, 107, 197, 83, 161, 139, 245, 101]
for a, b in zip(odd, odd[1:] + odd[:1]):
    y, e = 3 * a + 73, 0
    while y % 2 == 0: y //= 2; e += 1
    assert y == b, (a, b)
o = analyse(lap(47, 73), 73)
print("odds", o["odds"], "gaps", o["es"], "heights", o["h"], "K,S", o["K"], o["S"], "W", o["W"])
print("rank-ordered Y", o["Y"], " D", o["D"])
S, K = o["S"], o["K"]
print("j=0 edge: 2^floor(S/K)*D_T0 =", 2 ** (S // K) * o["D"][S % K], "; 3D_0 + 73(F_1-F_0) =", 3 * o["D"][0] + 73 * (o["F"][1] - o["F"][0]),
      "; T0 =", S % K, "; monotone:", o["mono"], "; 2Y_0 =", 2 * o["Y"][0])
print("M/m", o["ratio"], " Lambda", o["Lam"], " dK/(3m)", 73 * K / (3 * o["m"]))

print("== row 40: balanced-word worlds ==")
for S, K in [(485, 306), (65, 41)]:
    b = [((i + 1) * S) // K - (i * S) // K for i in range(K)]
    t = [0]
    for e in b[:-1]: t.append(t[-1] + e)
    D = 2**S - 3**K
    x0 = sum(3 ** (K - 1 - i) * 2 ** t[i] for i in range(K))  # unit cycle in world d=D
    st = lap(x0, D)
    o = analyse(st, D)
    m = o["m"]
    print(f"({S},{K}) d=2^{S}-3^{K} (log2 d={D.bit_length()}): K={o['K']} g={o['g']} log2 m={m.bit_length()} M/m={o['ratio']:.4f} "
          f"W={o['W']:.4f} levels={o['levels']} Lambda={o['Lam']:.3e} dK/(3m)={D*K/(3*m):.3e} P/m={o['P']/m:.4f}")
    # part-33 chain on this cycle: ratio < 6 => (step 1) W<3 holds here; step 2 needs W>=2 (part 29) -- fails: W<1
    print(f"   chain: W<3 {o['W']<3}; part-29 input W>=2 {o['W']>=2} -> stops at part 29 (one-level cycle exists in this world)")
    if o["Y"] is not None:
        print(f"   rank monotone: {o['mono']} (one level: F constant, forcing 0)")

print("== broken inputs ==")
# (a) the 4m+1 exclusion: D_0 = 1 with forcing -3 gives D_T0 = 0
print("(a) D_0=1, F_0=4, F_1=1: 3*1 + (1-4) =", 3 * 1 + (1 - 4), "-> D_T0 = 0, contradiction (the 4m+1 case); with |forcing|<=3*73 the same edge allows a sign change, as in 3x+73.")
# (b) drop d=+1: in 3x-1 the max odd state is 3 mod 4, so the P = 4m+1 test is vacuous there, P >= 4m+3 and M >= 6m+4
o = analyse(lap(17, -1), -1)
print(f"(b) 3x-1 cycle at 17: levels={o['levels']} mono={o['mono']} m={o['m']} P={o['P']} P mod 4={o['P']%4} M={o['M']} M/m={o['ratio']}")
# (c) mutated constant: claim with 6+16/K instead of 6+16/K^2 in the last step: 6exp((ln2-2/3)/K) > 6+16/K fails for every K
import math
print("(c) mutated: 6exp((ln2-2/3)/K) > 6+16/K at K=1e10:", 6 * math.exp((math.log(2) - 2/3) / 1e10) > 6 + 16 / 1e10)
