"""Coda: rows, widths, jump inequalities and grid constants for alfredrossi c2390a37 (h=53 list). Writes rows.txt (A v)."""
from decimal import Decimal as Dm, getcontext
getcontext().prec = 150
ln2, ln3 = Dm(2).ln(), Dm(3).ln(); Q = 3 ** 18
lo_g = (1 / (2 * ln2) - Dm(4) / 306 - Dm("0.002")) / 4
print(f"grid lower bound (1/(2ln2)-4/306-.002)/4 = {float(lo_g):.6f} (> .17: {lo_g > Dm('0.17')})")
A = [49]
for _ in range(244): A.append(4438 * A[-1] // 4272)
print("A_244 =", A[244], "(claimed 390654)")
vch = [(0,44),(14,45),(37,46),(53,45),(73,46),(99,47),(102,46),(109,47),(145,48),(179,49),(204,50),(209,49),(218,50)]
fr = [((0,52),(18340740190704,11571718688839,8573543875303,5409303924479)),((53,101),(2467426381869737,1556772719068786,18340740190704,11571718688839)),
      ((102,208),(83130157078217,52449289519716,683381996816440,431166034846567)),((209,233),(1449894150711097,914781359212850,683381996816440,431166034846567)),
      ((234,244),(766512153894657,483615324366283,2982918458500411,1882012007945416))]
def vof(j): return [v for (r, v) in vch if r <= j][-1]
def frof(j): return next(p for (a, b), p in fr if a <= j <= b)
rows = []; prev_u = None; okcov = True; w1 = w2 = Dm(0); okdet = True; okint = True
for j, a in enumerate(A):
    T = a * 2 ** 53 * Q; v = vof(j); W = 2 ** v
    lo = -(-1000 * T // 4438); hi = 1000 * T // 4272
    l, u = max(lo, 2 ** 85), min(hi, 2 ** 98)
    if l > u: print("empty row", j); continue
    if prev_u is None and l != 2 ** 85: okcov = False
    if prev_u is not None and l > prev_u + 1: okcov = False
    prev_u = u
    aa, b, c, d = frof(j)
    if c * b - aa * d != 1: okdet = False
    thr = Dm(W) / Dm(T + W)
    s1 = b * ln3 - aa * ln2 + (Dm("0.731") * b + 306) / (3 * Dm(l))
    s2 = c * ln2 - d * ln3 - Dm("0.17") * d / (3 * Dm(u)) + Dm(306) / (3 * Dm(l))
    w1 = max(w1, s1 / thr); w2 = max(w2, s2 / thr)
    if not (4 * u <= T and T + W <= 8 * l): okint = False
    rows.append((a, v))
print("rows:", len(rows), "| cover [2^85,2^98]:", okcov and prev_u >= 2 ** 98, "| det ok:", okdet, "| interior:", okint)
print(f"max ratio forward {float(w1):.6f} (< .999479), backward {float(w2):.6f} (< .996497)")
open("rows.txt", "w").write("".join(f"{a} {v}\n" for a, v in rows))
# final Farey claim at m > 2^98
pairs = ((766512153894657, 483615324366283), (2216406304605754, 1398396683579133))
(p1, q1), (p2, q2) = pairs
print("det of final neighbors:", p2 * q1 - p1 * q2, "; p1/q1 < log2 3 < p2/q2:", Dm(p1) / q1 < ln3 / ln2 < Dm(p2) / q2)
print("3*2^98*(p2 ln2 - q2 ln3)/q2 =", float(3 * Dm(2) ** 98 * (p2 * ln2 - q2 * ln3) / q2), "(> .731 needed)")
print("K >= q1+q2 =", q1 + q2, " S >= p1+p2 =", p1 + p2)
print("window count b+d+18+150 for last pair:", 483615324366283 + 1882012007945416 + 168, "(claimed 2365627332311867)")
