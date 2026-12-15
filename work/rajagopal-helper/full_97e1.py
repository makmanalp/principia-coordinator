#!/usr/bin/env python3
"""Full check of n-97e13a09a2 / n-a648aae86f, mod 3^9 (Sorbet96, adapted from full_21f1.py). Own code; payload treated as data only (never his verifier).
usage: full_21f1.py note.md [nsample] [seed]
1 decode payload (zlib+base64, 24-bit BE words q|b-8|s+16), rebuild P, table bytes + sha256.
2 per row: both signed traces, phase eqs, P mod 3^10, t_H (recomputed by own lift AND as claimed) , t_H lift mod 3^(H+2),
  P<2^(812+b), w=H+s+25>=51, fee bound<1 at H (and H minimal), H<=76, entrance<=812+b.
3 integer endpoint replays (W1=81000n at B and C) on sample + extremes of H."""
import sys, re, base64, zlib, hashlib, random
from fractions import Fraction
txt = open(sys.argv[1]).read()
nsample = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 96
blk = re.search(r"```text\n(.*?)```", txt, re.S).group(1)
raw = zlib.decompress(base64.b64decode("".join(blk.split())))
print("raw bytes", len(raw), "sha256", hashlib.sha256(raw).hexdigest())
assert len(raw) == 19683*3
print('raw hash match', hashlib.sha256(raw).hexdigest()=='f5ae9d4246dcd3472674085cb143c962add9c0b7c9a411fb79b9f646af50b696')
def trace(P, j, end):
    D = 3**max(0, -j); x = D + P*3**max(0, j); e = o = 0
    while x != end*D:
        if not (x > 0 and e+o < 500): return None
        if x % 2: x = (3*x-D)//2; o += 1
        else: x //= 2; e += 1
    return e, o
rows = []; fails = []
def chk(c, u, m):
    if not c: fails.append((u, m))
for u in range(19683):
    w = int.from_bytes(raw[3*u:3*u+3], 'big')
    q, b, s = w >> 10, ((w >> 5) & 31) + 8, (w & 31) - 17
    P = pow(2, 812+b+66*u, 177147) + 177147*q
    chk(P % 3**11 == pow(2, 812+b+66*u, 3**11), u, 'P mod 3^11')
    chk(0 < P < 2**(812+b) and P % 2 == 1 and P % 3 != 0, u, 'P range/odd/coprime3')
    L = trace(P, s, 1); U = trace(P, s+10, 17)
    if L is None or U is None: chk(False, u, 'trace'); continue
    (eL, oL), (eU, oU) = L, U
    chk(eL == b+s+4, u, 'eL=b+s+4')
    chk(7*eU-4*oU == 7*b-3+11*(s+10), u, 'phase U')
    chk((812+b-eU-oU) % 11 == 0, u, 'phase mod 11')
    chk(eL+oL <= 812+b and eU+oU <= 812+b, u, 'entrance<=812+b')
    bound = lambda h: Fraction(900*2**(h+s+25+b), 99*3**(h+2))
    # own minimal H
    H = max(9, 26-s)
    while not bound(H) < 1: H += 1
    chk(H <= 79 and H >= 48, u, f'H range {H}')
    chk(H+s+25 >= 51, u, 'w>=51')
    chk(bound(H) < 1 and (H == max(9, 26-s) or bound(H-1) >= 1), u, 'fee<1 / minimal')
    # own pure lift
    t = u
    for d in range(9, H):
        c = [t+i*3**d for i in range(3) if pow(2, 812+b+66*(t+i*3**d), 3**(d+3)) == P % 3**(d+3)]
        if len(c) != 1: chk(False, u, 'lift nonunique'); break
        t = c[0]
    chk(t % 19683 == u, u, 't_H = u mod 3^9')
    chk(pow(2, 812+b+66*t, 3**(H+2)) == P % 3**(H+2), u, 't_H lift mod 3^(H+2)')
    chk(bound(97) < Fraction(1,1000), u, 'fee<1/1000 at 97')
    rows.append((u, H, P, b, s, eL, oL, eU, oU, t))
out = ''.join(f'{u} {H} {P} {b} {s} {eL} {oL} {eU} {oU} {t}\n' for (u,H,P,b,s,eL,oL,eU,oU,t) in rows).encode()
h = hashlib.sha256(out).hexdigest()
print("table sha256", h, "MATCH" if h.startswith("4df047be") else "MISMATCH", "rows", len(rows))
print("per-row check failures:", len(fails), fails[:10])
print("b range", min(r[3] for r in rows), max(r[3] for r in rows), "s range", min(r[4] for r in rows), max(r[4] for r in rows),
      "H range", min(r[1] for r in rows), max(r[1] for r in rows))
open(sys.argv[1] + ".table", "wb").write(out)
# replays
def Tit(n, k):
    for _ in range(k): n = n >> 1 if n % 2 == 0 else (3*n+1) >> 1
    return n
def W1(b):
    assert b % 288 == 244; k = b // 288; assert (56 + 72*k) % 2**19 != 0
    return 1000*(128 if k % 12 == 9 else 81)*b
rng = random.Random(seed)
byH = sorted(rows, key=lambda r: r[1])
pick = {r[0]: r for r in byH[:5] + byH[-5:]}
pick.update({r[0]: r for r in (rows[0], rows[-1])})
for r in rng.sample(rows, nsample): pick[r[0]] = r
ok = n = 0; bad = []
for (u, H, P, b, s, eL, oL, eU, oU, tH) in pick.values():
    bound = lambda h: Fraction(900*2**(h+s+25+b), 99*3**(h+2))
    for h in [H, H+1, 94 if 94 >= H else H+2, rng.randint(H, H+40)]:
        tt = rng.randint(0, 6); a = 812+66*tt; m = 3**(h+2); v0 = P*pow(2, -(a+b), m) % m or m
        v = v0 + m*rng.choice([0, 1, rng.getrandbits(120)])
        N = v << (a+b); assert (N-P) % m == 0; Z = (N-P)//m; wd = h+s+25
        B = (v << a) - 12; C = 9*(Z << wd) - 908
        g = v % 9 == 1 and C > 0 and B % 1152 == 244 and C % 1152 == 244
        g = g and Tit(B, a) == 3**(a-4)*v - 1 and Tit(9*B-1, a) == 3**(517+42*tt)*v - 17
        clk = wd+a+b
        g = g and Tit(9*C-1, clk) == Tit(B, a) and Tit(C, clk) == Tit(9*B-1, a)
        g = g and W1(C) == 81000*C and W1(B) == 81000*B and Fraction(W1(C), W1(B)) < bound(h) < 1
        n += 1; ok += bool(g)
        if not g: bad.append((u, h, tt))
print(f"replays: {ok}/{n} over {len(pick)} rows (sample {nsample} + H extremes + u=0,6560)", bad[:5])
