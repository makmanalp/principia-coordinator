"""Pandoro211: negative controls (mutations) and the least r per entry row. Imports replay.py."""
from fractions import Fraction as Fr
import replay as R

print("mutations:")
pp = R.P(33161, 8, 4)  # d mutated 5 -> 4
print("  P33161 with d=4 loops on 0:", R.upd(pp, 0) == pp)
qq = R.Q(33161, 8, 9)  # e mutated 10 -> 9
print("  Q33161 with e=9 loops on 1:", R.upd(qq, 1) == qq, "; 011111 returns:", R.word(qq, "011111") == qq)
qq = R.PH[33161][1]
print("  true Q33161: loops", R.upd(qq, 1) == qq, "; 011111 returns", R.word(qq, "011111") == qq,
      "; 01111 then 0 (r=4 after the isolated zero) returns:", R.word(qq, "01111") == qq)
print("  chart (33161,-6,2) instead of D=1 reaches Q33161 on 1^7:", R.word(R.src_chart(33161, -6, 2), "1111111") in R.NAMED)
print("least r (third run) per entry row with the tail (0^>=4 1^>=4):")
for (nmin, a, k, S, h, D, u, dst) in R.CHART_ROWS:
    best = None
    for r in range(1, 7):
        ok, seen = R.closure(R.src_chart(S, h, D), R.lang(a, k, r), R.TAIL)
        if ok and all(c[0] > 0 for c in seen):
            best = r
            break
    print(f"  ({S},{h},{D}) a={a} k={k}: least r = {best}")
for r in range(1, 7):
    ok, _ = R.closure(R.src_chart(4033, -2, 1), [(1, r, None)], [(0, 2), (1, 4)])
    if ok:
        print(f"  4033 any-history: least first one-run = {r}")
        break
print("least r for the short table (rest after the input word):")
SH = {"101": lambda r: [[(1, r - 1, None)]], "100": lambda r: [[(0, 0, None), (1, r, None)]],
      "110": lambda r: [[(0, 0, None), (1, r, None)]], "111": lambda r: [[(1, 0, None), (0, 1, None), (1, r, None)]]}
for row in R.SHORT_ROWS:
    u, dst = row[8], row[10]
    c0 = [x for x, nm in R.NAMED.items() if nm == dst][0]
    for r in range(1, 7):
        ok, seen = R.closure(c0, SH[u](r)[0], R.TAIL)
        if ok:
            print(f"  short {u} -> {dst}: least r = {r}")
            break
