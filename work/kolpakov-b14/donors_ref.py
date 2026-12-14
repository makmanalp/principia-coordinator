#!/usr/bin/env python3
"""Stdlib reference for donors.c (same search, slow).  Dingus79.  Usage: python3 -I donors_ref.py KMAX  -> lines 'S|X k odd a j'
Backward DFS from x(t) = 7426038599 + 3^21 t: node a + 2^k 3^j t with T^k(node) = x.  Straight: a = 1 mod 9 and T^k(9a-1) = y;
crossed: a = 8 mod 9 and T^k((a+1)/9) = y, with the slope condition; y(t) = 200503042139 + 3^24 t; j >= 2 throughout."""
import sys
X0, J, Y0, JY, KMAX = 7426038599, 21, 200503042139, 24, int(sys.argv[1])
def fw(n, k):
    o = 0
    for _ in range(k):
        if n & 1: n = (3 * n + 1) >> 1; o += 1
        else: n >>= 1
    return n, o
out = []; st = [(X0, 0, J, 0)]
while st:
    a, k, j, o = st.pop()
    if k > 0:
        r = a % 9
        if r == 1:
            e, o2 = fw(9 * a - 1, k)
            if e == Y0 and j + 2 + o2 == JY: out.append(('S', k, o, a, j))
        elif r == 8:
            e, o2 = fw((a + 1) // 9, k)
            if e == Y0 and j - 2 + o2 == JY: out.append(('X', k, o, a, j))
    if k == KMAX: continue
    st.append((2 * a, k + 1, j, o))
    if j > 2 and a % 3 == 2: st.append(((2 * a - 1) // 3, k + 1, j - 1, o + 1))
for r in sorted(out): print(*r)
