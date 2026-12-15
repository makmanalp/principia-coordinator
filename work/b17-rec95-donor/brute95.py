#!/usr/bin/env python3
"""Independent control (no pair law, no pruning): enumerate every backward form from the head x(w) = X0 + 3^35 w on
the whole line (exact integers), and test the partner arm by exact forward iteration of the affine form.
Pandoro107, stdlib.  Map T(2u)=u, T(2u+1)=3u+2.
Usage: python3 -I brute95.py R KB     prints S|X K o e word  for every caller with clock <= KB (FAM 0, no residue filter)."""
import sys
L0, L1 = 13091596224496118, 16677181699666569
def fwd(a, b, k):
    for _ in range(k):
        if b % 2: return None
        if a % 2 == 0: a, b = a // 2, b // 2
        else: a, b = (3 * a + 1) // 2, 3 * b // 2
    return a, b
R, KB = int(sys.argv[1]), int(sys.argv[2])
x0, x1 = L0 + R * L1, 3 * L1; y0, y1 = 81 * x0 - 44, 81 * x1
out = []
stack = [(x0, x1, '', 0)]
while stack:
    A, B, w, o = stack.pop()
    k = len(w)
    if k > 0:
        # straight: D = node, 9D-1 must reach y
        if fwd(9 * A - 1, 9 * B, k) == (y0, y1): out.append('S %d %d 0 %s' % (k, o, w))
        # crossed: 9D-1 = node, D must reach y
        if (A + 1) % 9 == 0 and B % 9 == 0 and fwd((A + 1) // 9, B // 9, k) == (y0, y1): out.append('X %d %d 0 %s' % (k, o, w))
    if k == KB: continue
    stack.append((2 * A, 2 * B, w + '0', o))
    if B % 3 == 0 and (2 * A - 1) % 3 == 0: stack.append(((2 * A - 1) // 3, 2 * B // 3, w + '1', o + 1))
for s in sorted(out): print(s)
print('# brute R=%d KB=%d: %d callers' % (R, KB, len(out)), file=sys.stderr)
