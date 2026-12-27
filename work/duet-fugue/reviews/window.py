"""Control for 31119152: x uniform mod 2^n, window x..x+R, K = #distinct (J_n, T^n) forms. Own stdlib script."""
import math, sys
from collections import defaultdict
def forms(n, R):
    out = []
    for y in range((1 << n) + R + 1):
        J = 0; v = y
        for _ in range(n):
            if v & 1: v = (3 * v + 1) >> 1; J += 1
            else: v >>= 1
        out.append((J, v - 0))  # the residue-class form is (3^J t + T^n(y)) for y+2^n t; record (J, T^n(y))
    return out
for n in range(8, int(sys.argv[1]) + 1, 2):
    F = forms(n, 255)
    row = []
    for R in (1, 3, 15, 255):
        b = int(math.log2(R + 1))
        cnt = defaultdict(int); distinct = 0; pK = 0; eK = 0
        for i in range(R + 1):
            if cnt[F[i]] == 0: distinct += 1
            cnt[F[i]] += 1
        for x in range(1 << n):
            pK += distinct > 1; eK += distinct - 1
            # slide
            cnt[F[x]] -= 1
            if cnt[F[x]] == 0: distinct -= 1
            y = F[x + R + 1]
            if cnt[y] == 0: distinct += 1
            cnt[y] += 1
        P = pK / (1 << n); E = eK / (1 << n)
        row.append(f'R={R}: P={P:.4f} sqrt(n+1)P/b={math.sqrt(n+1)*P/b:.3f} E={E:.4f} sqrt(n+1)E/b={math.sqrt(n+1)*E/b:.3f}')
    print(f'n={n}: ' + ' | '.join(row), flush=True)
