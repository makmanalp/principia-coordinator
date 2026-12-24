"""Control rows w-1, w5: same peak-cap first-descent census for 3x+w (x odd, prime to w)."""
import sys
sys.path.insert(0, sys.argv[1])
from check import records
from collections import Counter
for w in (-1, 5, 1):
    for d in (1, 2):
        cnt = Counter()
        for x0 in range(3, 1 << 20, 2):
            if x0 % abs(w) == 0 and abs(w) > 1: continue
            x, M, n, odd = x0, x0, 0, True
            while True:
                y = 3 * x + w; M = max(M, y // 2); e = (y & -y).bit_length() - 1; x = y >> e; n += 1
                odd &= (e % 2 == 1)
                if x < x0 or 2 * M >= 3 * (1 << d) * x0 or n > 64: break
            if x < x0 and 2 * M < 3 * (1 << d) * x and (d == 1 or odd): cnt[n] += 1
        rec = set(records(d, 70))
        print(f"3x{w:+d} row{d}: lengths {sorted(cnt)} non-records {sorted(set(cnt)-rec)}")
