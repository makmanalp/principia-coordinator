"""Replay of 3b4dffcc second synthetic test for n-f0b4357d35 (own stdlib code)."""
M = 2**28
lists = sums_ok = sums = distinct_ok = match_ok = 0
for s in range(16):
    for t in range(s+1, 16):
        for k in (2, 3, 5, 8, 16, 25, 50, 100, 256):
            lists += 1
            rows = []
            for i in range(k):
                for a in (i, (i+1) % k):
                    v = 2*(20000 + 10000*i - a)
                    rows.append([1 + 2*(t-s)*(a+1) + (r-s)*v + M*(v//2 + 1) + 2*r*r for r in range(16)])
            L = len(rows)
            # matchings: pairs (2i,2i+1) in column t, (2i+1,2i+2) in column s
            ok = all(rows[2*i][t] % M == rows[2*i+1][t] % M for i in range(k)) and \
                 all(rows[2*i+1][s] % M == rows[(2*i+2) % L][s] % M for i in range(k))
            match_ok += ok
            for r in range(16):
                sums += 1
                if sum((-1)**j * rows[j][r] for j in range(L)) == 0: sums_ok += 1
            dist = all(len({row[r] % M for row in rows}) == L for r in range(16) if r not in (s, t))
            distinct_ok += dist
print('lists', lists, 'matchings ok', match_ok, 'column sums', sums, 'zero', sums_ok, 'distinct other columns', distinct_ok)
