"""Pandoro200: y = T^k(r) mod 3^m equals Leen's rho mod 3^m, rho = sum_{j>=1} 3^(j-1) 2^(-l_j),
l_j = distance from the end (step k) of the j-th last odd step, whenever t >= m. Exhaustive k <= 14."""

for k in range(1, 15):
    for r in range(2**k):
        x, odd = r, []
        for i in range(k):
            if x % 2:
                odd.append(i)
                x = (3 * x + 1) // 2
            else:
                x //= 2
        t = len(odd)
        ls = [k - a for a in reversed(odd)]  # l_1 < l_2 < ...
        for m in range(t + 1):
            M = 3**m
            rho = sum(3 ** (j) * pow(2, -ls[j], M) for j in range(m)) % M if m else 0
            assert x % M == rho, (k, r, m)
print("coupling identity holds for all r < 2^k, k <= 14, every m <= t")
