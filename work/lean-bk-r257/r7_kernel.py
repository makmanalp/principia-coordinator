"""Kernel vector of the R7 matrix mod p = 1015513 (certificate for det = 0 mod p)."""
p = 1015513
print("prime:", all(p % d for d in range(2, int(p**0.5) + 1)))
word = "111111011101101001011110000"
P, K = len(word), word.count("1")
t = [i for i, b in enumerate(word) if b == "1"]
print("t =", t)
tt = lambda m: t[m % K] + P * (m // K)
M = [[pow(2, tt(i + j), p) for j in range(K)] for i in range(K)]
# nullspace mod p by Gaussian elimination
A = [r[:] for r in M]
piv = []
r = 0
for c in range(K):
    pr = next((i for i in range(r, K) if A[i][c]), None)
    if pr is None:
        continue
    A[r], A[pr] = A[pr], A[r]
    inv = pow(A[r][c], -1, p)
    A[r] = [x * inv % p for x in A[r]]
    for i in range(K):
        if i != r and A[i][c]:
            f = A[i][c]
            A[i] = [(x - f * y) % p for x, y in zip(A[i], A[r])]
    piv.append(c)
    r += 1
free = [c for c in range(K) if c not in piv]
print("rank", r, "free", free)
f = free[0]
v = [0] * K
v[f] = 1
for i, c in enumerate(piv):
    v[c] = (-A[i][f]) % p
assert all(sum(M[i][j] * v[j] for j in range(K)) % p == 0 for i in range(K))
print("v =", v)
