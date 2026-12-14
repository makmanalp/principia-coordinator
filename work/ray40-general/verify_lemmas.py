"""Exact-integer replay of the drafts D1-D4 (delegate_drafts.txt).  usage: verify_lemmas.py kelvin_offsets.tsv"""
import sys, random
def T(n): return (3 * n + 1) // 2 if n % 2 else n // 2      # also on negative integers
def Tn(n, k):
    for _ in range(k): n = T(n)
    return n
random.seed(1); n1 = n2 = n3 = n4 = 0
# D1
for _ in range(200000):
    j = random.randint(1, 12); M = random.randint(-10**9, 10**12); c = random.randint(-10**7, 10**7)
    L = 3 ** j * M + c
    if M % 2 == 0: exp = 3 ** j * T(M) + c // 2 if c % 2 == 0 else 3 ** (j + 1) * T(M) + (3 * c + 1) // 2
    else: exp = 3 ** j * T(M) + (3 * c + 1 - 3 ** j) // 2 if c % 2 == 0 else 3 ** (j - 1) * T(M) + (c - 3 ** (j - 1)) // 2
    assert T(L) == exp; n1 += 1
# D2
for M in range(1, 400000):
    x, a = M, 0
    while x % 2 == 1 and a < 60: x = T(x); a += 1
    if x % 4 == 2:
        assert Tn(3 * M + 2, a + 2) == Tn(M, a + 2), M; n2 += 1
# D3
RAYS = [(27023769890578, 21134460321792, 30, 40125677255, 22, 1, -4), (178487402196754, 2**30 * 3**11, 30, 88341090373, 23, 1, -1),
        (35829795024658, 2**29 * 3**11, 29, 11822470835, 22, 3, -1)]
for A, S, clk, a0, k0, j1, c1 in RAYS:
    for t in list(range(300)) + [random.randrange(10**30) for _ in range(300)]:
        B = A + S * t; N = a0 + 3 ** k0 * t
        assert Tn(B, clk) == N and Tn(9 * B - 1, clk) == 3 ** j1 * N + c1; n3 += 1
# D4: every helper of the table against its offsets
A, S, clk, a0, k0 = RAYS[0][:5]
for l in open(sys.argv[1]):
    w = l.split("\t")
    if w[0] == "X" or "/" in w[4] or "/" in w[6]: continue
    X, Y, c, jl, cl, ju, cu = int(w[0]), int(w[1]), int(w[2]), int(w[3]), int(w[4]), int(w[5]), int(w[6])
    if jl < 0 or ju < 0: continue
    for t in (0, 1, 2, 12345, random.randrange(10**25)):
        N = a0 + 3 ** k0 * t; f = X + Y * t
        assert Tn(f, c) == 3 ** jl * N + cl and Tn(9 * f - 1, c) == 3 ** ju * N + cu
    n4 += 1
print("D1 %d cases, D2 %d cases, D3 %d cases, D4 %d helpers x 5 parameters: all exact" % (n1, n2, n3, n4))
