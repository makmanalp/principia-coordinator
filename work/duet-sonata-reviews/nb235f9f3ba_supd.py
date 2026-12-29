# Own replay (Sonata) of the identities in Anton's supplement D (note n-b235f9f3ba), exact integers.
# A test (r, h) at the current x requires x = r mod 2^h and advances h shortcut steps. Start: 3^28 | 64 m + 87 and test (7, 4);
# then returns (63, 7) or (686820351, 30) in any order; then an exit (68470783, 27) or (23778303, 25). With i the total clock:
#   y = 2^28 (4096 m + 5568)/3^28 - 1,  0 < 16 y < m,  T^i m = T^(i+40) y.
# A(m) = 4096 m + 5567, B(x) = 8192 x + 9063: T^28 y = A(m); T^3 A(m) = B(T^4 m); returns commute with B; at an exit T^(h+13) B(x) = T^h x.
import random, sys
def T(x): return x >> 1 if x % 2 == 0 else (3*x + 1) >> 1
def Tn(x, n):
    for _ in range(n): x = T(x)
    return x
RET = [(63, 7), (686820351, 30)]; EXIT = [(68470783, 27), (23778303, 25)]
B = lambda x: 8192*x + 9063
A = lambda m: 4096*m + 5567
def build(tests, rng, extra_bits=40, five=False):
    # m = m0 mod 2^t passing the tests in order; current x = alpha + beta k for m = m0 + 2^t k
    m0, t = 0, 0
    for r, h in tests:
        alpha, beta = Tn(m0, t), 3**sum(1 for s in range(t) if Tn(m0, s) & 1)
        k = ((r - alpha) * pow(beta, -1, 2**h)) % 2**h
        m0 += k << t; t += h
        assert Tn(m0, t - h) % 2**h == r
    # impose 3^28 | 64 m + 87 (and optionally 5 | m) by CRT with modulus 2^t
    mod3 = 3**28 * (5 if five else 1)
    target3 = (-87 * pow(64, -1, 3**28)) % 3**28
    res = target3 if not five else next(target3 + 3**28*c for c in range(5) if (target3 + 3**28*c) % 5 == 0)
    k = ((res - m0) * pow(2**t, -1, mod3)) % mod3
    m = m0 + (k << t) + (rng.getrandbits(extra_bits) * (mod3 << t))
    return m, t
rng = random.Random(4); bad = 0; n = 0; ratios = []
for trial in range(400):
    rets = [rng.choice(RET) for _ in range(rng.randrange(0, 7))]; ex = rng.choice(EXIT)
    tests = [(7, 4)] + rets + [ex]
    m, i = build(tests, rng)
    assert (64*m + 87) % 3**28 == 0 and i == sum(h for _, h in tests)
    y, rem = divmod(2**28 * (4096*m + 5568), 3**28); y -= 1
    ok = rem == 0 and 0 < 16*y < m and Tn(m, i) == Tn(y, i + 40) and Tn(y, 28) == A(m) and Tn(A(m), 3) == B(Tn(m, 4))
    x = Tn(m, 4)
    for r, h in rets:
        ok = ok and x % 2**h == r and Tn(B(x), h) == B(Tn(x, h)); x = Tn(x, h)
    r, h = ex
    ok = ok and x % 2**h == r and Tn(B(x), h + 13) == Tn(x, h) and x < B(x)//8192 + 1
    bad += not ok; n += 1; ratios.append(m/(16*y))
print("400 random members (0 to 6 returns in random order, either exit): failures of any identity:", bad, "; m/(16 y) between %.4f and %.4f" % (min(ratios), max(ratios)))
print("2^28 * 4096 / 3^28 = %.6f ; so 16 y / m -> %.6f" % (2**28*4096/3**28, 16*2**28*4096/3**28))
# the commutation and exit identities on their whole residue classes, without any ternary guard
bad = 0
for r, h in RET:
    for _ in range(2000):
        x = r + (rng.getrandbits(60) << h)
        bad += Tn(B(x), h) != B(Tn(x, h))
for r, h in EXIT:
    for _ in range(2000):
        x = r + (rng.getrandbits(60) << h)
        bad += Tn(B(x), h + 13) != Tn(x, h)
print("returns commute with B and exits satisfy T^(h+13) B(x) = T^h x on 2000 random x per class: failures", bad)
print("1 - (51/50)^2/8 =", 1 - (51/50)**2/8)
