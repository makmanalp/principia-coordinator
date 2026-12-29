# Own replay (Sonata) of M. Hart's family in #general f0d89585 (language of Anton's supplement F). Exact integers.
# Gap digits: 1 = O, 2 = OE. P = 1212, A = 112121211, B = 1121211121212, Q = 12121112111211.
# For every m whose first n shortcut decisions spell P B B {A,B}* Q and with 8 m + 21 = 0 mod 3^18:
#   y_t = 2^t (64 m + 168)/3^t - 1,   T^(n+6+t) y_t = T^n m,   23 y_18 < m.
import random, sys
def T(x): return x >> 1 if x % 2 == 0 else (3*x + 1) >> 1
def Tn(x, n):
    for _ in range(n): x = T(x)
    return x
P, A, B, Q = "1212", "112121211", "1121211121212", "12121112111211"
def word(digits): return "".join("O" if d == "1" else "OE" for d in digits)
def member(digits, rng, extra_bits=30):
    w = word(digits); n = len(w)
    # the unique residue mod 2^n with this parity word, built one step at a time
    m0 = 0
    for t in range(n):
        want = 1 if w[t] == "O" else 0
        if Tn(m0, t) % 2 != want: m0 += 1 << t
    assert all((Tn(m0, t) % 2 == 1) == (w[t] == "O") for t in range(n))
    mod3 = 3**18; res = (-21 * pow(8, -1, mod3)) % mod3
    k = ((res - m0) * pow(2**n, -1, mod3)) % mod3
    m = m0 + (k << n) + rng.getrandbits(extra_bits) * (mod3 << n)
    return m, n, w
rng = random.Random(6); bad = 0; cnt = 0; ratios = []; badt = set()
for trial in range(300):
    mid = "".join(rng.choice((A, B)) for _ in range(rng.randrange(0, 6)))
    m, n, w = member(P + B + B + mid + Q, rng)
    assert (8*m + 21) % 3**18 == 0 and all((Tn(m, t) % 2 == 1) == (w[t] == "O") for t in range(0, n, 7))
    end = Tn(m, n); ok = True
    for t in range(0, 19):
        y, rem = divmod(2**t * (64*m + 168), 3**t); y -= 1
        if rem != 0 or Tn(y, n + 6 + t) != end: ok = False; badt.add(t)
    y18 = 2**18 * (64*m + 168)//3**18 - 1
    ok = ok and 23*y18 < m and y18 > 0
    ratios.append(m / y18); bad += not ok; cnt += 1
print("%d random members (0 to 5 middle blocks from {A, B}): failures of T^(n+6+t) y_t = T^n m for some 0 <= t <= 18, or of 23 y_18 < m: %d (failing t: %s) ; m / y_18 between %.4f and %.4f ; 3^18/(64 * 2^18) = %.4f" % (
    cnt, bad, sorted(badt), min(ratios), max(ratios), 3**18/(64*2**18)))
# does the identity need the whole word? try it with Q removed, and with the ternary condition dropped
m, n, w = member(P + B + B + A, rng); y18 = 2**18 * (64*m + 168)//3**18 - 1
print("without Q (word P B B A): T^(n+24) y_18 = T^n m: %s" % (Tn(y18, n + 24) == Tn(m, n)))
print("lengths: |P| = %d, |A| = %d, |B| = %d, |Q| = %d shortcut steps ; odd counts %d, %d, %d, %d" % tuple([len(word(x)) for x in (P, A, B, Q)] + [len(x) for x in (P, A, B, Q)]))
