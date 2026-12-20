"""Run check.check on rising-class retained inputs and on four deliberately broken inputs."""
import random, sys, time
sys.path.insert(0, "<repo>/work/p184-bounded-J")
import check, slopes
from fractions import Fraction

def crt(r2, m2, r3, m3):
    return (r2 + m2 * ((r3 - r2) * pow(m2, -1, m3) % m3)) % (m2 * m3)

def rising(L, e, rng, extra_bits=60):
    M = L + 10
    v2 = 8 * pow(3, -42, 2**M) % 2**M          # 3^43 v - 25 = -1 mod 2^M
    u = rng.getrandbits(2 * L + 50) | 1
    while u % 3 == 0: u += 2
    m3 = 3**(L + 50)
    r3 = (3**e * u) % m3
    v = crt(v2, 2**M, r3, m3)
    return v + 2**M * m3 * rng.getrandbits(extra_bits)

def summary(h): return {k: len(x) for k, x in h.items()}

mode = sys.argv[1]
rng = random.Random(5)
if mode == "controls":
    L = 68
    # (1) B on the forward orbit: 3^43 v - 25 = B(p), 3 | v
    v = crt(20 * pow(3, -43, 2**63) % 2**63, 2**63, 3, 9) + 2**63 * 9 * 12345
    print("ctl1 B at i=67:", summary(check.check(v, L)), check.check(v, L)["B"][:1])
    # (2) dropped 2187 rule: v = 2187 u meets C(2048 u) at clocks (0, 11)
    v = 2187 * (2**80 + 1)
    print("ctl2 v=2187u:", summary(check.check(v, 20)), check.check(v, 20)["C"][:1])
    # (3) dropped '3|v or 32|v' (factor 65537): theta scaled by 65537/257
    v = 2**90 + 1
    slopes.THETA = Fraction(4608 * 65537, 2**27); check.THETA = slopes.THETA
    print("ctl3 factor 65537:", summary(check.check(v, 20)))
    slopes.THETA = Fraction(1184256, 2**27); check.THETA = slopes.THETA
    # (4) B at clock 64 through y' = 2C(v): v = 29*2^-68 mod 3^42 (3 does not divide v)
    v = 29 * pow(2, -68, 3**42) % 3**42 + 3**42 * (2**70 + 3)
    print("ctl4 B clock 64:", summary(check.check(v, 64)), check.check(v, 64)["B"][:1])
else:
    for L in map(int, sys.argv[2:]):
        for e in (1, 6):
            v = rising(L, e, rng)
            assert v % 3 == 0 and v % 2187 != 0
            t0 = time.time()
            h = check.check(v, L)
            print(f"L={L} v3={e} bits(v)={v.bit_length()} hits={summary(h)} {time.time()-t0:.1f}s", flush=True)
