"""Family 2^L | v, 3 does not divide v (factor 257 once 2048 | v): full clock-L check, plus T^67 C(v) = 3^43 v - 25."""
import random, sys, time
sys.path.insert(0, "<repo>/work/p184-bounded-J")
import check
from slopes import T
rng = random.Random(17)
v = rng.getrandbits(300) | 1
x = 2**67 * v - 17
for _ in range(67): x = T(x)
print("T^67 C(v) == 3^43 v - 25:", x == 3**43 * v - 25)
for L in map(int, sys.argv[1:]):
    for _ in range(2):
        u = rng.getrandbits(2 * L + 60) | 1
        while u % 3 == 0: u += 2
        v = 2**max(L, 11) * u
        t0 = time.time()
        h = check.check(v, L)
        print(f"2^L|v family L={L} bits(v)={v.bit_length()} hits={ {k: len(a) for k, a in h.items()} } {time.time()-t0:.1f}s", flush=True)
