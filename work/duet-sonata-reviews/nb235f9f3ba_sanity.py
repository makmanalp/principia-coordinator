import random, sys
src = open("nb235f9f3ba_delay.py").read().split("for ex in EXIT:")[0]
sys.argv = [sys.argv[0], "14"]
exec(src)
rng = random.Random(2)
for ex in EXIT:
    m, i = build([(7, 4), ex], rng, extra_bits=8, five=True)
    for N, capbits in ((4, 14), (i, 14), (i, 22), (i + 0, 26)):
        z, k = search(m, N, capbits)
        y = 2**28 * (4096*m + 5568)//3**28 - 1
        print("exit %s: dates <= %d, cap 2^%d m: visitor %s (nodes %d) ; known y/m = %.4f" % (ex, N, capbits, "found, z/m = %.4f" % (z/m) if z else "not found", k, y/m), flush=True)
# control: random odd m = 2 mod 3 has the visitor (2m-1)/3 at date 0
hits = 0
for _ in range(50):
    m = 6*rng.getrandbits(70) + 5; z, k = search(m, 4, 14); hits += z is not None
print("control, 50 random m = 5 mod 6: visitor found at a date <= 4:", hits)
