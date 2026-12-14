# Control 12 for the block law (paper eq. (2)): world 3x+5, label "reaches 1", pairs in one binary block of length 2^(j/2).
# Split the pairs by residues mod 5: (i) a = b mod 5, both prime to 5; (ii) a != b mod 5, both prime to 5.
# Reading: a counted merger of (x, x+a) in world 5 needs 5 | a, so only class (i) can coalesce.
import sys, math, random, importlib.util
spec = importlib.util.spec_from_file_location("e4", sys.argv[1]); e4 = importlib.util.module_from_spec(spec); spec.loader.exec_module(e4)
C, TK = e4.TABLES[5]
for j, pairs in ((32, 150000), (128, 150000), (512, 100000), (2048, 60000)):
    k = j//2; rng = random.Random(77000 + j)
    st = {"same": [0, 0, 0], "diff": [0, 0, 0]}   # pairs, ones, disagreements
    for _ in range(pairs):
        top = (1 << (j - k)) | rng.getrandbits(j - k)
        a = (top << k) | rng.getrandbits(k); b = (top << k) | rng.getrandbits(k)
        if a % 5 == 0 or b % 5 == 0: continue
        key = "same" if (a - b) % 5 == 0 else "diff"
        la = e4.label_w5(a, C, TK)[0]; lb = e4.label_w5(b, C, TK)[0]
        s = st[key]; s[0] += 1; s[1] += la + lb; s[2] += (la != lb)
    out = []
    for key in ("same", "diff"):
        n, ones, dis = st[key]; rho, r, se = e4.ratio(ones, dis, n)
        out.append("%s residue: pairs=%d rho'=%.4f ratio=%.4f+-%.4f" % (key, n, rho, r, se))
    print("j=%5d k=%5d  %s | %s" % (j, k, out[0], out[1]), flush=True)
