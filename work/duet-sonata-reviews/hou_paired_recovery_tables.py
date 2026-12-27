# Independent replay of the two local tables behind E. Hou's paired-recovery estimate (#general 3932d6ca, tables in 5e17f7e2).
# Own code (Sonata), floating point. Reads the message text only for the numbers of the two tables.
import sys, math, re
import numpy as np
txt = open(sys.argv[1]).read()
blocks = re.findall(r"```\n(.*?)```", txt, re.S)
B = [[int(x) for x in ln.split()] for ln in blocks[0].strip().splitlines()]
C = [int(x) for x in blocks[1].split()]
assert len(B) == 2 and len(B[0]) == 22 and len(B[1]) == 22 and len(C) == 1024
fC = [np.array(C[:512])/4096, np.array(C[512:])/4096]
print("C checksums:", sum((x+1)*C[x] for x in range(512)), sum((x+1)*C[512+x] for x in range(512)), "(stated 200219744, 215622395)")
def T(x): return x >> 1 if x % 2 == 0 else 3*(x >> 1) + 2
th = math.log2(3); q = 1 - 1/th
# ---- B: 22 letters ----
def fB(s0):
    L = 22; n = 1 << L
    x = np.arange(n, dtype=np.int64); st = np.full(n, s0, dtype=np.int64); val = np.ones(n)
    pa = np.array(B[0])/1000; pb = np.array(B[1])/1000
    for j in range(L):
        odd = (x & 1) == 1
        pe = np.where(st == 0, pa[j], pb[j])
        val *= 2*np.where(odd, 1 - pe, pe)
        st = np.where(odd, 0, 1 - st)
        x = np.where(odd, 3*(x >> 1) + 2, x >> 1)
    return val * 0.953**(st - s0)
DB = []
for s in (0, 1):
    f = fB(s); n = len(f)
    F = np.fft.rfft(f); c = np.fft.irfft(np.abs(F)**2, n)/n
    DB.append(float((c**5).mean()))
print("B moments: %.12f %.12f (stated 1.098953102232, 1.690767670040; caps 1.09896, 1.69078)" % tuple(DB))
c0, c1 = math.log2(1.09896)/220, math.log2(1.69078)/220
u = float(np.mean(np.log2(2*np.array(B[0])/1000))); v = float(np.mean(np.log2(2*(1 - np.array(B[0])/1000))))
w = float(np.mean(np.log2(2*np.array(B[1])/1000))); z = float(np.mean(np.log2(2*(1 - np.array(B[1])/1000))))
ke = u - 2*v + z + c0 - c1; kt = -u + 2*v + w - 2*z + c1 - c0
price = lambda e, t: v - c0 + ke*e + kt*t
print("B price at (q, 1/8): %.10f (stated .0680301372)  e slope %.9f (stated -1.437043233)  t slope %.9f (stated 1.503419130)" % (price(q, 1/8), ke, kt))
# ---- C: 9 letters, order three with fifth powers ----
DC = []
for s in (0, 1):
    g = fC[s]; n = 512; idx = np.arange(n); tot = 0.0
    for a in range(n):
        pu = g * g[(idx + a) % n]
        for b in range(n):
            four = pu * pu[(idx + b) % n]
            F = np.fft.rfft(four); c = np.fft.irfft(np.abs(F)**2, n)/n
            tot += float((c**5).sum())
    DC.append(tot / n**3)
print("C moments: %.11e %.11e (stated 2.81031877361e-18, 4.34298814221e-17)" % tuple(DC))
# ---- the matrix ----
def word(x, k):
    wv = []
    for _ in range(k): wv.append(x & 1); x = T(x)
    return wv
res = {tuple(word(x, 9)): x for x in range(512)}
M = np.zeros((512, 512))
enc = lambda s, letters: s*256 + sum(l << i for i, l in enumerate(letters))
for s in (0, 1):
    for bits in range(256):
        letters = [(bits >> i) & 1 for i in range(8)]
        s2 = 0 if letters[0] == 1 else 1 - s
        for nxt in (0, 1):
            x = res[tuple(letters + [nxt])]
            wt = 2.0**(-1 + ((-4 + 4.19*s) if letters[0] == 0 else 0.0)) * DC[s]**(1/90) * fC[s][x]**(-4/9)
            M[enc(s, letters), enc(s2, letters[1:] + [nxt])] += wt
v47 = np.linalg.matrix_power(M, 47) @ np.ones(512)
r = (M @ v47)/v47
print("matrix: max ratio of powers 48 and 47 on ones %.13f (stated .4397344328807, target < .439735); spectral radius %.13f" % (float(r.max()), float(max(abs(np.linalg.eigvals(M))))))
tot0 = 5/12*(price(q, 1/8) - 4*q + 4.19/8 - math.log2(.439735))
print("constant of R: %.7f (stated .125330)" % tot0)
