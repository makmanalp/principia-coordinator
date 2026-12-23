"""Pandoro353: numeric checks of part 30 sections 1 and 4 (Decimal, 150 digits; logs from Decimal.ln)."""
from decimal import Decimal as Dm, getcontext
getcontext().prec = 150
K = 205632218873398596256
S = 325919355854421968365
P = 1627433849524538054850049436779570183298329
Q = 1627433849524538054855535207397258543234981
ln2, ln3 = Dm(2).ln(), Dm(3).ln()
Lam = S * ln2 - K * ln3
print("K*Lam =", +(K * Lam)[:0] if False else float(K * Lam), " Lam>0:", Lam > 0)
M0 = (3 * K + 1) * (1 + 1 / Lam) / 12
print("M0/(19K^2) =", float(M0 / (19 * Dm(K) ** 2)))
t = (ln2 / K).exp() - 1
print("(2^(1/K)-1)*K =", float(t * K))
U = 4 * (M0 * t + Dm(3 * K + 1) / 12)
print("U/K exact =", float(U / K), " <= 41:", U < 41 * K)
sig = Dm(S) / Dm(K)
two_sig = (sig * ln2).exp()
T0 = Dm(P) / 6
print("|Q-P-P ln2/K| =", float(abs(Q - P - P * ln2 / K)))
print("T0/K^2 =", float(T0 / Dm(K) ** 2))
print("4(2^sig-3)T0 =", float(4 * (two_sig - 3) * T0))
print("1/(2^sig-3) / K^2 =", float(1 / (two_sig - 3) / Dm(K) ** 2))
# z values of the 147 entries: z = Y / (4 * 2^(rank/K))
def v2(y): return y & -y
Y = [P, Q, 2 * Q - P + 1]
dev = []
for i in range(1, 50):
    j = (i * S) % K
    b = (j + S) // K
    F = [v2(y) for y in Y]
    for r in range(3):
        z = Dm(Y[r]) / (4 * ((Dm(j + r) / K) * ln2).exp())
        dev.append((i, r, float(z - T0)))
        assert z < 1 / (two_sig - 3)
    if i <= 48:
        Y = [(3 * y + f) >> b for y, f in zip(Y, F)]
print("initial |z-T0| max:", max(abs(d) for i, r, d in dev if i == 1))
print("all 147 |z-T0| max:", max(abs(d) for i, r, d in dev), " (claims <1e6 initially, <1e7 throughout)")
print("(K-1)/6 =", (K - 1) / 6, " 0.1K =", 0.1 * K)
# Section 5 templates: b string, F triples, E. check 2^b E' = 3E + F0-2F1+F2 and 2^b F' >= 2F (each column)
blocks = [("12122", "114 214 142 142 224 114", "-1 0 1 -1 -2 -1"),
          ("1212122", "114 214 142 142 224 224 122 114", "-1 0 1 -1 -2 -2 -1 -1")]
for bs, Fs, Es in blocks:
    Ft = [[int(ch) for ch in w] for w in Fs.split()]
    Ev = [int(x) for x in Es.split()]
    ok = True
    for k, bch in enumerate(bs):
        b = int(bch)
        F, F2 = Ft[k], Ft[k + 1]
        ok &= (2**b) * Ev[k + 1] == 3 * Ev[k] + F[0] - 2 * F[1] + F[2]
        ok &= all((2**b) * F2[r] >= 2 * F[r] for r in range(3))
    print("block", bs, "identities hold:", ok)
for lo, hi in [(Dm(11) / 7, Dm(8) / 5)]:
    print("delta range", float(2 * lo - 3), float(2 * hi - 3), " sigma in (11/7,8/5):", lo < sig < hi)
