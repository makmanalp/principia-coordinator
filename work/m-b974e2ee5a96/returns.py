# First returns of the pair chain to its start state (4,80) (generalised arms m-1, 81m-1, m = x+1).
# Along a word of length t with a odd steps of x:  x_t = (3^a x + c)/2^t,  m' = x_t + 1 = (3^a m + C)/2^t,
# C = c + 2^t - 3^a.  A return gives F(m) <=> F(m').  For Forward proper m = 9u, m' = 9v needs 9 | C.
import sys
from chain import step
D = int(sys.argv[1])
words = []
def dfs(k, m, t, a, c, bits):
    for e in (0, 1):
        k2, m2 = step(k, m, e)
        a2, c2 = (a + 1, 3 * c + (1 << t)) if e else (a, c)
        t2 = t + 1
        if (k2, m2) == (0, 0): continue
        if (k2, m2) == (4, 80):
            words.append((t2, a2, c2 + (1 << t2) - 3**a2, bits + str(e))); continue
        if t2 < D: dfs(k2, m2, t2, a2, c2, bits + str(e))
dfs(4, 80, 0, 0, 0, "")
tot = con = con9 = exp9 = 0.0
print("first-return words to (4,80), depth <=", D, ":", len(words))
for t, a, C, w in sorted(words):
    mass = 2.0**-t; tot += mass
    contr = 3**a < 2**t
    if contr: con += mass
    if C % 9 == 0:
        if contr: con9 += mass
        else: exp9 += mass
    if t <= 12: print("  t=%2d a=%2d C=%d C%%9=%d %s word=%s" % (t, a, C, C % 9, "contracting" if contr else "expanding", w))
print("mass: all returns %.5f, contracting %.5f, contracting with 9|C %.5f, expanding with 9|C %.5f" % (tot, con, con9, exp9))
import pickle; pickle.dump(words, open("words%d.pkl" % D, "wb"))
