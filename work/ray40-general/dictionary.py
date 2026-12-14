"""Contact dictionary in offset coordinates (ray-independent).
A label L = 3^j M + c next to a base label M.  One shortcut step on both (Lemma 1):
  M even: c even -> (j, c/2);              c odd -> (j+1, (3c+1)/2)
  M odd : c even -> (j, (3c+1-3^j)/2);     c odd -> (j-1, (c-3^(j-1))/2)   (c may leave Z: then c is in Z[1/3], same rule)
(world d: replace 1 by d and 3^j, 3^(j-1) by d*3^j, d*3^(j-1)).  L and M have merged when the state is (0, 0).
Prints, for each start (j, c), the exact share of driving words of length <= D that reach (0, 0), and the first words.
usage: dictionary.py [D=22] [world d=1]"""
import sys
from fractions import Fraction as Fr
D = int(sys.argv[1]) if len(sys.argv) > 1 else 22
W = int(sys.argv[2]) if len(sys.argv) > 2 else 1
def par(c):
    return c.numerator & 1          # parity of a rational with odd denominator
def step(j, c, e):
    """general rule, j in Z, c in Z[1/3]:  oL = parity of L = 3^j M + c,  j' = j + oL - e,
    c' = (3^oL (c - e W 3^(j-e)) + oL W) / 2   (W = world offset, 1 for 3x+1)."""
    oL = (e + par(c)) & 1
    base = c - (W * Fr(3) ** (j - 1) if e else 0)
    return (j + oL - e, ((3 * base + W) if oL else base) / 2)
def share(j, c):
    # layer DP over the multiset of states
    cur = {(j, Fr(c)): 1}; tot = Fr(0); by = []; words = []
    path = {(j, Fr(c)): ""}
    for d in range(1, D + 1):
        nxt = {}; hit = 0
        for (jj, cc), m in cur.items():
            for e in (0, 1):
                s = step(jj, cc, e)
                if s == (0, 0):
                    hit += m
                    if len(words) < 3 and (jj, cc) in path: words.append(path[(jj, cc)] + str(e))
                    continue
                nxt[s] = nxt.get(s, 0) + m
                if len(path) < 4000 and s not in path and (jj, cc) in path: path[s] = path[(jj, cc)] + str(e)
        tot += Fr(hit, 2 ** d); by.append(hit); cur = nxt
    return tot, len(cur), words
import os
SCALE = int(os.environ.get("SCALE", "1"))
starts = [(1, 2), (1, 1), (1, 8), (0, 1), (1, -4), (1, -1), (0, -1), (2, 8), (1, 4), (1, 11), (0, -2), (2, 56), (2, -1), (3, -1), (0, 2), (0, 4), (1, 5), (2, 7)]
print("world", W, "depth", D)
for j, c in starts:
    t, live, words = share(j, c * SCALE)
    print("(%d,%4d)  merged share by depth %d: %.6f   live states %d   first words (M parity, step 1 first): %s" % (j, c, D, float(t), live, words))
