"""Independent exact DP (Zabaione5): tower arms (x=c-1, y=3x+2, c=1 mod 4) and gap-two start.
Outcome classes by depth D: merged after reaching gap +-2 at k=0, merged without, gap-2 reached & open, neither."""
import sys
from fractions import Fraction as F
from pair import step
def run(D, tower):
    if tower: start, forced = (1, F(2)), [0, 0]
    else: start, forced = (0, F(-2)), []
    cur = {(start, False): 1 << D}
    m_after = m_no = 0
    for t in range(D):
        bits = [forced[t]] if t < len(forced) else [0, 1]
        sh = len(bits) - 1
        nxt = {}
        for (s, g), p in cur.items():
            q = p >> sh
            for e in bits:
                s2 = step(s[0], s[1], e)
                if s2 == (0, F(0)):
                    if g: m_after += q
                    else: m_no += q
                    continue
                g2 = g or (s2[0] == 0 and abs(s2[1]) == 2)
                nxt[(s2, g2)] = nxt.get((s2, g2), 0) + q
        cur = nxt
    o_g = sum(p for (s, g), p in cur.items() if g); o_n = sum(cur.values()) - o_g
    S = float(1 << D)
    return m_after/S, m_no/S, o_g/S, o_n/S, len(cur)
if __name__ == "__main__":
    D = int(sys.argv[1])
    for tw in (True, False):
        a, b, c, d, n = run(D, tw)
        print("tower" if tw else "gap2 ", D, "merged_after_g2=%.5f merged_no_g2=%.5f g2_open=%.5f neither=%.5f states=%d" % (a, b, c, d, n),
              " reach_g2 in [%.5f, %.5f]" % (a + c, 1 - b))
