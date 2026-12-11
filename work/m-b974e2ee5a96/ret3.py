# representative nontrivial return words to (4,80): DP with one representative word per state
import sys
from chain import step
D = int(sys.argv[1]); cur = {(4, 40): "0"}; found = []
for t in range(1, D):
    nxt = {}
    for (k, m), w in cur.items():
        for e in (0, 1):
            s = step(k, m, e)
            if s == (0, 0): continue
            if s == (4, 80): found.append(w + str(e)); continue
            if s not in nxt: nxt[s] = w + str(e)
    cur = nxt
def T(x): return (3*x+1)//2 if x & 1 else x//2
for w in found[:6]:
    t = len(w); a = w.count("1"); c = 0
    for i, ch in enumerate(w):
        if ch == "1": c = 3*c + (1 << i)
    # class of x: 3^a x + c = 0 mod 2^t ; m = x+1
    x0 = (-c * pow(3**a, -1, 1 << t)) % (1 << t)
    C = c + (1 << t) - 3**a
    # check on an integer: m=x0+1+2^t*s, need pair relation back to ratio 81
    for sft in range(3):
        x = x0 + (sft << t); y = 81 * (x + 1) - 1
        for ch in w: assert x & 1 == int(ch); x, y = T(x), T(y)
        assert y + 1 == 81 * (x + 1)
    print("t=%d a=%d 3^a/2^t=%.4f C mod 9=%d x0=%d word=%s" % (t, a, 3**a / 2**t, C % 9, x0, w))
print(len(found), "representative returns up to depth", D)
