"""How many changes below X?  Control worlds only (stdlib, exact).  Run: python3 -I changes.py [J]
For three families, in worlds 3x+5 and 3x-1 (label: reaches the cycle of 1; chords transported with offset*d) and in the
planted world of control 23 (3x+1 with the label 'reaches 1 without visiting 341'), count for X = 2^j:
  N(X)    = failed starts x <= X            fwd(X) = #{n <= X: P(f n) and not P(g n)}     bwd(X) = #{n <= X: not P(f n) and P(g n)}."""
import sys

def labels(LIM, d=1, avoid=None):
    lab = bytearray(LIM + 1)          # 1 = reaches the cycle of 1 (and avoids `avoid`)
    for x in range(1, LIM + 1):
        if avoid is not None and x == avoid:
            lab[x] = 0; continue
        y, steps, val = x, 0, None
        while True:
            y = y // 2 if y % 2 == 0 else (3 * y + d) // 2
            steps += 1
            if avoid is not None and y == avoid: val = 0; break
            if y < x: val = lab[y]; break
            if y == x:                # x is the minimum of a cycle
                val = 1 if x == 1 else 0; break
            if steps > 300:           # orbit stays above x: find the cycle it enters
                seen = set()
                while y not in seen:
                    seen.add(y); y = y // 2 if y % 2 == 0 else (3 * y + d) // 2
                    if len(seen) > 10 ** 6: raise RuntimeError(x)
                val = 1 if (min(seen) > 1 and False) or 1 in seen else 0
                if avoid is not None and avoid in seen: val = 0
                break
        lab[x] = val
    return lab

FAMS = [('adjacent (m, m+d)', (1, 0), (1, 1), 1),
        ('crest link (y, 9y+2d)', (1, 0), (9, 2), 9),
        ('bottom link (b, 2b+d), b odd', (2, 1), (4, 3), 4)]

def main(J=18):
    X = 1 << J
    for name, d, avoid in (('3x+5', 5, None), ('3x-1', -1, None), ('planted 341 (3x+1)', 1, 341)):
        lab = labels(9 * X + 20 * abs(d) + 20, d, avoid)
        print('== world', name)
        js = list(range(10, J + 1, 2))
        fails = 0; Ncount = {}
        nxt = 0
        for x in range(1, X + 1):
            fails += 1 - lab[x]
            if x == 1 << js[nxt]:
                Ncount[js[nxt]] = fails; nxt += 1
                if nxt == len(js): break
        print('  N(2^j)      ', ' '.join('%d:%d' % (j, Ncount[j]) for j in js))
        for fam, f, g, _ in FAMS:
            fw = bw = 0; rec = []; nxt = 0
            for n in range(1, X + 1):
                x, y = f[0] * n + f[1] * d, g[0] * n + g[1] * d
                if x > 0 and y > 0:
                    a, b = lab[x], lab[y]
                    if a and not b: fw += 1
                    elif b and not a: bw += 1
                if n == 1 << js[nxt]:
                    rec.append('%d:%d/%d' % (js[nxt], fw, bw)); nxt += 1
                    if nxt == len(js): break
            print('  %-30s fwd/bwd ' % fam, ' '.join(rec))

if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 18)
