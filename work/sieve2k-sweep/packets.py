#!/usr/bin/env python3
"""Same-owner terminals of a CompFive packet (Dingus34, own reader, stdlib, exact integers).
Written from the data format described in anton's note n-ba7bc43d2d (his extractor was read as a specification, not run):
Row314CompFiveHeaders{0..4}: owner forms  a + s z;  Row314CompFivePackets{0..13}: per node (clock, deps, words).
A packet is a path from T^clock(owner) to T^clock(9 owner - 1).  Each word w = m * 2(len(deps)+1) + k: the bits of m below its
top bit give n backward shortcut steps from the current vertex x (bit 1: odd step, (a, s) -> ((2a-1)/3, 2s/3); bit 0: even,
(2a, 2s)), reaching a form c'.  k odd: the terminal is c = (c'+1)/9 (its arm 9c-1 came down to x) and x := T^n(c);
k even: the terminal is c = c' and x := T^n(9c-1).  k // 2 = j > 0: the terminal is itself an owner, expanded through the
dependency nodes whose header equals that of deps[j-1].  EVERY step is re-verified here by forward shortcut steps on the
affine forms, and the path must end at T^clock(9 owner - 1); so each printed terminal c is a checked helper edge c ~ 9c-1.
Usage: python3 -I packets.py LEDGER_DIR NODE OFFSET STRIDE      -> lines: path, constant, slope (forms in t, z = OFFSET + STRIDE t)"""
import sys, re, os
def fwd(a, s, n):
    assert s % (1 << n) == 0
    for _ in range(n):
        if a & 1: a, s = 3 * a + 1, 3 * s
        a //= 2; s //= 2
    return a, s
def load(D):
    txt = lambda nm, n: '\n'.join(open(os.path.join(D, 'Row314CompFive%s%d.lean' % (nm, i)), encoding='utf8').read() for i in range(n))
    H = [(int(a), int(s)) for a, s in re.findall(r'^\s*⟨⟨(\d+),(\d+)⟩,\d+⟩', txt('Headers', 5), re.M)]
    P = [(int(c), [int(x) for x in re.findall(r'\d+', d)], [int(x) for x in re.findall(r'\d+', w)])
         for c, d, w in re.findall(r'⟨(\d+),\[([\d, ]*)\],\[([\d, ]*)\]⟩', txt('Packets', 14))]
    assert len(H) == len(P) == 4865
    G = []
    for i, (clock, deps, words) in enumerate(P):
        assert all(0 <= j < i for j in deps)
        x = fwd(H[i][0], H[i][1], clock); base = 2 * (len(deps) + 1); edges = []
        for w in words:
            m, k = divmod(w, base); n = m.bit_length() - 1; a, s = x
            for b in range(n):
                if (m >> b) & 1:
                    assert (2 * a - 1) % 3 == 0 and s % 3 == 0; a, s = (2 * a - 1) // 3, 2 * s // 3
                else: a, s = 2 * a, 2 * s
            if k & 1:
                assert (a + 1) % 9 == 0 and s % 9 == 0; c = ((a + 1) // 9, s // 9)
                assert fwd(9 * c[0] - 1, 9 * c[1], n) == x; x = fwd(c[0], c[1], n)
            else:
                c = (a, s); assert fwd(a, s, n) == x; x = fwd(9 * a - 1, 9 * s, n)
            kids = [j for j in deps if H[j] == H[deps[k // 2 - 1]]] if k // 2 else []
            edges.append((c, kids))
        assert x == fwd(9 * H[i][0] - 1, 9 * H[i][1], clock), ('packet does not end at the upper arm', i)
        G.append(edges)
    return H, G
def terminals(H, G, i, off, stride, via=()):
    for e, ((a, s), kids) in enumerate(G[i]):
        c = (a + s * off, s * stride); p = via + ('%d.%d' % (i, e),)
        if not kids: yield '/'.join(p), c
        for j in kids:
            ha, hs = H[j]; q0, q1 = (c[0] - ha) // hs, c[1] // hs
            assert q0 >= 0 and q1 > 0 and (ha + hs * q0, hs * q1) == c
            yield from terminals(H, G, j, q0, q1, p)
if __name__ == '__main__':
    H, G = load(sys.argv[1])
    assert sum(len(r) for r in G) == 37615
    i, off, st = map(int, sys.argv[2:5])
    print('# node %d owner %d + %d z, z = %d + %d t' % (i, H[i][0], H[i][1], off, st))
    for p, c in terminals(H, G, i, off, st): print('%s\t%d\t%d' % (p, c[0], c[1]))
