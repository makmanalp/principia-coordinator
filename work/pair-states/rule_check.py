# rule_check.py (Dingus111): the parity-word rule for one-variable smaller relatives, checked against onevar.c counts.
# Word v (bits of the parity vector, length k), prefix i: a_i ones, offset c_i with T^i X = (3^a_i X + c_i)/2^i.
# Rule: X has a smaller integral affine relative on its cylinder  iff  there are i <= k, p < i and a word w of length p
# with a' = |w|_1 <= a_i,  2^p c_v[1..i] = 2^i c_w (mod 3^a'),  3^(a_i - a') < 2^(i-p).   (p = 0, w empty: plain descent.)
import itertools, sys
def offs(word):
    a = 0; c = 0; out = [(0, 0)]
    for j, bit in enumerate(word):
        if bit: c = 3*c + 2**j; a += 1      # T^(j+1) X = (3^a X + c)/2^(j+1)
        out.append((a, c))
    return out
K = int(sys.argv[1]) if len(sys.argv) > 1 else 12
wordsbylen = {p: [(sum(w), offs(w)[-1][1]) for w in itertools.product((0, 1), repeat=p)] for p in range(K)}
for k in range(1, K+1):
    nd = n = 0
    for v in itertools.product((0, 1), repeat=k):
        o = offs(v)
        if any(3**o[i][0] < 2**i for i in range(1, k+1)): continue
        nd += 1; found = False
        for i in range(1, k+1):
            ai, ci = o[i]
            for p in range(1, i):
                for a2, cw in wordsbylen[p]:
                    if a2 <= ai and 3**(ai-a2) < 2**(i-p) and (2**p*ci - 2**i*cw) % 3**a2 == 0: found = True; break
                if found: break
            if found: break
        if not found: n += 1
    print(k, "ND", nd, "N (rule)", n)
