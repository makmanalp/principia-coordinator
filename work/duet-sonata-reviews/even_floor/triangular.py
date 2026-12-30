# Own check (Sonata), part m-eef4647efddd item (2): the increasing-run words W_k = O E O^2 E ... O^k E (length N = k(k+3)/2,
# k even letters). (a) least nonnegative integer x_k whose first N parities spell W_k, and lg(x_k)/N;
# (b) the longest repeated factor inside W_k that could feed repeat_floor: positions s < s' with equal factors of length L,
#     and the lemma is nontrivial only if L > (theta - 1) * oc(s'), oc = odd letters before s'.
import math
TH = math.log2(3)
def least_start(word):
    x0 = 0; num = 0; J = 0
    for t, ch in enumerate(word):
        cur = (3**J * x0 + num) >> t
        if (cur & 1) != (ch == "O"): x0 += 1 << t
        if ch == "O": num = 3*num + (1 << t); J += 1
    return x0
def T(x): return x//2 if x % 2 == 0 else (3*x + 1)//2
def word(k, kind="tri"):
    if kind == "tri": return "".join("O"*i + "E" for i in range(1, k + 1))
    return "".join("O"*(2**i) + "E" for i in range(0, k))            # doubling runs
for kind, ks in (("tri", (4, 8, 12, 16, 24, 32, 48, 64)), ("dbl", (3, 5, 7, 9, 11))):
    for k in ks:
        w = word(k, kind); N = len(w); x = least_start(w)
        # verify
        y = x; ok = True
        for ch in w:
            if (y % 2 == 1) != (ch == "O"): ok = False
            y = T(y)
        ev = w.count("E")
        # zero runs: least representative for every prefix length n <= N: min over n >= N/2 of bit_length(x mod 2^n)/n
        mn = min(((x % (1 << n)).bit_length()/n, n) for n in range(N//2, N + 1))
        print("%s k=%2d: N = %4d, even letters %2d (e/N = %.3f) ; least start has %4d bits, bits/N = %.3f, follows the word: %s ; least bits/n over prefixes n >= N/2: %.3f at n = %d" % (kind, k, N, ev, ev/N, x.bit_length(), x.bit_length()/N, ok, mn[0], mn[1]))
# (b) repeats usable by the repeat lemma in the triangular word, k = 40
w = word(40); N = len(w); best = (0, None)
occ = [0]*(N + 1)
for i, ch in enumerate(w): occ[i + 1] = occ[i] + (ch == "O")
for s2 in range(1, N):
    for s1 in range(max(0, s2 - 60), s2):
        L = 0
        while s2 + L < N and w[s1 + L] == w[s2 + L]: L += 1
        margin = L - (TH - 1)*occ[s2]
        if margin > best[0]: best = (margin, (s1, s2, L, occ[s2]))
print("triangular word, k = 40 (N = %d): largest value of L - (theta-1)*oc(s') over repeats with s' - s <= 60: %.2f at (s, s', L, oc) = %s" % (N, best[0], best[1]))
