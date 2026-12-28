# Own replay (Sonata) of two finite statements in M. Hart's "A climb followed by a protected high run" (n-6b0afadaed, second PDF), Part XI.
# Words are chronological parity words; gain M = 3^(#1)/2^len; forward action F_W(x) = (3^r x + c_W)/2^m.
# An incoming word D is legal for W if it can be reversed from F_W at the ternary place: reverse letters y -> 2y (letter 0) and
# y -> (2y - 1)/3 (letter 1, needs y = 2 mod 3), starting from the endpoint class c_W / 2^m mod 3^r, r = |W|_1, with |D|_1 <= r.
from fractions import Fraction as Fr
from itertools import product
def endpoint_class(w):
    # F_W(x) = (3^r x + c)/2^m with c built step by step: after a step, (a x + c)/2^k -> letter 1: (3a x + 3c + 2^k)/2^(k+1); letter 0: (a x + c)/2^(k+1)
    c, k, r = 0, 0, 0
    for ch in w:
        if ch == "1": c = 3*c + 2**k; r += 1
        k += 1
    mod = 3**r
    return (c * pow(2**k, -1, mod)) % mod if mod > 1 else 0, r
def legal(d, rho, r):
    y, t = rho, r
    for ch in reversed(d):
        if ch == "0": y = (2*y) % 3**t if t else 0
        else:
            if t == 0 or (2*y) % 3 != 1: return False
            y = ((2*y - 1)//3) % 3**(t - 1) if t > 1 else 0; t -= 1
    return True
words = ["".join(p) for n in range(14) for p in product("01", repeat=n)]
print("words of lengths 0..13:", len(words))
by_len = {}
for w in words: by_len.setdefault(len(w), []).append(w)
pairs = same = pairs_ne = 0
for w in words:
    rho, r = endpoint_class(w)
    for n in range(len(w) + 1):
        for d in by_len[n]:
            ones = d.count("1")
            if ones > r: continue
            if legal(d, rho, r):
                pairs += 1; same += ones == r; pairs_ne += d != w
print("legal pairs with the rival no longer than the primary:", pairs, "(excluding the primary itself:", pairs_ne, ") ; with the same odd count:", same, " (paper: 3,792,602 and 220,135)")
# 3/4 model: probability that the gain reaches 2 within ten letters
p = Fr(0)
def rec(n, ones, prob):
    global p
    if Fr(3**ones, 2**n) >= 2: p += prob; return
    if n == 10: return
    rec(n + 1, ones + 1, prob*Fr(3, 4)); rec(n + 1, ones, prob*Fr(1, 4))
rec(0, 0, Fr(1)); print("3/4 model, gain reaches two by step ten:", p, "(paper: 451485/524288)")
