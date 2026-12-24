"""m(B_k) for a range of k, exact, stdlib.  Usage: mcount.py K0 K1"""
import sys
sys.setrecursionlimit(100000)
X = 8606749521

def B(k):
    return 3 ** (k + 1) * X - 2 ** (33 + k)

memo = {}

def m_lt(P, cap):
    """# canonical words (strictly increasing, head >= 2) with BOf = P and all entries < cap."""
    key = (P, cap)
    r = memo.get(key)
    if r is not None:
        return r
    tot = 1 if P == -1 else 0
    if P >= 1:
        # need P <= 3^q - 2^(q+1) (so q >= smallest with 3^q > P) and 2^q <= P + 3
        q = 2
        lo = P.bit_length() * 0.6309 - 2  # log3(P) lower estimate
        if lo > 2:
            q = int(lo)
        qmax = min(cap - 1, (P + 3).bit_length() - 1)
        while q <= qmax:
            t = 1 << q
            if P <= 3**q - 2 * t:
                r3 = P - t
                if r3 % 3 == 0:
                    tot += m_lt(r3 // 3, q)
            q += 1
    memo[key] = tot
    return tot

def split(k):
    b = B(k)
    out = {}
    qmax = (b + 3).bit_length() - 1
    for q in range(2, qmax + 1):
        t = 1 << q
        if b > 3**q - 2 * t or (b - t) % 3:
            continue
        c = m_lt((b - t) // 3, q)
        if c:
            out[q - k] = c
    return out

if __name__ == "__main__":
    k0, k1 = int(sys.argv[1]), int(sys.argv[2])
    for k in range(k0, k1 + 1):
        sp = split(k)
        tot = sum(sp.values())
        print(k, tot, sp, "memo", len(memo), "FLAG" if tot != 7 else "", flush=True)
        memo.clear()
