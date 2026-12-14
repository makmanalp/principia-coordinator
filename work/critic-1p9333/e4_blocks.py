# Own replay of the block-disagreement control (Section 21 of anton's "Angular energy across Collatz scales"),
# plus the same statistic in the world 3x+5 (control 12).  Stdlib only, seeded.
# Pair: a uniformly random binary block of length 2^k inside [2^j, 2^(j+1)), two independent uniform starts in it.
# Statistic: P(labels differ) / (2 rho (1-rho)) with the pooled empirical rho.  Predicted limit (paper eq. (2)):
#   (2/pi) arcsin sqrt(k/j)  ->  1/3, 1/2, 2/3 at k/j = 1/4, 1/2, 3/4.
import random, math, sys, time
def build(d):
    C = [0]*65536; TK = [0]*65536
    for low in range(65536):
        n = low; c = 0
        for _ in range(16):
            if n & 1: n = (3*n + d) >> 1; c += 1
            else: n >>= 1
        C[low] = c; TK[low] = n
    return C, TK
P3 = [3**i for i in range(80)]
def descend(n, d, C, TK):
    # exact jump: T^64(hi*2^64+lo) = 3^c*hi + T^64(lo); used only while n >= 2^80 so no small value is skipped
    while n.bit_length() > 80:
        lo = n & 0xFFFFFFFFFFFFFFFF; hi = n >> 64; c = 0
        for _ in range(4):
            x = lo & 0xFFFF; cc = C[x]; lo = P3[cc]*(lo >> 16) + TK[x]; c += cc
        n = P3[c]*hi + lo
    return n
def labels_w1(n, C, TK):
    n = descend(n, 1, C, TK)
    while n > 256:
        n = (3*n + 1) >> 1 if n & 1 else n >> 1
    upper = 1 if n >= 185 else 0
    while n != 5 and n != 1:
        n = (3*n + 1) >> 1 if n & 1 else n >> 1
    return (1 if n == 5 else 0), upper
MINS5 = {1, 5, 19, 23, 187, 347}
def label_w5(n, C, TK):
    u = 0 if n % 5 == 0 else 1
    n = descend(n, 5, C, TK)
    steps = 0
    while n not in MINS5:
        n = (3*n + 5) >> 1 if n & 1 else n >> 1
        steps += 1
        if steps > 10**6: raise RuntimeError("no known cycle")
    return (1 if n == 1 else 0), u
def run(world, j, k, pairs, seed):
    rng = random.Random(seed)
    d = world; C, TK = TABLES[d]
    cnt = {}
    for _ in range(pairs):
        top = (1 << (j - k)) | rng.getrandbits(j - k)
        a = (top << k) | rng.getrandbits(k); b = (top << k) | rng.getrandbits(k)
        la = labels_w1(a, C, TK) if d == 1 else label_w5(a, C, TK)
        lb = labels_w1(b, C, TK) if d == 1 else label_w5(b, C, TK)
        cnt[(la, lb)] = cnt.get((la, lb), 0) + 1
    return cnt
def ratio(ones, dis, pairs):
    rho = ones/(2*pairs); base = 2*rho*(1-rho); p = dis/pairs
    return rho, p/base, math.sqrt(p*(1-p)/pairs)/base
TABLES = {1: build(1), 5: build(5)}
if __name__ == "__main__":
    mode = sys.argv[1]
    settings = [(32, 100000), (128, 100000), (512, 50000), (2048, 25000), (8192, 6000)]
    if mode == "w1":
        print("world 3x+1; labels: visits 5 | first entry <= 256 lands >= 185.  ratio = P(differ)/(2 rho(1-rho)) +- 1 s.e.")
        for j, pairs in settings:
            for frac, pred in ((1, 1/3), (2, 1/2), (3, 2/3)):
                k = j*frac//4; t0 = time.time()
                cnt = run(1, j, k, pairs, 1000*j + frac)
                out = []
                for idx in (0, 1):
                    ones = sum(v*(la[idx] + lb[idx]) for (la, lb), v in cnt.items())
                    dis = sum(v for (la, lb), v in cnt.items() if la[idx] != lb[idx])
                    rho, r, se = ratio(ones, dis, pairs); out.append("rho=%.4f ratio=%.4f+-%.4f" % (rho, r, se))
                print("j=%5d k=%5d pairs=%6d  visits5: %s | upper: %s | predicted limit %.4f  [%.0fs]" % (j, k, pairs, out[0], out[1], pred, time.time()-t0), flush=True)
    else:
        print("world 3x+5; label: reaches 1.  all pairs, and pairs with both starts prime to 5 (rho' = density among units)")
        for j, pairs in settings[:4]:
            for frac, pred in ((1, 1/3), (2, 1/2), (3, 2/3)):
                k = j*frac//4; t0 = time.time()
                cnt = run(5, j, k, pairs, 5000*j + frac)
                ones = sum(v*(la[0] + lb[0]) for (la, lb), v in cnt.items())
                dis = sum(v for (la, lb), v in cnt.items() if la[0] != lb[0])
                rho, r, se = ratio(ones, dis, pairs)
                up = sum(v for (la, lb), v in cnt.items() if la[1] and lb[1])
                uones = sum(v*(la[0] + lb[0]) for (la, lb), v in cnt.items() if la[1] and lb[1])
                udis = sum(v for (la, lb), v in cnt.items() if la[1] and lb[1] and la[0] != lb[0])
                rhou, ru, seu = ratio(uones, udis, up)
                mixed = sum(v for (la, lb), v in cnt.items() if la[1] != lb[1] and la[0] != lb[0])
                # model: units follow the arcsine factor c, the residue mod 5 is independent inside the block
                c = pred; rp = rho/0.8
                model = (2*0.2*0.8*rp + 0.64*2*rp*(1-rp)*c)/(2*rho*(1-rho))
                print("j=%5d k=%5d pairs=%6d  all: rho=%.4f ratio=%.4f+-%.4f | units only: rho'=%.4f ratio=%.4f+-%.4f | share of disagreements with exactly one multiple of 5: %.3f | paper limit %.4f, limit if only units merge %.4f [%.0fs]" % (j, k, pairs, rho, r, se, rhou, ru, seu, mixed/max(dis,1), pred, model, time.time()-t0), flush=True)
