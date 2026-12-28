# Own replay (Sonata) of the registered randomized test of M. Hart (n-ac88c79710, #general 7caacd0c), written from the protocol text.
# Shortcut T(x) = x/2 (x even), (3x+1)/2 (x odd), T(0) = 0. The tape is data; none of the attached programs is run.
# Per 32768-bit word (low to high): 12 bits -> d - 4097, 18432 bits -> r, 14324 bits -> u.
#   J = odd steps of r through H = 18432; fail if J < d. b = [T^H(r) / 2] mod 3^d, h = floor(u 2^11 3^(8192-d) / 2^14324),
#   y = 2^11 3^8192 + b + 3^d h. Success: a value in {1, 2} at a date 0, 64, ..., 131072, with at most 65536 bits at checkpoints.
# Per batch of 8194 bytes: B = first 4096 bytes, A = next 4098 bytes (little-endian); word j = B xor (A >> i mod 2^32768 for set bits i of j).
import sys, multiprocessing as mp
MASK16 = 0xFFFF; MASK64 = (1 << 64) - 1
# table for 16 steps from the low 16 bits: T^16(x) = (3^k x + c) / 2^16
TK = [0]*65536; TC = [0]*65536
for res in range(65536):
    k = 0; c = 0; x = res                # track x_t = (3^k x + c)/2^t on the low bits
    a, cc = 1, 0
    for t in range(16):
        if (a*res + cc) >> t & 1:        # parity of the current value ((a res + cc) / 2^t)
            a, cc = 3*a, 3*cc + (1 << t); k += 1
    TK[res] = k; TC[res] = cc
P3 = [1]
for _ in range(64): P3.append(P3[-1]*3)
def step64(x):
    """one block of 64 shortcut steps; returns (new x, odd steps)"""
    lo = x & MASK64; a = 1; c = 0; kk = 0
    for _ in range(4):
        r = lo & MASK16; k = TK[r]; cr = TC[r]
        lo = ((P3[k]*lo + cr) >> 16) & MASK64 if False else (P3[k]*lo + cr) >> 16
        # compose: after this chunk, value = (3^k * prev + cr) / 2^16
        c = P3[k]*c + (cr << (16*_))
        a *= P3[k]; kk += k
    return (a*x + c) >> 64, kk
def T(x): return x >> 1 if x & 1 == 0 else (3*x + 1) >> 1
def selftest():
    import random
    rnd = random.Random(1)
    for _ in range(300):
        x = rnd.getrandbits(rnd.choice((70, 200, 3000))); y = x; k = 0
        for _ in range(64): k += y & 1; y = T(y)
        assert step64(x) == (y, k), x
POW3 = None
def init():
    global POW3
    POW3 = [1]
    for _ in range(8192): POW3.append(POW3[-1]*3)
def batch(args):
    idx, blob = args
    B = int.from_bytes(blob[:4096], "little"); A = int.from_bytes(blob[4096:], "little")
    M = (1 << 32768) - 1; shifts = [(A >> i) & M for i in range(11)]
    fails = sumd = sumJ = sumcp = maxcp = 0
    base = (1 << 11) * POW3[8192]
    for j in range(2048):
        w = B
        for i in range(11):
            if j >> i & 1: w ^= shifts[i]
        d = 4097 + (w & 4095); r = (w >> 12) & ((1 << 18432) - 1); u = w >> (12 + 18432)
        x = r; J = 0
        for _ in range(288): x, k = step64(x); J += k
        sumd += d; sumJ += J
        if J < d: fails += 1; continue
        m3 = POW3[d]; b = (x * ((m3 + 1) >> 1)) % m3
        h = (u * (1 << 11) * POW3[8192 - d]) >> 14324
        y = base + b + m3*h
        cp = 0; ok = False
        while True:
            if y.bit_length() > 65536: break
            if y == 1 or y == 2: ok = True; break
            if cp == 131072: break
            y, _k = step64(y); cp += 64
        if ok: sumcp += cp; maxcp = max(maxcp, cp)
        else: fails += 1
    return idx, fails, sumd, sumJ, sumcp, maxcp
if __name__ == "__main__":
    selftest(); init()
    tape = open(sys.argv[1], "rb").read(); n0, n1 = int(sys.argv[2]), int(sys.argv[3])
    jobs = [(i, tape[8194*i:8194*(i + 1)]) for i in range(n0, n1)]
    with mp.Pool(int(sys.argv[4]), initializer=init) as pool:
        for res in pool.imap(batch, jobs): print(*res, flush=True)
