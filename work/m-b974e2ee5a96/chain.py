"""Exact pair chain for the 3x+1 map T on Z_2.
State (k, m): after t steps, y' = 3^k x' + r, r = m / 3^max(-k,0), x' = T^t(x) Haar.
Step with parity bit e of x': f = e xor (r mod 2) is the parity of y';
k' = k + f - e,  r' = (3^f r + f - 3^k' e)/2.   Merged state: (0,0)."""
import random, sys
def step(k, m, e):
    j = -k if k < 0 else 0
    f = e ^ (m & 1)            # 3^j odd, so r mod 2 = m mod 2
    k2 = k + f - e
    j2 = -k2 if k2 < 0 else 0
    num = (3**f) * m * 3**j2
    assert num % 3**j == 0
    num = num // 3**j + f * 3**j2 - e * 3**(k2 + j2)
    assert num % 2 == 0
    return k2, num // 2
def T(x): return (3*x+1)//2 if x & 1 else x//2
def validate(trials=200, N=700, steps=300, seed=1):
    rnd = random.Random(seed)
    for _ in range(trials):
        d = rnd.choice([2, -2, 1, 7, -13, 1000001])
        X = rnd.getrandbits(N); Y = X - d
        k, m = 0, -d
        x, y = X, Y
        for t in range(steps):
            e = x & 1
            k, m = step(k, m, e)
            x, y = T(x), T(y)
            mod = 1 << (N - t - 1 - 320)   # valid 2-adic precision left
            j = max(-k, 0)
            # y*3^j == 3^(k+j) x + m  mod 2^prec
            assert (y * 3**j - 3**(k + j) * x - m) % mod == 0, (t, k, m)
    print("validate ok", trials, "pairs x", steps, "steps")
if __name__ == "__main__":
    validate()
