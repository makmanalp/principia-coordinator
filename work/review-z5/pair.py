"""Independent replay of the pair chain (Zabaione5). y = a*x + b, a = 3^k, b in Z[1/3].
Derive the step symbolically (no closed form): x = (2X - e)/3^e, T(y) = (3^f y + f)/2."""
from fractions import Fraction as F
import random, sys
def par(r):  # r in Z_(2) cap Q, odd denominator
    assert r.denominator % 2 == 1
    return r.numerator & 1
def step(k, r, e):
    f = (e + par(r)) & 1
    # y = 3^k x + r, x = (2X - e)/3^e  => y = 3^(k-e)*2X - 3^(k-e) e + r
    a = F(3)**(k-e)*2; b = -F(3)**(k-e)*e + r
    # T(y) = (3^f y + f)/2 = (3^f a/2) X + (3^f b + f)/2
    a2 = F(3)**f*a/2; b2 = (F(3)**f*b + f)/2
    k2 = k + f - e
    assert a2 == F(3)**k2
    return k2, b2
def T(x): return (3*x+1)//2 if x & 1 else x//2
def v2(n):
    n = abs(n); c = 0
    if n == 0: return 10**9
    while n % 2 == 0: n //= 2; c += 1
    return c
def validate(trials=300, N=900, steps=400, seed=7):
    rnd = random.Random(seed)
    for i in range(trials):
        d = rnd.choice([1, -1, 2, -2, 3, 5, -7, 1000003, 2**40+1])
        tower = (i % 4 == 0)
        X = rnd.getrandbits(N)
        if tower: X = 4*X; Y = 3*X + 2; k, r = 1, F(2)
        else: Y = X - d; k, r = 0, F(-d)
        x, y = X, Y
        for t in range(steps):
            k, r = step(k, r, x & 1); x, y = T(x), T(y)
            diff = (F(y) - F(3)**k*x - r)
            assert v2(diff.numerator) >= N - t - 1 - 2*steps//3 or diff == 0, (i, t)
    print("pair.py validate ok:", trials, "pairs x", steps, "steps vs direct orbits")
if __name__ == "__main__":
    validate()
