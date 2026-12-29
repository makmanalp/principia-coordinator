# Own stress test (Sonata) of the inequality stated in M. Hart's #general post 57b43f78, simplest case: two consecutive rows of
# lengths l0, l1 (N = l0 + l1) from a positive integer m, constants B0, B1 with B1 = c*B0, c rational with numerator and denominator
# at most CMAX (d = 1, selected entry B0). Stated bound: N + v2(x_N) <= log2(m / 3^v3(m)) + log2(B0 / 3^v3(B0)) + o(N).
# My reading of the expansion hypothesis: the log2 gain at the cut after row 0 is at least EPS*N.
# slack = log2(m') + log2(B0') - N - v2(x_N). Maps: "c" 3x+1 shortcut, "m" 3x-1 shortcut (control).
import math, sys
from math import gcd
CMAX = 8; EPS = 0.05
def orbit(m, n, kind):
    xs = [m]; Js = [0]
    for _ in range(n):
        x = xs[-1]
        if x % 2: xs.append((3*x + (1 if kind == "c" else -1))//2); Js.append(Js[-1] + 1)
        else: xs.append(x//2); Js.append(Js[-1])
    return xs, Js
def strip3(n):
    n = abs(n)
    while n and n % 3 == 0: n //= 3
    return n
def v2(n):
    return (n & -n).bit_length() - 1
def scan(starts, NMAX, kind, LMIN=8):
    worst = {}; cnt = 0
    for m in starts:
        xs, Js = orbit(m, NMAX, kind); m3 = strip3(m)
        for l0 in range(LMIN, NMAX - LMIN + 1):
            h0 = Js[l0]
            if h0 == 0 or h0*math.log2(3) - l0 < EPS*(l0 + 2): continue
            B0 = xs[l0]*(1 << l0) - 3**h0 * xs[0]
            if B0 == 0: continue
            for l1 in range(LMIN, NMAX - l0 + 1):
                N = l0 + l1
                if h0*math.log2(3) - l0 < EPS*N: break
                h1 = Js[N] - h0
                B1 = xs[N]*(1 << l1) - 3**h1 * xs[l0]
                if B1 == 0: continue
                g = gcd(abs(B0), abs(B1))
                if abs(B0)//g > CMAX or abs(B1)//g > CMAX: continue
                cnt += 1
                slack = math.log2(m3) + math.log2(strip3(B0)) - N - v2(xs[N])
                b = N//10*10
                if b not in worst or slack/N < worst[b][0]: worst[b] = (slack/N, slack, m, l0, l1, h0, h1, B0, B1)
    return cnt, worst
def show(name, res):
    cnt, w = res
    print("%s: %d instances (both rows of length >= 8, B1/B0 of height <= %d)" % (name, cnt, CMAX))
    for b in sorted(w):
        t = w[b]; print("    N in [%d, %d): least slack/N = %+.3f (slack %+.2f) at m = %d, rows %d + %d, odd counts %d, %d, B1/B0 = %s" % (b, b + 10, t[0], t[1], t[2], t[3], t[4], t[5], t[6], __import__("fractions").Fraction(t[8], t[7])))
show("3x+1, all m < 2^18, N <= 26", scan(range(1, 1 << 18), 26, "c"))
show("3x+1, m = 3^a u (a <= 60, u <= 400 prime to 3), N <= 90", scan([3**a * u for a in range(1, 61) for u in range(1, 401) if u % 3], 90, "c"))
show("control 3x-1, cycle members 5, 7, 10, 17, 25, 37, 55, 82, 41, 61, 91, N <= 90", scan([5, 7, 10, 17, 25, 37, 55, 82, 41, 61, 91], 90, "m"))
