"""Construct short synchronizing extensions. Exact finite checks only."""
from fractions import Fraction as F
from math import factorial
import json


def shortcut(x):
    return (3*x+1)//2 if x & 1 else x//2


def walk(x, steps):
    odd = 0
    for _ in range(steps):
        odd += x & 1
        x = shortcut(x)
    return x, odd


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def align(a, b):
    """The two states are a[0]+3^a[1] y, b[0]+3^b[1] y for unread y."""
    h = a[1] - b[1]
    assert h
    budget = 3 + v2(abs(h))
    assert v2(3**abs(h)-1) < budget
    directions = [0, 0]
    chosen = None
    for y in range(1 << budget):
        r, s = a[0]+(3**a[1])*y, b[0]+(3**b[1])*y
        for i in range(1, budget+1):
            delta = (r & 1) - (s & 1)
            if delta:
                directions[delta > 0] += 1
                if delta*h < 0 and chosen is None:
                    chosen = (i, y % (1 << i))
                break
            r, s = shortcut(r), shortcut(s)
    assert min(directions) >= (1 << (budget-2)) and directions[0] == directions[1]
    return chosen


def canonical_merge(r, depth):
    n = depth
    a, b = walk(r, n), walk(r+1, n)
    gap = abs(a[1]-b[1])
    while a[1] != b[1]:
        h = a[1]-b[1]
        bits, add = align(a, b)
        r += add << n
        n += bits
        a, b = walk(r, n), walk(r+1, n)
        assert abs(a[1]-b[1]) == abs(h)-1
    assert n-depth <= 4*gap
    match = n
    start_gap = abs(a[0]-b[0])
    while a[0] != b[0]:
        d = abs(a[0]-b[0])
        if d == 1:
            bits, target = 3, 4
        elif d % 2 == 0:
            bits, target = 1, 0
        elif d % 4 == 1:
            bits, target = 2, 1
        else:
            bits, target = 2, 2
        add = ((target - min(a[0], b[0])) * pow(3, -a[1], 2**bits)) % (2**bits)
        r += add << n
        n += bits
        a, b = walk(r, n), walk(r+1, n)
        assert a[1] == b[1]
        assert 6*abs(a[0]-b[0]) <= 5*d
    assert n - match <= 8*start_gap.bit_length()+3
    assert r < (1 << n)
    for t in (0, 1, 137):
        x = r+(t << n)
        assert walk(x, n) == walk(x+1, n)
    return r, n, gap, start_gap


def verify_offset_branches():
    for d in range(1, 65537):
        if d == 1:
            k, x, expected = 3, 4, 0
        elif d % 2 == 0:
            k, x, expected = 1, 0, d//2
        elif d % 4 == 1:
            k, x, expected = 2, 1, (3*d+1)//4
        else:
            k, x, expected = 2, 2, (3*d-1)//4
        lo, c = walk(x, k)
        hi, e = walk(x+d, k)
        assert c == e and hi-lo == expected
        assert 6*expected <= 5*d


def deadline_inequality():
    # ln 2 < .70 and 1.09 < ln 3 < 1.10, by bounded exp series.
    def exp_bounds(a):
        partial = sum(a**i / factorial(i) for i in range(15))
        return partial, partial + (a**15 / factorial(15))/(1-a/16)
    assert exp_bounds(F(7, 10))[0] > 2
    assert exp_bounds(F(109, 100))[1] < 3
    assert exp_bounds(F(11, 10))[0] > 3
    ub = (1+F(523, 50)*F(11, 10))/(1+F(109, 70))
    assert ub < 5
    return str(ub)


def main():
    b = 13
    greatest = [0, 0, 0]
    for r in range(2**b):
        last, n, h, off = canonical_merge(r, b)
        assert last % 2**b == r
        greatest = list(map(max, greatest, [n-b, h, off]))
    verify_offset_branches()
    print(json.dumps(dict(prefix_length=b, prefixes=2**b,
          largest_extension=greatest[0], largest_initial_count_gap=greatest[1],
          largest_offset_at_count_match=greatest[2], offset_branches=65536,
          shortcut_clock_leading_factor_upper=deadline_inequality()),
          indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
