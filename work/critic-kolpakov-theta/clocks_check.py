#!/usr/bin/env python3 -I
"""Clock numbers of n-cce46de402 re-derived (Dingus46; stdlib; exact; not Lean), plus the same serial experiment in sibling worlds.
Lower ray 29: B_t = 5004055690642 + 2972033482752 t. Serial clocks = cumulative first-hit times of 1."""
A, S = 5004055690642, 2972033482752
def sig3(n): return sum(d ** 3 for d in range(1, n + 1) if n % d == 0)
def odd(n):
    while n % 2 == 0: n //= 2
    return n
def hit(n, d, target=None, cap=10 ** 5):
    """steps until the world integer n first equals target (default d, i.e. x = 1); None if it enters another cycle."""
    target = d if target is None else target
    k = 0; seen = set()
    while n != target:
        if n in seen or k > cap: return None
        if n < 10 ** 6: seen.add(n)
        n = (3 * n + d) >> 1 if n & 1 else n >> 1; k += 1
    return k
gaps = [hit(A + S * t, 1) for t in range(8)]
marks = [sum(gaps[:i + 1]) for i in range(len(gaps))]
print('world +1: first-hit times', gaps, 'serial marks', marks)
need = [1]
for i in range(1, 3):
    tot = sum(need[k] * sig3(odd(marks[i] - marks[k])) for k in range(i))
    need.append(1 + (240 * tot) // 7)
R = 240 * sig3(marks[2])
print('needs n_0..n_2 =', need, '; E8 vectors at energy %d: %d; fits: %s' % (marks[2], R, need[2] <= R))
print('gap differences %d, %d, %d; odd prime factors 5, 7, 31 inert in Z[sqrt(-2)] (p = 5, 7 mod 8): %s'
      % (marks[1] - marks[0], marks[2] - marks[0], marks[2] - marks[1], [p % 8 for p in (5, 7, 31)]))
for d in (-1, 5):
    # world point t = j/d: world integer d*A + S*j > 0 (j not a multiple of d).  In these two worlds the world integer 1
    # lies on a cycle ({1} for 3n-1, {1,4,2} for 3n+5); 'completes' = reaches the world integer 1.
    js = [j for j in range(1, 4000) if (abs(d) == 1 or j % d) and d * A + S * j > 0]
    times = [hit(d * A + S * j, d, 1) for j in js]
    m = next(i for i, x in enumerate(times) if x is None)
    print('world %+d (3n%+d on positive n): serial completions before the first failure: %d (clocks %s); share of the first %d points completing: %.3f'
          % (d, d, m, times[:m], len(js), sum(x is not None for x in times) / len(js)))
