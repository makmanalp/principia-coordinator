"""Local-at-P sieve and 2-adic cylinder coverage on the census (exact integers)."""
from __future__ import annotations
import sys
from cycles import cycle_from, word

def RD(w: str) -> tuple[int, int]:
    S, K = len(w), w.count("1")
    R, ones_after = 0, K
    for i, ch in enumerate(w):
        if ch == "1":
            ones_after -= 1
            R += 3**ones_after * 2**i
    return R, 2**S - 3**K

primes = [p for p in range(5, 60) if all(p % q for q in range(2, p))]
ok = bad_coprime = 0
witness = None
mins = []
for line in open(sys.argv[1]):
    d, x = map(int, line.split()[:2])
    c = cycle_from(x, d); w = word(c)
    R, D = RD(w)
    assert (d * R) % D == 0 and d * R // D == x  # cycle equation in world d
    mins.append((d, x))
    for p in primes:
        if D % p == 0:
            if d % p:
                assert R % p == 0; ok += 1
            elif R % p and witness is None:
                witness = (d, x, p, len(w), w.count("1"))
print("local implication p|D => p|R checked (p<60, p prime to d):", ok, "instances, 0 failures")
print("broken control (drop 'p prime to d'): first failure", witness)
for j in (3, 4, 5, 6):
    res = {x % 2**j for d, x in mins if x > d}
    print(f"odd residues mod 2^{j} hit by census minima with x>d: {len(res)}/{2**(j-1)}")
