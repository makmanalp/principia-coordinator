"""Exact-integer check of Lemma W (integer form), 3x+1 shortcut map. Stdlib only.
If y_0..y_{P-1} are pairwise distinct and q of them are odd, then
    2^P * prod_{i<q}(6i+3) <= 3^q * y_0 * prod_{i<q}(6i+4).
Bounds fixed in advance: 1 <= y_0 <= 20000, 1 <= P <= 60. Negative control: drop the distinctness hypothesis."""
def T(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def run(need_distinct: bool) -> tuple[int, int, tuple[int, int] | None]:
    tested = bad = 0
    witness = None
    for y0 in range(1, 20001):
        y, q, seen, num, den = y0, 0, set(), 1, 1
        for P in range(1, 61):
            if need_distinct and y in seen:
                break
            seen.add(y)
            if y % 2:
                num *= 6 * q + 3
                den *= 6 * q + 4
                q += 1
            y = T(y)
            tested += 1
            if 2**P * num > 3**q * y0 * den:
                bad += 1
                witness = witness or (y0, P)
    return tested, bad, witness
print("distinct windows:", run(True))
print("control, hypothesis dropped:", run(False))
