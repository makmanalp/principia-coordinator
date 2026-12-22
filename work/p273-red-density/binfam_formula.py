"""In-range size of the binary-partition subfamily by formula:
#{(m,p): S = 2^(m+1) + N, N = sum_j 2^(m-j+1) p_j, 3^K < 2^S < 4^K with K = 2^m + N (zeros)}.
For each m, the number of p with a given N is the number of partitions of N into parts
2, 4, ..., 2^m. Usage: python3 binfam_formula.py SMAX [check]"""

import sys


def parts_count(N: int, m: int) -> int:
    # partitions of N into parts 2^1..2^m
    ways = [1] + [0] * N
    for i in range(1, m + 1):
        part = 2**i
        for n in range(part, N + 1):
            ways[n] += ways[n - part]
    return ways[N]


def fam_in_range(S: int) -> int:
    tot = 0
    m = 1
    while 2 ** (m + 1) <= S:
        N = S - 2 ** (m + 1)
        K = 2**m + N
        if 3**K < 2**S < 4**K:
            tot += parts_count(N, m)
        m += 1
    return tot


if __name__ == "__main__":
    smax = int(sys.argv[1])
    if len(sys.argv) > 2:
        from binfam import family
        from red_gen import in_range, swap

        fam = family(smax)
        rng: dict[int, int] = {}
        for w in fam:
            if in_range(swap(w)):
                rng[len(w)] = rng.get(len(w), 0) + 1
        mism = [S for S in range(2, smax + 1) if rng.get(S, 0) != fam_in_range(S)]
        print("formula vs enumeration mismatches:", mism)
    best = {}
    for S in range(2, smax + 1):
        c = fam_in_range(S)
        m = S.bit_length()
        if c > best.get(m, (0, 0))[1]:
            best[m] = (S, c)
    for m, (S, c) in sorted(best.items()):
        print(f"S={S} family_in_range={c}")
