"""Independent checks on cells.c output ('j a ap cr U V'):
 1. direct integer orbits: T^j c = 9 T^j(9c-1) - 1 for c = cr + 2^j t, several t (incl. huge);
 2. odd counts: u-word has a odd steps, v-word ap = a-4;
 3. C81: ball in 1+9Z_3 (V = 1 mod 9)  <=>  r_w = 8*2^j (mod 81);
 4. ball: for t with c = 1 mod 9, b = T^j(9c-1) is = 1 mod 9 and lies in beta + 3^a Z.
Also reports the (j, cr) list is duplicate-free."""
import random
import sys


def T(x: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def run(x: int, j: int) -> tuple[int, int, list[int]]:
    odd, pos = 0, []
    for i in range(j):
        if x % 2:
            odd += 1
            pos.append(i)
        x = T(x)
    return x, odd, pos


def main() -> None:
    rng = random.Random(1)
    seen = set()
    bad = c81_bad = n = 0
    for line in open(sys.argv[1]):
        j, a, ap, cr, U, V = map(int, line.split())
        n += 1
        assert (j, cr) not in seen
        seen.add((j, cr))
        for t in (0, 1, -3, rng.randrange(10**30), -rng.randrange(10**30)):
            c = cr + (1 << j) * t
            u, mu, pos = run(c, j)
            v, mv, _ = run(9 * c - 1, j)
            if not (u == 9 * v - 1 and mu == a and mv == ap == a - 4):
                bad += 1
        _, _, pos = run(cr, j)
        rw = sum(3 ** (a - 1 - k) * 2 ** p for k, p in enumerate(pos))
        usable = V % 9 == 1
        c81 = (rw - 8 * 2**j) % 81 == 0
        if usable != c81:
            c81_bad += 1
        if usable:
            t1 = ((1 - cr) * pow(2, -j, 9)) % 9
            beta = (V + 3 ** (a - 2) * t1) % 3**a
            for k in range(3):
                t = t1 + 9 * rng.randrange(10**20)
                c = cr + (1 << j) * t
                b, _, _ = run(9 * c - 1, j)
                if not (c % 9 == 1 and b % 9 == 1 and (b - beta) % 3**a == 0):
                    bad += 1
    print("cells", n, "orbit/ball failures", bad, "C81 mismatches", c81_bad)


if __name__ == "__main__":
    main()
