"""Checks for n-7169be4953 (alfredrossi part 8). Stdlib, our own code.
(a) world controls: T_d cycles split into n>=3 equal-count sections; columns = finest common
    subdivision; test 1/2 of part 8 in d=1 form and in world form (numerators times d).
    Theorem predicts: world form fails somewhere for every genuine T_d cycle with 3 not dividing d.
(b) reversal decompositions dR/2 = 3^h a + 2^D b at h=7, D=11,12 (distances 2a -> 2b), realized
    on integer trajectories by a residue lift.
(c) mod-3 cluster lemma for distance sets S: brute force over small x."""
import sys
from itertools import combinations

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from worlds import cycles, splits, step  # noqa: E402


def Rw(gaps: tuple[int, ...]) -> int:
    R = 0
    t = 0
    for e in gaps:
        R = 3 * R + 2**t
        t += e
    return R


def columns(blocks: list[tuple[int, ...]]) -> list[list[tuple[int, ...]]]:
    g = len(blocks[0])
    cuts = [0]
    cum = [[0] for _ in blocks]
    for b, c in zip(blocks, cum):
        for e in b:
            c.append(c[-1] + e)
    for j in range(1, g + 1):
        if len({c[j] for c in cum}) == 1:
            cuts.append(j)
    return [[b[a:c] for b in blocks] for a, c in zip(cuts, cuts[1:])]


def tests(cols: list[list[tuple[int, ...]]], d: int) -> bool:
    for col in cols:
        h, D = len(col[0]), sum(col[0])
        R = [d * Rw(w) for w in col]
        if max(R) - min(R) > 2 * (3**h + 2**D):
            return False
        for v in R:
            for w in R:
                num = 3**h + (v - w) // 2
                if num % 2**D == 0 and num // 2**D not in (-1, 0):
                    return False
    return True


def part_a() -> None:
    n_tot = pass1 = passw = 0
    ex = []
    for d in [x for x in range(-401, 402, 2) if x % 3 and x != 1]:
        for _m, cyc in cycles(d, 1500 if abs(d) < 100 else 600).items():
            for n, _g, _E, _s, blocks, _u, _xin in splits(cyc):
                if n < 3:
                    continue
                cols = columns(blocks)
                n_tot += 1
                t1 = tests(cols, 1)
                tw = tests(cols, d)
                pass1 += t1
                passw += tw
                if t1 and len(ex) < 3:
                    ex.append((d, blocks, [len(c[0]) for c in cols]))
    print(f"(a) n>=3 splittings of T_d cycles: {n_tot}; pass part-8 tests in d=1 form: {pass1}; in world form: {passw}")
    for e in ex:
        print("    d=1-form passes (not a d=1 cycle):", e)


def part_b() -> None:
    from itertools import combinations as comb

    for D in (11, 12):
        h = 7
        words = []
        for cuts in comb(range(1, D), h - 1):
            c = (0,) + cuts + (D,)
            words.append(tuple(c[i + 1] - c[i] for i in range(h)))
        Rv = {w: Rw(w) for w in words}
        cnt: dict[tuple[int, int], int] = {}
        witness: dict[tuple[int, int], tuple] = {}
        for A in words:
            for B in words:
                x = (Rv[A] - Rv[B]) // 2
                if x <= 0:
                    continue
                for a in range(1, 4):
                    r = x - 3**h * a
                    if r > 0 and r % 2**D == 0 and r // 2**D <= 3:
                        b = r // 2**D
                        cnt[(a, b)] = cnt.get((a, b), 0) + 1
                        witness.setdefault((a, b), (A, B))
        print(f"(b) h=7 D={D}: ordered list pairs with (R_A-R_B)/2 = 3^7 a + 2^D b, a,b<=3: {dict(sorted(cnt.items()))}")
        for (a, b), (A, B) in sorted(witness.items()):
            if a > 2 or b > 2:
                continue
            # realize: x_B in B's residue class mod 2^(D+1), x_A = x_B - 2a?  A has larger R: entry x_A < x_B
            for xb in range(1, 2 ** (D + 2), 2):
                ok = True
                y = xb
                for e in B:
                    y2, e2 = step(y, 1)
                    if e2 != e:
                        ok = False
                        break
                    y = y2
                if not ok:
                    continue
                xa = xb - 2 * a
                z = xa
                for e in A:
                    z2, e2 = step(z, 1)
                    if e2 != e:
                        ok = False
                        break
                    z = z2
                if ok and xa > 0 and xa % 3 and xb % 3:
                    print(f"    (a,b)=({a},{b}) A={''.join(map(str, A))} B={''.join(map(str, B))}: "
                          f"entry {xa},{xb} (diff {xb - xa}) -> exit {z},{y} (diff {y - z})")
                    break


def part_c() -> None:
    def blocked(S: set[int]) -> bool:
        # can three odd non-multiples of 3 have every pair that is "reversed-like" within S?
        # lemma form: no label lies in two pairs with distances in S unless a multiple of 3 is forced.
        for x in range(1, 400, 2):
            for a in S:
                for b in S:
                    for y, z in ((x + a, x + a + b), (x + a, x - b), (x + a, x + b)):
                        vals = {x, y, z}
                        if len(vals) == 3 and min(vals) > 0 and all(v % 2 and v % 3 for v in vals):
                            return False
        return True

    for S in ({2}, {4}, {2, 4}, {4, 8}, {2, 10}, {2, 6}, {2, 4, 6}, {2, 8}, {4, 10}):
        print(f"(c) S={sorted(S)}: label in two S-pairs impossible mod 3: {blocked(S)}")


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    _ = combinations
