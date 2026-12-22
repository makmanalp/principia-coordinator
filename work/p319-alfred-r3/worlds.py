"""3x+d controls: genuine T_d cycles that split into n>=2 equal-count copies with distinct words.
For each: common prefix (u gaps, U steps), differing numerators R_i (positions from 0),
checks d*(R_i-R_j) = 2(2^E d_{i+1,j+1} - 3^g d_ij) with integer d_ij=(x_i-x_j)/2^{U+1},
span R vs the d=1 window W=2(2^E+3^g) and the world window W/|d|; and whether copy inputs are
congruent mod d (=> the d=1 joint system (2) has an integer solution although no d=1 orbit exists).
Stdlib only, our own code."""


def step(x: int, d: int) -> tuple[int, int]:
    y = 3 * x + d
    e = 0
    while y % 2 == 0:
        y //= 2
        e += 1
    return y, e


def cycles(d: int, xmax: int, itmax: int = 4000) -> dict[int, list[tuple[int, int]]]:
    found: dict[int, list[tuple[int, int]]] = {}
    for x0 in range(1, xmax, 2):
        x = x0
        hist: set[int] = set()
        ok = True
        for _ in range(itmax):
            if x in hist:
                break
            hist.add(x)
            x, _e = step(x, d)
            if abs(x) > 10**30:
                ok = False
                break
        if not ok or x not in hist:
            continue
        cyc: list[tuple[int, int]] = []
        y = x
        while True:
            y2, e = step(y, d)
            cyc.append((y, e))
            y = y2
            if y == x:
                break
        m = min(c[0] for c in cyc)
        if m not in found:
            k = [c[0] for c in cyc].index(m)
            found[m] = cyc[k:] + cyc[:k]
    return found


def Rw(gaps: tuple[int, ...]) -> int:
    R = 0
    t = 0
    for e in gaps:
        R = 3 * R + 2**t
        t += e
    return R


def splits(cyc: list[tuple[int, int]]):
    K = len(cyc)
    xs = [c[0] for c in cyc]
    es = [c[1] for c in cyc]
    P = sum(es)
    for n in range(2, K + 1):
        if K % n or P % n:
            continue
        g, E = K // n, P // n
        for s in range(g):
            flat = [es[(s + j) % K] for j in range(K)]
            blocks = [tuple(flat[k * g:(k + 1) * g]) for k in range(n)]
            if any(sum(b) != E for b in blocks) or len(set(blocks)) == 1:
                continue
            u = 0
            while u < g and len({b[u] for b in blocks}) == 1:
                u += 1
            yield n, g, E, s, blocks, u, [xs[(s + k * g) % K] for k in range(n)]


def main() -> None:
    out = []
    for d in [x for x in range(-401, 402, 2) if x % 3 and x != 1]:
        for m, cyc in cycles(d, 1500 if abs(d) < 100 else 600).items():
            for n, g, E, s, blocks, u, xin in splits(cyc):
                U = sum(blocks[0][:u])
                W = 2 * (2**E + 3**g)
                R = [Rw(b[u:]) for b in blocks]
                div = all((xin[i] - xin[j]) % 2 ** (U + 1) == 0 for i in range(n) for j in range(n))
                M = 2 ** (U + 1)
                ok = div and all(
                    d * (R[i] - R[j])
                    == 2 * (2**E * ((xin[(i + 1) % n] - xin[(j + 1) % n]) // M) - 3**g * ((xin[i] - xin[j]) // M))
                    for i in range(n) for j in range(n))
                cong = all((xin[i] - xin[0]) % abs(d) == 0 for i in range(n))
                span = max(R) - min(R)
                out.append((d, m, len(cyc), n, g, E, u, U, blocks, xin, R, span, W, ok, cong))
    print(len(out), "splittings found")
    for row in sorted(out, key=lambda r: (r[3] < 3, abs(r[0]), r[4])):
        d, m, Kc, n, g, E, u, U, blocks, xin, R, span, W, ok, cong = row
        print(f"d={d} cyc_min={m} K={Kc} n={n} g={g} E={E} u={u} U={U} blocks={blocks} inputs={xin} R={R} "
              f"span={span} W={W} span<W:{span < W} span*|d|>=W:{span * abs(d) >= W} identity_ok:{ok} inputs_cong_mod_d:{cong}")


if __name__ == "__main__":
    main()
