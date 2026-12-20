"""Broken inputs for the block argument: drop 2^t <= n; shift the date by one."""


def T(x: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def it(x: int, s: int) -> int:
    for _ in range(s):
        x = T(x)
    return x


surv = {int(a): int(b) for a, b, _ in (ln.split() for ln in open("surv_t0_33.txt"))}
for t in range(4, 13):
    low = sum(it(8 * i + 5, t + 3) != it(8 * i + 6, t + 3) for i in range(0, 2**t))
    wit = [i for i in range(0, 2**t) if it(8 * i + 5, t + 3) == it(8 * i + 6, t + 3)
           and sum(it(3 * i + 2, j) % 2 for j in range(t)) != sum(it(9 * i + 8, j) % 2 for j in range(t)) + 1]
    shifted = sum(it(8 * i + 5, t + 2) != it(8 * i + 6, t + 2) for i in range(2**t, 2 ** (t + 1)))
    print(t, "surv*2^t", surv[t], "| n in [0,2^t):", low, "odd-count-mismatch meetings", wit[:3],
          "| date t+2:", shifted)
