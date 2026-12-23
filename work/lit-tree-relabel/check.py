"""Check: participant's tree (root 0) is the inverse Collatz tree shifted by n = m - 1."""


def theirs(n: int) -> list[int]:
    return [2 * n + 1] + ([(n - 3) // 3] if n % 6 == 3 and n >= 9 else [])


def collatz_inv(m: int) -> list[int]:
    return [2 * m] + ([(m - 1) // 3] if m % 6 == 4 and m > 4 else [])


def step(n: int) -> int:  # C conjugated by the shift
    return (n - 1) // 2 if n % 2 else 3 * n + 3


DEPTH = 45
level_t, level_c, total = [0], [1], 1
for d in range(1, DEPTH + 1):
    nxt_t: list[int] = []
    nxt_c: list[int] = []
    for n, m in zip(level_t, level_c):
        kt, kc = theirs(n), collatz_inv(m)
        assert [k + 1 for k in kt] == kc, (n, m, kt, kc)
        assert all(step(k) == n for k in kt)
        nxt_t += kt
        nxt_c += kc
    level_t, level_c = nxt_t, nxt_c
    total += len(level_t)
    if d % 5 == 0:
        print(d, len(level_t), total)
assert len(set(level_t)) == len(level_t)

# global check: every n < 10^6 reaches 0 under the shifted map
ok = {0}
for start in range(1, 10**6):
    path, x = [], start
    while x not in ok and x >= start:
        path.append(x)
        x = step(x)
    ok.update(path)
print("all n < 1e6 descend to 0:", all(i in ok for i in range(10**6)))


# full binary tree on odd numbers prime to 3: left = first such predecessor, right = next such sibling
def odd_step(b: int) -> int:
    x = 3 * b + 1
    return x // (x & -x)


def next_sib(b: int) -> int:
    b = 4 * b + 1
    return b if b % 3 else 4 * b + 1


def first_child(a: int) -> int:
    b = (2 * a - 1) // 3 if a % 3 == 2 else (4 * a - 1) // 3
    return b if b % 3 else 4 * b + 1


level: list[tuple[int, int | None]] = [(5, 1)]  # (node, parent value); 5 = first predecessor of 1 other than 1
seen = {5}
for _ in range(16):
    nxt: list[tuple[int, int | None]] = []
    for b, a in level:
        c, s = first_child(b), next_sib(b)
        assert b % 2 and b % 3 and odd_step(b) == a
        assert odd_step(c) == b and odd_step(s) == a
        nxt += [(c, b), (s, a)]
    for b, _a in nxt:
        assert b not in seen
        seen.add(b)
    level = nxt
print("binary tree: full to depth 16,", len(seen), "distinct labels")
