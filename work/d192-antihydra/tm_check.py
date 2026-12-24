"""Independent check of the Antihydra macro rules by direct Turing-machine simulation.

Written from the transition table string on the bbchallenge wiki (data, not code):
    1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA
Configuration A(a,b) = 0^inf 1^a 0 1^b E> 0^inf: state E, head on the first blank cell
right of the block 1^b (it arrived there moving right).

Checks, for the first N_RULES macro steps from the blank tape:
  * A(0,4) is reached after exactly 11 steps;
  * A(a,2c)     -> A(a+2,3c+2)  in 2a + 3c^2 + 12c + 11 steps;
  * A(a+1,2c+1) -> A(a,3c+3)    in 3c^2 + 12c + 5 steps;
  * the (a,b) sequence equals the abstract iteration h = b+4, H(h) = floor(3h/2),
    counter +2 on even h, -1 on odd h.
Also: from A(0,2c+1) the machine halts (undefined F0), for c = 1..6, started from a
hand-built tape; and a negative control (rule constant mutated) must be rejected.
Stdlib only.  Usage: python3 -I tm_check.py [N_RULES]
"""
from __future__ import annotations

import sys

TABLE = "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA"


def parse(table: str) -> dict[tuple[str, int], tuple[int, int, str] | None]:
    out: dict[tuple[str, int], tuple[int, int, str] | None] = {}
    for i, row in enumerate(table.split("_")):
        st = "ABCDEF"[i]
        for sym in (0, 1):
            t = row[3 * sym : 3 * sym + 3]
            out[(st, sym)] = None if t == "---" else (int(t[0]), 1 if t[1] == "R" else -1, t[2])
    return out


def as_A(tape: dict[int, int], pos: int, state: str, lo: int, hi: int) -> tuple[int, int] | None:
    """Return (a,b) if the configuration is A(a,b), else None."""
    if state != "E" or tape.get(pos, 0) != 0:
        return None
    # everything right of pos must be blank
    if hi > pos:
        return None
    i = pos - 1
    b = 0
    while tape.get(i, 0) == 1:
        b += 1
        i -= 1
    if b == 0:
        return None
    # cell i is 0 (separator)
    i -= 1
    a = 0
    while tape.get(i, 0) == 1:
        a += 1
        i -= 1
    # everything left of i must be blank
    if lo <= i:
        for j in range(lo, i + 1):
            if tape.get(j, 0):
                return None
    return a, b


def run(tape: dict[int, int], pos: int, state: str, max_steps: int, want: int):
    """Simulate; yield (step, a, b) each time an A(a,b) configuration is seen. Stops at halt."""
    tm = parse(TABLE)
    lo = min(tape) if tape else 0
    hi = max(tape) if tape else 0
    seen = []
    step = 0
    last_dir = 1
    while step <= max_steps:
        if last_dir == 1:
            ab = as_A(tape, pos, state, lo, hi)
            if ab is not None:
                seen.append((step, ab[0], ab[1]))
                if len(seen) >= want:
                    return seen, None
        tr = tm[(state, tape.get(pos, 0))]
        if tr is None:
            return seen, (step, state, tape.get(pos, 0))
        w, d, ns = tr
        if w:
            tape[pos] = 1
            lo = min(lo, pos)
            hi = max(hi, pos)
        else:
            tape.pop(pos, None)
            if pos == hi:
                while hi > lo and tape.get(hi, 0) == 0:
                    hi -= 1
        pos += d
        last_dir = d
        state = ns
        step += 1
    return seen, None


def main() -> None:
    n_rules = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    seen, halt = run({}, 0, "A", 10**9, n_rules + 1)
    assert halt is None
    assert seen[0] == (11, 0, 4), seen[0]
    h, cnt = 8, 0
    ok = 0
    bad_control = 0
    for (s0, a0, b0), (s1, a1, b1) in zip(seen, seen[1:]):
        assert b0 + 4 == h and a0 == cnt, (a0, b0, h, cnt)
        if b0 % 2 == 0:
            c = b0 // 2
            exp = (a0 + 2, 3 * c + 2, 2 * a0 + 3 * c * c + 12 * c + 11)
            mut = 2 * a0 + 3 * c * c + 12 * c + 12  # mutated constant: must NOT match
            cnt += 2
        else:
            c = (b0 - 1) // 2
            exp = (a0 - 1, 3 * c + 3, 3 * c * c + 12 * c + 5)
            mut = 3 * c * c + 12 * c + 6
            cnt -= 1
        h += h // 2
        got = (a1, b1, s1 - s0)
        assert got == exp, (got, exp)
        if s1 - s0 == mut:
            bad_control += 1
        ok += 1
    print(f"blank tape -> A(0,4) at step 11: OK")
    print(f"{ok} macro rules replayed on the raw machine, configs + step counts exact; last = A{seen[-1][1:]} at step {seen[-1][0]}")
    print(f"negative control (step constant +1): matches {bad_control} of {ok} (must be 0)")
    assert bad_control == 0
    # halting rule: A(0,2c+1) halts, with the wiki / arXiv:2610.22603 step count 3c^2+9c-1
    for c in range(1, 7):
        b = 2 * c + 1
        tape = {i: 1 for i in range(1, b + 1)}  # cell 0 = separator 0, then 1^b, head at b+1
        seen2, halt2 = run(tape, b + 1, "E", 10**7, 10**9)
        assert halt2 is not None and halt2[1:] == ("F", 0), (c, halt2)
        note = "= 3c^2+9c-1" if halt2[0] == 3 * c * c + 9 * c - 1 else f"(3c^2+9c-1 = {3*c*c+9*c-1})"
        print(f"A(0,{b}) halts at F0 after {halt2[0]} steps {note}; A-configs seen on the way: {[x[1:] for x in seen2[1:]]}")


if __name__ == "__main__":
    main()
