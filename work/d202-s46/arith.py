"""Exact-integer checks of the door arithmetic used in the note (stdlib).

O1 left(v)=right(w) never; turn(v)=left(q) iff 9v=4q; turn(v)=right(w) never.
O2 p0(d) = least p>0 with T(d) < 8*left(p):
   left(v): v+1; turn(v): floor(9v/4)+1; right(v): 4608*factor(v)*v.
O3 cap(right u) < cap(left v) iff 4608*factor(u)*u <= v; cap(turn u) < cap(left v) iff 9u < 4v;
   cap(left p) < cap(turn v) iff 4p < 9v; cap(left p) < cap(right v) iff p < 4608 factor(v) v.
O4 A(2v) < 2^40 p0(turn v); A(v) < 2^40 p0 for every type.
O5 C(v) < 2^40 p0(right v) iff factor(v) >= 32769.
Negative control: with the wrong right-cap constant 8 (instead of 36864*factor) O2/O3 must fail.
"""
import sys


def left(u: int) -> int:
    return 7570 + 294912 * (2**65 * u - 7)


def right(u: int) -> int:
    return 7570 + 294912 * (2**65 * u - 3)


def turn(u: int) -> int:
    return 7570 + 294912 * (2**63 * (9 * u) - 7)


def factor(u: int) -> int:
    if u % 3 == 0:
        return 257
    for k, f in ((2048, 257), (1024, 513), (512, 1025), (256, 2049), (128, 4097), (64, 8193), (32, 16385), (16, 32769)):
        if u % k == 0:
            return f
    return 65537


def run(rc: int | None, n: int) -> list[str]:
    def capR(u: int) -> int:
        return (36864 * factor(u) if rc is None else rc) * right(u)

    bad: list[str] = []
    lefts = {left(q): q for q in range(1, 40 * n)}
    rights = {right(q) for q in range(1, 40 * n)}
    for v in range(1, n + 1):
        if left(v) in rights or turn(v) in rights:
            bad.append(f"O1 coincidence at {v}")
        if (turn(v) in lefts) != (9 * v % 4 == 0) or (turn(v) in lefts and 4 * lefts[turn(v)] != 9 * v):
            bad.append(f"O1 turn/left at {v}")
        # p0 by search from the formula's neighbourhood
        for name, T, guess in (("left", 8 * left(v), v + 1), ("turn", 8 * turn(v), 9 * v // 4 + 1),
                               ("right", capR(v), 4608 * factor(v) * v)):
            if not (8 * left(guess) > T and (guess == 1 or 8 * left(guess - 1) <= T)):
                bad.append(f"O2 {name}({v}) p0 != {guess}")
            if not 2**40 * v - 1 < 2**40 * guess:
                bad.append(f"O4 {name}({v})")
        if not 2**40 * 2 * v - 1 < 2**40 * (9 * v // 4 + 1):
            bad.append(f"O4 turn A(2v) at {v}")
        if (2**67 * v - 17 < 2**40 * 4608 * factor(v) * v) != (factor(v) >= 32769):
            bad.append(f"O5 at {v}")
    for v in range(1, n + 1):
        for u in range(1, n + 1):
            if (8 * turn(u) < 8 * left(v)) != (9 * u < 4 * v):
                bad.append(f"O3 turn<left {u},{v}")
            if (8 * left(u) < 8 * turn(v)) != (4 * u < 9 * v):
                bad.append(f"O3 left<turn {u},{v}")
    # right against left near the threshold
    for u in range(1, n + 1):
        th = 4608 * factor(u) * u
        for v in (th - 2, th - 1, th, th + 1, th + 2):
            if (capR(u) < 8 * left(v)) != (th <= v):
                bad.append(f"O3 right({u})<left({v})")
            if (8 * left(v) < capR(u)) != (v < th):
                bad.append(f"O3 left({v})<right({u})")
    return bad


n = int(sys.argv[1]) if len(sys.argv) > 1 else 400
b = run(None, n)
print("true constants: violations", len(b), b[:3])
b2 = run(8, n)
print("negative control (right cap 8*right): violations", len(b2), b2[:2])
