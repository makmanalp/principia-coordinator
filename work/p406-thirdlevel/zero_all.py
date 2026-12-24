"""Does the parity zero test need regularity? Letters F in a set, Y = F*x with x odd in [1, 199]:
E = Y0 - 2Y1 + Y2 = 0 and C = F0 - 2F1 + F2 with 2^b | C, C > 0 (b in {1,2}) => E_T = C/2^b > 0. Exhaustive."""

from itertools import product
import sys


def scan(letters: tuple[int, ...], triples=None, bs=(1, 2)) -> list:
    out = []
    for f in triples or product(letters, repeat=3):
        C = f[0] - 2 * f[1] + f[2]
        if C <= 0 or not any(C % (1 << b) == 0 for b in bs):
            continue
        for x0, x2 in product(range(1, 200, 2), repeat=2):
            s = f[0] * x0 + f[2] * x2
            if s % (2 * f[1]) == 0 and (s // (2 * f[1])) % 2 == 1:
                out.append((f, (x0, s // (2 * f[1]), x2), C))
                break
    return out


print("non-wrap exceptional, letters {1,2,4}:", scan((1, 2, 4)))
wraps = [(p, q, 8) for p in (2, 4) for q in (2, 4)] + [(q, 8, r) for q in (2, 4) for r in (2, 4, 8)]
print("wrap triples (b = 2):", scan((), wraps, bs=(2,)))
