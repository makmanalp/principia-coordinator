"""Grade-parity check of the supersolution in @erichou's fe5c0b6de3cf section 5 (CONTROLS row 54)."""
from fractions import Fraction as F

U = [F(17, 16), F(-1, 4), F(13, 12), F(-5), F(7, 4), F(-1, 4), F(13, 12), F(-5)]
for parity in (1, 0):
    slack = []
    for c in range(0, 16, 2):
        for h in range(1, 13):
            if h % 2 != parity:
                continue
            a = (c // 2) % 8
            b = ((3 * c - 3**h + 1) // 2) % 8
            slack.append((U[c % 8] - (1 + (3 * U[a] + U[b]) / 4), c, h))
    bad = sum(1 for s in slack if s[0] < 0)
    print("odd h" if parity else "even h", "min slack", min(slack), "violations", bad, "of", len(slack))
