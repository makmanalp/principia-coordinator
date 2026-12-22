"""5x+1 control: center f1=-1/3 (fixed point of (5z+1)/2); single gap-2 letter block A^a B.
Does any slope p=m/2^e<1 give a replacement (orbit of the special point reaching -1/3)?"""
from fractions import Fraction as Fr

c = Fr(-1, 3)
def T5(z: Fr) -> Fr:
    return (5 * z + 1) / 2 if z.numerator % 2 else z / 2
def inv5(word: str, z: Fr) -> Fr:
    for ch in reversed(word):
        z = (2 * z - 1) / 5 if ch == "1" else 2 * z
    return z
hits = tested = 0
for a in range(0, 14):
    w = "1" * a + "10"
    xs = inv5(w, c)
    for e in range(1, 9):
        for m in range(2 ** (e - 1) + 1, 2**e, 2):
            p = Fr(m, 2**e)
            u = p * (xs - c) + c
            if u.denominator % 2 == 0:
                continue
            tested += 1
            z = u
            for _ in range(3000):
                if z == c:
                    hits += 1
                    break
                if z > c:
                    break
                z = T5(z)
print("5x+1, center -1/3, single gap-2 letter: tested", tested, "replacements with p<1:", hits)
