"""Check: products of E, G, D, Gt, Dt (Sturmian) with equal incidence matrix send every
test word to conjugate words; negative control: two non-Sturmian morphisms with equal matrix
that do not. Stdlib only."""

from itertools import product

from red_gen import canon

MORPH = {
    "E": ("1", "0"),
    "G": ("0", "01"),
    "Gt": ("0", "10"),
    "D": ("01", "1"),
    "Dt": ("10", "1"),
}


def compose(f: tuple[str, str], g: tuple[str, str]) -> tuple[str, str]:
    """(f o g)(x) = f(g(x))."""
    return tuple("".join(f[int(c)] for c in g[x]) for x in range(2))  # type: ignore[return-value]


def matrix(f: tuple[str, str]) -> tuple[int, int, int, int]:
    return (f[0].count("0"), f[1].count("0"), f[0].count("1"), f[1].count("1"))


def img(f: tuple[str, str], w: str) -> str:
    return "".join(f[int(c)] for c in w)


tests = ["".join(t) for L in range(1, 8) for t in product("01", repeat=L)]
classes: dict[tuple[int, int, int, int], list[tuple[str, str]]] = {}
for L in range(0, 7):
    for word in product(MORPH, repeat=L):
        f = ("0", "1")
        for name in word:
            f = compose(f, MORPH[name])
        classes.setdefault(matrix(f), []).append(f)
bad = 0
pairs = 0
for M, fs in classes.items():
    f0 = fs[0]
    for f in set(fs):
        pairs += 1
        for w in tests:
            if canon(img(f, w)) != canon(img(f0, w)):
                bad += 1
print("matrices", len(classes), "morphisms compared", pairs, "failures", bad)
f, g = ("0", "0011"), ("0", "0101")
print("control (non-Sturmian, same matrix):", matrix(f) == matrix(g), canon(img(f, "01")), canon(img(g, "01")))
