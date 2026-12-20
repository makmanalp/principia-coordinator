"""Integer replay of the second-ray descent identity (plain Syracuse, exact integers).
For a trunk 1^k u (u = gap(H) then continuation) and a second ray w (from greedy) reaching the trunk point P_t from -1
with |w| = t + g, take the least odd Z whose first k+t Syracuse exponents are 1^k u[:t], set Y = (Z+1)/2^g - 1, and
check by forward Syracuse that Y has exponents 1^(k-g) w and T^(k+t)(Y) = T^(k+t)(Z).
python3 -I descent.py H1min H1max "k2 H2 k3" k      (3x+1)"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from greedy import trunk_word
from gains import merge_points


def syr_word(x, n):
    out = []
    for _ in range(n):
        t = 3 * x + 1
        e = (t & -t).bit_length() - 1
        out.append(e)
        x = t >> e
    return out, x


def least_realizer(word):
    E = sum(word)
    M = 2 ** (E + 1)
    a = 1
    for e in reversed(word):
        a = (2 ** e * a - 1) * pow(3, -1, M) % M
    z = a if a > 0 else a + M
    w, _ = syr_word(z, len(word))
    assert w == word
    return z


a, b = int(sys.argv[1]), int(sys.argv[2])
cont = [int(v) for v in sys.argv[3].split()]
k = int(sys.argv[4])
checked = 0
for H1 in range(a, b + 1):
    spec = [(H1, cont[0])] + ([(cont[1], cont[2])] if len(cont) > 2 else [])
    mp, _ = merge_points(spec)
    if not mp:
        continue
    t, g, _, w = max(mp, key=lambda m: m[1])
    u = trunk_word(spec, 3)[:t]
    assert k >= g
    Z = least_realizer([1] * k + u)
    Y = (Z + 1) // 2 ** g - 1
    wz, Tz = syr_word(Z, k + t)
    wy, Ty = syr_word(Y, k + t)
    ok = (wy == [1] * (k - g) + w) and Ty == Tz and Y % 2 == 1 and 0 < Y < Z
    checked += 1
    print(f"H1={H1} gain g={g} merge t={t}: Z={Z} ({Z.bit_length()} bits), Y=(Z+1)/2^g-1, "
          f"same {k + t}-step image: {Ty == Tz}, Y word = 1^(k-g) w: {wy == [1] * (k - g) + w}, OK={ok}")
    assert ok
print("checked", checked)
