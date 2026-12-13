"""Item 2: the family E exactly, congruence form vs definition (Pandoro49)."""
import sys; sys.path.insert(0,'.')
from core import v2
from pointwise import inE
def inE_cong(x):
    """Congruence description: x=4^b v (b>=1, v odd): always; x=2^(2b+1) v (b>=1): exists r>=1 with
    3^(b+1) v + 1 = (-2)^r mod 2^(r+2), except (b=1, r=1) which is exactly x = 40 mod 64."""
    j = v2(x)
    if j < 2: return False
    if j % 2 == 0: return True
    b = (j-1)//2; v = x >> j; z = 3**(b+1)*v + 1
    for r in range(1, 200):
        if (z - (-2)**r) % (1 << (r+2)) == 0:
            return not (b == 1 and r == 1)
    return False
for x in range(1, 400000): assert inE(x) == inE_cong(x), x
# b=1,r=1 class equals 40 mod 64
assert all(((x % 64 == 40) == (v2(x) == 3 and ((9*(x >> 3)+1) - (-2)) % 8 == 0)) for x in range(8, 200000, 8))
E30 = [x for x in range(1, 2000) if inE(x)][:30]
print('first 30 of E:', E30)
print('v2 layers of first 30:', [v2(x) for x in E30])
# first members of the odd-valuation layers
for j in (3, 5, 7):
    print('v2 =', j, ':', [x for x in range(1, 10**6) if v2(x) == j and inE(x)][:8])
