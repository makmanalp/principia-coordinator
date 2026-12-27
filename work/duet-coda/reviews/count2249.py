"""Coda: replay of the n-a224932688 §3 / 53285633 letter count (stdlib, exact integers).
Counts (c1,c2,c4) of letter strings ending in F; b=1: (x,x+y,x+y+z); b=2: (x+y,x+y+z,x+y+z). Clocks from slope 3647/2301, phase l/2301."""
import math
def final_sum(letters, l, p=3647, q=2301):
    x, y, z = 1, 1, 1
    for i in range(letters - 1):
        b = ((i + 1) * p + l) // q - (i * p + l) // q
        if b == 1: x, y, z = x, x + y, x + y + z
        elif b == 2: x, y, z = x + y, x + y + z, x + y + z
        else: raise ValueError(b)
    return x + y + z
for letters, num, den in ((2048, 177 * 2048, 250), (2249, 15917, 10)):
    best = max(range(2301), key=lambda l: final_sum(letters, l))
    A = final_sum(letters, best)
    ok = A ** den < 3 ** num
    rate = math.log(A, 3) / letters
    print(f"{letters} letters: max at l={best}/2301, log3 A = {math.log(A,3):.3f}, rate {rate:.6f}, A^{den} < 3^{num}: {ok}")
