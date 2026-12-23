"""Pandoro352: which local steps of part 29 survive with three levels, F in {1,2,4} (exhaustive, |E|<=30)."""
from itertools import product

pers_fail, zero_fail, gbig, cut_fail = set(), set(), set(), set()
for Fs in product((1, 2, 4), repeat=4):
    F0, F1, F2, F3 = Fs
    f = F0 - 2 * F1 + F2
    g = F0 - F1 - F2 + F3
    if abs(g) > 2 and abs(f) <= 2 and abs(F1 - 2 * F2 + F3) <= 2:
        gbig.add((Fs, g))
    for E in range(-30, 31):
        for b in (1, 2):
            r = 3 * E + f
            if r % 2**b:
                continue
            E1 = r // 2**b
            if E != 0 and (E1 == 0 or (E1 > 0) != (E > 0)):
                pers_fail.add((E, f, b, E1))
            if E1 == 0 and E != 0:
                zero_fail.add((E, f))
        # cut -2 with 4: forcing F_{-2}-2F_{-1}+2F_0
        r = 3 * E + (F0 - 2 * F1 + 2 * F2)
        if r % 4 == 0 and E > 0 and r // 4 < 0:
            cut_fail.add(("-2 ends a positive run", E, F0 - 2 * F1 + 2 * F2))
print("persistence failures (E,f,b,E'):", sorted(pers_fail))
print("max |E| among them:", max(abs(x[0]) for x in pers_fail))
print("zeros not pulling back to zeros (E,f):", sorted(zero_fail))
print("G-forcing |g|>2 although both f's have |f|<=2 (F window, g):", sorted(gbig)[:6], "count", len(gbig))
print("cut -2 can now end a positive run:", sorted(cut_fail)[:4])
