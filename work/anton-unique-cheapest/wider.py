"""'Wider version' of n-936ef52c93: adjacent twos allowed if the least supersolution G (G_r -> 1+, G_i = (1+2^e_i G_{i+1})/3)
stays < 7 at every gap 2.  Test all words over {1,2} containing 22, lengths 1..R.  Computed, stdlib."""
from __future__ import annotations
import os, random, sys
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from uc import check_word  # noqa: E402
from run_tests import gen  # noqa: E402

def wider_ok(w):
    G = Fraction(1)
    for e in reversed(w):
        G = (1 + 2**e * G) / 3
        if e == 2 and G >= 7:
            return False
    return True

R = int(sys.argv[1])
rng = random.Random(9)
for r in range(2, R + 1):
    nw = nwr = riv_w = riv_nw = 0
    for w in gen(r, (1, 2), lambda a, b: True):
        if not any(a == b == 2 for a, b in zip(w, w[1:])):
            continue
        ok = wider_ok(w)
        c = check_word(w, rng)
        bad = bool(c["rivals"])
        if ok:
            nw += 1; riv_w += bad
            if bad:
                print("WIDER COUNTEREXAMPLE", w, c["rivals"][:2])
        else:
            nwr += 1; riv_nw += bad
    print(f"r={r}: 22-words meeting wider condition {nw} (rivals {riv_w}); failing it {nwr} (rivals {riv_nw})", flush=True)
