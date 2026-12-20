"""Packing-style test (Dingus151): among depth-k columns f(2^k n + r) with pairwise distinct normal forms,
find the closest pair on the window n < 2^J, then run the survivors test (n-15ddb06585) on that pair.
Worlds: 3x-1 and 3x+5 with f = [reaches 1]; 3x+1 with the wrong-target label f = [visits 5].
Usage: python3 -I packtest.py   (stdlib; imports our own work/d149-pair-transfer/pairchain.py)"""
import math
import sys

sys.path.insert(0, __file__.rsplit("/", 2)[0] + "/d149-pair-transfer")
from pairchain import column_form, rel_of, surv_rel  # noqa: E402

J = 11


def labels(d: int, lim: int, visits5: bool) -> bytearray:
    lab = bytearray(lim)
    for x in range(1, lim):
        if visits5 and x <= 5:
            lab[x] = 1 if x in (3, 5) else 0
            continue
        y, steps, seen = x, 0, None
        while True:
            y = y // 2 if y % 2 == 0 else (3 * y + d) // 2
            steps += 1
            if y <= x:
                break
            if steps > 2000:
                seen = seen if seen is not None else set()
                if y in seen:
                    break
                seen.add(y)
        if y > x:
            lab[x] = 1 if 1 in seen else 0
        else:
            lab[x] = (1 if x == 1 else 0) if y == x else lab[y]
    return lab


print("| world, label | k | columns | distinct forms N_k | distinct columns on window | min disagreement share (closest pair) | (2/log2 N_k)^2 | survivors s_J | disagreement / survivors |")
print("|---|---|---|---|---|---|---|---|---|")
for d, v5, name in ((-1, False, "3x-1, reaches 1"), (5, False, "3x+5, reaches 1"), (1, True, "3x+1, visits 5")):
    for k in (4, 6, 8):
        lab = labels(d, 2 ** (k + J), v5)
        forms: dict = {}
        for r in range(2**k):
            forms.setdefault(column_form(k, r, d), r)
        reps = sorted(forms.values())
        vec = {r: int.from_bytes(bytes(lab[2**k * n + r] for n in range(2**J)), "big") for r in reps}
        best = min(((vec[a] ^ vec[b]).bit_count(), a, b) for i, a in enumerate(reps) for b in reps[i + 1 :])
        cnt, a, b = best
        sr = surv_rel(rel_of(column_form(k, a, d), column_form(k, b, d)), J, d)[0][J]
        nk = len(reps)
        print(f"| {name} | {k} | {2**k} | {nk} | {len(set(vec.values()))} | {cnt / 2**J:.4f} ({a},{b}) | {(2 / math.log2(nk)) ** 2:.3f} | {sr / 2**J:.4f} | {cnt / sr if sr else float('nan'):.3f} |")
