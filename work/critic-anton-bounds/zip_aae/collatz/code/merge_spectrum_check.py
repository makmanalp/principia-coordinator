"""Independent deadline replay. No reuse of paths, stopping times, or parent cache."""
from fractions import Fraction
from pathlib import Path
import json


def success(v, steps):
    # The low bit selects the correction before a simultaneous halving.
    for _ in range(steps):
        if v == 1:
            return True
        v = (v + (2*v+1)*(v&1)) >> 1
    return v == 1


def audit(row):
    j = row["j"]
    n = 2**j
    step = 2**(j//2)
    m = n//step
    losses = pairs = late_reached = 0
    for a in range(1,step+1):
        zeroes = ones = 0
        for b in range(n+a,2*n+1,step):
            hit_even = success(2*b,5*j+1)
            miss_odd = not success(2*b-1,5*j+1)
            if hit_even and miss_odd:
                ones += 1
                if success(2*b-1, 1024):
                    late_reached += 1
            else:
                zeroes += 1
        pairs += ones*zeroes
        losses += ones
    assert (losses,pairs)==(row["losses"],row["pairs"])
    assert Fraction(pairs,n*m)==Fraction(row["variance"])
    return dict(j=j,losses=losses,pairs=pairs,odd_child_hits_by_1024=late_reached)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    file = Path(__file__).resolve().parents[1]/"results/theta-geometry/merge-spectrum.json"
    print(json.dumps([audit(row) for row in json.loads(file.read_text("utf8"))["deadline"]],indent=2))
