"""Control: every field of HLJointEscape.Remaining K L (and Survivor), restated for (qx+1)/2,
run on the 5x+1 itinerary of 7 and the 7x+1 itinerary of 3 (10^4 odd visits), exact integers.

Written from the Lean statements (HLJointEscape, HLBlockRestart, HLScopeLift, HLTwoDistances,
HLScopeSpacing, HLScopeMali, HLRestartMixed, HLHighEleven, HLForcedReset), not from anyone's code.
Notation: e_i = gap (2^{e_i} x_{i+1} = q x_i + 1), t_i = date e i = e_0+...+e_{i-1}.

Run: python3 -I remaining_control.py      (stdlib, ~1 min, < 200 MB)
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

N = 10_000


def orbit(q: int, x0: int, n: int) -> tuple[list[int], list[int]]:
    """Odd visits x_0..x_n and gaps e_0..e_{n-1} of (qx+1)/2^v."""
    xs, es = [x0], []
    x = x0
    for _ in range(n):
        y = q * x + 1
        v = (y & -y).bit_length() - 1
        es.append(v)
        x = y >> v
        xs.append(x)
    return xs, es


def dates(es: list[int]) -> list[int]:
    t = [0]
    for g in es:
        t.append(t[-1] + g)
    return t


def ord4(q: int, k: int) -> int:
    """Multiplicative order of 4 modulo q^k (k >= 1)."""
    m = q**k
    o, p = 1, 4 % m
    while p != 1:
        p = p * 4 % m
        o += 1
    return o


# ---------- prices / criticality: 2^{t_p} <= q^p for all p ----------
def criticality(q: int, t: list[int]) -> int | None:
    for p, tp in enumerate(t):
        if (1 << tp) > q**p:
            return p
    return None


# ---------- discount: 2^{t_p} * 4^{sum_{i<k} u_i} <= q^p, u_i = M_i*floor((e_{p+i}-1)/(2 M_i)) ----------
def discount_first_fail(
    q: int, es: list[int], t: list[int], moduli: list[int]
) -> tuple[int | None, dict]:
    """moduli[i] = M_i, the divisibility imposed on u_i. Strongest k = all available i (u_i >= 0)."""
    worst = None
    for p in range(len(es)):
        s = 0
        for i, mi in enumerate(moduli):
            if p + i >= len(es):
                break
            s += mi * ((es[p + i] - 1) // (2 * mi))
        lhs_bits = t[p] + 2 * s
        if s and (1 << lhs_bits) > q**p:
            return p, {"p": p, "t_p": t[p], "sum_u": s, "gaps": es[p : p + 3]}
        if s and worst is None:
            worst = {"p": p, "sum_u": s}
    return None, {"first_nonzero_u": worst}


# ---------- gap-pattern fields: indices j that break the pattern for every tail starting <= j ----------
def breakers(es: list[int], pred) -> list[int]:
    return [j for j in range(len(es) - 1) if pred(es, j)]


def coverage(bk: list[int], n: int) -> dict:
    """The tail field (for all i, not Pattern(drop e i)) is certified on the prefix for every i <= last breaker."""
    if not bk:
        return {"breakers": 0}
    gaps = [b - a for a, b in zip([0] + bk, bk)]
    return {
        "breakers": len(bk),
        "first": bk[0],
        "last": bk[-1],
        "max_spacing": max(gaps),
        "certified_i_upto": bk[-1],
    }


def packet_cov(es: list[int]) -> dict:
    """Packet(drop e i): e_{i+2n}+e_{i+2n+1}=3 for all n. Certified for i if some n breaks it in the prefix."""
    n = len(es)
    last_bad = [None, None]  # last breaking pair start, by parity
    for j in range(n - 1):
        if es[j] + es[j + 1] != 3:
            last_bad[j % 2] = j
    return {
        "last_breaker_even": last_bad[0],
        "last_breaker_odd": last_bad[1],
        "e0+e1": es[0] + es[1],
    }


SHORT_LAST, EXIT_LAST = {3, 9}, {3, 4, 5, 6, 9}
ONLY_AS_E = lambda g: (
    g == 8 or g == 10 or g >= 12
)  # gaps that occur in no short/exit/loop word


def eleven_breaker(es: list[int], j: int) -> bool:
    """A gap that can only be a block's free end E (>= 2), but whose neighbours are impossible there:
    E is preceded by the last letter of a short or exit word and followed by the first letter 1 of the next block."""
    if j == 0 or not ONLY_AS_E(es[j]):
        return False
    return es[j - 1] not in (SHORT_LAST | EXIT_LAST) or es[j + 1] != 1


# ---------- path: Path f w s D a b 0 C (HLForcedReset.Path), restated with q ----------
def path_search(
    q: int, x0: int, es: list[int], a: int, b: int, C: int, steps: int
) -> int | None:
    """Finite-state search: states (s_i, D_i), |D|<=C, 0<=s<=C.
    2^{f_i} D_{i+1} = q D_i + b 2^{s_i} - a ; s_{i+1} = s_i + w_i - f_i with w_i >= 1.
    Start: b 2^{s_0} z = a x0 + D_0 for some natural z. Returns the step at which no state survives,
    or None if states survive all `steps`."""
    states = set()
    for s in range(C + 1):
        for D in range(-C, C + 1):
            num = a * x0 + D
            if num >= 0 and num % (b << s) == 0:
                states.add((s, D))
    for i in range(steps):
        if not states:
            return i
        f = es[i]
        nxt = set()
        for s, D in states:
            r = q * D + (b << s) - a
            if r % (1 << f):
                continue
            D1 = r >> f
            if abs(D1) > C:
                continue
            for s1 in range(max(0, s - f + 1), C + 1):
                nxt.add((s1, D1))
        states = nxt
    return None if states else steps


def path_field(
    q: int, x0: int, es: list[int], amax: int = 15, C: int = 20, steps: int = 2000
) -> dict:
    surv_bad, deaths = [], []
    for a in range(1, amax + 1, 2):
        for b in range(1, amax + 1, 2):
            d = path_search(q, x0, es, a, b, C, steps)
            if d is None:
                if (a - b) % 4:
                    surv_bad.append((a, b))
            else:
                deaths.append(d)
    return {
        "a,b odd <=": amax,
        "C": C,
        "steps": steps,
        "surviving_pairs_a_not_b_mod4": surv_bad,
        "max_death_step": max(deaths) if deaths else None,
    }


def main() -> None:
    out: dict = {}
    for q, x0 in ((5, 7), (7, 3)):
        xs, es = orbit(q, x0, N)
        t = dates(es)
        r: dict = {
            "q": q,
            "x0": x0,
            "bits_at_N": xs[-1].bit_length(),
            "max_gap": max(es),
            "record_gaps": sorted({max(es[:k]) for k in (10, 100, 1000, 10000)}),
        }
        # limit score K_q(x0) = x0 * prod (1 + 1/(q x_i)), partial product (floats, logs)
        lk = math.log(x0) + sum(math.log1p(1 / (q * x)) for x in xs[:2000])
        r["K_partial"] = math.exp(lk)
        r["prices_first_fail(2^t_p<=q^p)"] = criticality(q, t)
        # small starts below K: their fate (must not meet the orbit)
        small = {}
        orb_set = set(xs[:200])
        for m in range(1, int(r["K_partial"]) + 1):
            if m == x0 or m % 2 == 0:
                continue
            seen, y = [], m
            while y not in seen and y < 10**6:
                seen.append(y)
                z = q * y + 1
                y = z >> ((z & -z).bit_length() - 1)
            small[m] = {"cycle_entry": y, "meets_orbit": bool(orb_set & set(seen))}
        r["small_odd_starts"] = small
        faithful = [ord4(q, i + 1) for i in range(4)]
        naive = [3**i for i in range(4)]
        r["discount_moduli_faithful"] = faithful
        r["discount_faithful"] = discount_first_fail(q, es, t, faithful)
        r["discount_naive_3^i"] = discount_first_fail(q, es, t, naive)
        r["highLow"] = coverage(
            breakers(es, lambda e, j: e[j] >= 3 or e[j] + e[j + 1] <= 2), N
        )
        r["distances/spacing/isolated (alphabet {1,2})"] = coverage(
            breakers(es, lambda e, j: e[j] >= 3), N
        )
        r["packet"] = packet_cov(es)
        r["mixed (alphabet {1,5})"] = coverage(
            breakers(es, lambda e, j: e[j] not in (1, 5)), N
        )
        r["eleven (E-only gap with bad neighbours)"] = coverage(
            breakers(es, eleven_breaker), N
        )
        r["path"] = path_field(q, x0, es)
        out[f"{q}x+1 from {x0}"] = r
    # ---- negative controls ----
    ctl: dict = {}
    # (1) path search must find a ratio a != b mod 4 on a bounded 5x+1 orbit (cycle 13-33-83), where the
    #     field is not asserted (premise: not Bounded f): shows the search can find paths.
    cyc = [1, 1, 5] * 700
    ctl["path_on_5x+1_cycle_13"] = {
        f"{a},{b}": path_search(5, 13, cyc, a, b, 20, 2000)
        for a, b in ((3, 1), (1, 3), (5, 3))
    }
    # (2) discount naive vs faithful on q=3 itself, on a supercritical-free check: q=3 data does not exist
    #     (no escaping orbit known); instead mutate: drop the rotation constraint entirely (M_i = 1).
    for q, x0 in ((5, 7), (7, 3)):
        xs, es = orbit(q, x0, N)
        ctl[f"discount_M=1_{q}"] = discount_first_fail(q, es, dates(es), [1, 1, 1, 1])
    # (3) criticality mutant: 2^{t_p+1} <= q^p must fail early
    for q, x0 in ((5, 7), (7, 3)):
        xs, es = orbit(q, x0, N)
        t = dates(es)
        ctl[f"criticality_plus1_{q}"] = next(
            (p for p in range(1, N) if (1 << (t[p] + 1)) > q**p), None
        )
    out["controls"] = ctl
    Path(__file__).with_name("out").mkdir(exist_ok=True)
    Path(__file__).with_name("out").joinpath("remaining_control.json").write_text(
        json.dumps(out, indent=1, default=str)
    )
    json.dump(out, sys.stdout, indent=1, default=str)


if __name__ == "__main__":
    main()
