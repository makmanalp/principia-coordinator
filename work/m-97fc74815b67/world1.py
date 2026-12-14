#!/usr/bin/env python3
"""World 1 (3x+1): the two owner/terminal rows 494 and 4778 of n-867a6c1a96, n = 0..N.
For each terminal b: slice test (b % 2359296 == 82), h = (b-82)/288, t = h/2^13, v_2(h),
and whether both arms b and 9b-1 reach 1 under the shortcut map (then Q P b holds for every
shortcut-invariant P, so Active U b is false for every price U and Source(h) is false).
Exact integers, stdlib only."""
import sys, json
ROWS = {494: (329662941364306, 1711891286065152), 4778: (577913705201746, 1444408272617472)}
OWN = {494: (113053134898, 587068342272), 4778: (2818661570866, 7044820107264)}
CHART = (104988754, 286654464)          # 504 chart, modulus 2^17*3^7
def steps_to_one(n, cap=100000):
    k = 0
    while n != 1:
        n = n // 2 if n % 2 == 0 else (3 * n + 1) // 2
        k += 1
        if k > cap: return None
    return k
def v2(x):
    k = 0
    while x % 2 == 0: x //= 2; k += 1
    return k
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200
out = {}
for row, (b0, b1) in ROWS.items():
    stats = dict(n_tested=0, on_slice=0, v2h={}, both_arms_reach_one=0, in_chart=0, max_steps=0,
                 residues_mod_3_14=set(), valid=0)
    first = []
    for n in range(N + 1):
        b = b0 + b1 * n
        stats['n_tested'] += 1
        assert b % 288 == 82
        h = (b - 82) // 288
        stats['on_slice'] += (b % 2359296 == 82)
        stats['valid'] += (b % 9 == 1)
        stats['v2h'][v2(h)] = stats['v2h'].get(v2(h), 0) + 1
        stats['in_chart'] += (b % CHART[1] == CHART[0])
        s1, s2 = steps_to_one(b), steps_to_one(9 * b - 1)
        ok = s1 is not None and s2 is not None
        stats['both_arms_reach_one'] += ok
        if ok: stats['max_steps'] = max(stats['max_steps'], s1, s2)
        stats['residues_mod_3_14'].add(n % 3**14)
        if n < 3: first.append(dict(n=n, b=b, h=h, t=h // 8192, v2h=v2(h), steps_b=s1, steps_9b_1=s2))
    stats['residues_mod_3_14'] = len(stats['residues_mod_3_14'])
    stats['first'] = first
    stats['b_max'] = b0 + b1 * N
    stats['terminal_mod_286654464'] = b0 % 286654464
    out[row] = stats
print(json.dumps(out, indent=1))
json.dump(out, open('out_world1.json', 'w'), indent=1)
