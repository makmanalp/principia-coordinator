#!/usr/bin/env python3
"""Pandoro307: one summary line per ctab.py JSON line (with 1-s.e. on the C_k / all ratio of bad-v shares)."""

from __future__ import annotations

import json
import math
import sys

for path in sys.argv[1:]:
    for line in open(path):
        r = json.loads(line)
        A, C = r["cnt"]["all"], r["cnt"]["C"]
        ba, bc = r["blk_rows_m_F"]["all"], r["blk_rows_m_F"]["C"]
        bb = r["blk_bad_m_F"]["all"]
        pa = A[3] / A[5] if A[5] else 0.0
        pc = C[3] / C[5] if C[5] else 0.0
        ratio = pc / pa if pa else float("nan")
        se = ratio * math.sqrt(1 / C[3] + 1 / A[3]) if C[3] and A[3] else float("nan")
        print(f"c={r['c']:5d} {r.get('pair', 'shape'):9s} k={r['k']} U={r['U']} rows={A[0]} |C|/rows={C[0] / A[0]:.4f} "
              f"balmerge={A[1] / A[0]:.4f} bad_v={A[3]}/{A[5]} ({pa:.2e}) inC={C[3]}/{C[5]} ratio={ratio:.3f}+-{se:.3f} "
              f"viol={A[4]}/{C[4]} F/blk={ba[2] / ba[1] if ba[1] else 0:.1f} badF/blk={bb[1] / bb[0] if bb[0] else 0:.1f} "
              f"sumF/row all={ba[2] / max(A[5], 1):.3f} C={bc[2] / max(C[5], 1):.3f}")
