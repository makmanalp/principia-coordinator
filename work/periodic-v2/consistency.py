"""Mendeleev check: do mechanism signatures predict the cheap-tests matrix (work/matrix/matrix.json)?

Rule: an approach with mechanism set S 'sees' a control iff S meets the control's separator set, else 'blind'.
Only columns whose signature comes from PROVED steps are scored (open targets are 'owed', not predicted).
Signatures and separators are readings (TABLE.md sections 2, 3); the matrix states are data.
"""
from __future__ import annotations

import json
from pathlib import Path

SEP: dict[str, set[str]] = {  # control row -> mechanisms that separate 3x+1 from it
    "r1": {"i", "ii", "iii"}, "r2": {"ii"}, "r16": {"i", "iv"}, "r17": {"vi"}, "r18": {"i", "ii", "iii"},
    "r4": {"v"}, "r19": {"i", "v"}, "r13": {"i"}, "r5": {"vii"}, "r12": {"vi"}, "r14": {"vi"},
}
SIG: dict[str, set[str]] = {  # approach column -> mechanisms used in proved / landed steps
    "A": set(), "B": set(), "K": set(), "M": set(), "G": set(),
    "E": {"vii"}, "D": {"vii"}, "F": {"i", "v"}, "H": {"vi", "vii", "v"}, "J": {"vi", "vii"},
}
m = json.loads((Path(__file__).resolve().parents[1] / "matrix" / "matrix.json").read_text())
hit = miss = 0
misses = []
for c in m["cells"]:
    r, col, st = c["row"], c["col"], c["state"]
    if r not in SEP or col not in SIG or st in ("n.a.", "not run"):
        continue
    pred = "sees" if SIG[col] & SEP[r] else "blind"
    obs = "sees" if st in ("sees", "breaks") else "blind"
    if pred == obs:
        hit += 1
    else:
        miss += 1
        misses.append((r, col, st, pred, (c.get("comment") or "")[:110]))
print(json.dumps({"scored": hit + miss, "hits": hit, "misses": misses}, indent=1))
