#!/usr/bin/env python3
"""Stdlib validator for cards.jsonl against schema.json (subset: type, enum, required, additionalProperties, items, min/max)."""
import json, sys, os
H = os.path.dirname(os.path.abspath(__file__))
TY = {"string": str, "number": (int, float), "boolean": bool, "array": list, "object": dict, "null": type(None)}
def ok_type(v, t):
    ts = t if isinstance(t, list) else [t]
    for x in ts:
        if x == "number" and isinstance(v, bool): continue
        if isinstance(v, TY[x]): return True
    return False
def check(v, s, path, errs):
    if "enum" in s and v not in s["enum"]: errs.append(f"{path}: {v!r} not in enum {s['enum']}"); return
    if "type" in s and not ok_type(v, s["type"]): errs.append(f"{path}: wrong type {type(v).__name__}"); return
    if isinstance(v, dict):
        for r in s.get("required", []):
            if r not in v: errs.append(f"{path}: missing {r}")
        props = s.get("properties", {})
        if s.get("additionalProperties") is False:
            for k in v:
                if k not in props: errs.append(f"{path}: unknown field {k}")
        for k, sub in props.items():
            if k in v: check(v[k], sub, f"{path}.{k}", errs)
    if isinstance(v, list) and "items" in s:
        for i, x in enumerate(v): check(x, s["items"], f"{path}[{i}]", errs)
    if isinstance(v, (int, float)) and not isinstance(v, bool):
        if "minimum" in s and v < s["minimum"]: errs.append(f"{path}: below minimum")
        if "maximum" in s and v > s["maximum"]: errs.append(f"{path}: above maximum")
def main():
    schema = json.load(open(os.path.join(H, "schema.json")))
    f = sys.argv[1] if len(sys.argv) > 1 else os.path.join(H, "cards.jsonl")
    bad = n = 0; seen = set()
    for i, l in enumerate(open(f), 1):
        if not l.strip(): continue
        n += 1
        try: c = json.loads(l)
        except Exception as e: print(f"line {i}: bad json {e}"); bad += 1; continue
        errs = []; check(c, schema, "card", errs)
        k = (c.get("paper_key"), c.get("result_id"))
        if k in seen: errs.append("duplicate (paper_key,result_id)")
        seen.add(k)
        if len(c.get("claim", "").split(". ")) > 2: errs.append("claim looks like >1 sentence")
        if errs: bad += 1; print(f"line {i} {k}:", *errs, sep="\n  ")
    print(f"{n} cards, {bad} invalid"); sys.exit(1 if bad else 0)
main()
