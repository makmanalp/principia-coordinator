#!/usr/bin/env python3
"""Filter result cards (stdlib). Examples:
  query.py --quantifier lower_bound_count --min-const 0.5
  query.py --quantifier lower_bound_count --role exponent --min-const 0.5
  query.py --basis verified_statement --links
  query.py --map generalized --world-blind yes --links
  query.py --text cycle --kind theorem --paper W2117023484
"""
import argparse, json, os, re
H = os.path.dirname(os.path.abspath(__file__))
def num(x):
    try: return float(x)
    except Exception: return None
def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--quantifier"); ap.add_argument("--map"); ap.add_argument("--kind")
    ap.add_argument("--world-blind", dest="wb"); ap.add_argument("--paper"); ap.add_argument("--refereed", choices=["y", "n"])
    ap.add_argument("--min-const", type=float, help="keep cards with a numeric constant >= this")
    ap.add_argument("--max-const", type=float)
    ap.add_argument("--role", help="restrict --min/--max-const to constants with this role (exponent, density, threshold, bound, rate, count, other)")
    ap.add_argument("--basis", help="keep cards with a project link of this basis (verified_statement, note_cites, search_hit)")
    ap.add_argument("--statement-source", dest="ss"); ap.add_argument("--ocr", help="ocr_quality")
    ap.add_argument("--links", action="store_true", help="only cards with project links")
    ap.add_argument("--link-target", help="cards linked to this note id / Lean name")
    ap.add_argument("--object", help="regex on objects"); ap.add_argument("--text", help="regex on claim+objects+rosetta")
    ap.add_argument("--conditional", action="store_true"); ap.add_argument("--min-conf", type=float, default=0)
    ap.add_argument("--file", default=os.path.join(H, "cards.jsonl")); ap.add_argument("--json", action="store_true")
    a = ap.parse_args(); n = 0
    for l in open(a.file):
        c = json.loads(l)
        if a.quantifier and c["quantifier"] != a.quantifier: continue
        if a.map and c["map"] != a.map: continue
        if a.kind and c["kind"] != a.kind: continue
        if a.wb and c["world_blind"] != a.wb: continue
        if a.paper and c["paper_key"] != a.paper: continue
        if a.refereed and c["refereed"] != (a.refereed == "y"): continue
        if a.links and not c["project_links"]: continue
        if a.link_target and not any(x["target"] == a.link_target for x in c["project_links"]): continue
        if a.basis and not any(x["basis"] == a.basis for x in c["project_links"]): continue
        if a.ss and c["statement_source"] != a.ss: continue
        if a.ocr and c["ocr_quality"] != a.ocr: continue
        if a.conditional and not c["conditional_on"]: continue
        if c["confidence"] < a.min_conf: continue
        if a.object and not any(re.search(a.object, o, re.I) for o in c["objects"]): continue
        if a.text and not re.search(a.text, " ".join([c["claim"]] + c["objects"] + c["rosetta_terms"]), re.I): continue
        if a.min_const is not None or a.max_const is not None or a.role:
            vals = [num(k["value"]) for k in c["constants"] if not a.role or k["role"] == a.role]; vals = [v for v in vals if v is not None]
            if not vals: continue
            if a.min_const is not None and max(vals) < a.min_const: continue
            if a.max_const is not None and min(vals) > a.max_const: continue
        n += 1
        if a.json: print(json.dumps(c, ensure_ascii=False)); continue
        ks = "; ".join(f"{k['name']}={k['value']}({k['role']})" for k in c["constants"])
        lk = ",".join(f"{x['relation']}:{x['target']}[{x['basis']}]" for x in c["project_links"])
        print(f"{c['paper_key']} {c['result_id']} [{c['kind']}/{c['map']}/{c['quantifier']}/wb={c['world_blind']}] {c['claim']}" + (f"\n    consts: {ks}" if ks else "") + (f"\n    links: {lk}" if lk else ""))
    print(f"-- {n} card(s)")
main()
