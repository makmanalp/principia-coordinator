"""cards: result cards (paraphrased, schema work/result-cards/schema.json) over the prior-art corpus.

usage: principia lit cards [filters] [--json]      (same filters as work/result-cards/query.py)
  --quantifier Q --map M --kind K --world-blind yes|no|unknown --paper KEY --refereed y|n
  --min-const X --max-const X [--role ROLE] --basis B --statement-source S --ocr Q
  --links --link-target ID --object RE --text RE --conditional --min-conf C --file F
  --coverage direct|partial|corrected|refuted|open|any|none   (optional per-card coverage vs our Lean/notes)

cards.jsonl is read from work/result-cards/ (the main checkout's when this is a worktree without one;
$PRINCIPIA_CARDS overrides). Cards are indexed by paper_key, which equals the corpus record key; `lit corpus` and
`prior` print a compact `card:` line per card of a hit (max 3, then '+N more').
"""
import argparse
import json
import re
import sys
from pathlib import Path

from principia import flags, paths

_CACHE = {}
SHOW = 3
COVERAGE = ("direct", "partial", "corrected", "refuted", "open")  # labels from allpapers-lean (docs/SOURCES.md)


def cards_path():
    e = flags.get("PRINCIPIA_CARDS")
    if e:
        return Path(e)
    own = paths.ROOT / "work" / "result-cards" / "cards.jsonl"
    if not own.is_file():
        from principia import corpus
        m = corpus.main_root()
        if m and (m / "work" / "result-cards" / "cards.jsonl").is_file():
            return m / "work" / "result-cards" / "cards.jsonl"
    return own


def load(path=None):
    """All cards as a list (cached by mtime); [] when the file is absent."""
    p = Path(path) if path else cards_path()
    if not p.is_file():
        return []
    key = (str(p), p.stat().st_mtime_ns)
    if key not in _CACHE:
        _CACHE.clear()
        _CACHE[key] = [json.loads(l) for l in p.read_text().splitlines() if l.strip()]
    return _CACHE[key]


def by_paper(path=None):
    out = {}
    for c in load(path):
        out.setdefault(c["paper_key"], []).append(c)
    return out


def for_paper(key):
    return by_paper().get(key, []) if key else []


def unmatched(keys, path=None):
    """Card paper_keys that are not in `keys` (corpus keys)."""
    ks = set(keys)
    return sorted(k for k in by_paper(path) if k not in ks)


def _num(x):
    try:
        return float(x)
    except (TypeError, ValueError):
        return None


def _key_const(c):
    ks = c.get("constants") or []
    if not ks:
        return ""
    k = next((k for k in ks if _num(k.get("value")) is not None), ks[0])
    return f"{k.get('name')}={k.get('value')} ({k.get('role')})"


def card_line(c):
    """One compact `card:` line."""
    parts = [f"{c.get('result_id')} {c.get('quantifier')}/{c.get('map')}"]
    kc = _key_const(c)
    if kc:
        parts.append(kc)
    lk = ",".join(f"{x['relation']}:{x['target']}[{x['basis']}]" for x in c.get("project_links") or [])
    if lk:
        parts.append("links " + lk)
    cov = c.get("coverage")
    if cov:
        parts.append(f"coverage {cov['label']} ({cov['level']})")
    return "card: " + " | ".join(parts)


def card_lines(cs):
    out = [card_line(c) for c in cs[:SHOW]]
    if len(cs) > SHOW:
        out.append(f"card: +{len(cs) - SHOW} more (./p lit cards --paper {cs[0]['paper_key']})")
    return out


def matches(c, a):
    if a.quantifier and c["quantifier"] != a.quantifier: return False
    if a.map and c["map"] != a.map: return False
    if a.kind and c["kind"] != a.kind: return False
    if a.world_blind and c["world_blind"] != a.world_blind: return False
    if a.paper and c["paper_key"] != a.paper: return False
    if a.refereed and c["refereed"] != (a.refereed == "y"): return False
    pl = c.get("project_links") or []
    if a.links and not pl: return False
    if a.link_target and not any(x["target"] == a.link_target for x in pl): return False
    if a.basis and not any(x["basis"] == a.basis for x in pl): return False
    if a.statement_source and c.get("statement_source") != a.statement_source: return False
    if a.ocr and c.get("ocr_quality") != a.ocr: return False
    if a.conditional and not c.get("conditional_on"): return False
    if c.get("confidence", 0) < a.min_conf: return False
    if a.coverage:
        cov = (c.get("coverage") or {}).get("label")
        if a.coverage == "any" and not cov: return False
        if a.coverage == "none" and cov: return False
        if a.coverage not in ("any", "none") and cov != a.coverage: return False
    if a.object and not any(re.search(a.object, o, re.I) for o in c.get("objects") or []): return False
    if a.text and not re.search(a.text, " ".join([c["claim"]] + (c.get("objects") or []) + (c.get("rosetta_terms") or [])), re.I): return False
    if a.min_const is not None or a.max_const is not None or a.role:
        vals = [_num(k["value"]) for k in c.get("constants") or [] if not a.role or k["role"] == a.role]
        vals = [v for v in vals if v is not None]
        if not vals: return False
        if a.min_const is not None and max(vals) < a.min_const: return False
        if a.max_const is not None and min(vals) > a.max_const: return False
    return True


def parser():
    ap = argparse.ArgumentParser(prog="principia lit cards", description="Filter result cards.")
    ap.add_argument("--quantifier"); ap.add_argument("--map"); ap.add_argument("--kind")
    ap.add_argument("--world-blind", dest="world_blind"); ap.add_argument("--paper")
    ap.add_argument("--refereed", choices=["y", "n"])
    ap.add_argument("--min-const", type=float, help="keep cards with a numeric constant >= this")
    ap.add_argument("--max-const", type=float)
    ap.add_argument("--role", help="restrict --min/--max-const to constants with this role (exponent, density, threshold, bound, rate, count, other)")
    ap.add_argument("--basis", help="a project link of this basis (verified_statement, note_cites, search_hit)")
    ap.add_argument("--statement-source", dest="statement_source")
    ap.add_argument("--ocr", help="ocr_quality")
    ap.add_argument("--links", action="store_true", help="only cards with project links")
    ap.add_argument("--link-target", help="cards linked to this note id / Lean name")
    ap.add_argument("--object", help="regex on objects")
    ap.add_argument("--text", help="regex on claim+objects+rosetta terms")
    ap.add_argument("--conditional", action="store_true")
    ap.add_argument("--min-conf", type=float, default=0)
    ap.add_argument("--coverage", choices=COVERAGE + ("any", "none"),
                    help="coverage label vs our Lean/notes (any = assessed, none = not assessed)")
    ap.add_argument("--file", help="cards.jsonl (default: work/result-cards/cards.jsonl)")
    ap.add_argument("--json", action="store_true")
    return ap


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    if argv and argv[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    a = parser().parse_args(argv)
    cs = load(a.file)
    if not cs:
        print("no result cards found (work/result-cards/cards.jsonl)", file=sys.stderr)
        return 1
    n = 0
    for c in cs:
        if not matches(c, a):
            continue
        n += 1
        if a.json:
            print(json.dumps(c, ensure_ascii=False))
            continue
        ks = "; ".join(f"{k['name']}={k['value']}({k['role']})" for k in c.get("constants") or [])
        lk = ",".join(f"{x['relation']}:{x['target']}[{x['basis']}]" for x in c.get("project_links") or [])
        print(f"{c['paper_key']} {c['result_id']} [{c['kind']}/{c['map']}/{c['quantifier']}/wb={c['world_blind']}] {c['claim']}"
              + (f"\n    consts: {ks}" if ks else "") + (f"\n    links: {lk}" if lk else ""))
        cov = c.get("coverage")
        if cov:
            print(f"    coverage: {cov['label']} ({cov['level']}: {', '.join(cov.get('targets') or []) or '-'}) {cov.get('gap', '')}")
    if not a.json:
        print(f"-- {n} card(s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
