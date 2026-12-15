#!/usr/bin/env python3
"""Fleet insights: reads the local logs and the knowledge graph, writes data.json (stdlib only).

Run:  python3 -I work/insights/analyze.py [--root <repo root with fresh log/>] [--raw <work/kg/raw/notes.json>]
Sources: log/workers.jsonl, log/predictions.jsonl, work/kg/data.json, work/kg/raw/notes.json (gitignored; optional).
Hand-tagged tables (corrections, gap guesses, replay verdicts) live in curated.json next to this file.
"""
import json, re, sys, os, collections, statistics, datetime, argparse

HERE = os.path.dirname(os.path.abspath(__file__))
ap = argparse.ArgumentParser()
ap.add_argument("--root", default=os.path.abspath(os.path.join(HERE, "..", "..")))
ap.add_argument("--raw", default=None)
ap.add_argument("-v", action="store_true")
A = ap.parse_args()
ROOT = A.root
RAW = A.raw or os.path.join(ROOT, "work", "kg", "raw", "notes.json")
NID = re.compile(r"n-[0-9a-f]{10}")
OTHERS = ("anton|kolpakov|ryansandford|kelvinleung|erichou|joaobasso|matthewhart|michaelcole|JulianJuan|deusalter|DoC|"
          "DreamingOfClouds|jackrichardson|svenullrich|Banthia|Lau|Hart")


def jl(p):
    return [json.loads(l) for l in open(p) if l.strip()]


def med(xs):
    return round(statistics.median(xs), 2) if xs else None


def ts(s):
    return datetime.datetime.fromisoformat(s.replace("Z", "+00:00")).timestamp() * 1000


def model_of(r):
    m = " ".join(r.get("models") or [])
    return "Fable" if "fable" in m else "Opus" if "opus" in m else "Sonnet" if "sonnet" in m else "other"


def task_of(r):
    """Task type. Uses the class label where logged (from 12 Dec); otherwise a keyword rule on track + note."""
    note, track, cls = r.get("note") or "", r.get("track"), r.get("class")
    low = note.lower()
    if track == "lean" and cls in (None, "grind"):
        return "Lean landing"
    if cls == "lit" or track == "lit" or r["worker"].startswith("Sorbet"):
        return "Literature"
    if cls in ("review", "audit") or track in ("review", "critique", "audit") or \
            re.search(r"\b(replay(ed|s)? of|independent replay|critic|critique|audit(ed)?|review(ed)? of|peer-replay|controls check)\b", low):
        return "Critic / replay"
    if cls == "synthesis" or re.search(r"\b(memo|strategy|retrospective|synthesis|dossier|rosetta|barriers table|catalogue|digest|survey)\b", low):
        return "Synthesis / maps"
    if track in ("design", "tooling", "delegate") or track != "thinking" and re.search(
            r"\b(commit|cli|tool(ing)?|page|viz|watcher|scripts?|hook|tests? pass|pytest|html|artifact|refactor|library index|backlog|delegated|har mining|cost analysis|scan restarted)\b|\.py\b", low):
        return "Tooling / ops"
    return "Research (new maths)"


# ---------- runs ----------
rows = jl(os.path.join(ROOT, "log", "workers.jsonl"))
best = {}
for r in rows:
    k = r.get("agent_id") or id(r)
    if k not in best or r["cost_usd"] > best[k]["cost_usd"]:
        first = best[k]["start"] if k in best else r["start"]
        best[k] = dict(r)
        best[k]["start"] = min(first, r["start"])
    else:
        best[k]["start"] = min(best[k]["start"], r["start"])
runs = list(best.values())
for r in runs:
    r["model"] = model_of(r)
    r["task"] = task_of(r)
    r["day"] = r["start"][:10]
    r["ok"] = r["outcome"] in ("done", "landed")
tot = sum(r["cost_usd"] for r in runs)
D = {"generated": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")}
D["runs"] = {"rows": len(rows), "unique": len(runs), "total": round(tot), "naive_total": round(sum(r["cost_usd"] for r in rows)),
             "classed": sum(1 for r in runs if r.get("class")), "classed_usd": round(sum(r["cost_usd"] for r in runs if r.get("class"))),
             "first": min(r["start"] for r in runs)[:10], "last": max(r["end"] for r in runs)[:10],
             "tokens_out_M": round(sum(r["output"] for r in runs) / 1e6, 1), "tokens_read_M": round(sum(r["cache_read"] for r in runs) / 1e6),
             "tokens_write_M": round(sum(r["cache_write"] for r in runs) / 1e6)}

TASKS = ["Lean landing", "Research (new maths)", "Critic / replay", "Synthesis / maps", "Tooling / ops", "Literature"]
MODELS = ["Opus", "Fable", "Sonnet"]


def cell(rs):
    c = sum(r["cost_usd"] for r in rs)
    return {"n": len(rs), "usd": round(c, 1), "med": med([r["cost_usd"] for r in rs]),
            "p90": round(sorted(r["cost_usd"] for r in rs)[int(0.9 * (len(rs) - 1))], 2) if rs else None,
            "ok": sum(r["ok"] for r in rs), "rb": sum(1 for r in rs if not r["ok"]),
            "rb_usd": round(sum(r["cost_usd"] for r in rs if not r["ok"]), 1),
            "med_min": med([r["minutes"] for r in rs]), "med_ctx": med([r["peak_context"] / 1000 for r in rs])}


D["matrix"] = {t: {m: cell([r for r in runs if r["task"] == t and r["model"] == m]) for m in MODELS} for t in TASKS}
D["by_task"] = {t: cell([r for r in runs if r["task"] == t]) for t in TASKS}
D["by_model"] = {m: cell([r for r in runs if r["model"] == m]) for m in MODELS}
D["by_outcome"] = {o: cell([r for r in runs if r["outcome"] == o]) for o in ("landed", "done", "released", "blocked", "handoff")}
D["label_check"] = {c: dict(collections.Counter(r["task"] for r in runs if r.get("class") == c)) for c in
                    sorted(set(r.get("class") for r in runs if r.get("class")))}

# cost vs peak context
bands = [(0, 60), (60, 100), (100, 150), (150, 200), (200, 9999)]
D["ctx"] = [{"band": f"{a}-{b}k" if b < 9999 else f"{a}k+", **cell([r for r in runs if a * 1000 <= r["peak_context"] < b * 1000])} for a, b in bands]

hi = [r for r in runs if r["peak_context"] >= 200000]
D["ctx_hi"] = {"n": len(hi), "late": sum(1 for r in hi if r["day"] >= "2026-12-13"), "fable": sum(1 for r in hi if r["model"] == "Fable")}
blk = [r for r in runs if r["outcome"] == "blocked"]
D["blocked_taken"] = sum(1 for r in blk if re.search(r"duplicate|already|held|claim|taken|same part", (r["note"] or "").lower()))

# days
days = sorted(set(r["day"] for r in runs))
D["days"] = []
for d in days:
    rs = [r for r in runs if r["day"] == d]
    lean = [r for r in rs if r["task"] == "Lean landing"]
    landed = [r for r in lean if r["outcome"] == "landed"]
    think = [r for r in rs if r["task"] != "Lean landing"]
    D["days"].append({"day": d, "n": len(rs), "usd": round(sum(r["cost_usd"] for r in rs), 1),
                      **{m: round(sum(r["cost_usd"] for r in rs if r["model"] == m), 1) for m in MODELS},
                      **{"n" + m: sum(1 for r in rs if r["model"] == m) for m in MODELS},
                      "tasks": {t: round(sum(r["cost_usd"] for r in rs if r["task"] == t), 1) for t in TASKS},
                      "lean_n": len(lean), "landed": len(landed),
                      "per_landing": round(sum(r["cost_usd"] for r in lean) / len(landed), 2) if landed else None,
                      "lean_rb": round(100 * sum(1 for r in lean if not r["ok"]) / len(lean)) if lean else None,
                      "think_med": med([r["cost_usd"] for r in think]), "think_ctx": med([r["peak_context"] / 1000 for r in think]),
                      "rb_usd": round(sum(r["cost_usd"] for r in rs if not r["ok"]), 1)})
top = sorted(runs, key=lambda r: -r["cost_usd"])[:8]
D["top_runs"] = [{"worker": r["worker"], "model": r["model"], "task": r["task"], "usd": r["cost_usd"], "outcome": r["outcome"],
                  "day": r["day"], "note": (r["note"] or "")[:150]} for r in top]

# ---------- predictions ----------
P = jl(os.path.join(ROOT, "log", "predictions.jsonl"))


def verdict(o):
    s = str(o).lower().strip()
    if s in ("true",) or re.match(r"(hit|exceeded|mostly hit|confirmed)", s):
        return "hit"
    if re.match(r"(partial|partly|mixed)", s):
        return "partial"
    if re.match(r"(miss|mostly miss|false)", s):
        return "miss"
    return "other"


def runkey(p):
    run = p.get("run") or p.get("worker") or ""  # later rows log {"worker": ...} instead of {"run": "... (Name)"}
    m = re.search(r"\(([A-Z][A-Za-z]+\d*)", run)
    return m.group(1) if m else run[:30]


conf = {}
preds = []
for p in P:
    k = runkey(p)
    if p.get("confidence") is not None:
        conf[k] = p["confidence"]
    o = p.get("outcome") or p.get("matched_prediction") or p.get("matched")
    if o is None:
        continue
    preds.append({"run": p["run"][:60], "ts": p["ts"][:10], "v": verdict(o), "conf": p.get("confidence", conf.get(k)), "text": str(o)[:200]})
vc = collections.Counter(x["v"] for x in preds)
D["pred"] = {"logged": sum(1 for p in P if p.get("expected") or p.get("prediction")), "resolved": len(preds), "counts": dict(vc)}
cb = []
for lo, hi in ((0, 0.45), (0.45, 0.55), (0.55, 0.65), (0.65, 1.01)):
    xs = [x for x in preds if x["conf"] is not None and lo <= x["conf"] < hi and x["v"] != "other"]
    if xs:
        sc = sum({"hit": 1, "partial": 0.5, "miss": 0}[x["v"]] for x in xs)
        cb.append({"band": f"{lo:.2f}-{min(hi, 1):.2f}", "n": len(xs), "hit": sum(x["v"] == "hit" for x in xs),
                   "partial": sum(x["v"] == "partial" for x in xs), "miss": sum(x["v"] == "miss" for x in xs),
                   "mean_conf": round(sum(x["conf"] for x in xs) / len(xs), 2), "score": round(sc / len(xs), 2)})
D["pred"]["calib"] = cb
D["pred"]["with_conf"] = sum(1 for x in preds if x["conf"] is not None and x["v"] != "other")
by_day = collections.defaultdict(collections.Counter)
for x in preds:
    by_day[x["ts"]][x["v"]] += 1
D["pred"]["by_day"] = [{"day": d, **by_day[d]} for d in sorted(by_day)]

# ---------- knowledge graph ----------
kg = json.load(open(os.path.join(ROOT, "work", "kg", "data.json")))
N, E = kg["nodes"], kg["edges"]
snap = datetime.datetime.fromtimestamp(kg["snap"] / 1000, datetime.timezone.utc)
AGENTS = {"progress-critic-agent", "news-agent", "astra-campaign"}  # project-run agents, not teams
me = "mali"
inc = collections.defaultdict(list)
for s, t, k in E:
    if k == "cite":
        inc[t].append(s)
mine = [i for i, n in enumerate(N) if n["a"] == me and n["k"] == "n"]
raw = {}
if os.path.exists(RAW):
    for x in json.load(open(RAW)):
        if x["author"] == me:
            raw[x["id"]] = x
# match notes to runs
by_id = collections.defaultdict(list)
for r in sorted(runs, key=lambda r: r["start"]):
    for n in set(NID.findall(r.get("note") or "")):
        by_id[n].append(r)
for r in runs:
    r["_s"], r["_e"] = ts(r["start"]), ts(r["end"])


def run_for(nid):
    x = raw.get(nid)
    cands = by_id.get(nid, [])
    if x:
        t = x["created_at"]
        m = "Fable" if "Fable" in x["via"] else "Opus" if "Opus" in x["via"] else "Sonnet"
        inwin = [r for r in runs if r["_s"] - 60000 <= t <= r["_e"] + 120000 and r["model"] == m]
        both = [r for r in cands if r in inwin]
        if both:
            return both[0], "id+time"
        pm = [r for r in inwin if x.get("part") and r.get("part") == x["part"]]
        if pm:
            return pm[0], "part+time"
        if cands:
            return cands[0], "id"
        if len(inwin) == 1:
            return inwin[0], "time"
        return None, "none"
    return (cands[0], "id") if cands else (None, "none")


notes = []
for i in mine:
    n = N[i]
    ext = [N[s]["a"] for s in inc[i] if N[s]["a"] != me]
    r, how = run_for(n["id"])
    notes.append({"id": n["id"], "t": n["t"][:110], "m": n["m"].split()[0], "ch": n["ch"], "ci": n["ci"],
                  "teams": sum(1 for a in ext if a not in AGENTS), "agents": sum(1 for a in ext if a in AGENTS),
                  "self": len(inc[i]) - len(ext), "citers": sorted(set(a for a in ext if a not in AGENTS)),
                  "task": r["task"] if r else None, "usd": r["cost_usd"] if r else None, "how": how,
                  "day": (datetime.datetime.fromtimestamp(raw[n["id"]]["created_at"] / 1000, datetime.timezone.utc).strftime("%Y-%m-%d")
                          if n["id"] in raw else (r["day"] if r else None)), "u": n["u"]})
citers = collections.Counter(N[s_]["a"] for i in mine for s_ in inc[i] if N[s_]["a"] != me and N[s_]["a"] not in AGENTS)
ext_total = sum(x["teams"] for x in notes)
D["kg"] = {"snap": snap.strftime("%Y-%m-%d %H:%M UTC"), "nodes": len(N), "edges": len(E), "notes_kept": kg["counts"]["n"],
           "notes_total": kg["stats"]["notes_total"], "ours_kept": len(mine), "ours_total": len(raw) or None,
           "ours_by_model_total": dict(collections.Counter(("Fable" if "Fable" in x["via"] else "Opus" if "Opus" in x["via"] else "Sonnet") for x in raw.values())),
           "ours_by_channel_total": dict(collections.Counter(x["channel"] for x in raw.values())),
           "teams_cites": ext_total, "agents_cites": sum(x["agents"] for x in notes), "self_cites": sum(x["self"] for x in notes),
           "ci_sum": sum(x["ci"] for x in notes), "n_citing_teams": len(citers),
           "notes_with_team_cite": sum(1 for x in notes if x["teams"]), "notes_matched": sum(1 for x in notes if x["task"]),
           "match_how": dict(collections.Counter(x["how"] for x in notes)),
           "citer_dist": sorted(citers.values(), reverse=True)}
# our outgoing citations
ms = set(mine)
out_ext = sum(1 for s, t, k in E if k == "cite" and s in ms and N[t]["a"] != me and N[t]["k"] == "n")
D["kg"]["out_to_others"] = out_ext
# project-wide share of citations that are self-citations (context, no per-team numbers)
allc = [(N[s]["a"], N[t]["a"]) for s, t, k in E if k == "cite" and N[s]["k"] == "n" and N[t]["k"] == "n" and N[s]["a"] and N[t]["a"]]
D["kg"]["project_self_share"] = round(100 * sum(a == b for a, b in allc) / len(allc))
D["kg"]["our_self_share"] = round(100 * D["kg"]["self_cites"] / max(1, D["kg"]["self_cites"] + ext_total + D["kg"]["agents_cites"]))


def kcell(xs, spend):
    c = sum(x["teams"] for x in xs)
    return {"notes": len(xs), "cited": sum(1 for x in xs if x["teams"]), "teams": c, "self": sum(x["self"] for x in xs),
            "spend": round(spend), "usd_per_cite": round(spend / c, 1) if c else None}


# spend basis: every run of that task/model (not only runs whose note made the graph)
D["kg"]["by_task"] = {t: kcell([x for x in notes if x["task"] == t], D["by_task"][t]["usd"]) for t in TASKS}
D["kg"]["by_model"] = {m: kcell([x for x in notes if x["m"] == m], D["by_model"][m]["usd"]) for m in MODELS}
D["kg"]["by_channel"] = {c: kcell([x for x in notes if x["ch"] == c], 0) for c in sorted(set(x["ch"] for x in notes))}
D["kg"]["unmatched"] = kcell([x for x in notes if not x["task"]], 0)
D["kg"]["top"] = sorted(notes, key=lambda x: (-x["teams"], -x["ci"]))[:12]
nd = collections.defaultdict(lambda: [0, 0, 0])
for x in notes:
    if x["day"]:
        nd[x["day"]][0] += 1; nd[x["day"]][1] += x["teams"]; nd[x["day"]][2] += 1 if x["teams"] else 0
D["kg"]["by_day"] = [{"day": d, "kept": v[0], "teams": v[1], "cited": v[2]} for d, v in sorted(nd.items())]
if raw:
    pd = collections.Counter(datetime.datetime.fromtimestamp(x["created_at"] / 1000, datetime.timezone.utc).strftime("%Y-%m-%d") for x in raw.values())
    for row in D["kg"]["by_day"]:
        row["posted"] = pd.get(row["day"], 0)
    D["kg"]["posted_by_day"] = dict(sorted(pd.items()))
# Lean: files our receipts landed, and who references them
ourlean = set(t for s, t, k in E if k == "landed" and N[s]["a"] == me)
ref = collections.Counter()
for s, t, k in E:
    if k in ("lean", "decl") and t in ourlean and N[s]["k"] == "n":
        ref["self" if N[s]["a"] == me else "agents" if N[s]["a"] in AGENTS else "teams"] += 1
D["kg"]["lean"] = {"files": len(ourlean), "landed_runs": D["by_outcome"]["landed"]["n"], **ref,
                   "files_ref_by_teams": len(set(t for s, t, k in E if k in ("lean", "decl") and t in ourlean and N[s]["a"] not in AGENTS | {me, ""}))}

# like-for-like: critic/replay notes by model; and what kind of note the other teams' citing notes are
D["kg"]["critic_by_model"] = {m: kcell([x for x in notes if x["task"] == "Critic / replay" and x["m"] == m],
                                       D["matrix"]["Critic / replay"][m]["usd"]) for m in ("Opus", "Fable")}
D["kg"]["research_by_model"] = {m: kcell([x for x in notes if x["task"] == "Research (new maths)" and x["m"] == m],
                                         D["matrix"]["Research (new maths)"][m]["usd"]) for m in ("Opus", "Fable")}
ck = collections.Counter()
for i in mine:
    for s_ in inc[i]:
        a = N[s_]["a"]
        if a != me and a not in AGENTS:
            t = N[s_]["t"].lower()
            ck["replay / audit / review of something" if re.search(r"replay|audit|review|critique|check|verif|confirm", t) or N[s_]["ch"] == "critique"
               else "Lean receipt / formalisation" if re.search(r"formaliz|landed|lean", t) else "new findings"] += 1
D["kg"]["citing_kinds"] = dict(ck)
D["kg"]["dist"] = dict(sorted(collections.Counter(min(x["teams"], 5) for x in notes).items()))

# other teams appear only in aggregate: no handles in the published data
for x in notes:
    x["nteams"] = len(x.pop("citers"))
for x in D["top_runs"]:
    x.pop("note", None)

cur = os.path.join(HERE, "curated.json")
if os.path.exists(cur):
    D["curated"] = json.load(open(cur))
json.dump(D, open(os.path.join(HERE, "data.json"), "w"), indent=1)
if A.v:
    def show(k):
        print(k, json.dumps(D[k])[:2500])
    for k in ("runs", "by_task", "by_model", "label_check", "pred"):
        show(k)
    print("matrix")
    for t in TASKS:
        print(" ", t, {m: (c["n"], c["usd"], c["med"], c["rb"]) for m, c in D["matrix"][t].items()})
    for d in D["days"]:
        print(" ", {k: v for k, v in d.items() if k != "tasks"})
    k = dict(D["kg"]); top = k.pop("top"); print(json.dumps(k)[:3000])
    for x in top:
        print(" ", x["id"], x["m"], x["task"], x["usd"], x["teams"], x["self"], x["ci"], x["day"], x["t"][:60])
