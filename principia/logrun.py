"""Log a finished worker's tokens, cost, task and outcome to log/workers.jsonl, for analysis.

usage (principia logrun …; old path python3 -I tools/logrun.py …):
  python3 -I tools/logrun.py add <agent-id> <worker> <track> <part> <outcome> [note]
      outcome: landed | done | released | blocked
  python3 -I tools/logrun.py plateau [--n 3]   lines where the last n workers had no landing (hint only)
  add ... [--class grind|jump|lit|review]
  python3 -I tools/logrun.py summary [--last N | --all] [--since ISO]   totals (--since: only runs ending at or after that UTC time) + the newest N rows (default 15)

Tokens and cost come from ccusage (run against the worker's transcript alone), so caching and
streamed duplicate entries are handled the way ccusage handles them. Cost is API-equivalent USD.
"""
import io, json, os, pathlib, shutil, subprocess, sys, tempfile

from principia import cost, paths

REPO = paths.ROOT
LOG = paths.WORKERS_JSONL


def transcript(agent_id):
    # every Claude Code project dir, not just principia.toml's: a worktree's default sessions path is its own
    hit = cost.find_transcript(agent_id)
    if not hit:
        sys.exit(f"no transcript for agent {agent_id}")
    return hit


def ccusage(path):
    with tempfile.TemporaryDirectory() as tmp:
        (pathlib.Path(tmp) / "projects" / "p").mkdir(parents=True)
        shutil.copy(path, pathlib.Path(tmp) / "projects" / "p" / "s.jsonl")
        env = dict(os.environ, CLAUDE_CONFIG_DIR=tmp, CCUSAGE_TELEMETRY_DISABLED="1")
        out = subprocess.run(["ccusage", "session", "--json", "--offline"], env=env,
                             capture_output=True, text=True, check=True).stdout
    return json.loads(out)["totals"], json.loads(out)["session"][0]["modelsUsed"]


def scan(path):
    times, tools, seen, peak = [], 0, set(), 0
    with open(path, errors="replace") as f:
        lines = f.readlines()
    for line in lines:
        try:
            d = json.loads(line)
        except ValueError:
            continue
        if d.get("timestamp"):
            times.append(d["timestamp"])
        m = d.get("message")
        if not isinstance(m, dict) or m.get("role") != "assistant":
            continue
        u = m.get("usage") or {}
        peak = max(peak, sum(u.get(k) or 0 for k in
                             ("input_tokens", "cache_read_input_tokens", "cache_creation_input_tokens")))
        for c in m.get("content") or []:
            if isinstance(c, dict) and c.get("type") == "tool_use" and c.get("id") not in seen:
                seen.add(c.get("id"))
                tools += 1
    return (min(times), max(times)) if times else (None, None), tools, peak


def price(path, totals):
    """(cost in USD, source). ccusage reports 0 for a model it has no price for (claude-sonnet-5-6: every run logged
    $0.00 on 21 Dec), so then the list-rate estimate of `./p cost` is used."""
    tokens = sum(totals.get(k) or 0 for k in ("inputTokens", "outputTokens", "cacheCreationTokens", "cacheReadTokens"))
    if totals.get("unpricedModels") or (tokens and not totals.get("totalCost")):
        return cost.usage_totals(path)["cost"], "list-rate"
    return totals["totalCost"], "ccusage"


def add(agent_id, worker, track, part, outcome, note="", cls=None):
    path = transcript(agent_id)
    totals, models = ccusage(path)
    (start, end), tools, peak = scan(path)
    from datetime import datetime
    mins = None
    if start and end:
        f = lambda s: datetime.fromisoformat(s.replace("Z", "+00:00"))
        mins = round((f(end) - f(start)).total_seconds() / 60, 1)
    row = dict(start=start, end=end, minutes=mins, worker=worker, models=models, track=track,
               part=part, outcome=outcome, note=note, tool_calls=tools, peak_context=peak,
               input=totals["inputTokens"], output=totals["outputTokens"],
               cache_write=totals["cacheCreationTokens"], cache_read=totals["cacheReadTokens"],
               cost_usd=None, agent_id=agent_id)
    usd, row["cost_source"] = price(path, totals)
    row["cost_usd"] = round(usd, 2)
    if cls:
        row["class"] = cls
    LOG.parent.mkdir(exist_ok=True)
    # one row per agent: a second `add` (the coordinator re-logging, or a resumed worker finishing again)
    # replaces the earlier row instead of double-counting its cost
    from principia.fileio import locked, atomic_write
    with locked(LOG):
        old = [l for l in (LOG.read_text().splitlines() if LOG.exists() else []) if l.strip()]
        keep = [l for l in old if json.loads(l).get("agent_id") != agent_id]
        atomic_write(LOG, "".join(l + "\n" for l in keep) + json.dumps(row) + "\n")
    print(f"{worker}: {outcome} {part} · {mins} min · {tools} tools · peak {peak:,} · ${row['cost_usd']}")


def summary(last=15, since=None):
    """Totals by model/track/outcome plus the newest `last` rows (--all for every row: ~45 KB at 500 runs)."""
    rows = [json.loads(l) for l in io.StringIO(pathlib.Path(LOG).read_text()) if l.strip()] if LOG.exists() else []
    uniq = {}
    for r in rows:  # older logs hold duplicate rows per agent: keep the latest
        uniq[r.get("agent_id") or id(r)] = r
    if len(uniq) < len(rows):
        print(f"({len(rows) - len(uniq)} duplicate row(s) ignored)")
    rows = list(uniq.values())
    if since:  # ISO strings (Z / date-only / naive = UTC) compare after normalising to a UTC datetime
        from datetime import datetime, timezone
        def utc(t):
            d = datetime.fromisoformat(str(t).replace("Z", "+00:00"))
            return d if d.tzinfo else d.replace(tzinfo=timezone.utc)
        cut = utc(since)
        rows = [r for r in rows if r.get("end") and utc(r["end"]) >= cut]
    shown = rows if last is None else rows[-last:]
    print(f"{'worker':14} {'model':10} {'part':22} {'outcome':9} {'min':>6} {'tools':>5} {'peak':>8} {'$':>6}")
    for r in shown:
        model = ",".join(m.replace("claude-", "") for m in r["models"])
        print(f"{r['worker'][:14]:14} {model[:10]:10} {r['part'][:22]:22} {r['outcome']:9} "
              f"{r['minutes'] or 0:6} {r['tool_calls']:5} {r['peak_context']:8,} {r['cost_usd']:6.2f}")
    by = {}
    for r in rows:
        k = (",".join(r["models"]) + " " + r["track"], r["outcome"])
        n, c = by.get(k, (0, 0.0))
        by[k] = (n + 1, c + r["cost_usd"])
    for (m, o), (n, c) in sorted(by.items()):
        print(f"  {m:32} {o:9} n={n}  total ${c:.2f}  avg ${c / n:.2f}")
    classed = [r for r in rows if r.get("class")]
    if classed:
        print("  by class:")
        for c in sorted({r["class"] for r in classed}):
            rs = [r for r in classed if r["class"] == c]
            oc = {}
            for r in rs:
                oc[r["outcome"]] = oc.get(r["outcome"], 0) + 1
            print(f"    {c:8} runs={len(rs)} ${sum(r['cost_usd'] for r in rs):.2f}  " + " ".join(f"{k}={v}" for k, v in sorted(oc.items())))
    print(f"  total: {len(rows)} run(s), ${sum(r['cost_usd'] for r in rows):.2f}")


def plateau(n=3):
    """Hint: lines where our last n finished workers produced no landing (outcome none/blocked/released/done
    without a landed row). A "line" is the part id (non-'none'), plus note-thread keywords (n-ids and
    CamelCase / b<digits>_<digits> identifiers) found in the result text. Not a gate."""
    import re
    rows = [json.loads(l) for l in io.StringIO(pathlib.Path(LOG).read_text()) if l.strip()] if LOG.exists() else []
    lines = {}
    for r in rows:
        keys = set()
        if r.get("part") and r["part"] != "none":
            keys.add("part " + r["part"])
        for t in re.findall(r"\b(?:[A-Z][a-z0-9]+){2,}\w*|\bb\d+_\d+\b", r.get("note") or ""):
            keys.add("kw " + t)
        for k in keys:
            lines.setdefault(k, []).append(r)
    hits = 0
    for k, rs in sorted(lines.items()):
        last = rs[-n:]
        if len(last) >= n and all(r["outcome"] in ("none", "blocked", "released", "done") for r in last) \
                and not any(r["outcome"] == "landed" for r in last):
            hits += 1
            cost = sum(r["cost_usd"] for r in last)
            print(f"{k}: last {n} runs no landing ({', '.join(r['worker'] + ':' + r['outcome'] for r in last)}), ${cost:.2f}")
    print(f"({hits} plateau hint(s); informal, coordinator's discretion)")


def main(argv=None):
    a = sys.argv[1:] if argv is None else argv
    if a[:1] == ["add"]:
        cls = None
        if "--class" in a:
            i = a.index("--class")
            cls = a[i + 1] if i + 1 < len(a) else None
            del a[i:i + 2]
        if len(a) < 6:
            sys.exit(__doc__)
        add(*a[1:7], cls=cls)
    elif a[:1] == ["plateau"]:
        plateau(int(a[a.index("--n") + 1]) if "--n" in a else 3)
    elif a[:1] == ["summary"]:
        summary(None if "--all" in a else int(a[a.index("--last") + 1]) if "--last" in a else 15,
                a[a.index("--since") + 1] if "--since" in a else None)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
