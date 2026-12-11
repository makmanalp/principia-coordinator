"""Log a finished worker's tokens, cost, task and outcome to log/workers.jsonl, for analysis.

usage (principia logrun …; old path python3 -I tools/logrun.py …):
  python3 -I tools/logrun.py add <agent-id> <worker> <track> <part> <outcome> [note]
      outcome: landed | done | released | blocked
  python3 -I tools/logrun.py summary

Tokens and cost come from ccusage (run against the worker's transcript alone), so caching and
streamed duplicate entries are handled the way ccusage handles them. Cost is API-equivalent USD.
"""
import json, os, pathlib, shutil, subprocess, sys, tempfile

from principia import paths

REPO = paths.ROOT
LOG = paths.WORKERS_JSONL


def transcript(agent_id):
    hits = list(paths.sessions().glob(f"*/subagents/agent-{agent_id}.jsonl"))
    if not hits:
        sys.exit(f"no transcript for agent {agent_id}")
    return hits[0]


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
    for line in open(path, errors="replace"):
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


def add(agent_id, worker, track, part, outcome, note=""):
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
               cost_usd=round(totals["totalCost"], 2), agent_id=agent_id)
    LOG.parent.mkdir(exist_ok=True)
    with open(LOG, "a") as fh:
        fh.write(json.dumps(row) + "\n")
    print(f"{worker}: {outcome} {part} · {mins} min · {tools} tools · peak {peak:,} · ${row['cost_usd']}")


def summary():
    rows = [json.loads(l) for l in open(LOG)] if LOG.exists() else []
    print(f"{'worker':14} {'model':10} {'part':22} {'outcome':9} {'min':>6} {'tools':>5} {'peak':>8} {'$':>6}")
    for r in rows:
        model = ",".join(m.replace("claude-", "") for m in r["models"])
        print(f"{r['worker'][:14]:14} {model[:10]:10} {r['part'][:22]:22} {r['outcome']:9} "
              f"{r['minutes'] or 0:6} {r['tool_calls']:5} {r['peak_context']:8,} {r['cost_usd']:6.2f}")
    by = {}
    for r in rows:
        k = (",".join(r["models"]), r["outcome"])
        n, c = by.get(k, (0, 0.0))
        by[k] = (n + 1, c + r["cost_usd"])
    for (m, o), (n, c) in sorted(by.items()):
        print(f"  {m:20} {o:9} n={n}  total ${c:.2f}  avg ${c / n:.2f}")


def main(argv=None):
    a = sys.argv[1:] if argv is None else argv
    if a[:1] == ["add"] and len(a) >= 6:
        add(*a[1:7])
    elif a[:1] == ["summary"]:
        summary()
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
