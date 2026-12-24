"""Spend so far for one worker: tokens, API-equivalent $, current context size. Stdlib, one transcript read.

usage: principia cost me [--agent ID] [--ccusage] [--budget USD]   the calling worker
         --budget USD   soft nudge only (never blocks, exit 0): one extra line at >= 60% and at >= 100% of USD
       principia cost <agent-id|worker-name> [--ccusage] any worker (coordinator)

`me` finds your transcript in this order: --agent ID; the worktree folder name (.claude/worktrees/agent-<id>);
$PRINCIPIA_WORKER mapped to its agent id in log/active.md (recorded by `./p begin`); else the newest subagent
transcript whose first user message contains "WORKER <name>".
With none of these it refuses (never guesses the latest ./p begin record): run ./p begin first or set PRINCIPIA_WORKER.

Cost uses list rates per model (same figures ./p logrun gets from ccusage, within rounding; 1 h cache
writes at 2x input). --ccusage runs ccusage on the transcript instead (exact, slower).
Output, e.g.:  Pandoro82: $3.41 so far (in 120 / out 18k / cache r 2.1M w 140k), context ~85k, 42 turns
"""
import json
import os
import io
import pathlib
import re
import sys
import time

from principia import flags, paths

# $ per million tokens: input, output, cache write (5 min), cache write (1 h), cache read
RATES = {
    "fable": (8.0, 40.0, 10.0, 16.0, 0.20),
    "opus": (4.0, 20.0, 5.0, 8.0, 0.20),
    "sonnet": (2.0, 10.0, 2.5, 4.0, 0.10),
    "haiku": (0.8, 4.0, 1.0, 1.6, 0.08),
}
DEFAULT_FAMILY = "opus"


def family(model):
    m = (model or "").lower()
    for k in RATES:
        if k in m:
            return k
    return DEFAULT_FAMILY


def session_dirs():
    """Where subagent transcripts live: principia.toml's sessions_dir, else every Claude Code project dir
    (a worktree has no principia.toml, and its default path would point at the worktree)."""
    dirs = []
    try:
        dirs.append(pathlib.Path(paths.sessions()))
    except SystemExit:
        pass
    root = pathlib.Path.home() / ".claude" / "projects"
    if root.is_dir():
        dirs.extend(sorted(p for p in root.iterdir() if p.is_dir()))
    return dirs


def find_transcript(agent_id, dirs=None):
    for d in dirs if dirs is not None else session_dirs():
        hits = list(pathlib.Path(d).glob(f"*/subagents/agent-{agent_id}.jsonl"))
        if hits:
            return hits[0]
    return None


def first_prompt(path):
    with open(path, errors="replace") as f:
        for line in f:
            try:
                d = json.loads(line)
            except ValueError:
                continue
            m = d.get("message") or {}
            if m.get("role") != "user":
                continue
            c = m.get("content")
            return c if isinstance(c, str) else " ".join(x.get("text", "") for x in c or [] if isinstance(x, dict))
    return ""


def find_by_name(worker, dirs=None, limit=80):
    """Newest subagent transcript whose first user message names `WORKER <worker>` (not WORKER <worker>0)."""
    tag = re.compile(rf"WORKER {re.escape(worker)}(?![\w-])")
    files = []
    for d in dirs if dirs is not None else session_dirs():
        files.extend(pathlib.Path(d).glob("*/subagents/agent-*.jsonl"))
    files.sort(key=lambda p: p.stat().st_mtime, reverse=True)
    for p in files[:limit]:
        if tag.search(first_prompt(p)):
            return p
    return None


def agent_from_active(worker, active=None):
    """Agent id recorded for `worker` in log/active.md (any table whose first two cells are name, model)."""
    active = pathlib.Path(active or paths.ROOT / "log" / "active.md")
    if not active.exists():
        return None
    for line in active.read_text(errors="replace").splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) >= 3 and cells[0] == worker and re.fullmatch(r"[0-9a-f]{8,}", cells[2]):
            return cells[2]
    return None


def newest_active_worker(active=None):
    """Worker of the first data row of log/active.md (`./p begin` inserts new rows at the top)."""
    active = pathlib.Path(active or paths.ROOT / "log" / "active.md")
    if not active.exists():
        return None
    for line in active.read_text(errors="replace").splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) >= 3 and cells[0] and not set(cells[0]) <= set("-: ") and cells[0].lower() not in ("worker", "name"):
            return cells[0]
    return None


def recent_active(active=None, dirs=None, max_age=900.0, now=None):
    """[(worker, agent id)] from log/active.md (newest row per worker) whose transcript was written in the last `max_age` s."""
    active = pathlib.Path(active or paths.ROOT / "log" / "active.md")
    if not active.exists():
        return []
    now = time.time() if now is None else now
    out, seen = [], set()
    for line in active.read_text(errors="replace").splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 3 or cells[0] in seen or not re.fullmatch(r"[0-9a-f]{8,}", cells[2]):
            continue
        seen.add(cells[0])
        t = find_transcript(cells[2], dirs)
        if t and now - t.stat().st_mtime <= max_age:
            out.append((cells[0], cells[2]))
    return out


def agent_from_cwd(cwd=None):
    m = re.search(r"/\.claude/worktrees/agent-([0-9a-f]{8,})(/|$)", str(cwd or os.getcwd()))
    return m.group(1) if m else None


def resolve(target, agent=None, env=None, cwd=None, dirs=None, active=None):
    """Return (label, transcript path) or raise SystemExit with a hint."""
    env = os.environ if env is None else env
    if agent:
        cands = [(agent, agent)]
    elif target == "me":
        cands, w = [], flags.get("PRINCIPIA_WORKER", env=env)
        a = agent_from_cwd(cwd)
        if a:
            cands.append((w or a, a))
        if w:
            a = agent_from_active(w, active)
            if a:
                cands.append((w, a))
            if not any(find_transcript(x, dirs) for _, x in cands):
                p = find_by_name(w, dirs)
                if p:
                    return w, p
        elif not cands:
            live = recent_active(active, dirs)
            if len(live) == 1:  # only one ./p begin worker has written lately: that is the caller
                cands.append(live[0])
            elif live:
                names = ", ".join(n for n, _ in live)
                raise SystemExit(f"cost me: several workers are active ({names}); run `PRINCIPIA_WORKER=<YourName> ./p cost me`")
        if not cands and not w:
            raise SystemExit("cost me: could not tell which worker you are (run ./p begin first or set PRINCIPIA_WORKER). Run `PRINCIPIA_WORKER=<YourName> ./p cost me`, or `./p cost <name|agent-id>` (names are in log/active.md)")
    elif re.fullmatch(r"[0-9a-f]{8,}", target):
        cands = [(target, target)]
    else:
        cands = []
        a = agent_from_active(target, active)
        if a:
            cands.append((target, a))
        if not cands or not any(find_transcript(x, dirs) for _, x in cands):
            p = find_by_name(target, dirs)
            if p:
                return target, p
    for label, a in cands:
        p = find_transcript(a, dirs)
        if p:
            return label, p
    raise SystemExit(f"cost: no transcript found for {target if not agent else agent}")


def message_cost(u, fam):
    """API-equivalent USD of one assistant message's `usage` block at the list rates of model family `fam`."""
    r = RATES[fam]
    cw = u.get("cache_creation_input_tokens") or 0
    cw1h = (u.get("cache_creation") or {}).get("ephemeral_1h_input_tokens") or 0
    return ((u.get("input_tokens") or 0) * r[0] + (u.get("output_tokens") or 0) * r[1] + (cw - cw1h) * r[2]
            + cw1h * r[3] + (u.get("cache_read_input_tokens") or 0) * r[4]) / 1e6


def usage_totals(path):
    """Sum usage over assistant messages, one per (message id, request id): streamed copies repeat it."""
    seen, t = set(), dict(input=0, output=0, cache_read=0, cache_write=0, cost=0.0, turns=0, context=0)
    models = []
    for line in io.StringIO(pathlib.Path(path).read_text(errors="replace")):
        try:
            d = json.loads(line)
        except ValueError:
            continue
        m = d.get("message")
        if not isinstance(m, dict) or m.get("role") != "assistant" or not m.get("usage"):
            continue
        key = (m.get("id"), d.get("requestId"))
        if key != (None, None):
            if key in seen:
                continue
            seen.add(key)
        u = m["usage"]
        fam = family(m.get("model"))
        if m.get("model") and m["model"] not in models and m["model"] != "<synthetic>":
            models.append(m["model"])
        inp, out = u.get("input_tokens") or 0, u.get("output_tokens") or 0
        cr, cw = u.get("cache_read_input_tokens") or 0, u.get("cache_creation_input_tokens") or 0
        t["cost"] += message_cost(u, fam)
        t["input"] += inp
        t["output"] += out
        t["cache_read"] += cr
        t["cache_write"] += cw
        t["turns"] += 1
        t["context"] = inp + cr + cw  # the last call's prompt is the current context
    t["models"] = models
    return t


def ccusage_cost(path):
    from principia import logrun
    totals, _ = logrun.ccusage(path)
    return logrun.price(path, totals)[0]  # ccusage says 0 for a model it has no price for


def k(n):
    if n >= 1e6:
        return f"{n / 1e6:.1f}M"
    if n >= 1e3:
        return f"{n / 1e3:.0f}k"
    return str(n)


def line(label, t):
    return (f"{label}: ${t['cost']:.2f} so far (in {k(t['input'])} / out {k(t['output'])} / cache r "
            f"{k(t['cache_read'])} w {k(t['cache_write'])}), context ~{k(t['context'])}, {t['turns']} turns")


def nudge(cost, budget):
    """One-line soft nudge at >= 60% / >= 100% of the budget; "" below 60% or without a budget."""
    if not budget or budget <= 0:
        return ""
    pct = 100 * cost / budget
    if pct >= 100:
        return (f"NUDGE: {pct:.0f}% of ${budget:g} budget used. Past the plan: wrap up, or note why more is worth it "
                f"(a soft check, not a stop).")
    if pct >= 60:
        return f"NUDGE: {pct:.0f}% of ${budget:g} budget used; is there a computation you can run now?"
    return ""


def main(argv=None):
    a = list(sys.argv[1:] if argv is None else argv)
    agent = None
    if "--agent" in a:
        i = a.index("--agent")
        agent = a[i + 1] if i + 1 < len(a) else None
        del a[i:i + 2]
    budget = None
    if "--budget" in a:
        i = a.index("--budget")
        try:
            budget = float(a[i + 1])
        except (IndexError, ValueError):
            print("cost: --budget needs a number of USD")
            return 2
        del a[i:i + 2]
    exact = "--ccusage" in a
    a = [x for x in a if x != "--ccusage"]
    if len(a) > 1 or (not a and not agent):
        print(__doc__.strip())
        return 2
    label, path = resolve(a[0] if a else "me", agent=agent)
    t = usage_totals(path)
    if exact:
        t["cost"] = ccusage_cost(path)
    print(line(label, t))
    print(f"  agent {path.stem.removeprefix('agent-')} · {', '.join(m.replace('claude-', '') for m in t['models']) or '?'}"
          f" · cost {'ccusage' if exact else 'list-rate estimate'}")
    msg = nudge(t["cost"], budget)
    if msg:
        print(msg)
    return 0


if __name__ == "__main__":
    sys.exit(main())
