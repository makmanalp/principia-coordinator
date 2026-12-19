#!/usr/bin/env python3
"""subagentStatusLine command: label each agent-panel row with our worker name and task.

Reads the rows as JSON on stdin; looks each agent id up in log/agent_names.json ({agent_id: "Sorbet198 · eval metrics (#353)"},
written by the coordinator at spawn time); falls back to the row's description, then its type. Also appends the raw JSON to
log/agent_row_seen.jsonl (capped) so we can see which fields this Claude Code build sends. Never fails loudly: the pane must render.
"""
import json, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
raw = sys.stdin.read()
try:
    row = json.loads(raw)
except Exception:
    row = {}
try:
    seen = os.path.join(ROOT, "log", "agent_row_seen.jsonl")
    if not os.path.exists(seen) or os.path.getsize(seen) < 200_000:
        with open(seen, "a", encoding="utf-8") as f:
            f.write(raw.strip().replace("\n", " ")[:4000] + "\n")
except OSError:
    pass


names = {}
try:
    with open(os.path.join(ROOT, "log", "agent_names.json"), encoding="utf-8") as f:
        names = json.load(f)
except (OSError, ValueError):
    pass

# This build sends every row at once: {"tasks": [{id, agentType, description, label (activity), status, model, ...}], "columns": N}.
# Print one line per task, in order: our worker name if we recorded one, else the spawn description; then the live activity.
width = int(row.get("columns") or 120)
for t in row.get("tasks") or []:
    who = names.get(str(t.get("id"))) or t.get("description") or t.get("agentType") or "agent"
    act = t.get("label") or t.get("status") or ""
    print(f"{who} · {act}"[:width] if act else str(who)[:width])
