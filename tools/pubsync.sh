#!/bin/bash
# Sync the cleaned public export (the repo in principia/publish_config.py, default github.com/makmanalp/principia-coordinator).
# usage: tools/pubsync.sh <export-checkout-dir>
# It excludes: log/, work/private/ (put new private material there: never exported, whatever its name), work/data/, local copies of Principia note bodies (work/*/notes/, n-<id>.txt, any file under work/ starting with a note dump header), PDFs and extracted paper text, strategy memos, GLOSSARY.local.md and
# local settings. It strips the plan/cost paragraph from AGENTS.md/COORDINATOR.md and replaces local paths.
# It does not commit or push (see `./p pub`): review `git diff --stat` in the checkout first.
set -euo pipefail
SRC="$(cd "$(dirname "$0")/.." && pwd)"
DST="$1"
[ -d "$DST/.git" ] || { echo "not a git checkout: $DST"; exit 1; }
# step timings: one "pubsync-times" line on stderr at the end (read by ./p pub); also printed on a refusal
now() { perl -MTime::HiRes=time -e 'printf "%.1f", time'; }
T0="$(now)"; TIMES=""
step() { local t; t="$(now)"; TIMES="$TIMES $1=$(perl -e "printf '%.1f', $t - $T0")s"; T0="$t"; }
EXTRA=""; for d in skills .agents .github p site; do [ -e "$SRC/$d" ] && EXTRA="$EXTRA $SRC/$d"; done
rsync -a --delete --max-size=5m \
  --exclude .git --exclude .claude --exclude .claims --exclude .playwright-mcp \
  --exclude log --exclude 'work/private' --exclude 'work/data' --exclude 'work/kg/raw' --exclude 'work/corpus/INDEX.jsonl' --exclude 'work/corpus/*.sqlite*' --exclude 'work/corpus/seen.jsonl' --exclude 'work/corpus/fringe.jsonl' --exclude 'work/corpus/zenodo_lean.json' --exclude 'work/corpus/lean_attached.json' --exclude 'work/corpus/fringe_pool.jsonl' --exclude 'work/corpus/snow.json' --exclude 'work/corpus/triage.json' --exclude 'work/corpus/PRIOR-NEW.md' --exclude 'work/corpus/fresh_state.json' --exclude '*.lock' --exclude 'work/corpus/stacks_cards.jsonl' --exclude 'work/corpus/latex_statements.jsonl' --exclude 'work/corpus/latex_cache' --exclude 'work/hf-staging' --exclude 'work/announce' --exclude 'work/ternary-nbr/pool*.json' --exclude 'work/ternary-nbr/*.json.log' --exclude 'work/critic-anton-bounds/src' --exclude '*.pdf' --exclude 'work/library/*/text*' \
  --exclude 'GLOSSARY.local.md' --exclude '__pycache__' --exclude '.DS_Store' \
  --exclude 'work/*/notes/' --exclude 'work/**/n-[0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f].txt' \
  --exclude 'work/*strategy*' --exclude 'work/*memo*' --exclude 'work/anton-platform-suggestions.md' --exclude 'work/ultra-decision.md' --exclude 'work/review-*' \
  --exclude 'principia.toml' --exclude '.venv' --exclude '.pytest_cache' --exclude '*.egg-info' \
  "$SRC/AGENTS.md" "$SRC/CLAUDE.md" "$SRC/COORDINATOR.md" "$SRC/BACKLOG.md" "$SRC/WORKER.md" "$SRC/NOTES.md" "$SRC/LINES.md" "$SRC/tools" "$SRC/work" \
  "$SRC/README.md" "$SRC/LICENSE" "$SRC/LICENSE-docs" "$SRC/docs" "$SRC/principia" "$SRC/principia.py" "$SRC/pyproject.toml" "$SRC/principia.example.toml" "$SRC/tests" $EXTRA "$DST/"
# rsync --delete never removes files that are excluded, so a file exported before its exclude existed stays forever:
# delete anything private that is already in the export (full text, caches, local state)
# the export's own .gitignore (clones keep local config there): managed here, never by a manual export commit
# Plus every work/ path this script excludes, read from the rsync line above (one list, so the clone's ignores never drift
# from what is kept private: fresh-clone test 31 Dec, work/corpus/fringe.jsonl was excluded here but not ignored there).
{ cat "$SRC/tools/export.gitignore"
  echo "# work/ paths tools/pubsync.sh never exports (generated from its --exclude list)"
  grep -o "\-\-exclude 'work/[^']*'" "$0" | sed "s/^--exclude '//; s/'\$//" | sort -u
} > "$DST/.gitignore"
step rsync
rm -rf "$DST/log" "$DST/work/private" "$DST/work/data" "$DST/work/kg/raw"
find "$DST/work" \( -path '*/library/*/text*' -o -name '*.pdf' -o -name '*.sqlite*' -o -name '*.lock' -o -name 'INDEX.jsonl' \
  -o -name 'seen.jsonl' -o -name 'snow.json' -o -name 'triage.json' -o -name 'PRIOR-NEW.md' -o -name 'fresh_state.json' -o -name 'stacks_cards.jsonl' \
  -o \( -path '*/work/*/notes/*' -type f \) -o -name 'n-[0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f].txt' \) -print -delete | sed 's/^/removed private: /'
# note-body copies under any other name (found by their dump header, not the file name)
bash "$SRC/tools/pubcheck.sh" --prune-dumps "$DST"
# Claude Code reads .claude/skills; .claude itself stays private, so add only the skill symlinks
for d in "$SRC"/skills/*/; do
  [ -f "$d/SKILL.md" ] && mkdir -p "$DST/.claude/skills" && ln -sfn "../../skills/$(basename "$d")" "$DST/.claude/skills/$(basename "$d")"
done
step cleanup
# AGENTS.md: replace the token-cost / plan paragraph (from "- Token cost:" to the end) with one line
for F in "$DST/AGENTS.md" "$DST/COORDINATOR.md"; do python3 -I - "$F" <<'EOF'
import re, sys
p = sys.argv[1]; s = open(p).read()
i = s.find("## Token cost and budget") if p.endswith("COORDINATOR.md") else s.find("- Token cost:")
if i >= 0:
    s = s[:i] + "- Token cost: `ccusage session --since <YYYYMMDD> --breakdown --offline` (plan and budget details kept local).\n"
open(p, "w").write(s)
EOF
done
# local paths -> neutral placeholders
LC_ALL=C find "$DST" -path "$DST/.git" -prune -o -type f \( -name '*.md' -o -name '*.py' -o -name '*.sh' -o -name '*.txt' -o -name '*.lean' -o -name '*.js' -o -name '*.json' -o -name '*.out' \) -print0 |
  xargs -0 perl -pi -e 's#<repo>#<repo>#g; s#<tmp> s#<tmp>"\x27)]*#<tmp>#g; s#<home>#<home>#g'
# forbidden-path scan + privacy check (emails, credentials, secrets.env values): shared with the export's pre-commit hook
# (tools/hooks/pre-commit-export), so the two never drift. Exit codes: 2/3 privacy, 4 forbidden path. Under pipefail
# a pipe into tail would still fail; do not run pubsync through a pipe without it.
step rewrite
RC=0; bash "$SRC/tools/pubcheck.sh" "$DST" || RC=$?
step check
echo "pubsync-times:$TIMES" >&2
[ "$RC" -eq 0 ] || exit "$RC"
echo "synced to $DST"
