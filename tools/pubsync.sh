#!/bin/bash
# Sync the cleaned public export (github.com/makmanalp/principia-coordinator).
# usage: tools/pubsync.sh <export-checkout-dir>
# It excludes: log/, work/data/, PDFs and extracted paper text, strategy memos, GLOSSARY.local.md and
# local settings. It strips the plan/cost paragraph from AGENTS.md/COORDINATOR.md and replaces local paths.
# It does not commit or push: review `git diff --stat` in the checkout first.
set -euo pipefail
SRC="$(cd "$(dirname "$0")/.." && pwd)"
DST="$1"
[ -d "$DST/.git" ] || { echo "not a git checkout: $DST"; exit 1; }
EXTRA=""; for d in skills .agents .github p; do [ -e "$SRC/$d" ] && EXTRA="$EXTRA $SRC/$d"; done
rsync -a --delete --max-size=5m \
  --exclude .git --exclude .claude --exclude .claims --exclude .playwright-mcp \
  --exclude log --exclude 'work/data' --exclude 'work/kg/raw' --exclude 'work/corpus/INDEX.jsonl' --exclude 'work/corpus/*.sqlite*' --exclude 'work/corpus/seen.jsonl' --exclude 'work/corpus/snow.json' --exclude 'work/corpus/triage.json' --exclude 'work/corpus/fresh_state.json' --exclude '*.lock' --exclude 'work/corpus/stacks_cards.jsonl' --exclude 'work/ternary-nbr/pool*.json' --exclude 'work/ternary-nbr/*.json.log' --exclude 'work/critic-anton-bounds/src' --exclude '*.pdf' --exclude 'work/library/*/text*.txt' \
  --exclude 'GLOSSARY.local.md' --exclude '__pycache__' --exclude '.DS_Store' \
  --exclude 'work/*strategy*' --exclude 'work/*memo*' --exclude 'work/anton-platform-suggestions.md' --exclude 'work/ultra-decision.md' --exclude 'work/review-*' \
  --exclude 'principia.toml' --exclude '.venv' --exclude '.pytest_cache' --exclude '*.egg-info' \
  "$SRC/AGENTS.md" "$SRC/CLAUDE.md" "$SRC/COORDINATOR.md" "$SRC/BACKLOG.md" "$SRC/WORKER.md" "$SRC/NOTES.md" "$SRC/LINES.md" "$SRC/tools" "$SRC/work" \
  "$SRC/README.md" "$SRC/LICENSE" "$SRC/LICENSE-docs" "$SRC/docs" "$SRC/principia" "$SRC/principia.py" "$SRC/pyproject.toml" "$SRC/principia.example.toml" "$SRC/tests" $EXTRA "$DST/"
# rsync --delete never removes files that are excluded, so a file exported before its exclude existed stays forever:
# delete anything private that is already in the export (full text, caches, local state)
rm -rf "$DST/log" "$DST/work/data" "$DST/work/kg/raw"
find "$DST/work" \( -path '*/library/*/text*.txt' -o -name '*.pdf' -o -name '*.sqlite*' -o -name '*.lock' -o -name 'INDEX.jsonl' \
  -o -name 'seen.jsonl' -o -name 'snow.json' -o -name 'triage.json' -o -name 'fresh_state.json' -o -name 'stacks_cards.jsonl' \) -print -delete | sed 's/^/removed private: /'
# Claude Code reads .claude/skills; .claude itself stays private, so add only the skill symlink
[ -e "$SRC/skills/principia-cli" ] && mkdir -p "$DST/.claude/skills" && ln -sfn ../../skills/principia-cli "$DST/.claude/skills/principia-cli"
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
# privacy check: no email or credentials (captured first: under pipefail a SIGPIPE from head made the old `if` pipeline
# fail silently). The user's address is checked everywhere; "oauth"/"secret" skip paper metadata, where they are ordinary words.
HITS="$(cd "$DST" && { rg -n -i 'akmanalp\.com' . -g '!.git' -g '!tools/pubsync.sh' || true
           rg -n -i 'oauth|\bsecret\b' . -g '!.git' -g '!tools/pubsync.sh' -g '!**/test_lit*.py' -g '!**/lit_common.py' -g '!work/corpus/**' -g '!work/library/**' -g '!work/lit-design/**' || true; } \
         | rg -v 'secrets file|\.secret file|secrets\.env' || true)"
if [ -n "$HITS" ]; then printf '%s\n' "$HITS" | head -5 | cut -c1-200; echo "PRIVACY CHECK HIT: review before pushing"; exit 2; fi
# real key values from the local secrets file must never appear in the export (values are never printed)
SEC="$HOME/.config/principia/secrets.env"
if [ -f "$SEC" ]; then
  KV="$(mktemp)"; sed -n 's/^export [A-Za-z_]*=//p; s/^[A-Za-z_]*=//p' "$SEC" | tr -d "\"'" | awk 'length($0)>=12' > "$KV"
  if [ -s "$KV" ] && grep -rqF -f "$KV" "$DST" --exclude-dir=.git; then rm -f "$KV"; echo "PRIVACY CHECK HIT: a secrets.env value is in the export"; exit 3; fi
  rm -f "$KV"
fi
echo "synced to $DST"
