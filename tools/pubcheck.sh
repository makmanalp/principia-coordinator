#!/bin/bash
# Safety scan of a public-export tree, shared by tools/pubsync.sh and tools/hooks/pre-commit-export.
# usage: tools/pubcheck.sh <dir>     exit 0 clean; 2 privacy hit; 3 secrets value; 4 forbidden path
# <dir> is a checkout or a copy of the staged tree (the hook checks out the index into a temp dir).
set -euo pipefail
DIR="$1"
[ -d "$DIR" ] || { echo "pubcheck: not a directory: $DIR" >&2; exit 1; }
# the python script scans paths and contents; its patterns live here and nowhere else
python3 -I - "$DIR" <<'PY'
import os, re, sys
root = sys.argv[1]
FORBID = [r"(^|/)log(/|$)", r"^work/data(/|$)", r"^work/kg/raw(/|$)", r"\.pdf$", r"\.sqlite", r"\.lock$",
          r"^work/library/[^/]+/text[^/]*\.txt$", r"^work/corpus/(INDEX\.jsonl|seen\.jsonl|snow\.json|triage\.json|fresh_state\.json|stacks_cards\.jsonl)$",
          r"(^|/)GLOSSARY\.local\.md$", r"^principia\.toml$", r"^\.claude/(?!skills/)", r"^\.claims(/|$)"]
FORBID = [re.compile(p) for p in FORBID]
MAIL = re.compile(r"akmanalp\." + "com", re.I)
WORDS = re.compile(r"\boauth|\bsecret\b", re.I)  # \b: "coauthor" is not a credential
WORDS_SKIP_PATH = re.compile(r"(^|/)(test_lit[^/]*\.py|lit_common\.py|test_lean_exact\.py|leanexact\.py)$|^work/(corpus|library|lit-design|lit)/")
LINE_OK = re.compile(r"secrets file|\.secret file|secrets\.env|distillable secret key|nombre secret")  # last two: real paper titles in the dataset
# files that hold these patterns themselves
SELF = {"tools/pubsync.sh", "tools/pubcheck.sh", "tools/install_export_hooks.sh", "tools/hooks/pre-commit-export"}
bad_paths, hits = [], []
for d, dirs, files in os.walk(root):
    dirs[:] = [x for x in dirs if x != ".git"]
    for f in files:
        full = os.path.join(d, f); rel = os.path.relpath(full, root)
        if any(p.search(rel) for p in FORBID):
            bad_paths.append(rel); continue
        if rel in SELF or os.path.islink(full):
            continue
        try:
            if os.path.getsize(full) > 5_000_000: continue
            data = open(full, "rb").read()
        except OSError:
            continue
        if b"\0" in data[:4096]: continue
        for n, line in enumerate(data.decode("utf-8", "replace").splitlines(), 1):
            if MAIL.search(line) or (WORDS.search(line) and not WORDS_SKIP_PATH.search(rel) and not LINE_OK.search(line)):
                hits.append(f"{rel}:{n}:{line[:200]}")
if bad_paths:
    for p in sorted(bad_paths)[:10]: print("forbidden path:", p)
    print("FORBIDDEN PATH: these must never be in the export"); sys.exit(4)
if hits:
    for h in hits[:5]: print(h)
    print("PRIVACY CHECK HIT: review before pushing"); sys.exit(2)
PY
# real key values from the local secrets file must never appear in the tree (values are never printed)
SEC="${PRINCIPIA_SECRETS_FILE:-$HOME/.config/principia/secrets.env}"
if [ -f "$SEC" ]; then
  KV="$(mktemp)"; sed -n 's/^export [A-Za-z0-9_]*=//p; s/^[A-Za-z0-9_]*=//p' "$SEC" | tr -d "\"'" | awk 'length($0)>=12' > "$KV"
  if [ -s "$KV" ] && grep -rqF -f "$KV" "$DIR" --exclude-dir=.git; then
    LOC="$(grep -rnF -f "$KV" "$DIR" --exclude-dir=.git | head -n 1 | cut -d: -f1,2 || true)"  # path:line only, never the value
    rm -f "$KV"; echo "secrets hit at ${LOC#"$DIR"/}"; echo "PRIVACY CHECK HIT: a secrets.env value is in the export"; exit 3
  fi
  rm -f "$KV"
fi
exit 0
