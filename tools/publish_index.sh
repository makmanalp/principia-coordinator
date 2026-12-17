#!/bin/bash
# Publish the public snapshot of the unified index (#282) as the GitHub release asset `index-latest`.
# usage: tools/publish_index.sh [out-dir]          (default: a temp dir; run after the nightly `./p lit index --build`)
# Builds the export (deterministic: same index -> same bytes), compares its sha256 with the manifest of the current
# release and uploads only when it changed. Creates the release on first use. Needs `gh` logged in with write access.
# Upload order: blob first, manifest last, so a client never sees a manifest whose blob is not there yet (a client
# that reads the old manifest mid-upload gets a sha256 mismatch, refuses the file and retries next day).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO="makmanalp/principia-coordinator"
TAG="index-latest"
OUT="${1:-$(mktemp -d)}"
BLOB="$OUT/unified_public.jsonl.gz"
MAN="$OUT/unified_public.manifest.json"
mkdir -p "$OUT"
"$ROOT/p" lit index --export-public "$BLOB"
sha() { python3 -I -c 'import json,sys; print(json.load(sys.stdin).get("sha256",""))'; }
NEW="$(sha < "$MAN")"
OLD="$(curl -sfL --max-time 30 "https://github.com/$REPO/releases/download/$TAG/unified_public.manifest.json" | sha 2>/dev/null || true)"
python3 -I - "$MAN" <<'EOF'
import json, sys
m = json.load(open(sys.argv[1]))
print(f"snapshot: {m['records']} records, {m['bytes'] / 1e6:.1f} MB gz, sha256 {m['sha256'][:12]}")
for s, v in m["sources"].items():
    print(f"  {s:10s} {v['records']:6d}")
EOF
if [ -n "$OLD" ] && [ "$OLD" = "$NEW" ]; then echo "unchanged since the current release: nothing uploaded"; exit 0; fi
if ! gh release view "$TAG" -R "$REPO" >/dev/null 2>&1; then
  gh release create "$TAG" -R "$REPO" --latest=false --title "Unified index snapshot (latest)" \
    --notes "Public part of the unified literature index, refreshed nightly. A fresh clone downloads it on first use of \`./p lit local\` / \`./p lit corpus\` (see docs/LIT-SEARCH.md, 'Fresh clone: the public snapshot'). Metadata for every source; content only where the licence allows; licences per source in unified_public.manifest.json."
fi
gh release upload "$TAG" "$BLOB" -R "$REPO" --clobber
gh release upload "$TAG" "$MAN" -R "$REPO" --clobber
echo "uploaded to https://github.com/$REPO/releases/tag/$TAG"
