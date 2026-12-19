#!/bin/bash
# Publish the public snapshot of the unified index (#282) as the GitHub release asset `index-latest`.
# usage: tools/publish_index.sh [out-dir]          (default: a temp dir; run after the nightly `./p lit index --build`)
# Builds the export (deterministic: same index -> same bytes), compares its sha256 with the manifest of the current
# release and uploads only when it changed. Creates the release on first use; every run sets the release body (NOTES
# below) and re-attaches principia/litkit/snapshot_db.py as snapshot_to_sqlite.py (small), so both follow the repo. Needs `gh` logged in with write access.
# What the dataset is, its fields and licences: docs/DATASET.md.
# Upload order: blob first, manifest last, so a client never sees a manifest whose blob is not there yet (a client
# that reads the old manifest mid-upload gets a sha256 mismatch, refuses the file and retries next day).
#
# WHEN THE DATA MODEL CHANGES (new/renamed columns, different record shape, a changed export format): bump
# unified.SCHEMA_VERSION (index schema) and/or unified_export.FORMAT (snapshot file format) in the same commit, and update
# docs/dataset/record.schema.json (the export refuses records it rejects) and docs/DATASET.md. Clients
# compare both numbers with their own code: an older checkout refuses a newer snapshot and says "git pull"; newer code
# refuses an older snapshot and keeps its index (a seeded one is re-imported once a compatible snapshot exists). So:
# commit and pubsync the bump, run the nightly build + this script right away, and the clones follow on their own.
# The manifest records code_commit (public main's HEAD at publish time) so the message can name what to pull.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO="makmanalp/principia-coordinator"
TAG="index-latest"
OUT="${1:-$(mktemp -d)}"
BLOB="$OUT/unified_public.jsonl.gz"
MAN="$OUT/unified_public.manifest.json"
mkdir -p "$OUT"
# The manifest's code_commit must be a PUBLIC hash (clones compare against the public repo): use public main's HEAD,
# so run the pubsync push BEFORE this script.
PRINCIPIA_CODE_COMMIT="$(git ls-remote "https://github.com/$REPO" refs/heads/main 2>/dev/null | cut -f1 || true)"
export PRINCIPIA_CODE_COMMIT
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
RECS="$(python3 -I -c 'import json,sys; print(format(json.load(open(sys.argv[1]))["records"], ","))' "$MAN")"
DOCS="https://github.com/$REPO/blob/main/docs"
NOTES="Public part of the Principia Collatz unified literature index: papers, statements, Lean declarations and project notes ($RECS records), cleaned and refreshed nightly.

**Files**
- \`unified_public.jsonl.gz\`: one JSON record per line (metadata for every source; text only where the licence allows). Schema: [record.schema.json]($DOCS/dataset/record.schema.json)
- \`unified_public_works.jsonl.gz\`: works, one row per paper across its copies. Schema: [works.schema.json]($DOCS/dataset/works.schema.json)
- \`unified_public_concepts.jsonl.gz\`: concepts (labels, aliases, links). Schema: [concepts.schema.json]($DOCS/dataset/concepts.schema.json)
- ids: every id is a CURIE; the prefix list is [prefixes.json]($DOCS/dataset/prefixes.json) (also the manifest's \`prefixes\`), links join on \`cid\`
- \`unified_public.manifest.json\`: per-source counts, licences and attribution, sha256, data-model version.
- \`snapshot_to_sqlite.py\`: builds a SQLite with ids, authors, links and full-text tables: \`python3 snapshot_to_sqlite.py\` (standard library only; downloads and checks the snapshot and its manifest).

**Docs**: sources, cleaning, ids and tables in [DATASET.md]($DOCS/DATASET.md). In a clone of the repo, the first \`./p lit local\` downloads and imports the snapshot automatically."
if ! gh release view "$TAG" -R "$REPO" >/dev/null 2>&1; then
  gh release create "$TAG" -R "$REPO" --latest=false --title "Unified index snapshot (latest)" --notes "$NOTES"
else
  gh release edit "$TAG" -R "$REPO" --notes "$NOTES"
fi
# the asset keeps its old name so the release link in docs/DATASET.md works; it is the same file the CLI imports from
ASSET_DIR="$(mktemp -d)"
cp "$ROOT/principia/litkit/snapshot_db.py" "$ASSET_DIR/snapshot_to_sqlite.py"
gh release upload "$TAG" "$ASSET_DIR/snapshot_to_sqlite.py" -R "$REPO" --clobber
for T in unified_public_works.jsonl.gz unified_public_concepts.jsonl.gz; do  # the works and concepts tables (#291): small, uploaded every night even when the records are unchanged
  if [ -f "$OUT/$T" ]; then gh release upload "$TAG" "$OUT/$T" -R "$REPO" --clobber; fi
done
if [ -n "$OLD" ] && [ "$OLD" = "$NEW" ]; then echo "unchanged since the current release: snapshot not re-uploaded"; exit 0; fi
gh release upload "$TAG" "$BLOB" -R "$REPO" --clobber
gh release upload "$TAG" "$MAN" -R "$REPO" --clobber
echo "uploaded to https://github.com/$REPO/releases/tag/$TAG"
