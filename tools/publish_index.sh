#!/bin/bash
# Publish the public snapshot of the unified index (#282) as a dated GitHub release `index-<YYYY-MM-DD>[.n]` plus the moving pointer `index-latest`.
# usage: tools/publish_index.sh [out-dir] [--allow-shrink SOURCE ...]          (default: a temp dir; run after the nightly `./p lit index --build`)
# Builds the export (deterministic: same index -> same bytes), compares its sha256 with the manifest of index-latest
# and uploads only when it changed. A changed snapshot gets version <FORMAT>.<YYYY-MM-DD>[.n] and a NEW release
# index-<YYYY-MM-DD>[.n] (tag created at the manifest's code_commit, never overwritten); then index-latest gets the
# same assets and its notes say which dated release it is. Every run refreshes index-latest's notes and
# snapshot_to_sqlite.py. The logic is in principia/index_release.py (tested with a mocked gh). Needs `gh` logged in.
# CODE GUARD: refuses (one line, nothing uploaded) when principia/ principia.py p tools tests docs/dataset have
# uncommitted changes, or when those paths change during the run (commits elsewhere are fine); the manifest records source_commit
# (private HEAD) and code_commit (public commit made by `./p pub`, which has the same guard). Data files are not checked.
# Order: commit, `./p pub "msg"`, nightly build, then this script.
# What the dataset is, its fields and licences: docs/DATASET.md.
# CLOUD SESSIONS may not write releases (principia/index_release.py releases_refused): the release and index-latest are
# skipped with a "skip github release" line and only the Hugging Face upload runs.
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
# Under `./p chores` (PRINCIPIA_CHORES_STEP set) a partial outcome is also said as one CHORES-STATUS line
# (principia/chores_status.py); the human lines stay as they are.
chores_status() { if [ -n "${PRINCIPIA_CHORES_STEP:-}" ]; then printf 'CHORES-STATUS {"status": "partial", "detail": "%s"}\n' "$1"; fi; }
# SHRINK GUARD (#593): refuses when a source lost more than 10% (and more than 50 records) vs index-latest's manifest;
# --allow-shrink SOURCE (repeatable, or "all") says the drop is intended.
OUTARG=""; ALLOW=()
while [ $# -gt 0 ]; do
  case "$1" in
    --allow-shrink) [ $# -ge 2 ] || { echo "publish_index: --allow-shrink needs a source"; exit 2; }; ALLOW+=(--allow-shrink "$2"); shift 2 ;;
    *) OUTARG="$1"; shift ;;
  esac
done
# Publishing identity (repo, HF dataset, site) lives in one table: principia/publish_config.py (env or principia.toml [publish]).
REPO="$(cd "$ROOT" && python3 -m principia.publish_config get repo)" || { echo "publish_index: cannot read principia/publish_config.py"; exit 1; }
TAG="index-latest"
OUT="${OUTARG:-$(mktemp -d)}"
MAN="$OUT/unified_public.manifest.json"
IR="$ROOT/principia/index_release.py"
mkdir -p "$OUT"
START_HEAD="$(python3 -I "$IR" guard)" || { echo "publish_index: $START_HEAD"; exit 1; }
# The manifest's code_commit must be a PUBLIC hash (clones compare against the public repo): use public main's HEAD,
# so run the pubsync push BEFORE this script.
PRINCIPIA_CODE_COMMIT="$(GIT_HTTP_LOW_SPEED_LIMIT=1 GIT_HTTP_LOW_SPEED_TIME=30 git ls-remote "https://github.com/$REPO" refs/heads/main 2>/dev/null | cut -f1 || true)"
export PRINCIPIA_CODE_COMMIT
read -r PRINCIPIA_INDEX_VERSION PRINCIPIA_INDEX_RELEASE < <(python3 -I "$IR" next "$REPO")
export PRINCIPIA_INDEX_VERSION PRINCIPIA_INDEX_RELEASE
"$ROOT/p" lit index --export-public "$OUT/unified_public.jsonl.gz"
# Only a real 404 means "first publish"; any other failure (timeout, DNS, 5xx) stops here, before anything is uploaded,
# so the shrink guard can never be skipped by a network blip.
python3 -I "$IR" old-manifest "$REPO" "$OUT/old.manifest.json" || exit 1
python3 -I - "$MAN" <<'EOF'
import json, os, sys
m = json.load(open(sys.argv[1]))
print(f"snapshot {m['version']}: {m['records']} records, {m['bytes'] / 1e6:.1f} MB gz, sha256 {m['sha256'][:12]}")
for s, v in m["sources"].items():
    print(f"  {s:10s} {v['records']:6d}")
if m.get("stale"):
    print("stale sources in this snapshot (last good rows kept): " + ", ".join(m["stale"]))
    if os.environ.get("PRINCIPIA_CHORES_STEP"):
        print("CHORES-STATUS " + json.dumps({"status": "partial", "detail": "stale source(s) in the snapshot: " + ", ".join(m["stale"])}))
EOF
python3 -I "$IR" publish "$OUT" "$REPO" "$START_HEAD" "$OUT/old.manifest.json" ${ALLOW[@]+"${ALLOW[@]}"}
# Hugging Face copy (#400): staged from this snapshot, uploaded with the version as commit message and tag; skipped when HF already has the
# version. A failure here never fails the release (the line says why; rerun: python3 -m principia.hf_upload "$OUT" "$OUT/old.manifest.json").
# When the release was skipped (cloud session), HF is the whole publish, so its failure fails the step.
(cd "$ROOT" && python3 -m principia.hf_upload "$OUT" "$OUT/old.manifest.json") || {
  if [ -f "$OUT/github_release_skipped" ]; then echo "publish_index: hf upload failed and the GitHub release was skipped: nothing was published"; exit 1; fi
  echo "publish_index: hf upload did not finish (see above)"; chores_status "GitHub release done, Hugging Face upload did not finish"; }
