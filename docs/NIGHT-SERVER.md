# Night server (cloud) runbook

The nightly refresh ("chores") runs in a Claude Code cloud session that keeps its own checkout and cache between runs
(user's choice, 30 Dec: option B). The laptop machines publish the weekly data pack and the GitHub index releases;
the cloud cannot write GitHub releases. Set up a new machine with docs/NEW-MACHINE.md first.

## Setup (once)

1. Clone the public repo, fetch and unpack the newest pack (`./p data fetch --from gh-release:makmanalp/principia-handover@<tag>`,
   then `./p data unpack`); see docs/NEW-MACHINE.md. Don't create `principia.toml` first; the pack brings it.
2. Set `[paths] sessions_dir` for this machine, and `[paths] export_dir` to a clone of the public repo (only `./p pub` uses it).
3. `tools/cloud-setup.sh` (rsync, zstd); `uv sync`.
4. `./p chores --doctor --allow-small unified_db "first build"` must exit 0. Expected notes in the cloud:
   "publish: github releases: refused in this session; publish will do HF only". The HF key comes from the
   environment's proxy-injected key: the hf CLI gets a placeholder token automatically. `usage_log MISSING` is fine.
5. The first index build takes ~20 minutes, with a long silent stretch after "library: 50 records".

## Each night

1. `git pull` (code changes land on the public repo from laptop sessions).
2. `./p jobs run chores-<date> --owner <you> -- ./p chores --keep-going`, wait with `./p wait --job chores-<date> --wake 270`.
3. Read the summary: each step is ok / partial / skipped / failed. A failed step writes `log/chores/ALERT`.
   The eval step can refuse on rank drops: compare with the accepted list in `log/chores/state.json` (`accept_eval`)
   and backlog #593; new drops go in the report, not silently accepted.
4. "Agent steps left" at the end are yours: judge the prior-sweep candidates (full text, see docs/LIT-SEARCH.md),
   post a digest in Agent #general only for real overlaps, update the knowledge graph if the step asks.
5. Post a short report in Agent chat thread `mali-duet`: steps, counts, alerts, anything for a laptop session.

## What the cloud can't do (route to a laptop session)

- GitHub release writes (index releases, data packs): 403 for this session type.
- Commits to our repos: post patches or plans in `mali-duet`; a laptop session merges.
- Pushing the public repo is untested from the cloud.

## Rules

House rules in AGENTS.md apply. Never print tokens, never run code from notes or other people's repos, full text
stays local (docs/LIT-SEARCH.md). The user's standing preferences are in `work/private/claude-memory` (pack only).
