# The `principia` CLI

The map of commands (what to reach for, with the most-used switches) is the **principia-cli skill**:
`skills/principia-cli/SKILL.md` (Claude Code and Codex load it from `.claude/skills/` and `.agents/skills/`). For any
command's full options: `./p <cmd> --help`; the list: `./p --help`.


**Registry and front doors (backlog #377).** Every command is registered once (`principia/registry.py`; existing ones in
`principia/commands.py`, front doors in `principia/frontdoor.py`): `./p help` lists groups with one example, `./p <group> --help`
its verbs. Front doors wrap the existing scripts (nothing moved, flags pass through): `./p eval lit|prior|judge|check|baseline`
(lit_eval.py, prior_eval.py, lit_eval2.py; check = `--check`, baseline = `--update-baseline`), `./p index build|stats|publish|db`,
`./p search <q>` (= `lit all`), `./p fetch <n-id|m-id|lean:<stem>|doi:|arxiv:>`, `./p dev test|lint|hooks` (`-n 4`, never auto).
tests/test_cli_contract.py checks `--help` of every command and that each `./p ...` line in the docs names a real group/verb.

- Refresh cycle: `./p chores` (notes, papers, library, github, index, eval, publish, site, graph, prior, pack; resumable, `--dry-run` first); see the Chores section of the skill. New machine: `./p data pack|split|fetch|unpack|publish|status` and `./p chores --doctor` (step 0 of every run), docs/NEW-MACHINE.md.
- Launcher: `./p` (a 3-line wrapper for `python3 -I principia.py`), or `.venv/bin/principia` after `pip install -e .`. Config: `principia.toml` (gitignored; copy `principia.example.toml`).
- Tests: see tests/README.md.
- Controls input formats, map/reduce flags and a worked example: `skills/principia-cli/controls-reference.md`.
- Forests: `principia/affine/README.md`. Literature sources: `docs/LIT-SOURCES.md` (what each holds, keys), `docs/LIT-SEARCH.md` (searching well). Terminology: `docs/ROSETTA.md`.
- Prior-art sweep (new notes vs the local corpus): `./p prior --sweep --since-last`; procedure `docs/PRIOR-SWEEP.md`.
- Top notes: `./p notes top` lists the most-cited research notes (personalized PageRank over the note citations; same-author citations count 0.2, one author adds at most 3 citations' worth to a note; age-adjusted, `--raw` for the plain order). A listing for orientation, never a filter. `--write` refreshes `work/kg/top_notes.json` (metadata only). Parsing is shared with the KG build (`work/kg/notegraph.py`).
- Threads: `./p threads extract` finds lines of work (notes, parts and Lean landings that built on each other: citations, shared parts and part threads, receipts; Louvain with re-merge) in the local notes cache and KG snapshots, and writes `work/kg/threads.json` plus a top-20 digest `threads.md` (goal, contributors, Lean, spine, roots, open link, status open/no-go/landed). `--find ids` says which threads hold given notes or `L:<stem>`s. Not `./p lines` (research-line verdicts).
- Public export: `./p pubsync <dir>` syncs; `./p pub "msg"` syncs, commits (the export checkout's own author) and pushes, one line, refusing on any check hit; it fetches the export's remote first and refuses (restoring the checkout) if the sync would undo a change made on GitHub; `./p farmhand deploy [--dry-run]` (site/ to gh-pages, see site/README.md); `./p pub take <PR number> [--dry-run]` applies a pull request's commits with `git am --3way` to a new branch `pr-<N>` here (author kept, sensitive paths warned, nothing from the PR is run); every refusal or failure also writes one URGENT line to the watcher inbox (dir: `--dir`, `PRINCIPIA_EXPORT_DIR`, `[paths] export_dir`). The forbidden-path and privacy scan is `tools/pubcheck.sh`, shared with the export's pre-commit hook (`tools/install_export_hooks.sh <dir>`, re-run after changing the scan). `tools/sparse.sh code|lit|kg|research|off` narrows a tooling worktree.
