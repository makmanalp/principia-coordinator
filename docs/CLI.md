# The `principia` CLI

The map of commands (what to reach for, with the most-used switches) is the **principia-cli skill**:
`skills/principia-cli/SKILL.md` (Claude Code and Codex load it from `.claude/skills/` and `.agents/skills/`). For any
command's full options: `./p <cmd> --help`; the list: `./p --help`.

- Launcher: `./p` (a 3-line wrapper for `python3 -I principia.py`), or `.venv/bin/principia` after `pip install -e .`. Config: `principia.toml` (gitignored; copy `principia.example.toml`).
- Tests: `.venv/bin/python -m pytest -q` (`-m "not slow"` fast loop, `-m <category>` per area, `-m network` live tests; see tests/README.md).
- Controls input formats, map/reduce flags and a worked example: `skills/principia-cli/controls-reference.md`.
- Forests: `principia/affine/README.md`. Literature sources: `docs/LIT-SOURCES.md` (what each holds, keys), `docs/LIT-SEARCH.md` (searching well). Terminology: `docs/ROSETTA.md`.
- Prior-art sweep (new notes vs the local corpus): `./p prior --sweep --since-last`; procedure `docs/PRIOR-SWEEP.md`.
- Public export: `./p pubsync <dir>` syncs; `./p pub "msg"` syncs, commits (the export checkout's own author) and pushes, one line, refusing on any check hit (dir: `--dir`, `PRINCIPIA_EXPORT_DIR`, `[paths] export_dir`). The forbidden-path and privacy scan is `tools/pubcheck.sh`, shared with the export's pre-commit hook (`tools/install_export_hooks.sh <dir>`, re-run after changing the scan). `tools/sparse.sh code|lit|kg|research|off` narrows a tooling worktree.
