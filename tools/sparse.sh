#!/bin/bash
# usage: tools/sparse.sh <code|lit|kg|research|off>   (run inside a git worktree)
# Narrow a worktree to the folders a tooling job needs (git sparse-checkout, cone mode off: gitignore-style patterns).
set -euo pipefail
case "${1:-}" in
  code) P='/principia
/tests
/site
/docs
/tools
/skills
/work/lit-design
/work/kg
/work/contacts2
/work/corpus/*.py
/work/corpus/README.md
/work/corpus/index_public.jsonl
/principia.example.toml
/principia.py
/p
/pyproject.toml
/AGENTS.md
/WORKER.md
/README.md';;
  lit) P='/principia
/tests
/site
/docs
/tools
/skills
/work/library
/work/lit-design
/work/corpus
/work/rosetta*
/principia.example.toml
/principia.py
/p
/pyproject.toml
/AGENTS.md
/WORKER.md
/README.md';;
  kg) P='/principia
/tests
/site
/docs
/tools
/skills
/work/kg
/work/library/INDEX.md
/principia.example.toml
/principia.py
/p
/pyproject.toml
/AGENTS.md
/WORKER.md
/README.md';;
  research) P='/principia
/docs
/tools
/skills
/work
/principia.example.toml
/principia.py
/p
/pyproject.toml
/AGENTS.md
/WORKER.md
/README.md
/NOTES.md
/BACKLOG.md
/LINES.md';;
  off) git sparse-checkout disable; echo "sparse-checkout off"; exit 0;;
  *) echo "usage: tools/sparse.sh <code|lit|kg|research|off>" >&2; exit 2;;
esac
git sparse-checkout init --no-cone >/dev/null 2>&1 || git sparse-checkout set --no-cone / >/dev/null
printf '%s\n' "$P" | git sparse-checkout set --no-cone --stdin
echo "sparse profile $1: $(git ls-files -t | grep -c '^H') files checked out, $(git ls-files -t | grep -c '^S' || true) hidden"
