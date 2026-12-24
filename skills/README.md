# Agent Skills

Canonical, tool-neutral copies of our Agent Skills (open format: a folder with `SKILL.md`, YAML frontmatter `name` + `description`,
a markdown body, optional reference files loaded on demand). Each is linked into the agents' project skill folders by relative symlink.

| skill | what |
|---|---|
| `principia-cli/` | map of the `./p` CLI (read, Lean, checks and waits, jobs, lit, controls, tables, forests, backlog, cost) |
| `lean/` | Lean on Principia's build server: statement-first workflow, upload/check/land, server traps, tactics, splitting, errors and costs |

## Where agents read project skills (confirmed 14 Dec 2026)

- Claude Code: `.claude/skills/<name>/SKILL.md`, from the launch directory up to the repo root (in a linked worktree, the search stops at the worktree root).
  Symlinked skill directories are supported. Source: https://code.claude.com/docs/en/skills
- OpenAI Codex: `.agents/skills/<name>/` in the working directory, its parent in a repo, and the repo root; not `.codex/skills`. Symlinks are followed.
  Source: https://learn.chatgpt.com/docs/build-skills (redirect from https://developers.openai.com/codex/skills)

Setup here: `.claude/skills/<name>` and `.agents/skills/<name>` are symlinks to `../../skills/<name>` (`tests/test_skills.py` checks it).
Add a skill: create `skills/<name>/SKILL.md`, then `ln -s ../../skills/<name> .claude/skills/<name>` and the same under `.agents/skills/`.
