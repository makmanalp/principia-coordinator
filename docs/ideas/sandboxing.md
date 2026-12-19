# Sandboxing Claude Code (notes for later, 19 Dec)

Probably not needed now: workers already run in worktrees under auto mode. Kept in case we run unattended with fewer prompts,
or want per-worker isolation. Source: the "Choose a sandbox environment" page of the Claude Code docs (code.claude.com/docs; pasted by the user 19 Dec), plus sandboxing.md there.

- **Sandboxed Bash tool** (`/sandbox`, Seatbelt on macOS, no install): restricts Bash/PowerShell/Monitor commands and their
  children (writes outside allowed folders, network). Read/Edit/WebFetch, MCP servers and hooks still run unconfined.
  One policy for the whole session: subagents share it; an agent file can't override it.
- **Sandbox runtime** (`npm i -g @anthropic-ai/sandbox-runtime`, then `srt claude`, beta): wraps the whole process, so file
  tools, MCP servers and hooks are inside too. Config `~/.srt-settings.json`; must allow writes to the project, `~/.claude`,
  `~/.claude.json`, `/private/tmp`; network to api.anthropic.com, claude.ai, platform.claude.com. Blocks `.git/hooks`,
  `.git/config`, `.claude/agents`, `.mcp.json` writes by default (our hook installer would need an exception).
  Could wrap only headless workers (`srt claude -p …`) to sandbox workers but not the coordinator.
- **Dev container / custom container / VM / cloud sessions**: full-environment boundaries; needed for
  `--dangerously-skip-permissions`, not for auto mode.
- Per-worker isolation we already have: `isolation: worktree` (own directory and branch), per-agent `tools` /
  `disallowedTools`, `permissionMode`, frontmatter hooks.
- Copy-on-write worktrees (APFS `cp -c` via a `WorktreeCreate` hook) would give each worker a private copy of the local data;
  see the 19 Dec option list in the coordinator log (#367): stale-by-design, so only for index-rebuild experiments, and only
  with disk to spare.
- Caveat from the docs: anyone who controls the commands Claude runs can get around the Bash sandbox; a session with network
  access can leak what it can read. Isolation doesn't change what is sent to the model.
