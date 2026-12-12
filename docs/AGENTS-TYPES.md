# Agent types (`.claude/agents/`)

Four custom subagent types. Source: work/review-agents/TAXONOMY.md (which proposed ten; the user chose four).
Spawn with `subagent_type: "<name>"`; the brief follows docs/SPAWN-TEMPLATE.md. The file body holds the standing rules, so the brief can stay short.

| Type | Use when | Model, effort | Cache | Isolation |
|---|---|---|---|---|
| `lean` | Lean landing, resubmit, formalizing a precise statement | opus, medium (brief raises to high for a new proof) | 1h (waits on the build server) | none |
| `research` | Thinking runs; the brief names a MODE: jump/moonshot, critic, scout, strategist, synthesis, blind, audit | fable, high | 5m (default) | none |
| `lit` | Literature search, library summaries, "is this known?" | sonnet (brief may ask for Fable on synthesis-heavy runs) | 5m | none |
| `tooling` | Changes to principia/ CLI, watchers, hooks, tests, docs | sonnet, medium | 5m | worktree (commits on its branch, never pushes) |

- `research` bodies encode Tier 0 always, Tier 1 for jump/scout, and the blind and audit rules. The brief still supplies facts, the sealed file path, and the stop condition.
- Per-spawn overrides win over the file: the Agent tool's `model` and `effort` parameters apply to one spawn.
- The old general-purpose spawn (full brief inline, WORKER.md read by the worker) still works; use it for odd cases.
- Precedence of cache settings: environment variables and `subagentPromptCacheTtl` override frontmatter, so leave them unset (TAXONOMY.md section 4). A frontmatter `1h` is ignored while the subscription runs on usage credits.

## Frontmatter verified (code.claude.com/docs/en/sub-agents, 12 Dec 2026)

Used and verified: `name`, `description` (the only required fields), `model` (`sonnet`, `opus`, `haiku`, `fable`, a full model ID, or `inherit`), `effort` (`low`, `medium`, `high`, `xhigh`, `max`; levels depend on the model), `isolation` (`worktree` only), and `experimental.cacheTtl` (`5m` or `1h`, inside the `experimental` map, v2.1.248+). Also verified but not used: `tools`, `disallowedTools`, `maxTurns`, `permissionMode`, `skills`, `memory`, `background`, `omitClaudeMd`, `color`. Unknown or misspelt fields are ignored silently, so a typo would not be reported. Not fetched: the last 13k characters of the sub-agents page, and the prompt-caching page (its content is taken from TAXONOMY.md, verified there on 12 Dec). `maxTurns` is left out deliberately so a stop is decided by the brief's budget.
