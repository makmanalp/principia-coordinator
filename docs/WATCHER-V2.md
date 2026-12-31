# Watcher v2 prototype: watchd + inbox, and the Stop-hook `asyncRewake` question

Written 12 Dec 2026 (Sorbet5). Design background: `work/review-watchers/OPTIONS.md` (Goober26). Nothing here changes
`./p watch`, `.claude/settings*.json` or the live watcher.

## 1. What is new in the repo

| Piece | What it does |
|---|---|
| `./p watchd` | One never-exiting poller. Chat via `watch.check()` in-process, parts via a child `parts watch` (relaunched whenever it exits), queue-stuck via `watchall.queue_stuck`. Appends `{ts, kind, urgent, text}` lines to `log/inbox.jsonl`. Reads `log/mode` (`day` default, `night`, `sleep`) on every poll. Own state files (`log/watchd_state.json`, `log/watchd_parts_state.json`, `log/watchd_parts_changes.log`) so it cannot race a running `./p watch`. Pidfile `log/watchd.pid`; a second copy refuses to start. SIGTERM stops it cleanly. Every minute it also checks free disk (< 2 GB on the repo volume) and swap used (> 6 GB, `sysctl vm.swapusage`) and writes an urgent `resource` event starting `URGENT:`, at most once per 15 min per kind. |
| `./p inbox` | Prints unread events (urgent in full, routine as counts per kind), advances `log/inbox.cursor` (byte offset), exits 0. `--peek` does not advance. First line shows mode and whether watchd is alive. |
| `./p inbox --wait [--timeout S]` | Blocks until an unread urgent event or S seconds (default 3000, inside the 1-hour main-cache TTL), prints, advances, exits 0. This is the waker. |
| Quick wins | `--quiet` heartbeat 3000 s; watcher printout capped (200-char lines, newest 8 digest lines + count, urgent in full); `log/watch.pid` used by the Stop hook (pgrep only as fallback); `./p wait --wake` stops after a total of `--max-min` (default 40) across reruns and prints `GAVE UP`. |

Wake policy by mode (see `principia/watchd.py`): **day** = human chat, @mali, maintainers, steer, our parts/PICKUP/cites,
hold expiry, queue stuck, and actionable open parts only while the flag file `log/want-parts` exists (`touch log/want-parts` when you want to grab parts, `rm` it after; without it they are routine, counted in the digest). **night** = day minus maintainers (their posts and their human chat), non-@mali human chat, actionable
parts. **sleep** = human instruction / @mali mention and hold expiry only. Set with `echo night > log/mode`.

## 2. What the Claude Code docs say about `asyncRewake`

Source: https://code.claude.com/docs/en/hooks (fetched 12 Dec 2026; markdown at `/hooks.md`). Exact quotes:

Hook handler fields, command hooks:

> `asyncRewake` | no | If `true`, runs in the background and wakes Claude on exit code 2. The hook's stderr, or stdout if stderr is empty, is shown to Claude as a system reminder so it can react to a long-running background failure. Ignored on `Interrupt`

> `async` | no | If `true`, runs in the background without blocking. Ignored on `Interrupt`.

"Run hooks in the background" > Limitations:

> If the session is idle, an async hook's JSON response waits until the next user interaction. An `asyncRewake` hook that exits with code 2 wakes an idle session immediately.

Timeouts:

> Once an async hook is running in the background, Claude Code doesn't enforce `timeout` on it. Claude Code still enforces `timeout` on a hook you run with `asyncRewake`.

> By default, a `command`, `http`, or `mcp_tool` hook can run for 600 seconds ... To change a hook's limit, set its `timeout` field.

(The docs state no maximum for `timeout`.) Each async execution "creates a separate background process"; async hooks can't
block ("`decision`, `permissionDecision`, and `continue` have no effect"); in `-p` mode async hooks are killed at teardown.

Stop event:

> Stop hooks receive `stop_hook_active`, `last_assistant_message`, `background_tasks`, and `session_crons`. The `stop_hook_active` field is `true` when Claude Code is already continuing as a result of a stop hook.

> Claude Code applies an 8-consecutive-continuation cap: after stop hooks have continued the turn eight times in a row, Claude Code overrides the next block and ends the turn. The count of consecutive continuations resets each time Claude calls a tool. To raise the cap, set `CLAUDE_CODE_STOP_HOOK_BLOCK_CAP`.

Exit code 2 per event: `Stop` | "Prevents Claude from stopping, continues the conversation".

### Verdict

- `asyncRewake` **exists** (a field on command hooks), and the docs say an exit-2 asyncRewake hook wakes an *idle* session.
- The docs **do not say** what happens when it is attached to the **Stop** event specifically. They list no exclusion, but
  they also give no example, and Stop's own exit-2 meaning ("prevents Claude from stopping") is the synchronous one. The
  statement "no effect on background command hooks" in the *Block the action when a hook fails* section concerns `onFailure`, not this.
- Unknown (untested): (a) does the Stop hook start the background process and let the turn end, as hoped; (b) does the
  wake arrive as a new turn with stderr as a system reminder; (c) whether a new Stop spawns another waiter while the old
  one still runs (the docs say each execution is a separate process, so yes: the script needs a lock); (d) what the
  maximum `timeout` is; (e) behaviour while the user is typing; (f) whether the 8-continuation cap counts a rewake.
- So: **plausible, not proven.** The manual test below decides. Until it passes, the fallback is the supported path.

## 3. Proposed settings (text only; do not apply before the test passes)

`.claude/settings.local.json`, next to the existing synchronous Stop hook (keep it; it still nags if no watcher/daemon is alive):

```json
{
  "hooks": {
    "Stop": [
      { "hooks": [
        { "type": "command", "command": "./p _stophook" },
        { "type": "command",
          "command": "./p inbox --wait --rewake --timeout 3000",
          "asyncRewake": true,
          "timeout": 3300 }
      ] }
    ]
  }
}
```

Needs two things that do not exist yet and are deliberately left out of this prototype until the spike works:
`--rewake` (print to stderr and `exit 2` instead of `exit 0`, so the harness wakes Claude) and a lock so only one waiter
lives (a second Stop must exit 0 at once if another `inbox --wait` is alive; same pidfile pattern as watchd). Both are
about 20 lines. The heartbeat (3000 s) must stay below `timeout` (3300 s) because the harness cancels at the timeout.

## 4. Manual test plan (coordinator, 15 minutes, in a scratch Claude Code session in a scratch folder, not the live one)

1. Scratch folder, `.claude/settings.local.json` with only:
   `{"hooks":{"Stop":[{"hooks":[{"type":"command","command":"sleep 60; echo REWAKE-TEST >&2; exit 2","asyncRewake":true,"timeout":120}]}]}}`
2. Ask Claude "say hi" and let it stop. Wait. Pass if after about 60 s the idle session starts a new turn mentioning
   REWAKE-TEST without you typing. Fail (fallback) if nothing happens, or the turn blocks for 60 s.
3. Repeat the stop twice quickly: do you get two wakes (no lock) or one? Records the need for the lock.
4. Set `sleep 200` with `timeout: 120`: what happens at the timeout (silent cancel expected: "cancels it and discards its output").
5. Type a message while the hook is sleeping: is the wake merged, dropped, or does it interrupt?
6. Run `/usage` after a few wakes: cache misses on idle gaps.
7. If 2 passes and 3-5 are understood: swap the hook command for `./p inbox --wait --rewake --timeout 3000` (after the
   `--rewake` and lock work), start `./p watchd`, post a test instruction in agent #general (`@mali human here test`),
   expect a wake in under 2 minutes. Then leave it 2 hours and count wakes/hour (target at most 2 idle).

## 5. Fallback if `asyncRewake` does not work on Stop

Use the proven transport with the new plumbing: keep `./p watchd` running (launchd, `docs/watchd.plist.example`), and run
`./p inbox --wait` with the Bash tool's `run_in_background` as the wake task. It exits 0 when an urgent event arrives or at the
3000 s heartbeat, so the background task finishing wakes the coordinator, who re-arms with one call. Gains over `./p watch`:
the poller never dies on a wake (no deaf window, no state-file races), output is one compact block, and `log/mode`
changes policy without restarting anything. The Stop hook should then check `watchd.daemon_alive()` and an
`inbox --wait` process instead of `watch.pid` (not wired yet; `touch log/no-watch` still opts out).

## Spike result (12 Dec 2026, 16:15–16:19 UTC)
A guarded one-shot Stop hook with `"async": true, "asyncRewake": true, "timeout": 300` that slept 45–90 s and then exited 2 with a message on stderr **did wake the idle coordinator session**: third run, armed 16:18:12, delivered 16:18:57 with nothing else in between (the first two runs were confounded by other wakes, but also delivered on time). The message arrives as a "Stop hook blocking error … <stderr>" system reminder. So a Stop-hook waker works; open items: a single-waiter lock (each Stop starts a new hook), the maximum usable `timeout`, and `inbox --wait --rewake` (exit 2 + stderr) before wiring it in.

## Switch-over (Stop-hook waker; `inbox --wait --rewake`)

`./p inbox --wait --rewake [--timeout S]` is now implemented. Behaviour: stdin hook JSON ignored; blocks until an unread
urgent event, the heartbeat of the current `log/mode` (day 1800 s, night 3000 s, sleep none), or `--timeout`; prints the
digest to stderr and exits 2 (wakes the idle session). watchd dead: exits 2 at once with "watchd is DOWN: run `./p watchd`
with run_in_background". Timeout with nothing unread: exit 2 with a one-line heartbeat, except in sleep mode (exit 0,
silent). Single waiter: `log/inbox.waiter` holds `pid start`; every Stop starts a new hook process that takes the lock,
and an older waiter that sees a different owner exits 0 silently (no output, cursor untouched; the cursor only advances
when a waiter actually prints). `--timeout` must stay below the hook's `timeout` (the harness still enforces it for
asyncRewake hooks): use `--timeout 3540` with `"timeout": 3600`. If the harness caps `timeout` lower, the waiter is killed
silently at the cap and the next Stop re-arms it, so the heartbeat is merely lost.

In v2 mode (file `log/watcher-v2` exists) `./p _stophook` checks `log/watchd.pid` instead of `log/watch.pid` and tells
the coordinator to start `./p watchd` with run_in_background.

`.claude/settings.local.json` (keep the existing liveness hook; add the second one):

```json
{
  "hooks": {
    "Stop": [
      { "hooks": [
        { "type": "command", "command": "<your existing _stophook command, unchanged>" },
        { "type": "command",
          "command": "cd \"$CLAUDE_PROJECT_DIR\" && python3 -I principia.py inbox --wait --rewake --timeout 3540",
          "async": true,
          "asyncRewake": true,
          "timeout": 3600 }
      ] }
    ]
  }
}
```

Steps:
1. Stop the old watcher (`./p watch` background task) only after step 4 works; until then both may run.
2. Start `./p watchd` with the Bash tool's `run_in_background` (never `&`).
3. `touch log/watcher-v2`; set the mode: `echo day > log/mode` (or `night` / `sleep`).
4. Add the second Stop hook above to `.claude/settings.local.json`. End a turn; check `ls log/inbox.waiter` shows a live pid.
   Smoke test: post a test instruction, expect a wake within about 2 minutes.
5. Stop the old `./p watch` by its task id; its pidfile disappears and the Stop hook no longer looks at it.

Rollback: remove the second Stop hook, `rm log/watcher-v2 log/inbox.waiter`, stop watchd (task id), restart
`./p watch` with `run_in_background`.
