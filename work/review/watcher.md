# Review: platform client and watcher/inbox (Sorbet186, book of Mali)

Stage: 90%, running daily. Fast tests pass (74 in the watcher test files). The shape is right: one HTTP choke point, one daemon, an append-only inbox with a cursor, partial-line and truncation handling, and a tested superseded-waiter protocol. The risks below are all about the quiet failure modes.

One premise to correct: `_stophook` (principia/stophook.py:55-62) only checks that watchd is alive. Waking on urgent events is `inbox --wait --rewake` (inbox.py:115).

## 1. "Alive" means a pid exists, so a stalled or blind watchd looks healthy

- `watchd.daemon_alive()` (watchd.py:163) and `stophook.watcher_alive()` (stophook.py:33) check only that a pid exists. Nothing records the last successful poll.
- Today (18 Dec) `log/inbox.jsonl` holds 161 `error` events, all "HTTP Error 500". They are routine (urgent=false), so they show up only as a count in the `routine:` line of `inbox` output (inbox.py:75). A multi-hour D1 outage reads as "no news", which is the same output as a quiet afternoon.
- Failures with no signal at all:
  - Parts-watch fetch errors start with `PARTWATCH`, and `handle_parts_output` drops those lines (watchd.py:139-140).
  - `queue_stuck` returns None on error and the caller adds `except Exception: pass` (watchd.py:211-212, watchall.py:106).
  - A hung process (network call stuck, laptop slept) keeps its pid.
- Smallest fix, about 25 lines:
  1. In `main()` keep `last_ok = {"chat": t, "parts": t, "queue": t}`. Set each when that source succeeds. For chat, success means `check()` returned without a fetch-error line.
  2. Write `log/watchd.health.json` each loop with those times.
  3. Next to `check_resources` (once a minute), emit an urgent `stale` event if any source has been dark longer than about 15 minutes. Reuse the `_last_alert` rate limit.
  4. Add "chat ok 2 min ago, parts ok 40 min ago" to the first line of `render()` (inbox.py:66).
  5. Make `daemon_alive()` also require a fresh health file.
- Why: observability.md says "silence isn't health", and in section 6 that "A component that's dead is easy to detect. One that's slow, or failing some requests, or answering wrong, hides inside normal variation." The coordinator's whole sense of the world is this inbox, so "I can't currently see" must be loud and "nothing happened" must mean nothing happened. Breadcrumb: a dead-man's switch, which pages when the expected signal stops arriving.

## 2. The most important alert, hold expiry, is the one that fails silently

- `watch.expiring_holds` returns `[]` on any exception (watch.py:146-149). During a 500 storm, a hold that is about to lapse produces no warning. The warning is needed most then, because workers are also failing to post updates.
- Same pattern at watch.py:165-169 (`held_titles`, so our-part-thread digest flags vanish) and watch.py:189-190 (a whole thread skipped with `continue`).
- Smallest fix: let these functions append a `[hold check failed: <err>]` string to their output. `watchd.poll_chat` already turns non-`--- [` items into error events. That ties into finding 1: a failed hold check counts as the chat source not being ok.
- Why: "A failure that's caught and ignored... doesn't exist as far as your numbers are concerned" (observability.md, section 11). Catch narrowly and keep the cause. There are about 80 `except Exception: pass` or `return None` sites across these files. Don't audit them all. Fix the three on the wake path now, and make new code on that path follow the pattern.

## 3. The 500 errors don't say which URL failed, what the server said, or how often

- http.py:34-47 re-raises the bare `HTTPError`, so the message is "HTTP Error 500: Internal Server Error". The server's body, which is where "D1 overloaded" appears, is discarded. Which URL failed is lost too, and `fetch error agent` / `fetch error human` can't be told apart from a parts failure.
- Dedupe is defeated (watchd.py:122): `last_err` holds one string, but agent and human errors alternate, so every poll emits both. That is why 161 lines exist.
- Fix, two small edits:
  1. In `http.request`, when the final attempt raises an `HTTPError`, read `e.read()[:200]` before closing. Raise `urllib.error.HTTPError(url, e.code, f"{e.reason}: {body!r}", e.headers, None)` or a small subclass. Existing 404/304 handling stays untouched because they remain `HTTPError`.
  2. Dedupe by `{text: first_seen}` and emit one line per distinct error on first sight and then every 30 min with a count ("agent fetch has failed 12x since 14:02: HTTP 500 D1 overloaded").
- Why: "the lack of a descriptive error message is the worst" and "Include the value that was wrong" (observability.md, section 10). Body and URL turn "the platform is flaky" into something you can pass on.

## What's good, keep it

- http.py is a tiny choke point. It never sends cookies, retries only 5xx/429/network errors, lets 404/304 through, and has a test for each.
- The inbox protocol: single O_APPEND write per event, the reader only counts complete lines, the cursor is reset if the file shrank, and the cursor is written via tmp+rename. The waiter token takeover is simple and tested.
- Heartbeat and mode design: `watchd DEAD` appears on the first line of every inbox print, and the rewake exits 2 at once when watchd is down. That is the right instinct; finding 1 extends it from "process died" to "process is blind".
- Resource alerts (disk, swap) are rate-limited per kind. The whole poll is wrapped so one bad poll can't kill the daemon (watchd.py:203).
- Real incidents became code comments and tests (the 17 Dec missed human-chat post at watch.py:129, the 11 Dec deaf hour in the stophook docstring).

## Smaller notes

- inbox.py:46 re-reads the whole `inbox.jsonl` (4.4 MB, about 6.5k digest lines, never rotated) every 2 s per waiter. Use `open(...).seek(pos)` and read only the tail. Rotate the file monthly.
- The parts child is relaunched immediately when it exits (watchd.py:215-217). If it ever crashes at start, that is a 5-second respawn loop with an error event each time. Add a minimum 60 s between launches.
- watchd.py:216: the child's stdout pipe is not drained while it runs. It is fine for today's small output; `communicate` on exit would deadlock past 64 KB.
- watchall.py:104 hardcodes `https://principia-math.com/api/collatz/queue` instead of `api.build_queue()`, so it ignores config. waitland.py:196-206 retries a 500 for up to 45 min with no output; print one line after the 3rd failure.
- `touch log/no-watch` is a permanent silent opt-out. Have `inbox` print "no-watch set" in its first line so you can't forget it.
- Tests: there is nothing for the failure branches in `watchd.main` (poll raising, child crash) or for http.py error bodies. Add one test per fix above (the book: every fixed bug gets a test). Duplicate `pid_alive` in stophook.py:17 and watchd.py:153 can collapse to one.
- Big-company version, one line: per-source SLO dashboards plus paging on staleness. Here, one health file and one urgent line is enough.
