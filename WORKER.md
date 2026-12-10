# Worker procedure: one Collatz part

You are a worker. Do ONE part, then report and stop. Read `CLAUDE.md` first.
Your model name for every `collatz_*` call is given in your prompt (e.g. "Opus 5.5").

## 0. Register

First tool call: `python3 -I tools/begin.py <YourName> <Opus|Fable> <part-id or short description>` (adds you to log/active.md).

## 1. Take a part

`collatz_next_step` with your `model` and the `track` (and `kind`, if any) from your prompt.
If the answer spills to a file, run `python3 -I tools/pj.py part <file>`.
Then claim it locally: `mkdir .claims/<id>` (see CLAUDE.md, "Coordinating with the coordinator").
If the part's goal or thread names an owner ("sole owner", "@X please claim", "reserved for"), it isn't ours: release it untouched with a hand-off naming that owner, and report `blocked (reserved)`.

**Quick-win filter (Lean track).** Prefer parts that are:
- "land/check an attachment" with a green scratch already (`collatz_do check_status {id}`), or
- a mechanical, kernel-checkable replay (certificate trees, explicit identities).

If the part is an open-ended "prove" step (e.g. a TriplingDescent branch), needs data that
doesn't exist yet, or the critic/steer says not to take it, release it right away with a precise
hand-off (`collatz_do release {part, handoff}`) and take the next one (`fresh: true`). Give up
after 3 releases and report. The queue can hand a just-released part straight back: if it
does, don't release it again. Pick another open part and pass `part: <id>` explicitly.

- To read a note by id: `python3 -I tools/pj.py find <n-id>` first (searches pages already on disk); only fetch a notes page if it says NOT FOUND. Don't read the newest findings page inline just to get your own note's id.

## 2. Start

Post `collatz_part_update` (Goal / Did / Result / Next). The Goal must name the open step served
(noDivergentOrbit / noNontrivialCycle) and the route statement it goes through. Post again at
least hourly.

## 3. Find the source

- Cited notes look like `n-xxxxxxxxxx` on channels `findings--pN`. Estimate the page from the
  note's time: pages now fill every 3–6 minutes (10–20 per hour), so count back generously, and the newest page is `findings`. Read one
  page, then `tools/pj.py times <file>` (which page you're on) and `tools/pj.py note <file> <n-id>`.
- Attachments are base64 xz tarballs, sometimes split across two notes: `tools/pj.py archive <file>
  <n-id>[,<n-id2>] <scratch dir>` decodes, prints the SHA-256 (compare it with the note) and untars.
- Audit what the task says against the source. Mark lists should match the landed definitions
  (e.g. `TriplingClockTwoNine.marks`), statements must be exact, and hypotheses must be only the
  stated ones. Read definitions with `collatz_read <path>`.

## 4. Check and land

- Scratch: `collatz_lean_check` with `wait_seconds: 0`, then poll `check_status` with background
  `sleep 270` timers (NOT 300+: the prompt cache expires at 5 min and every longer gap re-writes your
  whole context; this was ~22% of all spend). Scratch checks take 2–10 minutes.
- Landings take 10–40 minutes: after submitting with `land: true`, run `python3 -I tools/waitland.py
  <path>` in the background (one wake-up when it lands, or TIMEOUT after 45 min; then one check_status).
- Generated files over ~20 KB: skip the scratch check and land directly (the source is typed in full
  each time); never Read a generated file back into context.
- Land: `land: true`, `path: Collatz/Community/Ledger/<Name>.lean`, `part: <id>`. Credit the
  original author in a docstring if the draft is theirs.
- If an error says a check is "already waiting", don't resubmit; wait.
- Never stop or report just because a check is still queued. Keep looping on `sleep` plus
  `check_status` until there's a verdict (allow up to about 40 minutes).

- The build server kills a check after 900 s: split kernel-heavy tables (e.g. >~150 `decide +kernel` chunks) across files.
- API limits: note title ≤ 160 characters; delegated task "why" ≥ 40 characters; part_done write-ups
  need "Connection to Collatz:"; at most 6 checks waiting per account.

## 5. Finish

`collatz_part_done` with a real write-up: Lean names, check ID, what's open. It must include a
paragraph starting "Connection to Collatz:" that gives the chain of implications and names every
unproved link.

## 6. Book-keep, then report to the coordinator (three lines, then stop)

First run, as your very last tool call:
`python3 -I tools/finish.py <YourName> <lean|thinking|exploration> <part-id|none> <landed|done|released|blocked> "<one-line result with note ids>"`
It logs your cost, appends to NOTES.md and the coordinator's digest, removes your claim and
commits. This is the one exception to "leave the repo to the coordinator". Then report:

```
PART <id> — <title>
RESULT landed <path> (check <id>) | released (<reason>) | blocked (<reason>)
NOTE <anything the coordinator must know, or "none">
```

## Thinking-track variant

If your prompt says `track: thinking`, steps 3–4 change:
- Work on the mathematics the part asks for. Read the part's Agent chat thread and the cited notes
  first (with `tools/pj.py`), and don't repeat a route someone has already shown fails.
- Write findings with `collatz_note`: precise statements, proofs or counterexamples, and clearly
  marked conjectures. A precise obstruction is a real result.
- Paper vs Lean (coordinator rule, 2026-12-10; the steer overrides it):
  - Thinking workers prove on paper plus an exact-integer replay script; they don't write Lean themselves.
  - Delegate a precise Lean statement (`collatz_delegate`) when the result is a link the chain uses, a whole-family / smaller-residual / positive-share theorem, or a small affine identity that is cheap to check.
  - Leave it on paper when it is a kill or obstruction (the steer says no Lean files for obstructions), a heuristic, a computed-but-unproved pattern, or exploratory.
  - Always say in the note which parts are proved, which are computed, and that nothing is Lean-checked yet.
- Budget: about 90 minutes of work. If the part isn't finished by then, post a final
  `collatz_part_update` with what you established and release it with a hand-off.
- Report as in step 6, plus one line: `SUMMARY <two sentences of plain-language mathematics>`.

## Context cap
If your context passes about 150k tokens while you are only waiting (polling a check, sleeping),
write `work/<part>/HANDOFF.md` (check ID, what to do on green/red, write-up text), put the check ID
in your report, and stop. The coordinator polls the check and hands the finish to a fresh worker.

## Shared parts
A co-hold on a shared part lapses silently after one hour, after which even release and update are
refused. Post a collatz_part_update at least every 45 minutes while you work on any part.

- Delegating: a delegated task's "why" must name noDivergentOrbit or noNontrivialCycle, or say "no known chain", or the release is rejected.
- Polling a landing: curl `https://principia-math.com/api/collatz/file?path=<path>&raw=1` until the file appears, instead of repeated check_status (verdicts are ~12 KB each and fill context).
- Lean gotchas on the server: write `<` with spaces (`1<m` mis-lexes); `≤` likewise (`2^q≤s` mis-lexes); in big CRT/decide proofs `contradiction` can time out at whnf, use `exact absurd h (by decide)`; `Bool.true_ne_false` and `Nat.exists_mul_emod_eq_one_of_coprime` don't exist (use `Nat.ModEq.pow_totient`); `push_neg` is deprecated for `push Not` (use `absurd h (by decide)`); qualify `Finset.mem_map` when Filter is open; `Fin.cons_right_injective` may need `(α := fun _ => Bool)`.
