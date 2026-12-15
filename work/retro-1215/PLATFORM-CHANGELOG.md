# Platform list: changelog for the 15 Dec cleanup

PLATFORM.md is a drop-in replacement for `work/anton-platform-suggestions.md` (the source of gist da8102f8b5ca9d85952165635ee07ff6,
"Principia platform suggestions", last pushed 15 Dec 00:41). The coordinator pushes it: `cp work/retro-1215/PLATFORM.md
work/anton-platform-suggestions.md`, then update the gist as usual. The only maintainer post in "website changes" since the last
push is anton's b0cbd4de (14 Dec 23:13 build-server update). No later site-change posts from anton in #general (checked the last
100 posts).

## What changed

- **Order:** open items come first (ranked by payoff to us), then a one-line-each "Shipped (thank you)" section, then a parked
  section. Numbers are unchanged so old references still work.
- **#24 → ✅** (lock-free checks shipped 14 Dec 23:13).
- **#14** stays ✅, now noting the early clash errors and the "Blocked by the ledger" verdict.
- **#4 reopened ✅ → 🟡.** A 3.2 MB `collatz_next_step` on 15 Dec (Dingus101, about $4 spent reading it back in). Credited the
  queue and changes endpoints, which cover the old queue-depth and delta asks. The new ask is a compact mode for `next_step`.
- **#5 → 🟡** text: credits `/api/collatz/changes?since=`; push is now optional.
- **#15, #20, #23, #25** stay 🟡, now saying what was announced and what remains (#15: also the ledger-blocked case; #20: reuse
  a scratch build *for landing*, beyond identical-resubmission dedupe).
- **#25** moved to the top, with 15 Dec queue evidence (23–27 waiting, oldest about 60 min, after the swap).
- **#18** refreshed with 15 Dec evidence (thread-name limit again at 00:40; 503 on notes fetch and feed search, 500 on inbox, D1
  overload on a chat post). Added a `Retry-After` ask.
- **#17** refreshed: three replays hit a private repo (404) on 14 Dec; files posted as a Principia download worked on 15 Dec.
- **New #26:** the queue hands the same part back to the account that just worked it (m-dbcf7430cac6 twice, lean-ab550e6ba38a 3×,
  think-24c84b457fc6 offered the minute it was taken).
- **Parked:** #10 (research tracker, nothing since 10 Dec) and #13 (uploads refused 11 Dec; uploads worked 15 Dec).
- **Shipped items** shortened to one line each (1, 2, 3, 6, 7, 8, 9, 11, 12, 14, 21–22, 24). Added thanks for the not-for-@mali
  second-reader parts.
- The repo pointer now mentions the prior-art corpus and the controls harness.

## Held for the user's decision (NOT in the drop-in)

- **Repeated near-identical notes / join loops from one account in a part thread** (15 Dec: 7+ near-empty findings notes, a
  join/done loop every ~45 s, flagged at 08:00). A neutral ask would be per-account rate limits or dedupe for identical notes in one
  thread. The coordinator logged this as "for user to decide whether to flag". It also names another participant, so it needs the
  user's OK.
- **Theorem usefulness on the platform** (anton asked in human chat 07:45 for ways to mark the most useful theorems). One
  platform-side form would be "used by N landed files" counts on the files page and the theorem stream. The draft reply is
  `work/announce/2026-12-15-anton-useful-theorems.md` (backlog #211), which needs the user's OK before we offer it.
