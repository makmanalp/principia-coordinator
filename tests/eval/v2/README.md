# Eval v2: pooled, graded, tested

Why: `tests/eval/lit_queries.jsonl` (146 hand-written rows, MRR) is small and was written from the bugs it guards, so it cannot tell a real
improvement from noise. v2 adds (a) real agent queries from `log/lit_queries.jsonl`, (b) several rankers pooled so a new ranker is judged on
what it finds and not only on what the old one did, (c) graded 0-3 judgements, (d) nDCG@10 with a paired test and confidence intervals.
The old file stays untouched as a regression gate. Everything is `tools/lit_eval2.py` (stdlib; no command calls a model).

## Tiers (never mix them)
- **Gold**: hand-made `lit_queries.jsonl` rows (scope local/corpus, plain `expect`) + `gold_misses.jsonl` (mined misses a human confirmed).
  Truth = the expected record (grade 3). A change must not drop any gold row.
- **Silver**: model-judged pooled pairs (`qrels.jsonl`). Cheap and wide, but judge bias is real. A silver-only gain is **never reported as a
  win**; `compare` labels it `SILVER-ONLY (suggestive, not a win)`. A win needs a significant gold gain and no dropped gold row.

## The steps
```
python3 -I tools/lit_eval2.py sample            # log -> tests/eval/v2/sample.jsonl (clean, classify, stratify; fixed seed)
python3 -I tools/lit_eval2.py mine              # reformulation pairs -> log/lit_eval2/miss_candidates.jsonl (review; confirmed -> gold_misses.jsonl)
python3 -I tools/lit_eval2.py pool              # rankers x queries -> tests/eval/v2/pools.jsonl (system attribution; never shown to judges)
python3 -I tools/lit_eval2.py batches           # -> log/lit_eval2/batches/<qid>.json  (system-blind; LOCAL ONLY: abstracts, note text)
python3 -I tools/lit_eval2.py calibrate         # ~100 pairs -> log/lit_eval2/batches_calib/ (+ calibration_pairs.jsonl)
```
`sample`, `mine`, `pool` need the main index; run from any checkout (a worktree reads the main checkout's log and `unified.sqlite`).
Pools are deterministic for a given index build, so `batches` can be regenerated anywhere.

**Judging** (done by agents, not by the tool). Give a judge agent one batch file and `tests/eval/v2/RUBRIC.md`; it writes
`log/lit_eval2/judgments/<judge-id>/<qid>.json` (format in the rubric; judge id `<model>-<letter>`, e.g. `haiku-a`, `haiku-b`).
Plan: two independent cheap judges per batch, a stronger model on the disagreements.
```
python3 -I tools/lit_eval2.py validate          # every judge file against its batch
python3 -I tools/lit_eval2.py kappa             # weighted kappa per judge pair
python3 -I tools/lit_eval2.py adjudicate        # -> batches_adjudicate/: only items two judges differ on by 2+; adjudicator writes judgments/adjudicator/
python3 -I tools/lit_eval2.py collect           # -> tests/eval/v2/qrels.jsonl (grade, every judge's grade, split, date)
```
Consensus: equal -> that grade; differ by 1 -> the lower; differ by 2+ -> the adjudicator, else left out (counted as unresolved).

Id and known-item batches (`batches --kinds id,known_item`) show each record's `id` and external `ids` (arxiv, doi, ...), so a judge can tell whether the record IS the looked-up item. Those queries are re-judged by one judge `sonnet-r` (3 = is the item, 0 = not, 1-2 = related version); `collect` lets it replace the other judges for the queries it covers (`--rejudge ""` turns that off). A partial adjudicator file (disputed items only) is valid.
Judge identity is kept per grade in `qrels.jsonl`.

**Calibration sample** (is the cheap judge good enough?). `calibrate` picks ~100 pairs (whole queries, stratified by kind, fixed seed, never
C-set) that **every judge model we try** grades: `log/lit_eval2/judgments_calib/<judge-id>/<qid>.json`, same format.
```
python3 -I tools/lit_eval2.py run --system main --label main --out log/lit_eval2/run_main.json   # also --system bm25; regenerate BOTH on the same data before any `compare` (a run from older data shows spurious regressions; #319), ~3 min each
python3 -I tools/lit_eval2.py calib-report --human spotcheck_grades.json --runs log/lit_eval2/run_main.json log/lit_eval2/run_bm25.json
```
It prints kappa between models, human vs each model, and nDCG@10 of each run under each model's grades with whether the system order
changes when the cheaper model's grades replace the larger model's. The spot-check page puts these pairs first, so the human grades them.

**Spot-check by a human** (needs no judges: it never shows model grades).
```
python3 -I tools/lit_eval2.py spotcheck         # -> log/lit_eval2/spotcheck.html: open in a browser, keys 0-3, "Download my grades"
python3 -I tools/lit_eval2.py spotcheck-score spotcheck_grades.json   # human vs consensus and vs each judge
```

**Scoring a ranker**
```
python3 -I tools/lit_eval2.py run --label before --out before.json     # in the checkout under test; --system main|bm25|pop_*
python3 -I tools/lit_eval2.py run --label after  --out after.json      # after the change (or PRINCIPIA_UNIFIED_TUNE=... for a config)
python3 -I tools/lit_eval2.py report after.json
python3 -I tools/lit_eval2.py compare before.json after.json            # deltas, bootstrap CI, randomization p, VERDICT
```
Metrics: nDCG@10 (gain 2^g-1; ideal from all judged docs of the query), MRR and recall@5/10 (relevant = grade >= 2) for continuity.
Unjudged results count as 0, so a ranker that returns unjudged docs is penalised: read `judged@10` and top up judgments (new pairs from
`pool` on the new ranker) before trusting a delta. Queries with nothing relevant on record are skipped.

## The C set (frozen, no tuning run may look at it)
`split_of(query)`: C if the first byte of `sha1("c-set|" + normalised query)` is below 64 (25%); otherwise A or B by the parity of byte 1.
The split depends only on the query text, so it never moves as the sample grows. Rules: nobody tunes against C; `compare --per-query`
and spot-check pages never show C queries; C numbers appear only as one aggregate line. Look at C only to confirm a final change (once),
and say so in the report. The old file's A/B halves (`tools/lit_eval.py --half`) are unchanged.

## Growing the set
- A real miss found (an agent's reformulation, a complaint, a bug) -> add a gold row: `tests/eval/v2/gold_misses.jsonl`,
  `{"query": ..., "expect": ["title or id substring"], "note": ...}`. Fixed bugs also keep their `lit_queries.jsonl` row (house rule).
- Monthly: `sample` again (new queries only differ from the old; the existing qids and splits are stable), `pool`, `batches` for the new
  qids only (copy the new pool rows), judge, `collect`, then re-run the spot-check on a fresh 50 and the calibration report on a new 100.
- `mine` first: candidate (query, reformulation, what the second found) lines are a to-do list for gold review, not gold themselves.

## Caveats
Silver depends on the judge: that is why judge ids are stored, why disagreements go to a stronger model and a human grades a sample.
Query log: ~70% of its rows are test and eval runs (dropped by `clean_log`: junk, replays of regression queries, untagged same-second
bursts); the remaining real queries are few (~700 distinct), mostly Collatz topics, and written by agents (a different distribution from
a human's).
