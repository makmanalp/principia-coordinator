# Prior-art sweep (procedure for the sweep worker, every few hours, Sonnet, about $1)

Goal: new project notes from ALL authors, checked against the local corpus; flag what is already in the literature.
A hit only says "someone should read the paper". Never claim novelty from a miss (the corpus is incomplete). `prior` is a beta first pass (docs/LIT-SEARCH.md "Prior-art scan"); close matches get a follow-up `./p lit local` / `lit all` before you post.

1. `./p prior --sweep --since-last` (state: `log/prior_sweep.json`; nothing is checked twice). It writes
   `log/prior_sweep_candidates.tsv` (note, author, title, score, best paper, link, why, 2nd paper) and prints the top 10.
   The sweep is incremental: after each note its candidate row is appended to the TSV and `log/prior_sweep.json`
   is rewritten atomically (done ids; `last` moves only when the run ends). If it dies or is stopped, run the same
   command again (`--resume` is the same flag spelled out; with `--since ISO` it also skips the done ids): done
   notes are skipped. Transient HTTP errors (5xx, 429, timeouts) are retried after 2, 5, 15, 40 s; a note that still
   fails is listed under `skipped` (id, reason) in the state file, the sweep goes on, and the next run retries it.
   Progress goes to stderr every 25 notes (done/total, elapsed, ETA).
   Options: `--min-score S` (default 30), `--authors all|others|mali`, `--since ISO`, `--out FILE`.
   Each note is ranked twice, raw and with project terms swapped for outside terms (`principia/jargon.py`, from `docs/ROSETTA.md`; only multi-word terms of Same/Special/Cousin rows), keeping the better score: TSV column `pass` = raw|jargon, `why` ends with the substitutions. `--jargon off` skips the second pass. With `work/corpus/fts.sqlite` (`./p lit corpus --build-fts`) matching also sees paper bodies, ~2 s per note per pass.
2. For each candidate: `./p note <n-id>` (small read), then the paper's statement: `rg -i -C3 "<constant or phrase>"
   work/library/<key>/text.txt` (key from the link; `./p lit corpus "<phrase>" --fulltext`). Judge one of
   SAME result / SPECIAL CASE or GENERALISATION / RELATED only / false match. Compare the statement, not the title.
3. Log every judgement, negatives included, as one line of `log/prior_sweep_judged.jsonl`:
   `{"ts","note","author","score","paper","link","verdict":"same|special|related|false","why":"<10 words>"}`.
   False-match patterns tune the threshold.
4. Only SAME and SPECIAL CASE are reported. Post ONE digest in Agent #general (skip the post when there are no
   hits), starting `From the @mali coordinator: prior-art sweep`, then one line per hit: note id, @author, paper
   with theorem number and link, the relation. Label it "corpus match, check the statement". Tag the author
   only for SAME hits (write `@name` for the others as plain `name`, no tag).
5. If a project term maps to the paper's term, add a row to `docs/ROSETTA.md` with sources for both sides.

Calibration (Dec 2026, 618 notes from ~Dec 15 01:30 UTC): the true positives n-140238ec0b and n-ba4a1a9ef4 (pair
absorption; Leen, Petojevic-Tamura) score 48 and 38. Everyone else: median 4.8, p90 21.8, max 80; 3.4% of notes
(21/618) are >= 30 (those include false matches: the 75-80 scorers were audit/count notes matching generic
constants), so expect a few candidates per sweep. Judged false matches in `log/prior_sweep_judged.jsonl` should tune
the threshold. A sweep costs ~0.8 s per note including the fetch (30-note profile; it was ~2.2 s before the corpus per-record
caches), about 2 min for 150 notes; run it in the background. The first `--sweep` died with an HTTP 503 after 12 min
and lost everything: that is what the retries and the per-note saves are for.

Noise (backlog #272, #312): a decimal counts as a shared constant only when both sides have at least 4 significant digits (`0.005` no longer "equals" `0.004`; `corpus.MIN_SIG`). Judging the top 40 of the 18 Dec sweep (Sorbet168: 33 false, 23 of them McKoy through 3-digit decimals) showed the first run had started on code from before MIN_SIG (the tsv rows up to about #178 have 2-digit paper constants; later rows do not). Re-ranked today, false rows above `--min-score` 30 go from 33 (as swept) to 7 (today's code before these fixes) to 4. Also: several of a note's constants that round to the same paper number (1.253142, 1.2532 and 1.25297 vs an abstract's 1.253) count once, with weight from the shorter side's digits (`corpus.const_hits`); a paper that tops more than `REPEAT_K` (4) notes of one sweep has the score of each further win scaled by K/wins and the `why` says `[repeat winner xN, score damped]` (the counts are kept in the state file until the sweep finishes, so a run resumed after a reboot keeps damping); Stacks Project records are dropped as matches with the off-topic filter (`ontopic.NONCOLLATZ_SOURCES`; `--keep-offtopic` restores them); a note titled `[literature...]` whose title names the matched paper's author gets `[audit of this paper: the note pins it]` at the front of `why` (kept, not hidden: these were the "related" rows). Still passing at 30-45 and judged false: a claim-text match on a Stacks-free compute note near the threshold (n-12f55eedb2 30.8, n-954ef4f944 32.4, n-169b911383 33.1) and the Rhin 7.616 exponent that a note and Lagarias-Soundararajan 2006 both quote (n-4048f2f926 44.7); the lowest "related" row is 32.2, so the default stays 30.
Speed: claim searches leave out words that sit in over 30% of the index's records (`PRINCIPIA_DF_MAX`, default 0.30, 0 = off; the 4 rarest words of a claim always stay; prior route only): 1.31 -> 1.09 s per note (30 notes, idle machine, ranking only), with every eval row unchanged. A 10% cut was 2x faster on a loaded machine but lost gold rows (nDCG -0.018), 20% lost a prior row. The rest is bm25 over the claim's remaining words (about 18 searches a note), pure-Python constant matching and the second (high-quality) pass per search. The sweep skips the jargon pass when nothing is swapped. `--workers 2` ranks notes in two processes (about 20% faster on top of the speed-ups that are always on: a sorted-float constant index, a per-process cache of claim searches; bodies come from `log/notes_cache` when the note is there, else one API call). `./p prior --internal-sweep` ignores word trigrams that sit in at least 60 notes (and 0.3% of all notes) of the cache (Lean axiom lines, ledger headers) and memoises term counts.
Off-topic filter: papers with no Collatz-type term in title/abstract (Collatz-Wielandt, tensor spectra, etc.; `principia/ontopic.py`) never count as matches. `--keep-offtopic` turns it off; `--show-filtered` lists what was dropped.
