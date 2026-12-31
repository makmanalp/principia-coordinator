# Chores kinks, by cycle (coordinator, 31 Dec)

## Cycle 1 (chores-1231a, started 04:38 +03)
1. Job log empty while steps finish: notes ended 04:41 but log/jobs/chores-1231a.log has no line ("quiet: one line per step"). Likely stdout buffering under `./p jobs run` (needs flush or PYTHONUNBUFFERED). Per-step logs in log/chores/<ts>/ are fine.
2. (between-cycle merge queue) Kunafa422 IMPAN resolver committed on worktree-agent-af991d67c1d649802 @740c9627; merge after cycle 1.
3. Power loss mid-papers (05:12 +03): resumed with --resume (notes kept). Merged IMPAN (baf9d820) before resuming, so papers re-ran on new code. Scratch wiped: pubexport must be re-cloned before publish/site (./p pub, farmhand deploy).
4. `--resume` after the power loss opened a NEW cycle (20261231T051553) and re-ran notes instead of continuing 20261231T043857 (notes ok there). Cheap here (3 min) but wrong; likely the stale chores.lock from the dead process (pid gone) makes it treat the old cycle as closed or abandoned. Expected: stale lock detected (pid not alive) -> continue the open cycle.
5. (to verify) papers step's corpus refresh runs `lit index --build` itself (5+ min at 100% CPU), and chores then has its own index step: possibly the same build twice per cycle.
6. index PARTIAL: `missing` 776 -> 196 is a REAL regression, not a false alarm: all 776 old stubs (missing:arxiv:/doi: keys) are gone from the new list, whose 282 stubs are all openalex keys. The guard kept the old rows. -> Profiterole424.
7. unified build 599 s vs a 44 s median (inside the papers step). The first boot after the crash had load ~49 (Spotlight etc.), so it may be a one-off; recheck next cycle.
8. Knowledge graph shrank 3551 -> 3480 nodes, 12744 -> 12567 edges since the 30 Dec build. Not republished (live page kept). Probably the same missing-stubs regression (kink 6); rebuild and compare after Profiterole424's fix.
9. (merge queue) Halva421 #610 committed on worktree-agent-ad21926e2e82e4d3c; merge after cycle 2.
10. #610 changed signals() without bumping SIGNALS_VERSION, so the incremental index skipped the corpus and the labels never appeared (0 labelled records, nominal eval rows 1/3). Bumped to s6 (coordinator). Reviewers: any change to signals()/quality() needs the bump; worth a test.

## 11. One deleted Zenodo record fails the whole fresh source (cycle 3, 31 Dec)

`fresh source: zenodo error 0 new hits in 82 calls (error: HTTP Error 410: GONE)`: a single record that Zenodo has deleted (410) marks the source failed, so its last_ok doesn't advance and the papers step reports INCOMPLETE. Zenodo search itself answers 200. Fix: treat 410 (and 404) on a per-record fetch as "record gone, skip it" (log the id), not as a source failure. Same pattern likely in corpus.py:609, corpus_seed.py:228, missing.py:590, zenodo_lean.py.

## 12. Prior sweep: which candidates are this run's (cycle 3, 31 Dec, Simit441)

log/prior_sweep_candidates.tsv is cumulative (1764 rows); "today's 41" were the last 41 rows. The sweep should tag rows with a run id or write a per-run file. Also: parallel judge forks shared one scratch helper (overwritten by a sibling); give each fork its own. False positives worth skip rules / down-weights: Dvir-Liu 2019 circulant rigidity ("3x" inside "3x2m"), md records on pseudoline incidences, the second numerical index of Hilbert spaces, Chow-Robbins; Tao 2022 / Lagarias 1985 boilerplate (figure-colour footnote, map definition, Lemma 5.3 notation, permutation/cycle wording); El Jaouhari on generic words. alfredrossi notes were 38/41 candidates with 2/76 precision.
