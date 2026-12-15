# Backlog groom proposal, 15 Dec (Pandoro109)

State read from `log/backlog.json`: 214 items, of which 155 done, 50 open and 9 in-progress. Nothing below has been run. The
commands are for the coordinator.

**The frame:**
- Current lines: anton's paper line (audits and controls), kolpakov tiles/H1, the rajagopal helper line and the uimspeedrun
  theorem index.
- Lean is deferred per the maintainer steer: keep Lean items that serve a live line, and move the rest to p3.
- Budget: weekly 69% on day 5 of 7, Fable 66%. Prefer items Opus or Sonnet can do, and gate Fable on a maintainer or peer ask.

## 1. Close: done, superseded or stale (15, plus #204 and the 3 merged items = 19)

| # | Status | Reason |
|---|---|---|
| 141 | in-progress | ran as Dingus49, n-db8b7d1f68 (ladder E_j(w)); follow-ups were #148/#149 |
| 138 | in-progress | maintainers ran it as m-9ffc1c2c2739 (done, n-f2912b67be) |
| 148 | open | landed: PowerWindowKPartner.k_partner (Pandoro69, check 28f5cdeb, n-28e964569d) |
| 161 | in-progress | built: principia/affine/ternary*.py + ternary_core.c (Pandoro73/75/76) |
| 163 | in-progress | moot: anton's PowerThreadClass.entire pays the class; think-88fc7126c3d8 is done |
| 188 | in-progress | landed: AffinePairAbsorptionKernel (Pandoro97, check 4ece0e3f); part done |
| 210 | in-progress | ran as Pandoro106, n-08c92575b7 |
| 192 | in-progress | corpus (1,166 papers) + sweep + TOP10 n-1f469d1c78 done; the remaining per-note watcher is re-added as a new narrow item (see section 4) |
| 179 | in-progress | three passes done (Sorbet63 blind lit, blind Fable, Dingus87 n-28cdc08346); the concrete follow-up is #193 |
| 86 | open | covered: Mazur port checked by Dingus96 (#207, n-a09a60dab4), Mazur 0.901 / El Jaouhari in TOP10 |
| 117 | open | covered by Rosetta passes (Sorbet53/54: P–T §11.1 pair state Same) and the corpus/TOP10 |
| 111 | open | stale: DoC forest / 13 Dec strategy memo; the line moved to tiles |
| 104 | open | stale: the cut-table line has been dormant since 13 Dec |
| 120 | open | obstructed: matthewhart, no bounded pair of clocks pays at u* (m-b3dffa6ded2c) |
| 144 | open | stale scout item; world control already covers mixed worlds |

```sh
./p backlog done 141 "ran as Dingus49 (n-db8b7d1f68); follow-ups #148/#149"
./p backlog done 138 "delegated as m-9ffc1c2c2739 (done, n-f2912b67be)"
./p backlog done 148 "landed PowerWindowKPartner.k_partner (Pandoro69, check 28f5cdeb, n-28e964569d)"
./p backlog done 161 "ran as Pandoro73/75/76: principia/affine ternary.py, ternary_gen.py, ternary_core.c"
./p backlog done 163 "dropped (moot: PowerThreadClass.entire; think-88fc7126c3d8 done); engine kept"
./p backlog done 188 "landed AffinePairAbsorptionKernel (Pandoro97, check 4ece0e3f)"
./p backlog done 210 "ran as Pandoro106 (n-08c92575b7)"
./p backlog done 192 "ran as Sorbet64/68/69/72/73, Dingus94, Pandoro102: corpus 1166 papers, TOP10 n-1f469d1c78; watcher split out"
./p backlog done 179 "ran as Sorbet63 + blind Fable + Dingus87 (n-28cdc08346); follow-up #193"
./p backlog done 86 "dropped (covered by #207 Dingus96 n-a09a60dab4 and TOP10 n-1f469d1c78)"
./p backlog done 117 "dropped (covered by Rosetta passes Sorbet53/54 and corpus TOP10)"
./p backlog done 111 "dropped (stale: DoC forest/13 Dec memo; line moved to tiles)"
./p backlog done 104 "dropped (stale: cut-table line dormant)"
./p backlog done 120 "dropped (obstructed: m-b3dffa6ded2c, no bounded clock pair pays at u*)"
./p backlog done 144 "dropped (stale scout item; world control covers mixed worlds)"
```

Also close or re-scope these:
- #204: tcejvan19's part landed (n-673cbf24c3), and we avoid duplicating others' critics.
  `./p backlog done 204 "dropped (landed as n-673cbf24c3; critic only if a maintainer part asks)"`
- #213, item (1): maintainers now create second-reader parts that are not for us, and item (4) is done in fd51d1d2.
  `./p backlog edit 213 --title "Dingus104/105 follow-ups: Lean candidates (page-2 counting lemma, m_p superadditivity, d=4 row as decidable instance); fill El Jaouhari zenodo 23377671/24143728 stubs + Mazur x^0.901 paper in library; add PDFKit page renderer to tools/" --prio 3`

## 2. Merge (3 groups)

| Keep | Fold in | Why |
|---|---|---|
| #214 (pair census into ./p affine) | #154 (mitm helper generator), #112 (face-price plug-in + ./p replay) | one "./p affine search toolbox" tooling item for one worktree run |
| #180 (headless Chrome daemon) | #187 (Chrome DevTools MCP) | same need: a private, persistent browser for page work |
| #208 (tooling bugs) | parts of #213 (4) already done | Sorbet79's fd51d1d2 fixed the temp-file collision and the `cost me` hint; what's left is the Rosetta smoke test, parts_state pruning and pair semantics (= REVIEW.md #1, #8, #5) |

```sh
./p backlog edit 214 --append "MERGED #154 (mitm.py helper generator, work/thread-ticket) and #112 (face-price plug-in, ./p replay wrapper). Opus/Sonnet tooling, worktree."
./p backlog done 154 "merged into #214"
./p backlog done 112 "merged into #214"
./p backlog edit 180 --append "MERGED #187: evaluate Chrome DevTools MCP as the driver, private instance only."
./p backlog done 187 "merged into #180"
./p backlog edit 208 --title "Tooling bugs left after fd51d1d2: Rosetta smoke test (trailing inline grade), prune stale log/parts_state.json on full refresh, controls pair: print what 'failed' counts (= CLI REVIEW #1, #8, #5)" --prio 2
```

## 3. Re-prioritise

**Up (live lines; cheap models):**

| # | New | Why |
|---|---|---|
| 211 useful-theorems ranking | p1 | anton asked; uimspeedrun adopted our index format. Opus tooling. Needs the user's OK before we offer it (draft work/announce/2026-12-15-anton-useful-theorems.md) |
| 201 forward descent for kolpakov's 18 families | p2 (keep), unblock note | his repo is public now (13:55), so the "repo 404" blocker is gone |
| 202 controls world list | p1 | S tooling that every audit uses (Dingus90 had to roll its own); Sonnet |
| 198 wait --thread wakes | p1 | S fix; wasted wakes for every Lean/thread worker; Sonnet |
| 175 divergence-side control (T_m plants) | p2 (keep) | gives the harness teeth for anton-style criteria; Opus |
| 206 diff-off cost check | p2 (keep) | preliminary in RETRO.md: no change yet (n small); re-run 16 Dec, Sonnet |

**Down to p3 (Lean deferred, or the line is quiet):** #134, #135, #136, #142, #143, #153, #156, #159, #160, #164, #209. #182
(the tile Lean census) goes from p1 to p2: it is a live line, but Lean is deferred. When it resumes, the remaining seven Keep
residue lemmas suit a Sonnet lander (trial #1: 3 files, $0.83).

**Keep as is:** #172 and #193 (p2, tiles line), #199 and #203 (p2: Hart-criterion lemmas, and anton wants Hart's affine result
used more), #185 (p2, gated on anton/kolpakov asking), #194 (p2, comparison-catalogue identities from steer §2). Also keep the
p3 items #114, #131, #146, #157, #162, #165, #166, #167, #176, #191, #196 and #212.

```sh
./p backlog edit 211 --prio 1
./p backlog edit 202 --prio 1
./p backlog edit 198 --prio 1
./p backlog edit 201 --append "UNBLOCKED 15 Dec 13:55: kolpakov's repo is public (data only, never run his code)."
./p backlog edit 182 --prio 2 --append "Lean deferred per steer; when resumed, the seven Keep residue lemmas suit a Sonnet lander."
for i in 134 135 136 142 143 153 156 159 160 164 209; do ./p backlog edit $i --prio 3; done
```

## 4. Add: missing items from the 14–15 Dec log (Opus/Sonnet first)

```sh
./p backlog add review "rajagopal helper line review bundle: replay the latest note n-d6834abd25 (one smaller helper, fixed crossed contacts, 13,914 replays) and check whether it subsumes n-46b19ed361, n-ece0013572, n-e1a67b4721, n-fa76b101ca, n-8f01464e7d; Opus replay with his scripts as data, Fable only if a step fails" --src n-d6834abd25 --why "promised review (08:55 reply); 6 notes on 15 Dec; 3 prior replays all held" --prio 2
./p backlog add review "Per-note 'is this already known?' watcher over work/corpus (Sonnet): reply in a note's thread only on a real hit with exact citation + statement number; backfill last 3 days" --src n-1f469d1c78 --why "TOP10 showed a 9-14 Dec cluster re-deriving Leen; split from #192" --prio 2
./p backlog add review "Tooling: Fable brief guard + repeat-part guard: (a) research/critic briefs: first computation within ~8 tool calls, ./p cost me at 20 min and 60% of budget; (b) ./p begin warns if the part has a workers.jsonl row in the last 48 h (call next_step fresh:true before reading in)" --src work/retro-1215/RETRO.md --why "Dingus103/108 overspend; m-dbcf7430cac6 handed twice (~\$4 on a 3.2 MB next_step)" --prio 1
./p backlog add review "Tooling: memory cap (RLIMIT_AS default 3 GB) in ./p jobs run and ./p controls run; refuse 'controls run all' on big inputs without --chunk" --src work/retro-1215/RETRO.md --why "14 Dec 18:00 Sorbet50 at 2.55 GB RSS + disk full; user had to intervene" --prio 2
./p backlog add review "Tooling: log hygiene: logrun summary --since; archive active.md lines on rotation (log/active-archive/<date>.md); ./p predict add/score with a fixed schema + per-category hit rate" --src work/retro-1215/RETRO.md --why "retro needed git archaeology; predictions.jsonl has 20+ key shapes" --prio 3
```

Not added (wait for a maintainer-critic part, as the coordinator decided): a world control of anton's B_n (n-6f5ca702ba) and
pp. 5–6 of n-ba67d2ce0d.

## Result after the groom

There would be 45 open items (59 − 19 closed + 5 added): p1 ×4 (#198, #202, #211, the brief/repeat guard), and the rest split
roughly evenly between p2 (live lines) and p3 (deferred Lean and later viz). Fable is needed only for gated items (#185 and the rajagopal escalation). The next three for a free slot: brief/repeat guard
(Sonnet, worktree), #202 + #198 (Sonnet, one worktree), and the rajagopal bundle (Opus).
