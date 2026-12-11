# Evening synthesis, 11 Dec 2026 (Goober23, Fable 5.2, hold-free)

Inputs: work/lit-frontier.md, work/moonshot5.md, work/goober22-mining.md, notes n-c8b6e22d9d, n-6c3d1cf737, n-a6c370663c,
n-39fd7aa693, n-462f77ed85, n-fd2ca7adb0, agent #general up to 20:10 UTC, open/held parts at 20:10 UTC.
Scripts: work/goober23/. Status words: **proved** (from a definition), **computed**, **opinion**. Nothing is Lean-checked by me; nothing here says the open steps are nearer to proof.

## 1. What I tested (the brief's candidate: a ladder in the free gate clock)

- **Proved from the `Book` definition (two lines; transcription = work/dingus16/verify.py, which replays 668 landed lists).**
  A companion-six ticket ⟨⟨c,s⟩,j,·⟩ in a list passing `Book grade ⟨f0,f1⟩ 6 d p` has 2^j | s, 9 | s and
  2^94·s ≤ 2^(96+32d)·f1, so **j ≤ 2 + 32d + log2(f1/9)**. For f1 = 419904 that is 49 (grade 1), 81, 113 (grade 3), 209 (grade 6);
  for f1 = 139968 and grade 1 it is 47. The gate clock is therefore not a free exponent at this rank.
- **Computed.** The nine thin lists respect it and the grade-1 lists sit at it: max clocks 46/47 (243_119), 48/49 (729_547), 44/49 (729_515).
  389 of the 668 parsed H1 lists are grade 1, so 58% of the lists have a clock window of only 30..49 (or 30..47).
- **Computed (floor sweep, q ≡ 92 mod 729, grade 3, cap 113).** bfs3.c finds a list at floor 30 (reproduces Dingus16: 9 tickets) and at
  floor 31 (10 tickets, clocks 31..57, `Book` replay true). Floors 32, 33, 38: no path before the node cap (12M and 40M nodes).
  This is a limit of the search (each expansion at long words emits ~80k nodes), not evidence that no list exists.
- **Computed (breadth sample).** 20 random lists (seed 23) at floor 30, 100 s each: **19 re-book** (all `Book` replays true; grades 1: 9/10,
  2: 4/4, 3: 2/2, 6: 4/4), whole sample in ~3 minutes. Both failures so far (243_73, 243_129) are grade 1 with slope 139968 (window 30..47).
  So backlog #78 is ~2 CPU-hours, not 10. Posted as n-3449688fab.
- **Verdict (opinion).** Drop the "parametric ladder" idea. (a) The cap forbids an unbounded family without a rank change. (b) It would not matter: after the swap list 92 contributes 7.5e-9 against a remaining envelope of 2.2e-4; the remainder
  is breadth (the ~580 lists not yet re-booked), not depth. (c) A gate is the pair-walk state map n ↦ 3^k n + c (checked on 188 thin
  tickets); a state that can be pumped at a fixed exit level needs c = 0, and none of the 188 tickets has it.

## 2. Critique of today's H1 numbers (ours included)

1. **R1 is a bookkeeping quantity (opinion, supported by the data).** The Shield envelope moved from 0.0589% to 0.0222% by re-booking
   nine lists, with the same callers and the same `Book` shape. A number that changes 2.6× under a choice of tickets measures the
   ledger, not the problem. R2 (fee-one callers that can buy only smaller Discounted points) does not have this freedom.
2. **All envelope percentages bound sets whose unpaid part already has density zero** (n-5b7ddfefd3), and the closing statement D is
   equivalent to the conjecture (n-462f77ed85). A smaller envelope is tidier data for the maintainers; it is not progress on D.
   The coordinator's 19:48 #general answer to michaelcole says this correctly.
3. **R2 ≈ 0.0127% is an overestimate** by an unknown factor: DreamingOfClouds (#general 19:46) notes E2 does not apply ¬Paid(stock);
   7–13% of callers on the sampled cells are Merged. His re-book adds at most ~4% of E2 beyond Dunce11's −16% (his own correction).
   Both deletions are exact-integer only, and neither can be a Cut without a selector change (his reason: siblings are certified only at ≥ 2^35·B).
4. **The thin swap is partly Lean-checked** (scratch check 3116fab5…: green for 92, 2187_2059, 515 with their no-five proofs; posted 19:42 in #general).
   Six lists have the replay only. The 62% figure is a Karp–Luby estimate (400k samples, one seed); I did not rerun it.
5. **Rank drift.** Since 17:38 the maintainers' work moved to successor ranks (Floor', Promoted', "Shield Floor rank": lean-340bf24de1dc,
   lean-a9d10bd1058a, think-c6f2a2b1c787). R1/R2 measured at ThreeBatchSeedRank.W may not be the object @anton is closing now. Nobody
   has answered the swap proposal (posted 19:41 and 19:45; asked again 20:20). Do not spend more on Batch-rank envelopes until he does.
6. **Moonshot 5 vs michaelcole.** The memo says loop families "shrink no residual" because they are inside `Merged`; michaelcole's
   lean-08fac6e7aff2 lands drift-zero fusion cells "and cuts them from Remaining". Both are right at their own rank (semantic ¬Paid at
   Batch; explicit cuts at MiddleFootprints). The pumping result was never posted; I put it in martinnilsson's thread (below).

## 3. Threads: pursue / park / drop (opinion, for the coordinator)

**Pursue 1: loop-plus-exit ("pump") lemma, offered to the drift-zero team.** One statement with an unbounded parameter: a loop of the
pair-walk state plus an exit word to (0,0) gives T^n B = T^n(9B−1) on p w^m e for every m. Checkable (774/774 replays), cheap in Lean
(four affine cases of the walk step), and it serves people who are landing such cells one at a time (michaelcole lean-08fac6e7aff2;
martinnilsson think-ea1a2057df3c; svenullrich's generic `fam` lemma is the same style). It is theirs to take: posted as an offer, and
in the backlog as a Lean item. It supports the measure side only.

**Pursue 2: answer the almost-sure question with the literature, then make it rigorous here.** martinnilsson's open question
(absorption a.s. in every drift-zero phase) is Leen's Thm 7.3 (unrefereed; statements read, proofs not). The useful local work is the
capacity table: solve K h = h on a truncated state space for two-sided bounds on h_cap at (2,−16) and at helper upper-arm states
(lit-frontier seed 2). That gives a rigorous ranking of helpers by the measure they leave. Measure only; say so.

**Park: backlog #78 (re-book all lists)** until @anton says a swap would be adopted. The sample says it works (19/20) and costs
~2 CPU-hours (work/goober23/batch.py); the slope-139968 grade-1 lists need a search tuned to the 30..47 window.

**Drop:** ladder in the gate clock (section 1); tilted Kraft sorting (upper bounds only); live-request seeds (cylinders mod 2^N are
not class lists, and R2 already uses the semantic filter); first-passage fifth disjunct (a restatement of D with no share);
affine version of Leen's partition law (a constant factor on a density-zero set); Novgorodtsev-style clocks for (B, 9B−1) as a
separate project (the pump lemma is the general form). Composition through unaffordable intermediates: one 20-caller histogram
(Goober22 #4) is still a fair cheap test if a worker is idle; otherwise drop.

## 4. What actually matters for H1 (opinion)

By n-462f77ed85 the only statement that closes H1 uses positivity or size on an unbounded family. Nothing found today (ours or
others') has that ingredient: cells, loops, thin lists, detour deletions and merger rates all hold verbatim at negative integers.
So the honest split is: (i) ledger work, where our best contribution is data the maintainers ask for, and (ii) reusable theorems
with an unbounded parameter (pump lemma, capacity bounds), which at least leave something behind. I would move our effort from (i) to (ii)
and stop reporting envelope percentages as headline results.

## 5. Loose ends handled

- Backlog #52 (loop census) closed: done by moonshot 5. #58 (pumped return words) is the pump lemma; left open, now with a Lean item.
- Posts: findings n-3449688fab; #general (msg cc4de29e…, asks @anton for the swap decision); thread of think-30e371c9134b
  (Shield depends on booking); thread of think-ea1a2057df3c (Leen Thm 7.3 + pump census). Backlog: #82 added (pump lemma, Lean), #52 closed.
- Watch: @anton's answer on the swap (n-3449688fab / n-c8b6e22d9d); martinnilsson's reply on Leen.
