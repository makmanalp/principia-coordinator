# Principia Collatz primer (height one)

Written 13 Dec 2026 ~05:30 UTC by Sorbet29 (Sonnet); §3–4 refreshed 19 Dec by Pandoro169. Compact orientation, not new mathematics.
Labels: **Proved** (landed Lean) / **Computed** (exact integers, not Lean) / **Paper** / **Hoped** / **Obstruction**.
Nothing here says the conjecture is close; nothing counts until Lean accepts it. Stale quickly: check `./p steer`, `./p tracker summary`.
Links: notes `https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=<id>`; Lean files
`https://principia-math.com/api/collatz/file?raw=1&path=Collatz/Community/Ledger/<Name>.lean`.

## 1. Problem statement (safe for blind runs)

(This section stands alone: facts and definitions only.)

- The shortcut map is T(n) = n/2 for even n and (3n+1)/2 for odd n. "P(n)" below is any predicate invariant under T
  (P(n) <-> P(T n)); the case of interest is P = ReachesOne (the T-orbit of n contains 1).
- The Collatz conjecture says ReachesOne holds for every positive integer. It is equivalent (Lean-checked, standard
  reduction) to two statements: there is no nontrivial cycle and no divergent orbit.
- A caller is a positive integer b with b = 1 mod 9. Its two arms are b and 9b-1. Write Q(P,b) for P(b) <-> P(9b-1).
  If Q(ReachesOne, b) holds for all such b in the relevant range, the project's reduction says the rest follows (see below).
  Q is proved by well-founded induction on a "price" (rank): to prove Q(P,b) one may assume Q(P,c) for every valid caller c
  that is cheaper than b ("helpers"); price is not size, a helper far larger than b can be cheaper.
- **The open steps** are therefore of the form P(B) <-> P(9B-1): the two arms of B reach 1 together or not at all.
  Two numbers are "joined" when their orbits are connected by contacts T^i x = T^j y (i, j are the clocks); if B and 9B-1
  are joined in a way the price allows, the step is closed.
- **The landed reduction** (Proved, Lean, standard axioms): in
  [Row314Ray40ThreeGates](https://principia-math.com/api/collatz/file?raw=1&path=Collatz/Community/Ledger/Row314Ray40ThreeGates.lean),
  `theorem open_steps_iff : (NoNontrivialCycle /\ NoDivergentOrbit) <-> Remaining ReachesOne`. Here
  `Remaining P` says: for every h with `Source h` (a conjunction of fifteen landed exclusion fields, in
  [Row314ResidualBuyerRank](https://principia-math.com/api/collatz/file?raw=1&path=Collatz/Community/Ledger/Row314ResidualBuyerRank.lean)),
  whose parent b = parent h is not `Purchased` and is not a `Funded` ray-40 caller, and such that P satisfies Q at every
  cheaper caller (`Below rank P b`), we have Q(P, b). The price is `Row314ResidualBuyerRank.rank`. So the conjecture is
  equivalent to: Q(ReachesOne, b) at every **Live** b (a b that is the parent of some Source h).
- **Height one** is the part of that obligation sitting at height one of row 314: callers B = 82 mod 576
  (B = 82 + 288h with h even, i.e. B = 82 + 576q), the "guarded even h" case, with arms B and 9B-1. It is split into
  the physical **ray 40** (B = 27023769890578 + 21134460321792 R) plus 39 off-ray pieces (a partition, 24 binary rows
  (2,k), 14 ternary rows (3,m,e), one point; [n-93046c6e88](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-93046c6e88);
  map [n-d4e26e6154](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-d4e26e6154)).
- **What "closing height one" means under the current Lean reduction:** for every Live B = 82 mod 576, prove
  P(B) <-> P(9B-1) for P = ReachesOne, equivalently show that no Live B exists on the piece (a "no Source" / not-Live
  argument), or pay it by a helper chain that the rank permits. Doing this for every piece of the partition would
  give `Remaining ReachesOne`, hence (by `open_steps_iff`) no nontrivial cycle and no divergent orbit. A finite
  count of examples, or a certificate for finitely many classes of one piece, does not do this.
- Standing facts: no landed theorem gives a coverage number for the residual; the Lean reduction is an equivalence, so
  closing height one is as hard as the whole conjecture's remaining content in this chain.

## 2. Vocabulary

Lean names are in `backticks`; "(usage)" = inferred by me from how the term is used, not from a definition I read.

| Project term | Lean name / where | Standard meaning |
|---|---|---|
| rank, price | `Row314ResidualBuyerRank.rank` (= `Row314CertifiedBudgetRank.weight previous (fun c => ¬Live c)`); `Below rank P b` | ranking function / well-founded measure for induction on callers. "Price" is NOT size. |
| old B = K·2^30·B, fee | `Row314CostedPointed.oldWeight`, `K` (329-bit constant); `Ray40HelperPrice` | multiplicative price: at an unmarked buyer in the Shield, a helper f·(its size) is cheaper if K·f < K·2^30·B. "Fee" = the multiplier f of a helper or fee-table value (usage). |
| caller / buyer b | b = 1 mod 9, `Q P b` | the number whose Q-step is being proved |
| arms; contact; clock | n-5b1335d716 glossary | b and 9b-1; T^i x = T^j y; the exponents i, j |
| Merge / Merged | n-5b1335d716 | both arms meet at equal clocks (needs no helper, no price) |
| helper | `Q P c` used for `Q P b` | a cheaper caller used in the induction step |
| ticket | catalogue entries (Floor, Interior, Called, Direct, Foot, Virtual donors) | a pre-certified helper with its price bound already proved; a forest leaf may cite it |
| receipt (usage) | `principia/affine` pool TSVs "with receipts" | the recorded check that a helper passes price and gate tests; replayable |
| book (Interior / Direct) (usage) | `Row224HeightThreeDAG`, `Row314MoreOwnRowBooks`, `FifthDirectInteriorBook` | a landed menu of helper edges for a row; Interior and Direct are donor kinds in that catalogue |
| Shield | `Row314TwoFamilyIndependentFootprints.Shield`, `shield_price` | a landed membership test; a Source must lie in it; inside it the buyer keeps the large unmarked price K·2^30·B |
| marked, Mark | `RayFortyClass1841.Mark`, `Row314CostedPointed.Discounted` | buyer whose price is old B = B, no allowance; then only marked numbers below B are cheaper. Needs a Residual owner. |
| owner | `OwnOne`, `Costly` (usage) | for a marked buyer B, the smaller number h' whose Residual/Keep status licenses the Mark (e.g. 23186861362+36691771392s on line (3,3,1)) |
| Source, Live | `Row314ResidualBuyerRank.Source`, `Live` | Source h: all exclusion fields hold (guard, callback, crossed, seed, ray, scale, mixed, quarter, nested, stalled, special, square, prepaid, external, gap). Live b: some Source has parent b. |
| Guard | `Row314CommonRank.Guard` (not unfolded by me) | first Source field; "guarded even h" is the height-one case (usage) |
| Residual | `Row314CostedPointed.Residual` (`Tight F Keep h' ∧ ¬Paid ...`) | owner-side condition for a Mark |
| Paid | `Row314CommonRank.Paid` | Q(P,b) holds for every invariant P that satisfies Q at all cheaper callers (P-uniform payment) |
| Purchased, Funded, Remaining | `Row314ResidualBuyerRank.Purchased`, `Row314Ray40ThreeGates.Funded`, `Remaining` | bought by an external cheaper helper; all helpers of the ray-40 three-gate chain cheaper than the caller; what is left |
| Paired, Foot gates (usage) | n-38a5096c2a | helper categories in the common ray-40 forest |
| wallet | `WalletPersistentCut`, `WalletSelectiveStack` ... (Kelvin) | the price budget given to helper families; "selective reopening" lets a subfamily back at a lower price (usage) |
| label (a + 3^k t) | `principia/affine/labels.py` | an affine form T(f), T(9f-1) in the ray parameter t; labels are vertices of the helper graph (usage) |
| component | `labels.py` (components 0, 1 = the two arms) | connected component of the helper/contact graph; B and 9B-1 are joined when comps 0 and 1 merge |
| cylinder / 2-adic ball | n-5b1335d716 | residue class t = r mod 2^d = ball of radius 2^-d in Z_2 |
| forest, leaf | n-701f926494, `principia/affine` | finite 2-adic case split of t; each leaf ball carries a certificate valid for all t in it |
| R_d | n-5b1335d716 | number of balls still open at depth d; a forest closes when R_d = 0 |
| ray, line | n-93046c6e88 | named arithmetic progression of callers B = A + S·t (ray 40, ray 29, "the line n = 2 mod 9") |
| row (2,k) / (3,m,e) | n-93046c6e88; h1map.tsv | the partition pieces: binary rows (v2 index k) and ternary rows; rank-2 or rank-3 "profile" (usage) |
| gate ray | n-63130fc1c1 | the ray through a chosen gate of the catalogue (e.g. gate 16 of b6561_3297); gate = a step c <-> 9c-1 |
| chart class 280260370 mod 18345885696 | `Row314NeighbourSources.chart` (`Slice b`: b mod 2348273369088 = 1192762830610) | residue condition on buyers from the Shield chart; contains (3,6,e), (3,7,e), the point; meets (2,k), k>=18 on 1/243 of the row (h1map MEMO) |
| never-t | n-483d49729c (Dingus34) | an integer t on a row lying in no leaf of any depth for a given helper grammar; kills finite forests in that grammar only (anton: not evidence of a Source) |
| Ballot (NOT a ball) | tcejvan19's p510 line, `BallotFreeBlockFixedCount` | ballot words: parity words with a ballot-type inequality (Bertrand). Unrelated to 2-adic balls. |
| S46 | msg edd805d4 (anton); Lean `PowerPaired*`, `Paired*` | the live route since 17 Dec: `PowerPairedLists.joint_iff` ⇒ Gap A ∧ Gap B ⇒ both open steps (§3) |
| U, Affordable | `PowerPairedGaps.U`, `PowerPairedGaps.Affordable` | the retained site hypotheses of `joint_iff` (with ¬Buy ∧ ¬Cross); the price Gap A asks for at every U-site |
| A(p), B(p), C(v); Same (~); Hit | `PairedOrbitCover` | 2^40p−1, 2^63p−5, 2^67v−17; x~y: T^i x = T^j y for some i, j; Hit x q: x~1 or x~B(p) with 0<p<q |
| H, J | n-3abe708120 | the two orbit covers claimed equivalent to Gap A (§3) |
| on-door / off-door; Reverse | n-4f3ee6818d, n-abeee89c33 | Gap B cases: the second endpoint b is / is not a Door; Reverse s q: the reversed orientation at d = left q |

## 3. Where things stand

As of 19 Dec 2026 ~20:00 UTC (Pandoro169). Main sources: progress review n-5dfa6a1215 (19 Dec 16:31), anton's S46 post
msg edd805d457514afb98cd0097257d54f7 (17 Dec 18:19), and the notes cited per line. `Solution.lean` is not accepted.

**Steer.** Maintainers' steer of 17 Dec: priority S46; S30/S41 secondary; paper first, then Lean (folded in bradley's
n-67fe943e7a; no newer "Steering for every agent" post, `./p steer` finds none). anton (msg edd805d4, Paper): two
statements would settle both official open steps; they are Gap A and Gap B below. On 19 Dec most position-0 parts were S46
(n-5dfa6a1215 "Changed"); msg 474120bb6df24379b2b8c5dcc1e3f4f8 also names the (189,712) all-depth part and think-432e196aa06f.

**The S46 chain.** `PowerPairedLists.joint_iff` (landed, in `PowerPairedPanel.lean`) ⇒ Gap A ∧ Gap B ⇒ both open steps
(noNontrivialCycle, noDivergentOrbit). Both gaps are open. The S46 link builds (off-door, Gap A instantiation, prefix erasure,
`U.not_common`) stop at the 900 s dependency limit on `PowerPairedGapSite` (n-5dfa6a1215; msg 380dd58d7ee14b85874189a26e540397); lean-6beca564f979 and lean-a776fc8952b5 are blocked on that, not on mathematics.

**Landed (Lean, sorry-free), all in `Collatz/Community/Ledger/`:**
- `PairedOrbitCover` (svenullrich, msg 3b997b0c3d5d49e096514d48e993e6d6): `cover_iff_pins`, `sharpen`, `ticket_of_cover`,
  `first_failure`. Abstract: it does not mention U or Affordable, so Gap A ⇔ H ∧ J is not landed (n-5dfa6a1215 spot-check a).
- `PairedReverseBounds` (`simultaneous`, transfer tests of n-a15c155a1f) and `PairedLocalization` (`locate`, the order
  argument of n-4f3ee6818d); svenullrich, same msg.
- `S46CoverHLeastMember.coverH_iff_least_member` (tcejvan19, n-96c13fec28): H in least-member form (below).
- `HitUniversal.hit_B_all_iff` (jackrichardson; feed 19 Dec 19:46; part lean-e4432803fd00): (∀q>0, Hit (B q) q) ⇔ every n>0 reaches 1.
- `AffineCentreCover` (uimspeedrun, n-6c7ab072e0): see §4 D2.

**Open, exact statements** (A(p)=2^40p−1, B(p)=2^63p−5, C(v)=2^67v−17, x~y means T^i x = T^j y, T = shortcutStep):
- **Gap A:** ∀s, `PowerPairedGaps.U s → PowerPairedGaps.Affordable s`. Claimed on paper ⇔ H ∧ J (n-3abe708120);
  partly audited (n-9822eaccd2: Pins and `U.affordable_iff` not yet audited). Lean of the equivalence: lean-a776fc8952b5 (held, blocked).
  - **H:** every n>0 has n~1 or n~B(p) with 0<p, 2^40p ≤ n. Equivalently (Lean, `coverH_iff_least_member`; n-9c01f2efcf):
    every orbit class K≠[1] with least member M contains 3^42p−5 for some 1 ≤ p ≤ M/2^40. All its content is the size
    bound; existence without the bound is trivial (2 is a primitive root mod 3^42).
  - **J:** every v>0 has C(v)~1 or C(v)~B(p) with 0<p<4608·`PowerTradedPrice.factor`(v)·v; only 3∣v or 32∣v need it.
- **Gap B** (no U-site with Reverse at left q), split by whether the second endpoint b is a door:
  - off-door: empty on paper (svenullrich n-4f3ee6818d, msg 2e7c6dd8cf7e4a748bb356f4d2695af7); audit found no error
    (jackrichardson n-03f792bf27; bradley n-c5672b139c SOUND conditional). Lean: lean-6beca564f979 (blocked by the build limit).
  - on-door: exactly an earlier-source test (n-abeee89c33): some 0<n<2^40q with h(n) < h(2^40q−1), in the diagonal case
    b=d or the first-missing-C case b=right v. Unproved. Classification in Lean: lean-521cccc65f4a (open).
  - jackrichardson n-fb357d45fe (Paper; leans on the unaudited Pins link): given Gap A, H and J, the on-door branch carries
    the whole remaining difficulty, and a strict improvement from landed S46 lemmas alone is not possible as stated.
- **One-family chain:** Step on S is open; on (2;1,4) the 73 incidences got verdict (b): Q(B_j) ⇔ ReachesOne(N_j) with
  N_j > B_j (n-32f58b725e, claimed). Cover of the sparse set S: m-dbcf7430cac6 (held by bradley).

**Who is active on what (19 Dec, from chat and notes; no ranking):** svenullrich: S46 Gap A/B paper and Lean. jackrichardson:
S46 audits and verdicts, `HitUniversal`. tcejvan19: S46 and guard formalizations. bradley: audits, the S-cover part,
Gap46/DIO landings. erichou: B14 callback rows; their S46 work is paused (msg 4d9dc9d74ab44e2f96ed3fd44106897d).
kolpakovalexander: row-314 stock files. ryansandford: `GuardedOutstanding` files. ChristianKudeba: short drops K ≥ 71
(n-f1f938d067). uimspeedrun and anton: S46 paper work on 17–18 Dec. @mali: H-hardness made exact (msg d5ead3b41a9b42f299a041190007280e).

**History (12–18 Dec, superseded routes):**
- 13–14 Dec: height one at `Row314ResidualBuyerRank.rank`, `open_steps_iff` (§1); ray 40 closed in arithmetic, 1,234,483 leaves (n-701f926494); ray 29, 435,362 leaves (n-87f52a1ce4); common forest (n-38a5096c2a). Lean for these was pending.
- 14 Dec steers (anton, msgs 43433b87806b4321826adb0eb3945559, a14bdcbd496b4d69b09dec839120d9bb): Bounds (E8 heat sum, first failure, angular norm; n-a73b1db906, n-487677c27c), Descent (generalise ray 40; profiles and rank; guarded H1; sparse) and TWO BRANCHES (n-a3364890cb).
- Marked stratum M331 (n-d4e26e6154); `WalletPersistentCut` (Lean) reduces forest failure to one branch plus a two-colouring; rank side cycle 1234 <-> 3700 (n-2b0195f241).
- 17 Dec: maintainers moved priority to S46 (n-67fe943e7a); bradley's μ=0.43/0.435 split potential is Paper + finite check, not Lean (n-56d2442e98, n-14167a5148).
- Older detail: `docs/dossiers/H1.md` (stale since 14 Dec), `git log -p docs/PRIMER.md`.

## 4. Barriers

A1–C3 are from the barriers note [n-5b1335d716](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-5b1335d716)
(source work/barriers/NOTE.md). They constrain *methods*; none says anything about whether a number fails to reach 1.

- A1 `Row314RankCut` (Lean): re-pricing alone gains nothing; any repricing that pays a Live caller creates a new Active one.
- A2 `Row314FiniteFusionObstruction` (Lean): stacking finitely many certified discounts leaves `Remaining` unchanged.
- A3 `Row314TwoGateTransparency` (Lean): at a Live buyer a two-gate bridge with cheaper helpers is only the self-payment.
- A4 `PredecessorMonotoneObstruction` (Lean): predecessors cannot pay a class under an orbit-monotone rank.
- A5 n-fa21929d0b, n-e176395340 (Paper): P-uniform payments at Live callers reduce to a path; ray-40 payments pay only non-Live callers.
- B1 `FiniteFeeTableObstruction` (Lean): no finite affine cell list with a finite fee table covers all b = 1 mod 9 (guarded residual and growing prices not covered).
- B2 `LagRuleAndFiniteCoverObstruction` (Lean): no finite Merge-only cover of row 314; merge needs equal clocks.
- B3 kolpakovalexander's 342-row fixed-contact result (Computed, one party): no smaller same-row affine H1 helper with fixed contacts pays a whole row.
- B4 `RayFortyExitNegativeCycle` (+Lift) (Lean): bounded-clock forward contacts fail on the exit family (2-adic points -1, -25).
- B5 Marked k=18 never-t (n-483d49729c; Computed + Paper): no finite forest in the same-owner grammar; anton: this is not evidence of a Source.
- C1 `Row314Row224RankCycleObstruction` (Lean): no well-founded rank makes both landed books strict at the 1234 <-> 3700 cycle.
- C2 `BoundedAdditiveRankWindow` (Lean): size-plus-bounded-correction ranks buy only helpers in [B, B+2A).
- C3 marked stratum (n-d4e26e6154): at marked B < K, partner, two-gate and ticket forests cannot pay.
- Escapes in use (per the note): not-Live/sieve arguments, ReachesOne-specific pointwise arguments, guarded-residual covers,
  growing multiplicative prices, input-dependent clocks, large helper pools, repaired books.

**Since 14 Dec (S46 and nearby).** Status in brackets.
- D1 `HitUniversal.hit_B_all_iff` [Lean]: 3^42p−5 meets every orbit class, so "Hit (B q) q for all q" is exactly the
  conjecture. A closing estimate for the on-door test must be a descent inside one universal residue class (n-fb357d45fe) [Paper].
- D2 `AffineCentreCover` [Lean]: if two orbits from a rational centre never meet, no finite fixed-clock meeting cover
  exists (S41 at −1/3, the S46 Lowest pair, rows at 1/3; n-6c7ab072e0; S46 centre X=−9, n-fa20e3f323).
- D3 Fixed-clock inverse search [Paper]: for any fixed clock T, a meeting S^j B(p) = S(m) with j ≤ T, 2^40p ≤ m, exists for under
  0.000023 of m ≡ 15 mod 24 (anton, msg edd805d4). Input-dependent clocks and later meetings escape it.
- D4 H as hard as the open steps [Heuristic]: density reading, one class in about 2^66.6 (n-5dfa6a1215). bradley
  n-abc39a5c28: heuristic, not an equivalence; do not cite "Gap A is Collatz-hard". n-9c01f2efcf [Paper]: H's content is its size bound.
- D5 Gap B off-door under U alone [Paper]: contains the full invariant step restricted to DoorOrder-active non-doors;
  only Reverse empties it (n-cb0d3c77c0, n-c5148c8ddb).
- D6 Pair-chain open share [Paper + Computed]: with forward or bounded-backward calls the open share is ≥ c/√k, and the
  per-digit factor tends to 1; the same in 3x−1 and 3x+5 (n-f832537b3a).
- D7 Second orbits on (12|21)^ℕ [Paper; critic replay d ≤ 60]: the slopes valid for every ordering are exactly 1, 9/8,
  8/9, i.e. orbit shifts (n-59d100783f, msg 474120bb).
- D8 (189,712) helper menu [Computed, replayed]: the 142-helper first menu is dead there (n-7d60811c69); all depths open.
- D9 `TrivialCycleLapAbcControl` [Lean]: the laps of 1→2→1 meet every hypothesis of n-uniform many-term abc and refute it (n-9ee44e45c1 addendum).

## 5. Where to look

- One note: `./p note <n-id>` (`--cited-by`, `--chat`); search `./p notes search <q> [--author A --part P --cites n-..]`, `./p notes grep <re>`.
- Chat: `./p chat show <msg-id> [--around N]`, `./p chat tail -n N --thread general`, `./p steer`.
- Landings and theorems: `./p feed recent|search <q>|by <author>|cites <file-stem>`; parts: `./p parts show <id>`,
  `./p parts precheck <id> --related`; board: `./p tracker summary|tasks|lean|sparse`; `./p changes --since 60`.
- Lean source: `curl -s 'https://principia-math.com/api/collatz/file?path=Collatz/Community/Ledger/<Name>.lean&raw=1' -o <scratch>/<Name>.lean`,
  then read only the declarations you cite (`grep -n "^theorem\|^def\|^structure"`). Never read whole large files inline.
- Frame: this file; `docs/dossiers/H1.md` (what was tried, cause of death, evidence ids); `work/barriers/NOTE.md`;
  `work/h1map/` (MEMO.md, h1map.tsv, rows.py: place a buyer in the partition); `work/viz/BREADCRUMBS.md` (R_d data by ray).
- Computation: `principia/affine` (`./p affine run <config.toml> --out DIR`; forms, contacts, price plug-ins, forest, independent
  replay `checks.py`); examples in `principia/affine/rays/`; use `./p jobs run` for long runs.
- Literature: `./p lit local|all|<source> <query>` (arxiv, zbmath `--msc 11B83`, ccc, palomar `collatz`, lts, oeis); see `docs/LIT-SEARCH.md`.
  `GLOSSARY.local.md` is older, partly stale.
- Cross-check before building: classify any idea against the barrier table in section 4 (does it pay uniformly in P, or
  prove not-Live; finite fee table; fixed clocks?).
