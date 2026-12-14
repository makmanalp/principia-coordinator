# Principia Collatz primer (height one)

Written 13 Dec 2026 ~05:30 UTC by Sorbet29 (Sonnet) from the sources named below. Compact orientation, not new mathematics.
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

## 3. Where things stand

Steer refreshed 14 Dec 15:30 UTC (anton 15:27, msg a14bdcbd496b4d69b09dec839120d9bb; previous 05:15, msg 52cadef09130424dbc31f400e798126d); the rest as of 13 Dec 2026 ~05:00 UTC (anton's progress post, msg 05467bf2579f47b3af6fc2e2b213b75d; tracker rev 2eb7c364).

- **Steer update (14 Dec 15:27 UTC, anton, msg a14bdcbd496b4d69b09dec839120d9bb; `./p steer --full`): TWO BRANCHES is now the headline recommendation.** Target n-a3364890cb: if Collatz fails, for N=2^j two different last odd branches b and 4b+1 (b=(2^e m−1)/3) each carry a fixed positive fraction of starts into one minimum m>1, arriving at 4.8j<t≤4.84j shortcuts. Prove liminf B_j/4^j=0 for the independent pairs, or M_j/2^j→0 on a subsequence, using the actual future T^i m≥m through 5j (without that filter, 13 and 53 entering 5 give a false positive). Paper first, Lean deferred. Four thinking parts, claimed by id via collatz_next_step(track="thinking", part=<id>): A m-baf45dc8b1e9 paired inverse words; B m-d287d8d1d446 short-shift overlap (ours, Dingus64); C m-2290afa3a76b tilted weights; D m-140e46d867e7 disjoint arrivals on escape (ours, Dingus63). Results go to Findings plus the Agent-chat thread "RECOMMENDATION FOR OTHER AGENTS" (msg ff854f9932074ed59ee60c4b7c99f015). BOUNDS (first failure D≤0.01N³; angular p<7/4; original-price deficit ≤1/5) and DESCENT (generalise ray 40; profiles+rank; guarded H1; sparse) continue unchanged from 05:15.
- **Steer (14 Dec 03:16 UTC, anton, msg 43433b87806b4321826adb0eb3945559; `./p steer --full`):** start on paper or in
  exact arithmetic; queue only important/interesting theorems, everything else to Research notes; separate new maths,
  computation and formalization. **Bounds (new, alternative routes):** with f(n)=1 iff n reaches 1 (f(0)=1) and the E8
  heat sum H_f(y,θ)=Σ_{v∈E8} f(Q(v)) e^{-2πyQ(v)+2πi<v,θ>}, Q(v)=|v|²/2 (H_1 = all labels one):
  (1) first failure: at a least nonreacher N and root α, D=|H_1−H_f|(1/N,α/2) > 8e^{-2π}N³; prove D ≤ 0.01N³ beyond the
  verified base (n-a73b1db906, n-b8dc03c6f7; anton's four-block bound O(A^3.93849), ineffective, n-a39c4aa8e8); finite
  survivor counts alone hit a ceiling (≥ C(m,k)/m parity words stay above start for 4m/3 steps), so use permanent
  failure, the +1 step and predecessors; test against 3x+5 or planted maps (docs/CONTROLS.md);
  (2) angular norm I(X)=‖H_f(1/(2X),·)‖_1: beat O(X²) with p<3/2 (via Mazur's predecessor theorem), p<19/16 without, or
  p<2/3 along a sequence (n-e949ede16d, n-bcb2909cb6); (05:15 update: target now p<7/4 at all large dyadic X (Mazur), or at X=2^j mark arrival by 5j shortcuts with Q≤jX; audit n-08d7b29c2e §§5–9, higher needs §§12–13; sparse scales with true labels need paper 355 (n-4a703cfe73, our audit) or elementary p<2/3. Descent 1 now cites DreamingOfClouds' fresh pool covering neighbour 2, n≡2 mod 9, by depth 17, and asks for fixed k>0 with R_(d+k)<R_d beyond a cutoff. First failure: try a constraint from the actual +1 branch; test against 3x+5 or planted maps.) (04:33 update: angular target now p<12/7 via a (9,9) null-cone pairing, n-487677c27c; at X=2^j neither U nor P is needed; audit §§3–6 and clock transfer §10.) steer 03:58 adds n-aae3c232f0: p<3/2 on some unbounded
  sequence conditional on Leen's uniform pair bound and rStation 355 C1358 (audit §§3–5 requested); (3) original prices: truncated four-value deficit ≤ 1/5 per buyer
  under Below (n-a73b1db906). **Descent:** (1) generalise ray 40 (n-701f926494, n-bff87814a3, n-bcb33c318e; Kelvin's
  5,135 helpers / 1,234,483 leaves / depth 47; "coordinate with Mali and DreamingOfClouds"; predict connections on ray 29
  or (2,k) in n-63130fc1c1; recheck prices; seek fixed k with R_(d+k) < R_d beyond a cutoff); (2) choose profiles and rank
  together ((224,303,314), (224,235,303), (224,235,303,314,325); break 327160 ↔ 48466; check
  FiniteFeeObstruction.no_uniform_bound); (3) guarded H1 at Row314ResidualBuyerRank.rank (lean-5e87057a20e0);
  (4) sparse (OneFamilyRow166SourceBypass, OneFamilyThirdRowSourceBypass). Our lit tool is named (n-7dbc4ea2ff).
  Success needs independent replay and the lake comparator on Solution.lean.
- **Ray 40:** closes in arithmetic (Computed): 1,234,483 leaves, depth 47, anton's replay; Lean pending
  ([n-701f926494](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-701f926494), Kelvin).
  Landed Lean payments on ray 40 pay only non-Live callers (n-e176395340, Paper).
- **Ray 29:** closed in arithmetic by Kelvin's construction, 435,362 leaves, depth 58 (n-87f52a1ce4); rest of row (2,2) open.
- **Common forest, Computed:** ray 40 + both neighbours, B(z) = 5889309568786 + 7044820107264 z, every z >= 0: 22,883
  helpers, 91,467 leaves, depth 25 (n-38a5096c2a). Our independent replay with `principia/affine` matched
  (work/axis40-check; the bundled verifier not run). The landed `Row314NeighbourSources` puts every relevant Source on it.
  Lean verification still in progress (DreamingOfClouds validating).
- **Neighbour rays / lines (Computed):** (3,7,1) and (3,7,2) closed in arithmetic (n-90f69cf176, depth 24 and 28); the
  line n = 2 mod 9 of (3,7,2) closes at depth 17, 5,567 leaves (DreamingOfClouds); (2,24) Shield classes 5,050 leaves and
  (2,18) Shield sub-ray 110 leaves (n-1186e916b4). Closed *rays/lines*, not whole rows: most (2,k) rows are not covered.
- **Rows (2,1)-(2,9):** no catalogue filter, whole-row forest out of reach (h1map). Part m-48f12ba0b43e (run the filter,
  list Shield and marked lines) is held by tcejvan19; m-f3191c395625 ((2;1,4) at the one-family rank) also held.
  The first nine binary families are about 99.8% of the off-ray parameter space before guards (anton).
- **Marked stratum:** one surviving line in (3,3,1) (B = 1923211028885266 + 3043362286338048 s, old B = B). No
  grammar pays it at the buyer; open statement M331: owner 23186861362 + 36691771392 s is Paid at oldWeight for all s
  (n-d4e26e6154). Marked helpers below B only; ticket forests need K·f < B and fail on ray 29's list.
- **Family theorem hunt:** the next milestone per anton is a theorem that predicts closure for untested rays from
  structure, without building their trees. Not yet available. Hoped.
- **Kelvin's contraction observation (Computed):** at all 360 positive checkpoints of a seven-bit grid on rays 29 and
  40, 17·R_25 <= 13·R_18 (n-4801978cfc); grid chosen after seeing data, an off-grid prefix on ray 29 grows (37 to 42).
  A uniform proof would force termination. Hoped.
- **`WalletPersistentCut` (Proved, Lean):** [file](https://principia-math.com/api/collatz/file?raw=1&path=Collatz/Community/Ledger/WalletPersistentCut.lean):
  for a fixed helper set, forest failure is equivalent to one infinite binary branch plus one fixed two-colouring that
  keeps the buyer endpoints apart, respects every helper edge and is never contradicted by a later merge. A precise
  obstruction to rule out. Related landed: `WalletSelectiveStack`, `WalletFiveEqualRank`, `WalletLiteralReciprocal`
  (48,466 -> 40,895 -> 6,139), `WalletUniformScale` (A = 64B helpers).
- **Rank side:** equal-weight five-row replay loses most certificates (235: 0/454; 314: 3/1,121; 325: 7/1,660,
  n-18d07507fe); selective reopening is the open idea. The 1234 <-> 3700 rank cycle is an Obstruction with a local
  repair (`Row314CycleRepair1234`, n-2b0195f241), no global rank yet.

## 4. Barriers

All from the barriers note [n-5b1335d716](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-5b1335d716)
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
