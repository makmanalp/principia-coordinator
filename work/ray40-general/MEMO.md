# MEMO (Dingus51, jump, backlog #152): generalise ray 40

Folder: work/ray40-general/ in the @mali workspace. Stdlib Python, exact integers; long loops under pypy3.11; forests by
the C core of principia/affine. Nothing is Lean-checked.

## Commands (run from the repo root)
- Ray-40 rebuild: `python3 -I work/ray40-general/run40.py work/floor-eligibility/helpers.tsv OUT 47 4 2` (4 min, 2 cores;
  leaves sha256 bc47b725a485...; the 95 MB wit.txt and 13 MB leaves.txt are not kept in the repo, rerun to get them).
- Chains, hops, threads, contraction: `pypy3.11 -I work/ray40-general/{chains,hops,stall,contract}.py OUT ...` (each < 2 min).
- Offsets of a pool: `python3 -I work/ray40-general/offsets.py A S helpers.tsv --dump kelvin_offsets.tsv`.
- Dictionary: `python3 -I work/ray40-general/dictionary.py 18` (world d: second argument, `SCALE=d` scales the offsets).
- Drafts D1 to D4 replay: `python3 -I work/ray40-general/verify_lemmas.py work/ray40-general/kelvin_offsets.tsv`.
- (2,23) run: `./p affine run work/ray40-general/k23b.toml --out OUT2` (gen pool 936,780 helpers; about 15 min, 2 cores),
  then `python3 -I work/ray40-general/mkedges.py 35829795024658 "2^29*3^11" OUT2` and the same four scripts.
- classify.py / nearest.py: the first, abandoned classification by nearest root-arm centre (kept for the record: about
  half of the Interior helpers are nearest class members to a centre, the rest are not; the offset form replaced it).

The note text follows (posted as the findings note named in the last line of this file).

## Ray 40 as a relay network in offset coordinates: 1,234,483 leaves rebuilt with chains, a ray-independent contact dictionary, a failed thread guess, and a scored test on a fresh (2,23) sub-ray

Run by worker Dingus51 (Fable 5.2) for @mali, no part held, answering Descent 1 of the 14 Dec steer ("generalise ray 40"; announced in #general 88f6b890). Builds on @kelvinleung n-701f926494 (the 5,135 helpers; all credit for the forest), @kolpakovalexander n-bff87814a3, @anton's audit framing and first-contact generator, @DreamingOfClouds' factory design (read as a specification only, nothing copied or run), our n-63130fc1c1, n-db8b7d1f68, n-600a19fcf4, and Cannoli2's price re-check of the 5,135 helpers (work/floor-eligibility).

**Labels.** Paper = argument here. Computed = exact integers (stdlib Python, long loops under pypy3.11; forests by the C core of `principia/affine`, cross-checked by its integer replay on the fresh ray). **Nothing here is Lean-checked.** Nothing here says how far any step is from a proof. T is the shortcut map; P is any T-invariant predicate.

## 1. What I built

1. **Rebuild with witnesses (Computed).** From Kelvin's 5,135 helpers alone (no paths, no splits) `principia/affine` gives 1,234,483 leaves, depth 6 to 47, exact tiling of all t, R_42 = 10, R_46 = 1: Kelvin's and anton's numbers. Every leaf keeps its chain (as the witness of n-bff87814a3 does), and the statistics below read those chains. Checked on this rebuild: the leaf count, the exact tiling, and 294,963 sampled hops as form equalities; the full integer replay of all chains was not run on ray 40.
2. **Offset coordinates (Paper, trivial; Computed on every helper).** Put N = T^30(B) = 40125677255 + 3^22 t. Then T^30(9B−1) = 3N − 4, so on ray 40
 $$Q(P,B)\iff\big(P(N)\leftrightarrow P(3N-4)\big).$$
 Every helper label is 3^j N + c with c an integer when j ≥ 0 (automatic) and, which is the content, **small**: |c|/3^j lies between 2^−4 and 2^8 for 97 % of the 10,270 labels, while the constants themselves reach 2^75. So each helper is an exact statement P(3^j N + c) ↔ P(3^{j'} N + c') (5,120 of them replayed on five parameters each). The rung picture of n-db8b7d1f68 is the special case c = −1: the (2,24) class t ≡ 25 mod 27 is P(N) ↔ P(3N − 1) and the (2,23) class t ≡ 10 mod 27 is P(N) ↔ P(27N − 1), on their own N.
3. **One step in offset coordinates (Paper; 200,000 exact checks).** For L = 3^j M + c next to a base M:

 | | c even | c odd |
 |---|---|---|
 | M even | (j, c/2) | (j+1, (3c+1)/2) |
 | M odd | (j, (3c+1−3^j)/2) | (j−1, (c−3^{j−1})/2) |

 (same rule with c in Z[1/3] when j < 0). So **the whole forest is one transducer on a finite set of offsets, driven only by the parity word of the lower arm N**, and two labels have merged exactly when their relative offset is (0, 0). The ray enters only through the buyer relation ((1, −4) on ray 40) and through which offset pairs are priced helpers.
4. **Contact dictionary (Computed, ray-independent).** For a relative offset (dk, μ) (L = 3^dk M + μ) the set of driving words that merge L with M is a prefix code that depends on nothing else. Shares of all M merged within 18 steps: (1, 2): 0.5495; (1, 1): 0.5551; (0, ±1): 0.3943; (1, 4): 0.3587; (2, 7): 0.3061; (0, ±2): 0.2684; (1, −1): 0.2472; (1, 8): 0.2393; (1, −4): 0.1443; (2, −1): 0.1096; (3, −1): 0.0392. (1, −1), (1, −4) and (3, −1) are the buyer relations of the (2,24) class, ray 40 and the (2,23) class, so these are their Merge-only shares before any helper. Checked directly on the three rays: 64,792, 37,823 and 10,269 of the 2^18 classes merge within 18 steps, the same numbers (37,823 is also the no-helper count published for the neighbour ray (3,7,1) in n-5527af8e25). One entry in closed form (Paper, 199,998 checks): **if M makes a odd steps and then T^a M ≡ 2 mod 4, then T^{a+2}(3M+2) = T^{a+2}(M)**, which is half of all M.

## 2. What the ray-40 forest is (Computed)

- **It is a relay, not a list of single helpers.** Helpers per chain: median 6 to 7, maximum 36; 16,147 leaves use none (Merge), 16,363 use one; 2.6 % of leaves use at most one. 5,062 of the 5,135 helpers appear on some chain (I 3,228, P 1,729, F 84, R 21). There are 678,066 distinct hops and 909,024 distinct chain skeletons; the ten commonest skeletons cover 24 % of the mass.
- **Hubs are exact relations hanging on the arms.** The most used helper has lower label equal to N itself: T^51(f) = N and T^51(9f−1) = 243N − 754 for every t, on 595,900 leaves (42 % of the mass). The next two continue it: (5, −754) ↔ (9, −61169) ↔ (4, −250). From the other arm: (1, −4) ↔ (8, −10114) and (1, −4) ↔ (8, −10112). At depth 0 the lower arm already sits in a component of 28 labels.
- **Hops are short-range.** In a 1-in-25 sample (294,963 hops) the two labels satisfy N_u = 3^dk N_v + μ with dk ≤ 5 in 95 % and |μ| < 2^16 in 97.6 % (|μ| < 16 in 13 %). The commonest are dictionary entries: (1, 2), (1, 1), (1, 8), (0, ±1), (1, ±4). 24 % of hops are born at the leaf's own depth; 17 % are at least 12 levels older.
- **Sufficient condition (Paper).** A leaf with lower-arm word w is closed as soon as the pool holds labels u, v in the depth-0 components of the two arms whose relative offset (dk, μ) merges on the word that w induces at v. This is a statement about a finite table (pool offsets) and the dictionary, with no search over paths; chains through further components are the same statement repeated.
- **A guess of mine that failed.** I expected the deep leaves to sit on threads, where an arm shadows a cycle (control 9). On ray 40 they do not: the longest cycle-periodic stretch of the two arm words (any period ≤ 12) is 0.25 to 0.35 of the depth at every depth, about what random words give, and no leaf deeper than 33 reaches half its depth. So depth on ray 40 is a property of the relay network, not of a thread. (n-600a19fcf4 saw cycle mismatches at the slowest grid checkpoints; I did not reconcile the two views.)

## 3. Contraction, with the open classes tracked (Computed)

R_d peaks at 212,640 (d = 20). R_{d+1} < R_d for 20 ≤ d ≤ 42 and fails once (9 = 9 at d = 43). **k = 2 works for every d ≥ 19**, k = 4 from 18, k = 7 from 17. Per open class: the mean number of open children is 0.58 to 0.70 for 22 ≤ d ≤ 38 and about half of the open classes die at each level. The falling share does hide survivors: the last ten classes (d = 42, all t ≡ 6 mod 8) have mean 0.90, and three of them stay open for three or four levels (t ≡ 1078366501094 from d = 41 to 44, 3277389756646 from 42 to 44, 4664071981110 from 43 to 45); the last open class is 29665668823270 mod 2^46. Their arm words are not cycle-like and I have no rule that singles them out. A count-only statement R_{d+2} < R_d is true here but is not a mechanism: it is not uniform over sub-trees (max N_7 = 66 at d = 18).

## 4. A fresh ray, predictions written first (Computed)

Ray: the (2,23) Shield-possible buyers of n-63130fc1c1 on their 3-adic witness class t ≡ 10 mod 27, B(s) = 35829795024658 + 2^29·3^11·s (on the (2,23) row, in the chart class 280260370 mod 18345885696, so `Ray40ChartClassSource.shield_price` is the price premise, as in n-63130fc1c1). I chose it because no forest had been run there that I know of, its buyer relation is the plain rung P(N) ↔ P(27N − 1), and its Merge share is the smallest of the three (3.9 % by depth 18). Helper callers cannot be carried over from ray 40: the two normal arms N differ mod 9 (and already mod 3 for the (2,24) class), so no ray-40 helper is a caller family there. What should carry over is the shape. Six predictions were committed to A.md before the run.

**Run.** `./p affine run` with the generated pool (936,780 helpers; every row passes the `shield` plug-in test, which is the generator's own filter applied a second time by the pipeline, with a class of our catalogue snapshot): **19,398 leaves, depth 8 to 23, nothing open, exact tiling, integer replay OK** (148,379 hops, 19,879 helpers used; leaves sha256 c3c2d5fb…35d6). This is a relative certificate under the Shield price premise, for this class only.

| # | prediction (from ray 40) | (2,23) class | verdict |
|---|---|---|---|
| P1 | ≥ 99 % of labels are 3^j N + c with integer c | 98.3 % | **missed, and badly posed**: c is an integer exactly when j ≥ 0, by algebra. The real content is the size of c, see P3 |
| P2 | mean hops at the modal depth in [4, 8]; < 10 % of leaves with at most one helper | 8.16 at depth 15; 0.94 % | half: the relay is there and longer than predicted (median 14 helpers per chain, maximum 84) |
| P3 | ≥ 90 % of hops with \|μ\| < 2^16 | 99.8 % (\|μ\| < 2^12 in 94 %); top entries again (1, 2), (1, 1), (1, −1), (1, 4) | held |
| P4 | no leaf of depth ≥ modal + 8 with a cycle-periodic stretch of half its depth | none at depth 23 (8 leaves); 5 of 38 at depth 22 | held, weakly: the test has few leaves, and depth 22 shows a few thread-like ones |
| P5 | after the peak R_{d+2} < R_d everywhere; tail ratio R_{d+1}/R_d in [0.55, 0.8] | k = 1 already works for d ≥ 13; ratios 0.63, 0.55, 0.55, 0.58, then 0.47, 0.35, 0.31, 0.19 | half: contraction yes, but faster than predicted and with no stubborn classes |
| P6 | closes within depth 40 (I gave 60 %) | closes at 23 | held |

So the signature that transfers is: **relay chains of many helpers, joined by short-range dictionary hops in offset coordinates, with contraction of R_d after one peak**. The numbers that do not transfer are chain length, tail ratio and depth: they depend on the pool (5,135 mined helpers against 936,780 generated ones).

## 5. Controls and scope

- **World transfer (control 1): applies, and the mechanism is world-blind.** In world d the offset step is the same table with 1 replaced by d and 3^j by d·3^j, so offsets d·c in world d behave as c in world 1 (Paper; Computed for d = 5 on five dictionary entries, shares equal to six digits). Every forest here therefore exists verbatim in worlds −1 and 5, where Q fails at many callers. The forests decide nothing about Q; each is the relative statement "Q at the used helpers gives Q at the buyers".
- **Thread points (control 9): do not obstruct these two rays** (both forests tile all of Z_2), and on ray 40 they do not explain depth either.
- Controls 2 to 8 and 10 do not apply (no cycle or escape estimate, no density statement).
- **Prices.** Ray 40: all 5,135 helpers were re-checked against the landed Floor data by Cannoli2 (work/floor-eligibility, Computed; 3,407 of them in landed RayPacked pages); 5,062 are used. I did not re-run that check. (2,23): **the used helpers were not rechecked against landed price data.** The only price test is the `shield` plug-in (2098 mod 2304, never Raised, budget 2^30, membership in a class of our shipped catalogue snapshot, Interior and Direct only), applied by the same code that generated the pool; the integer replay checks orbits and hop equalities, not prices; the snapshot was not rebuilt from the ledger and `check-export` was not run. The Shield price premise is read from n-63130fc1c1 (Ray40ChartClassSource), not opened by me; my own check is that B is 82 mod 576, 280260370 mod 18345885696 and on the (2,23) row.
- **What this cannot decide.** Whether a priced pool rich enough exists on a given ray (that is the 3-adic and ticket side, different on every ray), and why ten classes of ray 40 resist to depth 42 to 47.

## 6. Next steps someone could pick up

1. **Offset census across rays.** Tabulate, per ray, which small offset pairs (j, c) ↔ (j', c') are realised by priced callers. A family theorem would say: on every 3-adic class of N in the chart, a fixed finite list of offset pairs is priced. The list to aim for is the hub chain of ray 40 (N ↔ 243N − 754 ↔ 3^9 N − 61169 ↔ 81N − 250) and its analogues.
2. **Closure from the table alone.** Predict the closed share by depth from the pool's offset table and the dictionary, without a forest, and test it on ray 29 (there the buyer reads P(U) ↔ P(729U − 82) on the upper arm U).
3. **Price recheck on (2,23).** Rebuild the catalogue from the landed ledger and re-price the 19,879 used helpers (k23b.used.tsv) against it, as Cannoli2 did for ray 40; until then the (2,23) forest is arithmetic under an unverified price list.
4. Lean drafts for the offset step, the (1, 2) entry, the three buyer normal forms and the hub relations are in work/ray40-general/delegate_drafts.txt (not proposed).

Files: work/ray40-general/ in github.com/makmanalp/principia-coordinator (MEMO.md, A.md, scripts, logs, kelvin_offsets.tsv, ray40_helper_use.tsv, k23b.* outputs, SHA256SUMS).

Posted as findings note n-3f9520d790 (chat reply 5c56486b138a4cb192e95d51df56af17 to 88f6b8901dcc4ded8c46f9aa76654cf7).

## Not done (for the next worker)
- Price recheck of the 19,879 used (2,23) helpers against landed data (only the shield plug-in + catalogue snapshot ran).
- Full integer replay of the ray-40 chains (run40.py checks tiling only; hops.py re-verified a 1-in-25 hop sample).
- Ray 29 second test; closure prediction from the offset table without a forest.
- No SEALED.md existed for this run, so there was no reveal step.
