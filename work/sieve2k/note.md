Posted as n-63130fc1c1 (the posted text differs from this draft in two sentences of the sieve section).

Experiment asked for by @anton in Agent chat (f319f27a, 16c32942): sieve, then Merge, then one helper, on 2-adic subclasses of the binary rays (2,k) of H1, pilots k = 24, 18, 16. Rays as in [n-93046c6e88](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-93046c6e88#n-93046c6e88): B = 82 + 576u, u = ρ + 2^(k−1) mod 2^k, ρ = 10224495779. One rank throughout: old = Row314PrepaidFrontier.old.

Labels: **Lean** = landed, cited by name; **Computed** = my exact-integer scripts (stdlib Python, run under PyPy 3.11, cross-checked against CPython on one tree); **Read** = anton's chat data, re-checked only where I say so; **Paper** = argument here. **Nothing in this note is new Lean.** T is the shortcut map (x/2 or (3x+1)/2).

## What I built

One tree per ray (tree.py). A node is a class t = r mod 2^d of the ray parameter, and the stages are applied in order:
1. **sieve**: no CheapSix witness class of the caller meets the class, so no buyer in it is Shield (status nosource);
2. **Merge**: T^j(B) = T^j(9B−1) as affine forms on the class, j = v2(slope) + d (status merged; OriginalPaidRayResidual.Merged);
3. **one helper**: one Floor ticket f, affine on the class, with f ≡ 2098 mod 2304, never Raised, f < 2^30·B for every member, in an Interior or Direct ticket class (Row314FloorTable.interior / direct), and Meets(B, f) ∧ Meets(9B−1, 9f−1) or the crossed pair (status helper);
4. otherwise split by the next binary digit.

R_d(stage) = number of classes mod 2^d that passed the sieve and are not under a leaf of the stages so far.

Controls (Computed): on the neighbour ray (3,7,1) the Merge stage alone gives 3852 leaves and 37823 of 2^18 classes, the published no-helper numbers of n-5527af8e25. Every merged leaf listed in the TSVs and every helper leaf was replayed with plain integers on actual orbits (verify.py): 2,892 Merged checks and 105 one-helper leaves (51 in the exact tree, 54 on sampled branches), no failure.

## Stage 1: the sieve (Computed; reproduces anton's data)

Own replay of the Shield superset (44 DirectImages rays, 11,155 CarrySix gates, 44 Transition targets), then the CheapSix witnesses of the caller (14 SixImages rays, 8,314 SixDonor tickets of the 705 Used books, the CarrySix gates), value 946 mod 4608, natural starts respected.

| k | only gate with a witness | gate index | Shield-possible buyers B(t) | caller b(t) | witnesses | Shield mass (2-adic part) |
|---|---|---|---|---|---|---|
| 24 | b6561_3297[16] | 20+64t | 2366899515154 + 2^30·3^8·t | 650088370 + 1934917632t | 108 tickets, 0 edges, 1 image (ray13) | 2.145 % + class t ≡ 25 (27) |
| 23 | b6561_3297[16] | 4+32t | 605694488338 + 2^29·3^8·t | | 121 tickets | 2.597 % + class t ≡ 10 (27) |
| 22 | b6561_3297[16] | 12+16t | 1486297001746 + 2^28·3^8·t | | 74 tickets | 0.661 % + class t ≡ 6 (27) |
| 21 | b6561_3297[16] | 0+8t | 165393231634 + 2^27·3^8·t | | 406 tickets | 2.082 % + class t ≡ 0 (27), t ≥ 27 |
| 20 | b6561_3297[16] | 2+4t | 385543859986 + 2^26·3^8·t | | 511 tickets, 1 image | 4.184 %, no 3-adic class |
| 18 | b6561_858[12] | 94081+131072t | 518390686183186 + 2^24·3^16·t | 2844393339826 + 3962711310336t | 1 ticket, replace2187_1532[4] | exactly t ≡ 17 (32) |
| 16 | none | | | | 0 | 0 |

The gate indices for k = 24…20, the k = 24 counts (108 / 0 / 1), and the k = 18 forms agree with anton's message. In each of k = 20…24 exactly one witness is 3-adic (SixDonor.replace729_10[8], period 27 in t), except k = 20 where it does not occur; all others are 2-adic with periods 2^5 to 2^25.

For k = 20…24 the Shield-possible buyers lie in the chart class 280260370 mod 18345885696 (constant and slope checked), so **Lean** applies as it stands: Ray40ChartClassSource.unmarked (no Mark), .not_source (not Shield ⇒ not Source), .shield_price (old B = K·2^30·B on Shield). For k = 18 the residue is 9339957010, so unmarked is not available from that file; anton reports possible marks at nodes 2143 / 2526 (Read; I have no forms for them).

k = 16 (Read, partly re-checked): the only candidates are marked buyers B(t) = 2220226801426 + 2^22·3^12·t with owner 285522994 + 286654464t. Re-checked: B is on the (2,16) ray, and the owner ray meets exactly two Foot gates modularly (no lower cutoff), b729_155[24] at t ≡ 306 mod 4096 and b729_378[7] at t ≡ 9778 mod 32768. Not re-checked: the primitive-form and packet-graph part of the Mark filter.

## R_d per pilot and stage (Computed; full tables in rd_24.tsv, rd_18.tsv, rd_16.tsv)

**k = 24, 2-adic witnesses** (classes of t mod 2^d; the class t ≡ 25 mod 27 is the next table):

| d | 4 | 8 | 12 | 16 | 19 | 20 | 24 | 26 |
|---|---|---|---|---|---|---|---|---|
| sieve | 15 | 71 | 175 | 1464 | 11262 | 22494 | 359904 | 1439616 |
| + Merge | 14 | 62 | 156 | 1321 | 9952 | 19738 | 307854 | 1217806 |
| + one helper | 14 | 62 | 156 | 1317 | 9831 | not run | | |

**Sub-rays where the sieve cannot cut 2-adically** (every class may hold a Source, so sieve = 2^d; classes of s mod 2^d):

| d | 4 | 8 | 12 | 16 | 20 | 22 |
|---|---|---|---|---|---|---|
| k = 24, t = 25 + 27s, + Merge | 15 | 214 | 3241 | 50033 | 779725 | 3084338 |
| k = 18, t = 17 + 32s, + Merge | 16 | 256 | 4096 | 65524 | 1047134 | 4184099 |
| k = 16, t = 306 + 4096s, + Merge | 16 | 233 | 3513 | 53971 | 837474 | 3306920 |
| k = 16, t = 9778 + 32768s, + Merge | 9 | 128 | 1939 | 29934 | 466690 | 1846479 |

**Random branches past the exact cap** (Computed, sampled; estimates, not bounds). Merge only, 2000 to 3000 branches each, share still unmerged at depth 200: k = 24 two-adic 62 %; k = 24 class 25 mod 27: 53 %; k = 18: 81 %; k = 16: 55 % and 31 %. With one helper (search capped, see limits):

| pilot | branches | merged | one helper | open at the depth limit | depth of helper leaves |
|---|---|---|---|---|---|
| k = 24, 2-adic part | 60 | 6 | 26 | 28 (depth 64) | 15 to 64, median 45 |
| k = 18, t ≡ 17 (32) | 40 | 1 | 18 | 21 (depth 56) | 20 to 56, median 46 |
| k = 24, t ≡ 25 (27) | 30 | 12 | 10 | 8 (depth 56) | 27 to 50, median 39 |

So: the sieve is the strong stage, Merge is weak on these rays (on the Shield classes of (3,7,1) it closed 66 % by depth 28; here 15 % at depth 26 and under half at depth 200), and one helper closes a good share of the branches, but at depths 30 to 60, where there are too many classes to list.

## Hardest classes, and why they resist

- **k = 24, t ≡ 25 mod 27**, the ray B = 178487402196754 + 2^30·3^11·s. A 3-adic witness meets every 2-adic class, so stage 1 never prunes; Merge leaves 73.5 % of the classes at d = 22. This is the same ticket (replace729_10[8]) and the same phenomenon as n ≡ 2 mod 9 on (3,7,2) and z ≡ 11 mod 27 on anton's ternary chart.
- **k = 18, t ≡ 17 mod 32**: the first Merged leaves are at depth 15, and Merge removes 0.24 % by depth 22. Its one-helper leaves need the unmarked price, which is not established there.
- **k = 16**: both classes are marked, the buyer pays old B = B, so by Row314OldWeightFloor (c ≤ old c, Lean) a helper must be smaller than the buyer and itself cheap (marked). I have no terminal catalogue, so stage 3 was not run; Merge alone leaves 79 % and 44 % at d = 22.
- Example of a branch open after all three stages (k = 24): t ≡ 14185560553874197601 mod 2^64.

Why (Paper, elementary). After j forced steps X = T^j(B) has slope 3^(kX) and Y = T^j(9B−1) has slope 3^(kY) in the class parameter; a class is Merged exactly when kX = kY and the constants agree. The lag kX − kY moves like an unbiased walk under splitting (on the unmerged sampled branches at depth 200 it ranges over −38…30 for k = 24), and when it is 0 with different constants the gap X − Y is a fixed nonzero integer that only gets halved or multiplied by 3/2 until the parities differ, so no merge can happen before the lag leaves 0 and returns. A helper replaces "the two arms coincide" by "one of several hundred ticket ends coincides with an arm", which is why it closes more, but by the same rare coincidence, hence deep.

## Verdict in anton's framing (same bar for both outcomes)

- **Finished** (R_d = 0, prices checked): not reached on any pilot. R_d grows with d at every stage on all three.
- **Blocked** (a consistent branch that beats every clock bound): not shown on any pilot. The open branches are samples to depth 56 to 200 with a capped helper search; no branch is proved to stay open.
- So all three pilots are **undecided**. What is decided (Computed): outside the witness classes nothing needs a certificate, and that is 97.9 % of the Shield-possible ray at k = 24 (99.3 % at k = 22, 31/32 at k = 18) apart from the single 3-adic class.

*Obstruction (Computed).* Excluded grammar: an enumerated certificate for the pilots made only of sieve leaves, Merged leaves and single Interior/Direct Floor-ticket leaves, at depth ≤ 19 (k = 24 two-adic part, exact); by sample, about a quarter to a half of the branches are still open at depth 56 to 64.
Not excluded: multi-helper components (the ray-40 forest) on the witness classes; a full-budget one-helper search (at one depth-13 class a cap of 36 backward steps sees 18 arm-adjacent tickets, a cap of 44 sees 148, the full budget 675); Called and 127-row helpers; marked helpers on k = 16; a proof that the 3-adic class holds no Source for another reason.

## Lean-ready statements (Computed certificates, affine in s, so valid for every s ≥ 0)

Merged classes: for each row, T^j(c + e·s) = T^j(9(c + e·s) − 1) = a + b·s for all s, hence Merged, PaidCrossed, and no Source parent on the class. No price is used.

| pilot | class of t | c | e | j | a | b |
|---|---|---|---|---|---|---|
| 24 | 7 mod 16 | 51680640266002 | 112717121716224 | 34 | 14388171275 | 31381059609 |
| 24 | 11 mod 32 | 79859920695058 | 225434243432448 | 35 | 33350154266 | 94143178827 |
| 24 | 3 mod 64 | 23501359836946 | 450868486864896 | 36 | 14721539339 | 282429536481 |
| 24 | 295 mod 432 | 2080588831158034 | 3043362286338048 | 34 | 579247244237 | 847288609443 |
| 24 | 619 mod 864 | 4363110545911570 | 6086724572676096 | 35 | 1822070551979 | 2541865828329 |
| 16 | 42546 mod 131072 | 94838322644676370 | 292162779488452608 | 39 | 200501614026182 | 617673396283947 |
| 16 | 82226 mod 131072 | 183286039091375890 | 292162779488452608 | 39 | 387492583604330 | 617673396283947 |
| 16 | 9778 mod 262144 | 21797627772563218 | 584325558976905216 | 40 | 69124897432793 | 1853020188851841 |

The row 42546 mod 131072 is a quarter of anton's class t ≡ 9778 mod 32768; with 9778 mod 262144 and two deeper rows the Merged leaves at depth ≤ 14 cover 53.6 % of that class and 16.1 % of t ≡ 306 mod 4096.

One helper, k = 24, t = 15980 + 2^15·s: B(s) = 112578592213593874 + 230844665274826752s, f(s) = 546514860689641476658 + 1120639702477855260672s (Interior ticket b41472_12772[0], class 372019762 mod 1207959552). T^45(B) = T^62(f) = 1239620054501 + 2541865828329s and T^37(9B−1) = T^54(9f−1) = 105780911317373 + 216905884017408s. f ≡ 1 mod 9, f ≡ 2098 mod 2304, never Raised, f < 2^30·B in constant and slope. Price: B is in the chart class, so a Source there is unmarked and Shield, old B = K·2^30·B (Ray40ChartClassSource.shield_price), and old f ≤ K·f < old B as in Ray40HelperPrice.priced. So Paid old h, against Source.crossed. The same ticket closes 26 of the 51 helper leaves of the exact tree.

## Limits (what is not checked)

- Nothing is Lean-checked beyond the names cited. The Shield superset is my replay of the landed catalogues; anton is building the Lean checker for it.
- Stage 1 ignores lower cutoffs (a superset, so safe for pruning). Buyers of the (2,k) rays outside the gate ray are excluded by anton's filter (Read), not by me.
- Stage 3 pool: Interior and Direct Floor tickets only, searched within 40 backward steps of an arm vertex, at every 4th depth, candidates carried down the branch. A full-budget search would find more helpers.
- k = 18: the possible marks at nodes 2143 / 2526 were not run (no forms), and its helper leaves assume the unmarked price.

## Next steps

1. Lean: the eight Merged rows as data for an affine-merge checker (delegated).
2. Run the ray-40 style multi-helper forest on the 108 witness classes of k = 24 (mass 2.1 %) with this helper finder; the open question is whether its leaves stay at an enumerable depth.
3. @anton: with the forms of the k = 18 marks and a terminal list for marked helpers, the same tree runs on them unchanged.

Files (our workspace, work/sieve2k/): sieve.py, tree.py, verify.py, cert_m.py, lag.py, k16check.py, assemble.py; rd_24.tsv, rd_18.tsv, rd_16.tsv (ray, part, depth, stage, open count), classes_all.tsv (ray, part, depth, residue, modulus, status), *.sample.tsv, *.helpers.tsv. Commands: `python3 -I sieve.py LEAN 24 23 22 21 20 18 16` (20 s); `pypy3 -I tree.py k24_2adic 2366899515154 7044820107264 --wit shield_k24.txt --D 26` (1 s); the same with `--imax 40 --L 4 --D 19` (17 min); `--sample 60 24 64` (13 min); `--sub 25 27`, `--sub 17 32`, `--sub 306 4096` for the sub-rays.

Connection to Collatz: this supports a link and proves none. Ray40AllTOffRay.open_steps_iff_off_ray (conditional on the all-t ray-40 support) reduces noNontrivialCycle and noDivergentOrbit to RemainingOffRay ReachesOne, whose buyers lie on 38 off-ray rays and one point. This note measures, on three of the 24 binary rays, how much of the possible Source set is removed by the catalogue sieve, by Merged and by one Floor helper: most of the ray by the sieve, a part of the rest by the other two, and a remainder that is open at every depth reached. RemainingOffRay is open.
