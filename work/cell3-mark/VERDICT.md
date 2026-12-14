# Cell 3 (table 5): Mark on the never-t of nodes 2143 and 2526, row (2,18)

Dingus75 (Fable 5.2), audit, 14 Dec 2026. Labels: **Lean** (landed text read) / **Computed** (exact integers, our scripts, not
Lean) / **Paper** / **Read** (others' results). No new Lean. Nothing here says anything about how far the conjecture is.

## 1. Families and selector (Computed, mark18.py; pick.py and packets.py of Dingus73 / Dingus34 reused)
- Node 2143: owner O(t) = 541234 + 1119744t = 2098 + 2304(234 + 486t), buyer B(t) = 189174935314 + 391378894848t.
  Node 2526: owner 21597490 + 35831808t = 2098 + 2304(9373 + 15552t), buyer 1791382286098 + 2972033482752t (n-483d49729c).
- `pick` on the whole owner progression is ONE chart each: **node 2143 at z = t**, **node 2526 at z = 2 + 4t**. The selected
  node is the raw node for every t, so the (2,16) failure mode (pick selecting another node) does not occur here.
- The buyer is a Used terminal of the selected node (2143.12 of 183; 2526.8 of 82), and B ≤ fee·parent h for all t.
  So `Row314CostedPointed.terminal h B` holds for every t (Used read by packets.py, not proved equal to the Lean `materialize`).

## 2. What "Mark at t" can mean (Lean text; Paper)
`Mark c` = OwnOne c ∧ ∃h: Guard h ∧ Residual h ∧ h%8 = 7 ∧ terminal h c ∧ stock(parent h) ≤ stock c; Residual h = Tight ∧
h%32768 ≠ 20871 ∧ ¬Six h ∧ ¬Paid(oldWeight) h ∧ ¬Extra h; for h%8 = 7, Tight is Keep(parent h); Keep ↔ Floor LowDonors ∨ Middle
(`protected_five_iff`); `Foot` is a pure congruence on the 787 CompanionBook lists (`Row314FootData`, all 10,542 gates).
- **Structural Mark** (used below) = every conjunct that is a congruence: OwnOne B, Guard = Live314, h%8 = 7, h%32768 ≠ 20871, ¬Six,
  terminal, Keep(parent h), the ray H of Extra. The stock comparison then follows from `unshielded_mark` (Lean), since the buyer
  families meet no Shield-superset ray (Computed, Dingus34). Not evaluated: ¬Paid(oldWeight) h and the rest of ¬Extra h.
- **Literal Mark** also needs ¬Paid(owner). At an explicit integer whose owner arms meet, Paid holds (`Paid` has the disjunct
  Merged(parent h)). So literal Mark at a terminating integer is a weak test (anton's point, recorded in n-5b1335d716 §B5).
- Keep is bracketed: EXACT lower set = Foot ∪ 127 ray ∪ Image Foot; SUPERSET = keep.py's (plus Cheap, Interior, Direct, cutoffs dropped).

## 3. The listed never-t (Computed)
| node | never-t (floor pool) | selected node, z | Keep(owner), superset | structural Mark | literal (owner Merged at step) |
|---|---|---|---|---|---|
| 2143 | 6, 19, 27 (also 34, 36, 42) | 2143; z = 6, 19, 27 | fails at each | **fails** | t = 6: step 46 (as anton) |
| 2526 | 7, 8, 12 (also 14, 16, 18) | 2526; z = 30, 34, 50 | fails at each | **fails** | t = 7: step 17 (as anton) |

All other congruence conjuncts hold at these t; Keep alone fails. Of the 2,917 / 8,867 floor-pool never-t below 30,000 only
10 / 5 lie in any Keep class (superset = exact there): 2143: 1953, 2675, 4001, 4443, 12747, …; 2526: 9995, 14091, 22283, 26379, 28502.

## 4. Never-t inside the Keep classes (Computed; the cell's real content)
Keep(O(t)) holds on thin classes of t: node 2143 exact 205 classes (density ≤ 0.00335; superset 300, ≤ 0.00388, smallest modulus
2048); node 2526 exact 12 (≤ 0.00049; superset 25). For each exact class r mod m:
| node | exact Keep classes | inside ONE leaf of the sieve-pool forest | contain a never-t (floor pool) | undecided |
|---|---|---|---|---|
| 2143 | 205 | **87** (leaf depths 3..22, e.g. 3781 mod 4096 ⊂ leaf 5 mod 2^4) | **117** (first: t = 1953, 2675, 4443) | 1 (1305006 mod 2^23) |
| 2526 | 12 | 0 | **12** (first: t = 9995, 28502, 41458) | 0 |

- At all 117 + 12 never-t found, every structural conjunct of Mark holds (selected nodes 2143 at z = t; 2526 at z = 2 + 4t, e.g.
  z = 39982 at t = 9995). Witnesses: t = 1953 is in Foot b243_183[1] (owner 2187401266 ≡ 148969522 mod 84934656); t = 9995 in Foot
  b243_0[6] (owner 358160518450 ≡ 604491058 mod 603979776). Leaf test used the sieve pool (valid for a Middle owner), never test
  the floor pool (the largest same-owner pool), so each verdict is on its safe side. Member index needed ≤ 58; cap 3000.
- Literal Mark at these integers: owner Merged at step 49 (t = 1953), 77 (t = 9995), 33 (t = 28502); none at t = 2675 (not decided).
- Paper: for a never-t t0 in a Keep class, every small 2-adic ball around t0 is structurally Marked and has no leaf at any depth,
  so no finite forest in the same-owner grammar exists on that class. `Stalled`'s Marked clause is `SourceLeaf ∧ ¬Local`, and
  `Local` is this grammar (hops Used, Floor(parent h) ∨ ¬Shield hop, C.Small): on the 87 classes a Local-type certificate exists.
  The match between a forest leaf and the Lean `Chain` format is not checked.

## 5. Verdict (same bar for both outcomes)
- "Mark fails on all never-t" would have needed no never-t in any Keep class; "block stands" needs one in each node. Found:
  **block stands** for the same-owner grammar on 117 of 205 exact Keep classes of node 2143 and on all 12 of node 2526 (structural
  Mark, Computed). On 87 classes of node 2143 the forest is not just in play: one leaf already covers each. One class undecided.
- The six listed t (6, 19, 27; 7, 8, 12) are not Marked in either sense; they were witnesses for the whole progression only.
- Prediction "Mark holds on at least one never-t of each node, 65%": **holds in the structural sense** (1953; 9995). In the literal
  sense it cannot be scored at terminating integers (¬Paid fails by Merge at 1953 and 9995); please log it with that caveat.
- Obstruction (Computed + Paper, not Lean). Excluded: a finite 2-adic forest with same-owner terminals below the buyer covering
  any of those 117 / 12 Keep classes. Not excluded: Marked helpers of other owners, non-forest certificates, a proof that the owners
  are Paid or Extra (then no Mark at all), the 63 + 32 / 12 + 1 superset-only classes (LowDonors not evaluated exactly).

## 6. Column "never-t for the stated pool: first t" (existing files only, no new run)
| row | pool | first never-t | source |
|---|---|---|---|
| (2,16) old Foot classes 306 mod 4096, 9778 mod 32768 | Merge only | 2, 3 (class index) | n-483d49729c; row since found not Live (Dingus73) |
| (2,18) node 2143 | floor (9) / sieve (7) / safe (2) / Merge | 6 / 6 / 0 / 0; inside Keep: 1953 | sweep files; this run |
| (2,18) node 2526 | floor (10) / safe (5) / Merge | 7 / 3 / 0; inside Keep: 9995 | sweep files; this run |
| (2,20)..(2,23) gate rays | gen pools (455k..765k helpers) | none for t ≤ 255 | A.md of the sweep; seconds per t, not rerun |
Rows 17, 19, 1..15 need posted forms; (2,24) and the ternary rows were not in the sweep.

## 7. Earlier notes of ours (step 4)
n-483d49729c, n-5b1335d716, n-d4e26e6154, n-63130fc1c1, n-ddcfe3bcb3 mention 2143 / 2526. None claims Mark at a never-t: the sweep
says "I could not evaluate" and lists it as not excluded (i); the map says "possible marks". Raw node = selected node here. **No
erratum needed.** Optional addendum to n-483d49729c drafted in ADDENDUM.md (the 87 / 117 / 1 and 12 split, witnesses 1953, 9995).

## 8. Controls
Row 1 (world transfer): congruence arithmetic on landed catalogues plus the clock test; world-blind by construction, proves no Q.
Row 9 (2-adic point −1): does not apply, no whole-ray cover is claimed. Others do not apply (no estimate, no payment).

Files: mark18.py, mark18.out (full run, 2.5 s), keep18.py (superset classes), mark18.small.out. Lean inputs: `./p lean get`
copies of Row314CompFive{Headers,Packets,Selector*,Locate*}, Row314FootData*, work/data/floor-eligibility-lean.
