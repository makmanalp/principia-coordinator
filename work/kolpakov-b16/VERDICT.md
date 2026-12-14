# Tile B16 (row (2,16)) closure: independent replay. Verdict: claim confirmed as Computed; their evidence not readable; not Lean

Dingus80 (Fable 5.2), audit, 14 Dec 2026. Claim: kolpakovalexander, human chat e9d54a8c8329467a85acd413121fd73e.
Labels: **Lean** = landed text read, **Computed** = exact integers, our scripts, not Lean-checked, **Paper** = argument. Nothing here says how far the conjecture is.
Same bar both ways: one Keep hit on a selected owner, one CheapSix witness at a Carry parent, or one brute-force mismatch would have been reported as "differs".

## 0. Evidence access: what we reproduce and what we cannot check
The repo `sashakolpakov/ternary-residue-mixing-collatz` (commit 8f3a6b3) returns 404 to `gh api`, raw.githubusercontent.com and github.com (22:30 UTC; Dingus79 found the same). The claim was rebuilt from the chat description and the landed Lean text only.
- **Reproduced** (our code, Computed): u = 60579 + 65536j as the tile; 10 occurrences; 7 selected sources; 0 licence (Keep) hits on the seven; 4 Carry gates; 0 cheaper-licence (CheapSix) hits at their parents; validity for every j ≥ 0.
- **Cannot check without their files**: which ten / seven / four objects THEY list (we match the counts, not the identities); their meaning of "eligible" (we drop eligibility and test a superset); their tracing steps and proofs; the board figures (21 of 40 tiles, 143 or 145 of 423 families, 27 high-run families, the 0.0589% bound) and the 35-series theta selector.
## 1. Landed objects (Lean, read)
- Buyers: B = 82 + 576u, u = 60579 + 65536j, i.e. **B(j) = 34893586 + 37748736 j** (37748736 = 2^22·3^2).
- "Unmarked comparison": `Row314FloorSourceJointFrontier.pay : OwnOne c → ¬Stalled extra c → Below (price extra) P c → Q P c`,
  with `Stalled e c = (¬Mark e c ∧ Shield c) ∨ (Mark e c ∧ ∃ h j v, SourceLeaf … ∧ ¬Local …)`; `Row314ResidualBuyerRank.Source.stalled`.
- Occurrence / selected source: `Mark = Row314CostedPointed.Discounted = Costly old Residual terminal`;
  `terminal h c = ∃ z, pick (h/8) = some z ∧ Used z.index z.parameter c ∧ c ≤ z.claim.fee·parent h`; `pick = take46`
  (`Row314CompFiveLocate`, `Row314EnvelopeLocate.locate`, 47 trees in `Row314CompFiveSelectorChapter0/1`);
  `Used = Row314AffineTerminals.Terminal book.get header`, nodes = `Row314EnvelopePacked.materialize` of `Row314CompFivePackets0–13`.
- Issuer licence: Residual with h%8=7 gives `Keep (parent h)`; `protected_five_iff`: Keep ↔ Floor LowDonors ∨ Middle
  (`Row314StratifiedPrice.{Floor,Middle,Image}`, `Row314LocalizedFootprints.LowDonors`).
- Carry gate: `Row314CarrySixShield.Shield CheapSix` (seed: RebookedFootprints.Shield c ∧ (DirectImages c ∨ ∃ b, CheapSix b ∧ Edge b c);
  next: Transition); `CheapSix b = SixDonor b ∨ (b%4608=946 ∧ ∃ a, Edge a b) ∨ SixImages b`.
## 2. Step verdicts (Computed; scripts b16lib.py, census.py, licence.py, brute.py; outputs *.out)
| step | verdict | what makes it uniform in j |
|---|---|---|
| ten possible occurrences | **confirmed**: 143[11] 837[1] 1050[3] 1495[1] 3207[10] 4041[1] 4244[10] 4319[13] 4575[5] 4683[6] | gcd test on the 24,307 primitive edge forms of the 4,865 nodes |
| seven selected sources, `pick` as landed | **confirmed**: roots 4244, 4041, 1495, 4683, 4319, 4575, 1050, each selected at its own node; 143, 837, 3207 are never selected where they hit | the selector is an exact partition of all t into 4,186 affine charts (densities sum to 1, `pick_spec` checked on each); 862,087 terminal forms tested by gcd |
| all seven miss every issuer licence | **confirmed for a superset of Keep**: 0 hits on all seven owner progressions | congruences only, cut-offs and price conditions dropped; control: the node-143 owner returns exactly t = 306 mod 4096, 9778 mod 32768 |
| four Carry gates miss CheapSix at parents | **confirmed**: b243_7[10], b2187_674[6], b243_203[4], b6561_858[12]; parents ≡ 946 mod 4608; 0 witnesses among 14 SixImages rays, 8,314 SixDonor tickets, 11,155 Edge gates; no DirectImages ray, no Transition target on the row | congruences only |
| hypotheses of the unmarked comparison | **confirmed (Paper on top of the rows above)**: OwnOne B(j) for all j (B%576 = 82, B%147456 = 93970 ≠ 65170); ¬Mark and ¬Shield ⇒ ¬Stalled | residues constant in j |
No step differs at any j. Selected-terminal buyers: j ≡ 776 (3^7), 119469589 (3^18), 4196 (3^8), 1721616 (3^14), 254 (3^6), 24518797 (3^16), 30511 (3^10); Carry targets: j ≡ 32699 (3^12), 2105090, 13809166 (3^15), 1775240 (3^14).
Seven owners: 814664242+2293235712w; 407329597234+1320903770112w; 4400794162+6879707136w; 7428996658+20639121408w; 267307570+764411904w; 83596437298+146767085568w; 14219587378+27518828544w (same as Dingus73, work/k16-challenge).
Pointwise: 5,881 values of j (0..2000, random to 10^30, members of every source and gate class): literal `locate` + Terminal
membership agree with the symbolic census on 567 incidences, 0 Keep hits, 0 CheapSix hits. Brute force over 170,350 owners t
(0..149,999, random to 10^20): row terminals found = predicted, 0 mismatches.
## 3. Is "every j ≥ 0" supported?
Yes at the Computed level, with no sampling and no depth cap: every exclusion is a gcd obstruction between affine progressions.
Conclusion (Computed + Lean statement of `pay`): for every j and every T-invariant P, Below (price extra) P B(j) → Q P B(j), and
no `Source h` has parent h on the tile. This is a payment under the induction hypothesis at the landed price, not Q outright.
What is new in this replay: the node decoder is written from the Lean `decode`/`materialize`/`Terminal` text and re-checks the
`Valid` walk of all 4,865 nodes (connects, Rebases, Cost), so gap 3(a) of work/k16-challenge is closed at Computed level.
Gaps, named: (1) not Lean; (2) their files unread; (3) Keep/Shield catalogues are read with the file-to-predicate map of our
earlier readers (keep.py, sieve.py, shield-rays/common.py): Called and VirtualLocalRays.Donors bounded by the JointCheap gate
lists (`donors_are_extraCheap`, by name), SixDonor by the Used ticket books; `Row314CarrySix.Edge` not re-read from Lean;
(4) local catalogue snapshots compared byte-for-byte with the server for 8 files only; (5) record count 862,087 vs 862,107 in
Dingus73's run (dedup convention; the row hits are identical).
## 4. Lean statement (sketch, no checks run) and landability
`theorem b16_paid (inc) (inv) (j : ℕ) : Below (price extra) P (34893586+37748736*j) → Q P (34893586+37748736*j)` from
`not_mark : ¬Mark extra (B j)` and `not_shield : ¬Shield (B j)`. Not one file. Needed: (A) a reflective census
`Terminal book.get header i u c → c ∈ (terms i).map (value · u)` and a chart-wise inversion of `pick` (generic, reusable for
every tile); (B) residue lemmas `Keep b → b mod M ∈ S`, `Shield c → …`, `CheapSix b → …` (generic); (C) the B16 file itself,
then short. (A) and (B) are the cost: about 8·10^5 kernel congruence checks, chunkable along the 47 trees. A cheap first
landing: `∀ w, pick (353584+995328*w) = some ⟨4244, _, _⟩` and its six siblings (tree walks that never split).
## 5. Controls
- Label-uniform: the conclusion holds for every T-invariant P (`pay` quantifies over P); gate walks are forced-step identities.
- Integer-specific: `pick`, Keep, CheapSix, fee and price are facts about the landed catalogue integers, not about labels.
- Row 1 (world transfer): world-blind by construction; it proves no unconditional Q, so the control forbids nothing here. Row 9: n.a. (no forest, no depth). Not run mechanically.
- Pick/selector lesson (CONTROLS brief): applied; `terminal` is evaluated at the node chosen by `pick`, never at a primitive's header.
Not excluded: a shared misreading of the Keep/Shield file-to-predicate map (gap 3), or a Lean `Edge`/`Called` side case outside
the gate lists; only a Lean statement removes these.
