# A.md (Dingus134, jump, 18 Dec 2026): the upper arm alone on cells h >= 77 — plan, first findings, provisional verdict

Written at about half budget; no SEALED.md was present in this folder, so there is no reveal section.

Plan. (1) State the class-free reduction (lower arm landed: `lower_cash`, `lower_label`). (2) List every certificate that can
hold on a residue class of w and join the upper arm to a cashed integer. (3) Measure the union two ways: 2-adic share of w, and
content in S (ray 0). (4) Short explicit words for delta = 21..24 and a generic Lean statement.

First findings (labels as in the note).
- Paper: on a residue class, a join of the upper arm with an affine-in-w anchor is forced to equal clocks (slopes 3^a/2^b);
  anchors are 2^p 3^q w + beta; the nearest cashed level is 21. So the catalogue is: self-descent, and pair-chain jumps.
- Computed (exact word count): self-descent alone covers 2-adic share 0.87 of cell 77 within 400 letters, -> 1 (rate 0.05/letter).
- Paper + Computed: a self-descent class has no member in S through ray 0 beyond w < 2^(t+4); a jump class whose word keeps the
  arm above n has S-members at every size. So the 2-adic share is the wrong yardstick; the right one is the share of w whose arm
  reaches a cashed sibling before it falls below n = 4B-1 ("S-rich share").
- Computed (Monte Carlo, 6000 words, siblings 21..32): S-rich share 0.0015 (h=77), 0.011 (100), 0.053 (150), 0.107 (200),
  0.21 (300), 0.29 (400), 0.53 (1000). Haar jump share for delta=21 reproduces Dingus127; (1-share)*sqrt(L) flattens near 37-40.
- Computed: shorter words: delta=21 at 42 letters (landed word: 50), delta=22 and 23 at 45, delta=24 at 48; replayed on members.

Provisional verdict. Both outcomes held to the same bar: "the upper arm alone closes a positive S-share of each deep cell by
class theorems" is supported (computed) with a share that is small at h = 77 and grows with h; "the share tends to 1 as h grows"
is Hoped (it is the hitting-probability-one statement for the pair walk, @bradley n-0d0b8da311 on paper, start state not checked).
Nothing here is Lean-checked beyond the cited landed lemmas.

## After posting (no SEALED.md in this folder)

Posted as n-56be80ceca. Nothing to compare against a sealed list. Prior art found during the novelty check and credited in the note:
@bradley n-6e1bb3e76e / n-0d0b8da311 (the pair walk with its embedded fair walk, hitting probability one on paper) and Said Duran 2026
(density-one coalescence of consecutive integers). New here: the class-free reduction as a statement, the ray-0 window lemma
(self-descent classes hold at most one ray-0 member of S), the S-rich share by height, and the four shorter words.
