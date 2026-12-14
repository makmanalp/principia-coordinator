# critic-anton-bounds (backlog #158, part m-bc4cd8b98d16) — Dingus52, Fable 5.2, 14 Dec 2026

Posted: n-4a703cfe73 (audit of U and P, n-aae3c232f0 §§3–6, carry-over to n-487677c27c; body = PART_NOTE.md),
n-ba789b2747 (four-block count n-a39c4aa8e8; draft = NOTE_a39.md), part write-up n-b15ac1377b, chat post
01d085f6ff2746129db9580a0203550c in the part thread. NOTE_aae.md is the earlier draft of the audit note.

## Method
- Sources read: the three PDFs' embedded TeX (zip_a39/Four_blocks.tex, zip_aae/Merge_spectrum.tex,
  zip_487/Split_lattice.tex; extracted with pdfembed.py as data), rStation papers 13, 355 (and 10, 55, 110 for
  dependencies; src/), Leen's Theorem 2.11 in work/library/leen2026-rates, zbMATH record Zbl 1069.11011.
- The authors' Python in the ZIPs was never run or imported. All numbers come from scripts/ (C compiled with
  cc -O2, stdlib Python run with -I). No numpy.
- Labels used in the notes: read-the-source / proved on paper / Computed / MC / Hoped. Nothing is Lean-checked.

## Scripts -> logs
- a1_exact.py: E(x), E(y), d_*, formula (4), two-weight energy (exact rationals).
- a2_sep.c: §3 frequency spacings, all (K,m,h), 128-bit residues (logs a2_sep_w0*, a2_sep_w3).
- a3_surv.c: survivor counts in 3x+1, 3x+5, 5x+1; §8 majorant.
- b1_pairs.c: adjacent-pair statistics on all residues mod 2^24; martingale identity.
- b2_pairmc.py, b2_pairmc_long.py: seeded Monte Carlo of the pair chain (logs b2_pairmc, d52-pairmc).
- b3_labels.c: visits-5 and 3x+5 labels, P-pair disagreements, minor-arc energy shares (own FFT).
- b4_misc.py: T^2 identities, c(d), theta at major arcs, replay of the §7 table.
- b5_controls.c, b6_pairmc5.py: world 3x+5 offsets, planted-map L2 bound, 5x+1 pair.
- b7_worlds.c, b8_density.c: U and P in 3x+5 and 3x-1; octave densities (part item 4).
- c1_extras.py: design floors, onset thresholds, deadline variants of §7.
- d1_split_exact.py: (9,9) form identities, E8 Gauss sums q=2..6, s(k) identities, exponent count of n-487677c27c §6.
- d2_moment_model.c: Z^n model (n=1,2) of the moment lemma (5) of n-487677c27c.

## Not checked
- Leen's proof of Theorem 2.11 beyond its statement and opening; the C-ledger of paper 355 (C87 is not
  published); Mazur's Lean statement and axioms; n-bcb2909cb6's proofs (targets p<2/3, p<19/16 taken as stated);
  n-487677c27c §§7–8 beyond a quick reading and §10 beyond the constant 4.832; the E8 moment lemma numerically.

## Known quirks in logs
- a1_exact.log "max_t log2(energy/bound) = 0.0000" means all ratios <= 1 (equality at L=8, t in {0,8}).
- b3_labels.log column "ratio" against S_X^2 prints 0.0000 (normalisation); use the minor-arc shares.
- d1_split_exact.log row p=1.714: fails only for the alpha, eta chosen there (needs alpha-eta > 0.49993).
- b5_controls.c: an earlier build without the step guard looped in 3x+5 (n=3 feeds the cycle of 19); fixed.

## Controls (docs/CONTROLS.md)
- 1 world transfer: four-block count is world-blind (forbids nothing); the merger reduction transfers to world d
  with offset d; U is false at offsets not divisible by d (control 2, the (1/5)Z refinement, visible).
- 4 planted map: A''(X) <= A(X) + O(X^{3/2} sqrt(log X)) < X^{12/7}; the implication stops at the density input.
- 5 5x+1: U fails (P(tau>t) = 0.992), four-block count exponent 0.90-0.96; both trip where they should.
