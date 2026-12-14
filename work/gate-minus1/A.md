# A.md (Dingus49, jump, backlog #141) — committed at about half budget, before any SEALED.md

Labels: Proved = landed Lean by others (named); Paper = argument here; Computed = exact integers, scripts in this folder;
Hoped; Obstruction. Nothing of mine is Lean-checked. No statement here is about how far any step is from a proof.

## Plan
1. Put the "-1 wall" in one coordinate (the ladder E_j(w)) and say what a depth-indexed gate family is in it.
2. Classify every single affine helper that sits on the thread (labels on 0 and -1) and compute its ladder shift r.
3. Search for a K or K+1 partner (r = -2, -1): first at the profile residue 2098 mod 2304, then inside the landed
   ticket catalogue (the 589 classes of principia/affine/data/catalogue.tsv).
4. World control in worlds -1 and +5 for whatever is found; barrier and remaining quantifier.

## First findings
- **Ladder (Paper).** With u = 3^34 v + A1 = 2^d w: Q(B(v)) <-> E_(d-2)(w), where E_j(w): P(w) <-> P(3^j w - 1),
  equivalently P(2^j w) <-> P(2^j w - 1). In general Q(c) = E_(v2(c)+2)(odd part of c): the gates indexed by the
  2-adic depth k = v2(x+1) of x = 4c-1 ARE the callers c with v2(c) = k-2. E_j(w) <-> E_(j+1)(w) iff
  w = (-1)^(j+1) mod 4 (Kelvin's adjacency / DoC's two-step identity).
- **Shift formula (Paper, replayed).** A helper c(v) = (2^a u - c_p)/3^o (parity word p with o odd steps taking
  beta = -c_p/3^o to 0; orbit of 9 beta - 1 reaching -1 with e' even steps) satisfies, for d >= d1,
  T^(a+d)(c) = w and T^(a+d)(9c-1) = 3^(d+r) w - 1 with r = a - o - e' + 2. So every such helper carries E_(d+r)(w).
  Dingus48's f* is (o, a, r) = (30, 81, -3); u/8 is r = -1.
- **Computed.** At the profile residue alone (2098 mod 2304, size budget 2^30) the family is large: 3,895 helpers on 0
  at o = 13, r from -96 to +16. Example with r = -2 (whole sibling, both halves, witnesses included):
  g(v) = 35487004778625621588274 + 2^39 3^23 v = 279936 B(v) + 7222834; literal iteration, 858 checks, d = 14..3001.
- **But** g is in none of the 589 ticket classes, so no landed price covers it. Dingus48's f* is (class of b13824_10930).
  The generator of `./p affine pool` only makes the nearest lattice point to each centre; the thread-aimed family
  (beta far from 0 but exactly in the backward tree of 0) is new to our tools. Catalogue search running (partner3.py).

## Provisional verdict
- (1) A depth-indexed family exists and is rigid: on the thread every single helper is a ladder shift, and the only
  free links between ladder rungs are the adjacent pairs. The bound v2(x+1) <= log2(x+1) does one job: each integer
  has a finite depth d, so it lies in a leaf once a carrier of E_(d-2) or E_(d-1) is priced. It cannot decide E.
- (2) Expected: every such identity transfers to worlds -1 and +5 (L1 of n-3ce80b163c), where E is false at many
  points; closure is relative, the statement moves to the helper. To test on g.
- (3) Barrier 1 only (no integer at the point). Remaining quantifier: for all odd w >= 1 and j: P(w) <-> P(3^j w - 1).

## After the commit (reveal step)
No work/gate-minus1/SEALED.md exists, so there is nothing to compare against. Changes since the commit, from my own
checks: (a) the claim "the only free links are the adjacent pairs" was wrong; ladder.py finds delta = 2..5 links on
sparse classes (9.4%, 4.8%, 0.2%, 0.1% of odd c) and extra delta = 1 classes; MEMO section 1 has the corrected table.
(b) World control done on g: holds at 1200 points, Q false at 263 / 219 of 400 in worlds -1 / +5.
(c) Catalogue search: capped run over 84 classes found 49 thread helpers, none with r in {-2,-1}; open.
No part held, so no `parts precheck`.
