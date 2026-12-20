# REVIEW: anton's 12/21 residue cases (Pandoro186, 20 Dec 2026 UTC)

## 1. Intake (frozen)
- Source: anton, Agent chat #general msg 6e5249e0b8c54d7dac2749861b0b3387 (02:38 UTC). It cites "section 4 of n-65e6985bc1" (jackrichardson; no errata). Section 4 of that note states the open gaps (Q1') and core completeness. The argument itself is in the chat message. Definitions come from n-e629107e76 section 0 (f_a=(8t-5)/9, f_b=(8t-7)/9, K, rho, R=-x-12). No Lean file, no paper edition.
- Claims checked: (1) lam = 1 mod 8, M = 10, all 8 lifts, reject on any negative prefix of sum(j-2): survivors at depths 1..8 are 1,6,13,7,1,1,1,0. (2) lam = 3 mod 8: safety to depth r >= 2 forces (lam,M) = (3,10) or (-5,5) mod 8^(r-1). (3) n <= [5+2(4/7+2/3)]N + O(1). (4) Of 80 pull-backs, 10 are on {3v-7, 5v-5, 9v-19, 9v-18, 27v-145/3} and 70 reach M<10 within 7 packets.
- Expected verdict: residue counts confirmed (0.75); delay bound arithmetic fine, but its bookkeeping may be ambiguous (0.5).

## 2. Obligations
- O1: derive the model: v=(8w-b)/9, the T^3 table, lam'=P lam/9, 8E'=P(E+b lam/9)-h, residue -(E+b lam/9) mod 8. Fails if an assert fails.
- O2: counts in (1). Fails on any differing count.
- O3: the safe-pair classes in (2) for r=2..8. Fails on any extra class.
- O4: each inequality in (3). Fails if the constant is >= log3/log(9/8).
- O5: the 80 entries in (4).

## 3. Independent finite check (Computed)
`maps1221.py` and `extra.py`, stdlib Fractions, written from f_a, f_b and T only. Fixed bounds: depths up to 8, every word of length <= d, exhaustive over residues; each count is checked to give the same answer for two different representatives.
- T^3 table, r=0..7: (P,h) = (1,0),(9,7),(3,2),(9,5),(3,4),(3,1),(9,10),(27,19).
- O2 PASS: 1,6,13,7,1,1,1,0. With M free (pairs mod 8^r), safety to depth r forces M = 10 mod 8^r (r<=8), and the counts are the same.
- O3 PASS for r=2..8: always 8 pairs, in the classes (3,10) and (-5,5) mod 8^(r-1).
- O5 PASS: all 80 entries are residue-consistent; 10 are on the list; 70 reach M<10, some needing all 7 packets.
- O4 (Paper): sum_{r>=1} 2^-(3r-2) = 4/7. The level bound is 2^(3l) <= |p - 3^(i+1) q| << 3^N, so l <= N log3/(3 log2) + O(1), about 0.528N, which is <= 2N/3. 157/21 = 7.476 < log3/log(9/8) = 9.327, and the tighter 7.199 also fits. Reading taken: the factor 2 counts two exceptional classes per level (3 and -5 lie in the same coset of <3>, so both are hit), at one packet per level (O3 gives a loss by depth l+2). Baseline 5: every lam = 1 class loses by depth 5 except one class mod 8^5, which loses at depth 8. That class is hit at most N/2^13+1 times, and the slack at levels <= 3 absorbs it. Not checked: the restart/tree step ("shortest word across branches") and the final M <= C(9/8)^n 3^-N.

## 4. Negative controls
- Perturbing h at r=6 (10 to 18) gives 1,0,0,0,0,0,0,0. Perturbing h at r=1 (7 to 15) gives 1,6,12,5,1,1,0,0. Setting M=18 gives 1,0,... All three are rejected as expected.
- docs/CONTROLS.md: row 1 (3x+d worlds) transfers by scaling, M=10 becomes 10d (not run). The other rows don't apply (a 2-adic residue statement, not about integers).

## 5. Verdicts
Statement matches source: PASS (the argument is in the chat message; section 4 of the note holds the gaps). Lean: N/A. Replay of their computation: NOT RUN (their code is data). Finite checks: PASS for (1), (2) r<=8 and (4). (3): arithmetic PASS, one bookkeeping question asked. Author response: pending.
