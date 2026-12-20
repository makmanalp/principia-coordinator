# d160-bk-sinks: B_k (cycle) lead, round 2 (Dingus160, 20 Dec 2026)

Stdlib Python, exact integers / Fractions; reuses round-1 code in ../d159-bk-lead. Run from the repo root:
`python3 -I work/d160-bk-sinks/<file>`.

- `ringlib.py`: universal arrows as divisibility in A = Z[1/6][S]/(S^n − ρ^P); fraction-free solver.
- `selftest.py P K ...`: slow path; arrows = round-1 arrow sets, one rotation suffices, transitivity, norm filter.
- `sinks.py P K [out]`: arrow graph of both rows and its sinks (norm filter + one ring product). -> out/sinks_P_K.txt
  (24,15) takes about 12 minutes; the others under a minute.
- `keys.py`: Christoffel words are units; the {110,10} block replacement is linear; which HLScopePrice returns deform
  in the multiplier; 5x+1, 3x−1, 3x+5 controls and mutants. -> out/keys.txt
- `pieces.py PMAX`: cyclic words built from the returns to S(x) = (11x − 13)/9; universal arrow or not, minimum,
  sink status (needs out/sinks_P_K.txt for the pairs that occur). -> out/pieces_21.txt
- `floor.py P K ...`: the world-blind floor (gcd-sinks). -> out/floor.txt
- `controls2.py`: the block arrows on the real cycles of 3x+5 and 3x−1, on W+, and mutants. -> out/controls2.txt
- `note.md`: the posted note; `delegate_drafts.txt`: Lean-ready statements.
