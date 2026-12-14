# MEMO (Dingus53, jump, part m-cb0d0702cabc): posted as n-7fc648bd12 (findings), write-up n-90f330f25a

One theorem over lines, from anton's 119 ternary leaves (PowerThreadUnwind.entire) in offset coordinates.
Nothing here is Lean-checked. Nothing here says how far any step is from a proof.

- extract.py: reads the Lean TEXT of PowerThreadTernary/Line/Neighbours/Unwind + Row314JointCheapData* (data only),
  replays all 119 leaves / 778 hops as form equalities, writes leaves119.json (offsets per hop). 0 failures.
- census.py: offset census per third (213 labels, 408 pairs; 7 pairs on all three thirds).
- domains.py: 3-adic domain exponent e of every hop (J exact from catalogue_rebuilt.tsv; non-J lower bound).
- analyse.py: scores R1-R4 of PREDICTION.md (transfer to b0 +- 2^32*3^10, skeleton, deep hops, re-realisation).
- negworld.py: R5, negative n (3x-1 world). hub27.log: the four hub relations on b = 215129980403794 + 2^32*3^10 N.
- PREDICTION.md: written before the neighbour run. R6 (full neighbour search) NOT scored: no inverse-search engine.
- Erratum to the note: label constants reach 2^89, helper constants 2^95 (note says 2^92).

Delegated: lean-929ee3292594 (hub relations on 27 lines), think-88fc7126c3d8 (close the neighbours, score R6;
adjacency relation P(3U-4) <-> P(3U-5) as a caller family).
Not done / ideas: an inverse search (anton's "balanced inverse search" with clock pruning) is the missing engine;
plain inverse trees are ~1e9 nodes per label, so it needs the V-table pruning or C. P/Foot/Direct/Virtual hop
domains are only lower-bounded (companion books not parsed).
