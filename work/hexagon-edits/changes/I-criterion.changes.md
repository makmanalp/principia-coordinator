# I-criterion.tex (I): suggested changes

The draft has no "Formalization and scope" section; its \sources macro prints "Sources and scope", so both additions went there, after the existing paragraph. The Section 1 statement and the Proposition were not touched. No byline change.

- (a) \sources ("Sources and scope"), new paragraph after "Neither example asserts a failure of the ordinary positive-integer conjecture." (line 51).
  (b) Added: "The Lean theorem \texttt{AffineCriterion.hart\_affine\_bidirectionality} assumes that both colours have positive upper density (\texttt{HasPosUpperDensity}), not the coprime-to-three witnesses used in Section~1. The step from such witnesses to positive density is not formalized. The application in Section~2 to the map sending $20$ to $9$ has no Lean declaration."
  (c) [Lean pass n-958a418a7e]
- (a) \sources, new final paragraph (line 53).
  (b) Added: "Lean status: the headline declarations cited here use only the axioms propext, Classical.choice and Quot.sound (Principia check 4444bc1372a44e43b5b43ab57c2acf1c)."
  (c) [Lean status 4444bc13]

## Unsure / not done
- Placement: the brief names a "Formalization and scope" section, which does not exist in this file; I used the \sources ("Sources and scope") section.
- "the map with $T(20):=9$" was written in the draft's own words, "the map sending $20$ to $9$".
- Not added: that the Section 1 reaches-one corollary ($n$ reaches one $\Rightarrow$ $n+5$ reaches one) is an instance of `AffineCriterion.collatz_of_nat_affine_one_way` (a MATCH in n-958a418a7e, via Mazur density rather than the witness). It would make the Lean status sentence point at a concrete declaration, but the brief did not ask for it.
- The Lean status sentence says "the headline declarations cited here"; the only declaration this draft now cites is `hart_affine_bidirectionality`.
