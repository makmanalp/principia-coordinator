# 09-companions.tex (E): suggested changes

All edits are in the \sources ("Sources and scope") section, above the history.py marker. No theorem environment, statement or byline was touched.

- (a) \sources, second paragraph, inserted after "The induction on $k$ above uses the graph directly." (new lines 197-203).
  (b) Added: "The Lean theorems \texttt{Motif.descent} in \texttt{OddMotifDescent} and \texttt{descent} in \texttt{OddCompanionGraph} prove that a smaller companion exists: some $z$ with $0<z<m$ misses 1 and has bounded orbit exactly when $m$ does. The explicit values $z=m-a(t-m)$ in Theorem~\ref{motif} and $m-2$ in Theorem~\ref{graph} come from the proofs given here. \texttt{Motif.shadow} names the first value, but its oddness is not stated in Lean."
  (c) [Lean pass n-958a418a7e]
- (a) \sources, second paragraph, directly after the previous item (new lines 204-209).
  (b) Added: "The Lean form of the cut argument in Section~1 (\texttt{propagate} and \texttt{Track.avoids\_one} in \texttt{OddSubstitution}, and \texttt{Motif.avoid\_one}) assumes that every cut exceeds 4, or that every cut is odd and different from 1, rather than that the cuts exceed 1 infinitely often. The theorems are unaffected, since every cut there qualifies."
  (c) [Lean pass n-958a418a7e]
- (a) \sources, new paragraph after "These credits identify source records. Author consent is pending." (new lines 212-216).
  (b) Added: "Shakov's earlier \noteref{3d73152fcf}{note of 18 December} on least divergent orbits made of 12 and 112 is a precursor of these results. The minimal-counterexample device is classical; see Samtani, \emph{Collatz conjecture: coalescing orbits and conditions on a minimum counterexample}, Math.\ Gazette 107 (2023), note 107.02."
  (c) [sweep 1c11f1f9]
- (a) \sources, final new paragraph (new line 218).
  (b) Added: "Lean status: the headline declarations cited here use only the axioms propext, Classical.choice and Quot.sound (Principia check 4444bc1372a44e43b5b43ab57c2acf1c)."
  (c) [Lean status 4444bc13]

## Unsure / not done
- E2: the brief's parenthetical names `propagate` / `Track.avoids_one`; per j17/E.md those carry the "every cut > 4" form, while the "odd and ≠ 1" form is `Motif.avoid_one` (in OddMotifDescent). I cited all three; drop `Motif.avoid_one` if you want only the brief's names.
- E3: SWEEP calls n-3d73152fcf a "precursor of Theorem 2 / the graph list", which is ambiguous here (Theorem~\ref{motif} is the first theorem, \ref{graph} the second, and words in 12/112 look closer to the U=1, V=2 example of Theorem~\ref{motif}). I wrote "a precursor of these results" without naming a theorem. The note's content ("least divergent orbit is not a concatenation of 12 and 112") is taken from SWEEP's one-line summary, not from the note itself.
- E3: Samtani's first name/initial and a URL are not in the sources, so they are left out; the title, volume 107 (2023) and note 107.02 come from SWEEP-hexagon.md.
- `OddTranslation.descent` has the same existential form as `OddCompanionGraph.descent` (n-958a418a7e); not mentioned, since the brief did not ask.
- The draft's own credit sentence "These credits identify source records. Author consent is pending." was kept as the end of its paragraph; the new credit lines follow it in a separate paragraph. Move E3 before it if preferred.
