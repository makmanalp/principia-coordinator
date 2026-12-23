# 07-affine-rank.tex (G): suggested changes

No theorem environment, statement or byline was touched. Nothing below the history.py marker was changed.

- (a) Section "Fields chosen after the interval", line 109 (prose before Theorem~\ref{adaptive}).
  (b) Changed "... the \href{\rankfile}{transport lemma \texttt{AR.send}} of Sven Ullrich. We state ..." to "... the \href{\rankfile}{transport lemma \texttt{AR.send}} of Sven Ullrich (proved in Lean). We state ...". New text: "(proved in Lean)".
  (c) [Lean pass n-958a418a7e]
- (a) \sources, line 137, first sentence ending.
  (b) Changed "and, for the last theorem, \href{\rankfile}{Ullrich's \texttt{AR.send}}." to "and, for the last theorem, \href{\rankfile}{Ullrich's \texttt{AR.send}} (proved in Lean)."
  (c) [Lean pass n-958a418a7e]
- (a) \sources, line 137, the "See also" sentence.
  (b) Changed "See also the \noteref{5b1de89ac5}{ordered pair construction}, \href{...}{\texttt{AffineRankRigidity.lean}} and \href{\rankfile}{\texttt{AR.robust\_columns}} for the formal binary-column result." to "See also the \noteref{5b1de89ac5}{ordered pair construction} and \href{...}{\texttt{AffineRankRigidity.lean}}. The Lean form of Theorem~\ref{adaptive} is \href{\rankfile}{\texttt{AR.simultaneous}}, combined with \texttt{AR.separates\_of\_failure} and \texttt{AR.inv}. Its special case for the binary columns of the example above is \href{\rankfile}{\texttt{AR.robust\_columns}}." (The AffineRankRigidity.lean link URL is unchanged.)
  (c) [Lean pass n-958a418a7e]
- (a) \sources, new final paragraph (line 139).
  (b) Added: "Lean status: the headline declarations cited here use only the axioms propext, Classical.choice and Quot.sound (Principia check 4444bc1372a44e43b5b43ab57c2acf1c)."
  (c) [Lean status 4444bc13]

## Unsure / not done
- The "external inputs" wording itself was kept; only "(proved in Lean)" was added at both places, as the brief suggests. "One more arithmetic input" was left as is.
- `AR.simultaneous` is linked to \rankfile (AffineRankAdaptive.lean), where j17/G.md places it. `AR.separates_of_failure` and `AR.inv` are given without links because their file is not stated in the sources.
- Not added (not in the brief): the Lean form of Theorem~\ref{fixed} (`AR.open_steps_of_affine_dependence`, a MATCH in n-958a418a7e) and of Lemma~\ref{single} (`AR.singleton`).
- Not added: Lean lacks the trivial pure-constant functional case and a general-form predictor version (j17/G.md); both minor, not in the brief.
