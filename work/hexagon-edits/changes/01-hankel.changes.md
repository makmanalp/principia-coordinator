# 01-hankel.tex (H): suggested changes

All edits are in the \sources section (line 92 and a new paragraph). No theorem environment, statement or byline was touched.

- (a) \sources, line 92, inserted directly after the "Lean record" sentence.
  (b) Added: "The Principia ledger's \texttt{ATG.Hankel.prefix\_constant} gives a constant prefix only through $X/64$, with $N=\lfloor X/32\rfloor$ columns, $X\ge512$ and $L\ge3X$. Lean checks the exact prefix through $2X$ only in \noteref{fba138354a}{Sven Ullrich's replay}."
  (c) [audit 3c86a500] + [Lean pass n-958a418a7e]
- (a) \sources, line 92, appended after the Monks sentence.
  (b) Added: "For a global analogue, \href{https://arxiv.org/abs/1408.6884}{J.\ P.\ Bell and J.\ C.\ Lagarias}, \emph{$3x+1$ inverse orbit generating functions almost always have natural boundaries}, Acta Arith.\ 170 (2015), treat rationality of generating functions of inverse orbits."
  (c) [audit 3c86a500]
- (a) \sources, new final paragraph (line 94).
  (b) Added: "Lean status: the headline declarations cited here use only the axioms propext, Classical.choice and Quot.sound (Principia check 4444bc1372a44e43b5b43ab57c2acf1c)."
  (c) [Lean status 4444bc13]

## Unsure / not done
- Bell–Lagarias: authors, title, volume, year and arXiv:1408.6884 come from AUDIT-independent.md; the link is the standard arxiv.org/abs URL for that id (no URL is written out in the sources). The audit says it read only the abstract and search snippets, so the descriptive clause is kept to "treat rationality of generating functions of inverse orbits" and makes no claim about the relation to Theorem~\ref{main}. The audit also suggests saying in the introduction what is new here (finite window, explicit $N$, exact converse, every field); not done (not in the brief, and it would be a new claim).
- Name: the brief and n-958a418a7e write `ATG.Hankel.prefix_constant`; AUDIT-independent.md names the file `ATGHankel.lean`. I used the brief's form.
- $N=\lfloor X/32\rfloor$: the Lean pass writes N = X/32 (natural-number division); I used the draft's floor notation. "only through $X/64$" renders the Lean's n ≤ X/64.
- The phrase "Lean checks ... only in Sven Ullrich's replay" reflects AUDIT-independent.md ("separate from the Principia ledger", "I found no ledger file for it"); if the replay has since been landed, drop "only".
- Not added: the SWEEP's suggested "compare" line to rStation collatz_106 (not in the brief).
