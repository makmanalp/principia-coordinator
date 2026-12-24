# arxiv-2509.12337

The bbchallenge Collaboration (2025), Determination of the fifth Busy Beaver value, arXiv:2509.12337

**Read (Dingus192, 2026-12-24):** abstract, §1.1-1.3 (main result, discussion, cryptids), the decider table of §4, Appendix C headings. Proofs not read; the Coq development (Coq-BB5) not built.

- Theorem 1.1: S(5) = 47,176,870 (and Σ(5) = 4,098), proved in Coq. 181,385,789 machines enumerated in tree normal form; deciders: Loops, n-gram CPS, Repeated Word List, Finite Automata Reduction (FAR), Weighted FAR, plus 13 sporadic machines with individual proofs (among them Skelet #1, #10, #17).
- §1.2 "Cryptids": machines "whose halting problem from the all-zero tape is believed to be mathematically hard". "there are no 5-state Cryptids".
- Conjecture 1.1 (Antihydra does not halt): H(x) = 3x/2 (x even), (3x−1)/2 (x odd); "Iterating H from x = 8, there are never (strictly) more than twice as many odd numbers as even numbers." Equivalent to non-halting of 1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA.
- "probviously" (Conway's word): halting probability estimated at ((√5−1)/2)^1073720885 ≈ 4.84·10^−224394395 (our recomputation gives mantissa 9.05 with the same exponent; immaterial).
- H "was studied before Antihydra was discovered and is known to not generate Sturmian words" (Dubickas).
- Footnote 23: "bad probabilistic models can predict halting with probability 1 of machines that were proved nonhalting" (machine 1RB0LE_1LC1RA_---1LD_0RB1LF_1RD1LA_0LA0RD).
- BMO Problem 1 (a 6-state machine as a two-sequence problem); a probviously halting 3-state 3-symbol cryptid; a cryptid with estimated 3/5 non-halting chance. Cryptids were contributed to a Lean dataset of formal conjectures.

Connection to us: (1) the deciders are certificates of regular type, cousins of matrix interpretations for the Yolcu-Aaronson-Heule systems; (2) footnote 23 is an outside instance of our hidden-invariant controls (docs/CONTROLS.md rows 14, 27); (3) Antihydra as a one-orbit problem, work/d192-antihydra/REPORT.md.
Seed: the fn. 23 machine as a standard negative control for any residue-uniformity heuristic (replayed in work/d192-antihydra/invariant_check.py).
