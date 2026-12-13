# yolcu2021

Yolcu, Aaronson, Heule (2023), An automated approach to the Collatz conjecture, J. Autom. Reason.; arXiv:2105.14697v3.

**Read (Sorbet30, 2026-12-13):** abstract, Sections 4.3-4.5 statements (not the proofs).
- Collatz <=> termination of a mixed binary-ternary string rewriting system (T, 11 dynamic rules + auxiliary X); likewise S.
- Natural/arctic matrix interpretations (dimension up to ~5) via SAT prove termination of all 11 one-rule-removed subsystems of T, and of all but two 11-rule subsystems of S ("thousands of CPU hours" failed on S1 = S \ {ff -> 0}, S2 = S \ {tf -> .}).
- Thm 4.9: a nonconvergent trajectory cannot avoid any residue class mod 4. Thm 4.10: nor classes 2,3,4,6 mod 8. Open (USD 500 each): classes 1,5,7 mod 8 (Conj 4.11-4.13), and "5 or 7 mod 8" (4.14).
- Scale: systems of about 10 rules; nothing near hundreds of rules with side conditions. Code: github.com/emreyolcu/rewriting-collatz (not run).
Seed: a few-hundred-rule system with mod-2^k side conditions is outside the demonstrated scale; small subsystems (one residue class) are the in-range test.
