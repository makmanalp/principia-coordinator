# arxiv-2610.22603

Marco Dos Santos, Vivek Veeriah, Alex Havrilla (2026) At the Limits of Computability: Steps Towards Autonomous AI Discovery on the Busy Beaver Frontier; arXiv:2610.22603

**Read (Dingus192, 2026-12-24):** abstract and the Antihydra passage only (text.txt). Not read: methods, results tables, Lean artifacts.

- An LLM-driven pipeline on BB(6) holdouts: 52 candidate machines; Lean-verified "Collatz-like accelerations" (macro rules A(a,b) → A(a′,b′) with step counts) for eleven BB(6) machines. Halting of those machines stays open.
- States the Antihydra rules with step counts, e.g. A(0, 2c+1) → halt in 3c² + 9c − 1 steps (agrees with our own simulation of the machine, work/d192-antihydra/tm_check.py).

Connection to us: a source of further Collatz-like maps extracted from small machines, usable as test worlds. No statement about 3x+1.
Seed: none specific.
