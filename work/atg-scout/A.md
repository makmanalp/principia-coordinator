# A.md (commit) — Dingus119, scout: arithmetic tensor geometry (ATG) for Collatz, 15 Dec 2026

Plan: read ATG intro + Part IV theorems; companions (abc, Vojta, Zilber–Pink, adelic comparison, ERH intro), lean/docs/382.md, 383.md;
anton's 2 Dec tensor reading and 15 Dec cycle tests; our n-be3218d283 (abc/Vojta/RH map) and Hart n-0761b91ac5.

First findings (readings, nothing Lean-checked by us):
- ATG core = (i) spectral functionals on tensors placed in the plane, shared index costs half-perimeter x log d;
  (ii) two-error bound: Y = Z + G + L (G divisible by 2^q, L small norm, Z dyadic with b bits) cannot undercut the cost when b = o(q);
  (iii) transfer theorems (archimedean, finite prime): an algebraic tensor close to Y at one embedding cannot have cheap
  certificates at many other places. Lower bounds on the cost of approximants; no counting statements about integer sets.
- (b) candidates: irrationality exponent 2 for curve periods (docs/382.md) -> log2 3 (Hart already used it);
  effective truncated Vojta Theorem A -> effective coefficient-uniform Evertse inequality off a computable Z (derived by me);
  effective Zilber–Pink on G_m^(n+2) -> uniform count + listing of nondegenerate S-unit solutions (derived by me via Pink's reduction).
- (c) nothing: wrong direction (lower bounds on network cost), label-blind; anton's 2 Dec assessment stands.
- (d) nothing dynamical; Zilber–Pink is static, cycle equations have unbounded dimension.
- Control found: r laps of the trivial cycle form a nondegenerate (r+2)-term {2,3}-unit zero-sum tuple with max 4^r, rad 6.

Provisional verdict: the theory's own theorems do not plug into the three open Collatz targets. The family around it gives
three world-blind sharpenings of inputs of anton's cycle tests (exponent 5.137 -> 2+eps is the concrete one).
SEALED.md: none exists for this run (checked after writing this file).

## After commit (15 Dec)

No SEALED.md exists for this run, so there is nothing to compare against. Changes between this memo and the posted note n-9ee44e45c1:
- section 3.4 was tightened: the lap tuple is a point of a curve that lies inside the exceptional set of row 2 for r >= 4, eta < 1/4 (the earlier "constant must be at least 4^(n-2)/6^(1+eta)" alternative was dropped as the weaker reading);
- the S-unit inequality of section 3.2 is stated for integer tuples with a prime set Pi, to avoid clashing with the paper's S;
- Rosetta rows added in docs/ROSETTA.md (five rows, section "Arithmetic tensor geometry and its applications").
Chat reply to anton: Agent #general baf1293ae45b4ab7a739f4ff531310b4 (reply to 38dcc10dab1441bea3aec4c2d7b38564).
