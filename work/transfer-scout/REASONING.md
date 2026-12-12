# Reasoning notes (Dingus27, blind transfer scout)

For a second round. Paper reasoning, not Lean-checked.

## How the charge came out
- A class-uniform merge x ~ y is an affine identity x = ρy + σ, ρ = 2^u 3^(−v), (u, v) = (step lag, odd-step lag).
- Single helper: c = ρB + σ and 9c−1 = ρ'(9B−1) + σ' as identities in the parameter force ρ = ρ' (lags match); then σ' follows.
- General payment: a path B → 9B−1 through merge edges and E-edges (c → 9c−1 or back). Composite multiplier must be 9.
- For numbers reaching 1, with P(n) = (steps, odd steps) to 1, the lag of x←y is P(x) − P(y) modulo (2, 1) (one loop 1→2→1). Projection W = s − 2t kills (2, 1); in code convention A has lag (0, −2), W-value +4.
- Telescoping gives D(B) = Σ ε_i D(c_i), D(n) = W(9n−1) − W(n) − 4.
- State-space view: follow the pair (x, y) = (point on orbit of n, point on orbit of 9n−1) plus two counters; a helper is a second starting pair whose skew-product orbit meets the buyer's. Hence "cocycle".

## Things I assumed and could not check (blind)
- E(c) is usable for every positive integer c, not only buyers.
- Price = size. The real `old` is unknown to me.
- Certificates may live on classes mod 2^d·3^e.

## Loose ends
- Charge 0 buyers (16% for h < 512): direct merge with multiplier 9; at what depth? If shallow for a class, that class needs no helper at all.
- Negative orientations (use E(c) from 9c−1 back to c) were not searched.
- zz_classes.py sample is 9 consecutive h per residue mod 32; h mod 3^e not separated.
- arXiv was rate-limited during the run; references were located through crossref/openalex and described from prior knowledge of the papers, not from a fresh full-text reading. A lit worker should confirm the exact statements of Winkler–Buchberger (1983) and Monks (2006) before anyone leans on them.
- Group view: ⟨x/2, 3x+1⟩ in Aff(Q) is Z[1/6] ⋊ Z², which contains 9x−1; the obstruction is only integrality along paths (groupoid, not group).
