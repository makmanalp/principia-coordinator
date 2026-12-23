# Draft E (09-companions.tex, "Smaller companions for Collatz orbits"): Lean audit

Lean sources read (downloaded from the ledger; SHA-256 file names match the hashes quoted in notes n-9ab0963b38 and n-fc84ebca15):
- Collatz/Ledger/OddSubstitution.lean (ns `CollatzConjecture.OddBlockDescent.Graph`), sha 2d69ee48...
- Collatz/Ledger/OddMotifDescent.lean (ns `...Graph.Motif`), sha 6d7d145a...
- Collatz/Community/Ledger/OddTranslation.lean (ns `CollatzConjecture.OddTranslation`), sha e458cef0...
- Collatz/Community/Ledger/OddCompanionGraph.lean (ns `CollatzConjecture.OddCompanionGraph`), sha e4fbe7d3...
- Collatz/Ledger/OddBlockDescent.lean (defines `Reaches`, `HasBound`)

Common definitions (checked):
- `collatzStep` is the standard map T (x/2 even, 3x+1 odd), the same T as the paper; `odd_move` takes n+1 steps per odd move.
- `RunsWord u x y`: an exact odd trajectory from x to y with halving counts u. Each step needs x odd, 0<e, 2^e*t = 3x+1, and the next value odd, so e = v2(3x+1) exactly. This is the paper's "exponent word".
- `Descent m := ∃ z, 0<z ∧ z<m ∧ ¬Reaches z 1 ∧ (HasBound m ↔ HasBound z)`. z is EXISTENTIAL: no value of z and no parity of z are stated.
- `Slope u v := 3^|u|·3^|uv| < (2^{s_u}+3^|u|)·2^{s_uv}`, i.e. a·c < 1+a, i.e. 1−a(c−1) > 0 (a = slope F_U, c = slope F_C).
- `Motif.Path u v m`: ∃X, X0=m, ∀i, RunsWord (u++v) (X i) (X(i+1)) ∨ RunsWord (u++v++u) (X i) (X(i+1)). This is the word in {C,CU}^N.
- `OddCompanionGraph.Walk m`: ∃X, X0=m, ∀i, Hop. Hop = RunsWord [1,2,2], or RunsWord u with `Kind u`, where Kind = `sup js` (= B_{j1}…B_{jk}·12, k≥0, blk j = 3 2^j 1) ∨ `3::(V++[3,3,1,1,1,2])` (V∈{2,3}*) ∨ `3::(V++[3,2,1]++replicate n 1++D')` with D' = [1,2,4,5,1,1,1,1,2] or [1,2,5,4,2,1,1,1,2]. That is 3W32·1^{n+2}·D·1112 with D∈{2451,2542}, so b=n+2≥2. Same block list as the paper, with parameters chosen independently per block.

| draft | result | Lean decl | verdict | reason |
|---|---|---|---|---|
| E | Thm 2.1 (\label{motif}), first claim: positive odd m with word in {C,CU}^N, t=F_C(m), 0<a(t−m)<m ⇒ z=m−a(t−m) is a positive odd integer <m, misses 1, bounded iff m bounded | OddMotifDescent.Motif.descent (explicit form only via Motif.shadow + Leg.difference) | WEAKER-in-Lean | The hypotheses agree exactly (m<t, and A_u·t<(B_u+A_u)·m ⇔ a(t−m)<m). But `descent` concludes only `Descent m` (∃ z). The z=m−a(t−m) value and "z odd" are not in its statement. `shadow` names z = X0+I0−Z0 = m+F_U(m)−F_U(t), but "odd" is only an internal `have` and appears in no exported statement. |
| E | Thm 3.1 (\label{graph}), main claim: word an infinite concatenation of {122, B_{j1}…B_{jk}12, 3W33 1112, 3W32 1^b D 1112} ⇒ m−2 is positive, misses 1, bounded iff m bounded | OddCompanionGraph.descent (`Walk m → Descent m`) | WEAKER-in-Lean | The block lists agree exactly. The statement is existential (`Descent m`): z=m−2 appears only in the proof (`refine ⟨X 0 - 2, …⟩`) and the docstring, not in the theorem type. |
| E | Thm 2.1 (motif), second claim: if 1−a(c−1)>0, a least unbounded start cannot have a word in {C,CU}^N | OddMotifDescent.Motif.must_exit (Slope u v, u≠[], ∀z, 0<z<m→HasBound z, ¬HasBound m ⊢ ¬Path u v m) | MATCH | Slope ⇔ 1−a(c−1)>0; U≠∅ ⇔ u≠[]; V is arbitrary; "least unbounded start" is exactly the `below` and `bad` hypotheses. Lean does not need m>0 (harmless). |
| E | Thm 3.1 (graph), "Consequently neither least start can have such a word" | OddCompanionGraph.must_exit_divergent; OddCompanionGraph.must_exit_cycle | MATCH | Divergent case: the exact least-unbounded hypotheses. Cycle case: `below` (smaller bounded positive starts reach 1) + HasBound m ⊢ ¬Walk m. Lean drops the paper's "m misses 1" hypothesis, so it is at least as strong. Neither depends on which z is used. |
| E | Lemma 1.1 (\label{ends}): x integral, F_w(x) positive odd integer ⇒ x positive odd, every step exact | OddSubstitution.Graph.of_eqn (x∈ℕ) + OddMotifDescent.Motif.backward (signed x=L−R) | MATCH (split across 2 decls; Lean support only implied) | `backward`: Good w, 0<y, B_w·y + A_w·R = A_w·L + offset w ⇒ R<L (integral start is positive). `of_eqn`: Good u, y odd, Eqn u x y ⇒ RunsWord u x y (x odd, every valuation exact). Together they give the lemma. No single declaration states it. |
| E | Thm 3.1 proof, transition table (H,A,G,M_i,N_i,Z rows; replacement 1,2,h→1,1,h+2) | OddCompanionGraph.e_* edges, repl, end33, end32, hop_seven | MATCH (with one caveat) | Every state map matches: G=4x−3, M1=16x−3, M2=4x−1, N1=8x−3, N2=2x−1, Z=(x−1)/2, H=x−2, A=2x−3. All table entries except G 1/2→A have an `e_*` edge. Lean skips G 1/2→A and uses direct exits M1 1112/3213→H and M2 1112/1213→H, which are the compositions M_i→G→A→H the paper describes. These are proof steps, not stated results. |
| E | §1 unnumbered "cut argument": a second sequence of positive odd cuts via a finite choice of positive-slope affine maps has the same boundedness; misses 1 "if its cuts exceed 1 infinitely often" | OddSubstitution.Graph.Track.bounded, bridge, propagate; Motif.avoid_one | WEAKER-in-Lean (unnumbered remark only) | Boundedness transfer matches: bounded coefficients (`Small K`), a,d>0. For missing 1, Lean assumes ALL cuts >4 (`propagate`, `Track.avoids_one`) or all cuts odd and ≠1 (`avoid_one`). It never assumes only "exceed 1 infinitely often". This does not affect Thms 2.1/3.1, where every cut qualifies. |
| E | §2 example U=1,V=2 (12,121 → 12,211; H(x)=(13x−15)/16; explicit smaller companion at every start with this itinerary) | none | paper only | No instance in the Lean. It follows from Motif.descent / must_exit with u=[1], v=[2], but it is not stated. |
| E | §2 proof identities HR=RH, HPR=P²QH ("C stays fixed, CU becomes VUU") | Motif.stay, Motif.swap (as `Rule` identities) | paper only (proof step) | These are proof internals, matched by `stay`/`swap`. They are not a claimed result. |
| E | Abstract and "sources" paragraph | – | n/a | They summarise Thms 2.1 and 3.1. The paper says outright that neither result implies a least failure has either parsing. No overclaim found. |

## Mismatch details

### Thm 2.1 (motif), first claim: WEAKER-in-Lean
Paper: "Suppose a positive odd start $m$ has exponent word in $\{C,CU\}^{\mathbb N}$. Put $t=F_C(m)$. If $0<a(t-m)<m$ then $z=m-a(t-m)$ is a positive odd integer below $m$, misses 1 and has bounded orbit exactly when $m$ does."
Lean (`Motif.descent`):
`theorem descent (n : u≠[]) (p : Path u v m) (a : RunsWord (u++v) m t) (k : m < t) (c : A u*t < (B u+A u)*m) : Descent m`,
with `Descent m := ∃ z, 0 < z ∧ z < m ∧ ¬ Reaches z 1 ∧ (HasBound m ↔ HasBound z)`.
The hypotheses are equivalent. The conclusion only gives SOME smaller positive z missing 1 with the same boundedness. The explicit z=m−a(t−m) and "z odd" are not in the type.
The closest explicit statement is `Motif.shadow`: (Slope, u≠[], Move at every cut, `Leg` data at every cut, X0<J0, Z0<X0+I0) ⊢ `¬Reaches (X 0+I 0-Z 0) 1 ∧ (HasBound (X 0) ↔ HasBound (X 0+I 0-Z 0))`. With `Leg.difference` (B_u·Z0 + A_u·X0 = B_u·I0 + A_u·J0), X0+I0−Z0 = m − a(t−m). `shadow` still does not state that z is odd or below m.
Mathematically this is a small gap: the core claim is formalized, and oddness is trivial (r,s odd). But the paper sentence as written is not literally a Lean statement. Fix: say "a positive $z<m$ (namely $m-a(t-m)$)", or point to `shadow`.

### Thm 3.1 (graph): WEAKER-in-Lean
Paper: "Then $m-2$ is positive, misses 1 and has bounded orbit exactly when $m$ does."
Lean (`OddCompanionGraph.descent`): `theorem descent (g : Walk m) : Descent m`, where `Descent` is existential in z as above.
The module docstring says "`descent` (`Walk m → Descent m` with `z = m - 2`)". The proof does use `X 0 - 2`, but the exported type does not record z=m−2. `OddTranslation.descent` (the super-block subfamily) has the same form.
The block family is exactly the paper's: 122; sup js = B_{j1}…B_{jk}12 (k≥0, including the plain 12); 3W33 1112; 3W32 1^b D 1112 with b=n+2≥2 and D∈{2451,2542}; independent choice per block.
The "consequently" clause (both least starts) is fully covered by `must_exit_divergent` / `must_exit_cycle`, which do not need z=m−2.

### §1 cut remark ("exceed 1 infinitely often"): WEAKER-in-Lean, unnumbered
Paper: "If its cuts exceed 1 infinitely often it misses 1, since 1 is the only odd state in the standard cycle."
Lean `propagate` assumes `large : ∀ i, 4 < Y i`. `Motif.avoid_one` assumes `∀ i, X i % 2 = 1` and `∀ i, X i ≠ 1`. The "infinitely often" form appears nowhere. The statement is true, and both theorems only use the all-cuts form.

## Could not check / caveats
- I compared statements only. No Lean was run (per instructions). The files have `sorries=0` and end in `#print axioms` lines; I did not see the axiom reports. Notes n-9ab0963b38 and n-fc84ebca15 say they show only standard axioms.
- `collatzStep` is defined in `Collatz.Reduction`, which I did not open. I inferred that it is the standard T from its use in OddBlockDescent (`collatzStep x = 2*y` when 2y=3x+1, x odd) and `odd_move`.
- I read the community notes n-7a6e4d005f, n-c0b6e4ff95, n-310cae2285 and n-43fc541dc5 only to locate files, not to compare statements. The Lean was compared directly with the .tex.
