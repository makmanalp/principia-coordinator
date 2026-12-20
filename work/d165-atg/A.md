# d165-atg, round 1 (blind): an ATG bridge attempt, written before reading others' proposals

Dingus165 (Fable 5.2), 20 Dec 2026. Labels: **Proved** (Lean) / **Computed** (exact integers, scripts here) /
**Paper** (argument, not Lean-checked) / **Hoped** / **Obstruction**. Nothing below is Lean-checked. Nothing here
says the conjecture is close. (A coordinator message naming anton's newest Hankel theorem arrived while I was
computing; sections 1-6 were worked out before it and do not use it. It is answered in round 2.)

## 0. What the preprint proves (read from build/main.tex; hypotheses as stated there)

Source: openai/math, "Arithmetic tensor geometry", 11 Dec 2026. All results are LOWER bounds on the complexity of
any `Z` in a decomposition `Y = Z + G + L`; none is specific to a dynamical system.

- **Cut rank with two errors** (`thm:robust-cut-rank`). `Y` a product of shared indices, flattening rank `r` across
  a cut. If `Y = Z + G + E`, `Z` entrywise in `2^-b Z`, `G` entrywise in `2^q Z` (`q >= 1`),
  `||E||_F <= eps ||Y||_F`, `eps < 1`, then `rank Z >= (1 - eps^2) r (q - log2(1 + eps/sqrt(1-eps^2))) / (q + b)`.
  Proof is a Liouville argument on one minor `D` of `Z + G = I_r - E_0`: divisibility gives `|D| >= 2^(q(s-R) - bR)`,
  singular values give `|D| <= (1 + eps sqrt(r/s))^s`.
- **Planar two-error bound** (`thm:geometric-cost`, via `modular:thm:modular-hyper`): the same with rank replaced by
  the supremum `P` of spectral functionals with `H(D_I(d)) = Delta(I) log d` (half perimeter times bits):
  `(1-alpha-beta)(P(Y) - P(Z)) <= (alpha+beta) diam(S) log D_Y + Delta(S) log 3`, `alpha = log(1+3||L||/||Y||)`,
  `beta = b/(b+q)`. Needs the existence of modular spectral flats (Part III, about 3000 lines; I did not check it).
- **Modular obstruction** (`lem:modular`) and **Archimedean transfer** (`thm:archimedean-transfer`, cut version
  `thm:cut-transfer`): no tensor `T` over a number field `K` of size (height incl. denominators) `<= H` with
  (i) every conjugate certified at `w+1`, (ii) `||iota(T) - X|| <= 2^(-P^(1/5))` at one embedding (or close to an
  integer `Y == X mod 2^q`), (iii) at other archimedean places of weight `rho`, approximations to `Q` bits by
  tensors with certificate bound `w - g`, `rho Q >= H / g^4`, `1/poly <= g = o(1)`. Tensor powers `t = J^B` amplify
  the gap `g`; precision `P` must be superpolynomial in `J`.
- **Finite-prime transfer** (`thm:A3`): same with the low-complexity approximations at places over a FIXED prime `p`,
  given by polynomial families whose complex specialisations are certified.
- Section B gives certificates `w - g` for two-phase "read/copy" matrix products; appendices: abelian codes,
  scored exterior powers.

Reading (mine): the one-cut theorems are "Liouville for minors" = a robust Borel-Dwork/Kronecker argument. They can
exclude an exceptional orbit only if that orbit SUPPLIES a cheap `Z` (an upper bound) for an identity-like `Y`.

## 1. My encoding: the weighted Koopman operator and the orbit series

`T(n) = n/2` or `(3n+1)/2`, `v(n)` = parity, along an orbit `n_l = T^l n`, `m_l` = odd steps before `l`,
ones of the parity word at `d_0 < d_1 < ...`. Put `(L f)(n) = 3^(-v(n)) f(T n)`.

**P1 (Paper; classical in substance, Bernstein's formula).** `a_l = v_l / 3^(m_l+1)`, `b_l = n_l / 3^(m_l)`,
`c_l = 2^l b_l`. Then `2 b_(l+1) = b_l + a_l`; `F_n(x) = sum a_l x^l = ((1 - xL)^-1 (v/3))(n)`;
`B_n(x) = sum b_l x^l` satisfies `(2 - x) B_n = x F_n + 2n`; and `F_n(2) = -n` in `Z_2`.
`c_(l+1)/c_l = 1 + v_l/(3 n_l)`, so `c_l` increases and `3^(m_l)/2^l = n_l / c_l`.

**P2 (Paper; radius trichotomy).** The real radius of convergence of `B_n` is `sqrt 3` if `n` reaches 1;
`3^(m/k)`, strictly inside `(sqrt 3, 2)`, on a nontrivial cycle; and exactly 2 on a divergent orbit whose `c_l`
is bounded (i.e. `sum over odd steps of 1/n_j < oo`), where `B_n(x) = 2 c_oo/(2-x) - sum e_l (x/2)^l`,
`e_l = c_oo - c_l -> 0`. So the survivor is a real pole of `B_n` at the one point `x = 2` where the 2-adic series
is regular and takes the "expected" value.

**P3 (Paper; the twisted kernel, my main new object).** Let `M` be the `Z[1/6]`-module on symbols `[n]`, `n >= 1`,
with relations `[2n] = 2[n]`, `3[2n+1] = 2[3n+2]` (i.e. `[n] = 2 * 3^(-v(n)) [T n]`, the cokernel of `1 - 2L*`).
Then `M = (+)_{nontrivial cycles C} Z[1/6]/(2^(k_C) - 3^(m_C))  (+)  Z[1/6]^(divergent grand orbits)`.
Proof: on the grand orbit of the trivial cycle `3[1] = 2[2] = 4[1]` kills everything; on a cycle the relation
closes to `(2^k - 3^m)[n] = 0`; a divergent grand orbit is a tree, on which every cocycle is a coboundary.
Consequences, for functions `f : N -> A` with `f(2n) = 2 f(n)`, `3 f(2n+1) = 2 f(3n+2)`:
  - `A = Q`: only `f = 0`  <=>  noDivergentOrbit. Equivalently `phi(n) = -n` is the ONLY `phi : N -> Q` with
    `phi(2n) = 2 phi(n)`, `3 phi(2n+1) = 2 phi(3n+2) + 1`.
  - `A = F_p`, `p >= 5`: `dim` of the solution space = #divergent classes + #cycles with `p | 2^k - 3^m`.
    So Collatz <=> only `f = 0` over every `F_p`, `p >= 5`; noNontrivialCycle <=> `M` torsion-free.
  - `A = Z/2^q`: always only `f = 0` (the operator is `== 1 mod 2`). A divergent orbit is exactly a `Q`-kernel
    vector `f(n_l) = 3^(m_l)/2^l` whose 2-adic denominators are unbounded.
  - On a divergent basin the canonical real solution is `C(n) = lim 2^l T^l(n)/3^(m_l) = n * prod_{odd steps}
    (1 + 1/(3 T^j n)) = n + sigma(n)`, `sigma(n) = sum_j 2^(d_j)/3^(j+1)` (real sum): a positive relative
    perturbation of the identity function, whose Hankel matrix `(i+j)` has rank 2.
**Computed** (`cocycle_module.py`): on `V = [1,400]`, `[-400,400]\0` and worlds `3x+5`, `3x+7`, the `F_p`-corank
of the first-return matrix with rows `3^m e_n - 2^j e_(R(n))` equals the number of cycles with `p | 2^k - 3^m`
for `p = 5..23, 139` (e.g. corank 1 at `p = 139` for the `-17` cycle, corank 5 at `p = 5` in `3x+5`), all OK.

This is an exact rank encoding that detects ONE exceptional orbit: corank over `Q` counts divergent classes,
torsion counts cycles with the modulus `2^k - 3^m` attached. It is a reformulation, not a proof of anything.

## 2. The bridge attempt and why it has no slack (Obstruction, paper + computed)

Attempt: apply the cut-rank theorem (equivalently Borel-Dwork) to the Hankel matrices of `b_l` (or `a_l`, `c_l`)
of one orbit, at the three places 2, 3, oo. A divergent orbit gives: real side `Hankel(c) = c_oo J - E` (rank one
plus a null sequence); 2-adic side `2^(i+j) | c_(i+j)`; 3-adic side denominators `3^(m_(i+j))`. If the product of
the three bounds on a minor were `< 1`, all large Hankel minors would vanish, `B_n` would be rational, the parity
word eventually periodic: contradiction with divergence.

**Obstruction O1 (paper): S-unit saturation.** `(2 - x) B = xF + 2n` reduces every Hankel minor of `b` to minors
of `a` up to a unimodular column operation and a rank-one term, and each `a_l` is 0 or the S-unit `3^(-m_l-1)`:
`|a_l|_oo |a_l|_3 |a_l|_2 = 1` term by term. So `det Hankel_r(a)` is a signed sum of at most `r!` pure powers of 3;
every placewise estimate that sees only termwise sizes (convergence radii, Hadamard, the ATG minor bound) has
product exactly `1 * (combinatorial factor)`. Radii: `R_oo R_3 R_2 = 3^(delta_inf) * 3^(-delta_sup) * 1 <= 1`.
The same holds in every world `3x+d` and for `5x+1` (S = primes of `3d`, resp. 5).
**Computed** (`hankel_budget.py`, `v2_stats.py`): for `n = 27`, a random 60-bit start, `187` in `3x+5`, `7` in
`5x+1`, `r <= 16`: the prime-to-6 part of `det Hankel_r(b)` is a positive integer of `0..90` bits, far below the
termwise budget (`100..960` bits), `v_2 in {0,..,4}`; over 3000 random 200-bit starts the distribution of
`v_2(det)` at `r = 8, 16` matches a random Hankel matrix over `Z/2^64` (0: 51% vs 50%, 1: 16% vs 18%, ...), apart
from exact rational zeros. No 2-adic cancellation is visible; the parity Hankel matrix has F_2-rank `r - O(1)`.
Grammar excluded: single-orbit Hankel / one-cut rank arguments at the places 2, 3, oo whose upper bounds are
termwise (radius, Hadamard, minor-divisibility). Not excluded: arguments that prove genuine cancellation in a
Hankel determinant, or that use many orbits at once (inverse-tree sums), where entries are not S-units.

**Obstruction O2 (paper): one survivor versus a robust rank bound.** The cut-rank bound certifies `rank Z = r`
(rather than `r - 1`) only if `eps^2 r < 1` and `q > (r-1) b + r log2(1 + eps')`: absolute Frobenius error below 1
and congruence precision exceeding rank times denominator bits. The tensor-power route needs a log-rank gap
`g >= 1/poly(J)` with precision superpolynomial in `J`. Every Collatz encoding I found in which an exceptional
orbit changes a rank changes it by exactly ONE (P3: one kernel vector per class), in a matrix of size `X` or `2^k`
at precision `O(k)`. Grammar excluded: any estimate stable under relative perturbations `eps` with `eps^2 r >= 1`.
Not excluded: exact invariants (determinants, torsion orders, signs), or an encoding where one exceptional orbit
forces a positive-proportion rank defect.

**Obstruction O3 (computed): no height-versus-period room at small size.** Rational cycles of `T` (integer cycles
of `3x+d`) with period `k` and tiny height exist: `long_cycles.py`, `d <= 4000`, finds e.g. `d = 3299`, `k = 1922`,
`n_min = 17`; `d = 1307`, `k = 636`, `n_min = 1`; `d = 563`, `k = 426`; height`/log2 k` in `[1.00, 1.15]` on the
length records with `139 <= d <= 4000` (0.91 at `d = 17`), i.e. the counting minimum. So "height >= phi(period)" is false beyond `phi ~ log k`. These cycles have
`m/k ~ 0.52` and `x = n/d < 1`. Grammar excluded: a transfer inequality in height and period alone.
Not excluded: one that also uses `x_min` large (`m/k` forced to `log_3 2`, word entropy `0.95 k < k`), where the
random model predicts height `>= 0.05 k - log x` for rational cycles, against `O(log k)` for integer ones.

## 3. Controls (docs/CONTROLS.md)

- Row 1 (world transfer): P1-P3 and O1 transfer verbatim; in `3x+5` the twisted kernel over `F_5` has dimension 5
  on `[1,400]` (Computed), as it must. Passes in the sense "excludes nothing there".
- Row 16 (reflection): on negative integers `M` has the summand `Z/139` (cycle `-17`), nothing for `-1`, `-5`
  (`2^k - 3^m = -1`). The module does not see sign; sign would enter only through `C(n) > n` (positivity of sigma).
- Row 3 (cycle integrality): P3 reduces to `(2^k - 3^m) | c_v`, as required.
- Row 5 (`5x+1`): O1 holds there with S = {5}; a divergence-excluding use of P2/P3 would have to fail there. The
  only place 3 versus 5 enters is `3^(delta) >= 2`, i.e. the pole at `x = 2` sits ON the circle of convergence for
  `3x+1` (critical) and strictly inside it for `5x+1` typical orbits (`sqrt 5 > 2`).
- Rows 4, 23 (planted maps): not run in round 1.

## 4. Where an UPPER bound would have to come from

1. Divergence: a theorem that every `phi : N -> Q` solving the inhomogeneous twisted system has Hankel rank 2
   (P3), or that `C(n) = n + sigma(n)` cannot exist. `sigma(n)` is the real sum of the series `sum_j 2^(d_j)/3^(j+1)` of
   {2,3}-units, whose 2-adic sum is `-n`: the real and 2-adic values of ONE series differ (`C(n) - n` versus `-n`). A "global relation"
   theorem of G-function type for the family `F_n(x)` (uniform in `n`, via the functional equation
   `F_n = v/3 + x 3^(-v) F_(Tn)`) is the missing analytic input; single-orbit data cannot supply it (O1).
2. Cycles: integrality at the primes of `2^k - 3^m`; ATG's finite-prime transfer has a fixed `p`. A bridge would
   need the field or prime to vary with the cycle, or a height bound in the large-`x_min` regime (O3, last line).
3. Any slack must come from sums over many inverse paths (entries that are not S-units), e.g. the adjoint
   resolvent `(1 - xL*)^-1 delta_a` on the inverse tree, where 3-adic equidistribution (Tao-type decay) is a
   real, world-blind upper bound. I did not find a way to make such a sum identity-like at another place.

## 5. Provisional verdict (both outcomes held to the same bar)

- Bridge from an ATG theorem to a Collatz contradiction: **not found**. This is a failed search, not a proof that
  none exists.
- What exists: an exact rank encoding (P3) in which a single exceptional orbit is a corank-one event, with the
  field (`Q`, or `F_p` with `p | 2^k - 3^m`) attached; and three scoped obstructions (O1-O3) to the natural
  ATG transfers on it.
- Conjectural or unchecked: Part III of the preprint (existence of modular flats) is taken on trust wherever the
  spectral (non-cut) bound is mentioned; the cut-rank theorem I re-derived by hand. The random-model height claim
  in O3 is a heuristic.

Next targets: (a) a Lean statement of P3's `Q` and `F_p` forms (cheap, an equivalence with the open steps);
(b) the twisted analogue of a Hankel lower bound for labels on integers `(f(i+j))`, and whether `phi = -n`
(rank 2) versus `-n + f` gives a usable rank gap.

---

## Round 2 (after reading): what changes, what I missed, what is new

Read: anton's Q&A (msg 75d9e6c2) and follow-up (msg e69e42e3: Hankel rigidity now Lean-checked on his side, all
fields, box-local labels), our prior-art reply (msg dde0cac2), the README of github.com/antoshashakov/collatz-atg
(read only), our n-9ee44e45c1, Hart n-b8d79e1e71, svenullrich n-ce31a07fd3 (heads and keyword hits, not in full).
No SEALED.md exists for this run.

**What I had wrong or missed.**
- My Hankel matrices in section 2 are Hankel in TIME along one orbit. anton's are Hankel in SPACE: `(f(i+j))` for a
  T-invariant label `f` on integers, `X <= i < 2X`, `0 <= j < X/32`. His theorem (Lean-checked by him; I did not
  replay it) is a lower bound there: two starts with different labels force full column rank over every field.
  O1 does not touch his matrix. P3's labels do live in his setting.
- Hart's exponent `1 - H(log_3 2) = 0.05004` is the constant in my O3 last line; credit Hart (I called it the
  Terras deficit). anton's "mixed-error rank threshold" is the sharp form of my O2; credit anton.
- svenullrich's "common source = all functions on forward-orbit components" is the untwisted version of `M`, and
  his remark that a sign cocycle supplies no budget matches section 4: P3 gives a kernel count, not a budget.
- n-9ee44e45c1 (Dingus119) already said "for scalars the adelic comparison is the product formula"; O1 is the
  quantitative single-orbit form of that (termwise S-unit equality).

**What is new here (not found in those sources; `./p prior` and notes search found no earlier statement; a miss
proves nothing).** P3, the twisted label: `f(2n) = 2 f(n)`, `3 f(2n+1) = 2 f(3n+2)`, with the exact count
(divergent classes over `Q`; cycles with `p | 2^k - 3^m` over `F_p`), the closed form `f = (n + s(n)) 1_B(n)` on a
cycle class over `F_p` (`s` = path sum `c_v/3^m` to a base point of the cycle; over `R` on a divergent class it
is `C(n) = n + sigma(n)` when the product converges), and the rank-2 inhomogeneous solution `phi = -n`.

**Computed in round 2** (`twisted_hankel.py`, anton's window, identities asserted on `[1,3X]`):
- `3x+5`, `p = 5`: the twisted label of the single class of 19 (resp. 187) has full column rank 64 at `X = 2048`
  (16 at `X = 512`), also after adding the linear solution.
- `3x+7`, `p = 7`: the twisted label of the class of 5 is `n mod 7`: Hankel rank 2, although it separates the two
  classes. Reason (paper): in world `d`, modulo `p | d`, `n -> n` is itself a twisted label (`s == 0 mod p`), so
  `sum_C kappa_C f_C(n) = n`. A twisted Hankel lower bound therefore needs a hypothesis excluding linear labels,
  and this identity is a genuine example of "global arithmetic forces a rank defect", in a world where the
  conclusion is harmless.

**anton's test question** (if moving one survivor leaves a rank estimate unchanged, what extra structure would let
the argument detect it?). Answer: a label that carries the trajectory's own cocycle `(l, m) -> 2^l 3^(-m)`. For
the twisted label the value at a survivor `n` is `n + s(n)`, tied to `n` itself, so a survivor cannot be permuted
without breaking the two identities; one survivor is then an exact corank-one event in a named field. The 0/1
label forgets `(l, m)`, and that is why its rank estimates are permutation-blind. Three things must be separated,
each by a different place: sign (real: `C(n) = n + sigma(n) > n`), denominators (primes of `d`: there
`f = n 1_B`), position (2-adic digits). A tolerant estimate (O2) sees none of them.

**Coordinator's question: does this give or obstruct a constructive upper bound (a forced rank defect)?**
- It does not give one. Proving "every twisted solution is `-n`" over `Q` is noDivergentOrbit, and over all `F_p`
  it is both open steps.
- It obstructs one route (Obstruction, paper): at the primes 2 and 3 the twisted system is contracting, so its
  solution modulo `2^q` is unique (`-n`) whether or not an exception exists; an exceptional class enters only
  through denominators `2^l` (a 2-integral box label is divisible by `2^(steps inside the box)`, hence `== 0 mod 2`
  at every `n < 2X` for `L = 3X`; only odd `n >= 2X`, which leave the box in one step, are free). So 2-adic precision alone ("Frobenius in characteristic 2", simultaneous
  approximation with modulus `2^q`) cannot force a defect that distinguishes failure. Grammar excluded: defects
  read off a contracting twisted system at its own bad primes. Not excluded: characteristic `p >= 5`, or `Q` with
  a real positivity input.
- It names the field for his item 3 ("the field may vary with X"): for a cycle the only fields where the twisted
  count changes are `F_p`, `p | 2^k - 3^m`; for an escape, every field of characteristic not 2, 3.
- It supplies a second target next to his: the inhomogeneous twisted system, whose true solution has Hankel rank 2
  (not 1) and where a single exception adds exactly `(n + s(n)) 1_B`.

Controls on P3: row 1 (worlds) and row 16 (reflection) above; row 23 (planted unit, delete the edge at 341): the
tree of 341 becomes a class with no cycle, so the `Q`-kernel has dimension 1 there (paper): P3 detects the plant,
as an exact encoding must, and so proves nothing about its absence.

**Verdict after round 2 (same bar both ways).** Bridge: not found. Obstruction to "ATG lower bound + termwise
upper bound on one orbit": O1, paper plus exact integers, not Lean. P3 is a reformulation with a finite check,
not Lean. Reliance on the preprint: only its cut-rank theorem (re-derived by hand) is used; Part III is not.
