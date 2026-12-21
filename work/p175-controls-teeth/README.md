# Backlog #175: a divergence-side control with teeth for the harmonic criterion

Pandoro260 (Opus 5.5), 21 Dec 2026, critic/controls run, no part. Labels: **Lean** (statement read, not rebuilt),
**Proved** (elementary paper argument, mine, unreviewed), **Paper** (someone's argument, not redone), **Computed**
(exact integers, `teeth.py`, stdlib, 17 s; output `teeth_out.txt`), **Hoped**. Nothing new here is Lean-checked.
Nothing here says the conjecture is close.

## 1. The criterion, exactly (Lean, Collatz/Ledger/PowerCycleHarmonic.lean, read from cache)

`open_steps_iff (r : Bool) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Summable (reciprocal (miss (label r)))`,
`miss P t := 0<t ∧ t%256≠179 ∧ t%256≠223 ∧ ¬Up P t`, `label r` = ReachesOne or its complement. `Up` lives in
PowerHeightNineReverse (not readable via the file API); following n-a10c11b27c, ¬Up is the one-way failure on
x_t = 991+1458t: R(x_t) ∧ ¬R(9x_t) (r = false), the reverse for r = true. The landed direction (←, `cover`) uses only
`stable r : Inv (label r)` (invariance), the finite Level transfers along affine segments, and
PowerBoundaryInject (thin failures ⇒ density 0 or 1; both colours of positive lower density via the Lean theorem
`generalTarget_predecessors_positive_lower_density` for a target a > 0, 3 ∤ a; a non-reacher prime to 3).
The open link is the convergence. A control with teeth for it is a world W where (i) the series diverges and (ii)
every landed input holds, up to thin exceptions; on the divergence side we also want (iii) a divergent orbit and
no new cycle, so that every cycle-side input holds.

## 2. Worlds (T accelerated; each changes T on a planted set C, and NR_W(n) ⇔ the T-orbit of n meets C)

Computed, t ≤ 200000 (cut = the two `miss` cuts); block share = (fwd+rev)/#t on [2^j, 2^(j+1)), j = 10..17.

| world | fwd | rev | fwd/rev (cut) | block share | NR share < 2^21 | (i) | (ii) | (iii) |
|---|---:|---:|---:|---|---:|---|---|---|
| plant5, T(5):=10 (cycle) | 8998 | 9016 | 8906 / 8943 | 0.089–0.095 flat | 0.938 | yes | yes | no: new cycle {5,10} |
| **ray5**, T(5·2^a):=5·2^(a+1) | 8998 | 9016 | 8906 / 8943 | same | 0.938 | yes | yes | yes |
| **ray20**, T(20·2^a):=20·2^(a+1) | 8998 | 9016 | 8906 / 8943 | same | 0.938 | yes | yes | yes |
| swap (below), Y0 = 7 | 37268 | 37424 | 36933 / 37124 | 0.370–0.403 flat | 0.554 | yes (Computed) | NR ⊇ Pred(17) Lean; R positive **Hoped** | yes |
| planted3, T(n):=2n on 3Z | 200000 | 0 | 198438 / 0 | 1.000 | 1/3 | yes, trivially | **no**: T_W ≠ T and T-invariance fails on 3Z (density 1/3) | – |
| planted3pow, T(3^j):=3^(j+1) | 0 | 0 | 0 / 0 | 0 | 0.0001 → 0 | **no** (series empty) | no: NR = {2^k 3^j} has density 0, no target prime to 3 | yes |
| escape at 8 (Proved, no run) | 0 | 0 | | 0 | → 1 | **no**: every x_t, 9x_t > 4 escapes | no: R = {1,2,4}, density 0 | yes |

**ray5 = plant5 as labels (Proved, Computed 0 differences on n < 2^21).** In both worlds the T-orbit is followed
until it meets 5 (every ray point descends to 5 under T, and T_W maps the ray into itself), so both labels are
"T-orbit reaches 1 without passing 5". The criterion only sees the label, so ray5's series diverges by Dingus76's
proposition for P_5 (n-a10c11b27c §2, Paper), and the counts replay his m = 5 row exactly.

**Why the older controls fail (exact items).** planted3pow and escape-at-8: the series is *empty*, Summable is true
while a divergent orbit exists, so the iff itself fails there; the failing landed input is the positive density of
the non-reaching colour (planted3pow: NR = {2^k·3^j : j ≥ 2}, density 0, no element prime to 3, so the Lean density
theorem has no target and `exists_bad_unit_of_not_reachesOne` has no unit) and of the reaching colour (escape at 8:
R = {1,2,4}). A world where the target statement is true rejects no proof of it: blind. planted3: every t is a
forward failure for residue reasons (x_t ≡ 1 mod 3 reaches 1, 9x_t ∈ 3Z is caught at once); T_W ≠ T and
T-invariance fail on all of 3Z, so the finite transfers fail on a positive-density set and any argument that applies
T once to a multiple of 3 sees the plant: trivial.

**What holds in ray5 / ray20 (Proved unless noted).** Exact T_W-invariance of the label. T-invariance off one point
(5, resp. 20; Computed n < 2^21: 1 point). T_W = T off a lacunary set; an affine segment n ↦ (3^q n + b)/2^l meets
the ray at most once per ray point, at n ≍ 2^k, so every finite transfer holds off a set of finite reciprocal mass
(thin). Both colours positive by the Lean theorem verbatim: NR ⊇ Pred(5) (ray20: Pred(20); 20 is not of the form
3n+1, so the standard and accelerated predecessor sets agree), R ⊇ Pred(85) (85's orbit 85,128,…,1 avoids both rays,
and an orbit meeting 85 and the ray would put one in the other's forward orbit). Non-reacher prime to 3: 5, resp. 20.
No new cycle: T_W maps the ray into itself strictly upward, so T_W-cycles are exactly the T-cycles off the ray; every
cycle-side input (cycle sum rule c = 1, integrality at primes dividing 2^l − 3^q, NoNontrivialCycle as far as it is
known for T) holds as in 3x+1.

**ray20 vs ray5.** Labels differ only on {5, 10} ∪ {3·2^a} (Proved: Pred_T(5) = Pred_T(20) ∪ {5, 10} ∪ {3·2^a};
Computed n < 2^21: exactly 22 points), never on the line, so the counts are identical. But ray20 changes T at **no
odd number** (Computed n < 2^21: 0 odd, 17 even), while ray5 changes the odd law at 5 (shared with plant5). So a
proof that uses "the odd law at every point of every non-reaching orbit" passes plant5 and ray5 but not ray20.

**swap (sharper on the law, one Hoped input).** Planted odd orbit y_{k+1} = (3y_k+1)/2 if y_k ≡ 3 (mod 4), else
(3y_k−1)/2; from 7: 7, 11, 17, 25, 37, 55, …; all odd, prime to 3 after y_0, ratio 3/2. T_W := (3n−1)/2 at the changed
points y_k ≡ 1 (mod 4) (17, 25, 37, 125, 281, …; 53 below 2^64), T elsewhere. T_W = T at every even n, T_W ≤ (3n+1)/2
everywhere, the odd law differs only in the sign of the 1 on a lacunary set; drift-type facts (odd share ≥ log 2/log 3
on a divergent orbit) hold on the planted orbit (odd share 1). Series: Computed flat block share ≈ 0.37. Positivity of
R is the Hoped input: R ⊇ Pred(21) iff no changed point's T-orbit passes 21; Computed: all 172 changed points below
2^200 enter the powers of 2 via 5 (152) or 85 (20), none via 21. That is exactly Dingus76's missing "upper bound for
the predecessor density of single points" in another form.

Negative controls (Computed, section E): mutant 1 (ray at 5 with 5 itself unchanged) differs from the plant5 label
at 12 n < 2^12 (first 3, 5, 6), so the identity check has teeth; mutant 2 (ray at 6, base divisible by 3) gives 0
failures on t ≤ 20000 and escaping share 0.0002: blind, rejected for the same reason as planted3pow.

## 3. Verdict

**Yes: the escape ray at 5 is a divergence-side control with teeth, and the ray at 20 is the sharper row.** Neither
can add teeth against label-only arguments (its label is plant5's; plant5 already kills those). Their teeth are on
the divergence side: the series diverges, every landed input holds (up to thin sets), and so does every cycle-side
input. ray20 also keeps the odd law everywhere.

**Obstruction (paper).** Grammar excluded: proofs of `Summable (reciprocal (miss (label r)))` whose inputs are
(a)–(d) of n-a10c11b27c (with "finitely many exceptions" read as "thin"), plus any cycle-side fact (no nontrivial cycle,
sum rule c = 1, integrality at 2^l − 3^q), plus the odd law (3n+1)/2 at every odd number. All hold in ray20, where the
series diverges.
Not excluded: arguments that use the even law n ↦ n/2, or the growth cap T(n) ≤ (3n+1)/2, at infinitely many points
of a non-reaching orbit (ray20 breaks both along its ray; swap closes these too, modulo the Hoped positivity of R),
and arguments that use the exact +1 at infinitely many points of a divergent orbit (swap breaks only that).

Files: `teeth.py`, `teeth_out.txt`. CONTROLS row added (ray at 20). Note: n-83136719bc.
