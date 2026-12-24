# Is the pair-correlation form of U_kappa a route? (Dingus208, 24 Dec 2026, backlog #575)

Builds on Dingus205 [n-0793eb1079] (the target T_kappa and its ladder) and Dingus206 [n-ba9e0ab403] (the
Furstenberg dictionary, the target U_kappa, the pair-correlation question). Labels: **Proved** = paper proof here,
**Computed** = exact integers, **Hoped**, **Obstruction**. Nothing is Lean-checked. Nothing here brings the
conjecture closer.

## 0. Verdict (same bar both ways)

- The pair-correlation statement is **true as far as exact computation reaches**: P equals its exact twist average to
  within 0.5% at every size from X = 2^19 to 2^30 (Computed; a (32,20) run was started and did not finish under machine load, so it is not reported). The exponent 1.09 is not a small-size artefact.
- It is **not a route to U_kappa**: a bound on P at the Poisson level gives U_kappa only for kappa = 0.544, weaker
  than the one-sided 0.5222 (Proved, two lines). It is the q = 2 member of a ladder kappa_q = 0.0444 + 1/q; the
  target 0.0699 needs q >= 40.
- What the run builds instead: the ladder with its first useful rungs (q = 3 would give 0.378 < 5/12, q = 4 would
  give 0.294 < 0.332), an exact engine for all q-fold counts over the whole residue ring, the controls that show
  q = 2 is blind and q >= 8 is not, a structure lemma for the two sets (Markov subsets of Hamming-cube images), and
  the cap of every Cauchy-Schwarz separation at 0.5222.

## 1. The statement, made precise

Notation of n-ba9e0ab403. sigma = log_2 3, delta_i = i sigma - s_i, fixed window delta_i in (-1, 1).
- A_k: odd residues a mod 2^k whose determined exponent prefix (all j with s_j <= k-1) is confined.
  Exactly: a = -sum_{i=0..j} 2^{s_i} 3^{-(i+1)} mod 2^k for a confined word (s_0 = 0 < s_1 < ... < s_j <= k-1).
- B_l: residues z(w) = 2^{-s_l} sum_{i<l} 3^{l-1-i} 2^{s_i} mod 3^l over confined words of length l.
- M = 2^k 3^l, X = 2^k, 2^k ~ 3^l. E = {n mod M : n mod 2^k in A_k, n mod 3^l in B_l}, |E| = |A||B|.
  N(t) = #(E in [t, t+X)). U_kappa: max_t N(t) <= C X^kappa.
- r_A(d) = #{(a,a') in A^2 : a - a' = d mod 2^k}, r_B alike. **P = sum_{0<|d|<X} r_A(d) r_B(d)** = number of
  ordered pairs of distinct points of E at cyclic distance < X (CRT).
- F_q = number of q-subsets of E of diameter < X = sum_{p in E} C(c(p)-1, q-1), c(p) = #(E in [p, p+X)).
  P = 2 F_2.
- Poisson values: lam = |E| X / M ~ X^D, D = 2(0.5222) - 1 = 0.0444. F_q^Pois = |E| lam^{q-1}/(q-1)! ~ X^{1+qD}.
  For q = 2: 2X|E|^2/M ~ X^{1.0888}. This is the "1.09".
- Exact reference for q = 2 (Proved, CRT): the mean of P over all unit twists (u, v) of (A, B), and also over all
  worlds d mod M alone, is Pbar = sum_{0<|e|<X} R_A(v_2(e)) R_B(v_3(e)), R_S(v) = mean of r_S over the residues of
  valuation v. Pbar is computed exactly from class sizes; Pbar/Poisson = 0.993 .. 0.99995 here.

## 2. The implication (checked first, as asked)

**Proposition 1 (Proved).** If F_q <= F then every window has N(t) <= q F^{1/q} + q. At the Poisson level
F = C X^{1+qD+eps} this is U_kappa with kappa_q = D + 1/q + eps/q.
Proof: m points in [t, t+X) give C(m, q) subsets of diameter < X, and C(m,q) >= (m/q)^q for m >= q. []

| q | 2 | 3 | 4 | 5 | 10 | 20 | 39 | 40 |
|---|---|---|---|---|---|---|---|---|
| kappa_q = 0.0444 + 1/q | 0.544 | 0.378 | 0.294 | 0.244 | 0.144 | 0.094 | 0.0700 | 0.0694 |

So the pair form (q = 2) gives 0.544 > 0.5222: nothing. q = 3 at Poisson level would pass the 5/12 rung, q = 4
the 0.332 rung, q >= 40 the target 0.0699. Proposition 1 is sharp as an implication: adding one window with
X^{theta/q} points to any set changes F_q by X^theta, so F_q <= X^theta never gives better than theta/q.
For large q a much weaker bound than Poisson already helps: F_q << X^{0.332 q} suffices for a new rung, against
Poisson X^{1+0.0444q} and trivial X^{1.0444 + 0.5222(q-1)}; from q = 16 on, saving half the gap (in the exponent) is enough.

**Proposition 2 (Proved, converse).** U_kappa gives F_q <= |E| C(CX^kappa, q-1), so P <= 2C X^{1.0444+kappa}.
So a computed P >> X^{1.114} would refute U_{0.0699}: the pair form is a test of U, and U passes it.

**Remark (U => T, a detail).** The map y -> z = y_l need not be injective, but its fibres have at most O(l)
points: y = (2^s z - N(w))/3^l with s in O(1) values and 0 < N(w) < C l 3^l, and N(w) determines w. So U_kappa
gives T_{kappa+eps}, as n-ba9e0ab403 says. (Proved.)

**The non-implication, seen in data (Computed, the planted control).** In world 13 (sets 13A, 13B; 13 = 2^8 - 3^5
has the cycle 421, 319, 485, 367, 557) at (16,10) the origin window [0, X) holds 15 points against a mean of 3.19;
world 1 holds 2. P/Pbar is 1.018 there and 0.970 in world 1, inside the spread of random twists (sd 0.020).
The q-fold counts do see it: F_8 = 2.75, F_12 = 8.3 times Poisson. A check of U must reject this input; q = 2 does not.

## 3. Computed: P and the whole law of N(t), world 1

`pc.c` (C, exact 64/128-bit integers): builds every point of E in [0, M), sorts by chunks, counts c(p) for every
point. Checks: (a) P recomputed from the arrays r_A, r_B agrees exactly for k <= 24; (b) `ref.py` (stdlib, own
generators) reproduces every number at (16,10) and (19,12); (c) |A|, |B| and the two earlier ratios 0.963, 0.999
agree with n-ba9e0ab403.

| (k,l) | \|A\| | \|B\| | lam | P | P/Pbar | F_3 | F_4 | F_8 | F_12 (ratios to Poisson) | max_t N(t) | Poisson max |
|---|---|---|---|---|---|---|---|---|---|---|---|
| (16,10) | 583 | 323 | 3.189 | 1156344 | 0.9695 | 0.885 | 0.778 | 0.356 | 0.059 | 13 | 15 |
| (19,12) | 1447 | 1294 | 3.523 | 13183040 | 1.0010 | 0.992 | 0.980 | 0.855 | 0.677 | 17 | 17 |
| (22,14) | 4687 | 3886 | 3.808 | 138736520 | 1.0010 | 0.996 | 0.989 | 0.916 | 0.722 | 18 | 19 |
| (24,15) | 10519 | 5830 | 4.274 | 526428972 | 1.0047 | 1.013 | 1.025 | 1.118 | 1.384 | 22 | 21 |
| (27,17) | 31903 | 17491 | 4.321 | 4800541402 | 0.9956 | 0.987 | 0.975 | 0.888 | 0.747 | 22 | 22 |
| (30,19) | 78559 | 69979 | 4.730 | 51960981792 | 0.9992 | 0.996 | 0.991 | 0.951 | 0.869 | 25 | 25 |

("Poisson max": the largest m with |E| Pr(1 + Poisson(lam) >= m) >= 1.) Window "any" (range of delta below 2):
P/Pbar = 0.9992, 0.99965, 0.99996 at (16,10), (19,12), (22,14), with max_t N(t) = 139, 216, 303.

- **Exponent.** log P / log X between (19,12) and (30,19) is 1.086; the local slope wanders between 1.07 and 1.10
  with the ratio 2^k/3^l and the factor k in |A_k|. The clean statement is P/Pbar -> 1.
- **Size of the deviations.** |P/Pbar - 1| is 0.030, 0.001, 0.001, 0.005, 0.004, 0.001. Over random unit twists
  the standard deviation of P/Pbar is 0.020, 0.009, 0.0044 (worlds), 0.0036 at (16,10), (19,12), (22,14), (24,15),
  in line with the second-moment guess (2 E(A) E(B) 3^l)^{1/2} / (2|A|^2|B|^2) ~ X^{-0.28} (Hoped as a law).
- **Higher q.** World 1 lies inside the twist ensemble range at every q <= 12 at the four sizes with an ensemble, (16,10) to (24,15) (e.g. (24,15): F_8 ratio
  1.118, ensemble 0.985 +- 0.12; (19,12): 0.855, ensemble 0.95 +- 0.24). max_t N(t) is within 2 of the Poisson
  prediction at all six sizes. The ensemble has heavy tails: one of 30 random twists at (22,14) had
  P/Pbar = 1.125 and F_12 = 252 x Poisson.

## 4. Controls

| control | what was run | result |
|---|---|---|
| random sets, same sizes | CRT average | P = Poisson by construction; no information |
| same digit structure: unit twists (uA, vB) | 40 / 40 / 30 / 16 random pairs at (16,10) .. (24,15) | mean P/Pbar = 0.995, 1.000, 1.003, 1.000. World 1 is typical. **The statement does not separate the Collatz alignment from a random one.** |
| world transfer (row 1, 22, 40): d = 5 .. 47, 16 worlds | (16,10), (19,12) | P/Pbar in [0.970, 1.058]. Blind at exponent level. q >= 6 is not blind: world 11 at (19,12) has F_8 = 6.4, F_12 = 63 times Poisson, max 20 against 17 |
| reflection (row 16), 3x-1 | exact | r_{-A}(d) = r_A(-d) = r_A(d): **P and every F_q are identical in 3x-1** (Proved; Computed equal at (19,12)). Only the positions of the windows change |
| 5x+1 (row 5) | (14,6), (21,9), (28,12) | \|B\| = 2^l exactly, D_5 < 0 (lam = 0.39, 0.20, 0.10). P/Pbar = 1.094, 0.966, 1.005; "any" window (21,9), (28,12): 1.002, 0.9995; 30 random twists at (21,9): 0.984 +- 0.070. Same behaviour: the statement is multiplier-blind |
| planted cycle (broken input) | world 13 at (16,10) | 15 points in the origin window; P/Pbar = 1.018: **not rejected by q = 2**, rejected by q >= 8 |
| the cap 0.5222 | section 5, Obstruction 2 | every Cauchy-Schwarz separation of A from B, at every q, stops at 0.5222 |
| rational-cycle integrality (row 3) | n.a. | a count, not a per-word criterion |

Reading: every control passes in the sense that the statement is true wherever tried, which is the problem. A statement
that holds for random twists, for 3x-1, for 5x+1 and in a world with a planted cycle carries no d = 1 input.
In the Furstenberg dictionary it is the Marstrand-type (almost every direction) statement, not the every-direction one.

## 5. What can be proved

**Trivial bound (Proved).** P <= 2|A|^2 max r_B <= 2|A|^2|B| ~ X^{1.5666}. Passing to CRT depth
(2^{k'} 3^{l'} <= X) gives the same exponent: 2X|A||B| Q^{-0.4778} at Q = X.

**Lemma T (toggle structure; Proved, checked exactly at (16,10)).** Let w, w' be confined words with the same
partial sums except at one index i. Then
a(w') - a(w) = (2^{s_i} - 2^{s'_i}) 3^{-(i+1)} mod 2^k and z(w') - z(w) = 3^{l-1-i} (2^{s'_i} - 2^{s_i}) 2^{-s_l} mod 3^l.
Proof: both residues are linear in the powers 2^{s_i} with fixed coefficients. []
In a strip of two integers s_i = f_i + eps_i, so A_k is a Markov-constrained subset of
a_0 - {sum eps_i g_i : eps in {0,1}^j}, g_i = 2^{f_i} 3^{-(i+1)}, and B_l (for each s_l) likewise with
h_i = 3^{l-1-i} 2^{f_i - s_l}. Consequences (Computed): popular differences with r_A(d) = 0.500|A| (d = 2/9,
the toggle of s_1), 0.333|A| at many valuations, r_B(d) up to 0.33|B|; 26 and 28 of the 40 most popular nonzero
differences of A and B are single toggles; additive energies E(A) = |A|^{2.64, 2.58, 2.59, 2.60},
E(B) = |B|^{2.41, 2.41, 2.40, 2.42} at k = 16 .. 24 (the full cube has 6^l = |cube|^{2.585}). This is the
structural reason behind the non-decaying Fourier peaks of n-ba9e0ab403 section 2.

**Best exponent for P.** Proved: 1.5666 (trivial). Conditional on E(S) << |S|^{2.6} for both sets (Computed
only): P <= 2 (E(A)E(B))^{1/2} ~ X^{1.36}; the computed Cauchy-Schwarz value is 8.6, 9.7, 15.4, 24.6 times P at
k = 16 .. 24. I did not prove any energy saving: an upper bound for E(A) needs a count of the non-coordinatewise
relations sum tau_i 2^{f_i} 3^{l-1-i} = c 2^k with tau_i in {-2..2}, which is again a sum of about log X
{2,3}-units (the door of n-ba9e0ab403 section 2.3).

**Obstruction 1 (Proved; the logical one).** Grammar excluded: any bound on P, however strong, as a proof of
U_kappa with kappa < 0.544; any bound on F_q as a proof with kappa < D + 1/q. Paper. Witness family: Proposition 1
with a planted window; in data, world 13.
Not excluded: F_q for q >= 3 as a source of new rungs; q >= 40 for the target; direct sup bounds.

**Obstruction 2 (Proved; the cap).** Grammar excluded: bounding the joint q-fold count
sum_d r_A^{(q)}(d) r_B^{(q)}(d) by Cauchy-Schwarz or Holder into separate higher energies
E_q(S) = sum_x r_S(x)^q. Since E_q(S) >= r_S(0)^q = |S|^q, the output is at least (|A||B|)^{q/2} = X^{0.5222q},
i.e. kappa >= 0.5222 for every q. Paper. This is the q-fold form of the Parseval cap in n-ba9e0ab403.
Not excluded: arguments that keep A and B coupled (the joint distribution of (d mod 2^k, d mod 3^l) on |d| < X).

**Literature (the right citations).**
- q = 2, digit sets, every direction: Nazarov, Peres, Shmerkin, *Convolutions of Cantor measures without resonance*,
  Israel J. Math. 187 (2012), arXiv:0905.3850: the correlation dimension of mu_a * mu_b is min(dim + dim, 1) when
  log b / log a is irrational. This is the theorem the pair form is the Collatz analogue of.
- all q, hence the sup: Shmerkin, Annals 2019 (arXiv:1609.07802); Wu 2019; Austin; integer form
  Glasscock-Moreira-Richter (arXiv:2007.05480). The step from L^q for all q to a Frostman exponent is the same
  Proposition 1.
- Both proofs zoom in by the plain digit shift on the real line. Here the shift is twisted by a unit
  (n-ba9e0ab403 section 1), and the frequency recursion is theta -> 2^e (x3)^{-1} theta on Z[1/2]/Z, which is not a
  real dilation. So neither proof transfers, at q = 2 or anywhere. (Reading of the abstracts and of Shmerkin's
  introduction; I did not go through the NPS proof line by line.)
- `./p prior`, `./p lit local`, `./p notes search` (pair correlation, popular differences, triple correlation, L^q):
  no project note or corpus paper states the ladder, Lemma T or the F_q data.

## 6. Next steps (constructive)

1. **Triple correlation as the next rung.** Target: F_3 << X^{1.25} (Poisson X^{1.133}, trivial X^{2.09}) gives
   T_kappa with kappa < 5/12; F_4 << X^{1.328} gives kappa < 0.332. These are counts of triples and quadruples of
   band-confined integers within X of each other at heights up to X^2. The engine `pc.c` tests any candidate
   inequality exactly, in any world or twist.
2. **Use Lemma T.** A pair (n, n+d) of confined integers is a confined path of the difference dynamics
   mu -> (3 mu + 1 - 2^c)/2^{e'}, c in {-1, 0, 1}, of size O(|d| + l) (a switched system of 3x, 3x-1 and 3x+1 type; the identity is Proved and
   checked on 60000 random steps by `diffdyn.py`; using it to count is Hoped). The same bookkeeping for q points is a q-1 fold
   difference system. This is the pair chain of ryansandford's absorption notes, at fixed height.
3. **Which twists resonate.** World 11 at (19,12) and one random twist at (22,14) show F_12 at 60 to 250 times
   Poisson. Listing their joint popular differences (in world 11 the top ones are 2^a 3^b times 1, 5, 43; `top.py`) would say
   what Diophantine event a proof of U for world 1 must exclude.

## 7. Files

- `work/d208-paircorr/pc.c`: the engine. `cc -O2 -o pc pc.c -lm; ./pc m k l fix|any u v nchunks [energy]`.
- `work/d208-paircorr/ref.py`: stdlib reference (reproduces (16,10), (19,12), any twist).
- `work/d208-paircorr/diffdyn.py`: exact check of the pair identity of next step 2.
- `work/d208-paircorr/ens.py`, `cube.py`, `top.py`, `tab.py`: twist ensembles, toggle check, top joint differences, table.
- `work/d208-paircorr/out/`: raw outputs of every run in the table.
- `work/d208-paircorr/A.md`: the frozen plan (no SEALED.md existed).

Posted as n-4fae6b2fe9 (findings). Backlog: #575 closed, #582 added (triple correlation; drafts in delegate_drafts.txt).
