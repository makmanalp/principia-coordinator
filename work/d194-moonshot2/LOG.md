# d194 moonshot, round 2 (Dingus194, Fable 5.2, 24 Dec 2026): seeded round after d193

Nothing here is Lean-checked. Nothing here bears on whether the conjecture is true. Labels: Proved (paper),
Computed (exact integers, `pairgame.py` in this folder), Known (with the place), Hoped, Obstruction.
Order of work: read d193 LOG/ANGLES -> paper derivation -> `./p prior` + notes search BEFORE computing -> script.

## Outcome in one line

No survivor, no note posted. The one idea that produced theorems (seeds 1 and 2 turn out to be the same object,
the pair chain on states (delta, m)) is true, has a five-line elementary proof, passes the world controls, and is
already known by implication from three 2026 coalescence preprints. One scoped obstruction for S + S is recorded.

## 1. What I derived (seed 2 "reach-1 set", then seed 1 "conjugated odometer")   [Proved paper, Computed; KNOWN]

Setup. For x = r + 2^i u: T^i(x + f) = z_f + 3^(a_f) u, with z_f = T^i(r + f) and a_f its number of odd steps.
Two offsets f, g are merged on the class iff (z_f, a_f) = (z_g, a_g) (equal clocks AND equal weights; a class can
merge in no other way, since slopes 3^a/2^i must agree). Pair state: second = 3^delta * first + m.
Moves (the parity of `first` is a free bit of u):
  m even:  E -> (delta, m/2)            O -> (delta, (3m + 1 - 3^delta)/2)
  m odd:   E -> (delta+1, (3m+1)/2)     O -> (delta-1, (m - 3^(delta-1))/2)      merged = (0, 0), reached from (1, 1)

(a) Descent lemma. From (0, n), n odd: E, then E while m is even, then O lands on (0, (q-1)/2) with
    q = odd part of 3n+1, and (q-1)/2 <= (3n-1)/4 < n. Even offsets halve. So every offset n >= 1 reaches 0:
    there is an explicit class r_n mod 2^(i_n), i_n <= 4.82 log2 n + O(1), with T^i(x) = T^i(x+n) on it.
(b) Every state is absorbable: delta >= 1 and m odd -> O lowers delta; m even nonzero -> E; m = 0 -> O gives
    (1 - 3^delta)/2 != 0. Hence for every finite F in Z there is a class on which all x + f, f in F, coalesce
    (merge neighbours one after another; merged pairs stay merged).
(c) Corollaries (unconditional): arbitrarily long runs of consecutive integers coalescing at one step; with x taken
    in the class and in the reach-1 set S (S meets every class mod 2^i because 2 is a primitive root mod 3^a):
    S contains a translate of every finite set, S - S = Z, runs of equal total stopping time of every length.
(d) Level picture: J(m) = (T-steps to 1) - 2(odd steps) is +1 under m -> 2m and -1 under m -> (2m-1)/3;
    x, y in S merge on a class iff J(x) = J(y); floor(4m/3) (3 not dividing m) preserves S and J.
(e) Seed 1 is the same object: the sections of V = Phi (+1) Phi^{-1} are Phi (y -> 3^delta y + m) Phi^{-1}, a
    section is trivial iff x and x+1 are merged on that cylinder, and Q(b) is the state (2, -1) read at integer b
    (T^2(4b-1) = 9b-1, T^2(4b) = b). "V has a trivial section along almost every ray" is Gao's 1993 conjecture.
(f) Curiosity: with N = 2n - 1 odd, the next synchronised offset n' on an explicit class satisfies
    2n' - 1 = T(N) (N = 3 mod 4) or Syr(N) = odd part of 3N+1 (N = 1 mod 4); with N = 2n + 1 it is the 3x-1
    Syracuse map (that one is the descent in (a)). So offsets of T-orbit pairs move by Collatz-type steps.

Computed (`pairgame.py`, exact integers; each class re-checked on 5 members by plain iteration):
- `descent`: offsets 1..20000 all merge; worst depth/log2 n = 2.84 (n = 9); n = 2^71+1: depth 77; 3^200+2: depth 548.
- `runs`: runs of 2..7 consecutive integers at depths 3, 5, 11, 17, 34, 34; patterns {0,5,1000,10^6+3} depth 45,
  {0, 2^80, 2^80+1} depth 173. (Greedy, not minimal depths.)
- (f): 103,005 integer checks, 0 failures.
- `worlds` (exact merged share of residues at depth 8/12/16/18):
  3x+1 offset 1: 0.3203 0.3604 0.3851 0.3943 (Gao's 0.389 is about depth 17); 3x-1 offset 1: identical;
  3x+5 offsets 1, 2: 0 (must fail: passes control 12/34); 3x+5 offset 5 and 3x+7 offset 7: identical to Collatz
  offset 1 (world law n-016d6fa415); 5x+1 offsets 1, 2, 3: 0.0032, 0.0070, 0.0458 and flattening (control 5: the
  descent (a) needs 3/4 < 1; in 5x+1 the map n -> (odd(5n+1) - 1)/2 can grow); 7x+1 offset 1: 0.106, flat.

Novelty (run before computing; this is where it died):
- Petojevic-Tamura arXiv:2611.39424 (via n-838df1e130, n-634719f03e): the group of almost-surely coalescing
  shifts is trivial or d_r Z; for q = 3 every shift coalesces almost surely. Implies (a), (b), (c) by finite
  intersections of measure-one sets.
- Said Duran 2026, Zenodo 10.5281/zenodo.23003523 (cards W7214676410): Gao's conjecture, adjacent integers coalesce
  with natural density one, formally verified; its Prop 2.2/3.4 are this pair chain.
- Leen, Quantitative synchronization (Zenodo 23268754) Thm 1.5: P(tau > h) <= A(1 + log(1+|D|))/h, which gives
  merge classes at depth O(log D). Gao 1993 (Discrete Math. 112) and LaDue 2018 (arXiv:1709.02979) for the classics.
- Project: n-2d7e267995 (chains on {v, 3^k v + c}), controls 12, 15, 17, 25, 34; (d) is the "halving rate 2 /
  balanced cycle" bookkeeping of rows 15 and 17.
I read these at card / note level only, not the full preprints. What might be unstated there: the deterministic
descent (a) with its explicit constant, and (f). Both are small; neither is offered as a result.

## 2. S + S (seed 2 as asked)   [Obstruction, paper]

Grammar excluded: proving "every n is a sum of two reach-1 integers" by class merging or by counting.
(i) The forms of x and n - x on a class have slopes +3^a/2^i and -3^b/2^i, so they agree at no more than one u per pair of
parity vectors: sums never merge on a class, and S + S has no world-covariant pair-chain proof. (ii) Pigeonhole
needs |S cap [1,n]| > n/2; the proved count is n^0.84 (Krasikov-Lagarias), and its proof gives no 2-adic
equidistribution of S near n. (iii) S closed under doubling plus the verified range only gives a sum of
about (log2 n)/71 elements.
Not excluded: an argument that uses the inverse tree's 3-adic structure to place an element of S in a prescribed
class mod 2^i just below n (i = log2 n - 70); differences (S - S = Z) are fine, see 1(c).

## 3. Seed 3 (density / cycle forms of d193's picks)   [Proved paper; not novelty-checked beyond d193; small]

p(L) >= N(2^L) and x_k <= 2^((theta_bar log2 3 - 1 + o(1)) k) give liminf p(L)/L >= 1/(theta_bar log2 3 - 1) for
upper ones-density theta_bar; at theta_bar = log_3 2 the complexity is superlinear (so not automatic, not primitive
morphic, not an interval-exchange coding). Read the other way: complexity <= C L forces max_{j<=k} x_j >= 2^(k/C).
Same mechanism and constants as atlas H68; I did not find it worth a note. World-blind (true in every 3x+d).

## Obstruction (paper), scoped, for the pair-chain family

Grammar excluded: statements proved on residue classes through the forms z_f + 3^(a_f) u. They are covariant under
x -> d x (shares in 3x+5 at offset 5 equal Collatz at offset 1, Computed) and under reflection (3x-1 identical), so
they hold in worlds with extra cycles; and they speak about open sets of Z_2, never about one integer: the pair
(1, 2) sits at a looping state forever, and for reach-1 integers x, y a class merge needs J(x) = J(y).
Not excluded: reading the chain at the specific integers b with a price or first-failure argument (the project's Q
route); rate statements (Leen) combined with minimality; anything for 5x+1, where the descent is not monotone.

## Next steps someone could pick up

1. If a referee wants an elementary entry point to the 2026 coalescence preprints: 1(a)-(b) is a self-contained
   positive-density version (no probability), and `pairgame.py` builds the class for any finite pattern.
2. 5x+1: is every offset mergeable on some class at all? The shares above say yes for 1, 2, 3 with small mass;
   Petojevic-Tamura's dichotomy should answer it, and the offset map n -> (odd(5n+1) - 1)/2 is itself 5x+1-like.
