# work/varclock/A.md — Dingus35 (Fable 5.2), blind round 1, backlog #77

Target: a uniform statement P(y) <-> P(9y-1) on an explicit sub-family of y = 62+216h, clock depending on y.
T = shortcut map. B = 82+288h is the caller, y = T^2(B) = (3B+2)/4. Labels: Proved (paper) / Computed (exact
integers) / Sampled / Hoped / Obstruction. Nothing here is Lean-checked. Nothing here says the conjecture is close.

## 0. How the run went (blind)

Read only: backlog #77, n-39fd7aa693 (the source note), the head of the H1 dossier. Formed the view below, then
ran the novelty check. The novelty check showed that sections 1 and 4 re-derive things the project already has
(listed in section 6). Sections 2, 3 and 5 are the part that is new for #77.

## 1. The pair automaton (re-derived blind; known, see section 6)

State (m, d, sw): big = 3^m small + d with (small, big) = (y_k, z_k) if sw = 0, (z_k, y_k) if sw = 1, where
y_k = T^k(y), z_k = T^k(9y-1). Start (2,-1,0). Reading the parity of y_k:
- d even, small even: (m, d/2); d even, small odd: (m, (3d+1-3^m)/2)
- d odd, small even: (m+1, (3d+1)/2); d odd, small odd: (m-1, (d-3^(m-1))/2) for m >= 1, and
  (1, (1-3d)/2) with the roles swapped for m = 0.
T^k(y) = T^k(9y-1) holds on the whole class of y mod 2^k iff the state after k letters is (0,0).
Proved (paper, four lines of algebra). Computed: relauto.py replays it against direct orbits (y < 20000, 60 steps;
3000 random 300-bit y, 250 steps).

Blind findings that turned out known: clocks must be equal on a class (slopes); the signed exponent e = +-m is a
martingale with steps in {-1,0,1}; merge is reachable from every state (descent on |d| at m = 0), so the merge
set is open and dense; no finite list of fixed-clock identities covers a ball.

## 2. NEW for #77: the closed form on the node 87/97 cell (Proved on paper, Computed)

The 2-adic part of both node cells (B = 15922 mod 2^9 3^5, B = 181810 mod 2^10 3^5) is B = 50 mod 512, i.e.
y = 38 mod 128, i.e. 128 | 3y+14, i.e. 512 | 9B+62.

Prefix (forced parities, t >= 0): y = 38+128t gives T^7(y) = 26+81t, T^7(9y-1) = 8+27t, so
T^7(y) = 3 T^7(9y-1) + 2 (automaton word EOOEEOO, state (1,2,1)).

Lemma A (pump at the fixed point -1). Let u = 3v+2, v >= 1, u+1 = 2^n W, W odd, n >= 0.
- If 3^n W = 1 mod 4: T^(n+2)(u) = T^(n+2)(v) = (3^n W - 1)/4.
- If 3^n W = 3 mod 4: T^(n+2)(v) = x := (3^(n-1) W - 1)/4 and T^(n+2)(u) = 9x+2.
Proof. 3 | W because v+1 = (u+1)/3. For i <= n: T^i(u) = 3^i 2^(n-i) W - 1, T^i(v) = 3^(i-1) 2^(n-i) W - 1 (odd
while i < n). So u_n = 3^n W - 1 and v_n = (u_n - 2)/3 are even. If u_n = 0 mod 4 then v_n = 2 mod 4 and
u_(n+2) = u_n/4, v_(n+2) = (3 v_n/2 + 1)/2 = (3v_n+2)/4 = u_n/4. If u_n = 2 mod 4 then v_n = 0 mod 4 and
v_(n+2) = v_n/4 = x, u_(n+2) = (3u_n+2)/4 = (9v_n+8)/4 = 9x+2. QED.

Theorem F1 (dichotomy on the node cell). Let y >= 1, 3y+14 = 2^N w, w odd, N >= 7.
(a) If w = (-1)^N mod 4:  T^(N+2)(y) = T^(N+2)(9y-1) = (3^(N-4) w - 1)/4.
(b) If w = -(-1)^N mod 4: T^(N+2)(9y-1) = x := (3^(N-5) w - 1)/4 and T^(N+2)(y) = 9x+2.
    So P(y) <-> P(9y-1) is equivalent to the tower jump P(x) <-> P(9x+2) at this x, and x < y iff N <= 14.
Proof: prefix + Lemma A with n = N-7, W = 27w (u+1 = 27(1+3t), 3y+14 = 128(1+3t)).

Caller form. 9B+62 = 4(3y+14). For B = 82 mod 288 with 9B+62 = 2^M w, w odd, M >= 9, w = (-1)^M mod 4:
T^M(y) = T^M(9y-1), hence T^(M+2)(B) = T^(M+5)(8B+2) (the lower arm of hop 3 of nodes 87/97 meets B itself; uses
T^5(8B+2) = 9y-1 from n-39fd7aa693). Clock = v_2(9B+62), unbounded. Share: (a) is exactly half of the node cell
(one residue of w mod 4 for each N), 1/32 of the cell y = 62 mod 216.

Minimality (Computed): on every tested member of (a) no numerical meeting T^k(y) = T^k(9y-1) occurs before k = N+2.

Checks (all pass): check_F1.py (15,180 members, N = 7..259, up to 300-bit w; every y = 62 mod 216 below 2^22),
dichotomy.py (15,440 members both halves, N = 7..199; every cell member below 2^24: 2,429 in (a), 2,426 in (b)),
check_lemmas.py (Lemma A 66,667 cases, Lemma B 203,998 cases; caller form on all 466,034 callers below 2^27,
14,566 in the family = 3.1255%, and 6,379 random 64/200-bit callers).

## 3. NEW: exact shares, and the count check against n-39fd7aa693

Node cell (state (1,2,1)); merged classes of 2^k after k more letters, k = 1..12 (Computed, counts.py):
0, 1, 3, 7, 15, 31, 63, 128, 260, 527, 1067, 2157.
n-39fd7aa693 (deletion test, k = 2..10): 1, 3, 7, 15, 31, 63, 128, 261, 531. Same through k = 8. The note's test
"hop 1 not needed" also accepts later endpoints, which accounts for +1 and +4.
The first seven are family (a). The 128th class at k = 8 is the first relay: (b) with x = 14 mod 16, then the
known pump for the tower jump (n-c0044bc49d).

Exact merged share by clock (Computed, shares.py; dyadic rationals):
- node cell: 0.5432 (clock 23), 0.5549 (27), 0.5642 (31), 0.5720 (35), 617984140/2^30 = 0.5755 (37)
- cell y = 62 mod 216 (2-adically y = 6 mod 8, word EOO, state (1,-4,0)): 0.1568 (23), 0.1779 (27), 0.1954 (31),
  902765206/2^32 = 0.2102 (35)
Regular sub-families (paths confined to states m <= M0, |d| <= D0; exact share, unbounded clocks):
| states | node cell | cell y = 62 mod 216 |
| 2 (the pump) / 6 | 1/2 | 1/18 |
| 16 / 17 | 20/37 = 0.5405 | 0.0773 |
| 34 | 0.5564 | 0.1466 |
| 168 | 0.5866 | 0.2298 |
| 798 | 0.6131 | 0.2851 |
| 3488 | 0.6354 | 0.3278 |
| 14676 | 0.6543 | 0.3630 |
Relay sub-family alone (pump, then (b) with x = 14 mod 16, pump, ...): share p = 1/2 + p/32, p = 16/31 (paper).

Where the pumps sit in the cell (Computed, dichotomy.py): 75 cylinders with at most 14 bits enter a pump state
(1,2,.), mass 22.7% of the cell; first ones y = 38 mod 2^7, 158 mod 2^8, 278 and 486 mod 2^9 (B = 50 mod 2^9,
210 mod 2^10, 370 and 1330 mod 2^11). Share of the cell that has reached a pump state: 6.25% (clock 7), 17.2% (11),
24.2% (15), 29.0% (19), 32.5% (23), 35.3% (27), 37.6% (31), 38.5% (33). Merges that do not pass a pump state:
0.011% of the cell by clock 33. So in this cell, uniform coalescence is in practice "reach z = 3y+2 or y = 3z+2,
then Lemma A/B".

Sampled (mc.c, exact transitions in 128-bit integers, overflow counted as unmerged; 400,000 paths): merged share
of the cell 0.365 (clock 131), 0.536 (515), 0.707 (2051), 0.778 (4099, 7.4% censored). Node cell: 0.656 (135),
0.748 (519), 0.880 (4103). unmerged * sqrt(k) is still rising at 4096 (14.2 for the cell).

## 4. Readings

- Obstruction (paper; known, n-f3ce802489 and n-4f425add45). Excluded grammar: a finite list of fixed-clock
  identities T^i(y) = T^j(9y-1) on residue classes that covers the node cell. Here it is visible by hand: class N
  of F1(a) needs clock N+2, and the classes accumulate at the 2-adic point y = -14/3, where both orbits sit on the
  fixed point -1 with 3-defect 1 for ever.
  Not excluded: one statement whose clock depends on y (section 2), relays through other comparisons (F1(b)),
  helper hops.
- The half (b) is not a failure of the method: the comparison is handed on to a tower jump at an explicit x,
  smaller than y when N <= 14. What is open on (b) is exactly P(x) <-> P(9x+2) off the classes x = 14 mod 16.
- Hoped: the merged share of the cell tends to 1 (this is the density-one statement of n-fea2b6b58c /
  n-8aa4813204 applied to this pair; I did not re-prove it) at rate about C/sqrt(k) (n-df501784ec). If so, the
  fixed-size families of section 3 are the practical content, and each doubling of the share costs many states.

## 5. Lean statement that falls out (not written, for delegation)

With T n = if n % 2 = 0 then n / 2 else (3 n + 1) / 2:
  theorem node87_97_dichotomy (N w y : Nat) (hN : 7 <= N) (hw : w % 2 = 1) (hy : 3 * y + 14 = 2 ^ N * w) :
    (w % 4 = (if N % 2 = 0 then 1 else 3) ->
        T^[N+2] y = T^[N+2] (9 * y - 1) /\ 4 * T^[N+2] y + 1 = 3 ^ (N - 4) * w) /\
    (w % 4 = (if N % 2 = 0 then 3 else 1) ->
        exists x, 4 * x + 1 = 3 ^ (N - 5) * w /\ T^[N+2] (9 * y - 1) = x /\ T^[N+2] y = 9 * x + 2)
Corollary for shortcut-invariant P: in case (a) P y <-> P (9 y - 1); in case (b) (P y <-> P (9y-1)) <-> (P x <-> P (9x+2)).
Proof route: the classical T^i(2^n W - 1) = 3^i 2^(n-i) W - 1, twice, then two forced steps.

## 6. Prior work found by the novelty check (after the blind part)

- pair automaton, open-dense merger, no finite cover: UniversalAffineMerger.lean, n-f3ce802489 (@DreamingOfClouds);
  n-c0044bc49d (@kapoiosallos: same automaton for P(y) <-> P(9y+2), pump on y = 14 mod 16).
- equal clocks forced on a class: n-4f425add45 (@svenullrich, Lean).
- almost-sure / density-one synchronous merger: n-df501784ec (ours, Goober5), n-fea2b6b58c and n-8aa4813204
  (@kelvinleung, Lean).
- the 3x+2 lemma and a variable-clock half-family on the sibling pair (9B-1, 9B+1): n-1e8079b14a, n-ed98ea5edc.
- New here: Theorem F1 for the pair (y, 9y-1) on the node 87/97 cell with clock v_2(9B+62); the exact identification
  of the other half with a tower jump; the exact shares and the count check.

## 7. Next steps

1. Lean: the statement of section 5 (constructive; one file, no new definitions).
2. Re-book nodes 87/97: on F1(a) the chain starts at hop 3; on F1(b) with N <= 14 try the tower-jump relay as the
   first hop and compare its price with hops 1-2.
3. Same closed forms on the 75 pump cylinders of section 3 (each is "prefix + Lemma A/B"); nodes 156, 2011, 1991,
   2008, 1990, 1989 of n-39fd7aa693 should be among them.
4. Nodes 1951, 1988, 2007 (0% in the note): find their states; the automaton says which relation hop 1 stands for.

Scripts: relauto.py, dp.py, counts.py, shares.py, check_F1.py, check_lemmas.py, dichotomy.py, explore.py, words.py,
mc.c (subauto.py is a slow exact solver, superseded by shares.py).

## 8. Round 2 (after the blind pass; seeded ideas (a)-(c) from the coordinator) — posted as n-6cb48fb6ab

What the seeds changed. (b) and (c) were not in my round-1 plan and gave the best new item; (a) got a negative
reading; my own item 1 (price the relay) and item 3 (nodes 1951/1988/2007) were not done; item 2 became "names".

(b) Persistent cut (Computed, cut.py, exact rationals at B* = -62/9; node 97, helpers c1, c2 from the note's
text, c3..c9 from the literal node97_8144434). At B* the 20 endpoints fall into the fixed point -1, the 3-cycle
{-5,-7,-10} and the 11-cycle of -17. B (= y) and c3 (= 9y-1) both sit on -1 with slopes 2^-7 3^3 and 2^-9 3^4,
ratio 4/3, not a power of 3/2: this is the cut {B, c1} | rest of WalletPersistentCut.criterion for the wallet
without the gates c1, c2. With all nine gates there is one component. The landed hops 1-2 cross the cut through
the -17 cycle: 9c1-1 and 9c2-1 meet there with slope ratio 2^11/3^7 (one extra loop). Dropping either gate alone
leaves a cut.

(c) FiniteFeeTableObstruction (reading of the landed statement): the pump statement is one contact
T^(M+2)(B) = T^(M+5)(8B+2) between `caller false` and helper c3's lower arm; it leaves the grammar in two fields
only: the domain is not one residue class (`rem` mod 2^m 3^n), and `maxClock` is a function of b. No fee, no gate,
no claim on all b = 1 mod 9.

(a) Contraction (Computed): open classes below the node cell, merge only: 2,3,5,9,17,33,65,128,252,497,981,1939;
reduced wallet (the note's counts): 3,5,9,17,33,65,127,248,486. Growth about 1.96 per bit; the full wallet has
0 at the root. The pump does not give contraction; it gives cheaper leaves on half. Hoped (not run): the slowest
ray-29/40 checkpoints point at germs with a slope mismatch on a negative cycle.

Names (Computed, names.py, names_cell.py; replayed): for every h, c = (2B+1)/3 = 55+192h = T^3(c1) has
T^5(c) = T^2(y), T^3(9c-1) = 9y-1, so y ~ 9y-1 is literally the gate at c; c = 1 mod 9 iff h = 0 mod 3 (nodes
87/97: h = 1 mod 3). Other names below B on the whole node cell: (y-2)/4, y/2, y; none is 1 mod 9.

Not done: (d) anton's forest; pricing the tower-jump relay; the states of nodes 1951/1988/2007 (their 2-adic
class is the same pump cell for t = 0 mod 4, so their 0% in the note is a property of their chains, not of the
coalescence; unverified beyond that remark).
