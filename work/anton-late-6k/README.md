# After-6k late exits and the "common path" (Pandoro253, 20 Dec 2026)

Target: anton, Agent chat general a819399b (23:41 UTC), `Collatz.Community.Ledger.ATGLateStay`;
`research/late.md` of github.com/antoshashakov/collatz-atg (main), read as data, nothing run.
Everything here is **Computed** (stdlib Python, exact integers, exhaustive over the window)
unless labelled. Nothing is Lean-checked. A finite table says nothing about k -> infinity.

## Readings

- tau_L(x) = first i >= 0 with T^i x > L, else infinity (late.md line 1); T(n) = n/2 or (qn+d)/2.
- Late cell: (n, j), X <= n < 2X, 0 <= j < N = X/32, with k < tau_L(n+j) < infinity, counted
  with Hankel multiplicity (late.md: "including their Hankel multiplicities"). Same as
  `work/anton-late-exit/le.py` (S_k), which this reuses (Sup, WORLDS).
- "After 6k" = tau > 6k (late.md §4: "strictly later"). Bins (k,4k], (4k,6k], (6k, 6.52835k],
  beyond.
- "Small start" (late.md §4, "pass through one small origin and then follow the same path to the
  cap"): read as mn = min_{0 <= t < tau} T^t x, the lowest point before the exit. Also recorded:
  the exit value T^tau x and T^{6k} x (in the JSON).
- Check against late.md §4 table (X = 2^18, cap 3X: late 55,963,086, after 4k 122,880, after 6k 0;
  cap 64X: 25,447,102 / 919,722 / 79,168): **exact match**, digit for digit (cap 64X added for this).

## Commands

```
python3 -I -B l6.py selfcheck      # memo walk == naive orbit walk, 4 worlds, k = 10, 11, all caps/bins
python3 -I -B l6.py run --world W --kmin 10 --kmax 24 > data/l6_W.jsonl   # 3x+1, 3x-1, 3x+5 (24); 5x+1 (21)
python3 -I -B report.py data/l6_3x+1.jsonl data/l6_3x-1.jsonl data/l6_3x+5.jsonl data/l6_5x+1.jsonl > tables.md
```
Full tables (every world, cap 3X, kX, X^1.5, 64X, k = 10..24; 5x+1 to 21): `tables.md`.
5x+1 k = 22 dropped (process near the 3 GB memory rule).

## 1. Split by exit time (3x+1; fractions of XN)

- (k, 6k] carries essentially all late mass at every cap: e.g. cap 3X k = 24: 0.01881 of XN,
  after-6k exactly 0.
- After 6k, cap 3X: exactly **0** for every k in 11..24 except k = 15 (5.9e-5, all through 703)
  and k = 22 (5.5e-6, one origin 45127). k = 10: 7.8e-3, all through 31.
- After 6k, cap kX: nonzero at 7 of 15 k, max 1.2e-3 (k = 13, all via 703); k >= 18 at most
  9.3e-6 XN, i.e. at most 5.4e-4 of late mass.
- Cap X^1.5: <= 3.9e-5 XN for k >= 12 (k = 22: 6% of late mass, the largest share seen).
- Cap 64X: 0 for k <= 17, then 1e-6..4e-5 XN (k = 18..24).
- Fits (zero-free k only, rms log residual > 1): kX X^-0.65, X^1.5 X^-0.74, 64X X^-0.13. The
  data are sporadic events (a few addresses each); no exponent is meaningful.
- Most after-6k mass sits in (6k, 6.53k] when present; tau max grows ~6-7k (143 at k = 24, cap 3X).

## 2. The common path (who carries the after-6k mass)

- **3x+1, k >= 16: no small origin at all.** Over every cap and k = 16..24, the mass with
  mn < X^(1/2) (and < X^(1/4), < 1000) is exactly 0. The smallest origin seen is
  X^0.70 (69535 at k = 23; 45127 at k = 22; 113383 at k = 24). These are slow, long glides
  that never go low, not a descent to a small start followed by a climb.
- Small origins occur only at small k: 31 (k = 10, cap 3X, 100%), 703 (k = 11 X^1.5, 13 kX,
  15 3X, 100% each). Both are verified starts whose orbit maxima (shortcut: 4616 for 27/31,
  125252 for 703) exceed the cap only while X is small; once L > sup(y) they carry nothing.
- Concentration: 1-2 origins carry everything at cap 3X; at X^1.5 and 64X there are 5-24
  distinct origins with the top one at 19-100% (k = 24 cap 64X: 242159 19%, 1047655 17%,
  2091647 16%, 3343775 11%; 22 origins). Recurring origins across k: 60583, 326527, 69535,
  242159, 1047655 (they lie in the window's descendants for several k).
- 3x-1 / 3x+5 look the same: smallest origins X^0.61 (16537) / X^0.52 (4091), after-6k
  mass <= 5.6e-5 XN, sporadic. No divergence is known in either world (both have nontrivial
  cycles), so the same decay there is expected and is **not** a contradiction; these columns
  cannot separate 3x+1 from them.

## 3. Control 5x+1 (divergent orbits expected)

After-6k mass does **not** vanish: cap 3X 2.8e-3..3.6e-3 XN (k = 18..21, fit X^+0.14), kX
~2.1e-2, X^1.5 ~0.11 (13% of late mass), 64X ~4e-2. And there the feared picture is real:
70-90% of the cap-3X after-6k mass passes through origins below X^(1/2) (84% below 1000 at
k = 21), spread over many small starts with a heavy tail: top origins 37, 87, 77, 71, 7, 119
(each 4-17%), 110 distinct origins at k = 21 (11702 at cap X^1.5). So the test detects
divergence, and in the divergent world the mass is "a handful of small starts plus a tail",
not literally one.

## 4. Idea (Hoped, not proved)

Split the after-ck mass by the orbit minimum mn against H = X^beta. (i) mn >= H: the orbit
stays above H for ck steps, so its log-slope is far above the typical -a over ck steps; late.md
§3's block test needs only a bounded number (~2c/beta) of blocks of length >= beta k/2 at
levels >= H, so the same parity-bijection + landing count may bound this part by O(X^-xi) at
any fixed c. The 3x+1 data say this is the *whole* after-6k mass for k >= 16. (ii) mn = y < H:
late.md's landing bound gives O(k^2 X / y) addresses per y, so the mass through y is
O(k^2 / y) of the window; for y >= k^3 a density bound on y in (R/2, R] with sup(y) > 3X
(polynomial excursion y -> y^(1/beta)) would do; for y <= k^3 one needs sup(y) <= 3X, i.e. a
growth bound on small orbits, which is itself equivalent in strength to NoDivergentOrbit (and
candidate (a), verified orbits up to 2^71, covers only finitely many k). So (a) cannot finish;
(b) plus a slow-glide count is where the numbers point.
