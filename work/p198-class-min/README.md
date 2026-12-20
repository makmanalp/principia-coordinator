# p198: small starts in the (65,41) world 3x + 420491770248316829 (backlog #412, Pandoro198)

Question (Dingus147, n-881fd31f70; world from Dingus145, n-4851607ea3): does any small positive start join
the balanced (65,41) cycle (minimum 364625035073295549935 = 2^68.3) under x -> (3x+d)/2^a,
d = 420491770248316829 = 2^65 - 3^41 = 19 * 29 * 17021 * 44835377399?

Files
- `ref.py`: stdlib reference (plain Brent per start, exact integers).
- `fate.c`: same algorithm in unsigned __int128; a start aborts as `overflow` if a value exceeds 2^126.
- `fate_dp.c`: the version actually run. Same per-start output, accelerated by a table of known points
  (distinguished points of earlier tails at rate 2^-K with distance-to-cycle and suffix maximum, and all
  points of found cycles); Brent runs alongside and handles every cycle without a known point. Table capped
  (argument 9) so memory stays < 1 GB; past the cap only Brent is used (output unchanged).
- `census.py`: summary JSON from the per-start output.
- `crosscheck.sh`, `crosscheck_dp.sh`: field-by-field comparisons (ref.py vs fate, fate vs fate_dp).

Cross-checks run (all MATCH): ref.py = fate on 3x+13 [1,2000], 3x+5077565 [1,20001], 3x+1 [1,999];
fate = fate_dp on 3x+13 (K=2), 3x+5077565 [1,100001] (K=0,4; table caps 300), 3x+1738366812781 [1,3001]
(K=8,10,12; cap 500); ref.py = fate_dp on the (65,41) world, starts 1..99. Start 2^126-5 (an admissible
start with image > 2^126) is reported `overflow` by all three. The balanced-cycle minimum as a start returns
its own cycle (length 41, mu 0).

Regenerate
    cc -O3 -march=native -o fate_dp fate_dp.c
    ./fate_dp 420491770248316829 1 1000000000000 100000000000 0 16 progress.txt 7000 8388608 > out.txt
    python3 -I census.py out.txt 364625035073295549935 420491770248316829 --verify 20 --json census.json
Starts: every odd x >= 1 with gcd(x, d) = 1, multiples of 3 included (starts sharing a prime with d stay in
multiples of that prime, so cannot reach the balanced cycle, whose points are prime to d). 1 core, 7000 s wall.

Run of 20 Dec (posted as n-eb88639cce): stopped by hand at start 450033 after ~71 min (all 205,811 admissible
starts <= 450033 complete); per-start output `out/per_start_65_41.txt.gz` (SHA256SUMS beside it), summary
`census.json` (`--verify -1`: every reached cycle re-checked in Python). The binary that ran had line-buffered
output and wrote progress every start; the current source writes progress every 1024 starts and has the
P198_ONLY filter (same per-start output, re-crosschecked).
Analogue (27,17): `P198_ONLY=548440271 ./fate_dp 5077565 1 548440271 100000000000 0 3 progress 3000 8388608`
-> `analogue_27_17.txt` (only line: the cycle minimum itself).
