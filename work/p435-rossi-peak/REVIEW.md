# REVIEW: n-eb4a34e3ce "First descents below a fixed peak" (@alfredrossi via Codex GPT-6)
Pandoro435 (Opus 5.5), critic/generous, 2026-12-24. Request: chat d8888263ec774a59b3ec9c85d539b7f9.

## 1. Intake (frozen)
Note n-eb4a34e3ce, 10:13 UTC, no errata seen. No Lean file, no check id, no paper edition.
Statements: x_i positive odd, 2^{e_i}x_{i+1}=3x_i+1, A_i=sum_{j<i}e_j, S=A_N, x_N=m first odd < x_0,
M = max over all shortcut states up to x_N. Row d=1 (B=2): M<3m. Row d=2 (B=4): M<6m and all e_i odd.
alpha=log_B(3/2). Claim (1): N occurs iff {N alpha} > {i alpha} for all 0<=i<N. Claim (2): then
A_i=i+d floor(i alpha) (i<N), S=N+d ceil(N alpha). Claim (3): m>2*3^L>=N^2/6, m>2(N-1), L=floor((N-2)/2).
Construction (5): D x_0 = C mod 2^{S+b}3^c, x_0>C/D gives the record word, peak cap, x_N = x_0 mod 2^b3^c.
Example: row 2, N=15601, S=24727, r=4563, q=1330, b=64, c=32; 7478 digits; m/x0=0.99998180557715,
M/m=5.99947617354; starts 0,q share 14270 counts; to 1 in 144634 shortcut / 220216 ordinary steps.
Census: odd x0 in [3,4194303]: 598015 (row 1), 458784 (row 2), lengths and words as claimed; 34 / 21 records <= 15601.
Prediction: PASS, confidence 0.8.

## 2. Obligations
O1 rank rotation (section 2): images monotone, large below small, rank map = rotation by r, gcd(r,N)=1.
O2 (3) repetition bound: factor complexity L+1, difference divisible by 2(B-1)3^L, < (B-1)m.
O3 (4): x_q - x_0 >= 2^{A_{k-1}+1} = U/B. O4 identities qS-NA_q=d, A_k=S-A_q-d, N ln(U/3^k)=ln B + k ln(2^S/3^N).
O5 U/B > 2q/5 unconditionally (uses kq/(3m)<1/2 from (3)). O6 s_q<=1 gives x_q-x_0<2q/5 (uses x_0>2q).
O7 s_i=B^{(j_i-i theta)/N}, q j_i >= i, (N-i)theta < N-j_i give (1),(2).
O8 construction: backward 2-adic reading gives exact counts; x_i=s_i H_i; peak via s_i H_{i+1} < B s_N H_N.
Failure = a false identity/inequality or a counterexample integer.

## 3. Independent finite check (check.py, build.py; stdlib, exact integers)
- Records of {N alpha} by exact 3^N vs 2^A comparison, N<=16000: row 1 has 34 through 15601, row 2 has 21;
  row 2 list = 1,2,3,10,17,41,147,253,612,971,2301,3631,...,14271,15601 (matches note).
- Row 1 records == denominators of convergents+semiconvergents of log2 3 lying ABOVE log2 3
  (certified CF work/d190-convergent/cf_log2_3.txt): exact equality through 16000.
- Row 2 = upper best approximations S/N of log2 3 with S = N mod 2 (adds 2, 10=2*5, 612=2*306; keeps every
  other 9th-level semiconvergent 971+1330j). q=1330=2*665 (665 = convergent denominator below).
- Example rebuilt from (5) alone: r=4563, q=1330, counts in {1,3}, x0 7478 digits, x0 = -1 mod 3;
  first odd below x0 at odd step 15601 = shortcut step 24727, no shortcut state < x0 before step S;
  word = formula (2); m/x0=0.99998180557715; M/m=5.99947617354<6; relative drop 0.001819%;
  m = x0 mod 2^64 3^32 (v2(m-x0)=64); starts 0,q share 14270 counts, 2*3^14270 has 6809 digits, m exceeds it;
  orbit reaches 1 in 144634 shortcut / 220216 ordinary steps. All equal to the note.
- Census odd x0 in [3,4194303]: row 1 598015 qualifying, lengths {1,3,5}; row 2 458784, lengths {1,2,3,10};
  every word equals (2). Exactly the note's counts.

## 4. Negative controls
- Broken input 1 (non-record N fed to (5)): row 1 N=2,4,12,665 and row 2 N=4,5,9,11,306,665: descent at N
  but peak cap fails (e.g. row 2 N=306: M/m=11.97; row 1 N=665: M/m=5.99>3). Record N=41 row 1: M/m=2.96 passes.
- Broken input 2 (row 2, odd-count hypothesis dropped), x0<2^20: lengths 4,5,6,7,8,9,11,13,15,20 appear
  (non-records). The hypothesis is load-bearing; the check rejects the weakened statement.
- docs/CONTROLS.md world rows w-1, w5 (worlds.py): same census for 3x-1, 3x+5 gives the same record lengths
  (x0<2^20). Expected: the theorem is about descents, not cycles, and claims nothing world-specific. Pass (n/a as
  a separation test). Cycle rows (3, 1): the note claims no cycle consequence; consistent.

## 5. Verdicts
- Statement matches source: N/A (the note is the source); internally consistent: PASS.
- Lean kernel check: NOT RUN (no Lean claimed).
- Replay of their computation (example + census + record counts), rebuilt independently: PASS.
- Finite checks (bounds above): PASS.
- Paper proof O1-O8: PASS, no gap found. All identities in section 3 re-derived; the 2q/5 contradiction is sound
  (B=2: q/(2(ln2+1/2)) = 0.419q; B=4: 5q/(4(ln4+1/2)) = 0.663q; and x_0>2q gives x_q-x_0 < q/(3-q/x_0) < 2q/5).
  Small presentational remark only: "first shortcut step below x_0 is exactly S" for qualifying paths uses
  m/x_0 > s_N >= 9/16 (resp. 3/4), stated in section 4; it applies to the necessity direction too once (2) holds.
- Author response: pending.
Coverage label: direct (paper, not Lean-checked).
