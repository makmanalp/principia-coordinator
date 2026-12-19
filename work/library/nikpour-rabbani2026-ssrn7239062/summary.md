# nikpour-rabbani2026-ssrn7239062

P. Nikpour, M. Rabbani (2026), *A certified density exponent for the 3x+1 problem and the smallest atom of the Syracuse random variable*, SSRN 7239062, doi:10.2139/ssrn.7239062. Preliminary version (their wording), preprint, unrefereed. Read abstract, Sections 1-6 (text layer; superscripts partly lost, constants below cross-checked between abstract and text). Corpus record exists (tier C).
Local cache only.

## Statements (exact)
- pi_a(x) = #{n<=x : T^j n = a for some j}, a not 0 mod 3 (T shortcut map). History: Applegate-Lagarias pi_1 >> x^0.81; Krasikov-Lagarias (2003) >> x^0.84, a feasible point of an LP in 3^{k-1} variables at k=11.
- Thm 1.1: for every a not 0 mod 3 and large x, pi_a(x) >= (16888)^{-1} a^{-0.914947} x^{0.914947}. Certificate at k=20, lambda=3771/2000, 64-bit exact integer inequalities (2); k=19 gives 0.909197; the k=20, lambda=377/200 row (gamma=0.914565) is said to overlap with Allikvere [8].
- Thm 1.2: c_n = min_{3 not| b} P(Syrac(Z/3^n) = b) >= 5.78e-5 (3t)^{-n}, t=10449/10000, hence beta <= 1+log_3 t = 1.039979 (against Tao's recorded 3.1404 = log(63/2)/log 3; threshold named in Tao [7] to beat 0.84 is beta<1.04). They remark this does not improve Thm 1.1 (route gives 0.8473).
- Thm 1.3: for the digit-clock operator B, min_m M_l(m) = 3^{l+1} c_{l+1}; c_1=2/3, c_2=1/63, c_3=1598/262143, c_4=32229341141792/18014398509481983, denominators 2^{2*3^{n-1}}-1 (the order of 2 mod 3^n). Lemma 5.2: B is the Frobenius-Perron operator (Haar measure) of the IFS Phi_s(x)=(3x+1+eps_s)/2^s with P(s)=2^{-s}.
- Prop 4.2: LP_k(2) is infeasible for every k>=3, so lambda_k<2 and the exponent at level k is strictly below 1. Prop 6.1: eigenvector certificates have max c >= (lambda^{alpha-1}/rho)^{k-2}; at lambda=2, >= (3/2)^{k-2}, so C_max grows geometrically and the constant degrades; they do not prove the route cannot reach exponent 1.
- Statement on use of AI: parts developed with Claude Opus 5; authors take responsibility.

## Notes
- Concurrent independent work: J. Allikvere [8] (pi_a >> x^0.9145645, k=20, lambda=377/200); the paper's own new content is the 3771/2000 certificate, the identification with Syracuse Frobenius-Perron operator, Thm 1.2/1.3, Props 4.2 and 6.1.
- This beats the Allouche (2022) record of 0.84 in the preimage-count exponent; check our own notes that quote 0.84 as the record. A certificate check was not run by us (they state exact 64-bit integer verification; code not provided in the paper text).

VIBES: Useful 4 / Interesting 4 / Novel 4 / Solid 3 / Ready 2. Gut: a real improvement of the 2003 exponent if the integer certificate holds (checkable cheaply); preliminary, AI-assisted, and the Allikvere overlap needs reading.
