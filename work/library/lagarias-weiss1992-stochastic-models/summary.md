# lagarias-weiss1992-stochastic-models

J. C. Lagarias, A. Weiss (1992) The 3x+1 problem: two stochastic models. Ann. Appl. Probab. 2(1), 229-261. doi:10.1214/aoap/1177005779

Read sections 1-4 and 6 (OCR, Vision; key lines checked against page images 230, 232, 234); sections 5-6 tables read from OCR only. Cards: 5 in work/result-cards. Map T.

## Notation
sigma_inf(n) total stopping time (to 1), t(n) maximum excursion, N_k=#{n: sigma_inf(n)=k}, gamma=limsup sigma_inf/log n, delta=limsup log N_k/k, rho=limsup log t/log n.

## Proved for T (elementary)
gamma >= (log2+log3)/(log2)^2 = 3.72931 (from n=2^k-1, T^k(2^k-1)=3^k-1); rho >= log3/log2 = 1.58496; (1/4)log2 <= delta <= (1/2)log3, i.e. 0.17328 <= delta <= 0.54931 (upper bound by the Terras-type argument; (1/2) log 3 is read from the image); the average-case value of sigma_inf/log n is ((1/2) log(4/3))^-1 = 6.95212.

## Models and theorems (model-only)
- Random-walk model (independent walks, steps log(1/2) or log(3/2) with prob 1/2): Thm 2.1: limsup sigma_inf(omega_n)/log n = gamma_RW a.s., gamma_RW unique root > (1/2 log(4/3))^-1 of gamma*g(1/gamma)=1 with g(a)=sup_theta [a theta - log((1/2)(2^theta+(2/3)^theta))]; gamma_RW = 41.677647. Thm 2.2: density statement for those n with sigma/log n >= alpha (counts about x^(1-alpha g(1/alpha))); Thm 2.3: rho_RW=2; Thm 2.4 analogue for excursions.
- Branching models (backward T^-1 mod 3^j): Thm 3.1: expected leaves of the pruned depth-k tree from a root coprime to 3 is (4/3)^k [formula (3.8) OCR-garbled]; Thm 3.2/Cor 3.1: log N_k(omega)/k -> delta_BP = log(4/3)=0.28768 a.s.; Thm 4.1: gamma_RW=gamma_BP=41.677647 (duality, proved).
- Section 6: greedy backward-search algorithms (Vyssotsky 1987) and their branching models, limit beta(d) -> beta_BP as depth d->infinity; largest observed gamma(n) in their data is 32.38 (n with 755 iterates), model predicts 41.68.

## Conjectures for T
Conj 1: gamma = 41.677647 (no proof expected: logically possible Collatz holds and gamma=infinity). Conj 2: lim log N_k / k = log(4/3). Conj 3: rho = 2 (empirical Table 3; "unprovable at present").

## Bearing
Stopping times: gamma is the project's "logarithmic-time" target; the model value is the benchmark that the project notes cite (n-4aca0f0653: C*=m_*/(m_* log2 - log3)=41.67764765565 matches gamma_RW, as a lower bound via finite first arrivals for T, not the full limsup; audited by n-a5f3d37ba8). Densities: Conj 2 equals the exponent heuristic for predecessor counts (growth (4/3)^k per level), compare the x^0.84-0.9 counts. Excursions: rho=2 conj is what the project cites (n-12706f526c, n-553e06b05e; Oliveira e Silva 1999 data 8n^2). Stochastic models: Section 3's backward branching process is the model behind the Applegate-Lagarias leaf-count work (1.299^k..1.361^k) which fits inside the (4/3)^k mean.
No claim here proves anything for T itself.

## OCR doubts
Vision OCR garbles most displayed formulas (e.g. "log f" is log(4/3), "41.67 7647" digits). Theorem 2.3's constant 2 and Conj 3 are confirmed on p.232; Thm 2.3 statement itself (p.235) only from OCR.

## Addendum (Sorbet302, 22 Dec): front-speed constant
Thm 3.4 (eqs 3.13-3.16, text p.249-250): first-birth constant beta_BP = 0.02399 (generation = shortcut step, location = ln size, per-step offspring x2 and w.p. 1/3 x2/3), gamma_BP = 1/beta_BP = 41.677647. Equals the odd-step front alpha* = 1.641794 (alpha H(1/alpha)=ln3) via beta = ln2(1 - log2(3)/alpha). Used for note n-a00c72b137 (Paper 09 J). Script work/s302-front-speed/cmp.py. Model theorem, not a statement about a fixed true tree.
