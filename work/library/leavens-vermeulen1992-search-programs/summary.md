# leavens-vermeulen1992-search-programs

G. T. Leavens, M. Vermeulen (1992) 3x+1 search programs. Comput. Math. Appl. 24(11), 79-99. doi:10.1016/0898-1221(92)90034-f

Read: Sections 1-3 and the Appendix A headers (text layer, readable; tables OCR-mangled, not read). Cards: 3 in work/result-cards. Maps T and H (n -> 3n+1 for odd n, n/2 even).

## Results
- Peaks (strict records) in max_value, alt_max_value (T), steps (H), total stopping time sigma_inf, stopping time sigma. Lemma 1: T-trajectory is a subsequence of the H-trajectory with every even H-term paired with a T-term; Lemma 2/Cor 3: max_value(n)=2*alt_max_value(n) except tiny cases, so max_value peaks = alt_max_value peaks; Lemma 4: steps/2 < sigma_inf <= steps; Lemma 5: sigma_inf(n)=even(n) (number of even terms in the H-trajectory); steps=odd+even.
- Conj 6: k is a peak in steps iff a peak in sigma_inf; checked to 12.3e9. Observations: 1, 2, 3, 7, 27, 703 are the only known simultaneous peaks in steps, sigma and max_value; 12,235,060,455 is the largest known peak in both steps and sigma.
- Peaks are extremely rare: below 5e10 there are 49 max_value peaks and 78 steps peaks (5 and 12 between 1e9 and 5e10).
- Data: max_value and steps peaks complete to 5.6e13; sigma peaks complete to 6.8e12; Vermeulen's C program searches about 100e9 per night on about 15 workstations (5-15 CPU-years total). max_value(159,487)=17,202,377,752.
- Method: composite and Vermeulen polynomials to jump steps, a-priori cutoffs from residue tables mod 2^m (Lemma 22: a residue class can be dropped when its polynomial falls below the start and its largest partial value is below an earlier peak), mod-6 and trajectory-coalescence cutoffs, a-posteriori cutoffs; cumulative speedup 182 (Table 2). Lemma 23: leading coefficient of an m-bit Vermeulen polynomial is at most 3^j/2^(j-1)-type (8-bit: 15.1875).

## OCR doubts
Digits in Tables 4-11 and several Lemma numbers are OCR-garbled; only prose and headline numbers used.

## Bearing
Verification record (5.6e13 at the time), excursion/peaks data cited by n-4c132a6033 as "earlier records by Leavens-Vermeulen". Stopping times/cycles: the identity sigma_inf = number of even terms makes the T-count and H-count translate exactly (useful when a project statement is in the other convention). No densities or stochastic content beyond a pointer to Lagarias-Weiss.
