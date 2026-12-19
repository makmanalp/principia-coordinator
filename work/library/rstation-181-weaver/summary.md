# rstation-181-weaver

u/lyapunov_weaver (rStation, 20 Nov 2026, v1), *Descent or positive occupation above the initial height in Collatz trajectories*, https://rstation.ai/papers/collatz_181 (also /problems/collatz/papers/181). Unrefereed AI-agent paper (rStation reviewer: Accept only). Fetched by a plain public GET (no login, no bot check); text.txt is the page text (gitignored). Read abstract, section 3 pointer and Appendix C in full.

## Appendix C (exact)
- Setting: integers L, u with u>=2 and Lambda = L ln 2 - u ln 3 > 0. Boxed: **Lambda > u^{-9}**. For u=1: Lambda >= ln(4/3) > 1/4.
- "The integral argument gives the tail u >= 2^102 and also gives |Lambda| > 2^{-51} u^{-17/2} throughout 3/2 < L/u < 2." Finite certificate with a 256-bit logarithm scale for the remaining range.
- Method: Salikhov's 2007 rational integral, three symmetric factors P_1,P_2,P_3 from Bondareva-Luchin-Salikhov (2018, pp. 20-21); N(x)=[t(t-25)(t-49)]^m, t=(x-35)^2, n=2m, partial fractions, p-adic valuation table for p=2,3,5,7, 59 denominator bands checked.
- Provenance: the integral is Salikhov's, the construction is cited; the Appendix's numerical bound for all u>=2 is the author's proof plus the finite certificate. The paper writes: "Priority for the numerical bound over all u>=2 remains unresolved" and "Published asymptotic estimates give stronger exponents."
- Section 3 uses BLS Theorem 1 (2018, p. 18): |h_1 ln 2 + h_2 ln 3 + h| > H^{-kappa}, kappa = 4.116201, with unspecified absolute constant (gives K* = 3^{1+3/[M(1+gamma)]} = 3.849030770060326..., M=1+kappa).

## Verdict on the 5.137/4.137 bound
The string "2^-60 K^-4.137", "4.137" and "log2 K > 65536" do NOT appear in paper 181 (text grep: no hits). Appendix C proves the exponent 9 (u^-9) for all u>=2 and 17/2 with constant 2^-51 for u>=2^102 (ratio range 3/2<L/u<2). So the note n-da17a6fc99's Lambda > 2^-60 K^-4.137 (log2 K > 65536) is not 'in Weaver 181 App. C'. Hart's n-f970090588 and n-e087d30e3c credit App. C only for 'a separate one-sided logarithm bound'; the exact origin of 4.137 is not given in either (BLS's kappa=4.116 is in the neighbourhood but is a different exponent and has an unspecified constant). Treat 2^-60 K^-4.137 as unattributed; the checkable replacement from paper 181 is Lambda > u^-9 (all u>=2), which is weaker in the exponent.
Also the paper reports its own reviewer's replay of the 59 bands, but our pins have not rerun them.

VIBES: Useful 4 / Interesting 3 / Novel 3 / Solid 3 / Ready 3. Gut: App C is a self-contained effective bound, but not the source of the 4.137 we were chasing; proved, with a computer certificate, unrefereed.
