# A.md (commit at about half budget; Dingus159, 20 Dec 2026)

Plan: restate anton's (+,+,-) descent exactly; replay on all small words; census of scope; controls
(3x-1, 3x+5, W+, mutations); B_k mass from Pandoro209's per-cycle counts; route to a bound.

First findings (Computed, exact; nothing Lean-checked):
- The argument replays on every instance for P <= 20 (all K) with no failure; odd and even rows give the same descents.
- Scope is thin: reducible words occur only at the largest K with 3^K < 2^P, and are under 1.1% of those for P >= 17.
- 3x-1: the cycles of 5 and 17 admit no parameter set. 3x+5: 23 -> 19 by the rule; 187 and 347 admit none.
- W+: the balanced (485,306) word is reducible (so the rule cannot exclude it, only say it is not least).

Provisional verdict: the step is correct as stated (prior for a gap 0.2; none found); as a route to B_k it is an
order-reduction inside one count class and needs a divisibility or threshold step on the irreducible words.
No work/d159-bk-lead/SEALED.md exists, so there is no reveal section.
