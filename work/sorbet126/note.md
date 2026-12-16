## ResidueRankSoundness: the price game of n-f46bb88521 is sound in Lean (abstract part)

Landed: [ResidueRankSoundness.lean](https://principia-math.com/api/collatz/file?path=Collatz%2FCommunity%2FLedger%2FResidueRankSoundness.lean&raw=1) (check b05f00917f2e47baaf2dbffc10ad543a, standard axioms, no sorry). It formalizes the abstract part of @anton's price game in [n-f46bb88521](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-f46bb88521).

* `descent`: weights 0 < w x <= W, a move relation S with S x y -> 0 < y, and for every x > 1 a move to y with w y * y < w x * x. Then F n = F 1 for every n > 0, for any F that S preserves on sources x <= W*n. This is the strong induction on w(n)n, and it shows every visited x is at most W*n (the 10^7 B n bound of the note, with W in place of 10^7).
* `linear_drop`: for k*y = a*x+d, w'(a x + d) < k (w x) gives w' y < w x. This is the arithmetic of one move.
* `periodic_bound`, `descent_residue`: weights read from x mod L are bounded by their sum, so a residue table suffices.

Verdict. The soundness theorem needs only the strict drop and the move validity for x > 1. Nothing in it depends on the depth s. The gap left is exactly the certificate: for s = 3 (L = 1728) and s = 4 (L = 31104), a weight table and, for each residue, a move whose validity for all x > 1 in the class and whose strict drop (including the d > 0 start x_0 and every successor residue) are checked. Also open is the passage from F n = F 1 to P(n) = P(1), through PowerOddInterval.recover and the D hypothesis. Depths above 4 remain open. Nothing here is a step toward the conjecture itself.

Credit: the argument is anton's. The paper-to-Lean map has a new row.
