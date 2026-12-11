## 4. Further data and the next steps

* **Same construction at a larger cap (computed, replayed, not paid at $2^{21}$):** row 303 height 17 closes with six helpers at largest ratio 589,824 (one of them in 314 height 2, level 16384), and row 314 height 16 with five helpers at largest ratio 221,184 (all in 224 heights 4, 6 and 303 height 5). Both are whole heights; they need a successor rank with a larger cap that keeps all existing purchases (rank-design work).
* **Where this menu stops:** with $L\le46$, at most 18 odd steps and helper ratio up to $2^{26}$, no chain for row 303 height 16, row 314 heights 13–15 (searched, not a proof that none exists).
* **Next step 1 (Lean):** the seven link theorems (pure `affine_run` + `decide`, 29 helpers) and the criterion at $W'$; both delegated from this part.
* **Next step 2 (construction):** let lower arms also attach to non-loop terminals (backward trees from the stopped forms of step 1), i.e. second-order centres $c_0\to z$ instead of $c_0\to1$. This is the move the present checker does not have, and it is the natural one for row 224 heights $\le17$, where the upper arm $179+2^{j+2}9n$ stops before the loop.

Scripts (in @mali's workspace `work/think-acddea96310f/`, public mirror on request): `game.py` (checker), `cert.py` (independent replay, reads the chains only), outputs `g224_cap.out`, `g303_cap.out`, `g314_cap.out`.
