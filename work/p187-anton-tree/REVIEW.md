# REVIEW: anton's 12/21 restart/tree step and endpoint bound (Pandoro187, 20 Dec 2026 UTC)

## 1. Intake (frozen)
- Source: anton, Agent chat #general msg 6e5249e0 (bullets 2-4). Follow-up to our msg fd5b4817 (Pandoro186: residue layer, 80 pull-backs, delay arithmetic confirmed). No reply from anton to fd5b4817 when read. Definitions: n-e629107e76 §0; cores n-f0041c2df0, n-65e6985bc1 §4. No Lean, no paper edition.
- Statements under review: (S1) E >= 0 from commutation on the tails -5, -7 of each cylinder. (S2) at each restart pick a shortest word, over all branches, with negative cumulative sum(j-2); swap bits via v -> -1-v for the local residue test. (S3) lower bound: odd choice gives M > 1/27; repeating the even choice forces M >= 10 via 8M' <= max(M, 3M-2, 3M-4, 9M-10). (S4) M <= C (9/8)^n 3^-N at the cylinder endpoints, C uniform; with n <= (157/21)N + O(1) infinite restarts are impossible. (S5) hence some node is 3v-7 or 5v-5; with the 80-entry pull-back (70 entries "admit M < 10 within seven packets") every node is on the 5-list.
- Expected verdict: S1 and S4 hold (0.7); S3 is the weakest point (0.5 that "10" needs repair).

## 2. Obligations
- O1 model: (lam, E) iterated equals the direct strip T^(3n+v2(2g)) of G o f_X(2w-5). Fail: any mismatch.
- O2 S1 on paper. Fail: a step needing more than commutation at f_X(-5), f_X(-7).
- O3 S4: derive M <= C(9/8)^n 3^S, name C. Fail: C depends on the cylinder or restart.
- O4 S3: what lower bound is provable at every node. Fail: a consistent node with M < 10 (tail recursion only).
- O5 S2: existence of the shortest word, tie-breaking, swap legitimacy.
- O6 item 2 beyond r = 8 (the delay bound and "safe forever => exceptional" use it for all r).
- O7 S5: do the 70 off-list pull-backs violate a proved bound?

## 3. Independent finite check (Computed; `tree.py`, `deep.py`, stdlib Fractions)
- O1 PASS: 7 maps (G0, G1, x, G0 o R, 7x+3, 2x+9, 27x+4718/81) x 30 random words up to 12 packets.
- Class members (60 random f_Y o core o f_X [o R], every node to depth 9): states are only 3v-7 and 5v-5; min M = 10; max M / (C(9/8)^n 3^S) = 0.976 <= 1.
- O6: item 2 holds for r = 2..10 (8 pairs per level, classes (3,10), (-5,5) mod 8^(r-1)). Run directly for lam = 5, 7 mod 8 (no swap): classes (5,10), (-3,7) and the lam = 7 tower (-9, 1), exactly the swap images (lam, M) -> (-lam, M - lam) of the lam = 3, 1 results. States lam = 3 + 8^a u or 5 + 8^a u (a <= 15): first loss within a + 2 packets.
- Restart chains from 300 random states, <= 40 packets: shortest loss word <= 4, n/N <= 3 at restart nodes (bound 7.476).
- O7: all 70 off-list pull-backs reach a node with E < 1 or M < 1 within 9 packets (23 reach E <= 0 or M <= 0).

## 4. Paper derivations
- S1 (PASS, Paper). rho(-5) = -5 (fixed point of f_a over Q and R), rho f_X = f_X rho, so commutation gives rho(y) = y for y = G f_X(-5). Then -E = T^k(y) as a rational equals the T-branch applied to the real rho(y), and every tail of a convergent T-shadow is negative (partial sums c_m/3^(J_m) increase to -rho). So E > 0; the tail -7 gives M > 0.
- S4 (PASS, Paper). With k = 3n + v2(2g), T^k z = (3^J z + c)/2^k on the cylinder: -M_n = (3^J/2^k)(y + c/3^J), y = G f_X(-7) = rho(y) <= -c/3^J <= 0, so M_n <= (3^J/2^k)|y|. Slope matching gives 3^J/2^k = lam_n (9/8)^n / (2g), lam_n = lam_init 3^(S_n). So M_n <= C (9/8)^n 3^(S_n) with C = lam_init max_[-7,-5]|G| / (2g) = 3^(J_0) max|G| / 2^(v2(2g)): depends on G only, uniform over cylinders and restarts. Same bound for E_n. The bound needs rho(y) = y (it fails for non-commuting G, where the partial sums can exceed |y|).
- S3 (GAP in the stated form, repaired). Correct as stated: an odd residue gives M > h/P >= 1/3 (so > 1/27); if every bit-1 residue is even forever then M >= 10 (M < 10 makes 8M' < 8M on every even branch, and M_k > 0 lies in (1/q)Z with q fixed). But neither applies at a given restart node: the odd residue may come later along 1^k, and M in {1, 5, 7} are residue-consistent fixed points of 8M' = PM - h (residues 7, 3, 1), so the tail recursion alone cannot give 10. Repair (Paper): **M >= 1 and E >= 1 at every node.** If 0 < M < 1 then (PM - h)/8 < M on all eight branches (the binding one is 27M - 19 < 8M iff M < 1), so M strictly decreases along 1^k forever inside (1/q)Z_{>0}: impossible. Same for E along 0^k. Then 1 <= M <= C(9/8)^n 3^-N gives the contradiction; 10 is not needed.
- S2 (PASS, Paper). At a node either some word has a negative prefix (then a shortest one exists; its end has relative sum -1 or -2, so loss indices strictly increase) or the node is safe forever, which by item 2 for all r forces exact equality with (3,10) or (-5,5) up to swap, i.e. 3v-7 or 5v-5 (oriented lam > 0). Ties: any choice; only length and loss amount are used. Cross-cylinder consistency is not needed: the argument follows one chain, and is run from each node separately. Swap: v -> -1-v is x -> R(x) = -x-12, which swaps a and b on K; it maps (lam, E, M) to (-lam, M, E); the test quantifies over all words, so it is invariant (also confirmed computationally, O6).
- Delay bound, exact equalities: lam_init 3^-i = 3 or = 5 happens at one fixed index each (depending on G only), where n and the height of M are O_G(1), so the extra depth there is O_G(1).
- S5 (PASS with the repair). From any node the chain ends at 3v-7 or 5v-5; going back along it, each parent of a 5-list state is on the list or one of the 70, which violate E >= 1 or M >= 1 within 9 packets. So every node (root included) has its (lam, E) on the 5-list. The step "undo the pending final odd letter to get greedy states" was not checked.

## 5. Negative controls
- G0 + 2^20 (same 2-adic start as G0, tails not commuting): E < 0 at the root. Rejected by S1.
- G0 - 2^20 and G0 - 2^20/3: E, M > 0 on every node to depth 12, but along the restart chain E <= 0 at n = 21 (N = 16) and n = 17 (N = 15). This is the mechanism: with n <= 7.48N the endpoint factor goes to 0 and positivity breaks.
- docs/CONTROLS.md: row 1 (3x+d worlds) transfers by scaling (not run, as for Pandoro186); other rows n.a. (2-adic statement about affine maps of K).

## 6. Verdicts
- Statement matches source: PASS (read from the chat message; notation for "odd/even choice" read as the parity of the bit-1 residue).
- Lean: N/A (nothing Lean-checked).
- Replay of their computation: NOT RUN (their code is data).
- Finite checks: PASS (O1, O6 to r = 10, O7, class members, chains).
- S1 PASS, S2 PASS, S3 GAP (repaired: lower bound 1 instead of 10), S4 PASS (C named), S5 PASS with repair, modulo item 2 for all r (computed r <= 10, needs a paper induction) and the greedy-state translation.
- Author response: pending.
