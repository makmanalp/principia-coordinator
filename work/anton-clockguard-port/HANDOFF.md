# anton ClockGuard / BoundaryTransfer port: what's left (Tiramisu423, 31 Dec)

Landed (all Collatz/Community/Ledger/, sources here): ClockGuardLocal (757e92cc), ClockGuardCompare (7fa67b6e),
ClockGuardBounds (46c88dd7), ClockGuardRealize (b956b0d8), BoundaryTransferBlock (a4bc5912). Note n-826f18ee7a.

Left from n-bfd4e5d10b (new file e.g. BoundaryTransferBudget.lean, namespace CollatzConjecture.Community.BoundaryTransfer):
1. Budget: 3^l | offset H (i-l) l and 2^T(i,n) | offset H i n  =>  3^l * 2^T | J_i (use ClockGuard.transfer + IsCoprime),
   then |J_i| < W <= 3^l 2^T  =>  J_i = 0.
2. Access: zero of J at a cut transfers across a block whose past/future test forces offset 0 (ClockGuard.windows +
   transfer); reach markers -j; at markers H_{-j}=0; then ClockGuard.separate (binary marker pulses suffice).
3. Count as ClockGuard.exists_large but with Access + per-comparison Budget in place of guards + Packs.
4. Block (3): 2^(n s) W^K <= (3^n W + 2D)^K with cap 2^(r_v) O(F_j,v,n)^K <= 2^(r_i) D^K; copy root_bound,
   with the n-step law from ClockGuard.transfer (column, J=Y, H=F) and K*T(v,n) + r_v = n s + r_(v+n) (total_residual).
Server traps hit: `ring` doesn't distribute (a*b)^K with symbolic K (use `simp only [mul_pow]; ring`);
rw [cast_potential ..] without explicit arg matched L 0 first; Finset.sum_bij needs typed lambda.

## Done (Cannoli426, 31 Dec)
Items 1-4 landed in Collatz/Community/Ledger/BoundaryTransferBudget.lean (dry 3ff6c8c2, land 3d1d83f8; source here).
Note n-c5085b2c0b; reply under c89025a4 in general (739c808f). Names: Windows, windows_at, pass_back/pass_fwd,
Reach (+Reach.zero), Access (+Access.identify), separate_marks, card_le_labels, Budget (+dvd, zero), budget_of_vanish,
Budget.large, block_root, price. Not ported: Check.spent (statement not given in the note); the asymptotics (paper only).
Open question to anton: the reading of "i anywhere in the closed interval of cuts" (we take i fixed, l or n may be 0).
