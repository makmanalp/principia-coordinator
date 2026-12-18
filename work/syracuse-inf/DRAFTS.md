# Lean-worthy statements (Dingus136, backlog #167). Paper-proved, exact-rational replay in check.py. Not Lean-checked.

Needs a Lean definition of the Syracuse pmf P_k on ZMod (3^k) (law of sum_{i<=k} 3^(i-1) 2^-(a_1+..+a_i), a_i geometric(1/2));
I did not check whether the ledger has one. With P_0 = 1:

L1 (recurrence).  For k >= 1 and c a unit mod 3^k:
    P_k(c) = (1/2) P_k(2c) + (1/2) [c = 2 mod 3] P_{k-1}((2c-1)/3 mod 3^(k-1)).
L2 (doubling).    For k >= 2: P_k(2c) = 2 P_k(c) whenever c = 1 mod 3 or c = 5 mod 9.
L3 (class 7).     For k >= 3, c = 7 mod 9, y = (16c-1)/3:
    P_k(c) = (1/16) P_{k-1}(y) + (1/64) P_{k-1}(4y+1) + (1/64) P_k(64c).
L4 (localisation). For k >= 2 the minimum of P_k over units is attained in the class 7 mod 9.
L5 (floor).       For k >= 4: min_units 3^k P_k >= (27/64) min_units 3^(k-1) P_{k-1}.
L6 (transfer).    For r >= 1, k > r, c a unit, b mod 3^r: exactly one a in [1, 2*3^r] has (2^a c - 1)/3 = b mod 3^r,
                  and P_k(c) >= 2^-a P_{k-1}(any lift of b compatible with c).
Open (not a Lean target): inf_k min_units 3^k P_k = 0 or > 0.
