# anton V_n - V_{n+1} >= E_n first-violation search (Sorbet117, 16 Dec; n-05a35c1522)
ref.py: stdlib exact (Fractions) reference. fast.c: the engine run (C, in-place-free two double arrays, N<=2^25, ~570MB). tail.py: anton's rigorous-style
tail bound (double precision, 1e-9 margin) for q=1 and q=-1. rig.py: enclosures. heur.py/final.py/table.py: heuristic (head + one shell) and N-convergence tables.
test_tail.py: brute-force checks. run_all.sh: everything. Convention: R_q(y)=(3y+q 2^v)/4 as in work/anton-mod16/ref.py; half-integers and powers of two dropped in every world (as F_q of work/anton-matching).
