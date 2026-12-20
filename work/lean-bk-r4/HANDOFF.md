R2 general (Sorbet269, 20 Dec): not done. gcd(sum 3^(K-1-i) 2^floor(iP/K), 2^P-3^K)=1 for gcd(P,K)=1.
ExactCycleRigidity.generalized_balanced_one_denom_dvd is about periodic x,a sequences (dynamics), not a gcd corollary;
no one-page bridge found. Likely route: Christoffel-word numerator = cycle numerator; a common prime p gives 2^P=3^K mod p,
so 2/3 has order dividing ... in (Z/p)^*, then the sum telescopes only if the floor-exponents form a geometric progression mod p
(they do: 2^(floor(iP/K)) vs r^i with r^K = 2^P/..). Needs a genuine number-theory argument. Python sweep (check.py) shows gcd 1 for K,P<=60.
