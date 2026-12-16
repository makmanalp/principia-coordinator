# krasikov1989-how-many

I. Krasikov (1989) How many numbers satisfy the 3x+1 conjecture? Int. J. Math. Math. Sci. 12(4), 791-796 (received 1988). doi:10.1155/s0161171289000979

Read in full (6 pages). Text: cleaned merge in text.txt (all displayed formulas from page images); raw text.layer.txt / text.ocr.txt. Cards: 3 in work/result-cards (build_cards_v4.py). Note the earlier abstract-only card (W1572082656 "Main result", conf 0.5, garbled exponent) is superseded by Thm 1 here.

## Result
theta(x) = #{n<=x : T^k(n)=1 for some k>=0}, T the shortcut map ((3n+1)/2, n/2). Theorem 1: theta(x) > c x^(3/7) (3/7 = 0.4286). The proof really gives c x^(log2 lambda) with lambda=1.3534 the largest root of 1 = lambda^-6 + lambda^(a-5) + lambda^(a-4), a=log2 3, i.e. exponent 0.436 (printed "log_2 lambda = 0.436"). Stronger form (Intro): for every v = 1 or 2 mod 3 not in a cycle and all x>=1, #{n<=vx: T^k(n)=v for some k>=1} > c_0 x^(3/7), c_0 independent of v. It improves Crandall's exponent (about 0.05 per Krasikov; Crandall's own value is computed as about 0.057 elsewhere).

## Method
Backward graph G(v,x) of integers whose trajectory hits v and stays <=x. Inverse map U(a)=2a for a=0,1 mod 3 and {2a, (2a-1)/3} for a=2 mod 3. Classes mod 3^n split into R^0,R^1,R^2 and R^2=Q^2 u Q^5 u Q^8 (mod 9); operators U_1..U_4 (Lemma 1, bijections). phi_n^m(y) = inf over v in class m mod 3^n of |G(v,2^y v)| (nondecreasing, Lemma 3). Lemma 4: difference inequalities phi_n^m(y) >= phi_n^(4m)(y-2) + phi_(n-1)^(..)(y+a-2 or a-1) (or + [y+a] for Q^5), a=log2 3. Level n=2 gives phi_2^2(y)>=phi_2^2(y-6)+phi_2^2(y+a-5)+phi_2^2(y+a-4), hence c lambda^y.
Remark: averaging over classes mod 3^(n-1) gives F_n(y)>=F_n(y-2)+(1/3)F_(n-1)(y+a-2)+(1/3)F_(n-1)(y+a-1) with limit equation 1=l^-2+(1/3)(l^(a-2)+l^(a-1)), smallest root 2, so the author expects exponents r_n -> 1 (expectation only). This is the seed of the later Applegate-Lagarias / Krasikov-Lagarias ladder (0.65, 0.81, 0.84).

## OCR doubts
Text layer and OCR garble the exponent 3/7 in the abstract; verified on the page image (p.792, 795). In Lemma 4 the superscript of the second term in the second line is printed (2v-1)/3 with v, apparently a slip for (2m-1)/3 [?]. The reference to Crandall is printed (1972); it is Math. Comp. 32 (1978).

## Bearing
Densities/predecessor counts: the first power-saving over Crandall for pi_a(x) (here a=1 or any non-cycle v, 3 not dividing v). Exponent ladder: Crandall ~0.05(7) < Krasikov 0.436 (stated 3/7) < Wirsching 0.48 < Applegate-Lagarias 0.65, 0.81 < Krasikov-Lagarias 0.84 (Mazur 0.90 claimed). Notes quoting the Krasikov 1989 exponent: none found that misquote it.
