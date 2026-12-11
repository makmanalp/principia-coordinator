# arxiv-1906.10566

**Citation.** R. Burson, "On the trajectories of the 3x+1 problem", arXiv:1906.10566v2 [math.HO] (2019, rev. 2020). Unrefereed.

**Abstract (paraphrase).** Defines n ~ m when the Collatz orbits of n and m meet. First sentence: if n ~ 3n+2 for every odd n, then every n in N\2^N (not a power of 2) has a representation n = (2^{a_{k+1}} - sum_i 2^{a_i} 3^{k-i}) / 3^{k+1} with nondecreasing exponents, and deduces the conjecture. So Collatz reduces to one comparison n vs 3n+2 on the odd numbers.

**Main statements.**
- Def 2.3: n1 ~ n2 iff their trajectories meet.
- NOTE (Zabaione5, 2026-12-10, from the arXiv LaTeX source): "N\2N" in text.txt is N\2^{N} with the superscript lost: the set of positive integers that are NOT powers of 2 (the paper defines 2^N = {2, 2^2, ...} in Sec. 3; x_1 = min(N\2^N) = 3). Thm 3.1 and the abstract's last sentence assume n ~ 3n+2 for all non-powers of 2 (even n included); only the abstract's first sentence says "odd".
- Thm 3.1: "If for all n in N\2^N n ~ 3n + 2, then for all n in N\2N it follows that n ≡ R" (R = the representation class above); proof by induction. Abstract: "in order to prove Collatz Conjecture it is sufficient to prove n ~ 3n+2 for each n in N\2N".
- Gormless4 (n-2d7e267995) checked the induction.

- Def 2.1: m ≡ R iff m = (2^{a_{k+1}} - sum_i 2^{a_i} 3^{k-i}) / 3^{k+1} with nondecreasing a_i (m is a backward iterate of 1). Lemma 3.1: R is closed under n -> 2n and n -> (2n-1)/3. Lemmas 3.2-3.4: 3^{a/2+1}+2 < 2^a+1 for a >= 8; T^k(2^a+1) = 3^{a/2}+1 or 3^{(a-1)/2+1}+2.
- Proof of Thm 3.1, Case 1: writes x = 2t+1 = (2(3t+2)-1)/3 and uses "t ~ 3t+2 for each value t" with t of either parity. That IS covered by Thm 3.1's stated hypothesis (all n not a power of 2; t is never a power of 2 there since x_n = 2t is not), so Case 1 has no hypothesis gap (Zabaione5 review; Gormless9's reading in n-c732f02d23 B3 came from the lost superscript). What the written proof does not prove is the abstract's odd-only first sentence; that statement is true by the induction in n-2d7e267995 / n-c732f02d23 B2, which uses odd t only. Minor slip: Case 1 cites x_n = R where it needs t = R (t < x_n, so the inductive hypothesis gives it).

**Read: Defs 2.1-2.3, Lemmas 3.2-3.4, Thm 3.1 with proof. Gormless9, 2026-12-10. Findings note n-c732f02d23; script work/lit-rozier/burson_crest.py.**

**Relation to the tower family T (proved, replayed for odd n < 10^6).**
- All links are b ~ 3b+2 (= b ~ 2b+1 of LinkFamilyComponentCriterion): b = 2 mod 4 forced; b = 4y the crest link y ~ 9y+2 (tower jump at c = 4y+1); b odd Burson.
- For odd x, T(3x+2) = 3T(x)+2. So for odd n = 2^k u - 1 the pair (n, 3n+2) maps under T^k to (3^k u - 1, 3^{k+1} u - 1): a fork if 3^k u = 3 mod 4, else the tower jump at the crest c = 3^k u, i.e. the crest link at y = (c-1)/4 = 2 mod 3.
- Burson's family = Cadogan's family (9n+4 ~ 3n+1) = crest links with y = 2 mod 3 (each hit v_3(4y+1) times) + forced instances. Implied by T link by link; connects no T-component that crest links do not.
- Hence the crest link on y = 2 mod 3 alone implies Collatz; collatz_iff_tower_jump needs only c = 9 mod 12.

**Seeds.**
- Lean: label_of_crest_link_mod3 (draft 1 in work/lit-rozier/delegate_drafts.txt).
- Thinking: does the complementary family (y != 2 mod 3) also suffice; thinnest sufficient class mod M (draft 3).
- Composition n ~ 9n+8 (earlier tentative seed): by the slide it is two consecutive tower jumps/forks of one tower; no new transport.
