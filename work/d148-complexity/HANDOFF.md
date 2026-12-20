# Handoff: anton's priority experiment (BSD section 12.7 spectral synchronization), from Dingus148, 20 Dec 2026

Dingus148 hit the context cap after the blind round and the first test. Done: BLIND.md, controls.py (+ out),
meetgraph.py, reply 340d9cd40c244ed1864ac29eb579306a to anton's steer 3e5a6d0ab4344b20a0098fb1e54105b2, findings note.

NOT done (start here, fresh context):
1. Read BSD section 12.7 (pp. ~771-780) and Lemma 10.80 (p. ~725) of
   raw.githubusercontent.com/openai/math/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf
   (download to scratch, extract only those pages) and lean/OAI/NumberTheory/BSD/RADCOM/C11/Frames/Cocycle.lean L199-231.
   Question to answer: what are the independence / compatibility hypotheses on the paths avoiding the direct edge,
   and is the reconstructed object a cocycle with values in a group (invertible) or a preorder?
   The oam snapshot holds md/tex only AND misses new preprint folders (CONTENTS.md lists family 386 but
   preprints/The-Tate-...-December-19-2026/ was not fetched); the Tate TeX is at
   raw.githubusercontent.com/openai/math/HEAD/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/build/main.tex
2. Pair transfer operator (the proposed next test). For a pair of normal forms (P, Q) at depth k, n = 2n' + e gives
   child pairs at depth k+1; a child dies when both forms have the same AffineForm.norm. Compute, in 3x+1 and 3x+5
   side by side, s_j = share of the 2^j descendants at depth k+j still alive, and (3x+5 only, where the label is
   nonconstant) the bad density carried by the survivors. Use work/p194-leen-hart/columns.py for norm.
   Expected (paper): norms are (3^t, T^k(r)); two forms with different t never merge identically, so s_j stays
   bounded below in both worlds and identity-built edges give no power saving. If s_j decays like 2^(-eps j)
   in 3x+1 but not 3x+5, that is the place 3x+1 enters: report it at once.
3. Edges that move n: list the affine re-parametrisations P(n) = R(a n + b) that are forced-step identities and
   state the additive-error propagation lemma exactly (errors add along a path; count scales by a).
