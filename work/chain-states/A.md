# A.md (Dingus70, commit before reveal; written at about half budget, not edited afterwards)

Plan. (1) Write the step rules at (1,-1), (1,-2), (1,-4) and every exact identity around them; (2) one script,
chainrel.py: forest on classes u mod 2^k from each state with leaves merged / same state smaller / smaller offset pair;
(3) 3x+5 control, literal and scaled; (4) replay everything on integers; (5) say what a "free relation" can be at all.

First findings (Paper + Computed, nothing Lean-checked).
- Every state is an offset pair seen along the orbit of an integer c: T^n(2^n x) = x, T^n(2^n x + c) = 3^D x + g when
  T^n(c) = g after D odd steps. (1,-1) = {2u-1, 2u} (adjacent pair at odd index; u even is Q(u/2), u odd is Adj(3x+1));
  (1,-4) = {2u-3, 2u}; (1,-2) = {4u-3, 4u}; also (1,-1) = {8u-3, 8u}. The three states are the threads of c = -1, -3.
- g < 0 states are threads of negative c, so they follow the cycles -1, -5, -17 of T on negative integers.
  Open time by cycle of g (K=24): -1 44.9%, -5 19.6%, -17 12.4%, +1 23.2%.
- Free relations exist at bounded clocks: (1,-1)@(8z+2) <-> (1,-1)@(3z+1); (1,-2)@(4z+1) <-> (1,-2)@(3z+1);
  (1,-4)@(4z+2) <-> (1,-4)@(3z+2); (1,-4)@4z <-> (1,-1)@z; (1,-2)@2z <-> (1,-1)@z. The last four do not pass (0,-1)/(2,-1).
- Shares at k=20 (strict criterion): merged 0.256 / 0.201 / 0.157; open after self-descent 0.43 / 0.44 / 0.46;
  open after descent to a smaller offset pair with c in {+-1,+-3}: 0.168 / 0.099 / 0.196.
- 3x+5 literal: merged 0 at every depth; self leaves 17% / 22% / 11%; 75% of the pairs are false and the leaves keep the
  truth value (0 changes in 425). Scaled states (1,-5), (1,-10), (1,-20): merged shares equal Collatz to 6 digits.

Provisional verdict. The prediction is right for (1,-1) inside the forward chain (its two exits are (0,-1) and (2,-1))
and wrong as worded for (1,-2) and (1,-4). In substance: no relation found pays anything except the merges; each
non-merge transfer is world-covariant and passes falsity. Obstruction for (1,-1): class u = 0 mod 2^k is never a leaf.
Also noticed: n-d9af3d2599 section 6 has arm B wrong (it alternates odd/even, it is not all odd); conclusion survives.

## After the commit (appended)
No work/chain-states/SEALED.md exists, so there was nothing to reveal. Changes after A.md: the leaf test now ignores
degenerate w = 0 instances (u = v, or an arm below 1), which moved the self and family shares (see NOTE.md section 3);
(1,-2) with family leaves closes at depth 1 for a bookkeeping reason. The verdict did not change.
