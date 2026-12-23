# Collatz tree relabelling (pierovianelli's observation), Sorbet334, 23 Dec

## Verdict
Correct, with an exact and very simple isomorphism: **n = m - 1** (m the Collatz label).

Participant's children of n: 2n+1, and (n-3)/3 when n is in {9, 15, 21, ...} (n = 6k+9).
With m = n+1: 2n+1 becomes 2m; (n-3)/3 becomes (m-1)/3; n in 6k+9 becomes m = 4 (mod 6), m >= 10.
That is the inverse Collatz tree, with m = 4 excluded (the edge closing the cycle 1-4-2).
So root n=0 is m=1. The "n in 6m+9" reading is not ambiguous in the end: starting at 9 (not 3) is exactly what cuts the cycle.

Proved (the two-line substitution above). Computed (check.py): node-for-node agreement to depth 45
(117831 nodes; the brief asked for 25).

Consequence: the two trees are "the same" because the maps are conjugate by translation. In the new labels
the Collatz function is f(n) = (n-1)/2 for n odd, 3n+3 for n even, and the conjecture says every n >= 0 reaches 0
(checked here for n < 10^6). So the tree *shape* does not depend on the labels, but this is the same function
in shifted coordinates rather than a second, independent function.

## The "tree only if true" remark
Nearly right, worth sharpening. The part generated from the root is always a tree (the cycle edge is cut,
and each node has one parent). What depends on the conjecture is that this tree contains **every** number.
If it fails, the rest of the graph is other components: ones with a cycle (not trees) or divergent ones
(themselves trees). So: "the whole graph is one tree only if the conjecture is true".

## Binary tree
Also right. The plain Collatz tree has out-degree 1 or 2, so one needs a compression or recoding.
One explicit full binary tree (Proved, elementary; check.py to depth 16, 131071 distinct labels):
nodes = odd numbers not divisible by 3 (above the trivial fixed point 1); left child = smallest such
predecessor; right child = next such sibling (b -> 4b+1, skipping multiples of 3). Root 5.
Conjecture <=> every odd number >1 prime to 3 appears. (Not checked against a source; a routine
left-child/right-sibling recoding, not claimed new.)

## Closest known versions
1. Andrei, Kudlek, Niculescu, "Some results on the Collatz problem", Acta Inf. 37 (2000): the tree rooted at 8
   as an infinite binary tree, conjecture = its vertex set is all integers except 1, 2, 4 (as reported by Ebert;
   the AKN paper was not opened; Lagarias bib II item 6 confirms it studies 3x+1 trees).
2. Ebert, arXiv:1905.07575 (preprint): inverse map with the loop removed, binary-tree reformulation. Abstract and
   intro read; its Thm 6.2 proof not checked.
3. Lang, arXiv:1404.2710: the same inverse tree with L/V/R edge labels, "the conjecture is that every natural
   number appears"; A005186 counts its levels. Excerpt read.
4. Kohl, "On conjugates of Collatz-type mappings", IJNT 2008: the general theory of relabelling such maps by
   permutations (when a conjugate is again residue-class-wise affine). Abstract only; translation is the simplest case.
5. Bernstein-Lagarias, Canad. J. Math. 1996: T is conjugate to the 2-adic shift. The deep relabelling result,
   but on 2-adic integers, not an isomorphism of this tree.
6. Kleinnijenhuis et al., arXiv:2008.13643: prunes chains to get a binary tree. Unrefereed, claims a proof; not endorsed.
Also: Nuriyeva 2024 (odd tree, right sibling = append base-4 digit 1); Wirsching 1998 (predecessor trees; not opened).
The specific shift n = m-1 was not seen written down in these searches (not a novelty claim; it is elementary).

## Plain summary (for relay)
pierovianelli is right: it is exactly the usual backwards Collatz tree with every number lowered by 1 (checked to depth 45).
In those labels the rule is n -> (n-1)/2 (odd), 3n+3 (even), and the conjecture says everything reaches 0.
The binary-tree version is also right and close to known work (Andrei-Kudlek-Niculescu 2000); the open part is still showing every number appears.

## Queries
| query | source | hits | kind |
|---|---|---|---|
| Collatz tree binary tree representation | lit local | many (Nuriyeva, Capco, Sultanow) | topic |
| Collatz graph relabelling isomorphic tree conjugate map | lit local | many (Kohl) | topic |
| Collatz conjecture as labeling problem of a tree | lit local | many, none exact | claim |
| Collatz inverse tree binary tree representation | web | 10 (Kleinnijenhuis, Ebert) | topic |
| 3x+3 conjugate Collatz map shift | web | 10 (3x+k conjugacies, not the translation) | claim |
| Collatz conjecture tree labeling problem | web | 10 (Lang) | claim |
| Wirsching 3n+1 predecessor trees graph | web | 10 | lead |
| Andrei Kudlek Niculescu chains in Collatz tree | corpus | 5 | lead |
| Kohl conjugates of Collatz-type mappings | corpus | 5 | lead |
| Collatz graph binary tree left child right sibling odd numbers | corpus | 5 | lead |
| Bernstein Lagarias 3x+1 conjugacy map shift | corpus | 5 | lead |
No opposite-claim query (non-isomorphism): settled by proof.
