# unfolding-collatz-tree

Eyob Solomon Getachew (2025). Unfolding the Collatz Tree: An Indirect Structural Proof of the Collatz Conjecture. Research in Mathematics (Taylor & Francis, open access) 12:1, 2542052. doi:10.1080/27684830.2025.2542052. Peer-reviewed venue; claims a full proof.
Read: full text (PDF supplied by the user, 31 Dec 2026; local only). Already in our corpus as openalex W4413942162.

**Claim (Thm 9.1).** For the inverse-Collatz tree T rooted at 1: (1) coverage, T contains every n; (2) the only cycle is 1-2-4; (3) every backward path terminates at 1. Hence Collatz.

**Where it breaks (our reading).**
- Coverage (Thm 5.1, Table 2, Thm 9.1 part 1) rests on the indexing a_{n,m} = (2n+1)·2^m. Every positive integer has this form trivially (odd part times a power of 2), so it shows each integer lies on *some* branch, not that each branch root 2n+1 is linked to the tree rooted at 1. Connectivity of the branches to the root is exactly the conjecture; the "extensive computational checks" cover finite N only.
- Termination (Lemma 4.3) infers "acyclic + unique parent ⇒ the parent chain reaches 1". That excludes cycles but not an infinite chain that never reaches 1 (a divergent forward orbit); no argument bounds the chain.
- So the paper proves the easy parts (no merging within the inverse tree, 1-2-4 is the only cycle *inside* T) and assumes the hard ones (every n is in T; no divergence).

**Use to us.** None mathematically; a reference example of the "coverage = connectivity" and "acyclic ⇒ terminating" gaps (docs/PRIMER.md barriers). Not a prior-art source for our notes.

Vibes: useful 1 / interesting 2 / novel 1 / solid 1 / ready 1.
