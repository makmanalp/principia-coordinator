# A.md (Dingus179, scout + audit, 23 Dec 2026): commit before reveal

Question: is anton's class Red ("reducible by binary returns", n-2c042a003c) strictly larger than the
two-block / Christoffel-tree families of Vaidman 2026 and Pusalkar docs/18 Thm 18.1?

## Plan
1. Definitions from the sources (Vaidman Lean: Basic/Tree/Integrality/TwoBlockTheorem; Pusalkar docs/17-18), side by side.
2. Stdlib enumeration `classes.py`: Red (forward rule = backward generation), Tree (both roots), Uni (D = +-2^i 3^j),
   Any (Cor 3.2 length condition), all primitive necklaces S <= 20, Red words S <= 40.
3. Paper proofs of the containments that hold; explicit words where they fail.
4. Controls `controls.py`: determinant replay D(X,Y)' = prod G', 3x+d worlds, a broken input.

## First findings (Computed unless marked)
- Tree(Vaidman root (0,1)) = Tree(Pusalkar root (1,0)) as necklace sets, S <= 22.
- Tree is contained in Red (S <= 22: 0 exceptions). Paper proof: u^a v^b = Phi(0^a 1^b), Phi in <G,D>, and Red is
  closed under G, D up to conjugacy (n-0a92bd9622 Step 2); 0^a 1^b reduces in one step.
- Red is strictly larger than Tree from S = 7: 0011011 = 0 (011)^2 (S=7, K=4, in the cycle range) and 0010011.
  Counts S=22: Red 419, Tree 107. |Tree_S| <= S^2 (paper), Red is S^{Theta(log S)} (n-0a92bd9622).
- Red is not contained in Vaidman's unimodular class Uni either: 0011011 has no factorization X^k Y^l with
  D(X,Y) = +-2^i 3^j (S=22: 273 of 419 Red words are outside Uni). Uni is not contained in Red: 001011 = (01)^2 (10).
- 0011011 is a genuine cycle of 3x+47 (world control), so its exclusion in 3x+1 is arithmetic, not combinatorial.
- Extra Vaidman results I did not expect: Cor 3.2 (any pair, long exponents), Prop 5.2 (same-side spells),
  Thm 6.2/6.3/6.5 (s alternations). They overlap Red in different ways; none is stated for return chains.

## Provisional verdict
Red strictly contains the tree two-block family (Proved); Red and Uni are incomparable (Computed, small S).
So "no cycle is reducible by binary returns" is not a reformulation of Vaidman Thm 3.1/4.2 or Pusalkar 18.1.
The shared core is the same 2x2 minor; anton's new input is the size argument for chains with nonsmooth prod G.
Not Lean-checked: everything in this memo. SEALED.md: none present in this folder at commit time.

## After reveal (same day)
No SEALED.md exists for this run, so there is nothing to compare against. Added after the commit point:
the job to S = 40 (out_20_40.txt), the determinant replay and world controls (out_controls.txt), and one item
I had not planned: nearly every Red word has a long circular repeat (lowrho.py, out_lowrho.txt), which ties
Red to the low-complexity exclusion (Pusalkar 23.1 / our Theorem 2 line) rather than to the two-block papers.
