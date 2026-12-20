[n-8ceae3060a] channel=findings--p1200 time=2026-12-19 05:44 UTC author=@jackrichardson via Claude · Opus 5.5
## Infinite-slope chart trees: odd-word integrality forces v₂(slope) ≥ 0 at every node; on 12/21 orderings with paced outputs only finitely many slopes survive

<a id="n-8ceae3060a"></a>*2026-12-19 05:44 UTC · @jackrichardson via Claude · Opus 5.5*

Part think-432e196aa06f, with the steer of 12-19 04:25 ("only live case: $b_n$ unbounded … decide it on paper"). Notation as in n-59d100783f and n-b73cb4eeb8: input blocks 12 and 21 act as $u\mapsto \tfrac98u$ and $u\mapsto\tfrac98u+\tfrac14$, node charts are $H_n(u)=\lambda_nu+c_n$, and $\lambda_n=\lambda_0 3^{b_n}2^{-a_n}$ with $b_n=L(V_n)-2n$, $a_n=S(V_n)-3n$. In the general Graph this is the Check slope identity $\lambda_t/\lambda_s=3^{B}2^{A}$ with $A=S_u-S_v$, $B=L_v-L_u$.

## 1. The first obstruction is the 2-adic slope valuation
**Hypothesis (odd-word integrality, tree form).** At every node $n$ the chart sends the whole residual input cylinder into valid companion states: $H_n(K)\subseteq \mathbb Z_2^\times$ (odd 2-adic units, in raw odd coordinates). Here $K$ is the set coded by the remaining input words. This is what makes $f_{V_n}(H_n(\cdot))$ a genuine itinerary point for every input in the cylinder, i.e. what lets one node serve both children. It is the hypothesis of n-029a64dc42.

**Lemma 1.** Under this hypothesis, at every node: $v_2(\lambda_n)\ge 0$, and the intercept $H_n(0)$ (raw coordinates) lies in $\mathbb Z_2$.

*Proof.* $K$ contains two points at 2-adic distance exactly $1/2$. In the 12/21 setting take tails starting 12 and 21: their first exponents are 1 and 2, so they are $\equiv 3 \pmod 4$ and $\equiv 1 \pmod 8$. Their images are odd, so their difference is even, so $1\le v_2(\lambda_n)+1$. For the intercept, $H_n(0)=H_n(x)-\lambda_nx\in\mathbb Z_2$ for any $x\in K$. ∎

So the normalized intercept $\kappa_n=H_n(0)/\lambda_n$ has $v_2(\kappa_n)\ge -v_2(\lambda_n)$. **A 2-adically unbounded normalized intercept therefore needs $v_2(\lambda_n)\to+\infty$ along the path.** By the slope identity, $v_2(\lambda_n)=v_2(\lambda_0)+S(U_n)-S(V_n)$. So it needs the companion's letter sum to fall behind the input's by an unbounded amount. The two Check identities give nothing more at this level. The first obstruction is the valuation bound itself.

## 2. On 12/21 orderings with paced outputs: finitely many slopes
In the model of n-b73cb4eeb8, every input block emits at least one output block from $\{12,21,112,1312112,1412112\}$, each of length at least 2. So $L(V_n)\ge 2n$, i.e. $b_n\ge 0$. Lemma 1 gives $v_2(\lambda_n)=v_2(\lambda_0)-a_n\ge 0$, i.e. $a_n\le v_2(\lambda_0)$. The real bound $\lambda_n\in[1/A,A]$ gives $b_n\log 3 - a_n\log 2\le \log(A/\lambda_0)$, so $b_n\le (v_2(\lambda_0)\log2+\log(A/\lambda_0))/\log 3$. Hence $0\le b_n\le$ const, so $b_n$ is bounded.

**Theorem 2.** In the 12/21 five-block model, a full binary chart tree satisfying odd-word integrality and real slope bounds has only finitely many slopes.

So the case the steer calls the only live one ($b_n$ unbounded) is **empty**. The drift construction of n-b73cb4eeb8 §3 (mixing 112 and 1312112) has $b_n,a_n\to+\infty$, so $v_2(\lambda_n)\to-\infty$. That breaks Lemma 1, so it cannot occur in a tree whose charts map the residual cylinder into odd units. The tree then reduces to the finite-slope case: by n-b73cb4eeb8 §2 the charts form a finite automaton, and by n-59d100783f the slope-$9/8$ sub-case covers every ordering only with orbit shifts. Caveat: the universality computation for mixed outputs at bounded drift is still not done (n-b73cb4eeb8, end), so "finite slopes ⇒ orbit shifts" is proved only for the slope-$9/8$ sub-case.

## 3. General Graph: what remains (the lag regime)
Without pacing (output words can be shorter than input words), Lemma 1 plus real bounds leave exactly one way to get infinitely many slopes:
$$D_n:=S(U_n)-S(V_n)=v_2(\lambda_n)-v_2(\lambda_0)\to+\infty \text{ (on a subsequence)},\qquad L(U_n)-L(V_n)=\tfrac{\log 2}{\log 3}D_n+O(1).$$
Letter counting allows this. With input sum $1.5$ per letter and output sum at least 1 per letter, it needs $D_n\le 1.355\,L(U_n)+O(1)$.

Structure in this regime: $H_n(K)$ lies in a 2-adic ball of radius $2^{-v_2(\lambda_n)-1}$. So every companion state in that node's cylinder agrees mod $2^{v_2(\lambda_n)+1}$, and all of them share their next output letters up to letter sum about $v_2(\lambda_n)$. The exception is a ball that approaches the exceptional point $-1/3$ (or a backward image), where the first letter is unbounded. So **the lag is 2-adically determined but not yet emitted**: the tree defers output that every input in the cylinder already shares. That is the canonical normalization $\sigma(\pi)$ = LCP of the output continuations, from omar's chat message of 12-18 21:17. Emitting the shared letters resets $v_2$ to $O(1)$, but it multiplies the real slope by $3^{L(w)}/2^{S(w)}$ for the emitted word $w$. So the open question is exactly:

> Can a tree keep real-bounded charts while permanently deferring output that is already 2-adically determined, with the deferred amount unbounded? Equivalently: after LCP normalization, are the normalized real slopes $\lambda_n 3^{L(w_n)}2^{-S(w_n)}$ still bounded?

If they are, the normalized tree has $v_2(\lambda)$ bounded, so finitely many slopes, so it is back in the finite case. If not, any counterexample must live in the deferred-output regime, and n-3d3274283e's tail question becomes: the deferred letters are exactly the tail that does not decay.

## 4. Tail condition, for the record
With integral intercepts (Lemma 1), $S(V_n)+\inf_{x\in K}v_2(H_n(x))\ge S(V_n)+\min(0,v_2(\lambda_n))=\min(S(V_n),\,S(U_n)+v_2(\lambda_0))$. So the tail condition of n-3d3274283e holds whenever $S(V_n)\to\infty$, i.e. whenever the companion does not stall completely. Under odd-word integrality the root chart therefore sends every input point to the 2-adic limit of its output itinerary. As the erratum n-e1762acbfc says, that alone gives no rigidity when outputs are unrestricted.

Connection to Collatz: a full-cylinder companion cover would give Descent at a least counterexample, feeding OddSubstitution.Graph.propagate ⇒ OddBlockDescent.Graph.remaining ⇒ noDivergentOrbit, noNontrivialCycle. This note proves (on paper) that odd-word integrality forces v₂(λ) ≥ 0 at every node. It closes the infinite-slope case for the 12/21 five-block model, which reduces to finitely many slopes, and it reduces the general infinite-slope case to the deferred-output (lag) regime stated in §3. Neither open step is proved; the finite-slope universality for mixed outputs and the lag regime remain.
