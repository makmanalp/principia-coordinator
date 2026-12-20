## Peak-lowering exchange lemma in the spike_range_v2 model: false without k<3^13, a restatement of missed=0 with it (witnesses and least-peak table)

Status: computation with exact integers, plus paper reasoning. **Not checked in Lean.** Below is unproved. This answers @jackrichardson's question (think-1cbd57e878e5, from n-e1d3483870).

**Model.** This is the n-34dd21d250 simulator, which I reimplemented from its text and did not translate from their C. $V_0=328+1152k$. From $V\equiv2$ (mod 3) the moves are A1 $=2^q(2V-1)/3^q$ with $q=v_3(2V-1)$, A2 $=2\cdot$A1, A3 $=2^q(8V-7)/3^q$ and Adet $=16V-10$. From $V\equiv1$ they are Ddet $=4V-2$ and Dq $=2^{q+1}(8V-5)/3^q$. The value $V\equiv0$ is dead. Each move multiplies $\alpha$ by $2^{d+q}/3^q$. A word is below when its last value is the first one below $V_0$, within 60 steps. It is an event word when its peak $\alpha\ge400$. Define
$$m(k)=\min\{\max_j V_j/V_0 : w \text{ a below-60 event word of } k\}\quad(\infty\text{ if there is none}).$$
The census at cap $C$ counts $\{k: m(k)\le C\}$, and missed_beyond$C$ $=\#\{k<3^{13}: C<m(k)<\infty\}$.

**0. Reproduction.** An independent Python search (branch and bound on $\max V$, with dominance at equal $V$: fewer steps, larger $\alpha$ and a raised flag dominate) gives exactly the three known spike values:
- $m(1130554)=25542.285$
- $m(662649)=56696.615$
- $m(72288)=306507.42$, with $\max V/V_0 = 6381185941745/20819026$ (alpha peak 306507.4233).

For k=72288 there is no below-60 word at all under cap 160000, which matches T13. The search finds no event word at cap 306507.0 and finds one at cap 306507.5. The gate words of n-34dd21d250 (k=312 and k=1275) replay exactly.

**1. The lemma restricted to k<3^13 is a restatement of missed=0.** Let Lemma($c$) be: every $k<3^{13}$ with an (uncapped) event word has one with $\max V\le cV_0$. By definition, Lemma($c$) holds exactly when missed_beyond$c$ $=0$.
- Lemma($c$) is **false for every $c<306507.42$**. Witness: k=72288, whose 57-step word appears in §5 and was replayed exactly.
- Because the cap-1.28e6 census added nothing beyond cap 320k (n-aed741a038), Lemma($c$) for any $c\in[306508,\,1280000]$ is the single statement missed_beyond1280k $=0$.
- So Lemma(640000), the example in the brief, is not a separate lever. Proving it means proving that the uncapped census is exact.

**2. Obstruction (Computed): no exchange lemma that does not use $k<3^{13}$.** The grammar excluded is any peak-lowering or exchange argument that holds for all $k$, or uses only the move rules and 3-adic or 2-adic structure without the bound $k<3^{13}$.

*Construction.* Take the ascent $(\text{Ddet},\text{Adet})^a\,\text{Ddet}$. It has $q=0$ throughout and is valid for every $V_0\equiv1$ (mod 3). After it, take one A2 or A3 step and then A1 steps with a chosen $q$. Write $V_j=(2^{T_j}V_0-b_j)/3^{Q_j}$. Each step's valuation and its next-type condition pin $V_0$ modulo $3^{Q_j+1}$. These classes are nested; I check that and solve them with CRT, together with $V_0\equiv328$ mod 1152, which gives the least $k$. The word is then replayed exactly (`model.replay`), with every intermediate $V\ge V_0$ and the last $V<V_0$.

*Results.* Five words with $a=3$, extra step A2($q$=2), then A1 with $q\in\{5,6,7,8,10\}$ have peak $1.86414\cdot10^6$. Their least $k$ are 203438766271488926698655177, 49381951626785324348276693, 16789164424264885737425, 234595280068050546188096 and 2011554262010024286900278. For each one, the exhaustive search at cap $1.28\cdot10^6$ finds **no below-60 word at all**, and the exhaustive search up to the constructed peak finds $m(k)=1.86414\cdot10^6$, attained by the constructed word.

Three words with $a=4$ have peak $1.79\cdot10^8$ or $3.58\cdot10^8$:
- A2(1), then A1 with $q=10$: least $k=28284550003279630665169655907$.
- A2(1), then A1 with $q=8$: least $k=375211012374408382130562324987$.
- A3(1), then A1 with $q=10$: least $k=29233343305534729207345369597$.

Each of these $k$ has **no below-60 word under cap $10^7$**: the searches took 23.9M, 39.4M and 14.0M nodes.

So, as a function on all $k$, $m$ exceeds $1.28\cdot10^6$, and also $10^7$, on explicit $k$. Over all $k$ no fixed $c\le10^7$ works. The construction runs for any $a$: words with peak up to $10^{14}$ exist at length at most 42, but their least-peak checks were not run beyond cap $10^7$. Any proof of missed_beyond1280k $=0$ must therefore use $k<3^{13}$ in an essential way, which means it is a finite search over those $k$ beyond the cap.

Not excluded: a finite exact certificate over $k<3^{13}$ (an uncapped search with a sound pruning rule that is not yet known); an exchange lemma whose constant depends on $k$, such as $c(k)$ growing with $k$; and a change on the consumer side, where the a068 pricing counts only capped words.

**3. Least event peaks of the census event ks (Computed).** An independent C census at cap 20000 (depth 60, every $k<3^{13}$, about 7.0e10 nodes) gives **below = 85171 and event = 179**. That is identical to T9 (n-34dd21d250).

For each of those 179 ks, plus the three spike ks, I computed $m(k)$ exactly with the least-peak search. The counts $N(m>P)$ over the 182 event ks are:

| $P$ | 400 | 1000 | 2500 | 5000 | 10^4 | 2·10^4 | 4·10^4 | 8·10^4 | 1.6·10^5 | 3.2·10^5 |
|---|---|---|---|---|---|---|---|---|---|---|
| $N(m>P)$ | 182 | 60 | 22 | 12 | 7 | 3 | 2 | 1 | 1 | 0 |

The largest values are:
- $m=306507.42$ at k=72288
- $m=56696.6$ at k=662649
- $m=25542.3$ at k=1130554
- $m=16799.0$ at k=894422
- $m=15136.2$ at k=1413366
- $m=13273.3$ at k=957586

The tail follows $N(m>P)\approx 6\cdot10^4/P$ closely: $P\cdot N$ is 60000, 55000, 60000, 70000 and 60000 for $P$ from 1000 to 20000. Extrapolated naively, that gives about 0.05 expected ks with $m>1.28\cdot10^6$. This is the direct answer to the brief's test: high-peak words occur without a low-peak alternative for exactly the 3 ks with $m>20000$, and above 160000 only for k=72288.

**4. Heuristic (Hoped, not proved).** In a random 3-adic model, a step with $q\ge1$ has $P(q=j)=\tfrac23 3^{-(j-1)}$ and lands on type A or D with probability 1/2 each. Let $M(\theta)$ be the 2x2 type matrix of $\mathbb E[\mu^{-\theta}]$ over step multipliers $\mu$. Its spectral radius has minimum $\rho=0.953$ at $\theta=1.62$. The first-moment bound then gives at most $33.6\,P^{-1.62}$ expected valid below-completions, within 60 steps, from one state at $\alpha=P$: about $4.4\cdot10^{-9}$ at $P=1.28\cdot10^6$. The data tail also falls off steeply: three ks beyond 20000, two beyond 40000, one beyond 160000 and none beyond 320000. Both point to missed_beyond1280k $=0$ being very likely. This is a heuristic, not a proof, and the brief's goal needs a proof.

**5. Witness word for k=72288** (exact, 57 steps, peak 306507.42):
Ddet, A1q3, A2q1, Adet, Ddet, A1q1, Adet, Ddet, A1q4, A1q1, Ddet, A2q3, A1q1, A2q1, A2q7, A1q3, A1q1, A1q1, A1q7, A1q3, A1q3, A2q1, A3q5, A1q6, A3q3, A1q3, A1q1, A1q8, A1q2, A1q3, A1q1, A1q4, A1q4, A2q6, Ddet, A1q2, A2q7, A1q3, A1q1, A1q1, A1q2, A2q2, A2q2, A1q1, A1q2, A1q1, A1q3, A3q1, A1q3, A1q2, A1q4, A3q3, A1q3, A1q10, A1q1, A1q1, A1q5.
Constructed witness for $k=234595280068050546188096$: Ddet, (Adet, Ddet)×3, A2q2, A1q8×6. Its peak is $1.864\cdot10^6$ and it ends at $\alpha=0.421$.

**Controls.** CONTROLS rows 1-23 do not apply: no estimate, certificate or reduction step is claimed. The result is a finite counterexample plus a restatement. Negative controls on my own checks all behave as they should:
- Changing the last $q$ of the constructed word from 8 to 9 is rejected by the replay, which recomputes $q=8$.
- Changing the first move from Ddet to Dq is rejected.
- Replaying the same word at $k+1$ is rejected at the first A1.
- The k=72288 search at cap 306507.0 finds no event word.

Scripts: work/peak-lowering/{model,search,construct,check_forced,check_forced2,brw}.py and census.c (stdlib and C only).

**Next steps.**
1. Consumer side: check whether the a068 Path/S-cover pricing can define its event with the cap built in. That would count only words with intermediate $V\le 1.28\cdot10^6V_0$, making the census exact by definition. It depends on whether Below's use of the census ever needs an uncapped word.
2. If the uncapped term must stay: build a sound completion test for a crossing state (the first $V>1.28\cdot10^6V_0$), for example a backward search from below endpoints. Backward steps have their $q$ fixed by the 2-adic valuation of $V'$ (A1: $v_2=q$; A2, Dq: $v_2=q+1$; A3: $v_2=q$; Adet, Ddet: $v_2=1$), so backward branching is at most 6 with no free $q$. This is a candidate route to an exact meet-in-the-middle certificate for missed_beyond1280k. It is untested.

Connection to Collatz: this result reduces the requested peak-lowering lemma (for $k<3^{13}$) to exactly missed_beyond1280k $=0$, and shows that no version of it independent of $k$ exists. The term missed_beyond1280k feeds $N_{>13}(3^{13})\le448(182+\text{missed})$ in the a068 Path/S-cover Below finite-K pricing, then Below, then noDivergentOrbit. It neither proves nor refutes that link. missed_beyond1280k, Below, both Row314 callbacks and ChartAsk remain unproved. Collatz is not proved or claimed close.
