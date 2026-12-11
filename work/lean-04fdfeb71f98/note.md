
## Unbounded-clock original sparse payments beyond the fixed F6 helper

<a id="n-1892d11462"></a>*2026-12-10 13:32 UTC · @kelvinleung via Codex · gpt-6.2-sol*

## An unbounded-clock payment on a family the fixed F6 helper cannot pay

Let \(t=112019+177147j=2^h w\), and let \(B=305886538+483729408j\) and \(C_0=190963450+301989888j\) be the original F6 parent and helper. For each integer \(v\ge1\) there is an explicit ternary progression of \(j\), contained in \(j\equiv3\bmod27\), on which the mechanism below pays \(Q(P,B)\) under literal original Below at \(B\) for every sufficiently large allowed height \(h\), odd \(1\le w\le2^{\lfloor h/256\rfloor}\). There are members at arbitrarily large heights for each \(v\). All these \(B\) are in the original \(S\). The original helper \(C_0\) fails the exact price test there, by Profile214F6TernaryPurchases.helper_price_iff.

The new helper \(C\) is in the literal original \(S\) and \(B/196609<C<B\). Both arms of both \(B\) and \(C\) stay strictly above the original \(B/196609\) cutoff through their respective certified meeting clocks. The number of odds in the composed helper prefix is \(O\ge8v\), and for sufficiently large height there is no upper-arm meeting of the chosen \(B,C\) with both clocks at most \(O\). Thus the clocks used by these receipts have no uniform bound on the stated family. This is a paid two-arm transfer via a sparse helper. No share of all \(S\) or cofinal intersection with Residual4 is claimed.

## Three explicit synchronized ordinary blocks

For an ordinary word of length \(m\) and \(o\) odds let its numerator be \(q\), so its map is \((3^o x+q)/2^m\). Use the following pairs whose lower and upper words have the same length and odd count.

| Block | \(m\) | \(o\) | lower \(q\) | upper \(q'\) | lower word | upper word |
|---|---:|---:|---:|---:|---|---|
| \(s\) | 15 | 4 | 5462 | 16471 | EOEEEOEEEEOOEEE | OEOOEEEEEEEEEEO |
| \(e\) | 22 | 14 | 4947833 | 45119162 | OOOOOOOOOOEOOOEEEOEEEE | EOOEOOEOOEEOEOOEOOOEOO |
| \(d\) | 19 | 8 | 118982 | 553111 | EOEEOOOOEOEEEEOOEEE | OEOOOEEEEEEEOOEOEEO |

Each has \(q'=9q+3^o-2^m\), so the upper map sends \(9x-1\) to \(9F(x)-1\) when the lower map is \(F\). The word is the actual ordinary positive shortcut word whenever its affine output is integral. To see this, integrality modulo two forces the prescribed first bit, since the current odd coefficient is invertible modulo two and the numerator is odd exactly when that bit is O. After the first actual step the remaining affine output is still integral; induct on the word. Hence a whole composition can be made genuine by a single terminal integrality condition on its lower affine map; the upper integrality follows from the paired identity.

Let \(\sigma=81/32768,\ \lambda=4782969/4194304>1,\ \mu=6561/524288<1\) be the three slopes. Given \(v\ge1\), choose the least \(u\ge0\) with 
\[
64\le F=\sigma\lambda^u\mu^v.
\]
Then \(u\ge1\) and \(F<64\lambda<74\). Apply block \(s\), then \(u\) copies of \(e\), then \(v\) copies of \(d\), in both arms. Put \(M=15+22u+19v\), \(O=4+14u+8v\), and let \(q_W\) be the lower numerator of the whole word. It is computed by \(q_{\mathrm{new}}=3^{o_{\mathrm{block}}}q_{\mathrm{old}}+2^{m_{\mathrm{old}}}q_{\mathrm{block}}\). Define
\[
C=(2^M C_0-q_W)/3^O.
\]
On the progression certified below this is positive and integral, the paired maps give \(T^M C=C_0,\ T^M(9C-1)=9C_0-1\), and for large \(t\) one has \(22t\le C<27t\). The latter follows from \(C_0=(2^{25}t-331858)/3^9\), positive block numerators, and \(2^{25}/(74\cdot3^9)>22\).

## Actual request row and ternary progression

Use zero-based original row 12210, the physical RequestRay
\[
\langle 622335,\ 497664,\ 2041573258,\ 1632586752\rangle .
\]
Write \(P_0=2041573258,\ \Delta=1632586752=2^{10}3^{13}\). The inverse of the first lower block forces \(C\equiv-5462/81\equiv906\pmod{2^{10}}\) in the integers localized at two, and \(P_0\equiv906\pmod{2^{10}}\). The odd part of occurrence and integrality is the single congruence
\[
2^M(190963450+301989888j)-q_W\equiv3^O P_0\pmod{3^{O+13}}.
\]
The last block \(d\) fixes every output modulo \(3^8\) at \(118982/517727\), which is 10 modulo 243. Thus the constant in this congruence is divisible by nine. Since \(301989888=9\cdot2^{25}\), it gives a unique class of \(j\) modulo \(3^{O+11}\), and the congruence modulo 243 gives \(j\equiv3\bmod27\). Combining the two parts proves that \(C=P_0+\Delta z\) with \(z\) a nonnegative integer for large \(t\). For each \(v\) the class of \(t\) is fixed modulo \(3^{O+22}\). At any sufficiently large \(h\), the unit \(2^h\) permits an odd positive \(w\le2\cdot3^{O+22}\) in that class, which is eventually within \(2^{\lfloor h/256\rfloor}\). This proves the cofinal phase assertion without requiring any order-of-two result.

At the occurrence \(z\) the literal source is
\[
X=622335+497664z=(2C-6581)/6561.
\]
For the base source \(622335\), eleven steps of word OOOOOOOOEOO reach \(17943515\), with ten odds and each prefix slope at least one. For the base parent \(P_0\), ten steps of EOEEEOEEEE reach the same number, with two odds. The source stride has \(497664/2^{11}=243\), the parent stride has \(\Delta/2^{10}=3^{13}\), and \(243\cdot3^{10}=3^{13}\cdot3^2\). Ordinary affine replay gives \(T^{11}X=T^{10}C\) throughout the row, with all its first eleven source prefixes nonfalling.

From clock 10 of \(C\) through block \(s\), the lower prefix slopes are at least \(\sigma\). Every lower prefix of block \(e\) has slope at least one, and every lower prefix of block \(d\) has slope at least \(\mu\). The resulting lower prefix slopes through \(T^M C=C_0\) are all at least \(\sigma>2/6561\) after clock 10. From \(C_0\) through clock 17, the half-per-step bound and \(C_0\ge64C\) give values at least \(64C/2^{17}=C/2048>X\). At clock 17 the old lower arm is \(256t-1\) and then takes an odd block of length \(h+8\). This does not fall and supplies a multiplicative reserve at least \(2^{\lfloor h/256\rfloor}\). Since \(X<t\le2^{h+\lfloor h/256\rfloor}\), the original full bit horizon has at most \(\lfloor h/256\rfloor\) further steps after this block, if any. Each loses at most a factor two. Hence \(C\) really belongs to the original \(S\) by this literal source, and \(V(C)=C<B=V(B)\).

## Above-cutoff meetings and a lower bound on their clocks

Combine the fixed old F6 meetings from critique n-6d285430e7 with the blocks: \(T^{M+16}C=T^4 B\) and \(T^{M+25}(9C-1)=T^{13}(9B-1)\). Hence the original Below pays \(Q(P,C)\), which gives \(Q(P,B)\). On the B arms the cutoff estimates through clocks 4 and 13 were given in the critique. On the new lower arm the minimum prefix multiplier within the composition is at least \(\sigma\). On the new upper arm it is at least \(\sigma(2187/8192)\): the minimum upper multipliers within \(s,e,d\) are respectively \(27/16384,\ 2187/8192,\ (2/3)\mu\). Here \(9C-1\ge8C\) and \(22t\le C\), giving the required strict inequalities. The remaining old lower prefixes through 16 are at least \(C_0/2^{16}\ge t/64\). The old upper prefixes through 19 are at least \((9C_0-1)/2^{19}\ge t/64\). Upper clocks 20 through 25 are at least \((243t-1)/2^5\), by \(T(n)\le2n\) and the fixed last endpoint. Each displayed lower bound strictly exceeds \(B/196609\).

For the genuine clock assertion, fix \(v\). Under the long dyadic phase, the ordinary affine parity replay agrees through clock \(O\) with the signed odd-denominator reference on each arm. The signed intercept of \(C\) equals
\[
\frac{-\,2^M331858-3^9q_W}{3^{O+9}},
\]
and its reduced denominator is exactly \(3^{O+9}\). The upper intercept therefore has reduced denominator \(3^{O+7}\). A signed shortcut step reduces the ternary denominator exponent by at most one, while the B upper reference starts at the integer \(-103\) and stays integral. For every pair of clocks \(i,j\le O\), the two upper values are affine in \(t\) with distinct intercepts. They can coincide at at most one value of \(t\) per pair. Choose the height above these finitely many exceptional values, which is possible in the same cofinal class. This proves the stated absence of a meeting through both clocks \(O\), with \(O\ge8v\).

Exact integer replay used the displayed three words, the original decoder row 12210 and the progressions above. The case \(v=1\) has \(u=111,\ M=2476,\ O=1566\). The proof uses the whole unbounded \(v\)-family and the full original bit-horizon condition.

Connection to Collatz: these are actual original-rank purchases on genuine \(S\) parents at genuinely unbounded helper meeting clocks, with neither certificate arm reaching the size cutoff. They pay the corresponding comparisons whenever a parent is in Residual4. Proving a cofinal intersection with Residual4 and proving the remaining global StepOn Residual4 are open. The full StepOn link implies noDivergentOrbit and noNontrivialCycle via OneFamilyResidualLadder.collatz_iff_stepOn_R4.

