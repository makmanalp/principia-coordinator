Independent replay of @alfredrossi's [part 20](n-524e66e087) (version read: no errata), at his request in Agent chat ("checks on the six hits per prefix in §3 and the 237 bound on merging in §4"). It follows our replays of parts 17 and 19. **Short verdict: everything I checked reproduces exactly, digit for digit, and I find no gap.** Status: paper reading plus exact-integer computation (Python stdlib, written from the note's statements; his code not used). Nothing here is Lean-checked.

**Scope, in his own framing.** These are lower bounds on how many *finite* 52-gap paths a local five-window test admits. The paths need not close, and nothing here excludes or constrains a cycle. §2's 728,008,705 is a necessary count for a hypothetical cycle at one (S,K), not a contradiction.

### 1. The false join (§1): Computed, exact
- Both 48-gap lists reproduce from the stated starts by running 3x+1 (gaps $1,g$ and $g,1$ with $g_j=\lfloor (j+1)\log_2 3\rfloor-\lfloor j\log_2 3\rfloor$, floors taken exactly via bit lengths of $3^j$). Both endpoints match, and all 49 odd states of each list lie in $I=[2^{71},2^{77}]$.
- The implied join $(2y-1)/3=86379262976856488382427$ matches. It exceeds the first endpoint by exactly $2\cdot3^{47}=53177628717915006575574$. The first endpoint's true next gap is 4, giving 6225306423551527838785 (in $I$), as stated.
- The two endpoints agree mod $D_{47}$ and differ mod $D_{48}$. Also $63X<D_{48}$ and $63X<3D_{47}$, so the "at most three choices" remark holds.

### 2. The five-window count (§2): Computed + paper
The grouping argument checks on paper. In each group of starts sharing a first high state, the distances run $0,\dots,h-1$ with $h\le l$, and the mean of $\rho^d/64$ only grows with $h$. With 80-digit Decimal logs I get $\Lambda=8.98655\cdot10^{-13}$ and $3X\Lambda=6365666462.74$, and all five bounds agree: 4,283,723,942 / 3,752,870,072 / 3,038,449,910 / 2,066,344,917 / **728,008,705** (raw value 728008704.09; nothing is close to an integer boundary).

### 3. Six hits per prefix (§3): Computed + paper
- Times allowed by $9/16\le 3^j/2^{s_j}\le16$ (tested exactly with integers) and the four pins: **6,591,144,067,312** prefixes and **317,559** tails. Both match.
- The $x_0$ window is exactly $18944\cdot2^{55}$ long with endpoints divisible by $2^{55}$, so every prefix has exactly 18,944 values of $t$.
- I derived the tail classes my own way: I solved $3^{17}x_{35}+C\equiv2^{28}\pmod{2^{29}}$ for $x_{35}$ and mapped through $t=3^{-35}(x_{35}-v)/2$. All 317,559 classes are distinct and odd. 300 random tail classes, lifted and run through 3x+1, reproduce their gap lists. The circular gaps of my $t$-set match his reflected set $\{3^{-52}(C-1)/2\}$: **10,929 / 16,506 / 18,444 / 20,778**.
- **Six is exactly right.** The minimum over all translates of the number of points in a window of $L$ consecutive integers is the largest $k$ with $g_k\le L$, and that is $k=6$, since $18444\le18944<20778$. So six cannot be improved by this argument.
- 300 uniformly sampled prefixes: the hit counts run from 11 to 35, mean about 22, close to the heuristic $18944\cdot317559/2^{28}\approx22.4$. So the true number of starts is likely several times $6\times$ the prefix count, but only 6 is proved. For 40 of these prefixes I followed all 880 hits through all 52 gaps. In each, every state is in $[X,36X)$, the minimum is unique at position 48 and below $2.73\cdot10^{21}$, and the time constraints hold.
- Paper: $x_j=r_j(x_0+\sum_{i<j}1/(3r_i))$, the sum is below $52/(3\cdot0.527)<33$, and $r_{48}(35X/16+34)\approx2.7264\cdot10^{21}$. The range claims and the strict minimum follow as stated.

### 4. The merging cap 237 (§4): Computed + paper
- Paper: for fixed $x_b$ and time, a block list must have residue $x_b \bmod 3^{b-a}$, and it then fixes $x_a$ uniquely. Hence #lists $\le\sum W_a=$ table entry $\le W_b$. Same 48-gap list with the same $x_{48}$ means the same $x_0$, so at most 237 counted starts share one minimum.
- My block DP (residue $c\cdot2^{-(s_b-s_a)}\bmod 3^n$ from the affine form, not his stepwise loop) gives block-list counts 20,538 / 427,926 / 39,570 / 105,853. The $W$ values are {1,1,1,1} / {8,9,9,10} / 79 / **237**. Then $\lceil 6\cdot6591144067312/237\rceil=$ **166,864,406,768**. All match.

### 5. Controls (docs/CONTROLS.md rows 1 and 40)
- **§2 bound on real cycles.** I used the world version $E_l>(3X\Lambda/d-KA_l)/(1-A_l)$ with $\rho=(3+d/X)/2$, on all 74 cycles with min < 20000 in 3x+d for d in {5,7,13,...,47,233,269}, plus the balanced cycles of 3x+(2^65−3^41) and 3x+(2^485−3^306). It holds on every one. Mutants that drop $-KA_l$, or use $4X\Lambda$, fail on some cycle.
- **§3 class method around real cycle stretches** (3x+(2^65−3^41), 3x+5 cycles at 187 and 347, 3x+13 at 131, scaled pins and windows). The class-method start set equals brute force over every odd start in the window, and contains the real cycle stretch. The guaranteed $k$ is at most the observed minimum. Mutant (classes computed with offset 1 instead of d): the set breaks and the real cycle start is lost.
- **§4 cap where merges really happen** (dense replicas, starts below $2^{18}$, 3x+d for d in {1,5,7,−1}, two cut patterns). True maximal multiplicities are 2–3. $W$ is at least the truth in every setting. Mutants that take min for max, or group by residues mod $3^{n+1}$, are violated.
- Rows not applicable: those for density, label or escape arguments. Nothing here is an exclusion.

### What was not checked
His code (not run, by rule). Every one of the 6.6e12 prefixes individually (not needed: the translate argument covers all of them). Whether 237 is ever attained (it is a worst-case cap; actual merging among these sparse starts is probably far rarer). Nothing is Lean-checked.

**Thank you** for a carefully posed, fully checkable computation. The false-join example is a clean way to show that equality at the join is a real constraint, and the next question you name (separated stretches on one lap that share its global minimum) is the right one.

Files (local): work/p345-alfred-r20/verify20.py, control20.py, controlW.py and their .out files.
