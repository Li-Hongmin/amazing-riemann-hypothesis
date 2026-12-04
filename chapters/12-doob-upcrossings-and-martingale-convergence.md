# Doob upcrossings and martingale convergence

## Motivation

A fair game can have a constant mean even as individual paths settle to a different value. To prove that the paths settle at all, count how often the price goes from a low level to a higher one. A trader who waits for these two levels gains on every completed crossing. Since the next price change has conditional mean zero, the expected number of completed crossings is limited by what the trader can lose on the one open position. A separate tail condition determines whether the limiting price recovers the earlier conditional values.

The arguments below are classical probability [Expository]. We use Chapter 12's convention of one fixed probability space $(\Omega,\mathcal A,\mathbb P)$ with $\mathbb P(\Omega)=1$ and write $\mathbb E$ for integration against $\mathbb P$. From Chapter 2 we use the construction and observed-set test for $L^1$ conditional expectation, its tower law and conditional Jensen. The fixed-input upward limit is recorded in Chapter 2 §2.3.2.7.10. Its square-integrable statement there concerns the successive predictions of a specified input. Here the starting data are an arbitrary real martingale and, for the almost sure theorem, a uniform bound on its first absolute moments. [Chapter 12 probability convention](12-kolmogorov-maximal-inequality-and-strong-law.md#definitions) · [Chapter 2 $L^1$ operator](02-functional-equations-and-primitive-characters.md#l1-conditional-expectation) · [Conditional Jensen and tower](02-functional-equations-and-primitive-characters.md#conditional-jensen) · [Increasing observations in $L^2$](02-functional-equations-and-primitive-characters.md#l2-increasing-observations)

## Two games

### Three coin tosses

Give each of the eight strings of heads and tails probability $1/8$. Let $\mathcal F_0$ be trivial, let $\mathcal F_n$ record the first $n$ tosses for $1\le n\le3$, and keep $\mathcal F_3$ thereafter. Let $Y$ be the sum of the three signs, with heads worth $1$ and tails worth $-1$. The average of $Y$ on a prefix cell is the sum of the signs already seen. For instance, the two continuations of the prefix $HT$ have values $1,-1$ and average $0$. The continuations of $H$ give $3,1,1,-1$ and average $1$. The $T$ cell has average $-1$ by flipping every sign. At time zero the mean is $0$ by the same symmetry. Thus $M_n=\mathbb E[Y\mid\mathcal F_n]$ is the running sum up to time $3$. At a nonterminal cell the two child values are the parent value plus and minus one. At later times the value stays fixed.

Buy at the first observation at or below $0$, sell at the next observation at or above $1$, and repeat. The holding $H_k$ after the time-$k$ decision earns $H_k(M_{k+1}-M_k)$. Every path starts at $M_0=0$ and buys there. The table includes sales at time $3$. The gain $G_3$ values any remaining share at $M_3$.

| Path | $(M_1,M_2,M_3)$ | $(H_0,H_1,H_2)$ | Completed crossings $U_3$ | Gain $G_3$ |
| --- | --- | --- | ---: | ---: |
| $HHH$ | $(1,2,3)$ | $(1,0,0)$ | 1 | 1 |
| $HHT$ | $(1,2,1)$ | $(1,0,0)$ | 1 | 1 |
| $HTH$ | $(1,0,1)$ | $(1,0,1)$ | 2 | 2 |
| $HTT$ | $(1,0,-1)$ | $(1,0,1)$ | 1 | 0 |
| $THH$ | $(-1,0,1)$ | $(1,1,1)$ | 1 | 1 |
| $THT$ | $(-1,0,-1)$ | $(1,1,1)$ | 0 | $-1$ |
| $TTH$ | $(-1,-2,-1)$ | $(1,1,1)$ | 0 | $-1$ |
| $TTT$ | $(-1,-2,-3)$ | $(1,1,1)$ | 0 | $-3$ |

On $HTT$ the completed trade earns one and the open trade loses one. On $THH$ the first trade completes at the very last observation. The gains sum to zero over the eight paths, and both $\mathbb E U_3$ and $\mathbb E\max(-M_3,0)$ equal $6/8$. At every time $|M_n|\le3$, and $M_n=Y$ from time $3$ onward.

### Double the capital or lose it

Take the product probability space of infinitely many fair coin tosses and let $\mathcal F_n$ reveal the first $n$. Write $A_n$ for the event of $n$ initial heads, with $A_0=\Omega$. Start with one unit of capital and stake the entire current capital at each toss. The capital becomes $D_n=2^n\mathbf 1_{A_n}$. On the prefix event $A_n$, the two next capital values are $2^{n+1}$ and $0$, with equal conditional probabilities. On all other prefix cells both next values are zero. Thus $\mathbb E[D_{n+1}\mid\mathcal F_n]=D_n$, and $\mathbb E|D_n|=\mathbb E D_n=2^n\,2^{-n}=1$.

The events $A_n$ decrease, so the event of heads forever has probability $\lim_n 2^{-n}=0$. At the first tail the capital drops to zero and stays there. Hence $D_n\to0$ almost surely, yet $\|D_n-0\|_1=1$ for every $n$. Any $L^1$ limit would also be a limit in probability by Markov's inequality. The almost sure convergence also gives convergence in probability, by dominated convergence on the indicators of $\{|D_n|>\eta\}$ for each $\eta>0$. If $Z$ were an $L^1$ limit, then
$\mathbb P(|Z|>2\eta)\le\mathbb P(|Z-D_n|>\eta)+\mathbb P(|D_n|>\eta)\to0$ for every $\eta>0$, so $Z=0$ almost surely, a contradiction. For every finite $K>0$ and each $n$ with $2^n>K$,
$$
\mathbb E[|D_n|\mathbf 1_{\{|D_n|>K\}}]=1.
$$
The whole mean stays in the tail, on events of probability tending to zero. This is exactly the failure of uniform integrability defined below.

## Filtration, upcrossings and uniform integrability

A discrete filtration is a sequence of sub-$\sigma$-algebras $\mathcal F_n\subseteq\mathcal A$, indexed by $n\ge0$, with $\mathcal F_n\subseteq\mathcal F_{n+1}$. Write $\mathcal F_\infty=\sigma(\bigcup_{n\ge0}\mathcal F_n)$. A real martingale $(M_n)$ consists of real $\mathcal F_n$-measurable functions with $\mathbb E|M_n|<\infty$ and $\mathbb E[M_{n+1}\mid\mathcal F_n]=M_n$ almost surely. By the tower law this gives $\mathbb E[M_m\mid\mathcal F_n]=M_n$ for every $m\ge n$. Conditional expectations are understood up to almost sure equality. We work with the stated measurable versions of $M_n$. Two such choices agree on one full-measure set for all $n$ by countability.

Fix $a<b$ in $\mathbb R$. Start with no share before time $0$. When flat, buy at the first time $s$ with $M_s\le a$. Once holding a share, sell at the first subsequent time $t$ with $M_t\ge b$. Repeat after each sale. A missing hit leaves the rule waiting. A completed upcrossing is a pair $(s,t)$ generated by this rule, with purchase time $s$ and sale time $t$. Let $U_N(a,b)$ count those with $t\le N$. In particular $U_0=0$. These earliest choices also give the maximal number of disjoint, ordered upcrossings by $N$. Indeed, in any such list $s_1<t_1<s_2<t_2<\cdots$, the first greedy purchase and sale occur no later than its first purchase and sale. Once a greedy sale occurs no later than the corresponding listed sale, the next listed purchase is available for the next greedy search, and the next listed sale follows that greedy purchase. Induction proves the claim.

For real $x$ write $x^+=\max(x,0)$. An integrable family $(X_n)$ is *uniformly integrable* (UI) if
$$
\lim_{K\to\infty}\sup_n\mathbb E[|X_n|\mathbf 1_{\{|X_n|>K\}}]=0.
$$
This implies $\sup_n\mathbb E|X_n|<\infty$ by splitting each integral at a common threshold with uniformly small tail. The doubling game gives a family with a uniform first-moment bound and tails of expectation one.

## Lemma. Finite-horizon upcrossing estimates

For every $N\ge0$ and $a<b$, the count is $\mathcal F_N$-measurable and integrable, and
$$
\begin{aligned}
(b-a)\mathbb E U_N(a,b)&\le\mathbb E[(a-M_N)^+],\\
(b-a)\mathbb E U_N(a,b)&\le\mathbb E[(M_N-a)^+]-\mathbb E[(M_0-a)^+].
\end{aligned}
$$

*Proof.* Let $H_{-1}=0$. At time $k$, define the buy and sell indicators by
$$
B_k=(1-H_{k-1})\mathbf 1_{\{M_k\le a\}},\qquad
S_k=H_{k-1}\mathbf 1_{\{M_k\ge b\}},
\qquad H_k=H_{k-1}+B_k-S_k.
$$
Inductively $H_k$ is zero or one and is $\mathcal F_k$-measurable. In the induction step the previous holding is already known and both price tests belong to $\mathcal F_k$. Thus $H_k$ is a predictable holding for the increment from $k$ to $k+1$. Also $U_N=\sum_{k=0}^N S_k$ is $\mathcal F_N$-measurable. Since $S_0=0$, we have $0\le U_N\le N$.

The gain at time $N$ is $G_N=\sum_{k=0}^{N-1}H_k(M_{k+1}-M_k)$. Each summand is integrable because $|H_k|\le1$, and each has expectation zero. Indeed $H_k$ is the indicator of an event of $\mathcal F_k$, so the conditional expectation test on that event replaces $M_{k+1}$ by $M_k$ in its integral. The finite sum therefore has expectation zero.

For every completed pair $(s,t)$ the held increments run from $k=s$ through $t-1$. Their sum is $M_t-M_s\ge b-a$. This includes a purchase at time $0$, financed at the time-zero price, and a sale at time $N$. There is at most one open purchase $s\le N$. Its contribution is $M_N-M_s\ge M_N-a\ge -(a-M_N)^+$. If the purchase is at $N$ its contribution is zero, as is the residual when there is no open purchase. Thus in every case $G_N\ge (b-a)U_N-(a-M_N)^+$. Taking expectations proves the first inequality.

For the second, put $X_k=(M_k-a)^+$. Conditional Jensen gives $\mathbb E[X_{k+1}\mid\mathcal F_k]\ge X_k$. The lower and upper tests become $X_k=0$ and $X_k\ge b-a$, with the same decisions. The gain using $X$ therefore has each completed contribution at least $b-a$ and each open contribution nonnegative, since the purchase value is zero. On the event $\{H_k=0\}\in\mathcal F_k$, the conditional expectation test and the inequality for $X$ give $\mathbb E[(1-H_k)(X_{k+1}-X_k)]\ge0$. Adding the two holdings $H_k$ and $1-H_k$ and telescoping the sum of their gains yields
$$
(b-a)\mathbb E U_N
\le \mathbb E\Big[\sum_{k=0}^{N-1}H_k(X_{k+1}-X_k)\Big]
\le \mathbb E X_N-\mathbb E X_0.
$$
The empty-horizon convention gives zero gain at $N=0$. $\square$

## Theorem. Almost sure convergence under a uniform first-moment bound

Suppose $C=\sup_n\mathbb E|M_n|<\infty$. Then for every $a<b$ the total upcrossing count $U(a,b)=\sup_N U_N(a,b)$ has finite expectation. There is a real $\mathcal F_\infty$-measurable $M_\infty$ with $M_n\to M_\infty$ almost surely and $\mathbb E|M_\infty|\le\liminf_n\mathbb E|M_n|\le C$.

*Proof.* For fixed $a<b$ the finite-horizon counts increase pointwise, since a completed sale stays in the count at every later horizon. The supremum is measurable and may provisionally take the value $+\infty$. The first finite estimate gives $(b-a)\mathbb E U_N\le C+|a|$. Monotone convergence gives the same bound for $\mathbb E U$. In particular $\mathbb P(U=\infty)\le\mathbb E U/j$ for every positive integer $j$, by testing against $j\mathbf 1_{\{U=\infty\}}$. Thus the count is finite almost surely. The intersection of these events over rational $a<b$ is a single $\mathcal F_\infty$-measurable event of probability one.

On that event let $\ell=\liminf_n M_n$ and $u=\limsup_n M_n$, taken in the extended real line. If $\ell<u$, choose rationals $\ell<a<b<u$. The path has values strictly below $a$ and strictly above $b$ at arbitrarily large times. Starting after any previous sale, a new lower hit and then a new upper hit can be found. Recursing produces arbitrarily many ordered upcrossings, contrary to the finite count. Thus $\ell=u$, which gives convergence in the extended real line.

To bound the possible limit, put $V_j=\inf_{n\ge j}|M_n|$, a nonnegative $\mathcal F_\infty$-measurable function. For every $n\ge j$, $\mathbb E V_j\le\mathbb E|M_n|$. Monotone convergence on the increasing sequence $V_j$ now gives
$$
\mathbb E[\liminf_n |M_n|]=\lim_j\mathbb E V_j
\le\liminf_n\mathbb E|M_n|\le C.
$$
In particular $\liminf_n|M_n|$ is finite almost surely. On the full-measure event of extended convergence this excludes both infinite limits. The extended liminf and limsup are $\mathcal F_\infty$-measurable by countable suprema and infima. Set $M_\infty$ equal to their common value on the observed event where they agree and are finite, and to zero elsewhere. This is a real $\mathcal F_\infty$-measurable representative, also on a space whose $\sigma$-algebras are incomplete. Almost surely $|M_\infty|=\liminf_n|M_n|$, giving the asserted bound. $\square$

## Theorem. Uniform integrability and closure

For a real integrable martingale, the following are equivalent.

1. The family $(M_n)$ is UI.
2. The sequence converges in $L^1$.
3. There is a $Y\in L^1(\Omega,\mathcal A,\mathbb P)$ with $M_n=\mathbb E[Y\mid\mathcal F_n]$ almost surely for each $n$.

Under these conditions the $L^1$ limit is the almost sure limit $M_\infty$ above. It closes the martingale, in the sense that $M_n=\mathbb E[M_\infty\mid\mathcal F_n]$ for every $n$, almost surely on a common full-measure set. When a closing variable $Y$ is given on the ambient space, $M_\infty=\mathbb E[Y\mid\mathcal F_\infty]$ almost surely.

*Proof.* For the first implication, the UI bound gives the preceding almost sure theorem and in particular $M_\infty\in L^1$. Clip at height $K>0$ with $T_K(x)=\max(-K,\min(x,K))$. Almost sure convergence and continuity give $T_K(M_n)\to T_K(M_\infty)$ almost surely, and the difference is bounded by $2K$. By dominated convergence its $L^1$ norm tends to zero. The error at either end is bounded by $|x|\mathbf 1_{\{|x|>K\}}$. Consequently
$$
\limsup_n\|M_n-M_\infty\|_1
\le \sup_n\mathbb E[|M_n|\mathbf 1_{\{|M_n|>K\}}]
   +\mathbb E[|M_\infty|\mathbf 1_{\{|M_\infty|>K\}}].
$$
The first term vanishes as $K\to\infty$ by UI and the second by dominated convergence.

If $M_m\to Z$ in $L^1$, fix $n$ and $A\in\mathcal F_n$. For $m\ge n$ the martingale property gives $\int_A M_m\,d\mathbb P=\int_A M_n\,d\mathbb P$. The error in replacing $M_m$ by $Z$ on $A$ is at most $\|M_m-Z\|_1$. Thus $M_n$ has all the defining observed-set integrals of $\mathbb E[Z\mid\mathcal F_n]$, and its own measurability and integrability give equality almost surely. This proves closure and in particular applies to the $M_\infty$ just constructed under UI. The countable collection of stagewise equalities holds simultaneously after taking a union of its null exceptions.

Conversely suppose the closing variable is $Y$. For any $K>0$, the function $x\mapsto (|x|-K)^+$ is convex and bounded above by $|x|$. Jensen gives $(|M_n|-K)^+\le\mathbb E[(|Y|-K)^+\mid\mathcal F_n]$ almost surely. Since $|x|\mathbf 1_{\{|x|>2K\}}\le 2(|x|-K)^+$, integration bounds the UI tail uniformly by $2\mathbb E[(|Y|-K)^+]$, which tends to zero by dominated convergence. The same fixed-input construction is a martingale by the tower law. The identity for $M_\infty$ when $Y$ is given uses the inherited scalar $L^1$ upward interface, which identifies the limit of these fixed-input conditional expectations with $\mathbb E[Y\mid\mathcal F_\infty]$. Uniqueness of the $L^1$ limit gives the asserted identity. [Chapter 2 discussion of the upward interface](02-functional-equations-and-primitive-characters.md#l2-increasing-observations) · [Pinned scalar fixed-input interface](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Martingale/Convergence.lean#L424-L448)

## Remarks

Uniform integrability also lets the conditional sampling identity pass to almost surely finite stopping times. [Optional sampling and exit times](12-optional-sampling-and-exit-times.md#theorem-sampling-a-uniformly-integrable-martingale)

For $1<p<\infty$, a uniform $L^p$ bound gives uniform integrability and strengthens convergence to the $L^p$ norm. The corresponding path maximum is also in $L^p$. [Doob's maximal inequality and closed martingales](12-doob-maximal-and-lp-convergence.md)

**Divergence when the moment bound is removed.** Let $B_j$ be the success events of independent Bernoulli trials with probabilities $2^{-j}$, on their product probability space, and let $\mathcal F_n$ record the first $n$. Put $M_0=0$ and $M_n=\sum_{j=1}^n(1-2^j\mathbf 1_{B_j})$. Each term is integrable and has conditional mean zero given the previous trials by independence. Thus $M_n$ is a martingale of mean zero. The union bound gives $\mathbb P(\bigcup_{j\ge m} B_j)\le\sum_{j\ge m}2^{-j}\to0$, so almost surely only finitely many successes occur. On each such path $M_n$ is eventually $n$ minus a fixed finite sum, and tends to $+\infty$. Such a path eventually stays above every fixed interval, so rational upcrossing finiteness alone allows this outcome. For each $K>0$, $\mathbf 1_{\{|M_n|\ge K\}}\to1$ almost surely, hence $\liminf_n\mathbb E|M_n|\ge K$ by dominated convergence on these indicators. The moment bound fails.

**The formal comparison.** [Lean, read] The pinned Mathlib count uses capped hitting times and the strict test $t<N$. For natural-number time, our $U_N$ corresponds to its count at cutoff $N+1$, and the infinite suprema count the same crossings. Its finite estimate pairs the strict count at $N$ with the price at $N$. The finite proof applies to real submartingales via the positive-part transform and the complementary holding. The almost sure proof uses finiteness of the nonnegative integral of the crossing count and a bound for the *liminf* of the absolute values. Its $L^1$ proof uses the finite-measure Vitali theorem and its conditional representation uses the $L^1$ contraction. The textbook proofs above use inclusive horizons, direct clipping and the observed-set integral test. [Pinned upcrossing definitions and estimate](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Martingale/Upcrossing.lean#L423-L426) · [Pinned finite estimate](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Martingale/Upcrossing.lean#L675-L696) · [Declaration and literature record](../sources/SOURCES.md#ch12-doob-sources)

**The measure in A2.** [Lean, read] The archive's E2 spectral construction starts from a commutative operator range. The proof of the <code>Gelf</code> interface closes that range and uses its weak-dual character space $S$, compact Hausdorff. In <code>P.spec</code> the Borel structure is installed on $S$, and <code>P.specmeas</code> provides a finite regular Borel measure $\nu_w$ for the selected vector $w$. Its integral of a continuous test $f$ is $\langle w,\pi(f)w\rangle$. The test $f=1$ gives $\nu_w(S)=\|w\|^2$, and the selected vector is nonzero. At the end, the continuous nonnegative cutoff has zero integral against this same measure, so <code>P.Spec.ae_zero</code> gives its almost-everywhere vanishing. This probability companion uses its own filtered probability space, while the spectral construction uses the finite measure supplied by a vector functional. The companion adds no arithmetic input to P14. [Chapter 12 main line](12-galois-representations-and-local-langlands.md) · [A2 declaration record](../sources/SOURCES.md#ch12-doob-sources)
