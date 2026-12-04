# Reverse martingales and Lévy’s downward theorem

## Motivation

A conditional expectation is a prediction at the resolution of a given observation. Imagine that a record is repeatedly coarsened. At each stage the same quantity is averaged over larger cells. An event survives every coarsening exactly when it belongs to the intersection of the observation $\sigma$-algebras. Does averaging at successively coarser resolutions converge to averaging with respect to that intersection?

We use the observed-set test and conditional Jensen from Chapter 2 and the finite upcrossing estimate from the earlier Chapter 12 companion. The finite estimate will always end at the same, finest observation. The limit requires a separate argument to recover the information shared by every stage. [Conditional expectation](02-functional-equations-and-primitive-characters.md#l1-conditional-expectation) · [Finite upcrossing estimate](12-doob-upcrossings-and-martingale-convergence.md#lemma-finite-horizon-upcrossing-estimates) · [Chapter 12](12-galois-representations-and-local-langlands.md)

## Examples

### Merging a weighted partition

[Expository] Four outcomes $a,b,c,d$ have weights $1,2,3,4$ divided by $10$. Let $X$ take values $0,3,-2,8$ in that order. At stage $0$ all four outcomes are distinguished. At stage $1$ only the cells $\{a,b\}$ and $\{c,d\}$ are distinguished. At stage $2$ they merge, and the one-cell partition stays in place thereafter. Let $\mathcal G_n$ be the algebra of unions of the stage-$n$ cells. On each positive-mass cell the conditional expectation is its weighted average. Indeed, multiplying the average by the cell mass gives the integral of $X$ on that cell, and summing gives the test on every union.

| Stage | Cells | Conditional values in cell order |
| --- | --- | --- |
| $0$ | $\{a\},\{b\},\{c\},\{d\}$ | $0,\ 3,\ -2,\ 8$ |
| $1$ | $\{a,b\},\{c,d\}$ | $(1\cdot0+2\cdot3)/3=2$, $(3\cdot(-2)+4\cdot8)/7=26/7$ |
| $n\ge2$ | $\{a,b,c,d\}$ | $(3\cdot2+7\cdot(26/7))/10=16/5$ |

The last calculation also averages the two stage-$1$ predictions with their masses $3/10$ and $7/10$. The intersection is the trivial algebra $\{\varnothing,\Omega\}$, and the final prediction is $\mathbb E X=16/5$.

### Forgetting successive independent signs

[Expository] Take independent fair signs $\xi_k$, $k\ge0$, with their product law. Put $\mathcal G_n=\sigma(\xi_k:k\ge n)$ and
$$
X=1+\sum_{k=0}^{\infty}2^{-k-1}\xi_k .
$$
The series is uniformly absolutely convergent. For every $A\in\mathcal G_n$ and $k<n$ we have $\mathbb E[\xi_k1_A]=0$. In fact this holds first for cylinders specifying finitely many signs at indices at least $n$, by independence and the two equiprobable values of $\xi_k$. The events on which the integral is zero form a Dynkin system, since the integral is a finite signed measure with total mass zero. The cylinders generate $\mathcal G_n$, so the $\pi$–$\lambda$ theorem gives the claim. The remaining series is $\mathcal G_n$-measurable. The observed-set test therefore gives
$$
M_n=\mathbb E[X\mid\mathcal G_n]=1+\sum_{k=n}^{\infty}2^{-k-1}\xi_k,\qquad
|M_n-1|\le 2^{-n},\qquad
\|M_n-1\|_2^2=\sum_{k=n}^{\infty}4^{-k-1}=\frac{4^{-n}}3 .
$$
The square-norm identity follows from centering and independence on finite sums and bounded convergence to the infinite sum. For any event in the intersection the same test gives $\int_A X\,d\mathbb P=\int_A M_n\,d\mathbb P$ at every stage, hence $\int_A X\,d\mathbb P=\mathbb P(A)$. Thus $1$ is the conditional value on the intersection.

Here the tail algebra also satisfies Kolmogorov’s zero–one law. For a tail event $A$, fix any cylinder $B$ depending on the first $m$ signs. On cylinders depending on finitely many signs of index at least $m$, independence gives the factorization with $B$. The class of events satisfying that factorization with $B$ is a Dynkin system, so it contains $\mathcal G_m$ and in particular $A$. Holding $A$ fixed and using the same Dynkin-system argument over all finite cylinders gives independence of $A$ from the full coordinate algebra. Since $A$ belongs to that algebra, $\mathbb P(A)=\mathbb P(A)^2$. This proves the zero–one assertion in the example. The explicit conditional values already gave the limit by testing.

## Definitions and conditional-expectation inputs

Fix a probability space $(\Omega,\mathcal F,\mathbb P)$, with indices $n=0,1,\ldots$. Let $\mathcal G_0\supseteq\mathcal G_1\supseteq\cdots$ be sub-$\sigma$-algebras of $\mathcal F$ and write $\mathcal G_\infty=\bigcap_{n\ge0}\mathcal G_n$. A **reverse martingale** is a sequence of integrable variables $M_n$ with $\mathcal G_n$-measurable versions and
$$
\mathbb E[M_i\mid\mathcal G_j]=M_j\quad\text{almost surely whenever }i\le j.
$$
The adjacent-step identities imply the full law by the tower property. For $X\in L^1(\mathcal F)$ write $P_{\mathcal H}X=\mathbb E[X\mid\mathcal H]$ for any sub-$\sigma$-algebra $\mathcal H$. Its integrable $\mathcal H$-measurable representative has $\int_A P_{\mathcal H}X\,d\mathbb P=\int_A X\,d\mathbb P$ for every $A\in\mathcal H$. These tests characterize it up to almost sure equality. The tower property makes $P_{\mathcal G_n}X$ a reverse martingale, and conversely the reverse law gives $M_n=P_{\mathcal G_n}M_0$ for every $n$.

We use two conditional-expectation estimates. Conditional Jensen for $x\mapsto |x|^p$ and the observed-set test on $\Omega$ give $\|P_{\mathcal H}X\|_p\le\|X\|_p$ for $1\le p<\infty$. An essentially bounded input satisfies $|P_{\mathcal H}X|\le\|X\|_\infty$ almost surely. For the fixed-input uniform integrability estimate, conditional Jensen for $x\mapsto (|x|-K)_+$ gives
$$
\sup_n\mathbb E[(|P_{\mathcal G_n}X|-K)_+]\le\mathbb E[(|X|-K)_+]\longrightarrow0 .
$$
This is the fixed-input estimate used in the earlier closure companion. The scalar conditional tests and Jensen also apply to real and imaginary parts and to the complex modulus through convexity on $\mathbb R^2$. [Chapter 2 scalar interface](02-functional-equations-and-primitive-characters.md#l1-conditional-expectation) · [Conditional Jensen](02-functional-equations-and-primitive-characters.md#conditional-jensen) · [Fixed-input UI and closure](12-doob-upcrossings-and-martingale-convergence.md#theorem-uniform-integrability-and-closure)

## Lemma. Finite reversal gives a uniform crossing bound

[Expository] For a real reverse martingale, fix $N$ and put $Y_k=M_{N-k}$ and $\mathcal H_k=\mathcal G_{N-k}$, $0\le k\le N$. If $k\le\ell$, then $N-\ell\le N-k$, so $\mathcal H_k\subseteq\mathcal H_\ell$ and the reverse law gives $\mathbb E[Y_\ell\mid\mathcal H_k]=Y_k$. Thus $Y$ is a finite ordinary martingale terminating at $Y_N=M_0$.

For real $a<b$ let $U_N$ be the largest number of disjoint ordered pairs of indices in the path $(Y_0,\ldots,Y_N)$ with first value at most $a$ and second at least $b$. Greedily taking the earliest possible first and second index achieves this maximum: the first greedy pair ends no later than the first pair of any maximizing list, so the rest of that list remains available, and induction applies. The count is measurable because it is a maximum over finitely many index lists. The finite martingale upcrossing bound in the earlier companion gives
$$
(b-a)\mathbb E U_N\le\mathbb E[(M_0-a)_-],
\qquad x_-=\max(0,-x).
$$
Increasing $N$ adds a point at the beginning of the reversed path. Every old list of pairs is still available. Consequently $U_N$ increases and its limit has finite expectation by monotone convergence. Equivalently these pairs, reversed in order and with each pair’s endpoints exchanged, count downcrossings of the original path $M_0,\ldots,M_N$.

Intersect the probability-one events of finitely many downcrossings over all rational $a<b$. A path whose extended $\liminf$ is strictly smaller than its extended $\limsup$ admits rational $a<b$ strictly between them. It visits at or above $b$ and at or below $a$ arbitrarily late, hence gives arbitrarily many ordered downcrossings. Thus off one null event the extended limit exists. Fatou's lemma gives $\mathbb E[\liminf_n |M_n|]\le \mathbb E|M_0|$, using $M_n=P_{\mathcal G_n}M_0$ and contraction. This excludes either infinite limit almost surely. For complex variables apply the real result to both components and intersect the two probability-one events. [Finite upcrossing estimate](12-doob-upcrossings-and-martingale-convergence.md#lemma-finite-horizon-upcrossing-estimates)

## Theorem. Lévy’s downward convergence

[Expository] For real or complex $X\in L^1(\mathcal F)$,
$$
P_{\mathcal G_n}X\longrightarrow P_{\mathcal G_\infty}X
\quad\text{almost surely and in }L^1 .
$$
If $1<p<\infty$ and $X\in L^p$, convergence also holds in $L^p$. In particular, every reverse martingale in the above sense converges almost surely and in $L^1$ to $P_{\mathcal G_\infty}M_0$.

### Proof

**The representative on the intersection.** Choose an everywhere real-valued $\mathcal G_n$-measurable version $M_n$ at each stage in the real case. Define $V=\limsup_n M_n$, $W=\liminf_n M_n$ with extended real values, and $C=\{-\infty<W=V<\infty\}$. For any fixed $m$, both extended limits are computed entirely from the tail $n\ge m$. Every function in that tail is $\mathcal G_m$-measurable, so $V,W$ and $C$ are measurable for $\mathcal G_m$. The same objects work for every $m$, giving $\mathcal G_\infty$-measurability. Thus $Z=V$ on $C$, extended by zero on $C^{\mathrm c}$, is a real $\mathcal G_\infty$-measurable function, with $M_n\to Z$ on $C$ and $\mathbb P(C)=1$ by the lemma. For complex input use the intersection of the two component convergence events and the component limits there, with zero elsewhere. The zero extension uses a set in the raw intersection. If stage versions are changed, the union of their countably many disagreement sets is ambient null, so all asserted almost sure limits agree. In particular the proof needs no assumption that an arbitrary ambient null set belongs to every $\mathcal G_m$.

**Norm convergence and the tests.** Fatou and $L^1$ contraction give $\mathbb E|Z|\le\mathbb E|X|$. For real values let $T_K$ be clipping to $[-K,K]$. For complex values let $T_K$ project radially onto the closed disk of radius $K$. In both cases $T_K$ is continuous, bounded by $K$ and $|x-T_Kx|=(|x|-K)_+$. Bounded convergence gives $\|T_K M_n-T_K Z\|_1\to0$ for each $K$. The fixed-input estimate bounds $\|M_n-T_K M_n\|_1$ uniformly by $\mathbb E[(|X|-K)_+]$, and $\|Z-T_K Z\|_1\to0$ by integrability. The triangle inequality yields $\|M_n-Z\|_1\to0$.

Fix $m$. Every $B\in\mathcal G_m$ satisfies the observed-set identity for $M_n$ whenever $n\le m$, since $\mathcal G_m\subseteq\mathcal G_n$. To use the same test at arbitrarily late stages, take $B\in\mathcal G_\infty$. The identity then holds at every $n$, and $L^1$ convergence gives
$$
\int_B Z\,d\mathbb P=\lim_{n\to\infty}\int_B M_n\,d\mathbb P=\int_B X\,d\mathbb P .
$$
The observed-set characterization on $\mathcal G_\infty$ identifies $Z$. If a different $\mathcal G_\infty$-measurable representative of $P_{\mathcal G_\infty}X$ is used, its disagreement with $Z$ can be included in the common ambient null set.

**Finite exponents.** On a probability space $L^p\subseteq L^1$ for $p>1$. Let $X^{(K)}=T_KX$ and write $P_n=P_{\mathcal G_n}$, $P_\infty=P_{\mathcal G_\infty}$. The theorem just proved applies to the bounded input $X^{(K)}$. Both its conditional values are bounded by $K$ almost surely, simultaneously for all $n$ and the limit, so dominated convergence gives $\|(P_n-P_\infty)X^{(K)}\|_p\to0$. Then
$$
\|(P_n-P_\infty)X\|_p
\le 2\|X-X^{(K)}\|_p+\|(P_n-P_\infty)X^{(K)}\|_p .
$$
Let $n$ tend to infinity first and then $K$ tend to infinity. Dominated convergence for $|X-X^{(K)}|^p\le |X|^p$ gives the desired limit.

## Remarks

### Completion and the common exceptional set

[Expository] One can also work in the ambient completion and augment every $\mathcal G_n$ with the **same** ideal $\mathcal N$ of subsets of ambient measurable null sets. Write $\mathcal G_n^+=\sigma(\mathcal G_n\cup\mathcal N)$. Its sets are exactly the sets agreeing with some original $\mathcal G_n$-event off an ambient null set, since the latter description defines a $\sigma$-algebra containing the generators and is contained in the augmentation. Tests on augmented events have the same integrals as their original representatives. Moreover, for a countable decreasing sequence,
$$
\bigcap_n \mathcal G_n^+ = \sigma(\mathcal G_\infty\cup\mathcal N).
$$
For the nontrivial inclusion, take $A\in\bigcap_n\mathcal G_n^+$ and choose an original $B_n\in\mathcal G_n$ agreeing with it off a null set. Then $B=\limsup_n B_n=\bigcap_m\bigcup_{n\ge m}B_n$ is in every $\mathcal G_m$, since the set limsup can discard any finite prefix. Off the countable union of the exceptional sets, all $B_n$ agree with $A$, so $B$ represents $A$. If instead each algebra is completed intrinsically for its restricted measure, choose $N_n\in\mathcal G_n$ null with $A\mathbin{\triangle}B_n\subseteq N_n$. Outside $\limsup_n N_n$ the agreement is eventual. This limsup is itself a $\mathcal G_\infty$-measurable null set, proving the corresponding identity for intrinsic completions. Individual intrinsic completions need not contain every ambient null set. The raw proof above constructs the intersection representative directly and applies also when the original probability space is incomplete.

### What survives at $p=\infty$

[Expository] If $X\in L^\infty$, almost sure convergence and convergence in every finite $L^p$ still hold. The uniform bound on the conditional values gives, for every $h\in L^1$,
$$
\int h(P_n X-P_\infty X)\,d\mathbb P\longrightarrow0
$$
by dominated convergence with majorant $2\|X\|_\infty|h|$. This is weak-* convergence in $\sigma(L^\infty,L^1)$.

For an explicit failure of norm convergence, take $\Omega=\{0,1,2,\ldots\}$ with $\mathbb P(\{k\})=2^{-k-1}$ and $X(k)=1$ for even $k$, $0$ for odd $k$. At stage $n$ merge the first $n$ outcomes into the single atom $A_n=\{k:k<n\}$ and retain all singleton atoms $\{k\}$ for $k\ge n$. At $n=0$, omit the empty atom. Denote their algebras by $\mathcal D_n$. Their intersection is trivial because for every two indices some $A_n$ contains both. The common conditional limit is $\mathbb EX=\sum_{j\ge0}2^{-2j-1}=2/3$. At stage $n\ge1$ the prediction is $X(k)$ on $k\ge n$ and is
$$
\frac{\sum_{0\le 2j<n}2^{-2j-1}}{1-2^{-n}}
=\frac{2(1-4^{-\lceil n/2\rceil})}{3(1-2^{-n})}
$$
on $A_n$. That coefficient tends to $2/3$. For every $n$ there are odd indices $k\ge n$ of positive mass where the error has magnitude $2/3$. All predictions lie in $[0,1]$, so the essential supremum of the error is exactly $2/3$ at every stage. Even ordinary weak convergence can fail here. The bounded linear functional given by the limit along odd indices on the subspace where that limit exists extends to $L^\infty=\ell^\infty$ by Hahn–Banach. It evaluates to $0$ on each prediction and to $2/3$ on the constant limit.

### Finite and infinite reversal in the pinned sources

At Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, `Filtration` consists of a monotone family indexed by a preorder. It supports a decreasing family on the order dual. The actual declaration `Filtration.cylinderEventsCompl` is an exterior-coordinate example on the order dual of finite subsets. `Martingale` and the tower law also accept general preorder indices. On ordinary natural time the finite reversed martingale can be extended constantly from time $N$ onwards, with filtration constant at $\mathcal G_0$. The nonnegative first-hit bound applies at horizon $N$ to $|Y|$, with terminal value $|M_0|$. The pinned positive-part upcrossing theorem counts sales strictly before its cutoff. Use cutoff $N+1$ in the constant extension to include sales through $N$ while retaining terminal value $M_0$. Each horizon uses a separate reindexing. On the order dual of the naturals the desired limit is toward its lower end. The pinned convergence proofs take ordinary natural time to `atTop` and their measurable-space output uses the supremum. They supply neither the downward convergence nor the intersection-measurable version proved here. [Closed martingales and the finite level bound](12-doob-maximal-and-lp-convergence.md) · [Pinned declarations and source scope](../sources/SOURCES.md#ch12-levy-downward-sources)

In A2, `P.gelf` factors the operator representation through continuous functions on the character space, and `P.specmeas` represents a vector functional by a finite regular Borel measure. The direct call in `P.spec` uses these to build the spectral $L^2$ model and an almost everywhere finite-test bound for the characters. The E2 construction uses that spectral package in its orthogonal-keeping argument. [Source record and direct calls](../sources/SOURCES.md#ch12-levy-downward-sources)

Durrett’s *Probability: Theory and Examples*, fifth-edition author manuscript dated 11 January 2019, §4.7, Theorems 4.7.1–3, pp. 249–250, uses finite windows of negative integer times with the common terminal time $0$. The construction on $C$ above gives the explicit raw-intersection representative needed for its integral test. [Durrett’s manuscript](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=257)

As a historical product-space case, Jessen’s 1934 paper averages over the first $n$ coordinates of the infinite torus and proves almost everywhere convergence to the full integral. His finite maximum estimate uses the last threshold hit in the original coordinate order. The strong convergence theorem gives the same limit in finite $L^p$. [Jessen, §13, pp. 273–275 and §15, pp. 278–280](https://doi.org/10.1007/BF02547355)
