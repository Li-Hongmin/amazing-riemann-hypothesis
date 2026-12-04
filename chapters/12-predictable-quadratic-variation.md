# Predictable quadratic variation and finite-energy martingales

## Motivation

A fair bet has conditional mean zero given the information available when the stake is chosen. Its conditional second moment still has a cost. That cost can vary with the past even when the outcomes of the underlying coin tosses are independent. We will add the costs before each outcome is revealed, then use the resulting sum to answer two questions. What is the exact mean-square error from discarding the remaining bets? On which paths must the accumulated gain settle to a finite limit? The proofs here are classical probability [Expository]. [Chapter 2, conditional expectation as a projection](02-functional-equations-and-primitive-characters.md#hilbert-projection-and-l2-conditional-expectation) · [Doob’s maximal inequality](12-doob-maximal-and-lp-convergence.md#lemma-the-first-crossing-controls-the-terminal-tail)

## Example. A stake chosen after the first toss

Let $\xi_1,\xi_2$ be independent fair signs, revealed in order. Stake one unit on the first toss. Stake two on the second if $\xi_1=1$ and one if $\xi_1=-1$. The two stage gains are $\xi_1$ and $H_2\xi_2$, where $H_2=2$ or $1$ according to the first sign. In the four equally likely outcomes $(+,+),(+,-),(-,+),(-,-)$ the total gains are $3,-1,0,-2$. Their mean is zero and their second moment is
$$
\frac{3^2+(-1)^2+0^2+(-2)^2}{4}=\frac{7}{2}.
$$
Before the first toss the predicted squared gain is $1$. Before the second it is $4$ or $1$, since $H_2$ is known and $\xi_2^2=1$. The accumulated predicted cost is therefore $5$ or $2$, each with probability $1/2$. Its mean is again $7/2$. The stage gains have zero cross moment. Conditional on the first sign, the mixed product is a fixed coefficient times a fair sign. Indeed the possible mixed products are $2,-2,-1,1$. The same cancellation works for dependent increments when the conditional mean of the later increment is zero.

## Definitions

Fix a probability space $(\Omega,\mathcal A,\mathbb P)$ with an increasing filtration $(\mathcal F_n)_{n\ge0}$. Let $M$ be a real martingale with $M_n\in L^2$ for each finite $n$, including $n=0$. Use adapted measurable representatives. Put
$$
d_k=M_k-M_{k-1},\qquad
v_k=\mathbb E[d_k^2\mid\mathcal F_{k-1}],\qquad
A_0=0,\qquad A_n=\sum_{k=1}^n v_k .
$$
Since $d_k^2\in L^1$, the conditional expectation is taken with the integrable operator. Choose finite, nonnegative, $\mathcal F_{k-1}$-measurable versions of $v_k$, modifying the chosen representatives within their own observed algebras if necessary. Then $A_n$ is finite at every finite $n$ and nondecreasing on every path. Its extended limit is $A_\infty$. The process $A$ is the *predictable quadratic variation* of $M$, also written $\langle M\rangle$.

A real sequence $H$ indexed by $k\ge1$ is *predictable* if $H_k$ is $\mathcal F_{k-1}$-measurable. In particular $A_k$ is already known at stage $k-1$ because every $v_j$ with $1\le j\le k$ is measurable there. The sum of the actual squared gains, $[M]_n=\sum_{k=1}^n d_k^2$, is observed by stage $n$. For example, a gain which is $0$ with probability $1/2$ and $\pm2$ with probability $1/4$ apiece has predicted square $2$ before the draw, while its realized square is $0$ or $4$. [Chapter 2, the integrable conditional expectation](02-functional-equations-and-primitive-characters.md#l1-conditional-expectation)

## Lemma. Orthogonal innovations and the compensator of the square

For every $k\ge1$, $d_k$ is orthogonal in $L^2$ to $L^2(\mathcal F_{k-1})$. In particular the $d_k$ are pairwise orthogonal and each is orthogonal to $M_0$. The process $M_n^2-A_n$ is an integrable martingale, and for $0\le n\le m$,
$$
\begin{aligned}
\mathbb E M_n^2
&=\mathbb E M_0^2+\mathbb E A_n
=\mathbb E M_0^2+\sum_{k=1}^n\mathbb E d_k^2,\\
\mathbb E|M_m-M_n|^2
&=\sum_{k=n+1}^m\mathbb E d_k^2 .
\end{aligned}
$$

**Proof.** The martingale law gives $\mathbb E[d_k\mid\mathcal F_{k-1}]=0$. By the $L^2$ projection test, $\mathbb E[Ud_k]=0$ for each $U\in L^2(\mathcal F_{k-1})$, with the product integrable by Cauchy–Schwarz. This applies to $M_0$ and to $d_j$ for every $j<k$. Expanding the squared finite sums gives the two second-moment identities, using $\mathbb E v_k=\mathbb E d_k^2$.

The difference of consecutive compensated squares is $2M_{k-1}d_k+d_k^2-v_k$. For an event $B\in\mathcal F_{k-1}$, the first term has zero integral over $B$ by the projection test with $U=1_B M_{k-1}$. The last two terms have equal integrals over $B$ by the defining test for $v_k$. Each term is integrable, so the increment has conditional mean zero. The process is adapted and integrable at all stages, and the tower law supplies the martingale identity at any pair of times. Its initial value is $M_0^2$. $\square$

**Remark.** The same conditional test shows that $[M]-A$ is a martingale. Also, if an integrable predictable process $B$ starts at zero and $M^2-B$ is a martingale, then $B_k-B_{k-1}$ equals $\mathbb E[M_k^2-M_{k-1}^2\mid\mathcal F_{k-1}]=v_k$ almost surely. This characterizes $A$ up to simultaneous almost sure equality at the countably many stages.

## Theorem. Predictable transforms and the finite-sum isometry

For a predictable real $H$, assume $\mathbb E[H_k^2v_k]<\infty$ at each stage under consideration. In particular any bounded predictable stake at each stage qualifies. For $Z_0=0$ and $Z_n=\sum_{k=1}^n H_kd_k$, the transform is a square-integrable martingale and
$$
\langle Z\rangle_n=\sum_{k=1}^n H_k^2v_k,\qquad
\mathbb E\left(\sum_{k=1}^n H_kd_k\right)^2
=\mathbb E\sum_{k=1}^n H_k^2v_k .
$$
On a finite horizon $n$ the condition is equivalent to $\mathbb E\sum_{k=1}^n H_k^2v_k<\infty$.

**Proof.** For $B\in\mathcal F_{k-1}$ first test $v_k$ against the bounded observed multiplier $1_B(H_k^2\wedge L)$. This test follows from the indicator test by simple function approximation. Let $L$ increase to infinity. Monotone convergence gives
$$
\mathbb E[1_B H_k^2d_k^2]=\mathbb E[1_B H_k^2v_k]
$$
as an identity of nonnegative integrals. Taking $B=\Omega$ gives square integrability of $H_kd_k$. Truncate $H_k$ by $H_k1_{\{|H_k|\le L\}}$ in the mean-zero test for $d_k$. Each truncated multiplier times $1_B$ is bounded and observed, and the resulting product is dominated by $|H_kd_k|\in L^1$. Dominated convergence gives $\mathbb E[1_B H_kd_k]=0$. Thus the transformed increments are square integrable, adapted and conditionally centered. The tower law gives the martingale, the first test identifies its predicted squares, and the orthogonal-increment lemma applied to $Z$ proves the isometry. $\square$

In the two-toss example, the underlying martingale is $\xi_1+\cdots+\xi_n$ up to stage $2$, with $v_1=v_2=1$. The theorem gives the predicted cost $1+H_2^2$ and its mean $7/2$, exactly as computed on the four outcomes.

## Theorem. Finite mean energy, closure and the exact tail error

The following conditions are equivalent.

1. $\sup_n\mathbb E M_n^2<\infty$.
2. $\sum_{k\ge1}\mathbb E d_k^2<\infty$, or equivalently $\mathbb E A_\infty<\infty$.
3. $M_n$ converges in $L^2$.

When they hold, there is an $\mathcal F_\infty=\sigma(\bigcup_n\mathcal F_n)$-measurable limit $M_\infty$, both in $L^2$ and almost surely. It closes the martingale, so $M_n=\mathbb E[M_\infty\mid\mathcal F_n]$. The total and remaining energies satisfy
$$
\mathbb E M_\infty^2=\mathbb E M_0^2+\mathbb E A_\infty,\qquad
e_n:=\|M_\infty-M_n\|_2^2
=\sum_{k>n}\mathbb E d_k^2
=\mathbb E(A_\infty-A_n).
$$
For every $\lambda>0$,
$$
\mathbb P\left(\sup_{m\ge n}|M_m-M_n|\ge\lambda\right)
\le\min\left(1,\frac{e_n}{\lambda^2}\right).
$$

**Proof.** The first energy identity for finite $n$, with the fixed finite term $\mathbb E M_0^2$, proves the equivalence of 1 and 2 by monotone convergence. The second identity makes $(M_n)$ Cauchy in $L^2$ under 2. Completeness gives 3, and convergence in norm gives bounded norms, hence 1. As $m\to\infty$ the squared norms of $M_m$ and of $M_m-M_n$ tend to the corresponding squared norms of their $L^2$ limits. Monotone convergence for the sum of the $v_k$ gives the stated identities.

For $N\ge n$, the squared process $(M_m-M_n)^2$, $n\le m\le N$, is a nonnegative submartingale by conditional Jensen, with the shifted filtration starting at $\mathcal F_n$. Apply the published first-crossing inequality at level $\lambda^2$ and bound its terminal set integral by the whole integral. This gives
$$
\mathbb P\left(\max_{n\le m\le N}|M_m-M_n|\ge\lambda\right)
\le\lambda^{-2}\sum_{k=n+1}^N\mathbb E d_k^2 .
$$
For an infinite supremum, first take the union of finite strict crossing events at any fixed positive level. Then increase that level to $\lambda$ from below, using continuity from above of probability. This includes paths whose supremum is exactly $\lambda$ without being attained. [Published first-crossing inequality](12-doob-maximal-and-lp-convergence.md#lemma-the-first-crossing-controls-the-terminal-tail)

To deduce convergence of the full sequence, set $D_n=\sup_{i,j\ge n}|M_i-M_j|$. It is measurable and decreases in $n$. Since $D_n\le2\sup_{m\ge n}|M_m-M_n|$, the probability that $\lim_n D_n\ge\epsilon$ is bounded by $4e_n/\epsilon^2$ for each $n$ and each $\epsilon>0$. This tends to zero. Use $\epsilon=1/r$ for positive integers $r$ to obtain a common conull set on which the sequence is Cauchy in $\mathbb R$. Its pathwise limit, set to zero on the measurable failure set, is $\mathcal F_\infty$-measurable. It agrees with the norm limit by uniqueness of the limit in probability. Conditional projection is a contraction in $L^2$, so passing to the norm limit in $\mathbb E[M_m\mid\mathcal F_n]=M_n$ gives the closure identity. $\square$

The equality for $e_n$ measures the error of the single terminal prediction. The maximal inequality controls all remaining stages with that same numerator. The $L^2$ bound also implies $\sup_n\mathbb E[|M_n|1_{\{|M_n|>K\}}]\le\sup_n\mathbb E M_n^2/K$. Thus the published UI closure theorem applies and gives the same terminal variable. For a prescribed payoff $Y\in L^2$, the Chapter 2 observation theorem identifies the limit of $\mathbb E[Y\mid\mathcal F_n]$ as $\mathbb E[Y\mid\mathcal F_\infty]$, equal to $Y$ if $Y$ is $\mathcal F_\infty$-measurable. [Uniform integrability and closure](12-doob-upcrossings-and-martingale-convergence.md#theorem-uniform-integrability-and-closure) · [Increasing observations in Chapter 2](02-functional-equations-and-primitive-characters.md#l2-increasing-observations)

## Example. A fair-sign series with an exact tail

Take independent fair signs $\xi_k$ with their natural filtration, set $M_0=2$, and put
$$
M_n=2+\sum_{k=1}^n \frac{\xi_k}{\sqrt{k(k+1)}}.
$$
Independence gives conditional mean zero for each increment, and its square is $1/[k(k+1)]$ on every outcome. Thus
$$
A_n=\sum_{k=1}^n \left(\frac1k-\frac1{k+1}\right)=1-\frac1{n+1},
\qquad
\mathbb E M_n^2=5-\frac1{n+1}.
$$
The bracket tends to $1$ on every path. The theorem gives convergence almost surely and in norm, with $\mathbb E M_\infty^2=5$. In full,
$$
\|M_\infty-M_n\|_2^2=\frac1{n+1},\qquad
\|M_\infty-M_n\|_2=\frac1{\sqrt{n+1}},\qquad
\mathbb P\left(\sup_{m\ge n}|M_m-M_n|\ge\lambda\right)
\le\min\left(1,\frac1{(n+1)\lambda^2}\right).
$$
For $m\ge n$ the finite squared error is $1/(n+1)-1/(m+1)$. Each absolute summand is at least $1/(k+1)$, so the absolute series diverges on every path. The signs and the square-summable coefficients are what permit convergence.

## Theorem. Almost sure convergence on paths of finite predictable energy

Under the original assumptions at each finite stage, $M_n$ converges to a finite real limit almost surely on $\{A_\infty<\infty\}$.

**Proof.** Fix a positive integer $r$ and set
$$
H_k^{(r)}=1_{\{A_k\le r\}},\qquad
Z_n^{(r)}=\sum_{k=1}^n H_k^{(r)}d_k .
$$
The event $\{A_k\le r\}$ is in $\mathcal F_{k-1}$ by predictability of the entire sum through $k$. Since $A_k$ is nondecreasing, the indices retained through $n$ form an initial segment. If $j$ is its last index, or $j=0$ for the empty segment, then on that path
$$
\sum_{k=1}^n (H_k^{(r)})^2v_k=\sum_{k=1}^j v_k=A_j\le r.
$$
Equality at the budget is allowed. A step whose predicted variance would take the total over $r$ is discarded. Using the event $\{A_{k-1}\le r\}$ would include that step and could give an arbitrarily large overshoot. The bound concerns the accumulated predicted cost. A single realized gain of the truncated process can still be large.

The isometry gives $\sup_n\mathbb E[(Z_n^{(r)})^2]\le r$. Hence the finite mean energy theorem gives a conull set $G_r$ on which $Z_n^{(r)}$ converges. On $\bigcap_{r\ge1}G_r$, take any path with finite $A_\infty$ and choose an integer $r\ge A_\infty$ on that path. All its gates are one, so $M_n=M_0+Z_n^{(r)}$ throughout that path. The result follows. The countable intersection permits the cutoff to be chosen after fixing the path. Changing any of the predicted-variance representatives changes the full sequence and its limit only on a countable union of null sets. $\square$

Equivalently, set $\tau_r=\inf\{n\ge0:A_{n+1}>r\}$, with value $\infty$ if this set is empty. Then $\{\tau_r\le n\}=\{A_{n+1}>r\}\in\mathcal F_n$, and $M_0+Z_n^{(r)}=M_{n\wedge\tau_r}$. This identification uses finite sums. The published bounded sampling theorem applies to bounded stops such as $n\wedge\tau_r$, and its almost surely finite unbounded version assumes a uniformly integrable martingale. Our argument uses the transform bound at finite stages and then a countable union of path events. [Optional sampling and its hypotheses](12-optional-sampling-and-exit-times.md)

## Notes on the hypotheses

### Finite on every path with infinite mean

Choose an integer $J\ge0$ with $\mathbb P(J=j)=2^{-j-1}$ and reveal $T=2^J$ at time zero. Independently take fair signs $\xi_k$, revealed one per step. Let $M_0=0$, $\mathcal F_n=\sigma(T,\xi_1,\ldots,\xi_n)$ and $d_k=1_{\{k\le T\}}\xi_k$. Then $\mathbb E[d_k\mid\mathcal F_{k-1}]=0$ and $v_k=1_{\{k\le T\}}$. All finite stages are square integrable since $|M_n|\le n$. We have $A_n=n\wedge T$ and $A_\infty=T<\infty$ on every path, but
$$
\mathbb E A_\infty=\sum_{j=0}^\infty 2^j\,2^{-j-1}=\infty.
$$
The martingale is eventually constant on each path. The limiting stopped sum has conditional second moment $T$ given $T$, by orthogonality of signs on each fixed value of $T$. Its unconditional second moment is infinite. This illustrates the difference between a finite realized energy budget and a finite mean budget.

### A convergent martingale with infinite predictable energy

For $k\ge1$ take independent $d_k$ with probabilities
$$
\mathbb P(d_k=2^k)=\mathbb P(d_k=-2^k)=\frac{4^{-k}}2,\qquad
\mathbb P(d_k=0)=1-4^{-k}.
$$
Use their natural filtration, trivial $\mathcal F_0$, and $M_n=\sum_{k=1}^n d_k$ with $M_0=0$. Independence and symmetry give conditional mean zero, and $\mathbb E d_k^2=4^k4^{-k}=1$. Every finite stage is in $L^2$, with $\mathbb E M_n^2=n$. The predicted square at each step is identically one, so $A_n=n$ and $A_\infty=\infty$ everywhere.

Yet for each $N\ge0$ the chance of any nonzero increment after $N$ is at most $\sum_{k>N}4^{-k}=4^{-N}/3$. Its limit is zero, so almost every path has only finitely many jumps and the martingale converges there. This is the summable-probability direction of Borel–Cantelli. The conditional counting companion instead compares the occurrences of adapted events with the sum of their conditional **probabilities**. Here that sum is $1/3$ for the jump events, while the conditional **squared sizes** sum to infinity. Thus almost sure finite convergence alone does not imply finite predictable quadratic variation. [Conditional occurrence counts](12-levy-conditional-borel-cantelli.md#theorem-conditional-occurrence-counts)

## Classical and formal sources

Durrett’s fifth-edition author manuscript develops predictable transforms in §4.2 and square-integrable martingales starting at zero in §4.5. The finite-energy proof there stops just before the next predicted cost crosses a budget. Here the predictable gate gives that same bound directly, and the finite-sum isometry includes unbounded real stakes under a weighted second-moment condition. [Durrett, fifth-edition author manuscript](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf)

The fixed-source record identifies Mathlib’s conditional-expectation tests, martingale finite sums, Jensen, convergence and stopping bodies [Lean, read]. The bracket, general transform isometry and finite-energy localization above are classical proofs [Expository]. In A2, a vector functional produces a finite regular Borel measure on a character space. Its spectral isometry and almost-everywhere cutoff estimates feed the E2 assembly and the frame-reading theorem. Those calls do not invoke the stochastic-process results here. [Fixed declarations, actual consumers and literature](../sources/SOURCES.md#ch12-predictable-quadratic-variation-sources) · [Chapter 12](12-galois-representations-and-local-langlands.md)
