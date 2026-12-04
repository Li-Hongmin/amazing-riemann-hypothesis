# Doob's maximal inequality and closed $L^p$ martingales

## Motivation

Suppose $M_n$ is the prediction of a payoff after the first $n$ observations. Even when the final prediction has a small $L^p$ norm, an earlier prediction may be large on some paths. How much can the largest prediction cost in $L^p$, and when does a sequence of predictions converge in that norm? The first question uses the first time the prediction crosses a threshold. The second uses approximation of the closing payoff by data already visible at a finite stage. These are classical probability results [Expository]. [Optional sampling](12-optional-sampling-and-exit-times.md#theorem-bounded-optional-sampling) · [Uniform integrability and closure](12-doob-upcrossings-and-martingale-convergence.md#theorem-uniform-integrability-and-closure)

## A finite doubling game

Toss $N$ independent fair coins. Start with one unit, double the capital at each head and lose the entire capital at the first tail. If $A_n$ is the event of heads on the first $n$ tosses, then $M_n=2^n1_{A_n}$, with $A_0=\Omega$. Let $\mathcal F_n$ record the first $n$ tosses. Given $\mathcal F_n$, the next capital is zero on $A_n^c$. On $A_n$ the two equally likely next values are $2^{n+1}$ and zero, with mean $2^n$. Thus $M$ is a nonnegative martingale, and $\mathbb E M_N=2^N2^{-N}=1$.

If the first tail occurs at toss $k+1$, for $0\le k<N$, the largest capital is $2^k$. That event has probability $2^{-k-1}$. On the event of $N$ heads the largest capital is $2^N$ and has probability $2^{-N}$. Consequently
$$
\mathbb E\max_{0\le n\le N}M_n
=\sum_{k=0}^{N-1}2^k2^{-k-1}+2^N2^{-N}
=1+\frac{N}{2}.
$$
This gives arbitrarily large ratios to the terminal $L^1$ norm even on finite spaces. Every one of these examples is closed by $M_N$ on its own finite horizon, by conditional averaging over the remaining tosses.

## Definitions and inputs

Fix a probability space $(\Omega,\mathcal A,\mathbb P)$ and an increasing sequence $(\mathcal F_n)_{n\ge0}$ of sub-$\sigma$-algebras of $\mathcal A$. Write $\mathcal F_\infty=\sigma(\bigcup_{n\ge0}\mathcal F_n)$ and $\mathbb E Y=\int Y\,d\mathbb P$. An adapted process has $\mathcal F_n$-measurable stages. A real submartingale $X$ is adapted, each stage is integrable, and $X_n\le\mathbb E[X_m\mid\mathcal F_n]$ almost surely for $n\le m$. A real or complex martingale $M$ has equality instead. We take complex conditional expectations coordinatewise, use $|\cdot|$ for the complex modulus, and write $\|Y\|_p=(\mathbb E|Y|^p)^{1/p}$. A martingale is closed by $Y\in L^1$ if $M_n=\mathbb E[Y\mid\mathcal F_n]$ almost surely for every $n$.

For nonnegative $X$ use $X^*_N=\max_{0\le n\le N}X_n$ and $X^*=\sup_{n\ge0}X_n$. For a martingale write $M^*_N=\max_{0\le n\le N}|M_n|$ and $M^*=\sup_{n\ge0}|M_n|$. All these quantities are measurable, and the countable suprema may initially be infinite. With chosen adapted versions, the maxima and convergence events are unchanged almost surely by changing versions, since only countably many stages are involved. When nonnegativity holds almost surely, replacing each $X_n$ by $X_n\vee0$ gives an everywhere nonnegative adapted version and preserves the submartingale inequalities.

We use the bounded submartingale expectation comparison $\mathbb E X_\tau\le\mathbb E X_N$ for a stopping time $\tau\le N$. This is the submartingale comparison cited in the optional sampling companion. Its bounded increment test uses the same observed events, with nonnegative expected increments for a submartingale. We also use Chapter 2's conditional-expectation tests and Jensen inequality. [Bounded sampling and its submartingale note](12-optional-sampling-and-exit-times.md#source-notes) · [Conditional expectation](02-functional-equations-and-primitive-characters.md#l1-conditional-expectation) · [Conditional Jensen](02-functional-equations-and-primitive-characters.md#conditional-jensen)

## Lemma. The first crossing controls the terminal tail

If $X$ is a nonnegative submartingale, then for $N\ge0$ and $\lambda\ge0$,
$$
\lambda\,\mathbb P(X^*_N\ge\lambda)
\le \mathbb E[X_N1_{\{X^*_N\ge\lambda\}}].
$$

**Proof.** Set $A=\{X^*_N\ge\lambda\}$ and let $\tau$ be the first $0\le k\le N$ with $X_k\ge\lambda$, with value $N$ if there is no such $k$. For $j<N$, the event $\{\tau\le j\}$ is the union of $\{X_k\ge\lambda\}$ for $k\le j$, hence is in $\mathcal F_j$. For $j\ge N$ the event is the whole space. The finite sum $\sum_{k=0}^N|X_k|$ dominates $|X_\tau|$ and is integrable. On $A$, $X_\tau\ge\lambda$, including a first hit equal to $\lambda$ and a first hit at $N$. On $A^c$, $\tau=N$, so $X_\tau=X_N$. Bounded sampling and cancellation of the integral on $A^c$ give
$$
\lambda\mathbb P(A)\le \mathbb E[X_\tau1_A]\le \mathbb E[X_N1_A].
$$
The same argument includes $\lambda=0$. For positive $\lambda$, the right side is bounded by $\mathbb E X_N$, giving the weak $(1,1)$ bound. $\square$

## Theorem. The finite-horizon strong $L^p$ bound

For a nonnegative submartingale and $1<p<\infty$,
$$
\|X^*_N\|_p\le \frac{p}{p-1}\|X_N\|_p.
$$

**Proof.** The statement is automatic in extended norms if $\mathbb E X_N^p=\infty$. Otherwise fix $R>0$ and put $Y_R=X^*_N\wedge R$. For $0<\lambda\le R$, the event $\{Y_R\ge\lambda\}$ equals $\{X^*_N\ge\lambda\}$, including at $\lambda=R$. For $\lambda>R$ the truncated event is empty. The lemma therefore applies to the truncated tail for all positive $\lambda$. This truncates the maximum used for integration and leaves the submartingale in the lemma intact.

For every $y\ge0$, integrating $p\lambda^{p-1}$ over $0<\lambda\le y$ gives $y^p$. Tonelli permits both exchanges below because the integrands are nonnegative:
$$
\begin{aligned}
\mathbb E Y_R^p
&=\int_0^\infty p\lambda^{p-1}\mathbb P(Y_R\ge\lambda)\,d\lambda\\
&\le \int_0^\infty p\lambda^{p-2}\mathbb E[X_N1_{\{Y_R\ge\lambda\}}]\,d\lambda\\
&=\frac{p}{p-1}\mathbb E[X_NY_R^{p-1}].
\end{aligned}
$$
The use of closed threshold events leaves the tail integral unchanged, since for each $y$ the upper endpoint is a single Lebesgue-null point. The inner integral of $p\lambda^{p-2}$ is finite for bounded $y$ because $p>1$. With $q=p/(p-1)$, Hölder bounds the last expression by
$$
\frac{p}{p-1}\|X_N\|_p
       (\mathbb E Y_R^{(p-1)q})^{1/q}
=\frac{p}{p-1}\|X_N\|_p\|Y_R\|_p^{p-1}.
$$
If $\|Y_R\|_p=0$, the desired truncated estimate holds. Otherwise divide by $\|Y_R\|_p^{p-1}$, which is positive and finite. As $R$ increases to infinity through integers, $Y_R^p$ increases to $(X^*_N)^p$. Monotone convergence gives the claimed estimate. The proof therefore establishes integrability of the $p$th power before using an untruncated norm. At a finite horizon $X^*_N$ is always in $L^1$ by the finite sum bound, while its $L^p$ integrability is the conclusion here. $\square$

## Corollary. The maximum over all times

For a real or complex martingale, conditional Jensen for the convex modulus gives
$$
|M_n|=|\mathbb E[M_m\mid\mathcal F_n]|
\le \mathbb E[|M_m|\mid\mathcal F_n]\qquad(n\le m).
$$
Thus $|M|$ is a nonnegative submartingale. With $C=\sup_{n\ge0}\|M_n\|_p<\infty$, the finite estimate and monotone convergence for $(M^*_N)^p\uparrow (M^*)^p$ give
$$
\|M^*\|_p\le\frac{p}{p-1}C,\qquad
\mathbb P(M^*\ge\lambda)\le
\min\left(1,\left(\frac{pC}{(p-1)\lambda}\right)^p\right)
\quad(\lambda>0).
$$
The second estimate is Markov's inequality on $(M^*)^p$. In particular $M^*$ is finite almost surely. This norm-limit argument includes paths where the supremum equals $\lambda$ but is never attained.

## Theorem. Closure and convergence in $L^p$

Let $1<p<\infty$. If $M$ is a real or complex martingale with $C=\sup_n\|M_n\|_p<\infty$, then there is an $\mathcal F_\infty$-measurable $M_\infty\in L^p$ such that $M_n\to M_\infty$ almost surely and in $L^p$, and
$$
M_n=\mathbb E[M_\infty\mid\mathcal F_n]\quad\text{almost surely for every }n.
$$
Conversely, closure by any $Y\in L^p(\mathcal A)$ gives $C\le\|Y\|_p$, and the resulting limit is $\mathbb E[Y\mid\mathcal F_\infty]$. Closure by an $\mathcal F_\infty$-measurable $L^p$ input determines that input uniquely up to almost sure equality.

**Proof.** For $K>0$,
$$
\sup_n\mathbb E[|M_n|1_{\{|M_n|>K\}}]\le K^{1-p}C^p\longrightarrow0.
$$
Also $\sup_n\|M_n\|_1\le C$ by Hölder on the probability space. Thus the published UI closure theorem gives almost sure convergence, $L^1$ convergence and the conditional identities. For a complex martingale apply it to the real and imaginary parts, which are real martingales and inherit the displayed UI bounds from the modulus. Combine the two limits and conditional identities by linearity, and use $|z|\le|\Re z|+|\Im z|$ for the $L^1$ limit. The limit has an $\mathcal F_\infty$-measurable version by taking the pointwise limit on the $\mathcal F_\infty$-measurable convergence set and using zero elsewhere. Fatou on $|M_n|^p$ gives $\mathbb E|M_\infty|^p\le\liminf_n\mathbb E|M_n|^p\le C^p$.

We now prove the norm limit using the density interface from Chapter 2. Its increasing-observations lemma identifies $L^2(\mathcal F_\infty)$ with the $L^2$ closure of the finite-stage subspaces. For complex scalars use the real Hilbert space $\mathbb R^2$ with the same norm. To transport density to $L^p$, first take $f\in L^p(\mathcal F_\infty)$ and put $f_R=f1_{\{|f|\le R\}}$ for $R>0$. By dominated convergence using $|f|^p$, $\|f-f_R\|_p\to0$. The bounded input $f_R$ is square integrable. Choose a finite-stage approximation $g\in L^2(\mathcal F_k)$ of $f_R$ and project each value of $g$ onto the closed radius-$R$ disk (the interval $[-R,R]$ for real scalars). This continuous projection gives a finite-stage $h$ with $|h|\le R$ and $|h-f_R|\le |g-f_R|$: the nearest-point projection onto the disk decreases distance to each point in the disk. If $p\le2$, Hölder on the probability space gives $\|h-f_R\|_p\le\|g-f_R\|_2$. If $p>2$, use $|h-f_R|\le2R$ to obtain
$$
\|h-f_R\|_p^p\le(2R)^{p-2}\|g-f_R\|_2^2.
$$
Choose $R$ first and then the $L^2$ error. This gives for every precision a bounded, finite-stage $h$ approximating $f$ in $L^p$. [Chapter 2, finite-stage density in increasing observations](02-functional-equations-and-primitive-characters.md#l2-increasing-observations)

Conditional Jensen for the convex function $z\mapsto |z|^p$ gives $\|\mathbb E[U\mid\mathcal F_n]\|_p\le\|U\|_p$ for $U\in L^p$, by integration and taking the $p$th root. Given $\eta>0$, choose $h$ as above with $\|M_\infty-h\|_p<\eta$ and $h$ measurable at stage $k$. For $n\ge k$, conditional expectation fixes $h$, so closure, the triangle inequality and contraction give
$$
\|M_n-M_\infty\|_p
\le \|\mathbb E[M_\infty-h\mid\mathcal F_n]\|_p+\|h-M_\infty\|_p
<2\eta.
$$
This proves convergence in norm and hence $\|M_n\|_p\to\|M_\infty\|_p$. In fact $\|M_n\|_p$ is nondecreasing by the same contraction applied to later stages, so $C=\|M_\infty\|_p$.

If closure by $Y\in L^p(\mathcal A)$ is given first, the contraction proves the uniform bound. Put $f=\mathbb E[Y\mid\mathcal F_\infty]\in L^p$. By the tower law $M_n=\mathbb E[f\mid\mathcal F_n]$. The same density and contraction estimate gives $M_n\to f$ in $L^p$. Uniqueness of the norm limit proves the identification and the uniqueness assertion. $\square$

The maximal estimate also provides a direct domination once almost sure convergence is known. On a common conull set, $|M_\infty|\le M^*$ and $|M_n-M_\infty|^p\le 2^p(M^*)^p$. The all-time estimate makes this dominating variable integrable. Almost sure convergence and bounded stage norms alone would not justify that use of dominated convergence. For example on $[0,1]$, $k^{1/p}1_{(0,1/k)}$ has $L^p$ norm one and tends to zero almost surely.

## An $L^2$ closed martingale with explicit errors

On the product space of independent fair signs $\xi_1,\xi_2,\ldots$, let $\mathcal F_n=\sigma(\xi_1,\ldots,\xi_n)$ and set $M_0=0$, $M_n=\sum_{k=1}^n2^{-k}\xi_k$. The series $Y=\sum_{k=1}^\infty 2^{-k}\xi_k$ converges absolutely on every path, and $|Y|\le1$. Independence gives $\mathbb E[\xi_k\mid\mathcal F_n]=0$ for $k>n$. For $m\ge n$, $\mathbb E[M_m\mid\mathcal F_n]=M_n$. Since $|M_m-Y|\le2^{-m}$, conditional contraction gives $\mathbb E[Y\mid\mathcal F_n]=M_n$ in $L^2$ and hence almost surely. Thus $M$ is closed by $Y$.

For finite sums, $\mathbb E(\xi_j\xi_k)=0$ for $j\ne k$ and $\mathbb E\xi_k^2=1$. Pass to the limit in the squared tails by dominated convergence using $|M_m-M_n|\le2^{-n}$ for $m\ge n$. Summing the geometric series gives
$$
\|M_n\|_2^2=\frac{1-4^{-n}}{3},\qquad
\|Y-M_n\|_2^2=\sum_{k>n}4^{-k}=\frac{4^{-n}}{3}.
$$
In particular the norm error is exactly $2^{-n}/\sqrt{3}$. The all-time strong estimate gives $\|M^*\|_2\le 2/\sqrt{3}$. A more direct tail bound here comes from $|M_n|^2$, itself a submartingale by conditional Jensen for the square. The first-crossing lemma at threshold $\lambda^2$ gives $\mathbb P(M^*_N\ge\lambda)\le(1-4^{-N})/(3\lambda^2)$. Continuity from below gives the all-time strict tail bound with $1/(3\lambda^2)$, since $\{M^*>\lambda\}=\bigcup_N\{M^*_N>\lambda\}$. For the closed tail take positive thresholds increasing to $\lambda$ from below and use continuity from above on their strict events. Thus $\mathbb P(M^*\ge\lambda)\le\min(1,1/(3\lambda^2))$. The bound is zero for $\lambda>1$ by the deterministic series bound. Applying the same squared-process argument to $(M_{n+j}-M_n)_{j\ge0}$ with filtration $(\mathcal F_{n+j})_{j\ge0}$ gives
$$
\mathbb P\left(\sup_{m\ge n}|M_m-M_n|\ge \lambda\right)
\le \min\left(1,\frac{4^{-n}}{3\lambda^2}\right)\qquad(\lambda>0).
$$
The numerator is the same sum of unobserved variances that gives the squared norm error.

## Endpoints and scope

At $p=1$ the level inequality remains valid, while the finite doubling game rules out a strong $(1,1)$ constant uniform in $N$. For convergence in $L^1$, the earlier closure theorem uses uniform integrability. The strong $L^p$ proof above concerns $1<p<\infty$. At the other endpoint, a uniform essential bound on the stages bounds their countable supremum by the same constant, outside one null set. Even for bounded closed martingales, norm convergence at $p=\infty$ can fail. In the fair-sign example, keep the observations but change the payoff to $1_{\{\text{the first }-1\text{ occurs at an even index}\}}$. On the positive-probability event that the first $n$ signs are all $+1$, conditional on that prefix the next $-1$ has even index with probability either $1/3$ or $2/3$, by summing alternate terms of the geometric waiting law. Each possible payoff occurs with positive conditional probability there, so the prediction error in essential supremum is at least $2/3$ at every finite stage.

The pinned Mathlib declaration <code>MeasureTheory.maximal_ineq</code> supplies the finite-measure level inequality. Its proof integrates at the bounded first hit, then cancels the common terminal contribution off the hitting event. The strong estimate and the scalar closure proof with finite-stage density are the classical developments in this companion [Expository]. A2's E2 argument uses a finite regular Borel measure on a character space constructed from a selected vector. It represents the vector functional, and the integral of a nonnegative continuous cutoff gives an almost-everywhere statement on that space. The martingale estimates add no RH input. [Fixed declaration and literature record](../sources/SOURCES.md#ch12-doob-maximal-sources)
