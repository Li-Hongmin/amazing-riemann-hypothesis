# Skorokhod representation on the real line

**Chapter 12 · P14 probability companion · [Expository]**

## Motivation

[Uniform tightness and Helly selection](12-real-line-tightness.md) tells us when we can extract a weak limit of real probability laws. Once a sequence has a weak limit, can we realize the whole sequence and its limit so that the numerical outcomes converge for almost every draw? The real line gives a simple construction. Draw one uniform number and read the same probability level in every distribution.

## Worked examples

Here $Q_n(u)$ and $Q(u)$ are the first locations at which the respective cumulative distribution functions reach the level $u$. The proof below justifies both the rule and its use at atoms.

**Moving atoms.** Let $\mu_n=\frac13\delta_{-1+1/n}+\frac23\delta_{1+1/n}$ and $\mu=\frac13\delta_{-1}+\frac23\delta_1$, for $n\ge1$. The integral of any bounded continuous $f$ changes from $\frac13f(-1+1/n)+\frac23f(1+1/n)$ to $\frac13f(-1)+\frac23f(1)$ in the limit. The two quantiles are
$$
Q(u)=
\begin{cases}
-1 & 0<u\le 1/3,\\
1 & 1/3<u<1,
\end{cases}
\qquad Q_n(u)=Q(u)+1/n .
$$
The two probability slices have lengths $1/3$ and $2/3$. Convergence holds for every $u$, including the jump of $Q$ at $1/3$. At the atom $x=-1$ the CDFs have $F_n(-1)=0$ and $F(-1)=1/3$. This point lies outside the CDF convergence hypothesis used in the proof.

**An atom, a gap and a continuous component.** Let $p_n=\frac12-\frac{1}{2(n+1)}$. Take $\mu_n=p_n\delta_0+(1-p_n)\operatorname{Unif}[2,4]$ and let $p=1/2$ define $\mu$ by the same formula. For any bounded continuous $f$, the change of its integral is $(p_n-p)(f(0)-\frac12\int_2^4 f(x)\,dx)$, which tends to zero. For a weight $r$ equal to $p_n$ or $p$, the CDF is $0$ below $0$, is $r$ on $[0,2]$, is $r+(1-r)(x-2)/2$ on $[2,4]$, and is $1$ above $4$. The formulas agree at $2$ and $4$. Solving the threshold condition gives
$$
Q_r(u)=
\begin{cases}
0 & 0<u\le r,\\
2+2(u-r)/(1-r) & r<u<1 .
\end{cases}
$$
For $u<1/2$ the level eventually lies in both atomic slices. For $u>1/2$ the continuous formula tends to $2+4(u-1/2)$. At $u=1/2$, we have $Q(1/2)=0$ and $Q_n(1/2)=2+2/(n+2)\to2$. This is the exact level at which the limiting quantile jumps across the gap. At $u=3/4$ the limiting quantile is $3$ and $F(3)=3/4$.

**Support unbounded in both directions.** Let $\mu$ have the logistic CDF $F(x)=1/(1+e^{-x})$ and let $\mu_n$ be its translation by $1/n$. The CDF specifies a probability by the [real-line CDF correspondence](12-real-line-tightness.md#definitions), and every open interval has positive mass because $F$ is strictly increasing. The translated CDF is $F_n(x)=F(x-1/n)$. For any bounded continuous $f$, dominated convergence applied to $f(x+1/n)$ against $\mu$ gives weak convergence. Solving $u=F(x)$ gives
$$
Q(u)=\log\frac{u}{1-u},\qquad Q_n(u)=Q(u)+1/n .
$$
At $u=1/4,1/2,3/4$ the limiting locations are $-\log 3,0,\log 3$. The quantile diverges at the two ends of the probability interval and is finite at every interior level. The common draw uses the interior levels only.

## Definitions

All laws in the theorem are Borel probabilities on $\mathbb R$. Put $F_\mu(x)=\mu(( -\infty,x])$ and define the **generalized quantile** at $0<u<1$ by
$$
Q_\mu(u)=\inf\{x\in\mathbb R:F_\mu(x)\ge u\}.
$$
A coupling realizes prescribed marginal laws by random variables on one probability space. The law of a measurable $X$ on a space with probability $\lambda$ is the pushforward $X_\#\lambda$, with $(X_\#\lambda)(B)=\lambda(X^{-1}(B))$ for Borel $B$. We use the Borel sets of $(0,1)$ with Lebesgue probability $\lambda$. The same random variables are measurable for the Lebesgue completion. Weak convergence $\mu_n\Rightarrow\mu$ means convergence of the integrals against each bounded continuous real function.

## Lemma 1. The threshold identity and the law

For each $u\in(0,1)$ the quantile $Q_\mu(u)$ is finite. It is nondecreasing and Borel measurable as a function of $u$, and for all real $x$,
$$
Q_\mu(u)\le x\quad\Longleftrightarrow\quad u\le F_\mu(x).
$$

**Proof.** Write $F=F_\mu$. By continuity of measure on half-lines, $F$ is nondecreasing and right-continuous and tends to $0$ at $-\infty$ and $1$ at $+\infty$. For an interior $u$, take $a<b$ with $F(a)<u<F(b)$. The threshold set is nonempty since it contains $b$, and it is bounded below by $a$. Let its real infimum be $q$. For each positive integer $k$ there is a member less than $q+1/k$, so $F(q+1/k)\ge u$ by monotonicity. Right continuity gives $F(q)\ge u$. Thus the threshold set is exactly $[q,\infty)$, proving the equivalence even at equality. Increasing $u$ shrinks the threshold set and increases its infimum in the non-strict sense. The preimage of each generating half-line $(-\infty,x]$ is the Borel set $(0,1)\cap(-\infty,F(x)]$, proving measurability.

For $U(\omega)=\omega$ on $(0,1)$ this gives the exact event identity and probability
$$
\{Q_\mu(U)\le x\}=\{U\le F_\mu(x)\},
\qquad
\lambda\{Q_\mu(U)\le x\}=F_\mu(x).
$$
For $F(x)=0$ the event is empty, and for $F(x)=1$ it is the whole space. Equality on these half-lines determines a probability, since they generate the Borel sets and are closed under finite intersections. Hence $(Q_\mu\circ U)_\#\lambda=\mu$. $\square$

## Lemma 2. From weak convergence to CDF convergence

If $\mu_n\Rightarrow\mu$, then $F_{\mu_n}(x)\to F_\mu(x)$ at every continuity point $x$ of $F_\mu$.

**Proof.** For $h>0$, use the continuous lower cutoff that is $1$ up to $x-h$, decreases linearly to $0$ at $x$, and stays $0$ thereafter. Use the upper cutoff that is $1$ up to $x$, decreases linearly to $0$ at $x+h$, and stays $0$ thereafter. They bound the indicator of $(-\infty,x]$ from below and above. Weak convergence transfers their integrals to $\mu$. The lower integral is at least $F_\mu(x-h)$, and the upper one is at most $F_\mu(x+h)$. Thus
$$
F_\mu(x-h)\le \liminf_n F_{\mu_n}(x)
\le \limsup_n F_{\mu_n}(x)\le F_\mu(x+h).
$$
Let $h\downarrow0$. At a continuity point both outside bounds tend to $F_\mu(x)$. Equivalently, the half-line has null boundary there, since the CDF jump is the mass of $\{x\}$. $\square$

## Lemma 3. Inverting a convergent sequence of CDFs

Write $F_n=F_{\mu_n}$, $F=F_\mu$, $Q_n=Q_{\mu_n}$ and $Q=Q_\mu$. If $F_n$ tends to $F$ at every continuity point of $F$, then $Q_n(u)\to Q(u)$ at every continuity point $u$ of $Q$ in $(0,1)$.

**Proof.** Fix such a $u$, put $q=Q(u)$ and let $\varepsilon>0$. The continuity points of $F$ are dense. Indeed, its jumps are its atoms by continuity from below, and at most $k$ atoms can have mass $\ge 1/k$ for each positive integer $k$.

Choose a continuity point $a$ of $F$ in $(q-\varepsilon,q)$. Lemma 1 gives $F(a)<u$. For the upper bound we need a continuity point with a strictly higher level. By continuity of $Q$ at $u$, choose $v$ with $u<v<1$ and $Q(v)<q+\varepsilon$. Monotonicity gives $Q(v)\ge q$. Choose a continuity point $b$ of $F$ in $(Q(v),q+\varepsilon)$. Lemma 1 yields $F(b)\ge v>u$. This choice permits $q$ itself to be an atom and allows $Q(v)=q$ inside an atomic slice. It also explains the role of a flat stretch with height $u$. If $F=u$ from $q$ through some $y>q$, then for every $v>u$ the threshold identity gives $Q(v)>y$, so $u$ cannot be a continuity point of $Q$.

Convergence at the chosen $a,b$ yields $F_n(a)<u<F_n(b)$ for all sufficiently large $n$. Applying the same threshold identity to $F_n$ gives
$$
q-\varepsilon<a<Q_n(u)\le b<q+\varepsilon .
$$
The tolerance was arbitrary. All bracket points were finite by the interior-level result of Lemma 1, including for unbounded support. $\square$

## Theorem. Real-line Skorokhod representation

Suppose $\mu_n\Rightarrow\mu$. On the single probability space $( (0,1),\mathcal B((0,1)),\lambda)$ take $X_n=Q_{\mu_n}\circ U$ and $X=Q_\mu\circ U$. Then $X_n$ has law $\mu_n$, $X$ has law $\mu$, and $X_n\to X$ almost everywhere.

**Proof.** Lemma 1 proves all the marginal identities. By Lemmas 2 and 3 the whole sequence converges at each continuity point of $Q$. A finite nondecreasing function on the open interval has at most countably many discontinuities. In detail, at each interior $u$ its left and right limits are finite, bounded by its values at neighboring interior points, and they enclose $Q(u)$. A discontinuity therefore gives a nonempty open interval between these limits. For two distinct levels the intervals are disjoint by monotonicity. Assign the first rational in a fixed enumeration in each interval to obtain an injection into a countable set. The complement of these discontinuities is one Borel set of Lebesgue measure one on which the full sequence converges. The countable exception is in the probability-level variable $u$. The CDF convergence was used at specifically chosen points in the location variable $x$. $\square$

## Notes on the coupling and the sources

**The original coupling can fail everywhere.** On $(0,1)$ put $B=\mathbf 1_{\{U\le1/2\}}$. Define $Y_{2k}=B$ and $Y_{2k-1}=1-B$ for $k\ge1$. Every $Y_n$ has the fair Bernoulli law, yet $|Y_{n+1}-Y_n|=1$ for every draw and every $n$. It cannot converge on any draw. Under the quantile coupling all coordinates instead equal $\mathbf 1_{\{U>1/2\}}$. The joint event that the first two coordinates agree changes from probability $0$ to probability $1$. The representation preserves each one-time law and chooses a new joint law. Claims about independence from the past or martingale identities with a given filtration require their own joint or conditional laws. Arithmetic data in P14 likewise require their original hypotheses and constructions.

**Source and reading scope.** The proof here is a classical supplement limited to $\mathbb R$. Durrett proves the real-line representation by the equivalent strict-sublevel supremum. At the archive's Mathlib pin, the CDF and continuity-set results provide components, and the kernel representation uses a generalized inverse on the closed unit interval to generate a fixed output law. The source register identifies its actual consumers and the separate A2 probability use. The search located no proof body at the pin or in A2 for the simultaneous weak-limit coupling. The external ATLAS project also supplies the same real quantile and strict-bracket convergence as lemmas in a separate source tree and toolchain. The reading there covers those real-line components and their immediate calls. [Classical sources and pinned declarations](../sources/SOURCES.md#ch12-real-line-skorokhod-sources) · [P14 mother chapter](12-galois-representations-and-local-langlands.md)
