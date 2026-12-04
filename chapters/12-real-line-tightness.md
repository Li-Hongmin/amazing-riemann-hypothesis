# Uniform tightness and Helly selection on the real line

**Chapter 12 · P12 foundations · [Expository]**

## Motivation

On a compact metric space, the whole space is one compact set carrying mass one for every probability. The [compact-domain companion](12-weak-sequential-compactness-of-probabilities.md) uses that setting to construct a weakly convergent subsequence. On $\mathbb R$, a sequence may put its mass farther and farther out, even though each individual probability gives arbitrarily large mass to some bounded interval. To choose a probability limit, we need a single interval for the entire sequence at each prescribed tail tolerance.

The real line also gives us a countable set of coordinates. We can sample the distribution functions on the rationals, pass to one subsequence, and use order and right continuity to recover the candidate distribution. The tail bound forces the resulting measure to have total mass one.

## Three worked examples

**1. A unit mass escaping to the right.** Let $\delta_x$ denote the probability concentrated at $x$, and take $\mu_n=\delta_n$ for $n\ge 1$. For each $R>0$ and each $n>R$,
$$
\mu_n(\mathbb R\setminus[-R,R])=1.
$$
For any continuous compactly supported test $f$, the integral is $f(n)$ and is eventually zero. Thus $\mu_n$ converges vaguely to the zero measure. Its distribution function is $F_n(x)=\mathbf 1_{\{n\le x\}}$, so every fixed rational coordinate converges to zero. The right-continuous candidate is $F\equiv0$, whose right endpoint limit is zero. The same calculation holds along every subsequence. As in the [published escape example](12-weak-sequential-compactness-of-probabilities.md), a weak probability limit would give zero on every compactly supported cutoff. In particular, testing with the function equal to one on $[-R,R]$, decreasing linearly to zero on both unit collars and zero outside $[-R-1,R+1]$ would force the limit to give $[-R,R]$ mass zero for every integer $R\ge1$. These intervals exhaust the line, contradicting total mass one. The constant test $1$ also rules out the zero measure as a weak limit.

**2. A shrinking tail that carries a fixed first moment.** For $n\ge1$ take
$$
\nu_n=(1-1/n)\delta_0+(1/n)\delta_n .
$$
For $R\ge1$ the mass outside $[-R,R]$ is $0$ if $n\le R$ and $1/n$ if $n>R$. Its supremum over $n$ is $1/(\lfloor R\rfloor+1)<1/R$. For every bounded continuous $f$,
$$
\left|\int f\,d\nu_n-f(0)\right|
=\frac{|f(n)-f(0)|}{n}\le\frac{2\|f\|_\infty}{n}.
$$
Thus $\nu_n$ converges weakly to $\delta_0$. Both the signed first moment and the first absolute moment of $\nu_n$ are $n/n=1$, and both are zero for $\delta_0$. For every finite $R\ge1$,
$$
\sup_n\int_{\{|x|>R\}} |x|\,d\nu_n=1.
$$
Tail probability becomes small while the first moment in the tail stays large.

**3. A common second-moment budget with two weak limits.** For $n\ge1$ set
$$
\rho_n=(1-1/n^2)\delta_{(-1)^n}+(1/n^2)\delta_{3n}.
$$
The second moment is $1-1/n^2+9=10-1/n^2\le10$. Integrating the pointwise inequality $R^2\mathbf 1_{\{|x|>R\}}\le x^2$ bounds the tail probability by $10/R^2$ for every $n$. To make the tail smaller than $1/200=0.005$, take $R=50$. The bound is $10/2500=1/250=0.004$, so the common interval $[-50,50]$ carries at least $249/250$ of every probability. In fact the tail vanishes for $n\le16$, and its largest value for $n\ge17$ is $1/289$. The estimate holds for the entire sequence.

For a fixed parity, write $s=(-1)^n$. Against every bounded continuous $f$, the error from the probability $\delta_s$ is
$$
\left|\int f\,d\rho_n-f(s)\right|
=\frac{|f(3n)-f(s)|}{n^2}\le \frac{2\|f\|_\infty}{n^2}.
$$
The even terms converge weakly to $\delta_1$, and the odd terms to $\delta_{-1}$. The bounded continuous test $x\mapsto x/(1+|x|)$ has values $1/2$ and $-1/2$ at those two atoms, so the full sequence has no weak limit. Here the first absolute moment is $1-1/n^2+3/n\to1$ for both parities. The uniform bound on the first absolute moment in the tail is $10/R$, because $|x|\le x^2/R$ on $\{|x|>R\}$. This additional estimate uses the second moment.

## Definitions

All probabilities in the theorem are Borel probabilities on $\mathbb R$ with its usual topology. Write $C_b(\mathbb R)$ for the bounded continuous real functions and $C_c(\mathbb R)$ for the continuous real functions of compact support. Weak convergence $\mu_n\Rightarrow\mu$ means
$$
\int f\,d\mu_n\longrightarrow \int f\,d\mu\qquad(f\in C_b(\mathbb R)).
$$
Vague convergence in Example 1 is convergence against $C_c(\mathbb R)$ to a measure finite on compact sets. Every weakly convergent probability sequence converges vaguely to the same limit.

The sequence is **uniformly tight** if for every $\epsilon>0$ there is a compact $K\subset\mathbb R$ with $\mu_n(\mathbb R\setminus K)<\epsilon$ for every $n$. Equivalently,
$$
\lim_{R\to\infty}\sup_n \mu_n(\{|x|>R\})=0.
$$
Each compact subset of $\mathbb R$ is bounded, and each closed bounded interval $[-R,R]$ is compact by Heine–Borel. These two facts give the equivalence (use tolerance $\epsilon/2$ when passing from pointwise strict inequalities to a supremum). For a single probability $\mu$, continuity from below gives $\mu([-R,R])\to1$.

Write $F_\mu(x)=\mu((-\infty,x])$ for the cumulative distribution function. It is nondecreasing and right-continuous by continuity from above on decreasing half-lines. Continuity of measure on half-lines also gives $F_\mu(-\infty)=0$ and $F_\mu(+\infty)=1$. We use the Lebesgue–Stieltjes construction as a named input. For a nondecreasing right-continuous $F$ with these endpoint values it supplies a Borel probability $\mu$ with $F_\mu=F$. In the construction $\mu((a,b])=F(b)-F(a)$ and the total mass is $F(+\infty)-F(-\infty)$. The half-lines generate the Borel sigma algebra and form a class closed under finite intersections, so equality there determines a probability. [Fixed Stieltjes declarations and classical references](../sources/SOURCES.md#ch12-real-line-tightness-sources)

## Lemma. Rational limits and right continuity

For any sequence of distribution functions $F_n$, there is a subsequence $F_{n_k}$ and a nondecreasing right-continuous $F:\mathbb R\to[0,1]$ such that $F_{n_k}(x)\to F(x)$ at every continuity point of $F$. Under uniform tightness of the original probabilities, $F(-\infty)=0$ and $F(+\infty)=1$.

**Proof.** Enumerate $\mathbb Q$ as $q_1,q_2,\ldots$. Put $N_0=\mathbb N_{\ge1}$. At step $j$, use compactness of $[0,1]$ to choose an infinite $N_j\subset N_{j-1}$ along whose increasing enumeration $F_n(q_j)$ converges. Choose $n_k\in N_k$ strictly greater than $n_{k-1}$, starting with any $n_1\in N_1$. For fixed $j$, all $n_k$ with $k\ge j$ belong to $N_j$. Hence the limits $G(q)=\lim_k F_{n_k}(q)$ exist for all rationals. They are nondecreasing in $q$ by passage to the limit.

Define
$$
F(x)=\inf_{\substack{q\in\mathbb Q\\q>x}}G(q).
$$
The defining sets are nonempty, the infimum is in $[0,1]$, and $F$ is nondecreasing. For $\eta>0$ choose a rational $q>x$ with $G(q)<F(x)+\eta$. For $x\le y<q$ we have $F(x)\le F(y)\le G(q)<F(x)+\eta$. This proves right continuity.

For every $q>x$, monotonicity of each $F_{n_k}$ gives $\limsup_k F_{n_k}(x)\le G(q)$, and taking the infimum gives the upper bound $F(x)$. For any real $y<x$ take a rational $r$ with $y<r<x$. Then
$$
F(y)\le G(r)\le\liminf_k F_{n_k}(x).
$$
Taking the supremum over $y<x$ gives the lower bound $F(x-)=\sup_{y<x}F(y)$. The bounds coincide at a continuity point of $F$. This argument allows $G(q)$ to differ from $F(q)$ at rational jumps.

For the endpoint limits, choose $R>0$ with $\mu_n(\{|x|>R\})<\epsilon$ for all $n$. For rational $q<-R$ the half-line $(-\infty,q]$ lies in the tail, so $G(q)\le\epsilon$. For $q>R$, the half-line contains $[-R,R]$, so $G(q)\ge1-\epsilon$. If $x<-R$, a rational between $x$ and $-R$ gives $0\le F(x)\le\epsilon$. If $x>R$, every rational above $x$ gives $1-\epsilon\le F(x)\le1$. Arbitrarily small $\epsilon$ gives the two endpoint limits. $\square$

## Lemma. From CDF continuity points to bounded continuous tests

Suppose $\mu_n,\mu$ are Borel probabilities and $F_{\mu_n}(x)\to F_\mu(x)$ at every continuity point of $F_\mu$. Then $\mu_n\Rightarrow\mu$.

**Proof.** The jump of $F_\mu$ at $x$ is $\mu(\{x\})$, since the half-lines with right endpoints increasing to $x$ from below exhaust $(-\infty,x)$. For each integer $j\ge1$, at most $j$ atoms have mass at least $1/j$. Every discontinuity is a positive jump by right continuity, so the continuity points are dense.

Take $f\in C_b(\mathbb R)$, $M=\|f\|_\infty$ and an error tolerance $\epsilon>0$. If $M=0$ the integral is zero. Otherwise put $\eta=\epsilon/(8M)$. Choose continuity points $a<b$ so far out that
$$
T=F_\mu(a)+1-F_\mu(b)<\eta .
$$
The expression is the total mass off $(a,b]$. Its analogue $T_n=F_{\mu_n}(a)+1-F_{\mu_n}(b)$ converges to $T$, so eventually $T_n<2\eta$. These tails together contribute at most $M(T+T_n)<3\epsilon/8$ to the integral difference.

Uniform continuity on $[a,b]$ gives $\delta>0$ such that distances smaller than $\delta$ give oscillation at most $\epsilon/8$. Choose a finite partition $a=t_0<t_1<\cdots<t_m=b$ of mesh smaller than $\delta$, with every endpoint a continuity point of $F_\mu$. For instance, start with a finite equal mesh smaller than $\delta/2$ and perturb each interior point by less than one quarter of the mesh to a continuity point. The step function $s=f(t_i)$ on $(t_{i-1},t_i]$ approximates $f$ there within $\epsilon/8$. For either probability the error over $(a,b]$ is at most $\epsilon/8$, since the interval has mass at most one. For these step integrals the absolute difference is at most
$$
\sum_{i=1}^m |f(t_i)|
\left|\big(F_{\mu_n}(t_i)-F_{\mu_n}(t_{i-1})\big)
      -\big(F_\mu(t_i)-F_\mu(t_{i-1})\big)\right|.
$$
Each term tends to zero, so eventually the sum is less than $\epsilon/4$. The combined error is less than $(3/8+1/4+1/4)\epsilon<\epsilon$. This proves weak convergence for the chosen $f$ and hence for every bounded continuous test. $\square$

## Theorem. The real-line subsequence criterion

A sequence of Borel probabilities on $\mathbb R$ is uniformly tight if and only if every subsequence has a further subsequence converging weakly to a Borel probability on $\mathbb R$.

**Proof, forward direction.** Every subsequence inherits the same compact tail bounds. Apply rational selection to that subsequence. The two endpoint limits identify its right-continuous candidate $F$ as the distribution function of a Borel probability by the Stieltjes construction. The continuous-point lemma gives weak convergence of the selected subsequence to that probability.

**Proof, converse direction.** First suppose $\lambda_i\Rightarrow\lambda$. Given $0<\epsilon<1$, choose $R>0$ with $\lambda((-R,R))>1-\epsilon/2$ by continuity from below. Use the open-set direction of Portmanteau on $\mathbb R$:
$$
\liminf_i\lambda_i((-R,R))\ge \lambda((-R,R))>1-\epsilon/2 .
$$
Eventually $\lambda_i((-R,R))>1-\epsilon$. For each of the finitely many earlier probabilities choose a radius with exterior mass less than $\epsilon$. Enlarge $R$ to the maximum of these radii and $R$. The resulting closed interval is compact and works for every term. Tolerances $\epsilon\ge1$ follow by taking a smaller one. [Real-line Portmanteau source](../sources/SOURCES.md#ch12-real-line-tightness-sources)

Now suppose the original sequence fails uniform tightness. Some $\epsilon_0>0$ satisfies the following property: for every $R>0$ there is $n$ with $\mu_n(\{|x|>R\})\ge\epsilon_0$. Set $n_0=0$. At stage $j$, take $R_j\ge j$ sufficiently large that every index $n\le n_{j-1}$ has tail smaller than $\epsilon_0$ off $[-R_j,R_j]$. The finite prefix admits such a radius by continuity from below for each probability. The failure property then gives $n_j>n_{j-1}$ with
$$
\mu_{n_j}(\{|x|>R_j\})\ge\epsilon_0.
$$
For any fixed $R$, every term with $j\ge R$ has tail at least $\epsilon_0$ off $[-R,R]$. Thus no further subsequence of $(\mu_{n_j})$ is uniformly tight, whereas any weakly convergent sequence of probabilities is uniformly tight by the preceding paragraph. This contradicts the subsequence hypothesis. $\square$

## Notes on the hypotheses and sources

**Compact domain and tails.** On a compact metric domain one uses $K=X$ for all tolerances, the constant $1$ has compact support, and every continuous real test is bounded. The already published compact-domain theorem gives the subsequence there via dense tests and RealRMK. On $\mathbb R$ the constant $1$ is still a weak test, and the rational limits need the two tail bounds before they can represent a probability. The Helly argument uses the order on $\mathbb R$ and compactness of the scalar interval $[0,1]$. Its use of compactness on the domain is local, on [bounded closed intervals](03-real-order-interval-compactness.md#which-real-subsets-are-compact). [Compact-domain theorem and RealRMK](12-weak-sequential-compactness-of-probabilities.md) · [Compact metric Portmanteau](12-compact-metric-portmanteau.md) · [Arzelà–Ascoli for functions](ARZELA_ASCOLI_AND_INDEFINITE_INTEGRAL_COMPACTNESS_TEXTBOOK_EN.md)

**Moment bounds.** If $\sup_n\int |x|^p\,d\mu_n\le C<\infty$ for $p>0$, Markov gives $\mu_n(\{|x|>R\})\le C/R^p$ by integration of $R^p\mathbf 1_{\{|x|>R\}}\le |x|^p$. Any $R>\max\{1,(C/\epsilon)^{1/p}\}$ works for tolerance $\epsilon$. With weak convergence, passing an unbounded moment through the limit requires control of the corresponding tail integrals. For example, if $p>q>0$, then
$$
\int_{\{|x|>R\}}|x|^q\,d\mu_n\le C R^{q-p}.
$$
The limit probability has the same $p$-moment bound by applying weak convergence to $\min(|x|^p,L)$ and then monotone convergence as $L\to\infty$. The bounded continuous test $\min(|x|^q,R^q)$ gives convergence at fixed $R$. For each measure the truncation error is bounded by its $q$-moment in the tail, so the two errors together are at most $2CR^{q-p}$. Letting $R\to\infty$ proves convergence of the $q$-th absolute moments. Example 2 shows why the same argument cannot use just a common bound at the very order $q$ being tested.

**The A2 input. [Lean, read]** A2's `Gelf.gelf` closes the commutative operator range and chooses its weak-dual character space as $S$. The `Gelf` interface in `OneStepOf.lean` supplies compactness and Hausdorff separation for $S$. The consumer `P.spec` uses that same $S$, installs its Borel structure and obtains one finite regular measure from the positive functional of a chosen vector $w$. Its total mass is $\|w\|^2$ by the constant-one identity. The compact Hausdorff character space and the fixed-vector measure are the objects supplied by those declarations. [A2 declarations and read boundaries](../sources/SOURCES.md#ch12-real-line-tightness-sources)

**The formal comparison. [Lean, read]** At the fixed Mathlib commit, `ProbabilityMeasure` inherits the weak topology from finite measures, which pair with bounded continuous nonnegative tests. Its real-test convergence theorem gives precisely the tests used here. `ProbabilityTheory.cdf` and `StieltjesFunction.measure` recover a real probability and its distribution function using the endpoint normalizations. Mathlib also has general Prokhorov declarations about compact closure and tightness. The rational diagonal extraction and the real-line proof above belong to classical probability theory. [Pinned declaration map](../sources/SOURCES.md#ch12-real-line-tightness-sources)
