# Weak sequential compactness of probability measures

**Chapter 12 · Compact metric spaces**

## Motivation

The compact metric Portmanteau theorem starts with a candidate limit probability. Where can that candidate come from? Each probability gives a bounded scalar answer to every continuous test. To construct a limit, we first make countably many answers converge along one subsequence. A uniform estimate then gives an answer to every continuous test, and Riesz–Markov turns those answers into a Borel probability measure. [Portmanteau with a prescribed limit](https://li-hongmin.github.io/amazing-riemann-hypothesis/chapters/12-compact-metric-portmanteau.html)

## Two worked examples

**Three atoms and two subsequences.** Let $X=\{a,b,c\}$ with the discrete metric. For $n\ge4$ set $p_n=1/4$ for even $n$ and $p_n=1/2$ for odd $n$, and take
$$
\mu_n=p_n\delta_a+(1-p_n-1/n)\delta_b+(1/n)\delta_c.
$$
The coefficients are nonnegative and sum to one. For $p\in\{1/4,1/2\}$ define $\mu^{(p)}=p\delta_a+(1-p)\delta_b$. When $p_n=p$, every test $f$ satisfies
$$
\int_X f\,d\mu_n-\int_X f\,d\mu^{(p)}=\frac{f(c)-f(b)}{n},
\qquad
\left|\frac{f(c)-f(b)}{n}\right|\le\frac{2\|f\|_\infty}{n}.
$$
Thus the even and odd subsequences converge to $\mu^{(1/4)}$ and $\mu^{(1/2)}$, respectively. The test $\mathbf 1_{\{a\}}$ is continuous and has values $1/4$ and $1/2$ on the respective sequences of integrals. It rules out convergence of the full sequence and forces any weakly convergent subsequence to be eventually of one parity. Every event $A\subseteq X$ has empty boundary, and the exact event error on a fixed parity is $(\mathbf 1_A(c)-\mathbf 1_A(b))/n$. For the three coordinate tests ordered as $a,b,c$, the weighted three-term truncated sum with weights $2^{-1},2^{-2},2^{-3}$ is $3/(8n)$ for the distance to the corresponding limit. These three coordinates already determine a measure on $X$.

**Midpoint grids on two subintervals.** Let $X=[0,1]$. For $n\ge1$ put $a_n=1$ on even indices and $a_n=1/2$ on odd indices. Let $\mu_n=n^{-1}\sum_{j=1}^{n}\delta_{x_{j,n}}$ at the midpoints $x_{j,n}=a_n(j-1/2)/n$. For a fixed parity write $a=a_n$, $h=a/n$, and let $\lambda_a$ be normalized length on $[0,a]$ as a measure on $X$. For every continuous $f$ the error is
$$
\int_X f\,d\mu_n-\int_X f\,d\lambda_a
=\frac1a\sum_{j=1}^n \int_{(j-1)h}^{jh}\bigl(f(x_{j,n})-f(x)\bigr)\,dx.
$$
The absolute error is at most $\omega_f(h/2)$, where $\omega_f(r)=\sup_{|x-y|\le r}|f(x)-f(y)|$ on $X$. Uniform continuity sends this bound to zero. For an $L$-Lipschitz $f$, the integral of $L|x-x_{j,n}|$ on one cell is $Lh^2/4$, so the total error is at most $La/(4n)$. For $f(x)=x^2$, expanding about each midpoint gives mean cell value $x_{j,n}^2+h^2/12$. The grid average is therefore $a^2/3-a^2/(12n^2)$ and the limit is $a^2/3$. For $f(x)=x$, the mean is exactly $a/2$ for every $n$, so the full sequence has no weak limit and any convergent subsequence is eventually of one parity. The event $[0,1/2]$ is a continuity set for both limits. The even grids have exactly $n/2$ points there and the odd grids have all $n$, giving the two limit probabilities $1/2$ and $1$.

## Definitions

Let $(X,d)$ be a nonempty compact metric space with its Borel sigma algebra. Write $\mathcal P(X)$ for its Borel probabilities and $I_\nu(f)=\int_X f\,d\nu$ for $f\in C(X,\mathbb R)$. The **weak topology** on $\mathcal P(X)$ is the coarsest topology making $\nu\mapsto I_\nu(f)$ continuous for every $f$. Thus $\mu_n\Rightarrow\mu$ means $I_{\mu_n}(f)\to I_\mu(f)$ for every continuous real $f$. Compactness makes every such $f$ bounded. For every $\nu\in\mathcal P(X)$,
$$
|I_\nu(f)|\le \|f\|_\infty,\qquad I_\nu(1)=1,\qquad I_\nu(f)\ge0\quad(f\ge0).
$$
In particular, $I_\nu$ has operator norm one.

## A countable dense family of tests

**Lemma.** There is a countable uniformly dense family in $C(X,\mathbb R)$ that includes $1$.

**Proof.** For each $m\ge1$ take centers $x_{m,1},\ldots,x_{m,k_m}$ whose open balls of radius $1/m$ cover $X$. Put
$$
b_{m,i}(x)=\max\{0,1/m-d(x,x_{m,i})\},
\qquad
w_{m,i}(x)=\frac{b_{m,i}(x)}{\sum_{j=1}^{k_m}b_{m,j}(x)}.
$$
The denominator is positive at each point. The weights are continuous, sum to one, and $w_{m,i}(x)>0$ implies $d(x,x_{m,i})<1/m$. Take all functions $\sum_{i=1}^{k_m}q_iw_{m,i}$ with $q_i\in\mathbb Q$, over all $m$. This countable union contains $1$ by taking every $q_i=1$. For any $f$ and $\epsilon>0$, uniform continuity gives an $m$ with $|f(x)-f(y)|<\epsilon/2$ when $d(x,y)<1/m$. Choose each $q_i$ within $\epsilon/2$ of $f(x_{m,i})$. At each $x$ the error is bounded by the weighted sum of these two errors, so the supremum is at most $\epsilon$. Using an arbitrarily smaller tolerance proves density. $\square$

## A single subsequence and its representing measure

**Theorem.** Every sequence $(\mu_n)$ in $\mathcal P(X)$ admits a strictly increasing sequence $(n_k)$ and a Borel probability $\mu$ such that $\mu_{n_k}\Rightarrow\mu$. For a chosen convergent subsequence the limit is unique.

**Proof.** Enumerate the family in the lemma as $(f_j)_{j\ge1}$. Start with all indices. At stage $j$ retain an infinite subset $N_j$ of the preceding indices on which $I_{\mu_n}(f_j)$ converges, using Bolzano–Weierstrass on the bounded real interval $[-\|f_j\|_\infty,\|f_j\|_\infty]$. Take $n_k$ to be the $k$th smallest element of $N_k$. Since $N_{k+1}\subseteq N_k$, its $(k+1)$st element is strictly greater than the $k$th element of $N_k$. For each fixed $j$, all $n_k$ with $k\ge j$ lie in $N_j$, so every $f_j$ has a limiting integral along this same subsequence. This is the compact-space diagonal argument in Varadhan’s notes. [Varadhan, Chapter 4, pp. 3–4](https://math.nyu.edu/~varadhan/Spring11/topics4.pdf#page=3)

To extend the limits, fix any $f\in C(X,\mathbb R)$. For every $j,k,\ell$,
$$
|I_{\mu_{n_k}}(f)-I_{\mu_{n_\ell}}(f)|
\le 2\|f-f_j\|_\infty
   +|I_{\mu_{n_k}}(f_j)-I_{\mu_{n_\ell}}(f_j)|.
$$
For a prescribed $\epsilon>0$, choose $j$ with $\|f-f_j\|_\infty<\epsilon/4$ and then take $k,\ell$ large enough for the last term to be less than $\epsilon/2$. Completeness of $\mathbb R$ gives a limit $L(f)$. It agrees with the dense-test limits and satisfies $|L(f)|\le\|f\|_\infty$. The bound also forces any continuous extension of those values to agree with $L$. Linearity follows by taking the limit of $I_{\mu_{n_k}}(sf+tg)=sI_{\mu_{n_k}}(f)+tI_{\mu_{n_k}}(g)$ for real $s,t$. The inequalities for $f\ge0$ and the identity for $1$ pass to the limit, so $L$ is positive and $L(1)=1$.

Use the following existence interface of **Riesz–Markov–Kakutani**. A positive real-linear functional on $C_c(X,\mathbb R)$ for a locally compact Hausdorff space with its Borel sigma algebra yields a regular Borel measure whose integral against every test in $C_c(X,\mathbb R)$ equals the functional. Here $X$ is compact Hausdorff, hence locally compact, and the closed support of every continuous test is compact. Thus $C_c(X,\mathbb R)=C(X,\mathbb R)$ in this application. Positivity gives the monotonicity of the linear map required by the pinned interface, since $f\le g$ implies $L(g-f)\ge0$. The corresponding measure is finite on compact $X$, using the finite-on-compacts property or the pinned compact-space finiteness instance. Testing $1$ now gives $\mu(X)=\int_X1\,d\mu=L(1)=1$. For every $f$ the representation gives $\lim_k I_{\mu_{n_k}}(f)=I_\mu(f)$. [Classical representation theorem](https://www.mathematik.uni-muenchen.de/~philip/publications/lectureNotes/philipPeter_FunctionalAnalysis.pdf#page=137) · [Pinned declarations](https://li-hongmin.github.io/amazing-riemann-hypothesis/sources/SOURCES.html#ch12-probability-weak-compactness-sources)

To check uniqueness among all Borel probabilities, suppose $\nu$ also represents the limits. Then $I_\nu(f)=I_\mu(f)$ for all $f$. Apply the existing continuous-to-closed implication of Portmanteau to the constant sequence $\nu,\nu,\ldots$ with limit $\mu$ and then in the opposite order. This gives $\nu(F)=\mu(F)$ for every closed $F$. Closed sets include $X$, are stable under finite intersections and generate the Borel sigma algebra. Finite measure uniqueness on this generating family gives $\nu=\mu$. The argument fixes the subsequence, as the examples show. $\square$

For any subsequence and limit furnished by the theorem, apply the four equivalent Portmanteau conditions to that pair. In particular, probabilities converge on every Borel $A$ with $\mu(\partial A)=0$, and the closed-set upper and open-set lower bounds apply to that same subsequence. The published lower semicontinuous integral bound applies as well. [Compact metric Portmanteau](https://li-hongmin.github.io/amazing-riemann-hypothesis/chapters/12-compact-metric-portmanteau.html)

## A metric and its truncation error

Use the same enumeration and put
$$
D(\mu,\nu)=\sum_{j=1}^{\infty}2^{-j}\min\{1,|I_\mu(f_j)-I_\nu(f_j)|\}.
$$
The map $\nu\mapsto I_\nu$ is injective by the uniqueness argument above, and all its values lie in the dual unit ball. The metric theorem of the Banach–Alaoglu companion applied with radius one identifies this formula with the restriction of its weak-star metric. The weak topology defined here is precisely the topology pulled back by $\nu\mapsto I_\nu$, since both are generated by the same evaluations. Thus $D$ induces the topology itself. [Metric on a dual ball from dense evaluations](https://li-hongmin.github.io/amazing-riemann-hypothesis/chapters/12-weak-star-dual-ball-compactness.html#a-metric-from-one-dense-sequence)

Writing $D_N$ for the first $N$ summands, one has the uniform bound $0\le D-D_N\le 2^{-N}$. If the first $N$ integral differences are all at most $\eta\ge0$, then
$$
D(\mu,\nu)\le (1-2^{-N})\min(1,\eta)+2^{-N}.
$$
Conversely, if $D(\mu,\nu)<2^{-j}\min(1,\eta)$ with $\eta>0$, the $j$th integral difference is less than $\eta$. The approximation estimate $|I_\mu(f)-I_\nu(f)|\le 2\|f-f_j\|_\infty+|I_\mu(f_j)-I_\nu(f_j)|$ then gives control of any fixed $f$. Sequential compactness in this metric also implies compactness.

## Remarks

**What general compactness supplies.** Banach–Alaoglu gives weak-star compactness on the dual ball, so a net there has a convergent subnet. Compactness alone does not give a subsequence of a sequence. The nonseparable example in that companion exhibits the failure. Here the countable dense tests furnish a sequential argument. The Krein–Milman companion concerns extreme-point generation of compact convex sets. The countable selection above uses scalar subsequences and the uniform integral bound. [Banach–Alaoglu and its sequence boundary](https://li-hongmin.github.io/amazing-riemann-hypothesis/chapters/12-weak-star-dual-ball-compactness.html#boundaries-and-reading-notes) · [Krein–Milman](https://li-hongmin.github.io/amazing-riemann-hypothesis/chapters/12-compact-convex-faces-and-extreme-point-generation.html)

**Escape of mass on the real line.** On $\mathbb R$ the probabilities $\delta_n$ have integral tending to zero against each compactly supported continuous test. Suppose some subsequence converges on all bounded continuous tests to a probability $\mu$. For each integer $m\ge1$, the continuous cutoff $\chi_m(x)=\min\{1,\max\{0,m+1-|x|\}\}$ has compact support and equals one on $[-m,m]$. Its limiting integral is zero, implying $\mu([-m,m])=0$. Continuity from below gives $\mu(\mathbb R)=0$. But the bounded continuous test $1$ has integral one for every $\delta_n$ and forces $\mu(\mathbb R)=1$. Hence there is no such subsequence. On compact $X$, the test $1$ itself has compact support and fixes total mass in the representation step.

**Where the formal sources enter.** In A2, `PeakTraceBoundHolds.finite_cover` takes a finite subcover of a closed threshold set of characters of an algebra closure. Gelfand factorization in `PositiveMeasureNorms/Gelf.lean` supplies a compact Hausdorff character space. Its spectral consumer fixes a vector and uses a single finite regular representing measure, via the real positive functional in `Specmeas.lean`. Compactness there is a property of the character domain, and the real representation calls give the measure for that vector. The compact metric probability theorem here applies to a sequence of measures on a fixed $X$. The pinned Mathlib compactness instance uses ultrafilter limits of bounded integrals, represents the resulting positive linear functional, then passes to the mass-one slice. The [source register](https://li-hongmin.github.io/amazing-riemann-hypothesis/sources/SOURCES.html#ch12-probability-weak-compactness-sources) records the relevant declarations and reading boundaries.

**Status.** [Expository] Classical proof of subsequence existence, metric specialization and worked examples. [Lean, read] The source register identifies the A2 and pinned Mathlib bodies read for their stated roles. Riesz–Markov is used as a named input. [Open] Kernel replay, compiled `Main` reachability and independent review for this companion.
