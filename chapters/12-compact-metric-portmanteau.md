# The Portmanteau theorem on a compact metric space

**Chapter 12 · Companion to weak-star evaluation**

## Motivation

For a Borel probability measure $\nu$ on a compact metric space $X$, integration gives a positive normalized functional $L_\nu$ on the real Banach space $C(X,\mathbb R)$ with the supremum norm. Indeed, $L_\nu(f)=\int_X f\,d\nu$, $L_\nu(1)=1$, and $|L_\nu(f)|\le\|f\|_\infty$. Testing $1$ shows that its norm is one. Convergence of $L_{\mu_n}(f)$ for every fixed $f$ to $L_\mu(f)$ is precisely weak-star convergence of these functionals. The preceding Banach–Alaoglu and Hahn–Banach chapters provide the dual-ball and norming context. Here the limit $\mu$ is given, and we ask what these evaluations say about events. [Weak-star compactness](https://li-hongmin.github.io/amazing-riemann-hypothesis/chapters/12-weak-star-dual-ball-compactness.html) · [Hahn–Banach extension](https://li-hongmin.github.io/amazing-riemann-hypothesis/chapters/12-real-complex-hahn-banach.html)

For a Borel set $A$, its probability is the integral of $\mathbf 1_A$. At a boundary point, every neighborhood meets both $A$ and its complement, so the indicator is discontinuous there. Continuous tests can fail to distinguish mass approaching the same boundary from different sides. The Portmanteau theorem gives bounds using the interior and closure and identifies the events for which these bounds force convergence.

The [weak sequential compactness companion](12-weak-sequential-compactness-of-probabilities.md) constructs a candidate limit after passing to a subsequence.

## Two worked examples

**A point mass approaching the origin.** On $X=[0,1]$ let $\mu_n=\delta_{1/n}$ for $n\ge1$ and $\mu=\delta_0$. For $f\in C([0,1],\mathbb R)$ define $\omega_f(r)=\sup\{|f(x)-f(y)|:x,y\in[0,1],\ |x-y|\le r\}$. Uniform continuity gives $\omega_f(r)\to0$ as $r\downarrow0$. The integration error is
$$
\left|\int f\,d\mu_n-\int f\,d\mu\right|
=|f(1/n)-f(0)|\le\omega_f(1/n).
$$
For a test with Lipschitz constant $L$ this is at most $L/n$. The test $f(x)=x$ has error exactly $1/n$.

For the closed set $F=\{0\}$, $\mu_n(F)=0$ for every $n$ and $\mu(F)=1$. For the relatively open set $U=(0,1]$, $\mu_n(U)=1$ and $\mu(U)=0$. Both boundaries are $\{0\}$ in $X$ and carry limit mass one. For a Borel $A$ with $0\notin\partial A$, some neighborhood of $0$ is contained in $A$ or in its complement. Hence $\mu_n(A)=\mu(A)$ for all sufficiently large $n$. This gives the continuity-set conclusion directly in this example.

**Equally spaced empirical measures.** On the same $X$ take the right endpoints $k/n$, $1\le k\le n$, and let $\nu_n=n^{-1}\sum_{k=1}^n\delta_{k/n}$. Write $\lambda$ for Lebesgue probability on $[0,1]$. The cells $((k-1)/n,k/n]$ partition $(0,1]$, and $\lambda(\{0\})=0$. Thus
$$
\begin{aligned}
\left|\int f\,d\nu_n-\int f\,d\lambda\right|
&=\left|\sum_{k=1}^n\int_{(k-1)/n}^{k/n}\bigl(f(k/n)-f(x)\bigr)\,dx\right|\\
&\le \omega_f(1/n).
\end{aligned}
$$
For an $L$-Lipschitz test, the integral on each cell of the absolute difference is at most $\int_{(k-1)/n}^{k/n}L(k/n-x)\,dx=L/(2n^2)$, so the total error is at most $L/(2n)$. For $f(x)=x$ the grid average is $(n+1)/(2n)$ and the Lebesgue integral is $1/2$, attaining the bound.

For $0\le a<b\le1$, the grid probability of $(a,b]$ is $(\lfloor nb\rfloor-\lfloor na\rfloor)/n$, whose difference from $b-a$ has absolute value less than $1/n$. The boundary lies in $\{a,b\}$ and has Lebesgue measure zero. In contrast, the Borel set $D=\mathbb Q\cap[0,1]$ contains every grid point, so $\nu_n(D)=1$, while $\lambda(D)=0$ by countability. Both $D$ and its complement are dense in $X$, so $\partial D=X$ and $\lambda(\partial D)=1$. This failure occurs with an atomless limit.

## Definitions and statement

Fix a compact metric space $(X,d)$, its Borel sigma algebra, and Borel probabilities $\mu_n$ and $\mu$. All interiors, closures and boundaries are relative to $X$. Write $A^\circ$ for the interior, $\overline A$ for the closure and $\partial A=\overline A\setminus A^\circ$. A **$\mu$-continuity set** is a Borel $A$ with $\mu(\partial A)=0$. All real-valued continuous functions on $X$ are bounded.

**Theorem (Portmanteau, compact metric case). [Paper]** The following conditions are equivalent. [Classical references and pinned declaration map](https://li-hongmin.github.io/amazing-riemann-hypothesis/sources/SOURCES.html#ch12-compact-metric-portmanteau-sources)

1. **Continuous tests (T).** For every bounded continuous $f:X\to\mathbb R$, $\int f\,d\mu_n\to\int f\,d\mu$. Write $\mu_n\Rightarrow\mu$.
2. **Closed sets (C).** For every closed $F\subseteq X$, $\limsup_n\mu_n(F)\le\mu(F)$.
3. **Open sets (O).** For every open $U\subseteq X$, $\mu(U)\le\liminf_n\mu_n(U)$.
4. **Continuity sets (B).** For every $\mu$-continuity set $A$, $\mu_n(A)\to\mu(A)$.

Under these conditions, every nonnegative lower semicontinuous $g:X\to[0,\infty]$ satisfies
$$
\int_X g\,d\mu\le\liminf_{n\to\infty}\int_X g\,d\mu_n.
$$
A function with these values is lower semicontinuous if $\{x:g(x)>t\}$ is open for every real $t$. In the inequality all integrals and the liminf are taken in $[0,\infty]$.

## Distance and layer-set lemmas

**Lemma 1 (continuous majorants of a closed indicator).** For a nonempty closed $F$ put $d_F(x)=\inf_{y\in F}d(x,y)$ and $p_m(x)=\max\{0,1-m d_F(x)\}$ for integers $m\ge1$. Then $\mathbf 1_F\le p_m\le1$, the $p_m$ are continuous, and $p_m$ decreases pointwise to $\mathbf 1_F$.

**Proof.** The triangle inequality gives $d_F(x)\le d(x,z)+d_F(z)$ and the reverse estimate with $x,z$ exchanged. Thus $d_F$ is $1$-Lipschitz. Its zero set is $F$ by closedness. On $F$ all the $p_m$ equal one, and off $F$ the positive distance makes them eventually zero. For $F=\varnothing$ take all $p_m=0$. The complement construction $1-p_m$ gives increasing continuous minorants of $\mathbf 1_{X\setminus F}$. $\square$

**Lemma 2 (closed sets have arbitrarily small open continuity neighborhoods).** For nonempty closed $F$ there are radii $r_j>0$ decreasing to zero for which $F_{r_j}=\{x:d_F(x)<r_j\}$ are $\mu$-continuity sets and $\mu(F_{r_j})\downarrow\mu(F)$.

**Proof.** The boundary of $F_r$ lies in $\{d_F=r\}$ because the strict sublevel and strict superlevel are open and lie on opposite sides. The level sets are closed and pairwise disjoint. For each integer $k\ge1$, at most $k$ levels have measure at least $1/k$ by finite additivity and total mass one. Every positive-mass level occurs for some $k$, so the exceptional radii form a countable set. Choose $r_1\in(0,1)$ outside it, then $r_{j+1}\in(0,\min(r_j,1/(j+1)))$ outside it. The open sets decrease to the zero set of $d_F$. Continuity from above for the finite measure $\mu$ gives the limit. $\square$

**Lemma 3 (layer sets for bounded nonnegative functions).** For a Borel function $0\le h\le M<\infty$ and a Borel probability $\nu$,
$$
\int_X h\,d\nu=\int_0^M\nu\{x:h(x)>t\}\,dt .
$$

**Proof.** For each $x$, the set of $t\in[0,M]$ for which $t<h(x)$ has length $h(x)$. Its indicator is jointly measurable because $(x,t)\mapsto h(x)-t$ is measurable on the product. Tonelli interchanges the integrals of this nonnegative indicator. The tail function of $t$ is decreasing and therefore measurable. $\square$

## Proof of the theorem

**(T) implies (C).** Fix $m$ in Lemma 1. For every $n$, $\mu_n(F)\le\int p_m\,d\mu_n$. Test convergence gives
$$
\limsup_n\mu_n(F)\le\int p_m\,d\mu .
$$
Now let $m\to\infty$. Dominated convergence applies to $p_m$ under the fixed measure $\mu$, with the integrable bound $1$. The right side tends to $\mu(F)$. The order matters. Test convergence applies first with $m$ fixed, and integration of the pointwise limit occurs afterward under one measure.

**(C) and (O) are equivalent.** For the complementary pair $U=X\setminus F$, each measure gives $\mu_n(U)=1-\mu_n(F)$ and $\mu(U)=1-\mu(F)$. Taking $\liminf_n\mu_n(U)=1-\limsup_n\mu_n(F)$ proves both directions.

**(C) and (O) imply (B).** Monotonicity on $A^\circ\subseteq A\subseteq\overline A$ gives the full sandwich for every Borel $A$:
$$
\mu(A^\circ)\le\liminf_n\mu_n(A)\le\limsup_n\mu_n(A)\le\mu(\overline A).
$$
The difference of the two endpoints is $\mu(\partial A)$. If it is zero, both endpoints equal $\mu(A)$.

**(B) implies (C).** The empty closed set is immediate. For nonempty closed $F$ take the neighborhoods in Lemma 2. For each fixed $j$,
$$
\limsup_n\mu_n(F)\le\lim_n\mu_n(F_{r_j})=\mu(F_{r_j}).
$$
Let $j\to\infty$ for the required bound. In particular, the sets used for (B) can have null boundary even when $F$ itself has positive boundary mass.

**(O) gives the lower semicontinuous integral bound.** First take $0\le h\le M$ lower semicontinuous. For every $t$, the set $\{h>t\}$ is open. Apply (O) at that level, then use Lemma 3 and Fatou's lemma on the fixed Lebesgue measure in the $t$ variable:
$$
\begin{aligned}
\int h\,d\mu
&=\int_0^M\mu\{h>t\}\,dt\\
&\le\int_0^M\liminf_n\mu_n\{h>t\}\,dt\\
&\le\liminf_n\int_0^M\mu_n\{h>t\}\,dt
=\liminf_n\int h\,d\mu_n .
\end{aligned}
$$
For general $g$ set $g_m=\min(g,m)$. For $t<m$, $\{g_m>t\}=\{g>t\}$, and for $t\ge m$ this set is empty. Thus each truncation is bounded, Borel and lower semicontinuous. Its lower bound and $g_m\le g$ give
$$
\int g_m\,d\mu\le\liminf_n\int g_m\,d\mu_n
\le\liminf_n\int g\,d\mu_n .
$$
By monotone convergence under $\mu$, the left sides increase to $\int g\,d\mu$. If that integral is infinite, the right side must be infinite as well.

**(O) implies (T).** Given a bounded real continuous $f$, put $M=\|f\|_\infty$, $a_n=\int f\,d\mu_n$ and $a=\int f\,d\mu$. The continuous tests $M+f$ and $M-f$ are nonnegative and lower semicontinuous. Since all measures have total mass one, the integral bound applied to them gives $M+a\le M+\liminf_n a_n$ and $M-a\le M-\limsup_n a_n$. Therefore $a_n\to a$. This closes the cycle. $\square$

## Reading notes and hypothesis boundaries

**Fixed tests and moving measures.** Setwise convergence means convergence of probabilities for every fixed Borel set. It implies (B) and hence (T). The examples show the reverse fails. Even the pointwise convergence of bounded continuous approximations does not justify a diagonal limit against moving measures. For $F=\{0\}$ in the point-mass example, $p_m(1/n)=\max(0,1-m/n)$. With $m=n$ the values stay zero, while for each fixed $m$ they tend to one. A fixed-measure dominated convergence theorem leaves this diagonal uncontrolled. Positive boundary mass permits failure and supplies no verdict on a particular sequence. For the constant sequence $\mu_n=\mu$, every Borel probability is constant.

**Scope of the hypotheses.** The metric supplies distance cutoffs and collars. Compactness makes every continuous real test bounded and gives the sup norm context and uniform moduli in the examples. All measures are Borel probabilities on the same $X$. Borel measurability gives meaning to the event probabilities and integrals. Equal mass supplies the complement and constant-shift identities. If mass is allowed to vary, even (O) alone can hold for $\mu_n=2\delta_0$ and $\mu=\delta_0$ while the constant test $1$ fails. Positivity is used for monotonicity and Tonelli. Extended nonnegative integrals are essential for unbounded $g$. For instance, $g(0)=0$ and $g(x)=1/x$ for $x>0$ on $[0,1]$ is lower semicontinuous, and in the point-mass example its integrals are $n$ against $\mu_n$ and zero against $\mu$. One-sided control is the general conclusion for such tests.

**Two uses of evaluation. [Lean, read]** In A2's `PeakTraceBoundHolds.finite_cover`, the characters of the norm closure of the original star subalgebra inherit the weak-star topology. Evaluation at its element $a$ is $\phi\mapsto\phi(a)$. Norm thresholds make a closed set and an open cover, and character-space compactness supplies a finite subcover. In `Gelf.gelf`, the characters of the closed commutative operator algebra serve as the compact domain for the Gelfand transform. A probability on a compact metric space instead evaluates a continuous function by integration. The shared idea is pointwise convergence of functional evaluations. The A2 bodies use character-space topology and the Gelfand interfaces, and Portmanteau supplies the classical measure companion. [A2 and Mathlib source locations](https://li-hongmin.github.io/amazing-riemann-hypothesis/sources/SOURCES.html#ch12-compact-metric-portmanteau-sources)

**Positive functionals.** Riesz representation identifies the positive normalized functionals on $C(X,\mathbb R)$ with Borel probabilities in this compact metric setting. The proof here needs only the forward construction $\nu\mapsto L_\nu$ and the prescribed limit. Chapter 9 supplies another example. Its normalized peak densities on the compact cube converge on continuous tests to evaluation at the peak. Consequently their probabilities converge on every Borel set whose relative boundary misses the peak. [Chapter 9 Herglotz companion](https://li-hongmin.github.io/amazing-riemann-hypothesis/chapters/09-herglotz-lattice-samples.html)

**Reading the formal comparison.** The pinned Mathlib proof uses bounded continuous functions and a weak topology induced via finite measures and evaluations on nonnegative tests. Its declarations prove each of the four equivalence links, with sequence or filter hypotheses as specified in the source register. The integral liminf declaration used there takes a continuous nonnegative real-valued test. The lower semicontinuous extended-valued version above follows in this textbook by open superlevels and monotone truncation. [Pinned declaration map](https://li-hongmin.github.io/amazing-riemann-hypothesis/sources/SOURCES.html#ch12-compact-metric-portmanteau-sources)
