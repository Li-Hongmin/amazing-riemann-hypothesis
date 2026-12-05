<a id="frechet-kolmogorov-lp"></a>

# Compact sets in $L^p(\mathbb R^d)$: the Fréchet–Kolmogorov–Riesz criterion

On a compact interval, the Arzelà–Ascoli theorem decides which families of continuous functions have compact closure in the supremum norm: bounded and equicontinuous. On $\mathbb R^d$ with an $L^p$ norm two things change. Point values no longer exist, so equicontinuity has to be measured by translating the whole function. The domain is not compact, so mass can escape to infinity. The Fréchet–Kolmogorov–Riesz criterion says that these two replacements, together with boundedness, are exactly what is needed. Throughout, $1\le p<\infty$ and $d\ge1$ are fixed. The criterion is classical analysis supporting the $L^p$, convolution and kernel-operator background of [Chapter 3](03-landau-window-criterion.md#lp-compactness-entry). It is not a step of the Lean proof, and no Riemann hypothesis consumer is claimed for it. [Expository]

The proofs below use, without reproving them, the finite-net lemma of the [Arzelà–Ascoli companion][ascoli-nets], Riesz–Fischer completeness of $L^p$ from [Chapter 2][riesz-fischer], density of compactly supported continuous functions in $L^p$ from [§14.4.2.5][cc-dense], and, for contrast, the [finite-dimensional compactness boundary][riesz-boundary] of Chapter 6. The new material is the compactness criterion itself, its proof with explicit constants, the bounded-domain corollary and the examples.

## Motivation: three ways to fail

Each of the three conditions in the theorem rules out one way for a bounded sequence to have no convergent subsequence.

- **Escape to infinity.** A fixed bump slid along a ray keeps its norm, and any two translates far enough apart have disjoint supports. Their distance stays fixed, so no subsequence is Cauchy.
- **Oscillation.** Multiplying a fixed bump by $e^{2\pi i n x_1}$ keeps both the norm and the support, but the functions stay a fixed distance apart for all $n\ne m$.
- **Unbounded size.** The multiples $n f$ of a single nonzero function have norms tending to infinity.

The first failure is detected by tails, the second by translations, the third by the norm. The theorem says that nothing else can go wrong.

## Notation and statement

<a id="frechet-kolmogorov-lp-definitions"></a>

Lebesgue measure on $\mathbb R^d$ is written $|A|$ or $dx$. The space $L^p=L^p(\mathbb R^d)$ consists of classes of measurable complex functions with $\|f\|_p=(\int|f|^p\,dx)^{1/p}<\infty$. Real-valued functions are a closed subspace, and every statement below holds for them with the same proof. For $h\in\mathbb R^d$ the **translate** is $(\tau_hf)(x)=f(x+h)$. Lebesgue measure is translation invariant, so $\tau_h$ is a linear isometry of $L^p$ and $\tau_h\tau_k=\tau_{h+k}$. We write $|h|$ for the Euclidean norm and $\|h\|_1=\sum_i|h_i|$, so that $|h|\le\|h\|_1\le\sqrt d\,|h|$.

A subset $F$ of a metric space is **relatively compact** if its closure is compact. It is **totally bounded** if for every $\varepsilon>0$ it is covered by finitely many balls of radius $\varepsilon$. The centers may be taken anywhere in the ambient space. If centers outside $F$ give radius $\varepsilon$, then choosing a point of $F$ in each ball that meets $F$ gives centers in $F$ and radius $2\varepsilon$.

For a family $F\subseteq L^p$ consider the three conditions:

- **(B) boundedness:** $\sup_{f\in F}\|f\|_p<\infty$;
- **(T) uniform tails:** $\displaystyle\lim_{R\to\infty}\ \sup_{f\in F}\int_{|x|>R}|f(x)|^p\,dx=0$;
- **(E) uniform translation continuity:** $\displaystyle\lim_{h\to0}\ \sup_{f\in F}\|\tau_hf-f\|_p=0$.

In quantifier form, (T) says: for every $\varepsilon>0$ there is $R$ such that $\int_{|x|>R}|f|^p\le\varepsilon^p$ for every $f\in F$. (E) says: for every $\varepsilon>0$ there is $\rho>0$ such that $\|\tau_hf-f\|_p\le\varepsilon$ for every $f\in F$ and every $h$ with $|h|<\rho$. In both, the radius is chosen before the function.

<a id="frechet-kolmogorov-lp-theorem"></a>

**Theorem (Fréchet–Kolmogorov–Riesz).** Let $1\le p<\infty$, $d\ge1$ and $F\subseteq L^p(\mathbb R^d)$. Then $F$ is relatively compact in $L^p(\mathbb R^d)$ if and only if (B), (T) and (E) hold. [Expository]

## Preliminary lemmas

<a id="frechet-kolmogorov-lp-lemmas"></a>

**Lemma 1 (relative compactness equals total boundedness).** A subset $F$ of the complete metric space $L^p$ is relatively compact if and only if it is totally bounded.

*Proof.* If $\overline F$ is compact, cover it by the open balls of radius $\varepsilon$ centered at its points and extract a finite subcover. Conversely, let $F$ be totally bounded. Cover $F$ by finitely many balls $B(g_j,\varepsilon/2)$. Each point of $\overline F$ is within $\varepsilon/2$ of $F$, hence within $\varepsilon$ of some $g_j$, so $\overline F$ is totally bounded. It is closed in the complete space $L^p$ ([Riesz–Fischer][riesz-fischer]), hence complete. The [finite-net lemma][ascoli-nets] makes a complete totally bounded metric space compact. $\square$

In pinned Mathlib the closure step is `TotallyBounded.closure` ([`Topology/UniformSpace/Cauchy.lean:569–571`][mathlib-closure]), and the compactness step is `isCompact_iff_totallyBounded_isComplete` with its closed-set form `TotallyBounded.isCompact_of_isClosed` ([lines 729–757][mathlib-cauchy]). The metric form of total boundedness is `Metric.totallyBounded_iff`, and `Metric.finite_approx_of_totallyBounded` produces centers inside the set ([`Topology/MetricSpace/Pseudo/Basic.lean:95–123`][mathlib-pseudo]). [Lean, read] for these statements and the short bodies of the closure, metric and closed-set declarations. The ultrafilter proof of `isCompact_iff_totallyBounded_isComplete` is used as a named input [Lean].

**Lemma 2 (one function has small tails and is continuous under translation).** For every $f\in L^p$:

1. $\int_{|x|>R}|f|^p\,dx\to0$ as $R\to\infty$;
2. $\|\tau_hf-f\|_p\to0$ as $h\to0$.

*Proof.* (1) The functions $|f|^p\mathbf 1_{\{|x|>R\}}$ decrease to $0$ pointwise as $R\to\infty$ and are dominated by the integrable $|f|^p$, so dominated convergence applies.

(2) Let $\varepsilon>0$. By [§14.4.2.5][cc-dense] there is a continuous $g$ vanishing outside a ball $B(0,r)$ with $\|f-g\|_p\le\varepsilon$. The source declaration is `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` ([`ContinuousMapDense.lean:135–185`][mathlib-cc]). §14.4.2.5 reads it for $1\le p<\infty$ on locally compact normal spaces, which include $\mathbb R^d$, and specializes its examples to $p=2$. A continuous function with compact support is uniformly continuous. Write $\omega(t)=\sup_{|x-y|\le t}|g(x)-g(y)|$, so that $\omega(t)\to0$ as $t\to0$. For $|h|\le1$ the function $\tau_hg-g$ vanishes outside $B(0,r+1)$ and is bounded by $\omega(|h|)$, hence
$$
\|\tau_hg-g\|_p\le\omega(|h|)\,|B(0,r+1)|^{1/p}.
$$
Since $\tau_h$ is an isometry,
$$
\|\tau_hf-f\|_p\le\|\tau_h(f-g)\|_p+\|\tau_hg-g\|_p+\|g-f\|_p\le2\varepsilon+\omega(|h|)\,|B(0,r+1)|^{1/p},
$$
and the last term is below $\varepsilon$ once $|h|$ is small enough. $\square$

This is Brezis, Lemma 4.3. The same three-term argument is the proof of strong continuity of translations on $L^2(\mathbb R)$ in [§14.4.2.8][strong-cont]. Pinned Mathlib proves the joint continuity of $(f,\phi)\mapsto f\circ\phi$ for measure-preserving continuous maps $\phi$ by a different route, through simple functions and symmetric differences of preimages: `Lp.compMeasurePreserving_continuous` ([`ContinuousCompMeasurePreserving.lean:50–65`][mathlib-comp]). The instance `Lp.instContinuousSMulDomMulAct` and its additive version ([`DomAct/Continuous.lean:53–59`][mathlib-domact]) specialize this to the translation action of $\mathbb R^d$ on $L^p(\mathbb R^d)$, $1\le p<\infty$. [Lean, read]

**Lemma 3 (averaging over a grid of cubes).** Let $s>0$, let $B$ be a half-open box $a+[0,ms)^d$ with $m\ge1$ an integer, and let $Q_1,\dots,Q_N$, $N=m^d$, be the half-open cubes $a+s(k+[0,1)^d)$, $k\in\{0,\dots,m-1\}^d$. They are disjoint, have measure $s^d$, and their union is $B$. For $f\in L^p$ put
$$
Pf=\sum_{j=1}^N\Big(\frac1{s^d}\int_{Q_j}f\Big)\mathbf 1_{Q_j}.
$$
Then $P$ is linear, $\|Pf\|_p\le\|f\mathbf 1_B\|_p\le\|f\|_p$, and
$$
\|f-Pf\|_p^p\le\int_{\mathbb R^d\setminus B}|f|^p\,dx+\frac1{s^d}\int_{(-s,s)^d}\|\tau_hf-f\|_p^p\,dh .
$$

*Proof.* The averages exist because $f$ is integrable on the bounded set $Q_j$ by Hölder's inequality. Write $c_j$ for the average on $Q_j$. Jensen's inequality for the convex function $t\mapsto|t|^p$ and the probability measure $s^{-d}\mathbf 1_{Q_j}\,dz$ gives
$$
|c_j|^p\le\frac1{s^d}\int_{Q_j}|f|^p,\qquad |f(x)-c_j|^p=\Big|\frac1{s^d}\int_{Q_j}(f(x)-f(z))\,dz\Big|^p\le\frac1{s^d}\int_{Q_j}|f(x)-f(z)|^p\,dz .
$$
Multiplying the first by $s^d$ and summing over $j$ gives $\|Pf\|_p^p\le\int_B|f|^p$. For the second, fix a Borel representative of $f$. Then $(x,z)\mapsto|f(x)-f(z)|^p$ is Borel on $\mathbb R^{2d}$ and Tonelli's theorem applies to all the integrals below. Since $Pf=0$ off $B$,
$$
\|f-Pf\|_p^p=\int_{\mathbb R^d\setminus B}|f|^p+\sum_{j}\int_{Q_j}|f(x)-c_j|^p\,dx\le\int_{\mathbb R^d\setminus B}|f|^p+\frac1{s^d}\sum_j\int_{Q_j}\int_{Q_j}|f(x)-f(z)|^p\,dz\,dx .
$$
Substitute $z=x+h$. If $x,z\in Q_j$, every coordinate of $h=z-x$ lies in $(-s,s)$, so $h\in(-s,s)^d$. Dropping the constraint $x+h\in Q_j$ only enlarges a nonnegative integrand. Tonelli then gives
$$
\sum_j\int_{Q_j}\int_{Q_j}|f(x)-f(z)|^p\,dz\,dx\le\int_{(-s,s)^d}\sum_j\int_{Q_j}|f(x+h)-f(x)|^p\,dx\,dh\le\int_{(-s,s)^d}\|\tau_hf-f\|_p^p\,dh .
$$
$\square$

**Lemma 4 (an explicit net in the averaged space).** Keep the notation of Lemma 3. The span $V$ of $\mathbf 1_{Q_1},\dots,\mathbf 1_{Q_N}$ satisfies
$$
\Big\|\sum_jc_j\mathbf 1_{Q_j}\Big\|_p=s^{d/p}\Big(\sum_j|c_j|^p\Big)^{1/p}.
$$
Let $A\ge0$ and $\eta>0$. Let $\Gamma_\eta$ be the finite set of step functions $\sum_jc'_j\mathbf 1_{Q_j}$ whose coefficients have real and imaginary parts in $\eta\mathbb Z\cap[-A-\eta,A+\eta]$. Every $u=\sum_jc_j\mathbf 1_{Q_j}$ with all $|c_j|\le A$ is within $|B|^{1/p}\eta/\sqrt2$ of some element of $\Gamma_\eta$, where $|B|=Ns^d$. The set $\Gamma_\eta$ has at most $(2A/\eta+3)^{2N}$ elements. For real coefficients use one real grid; then the distance is at most $|B|^{1/p}\eta/2$ and the count is at most $(2A/\eta+3)^N$.

*Proof.* The cubes are disjoint, so the norm identity holds. Round the real and imaginary parts of each $c_j$ to a nearest point of $\eta\mathbb Z$. The new values lie in $[-A-\eta,A+\eta]$, and $|c_j-c'_j|\le\eta/\sqrt2$. Hence the distance is at most $s^{d/p}(N(\eta/\sqrt2)^p)^{1/p}=(Ns^d)^{1/p}\eta/\sqrt2$. The grid in each real coordinate has at most $2A/\eta+3$ points. $\square$

The lemma is the quantitative form of the fact that bounded sets in a finite-dimensional normed space are totally bounded; pinned Mathlib records the qualitative fact as `FiniteDimensional.proper` ([`FiniteDimension.lean:553–556`][mathlib-findim]). [Lean, read] In infinite dimension the corresponding statement is false: Riesz's lemma gives a bounded sequence in $L^p$ with no Cauchy subsequence ([Chapter 6][riesz-boundary]). The proof of sufficiency therefore has to reduce the family to a finite-dimensional space up to a uniformly small error.

## Proof of the theorem

<a id="frechet-kolmogorov-lp-proof"></a>

### Necessity

Assume $F$ is relatively compact. By Lemma 1 it is totally bounded. If $F$ is empty, the three conditions hold trivially. Otherwise fix $\varepsilon>0$ and choose $g_1,\dots,g_n\in F$ with $F\subseteq\bigcup_jB(g_j,\varepsilon)$. Everything chosen next depends on $\varepsilon$ and on these finitely many functions, not on a particular $f\in F$.

*(B).* Every $f\in F$ has some $j$ with $\|f-g_j\|_p<\varepsilon$, so $\|f\|_p<\max_j\|g_j\|_p+\varepsilon$.

*(T).* By Lemma 2(1), applied to each of the finitely many $g_j$, there is $R$ with $\|g_j\mathbf 1_{\{|x|>R\}}\|_p<\varepsilon$ for all $j$. For $f\in F$ and its $j$,
$$
\|f\mathbf 1_{\{|x|>R\}}\|_p\le\|(f-g_j)\mathbf 1_{\{|x|>R\}}\|_p+\|g_j\mathbf 1_{\{|x|>R\}}\|_p<2\varepsilon .
$$
The same bound holds for every $R'\ge R$, so $\sup_f\int_{|x|>R'}|f|^p\le(2\varepsilon)^p$ for all $R'\ge R$.

*(E).* By Lemma 2(2), applied to each $g_j$, there is $\rho>0$ with $\|\tau_hg_j-g_j\|_p<\varepsilon$ for all $j$ and $|h|<\rho$. For $f\in F$ and its $j$,
$$
\|\tau_hf-f\|_p\le\|\tau_h(f-g_j)\|_p+\|\tau_hg_j-g_j\|_p+\|g_j-f\|_p<3\varepsilon .
$$
Since $\varepsilon$ was arbitrary, (B), (T) and (E) hold. $\square$

The single-function facts of Lemma 2 were used only for finitely many functions at a time. That is what lets the radius $R$ and the threshold $\rho$ be chosen before $f$.

### Sufficiency

Assume (B), (T) and (E), and let $M=\sup_{f\in F}\|f\|_p$. Fix $\varepsilon>0$. The choices are made in the following order, and none of them depends on $f$.

1. **Tail radius.** By (T) choose $R\ge1$ such that $\int_{|x|>R}|f|^p\le\varepsilon^p$ for all $f\in F$. Put $B=[-R,R)^d$. A point outside $B$ has a coordinate of absolute value at least $R$, so $\mathbb R^d\setminus B\subseteq\{|x|\ge R\}$. The sphere $\{|x|=R\}$ is Lebesgue null, hence $\int_{\mathbb R^d\setminus B}|f|^p\le\varepsilon^p$.
2. **Translation threshold.** By (E) choose $\rho>0$ such that $\|\tau_hf-f\|_p\le\varepsilon$ for all $f\in F$ and $|h|<\rho$.
3. **Cube size.** Choose an integer $m$ with $m>2R\sqrt d/\rho$ and put $s=2R/m$. Then $s\sqrt d<\rho$. The box $B$ is tiled by $N=m^d$ cubes of side $s$ as in Lemma 3. Every $h\in(-s,s)^d$ has $|h|<s\sqrt d<\rho$.
4. **Averaging error.** By Lemma 3 and the choices above, for every $f\in F$,
$$
\|f-Pf\|_p^p\le\varepsilon^p+\frac1{s^d}\int_{(-s,s)^d}\varepsilon^p\,dh=(1+2^d)\varepsilon^p .
$$
5. **Finite net.** For $f\in F$ the coefficient on $Q_j$ satisfies $s^d|c_j|^p\le\int_{Q_j}|f|^p\le M^p$, so $|c_j|\le A:=Ms^{-d/p}$. Choose $\eta>0$ with $(2R)^{d/p}\eta/\sqrt2\le\varepsilon$, which is possible because $|B|=(2R)^d$. Lemma 4 gives a finite set $\Gamma_\eta$ and, for every $f\in F$, an element $G\in\Gamma_\eta$ with $\|Pf-G\|_p\le\varepsilon$.

Hence every $f\in F$ lies within
$$
\|f-G\|_p\le\|f-Pf\|_p+\|Pf-G\|_p\le\big((1+2^d)^{1/p}+1\big)\varepsilon
$$
of the finite set $\Gamma_\eta$. As $\varepsilon$ is arbitrary, $F$ is totally bounded, and Lemma 1 makes it relatively compact. $\square$

The number of centers obtained this way is at most $(2Ms^{-d/p}/\eta+3)^{2m^d}$. It is finite, but the exponent grows like $(R\sqrt d/\rho)^d$. The proof uses only averages over cubes, and no mollifier, Arzelà–Ascoli argument or continuity of the approximants. Hanche-Olsen and Holden give the same cube projection and the constant $(2^d+1)^{1/p}$, and organize the argument around a general covering lemma.

<a id="frechet-kolmogorov-lp-quantifiers"></a>

**Where the quantifier order is used.** In step 4 the estimate holds for every $f$ with the same $s$, because $\rho$ in (E) was chosen for the whole family. A family in which each function satisfies the single-function Lemma 2 with its own $\rho_f$ gives a step size depending on $f$, hence a projection $P$ and a grid depending on $f$, and there is no finite net. The second example below is such a family. In step 5 the bound on the coefficients needs (B); in step 1 the box needs (T).

## Bounded domains and zero extension

<a id="frechet-kolmogorov-lp-bounded-domain"></a>

Let $\Omega\subseteq\mathbb R^d$ be a bounded measurable set and $1\le p<\infty$. For $f\in L^p(\Omega)$ let $Ef\in L^p(\mathbb R^d)$ be its extension by zero.

**Corollary (bounded domains).** A family $F\subseteq L^p(\Omega)$ is relatively compact in $L^p(\Omega)$ if and only if $\sup_{f\in F}\|f\|_{L^p(\Omega)}<\infty$ and
$$
\lim_{h\to0}\ \sup_{f\in F}\|\tau_h(Ef)-Ef\|_{L^p(\mathbb R^d)}=0 .
$$
[Expository]

*Proof.* The map $E$ is a linear isometry onto the subspace $Z$ of classes vanishing almost everywhere off $\Omega$. The subspace $Z$ is closed: an $L^p$ limit of such classes has an almost everywhere convergent subsequence, and its limit vanishes almost everywhere off $\Omega$. An isometry carries totally bounded sets to totally bounded sets in both directions, so by Lemma 1, applied in $L^p(\Omega)$ and in $L^p(\mathbb R^d)$, $F$ is relatively compact exactly when $EF$ is. Choose $R_0$ with $\Omega\subseteq B(0,R_0)$. Then $\int_{|x|>R}|Ef|^p=0$ for all $R\ge R_0$, so (T) holds automatically for $EF$, and the theorem applied to $EF$ gives the statement. $\square$

The translated function in the corollary is the extension, not $f$ itself. Write $\Omega-h=\{x:x+h\in\Omega\}$. Then
$$
\|\tau_h(Ef)-Ef\|_p^p=\int_{\Omega\cap(\Omega-h)}|f(x+h)-f(x)|^p\,dx+\int_{\Omega\setminus(\Omega-h)}|f|^p\,dx+\int_{(\Omega-h)\setminus\Omega}|f(x+h)|^p\,dx .
$$
The last two terms are integrals over boundary layers of width at most $|h|$. A point $x$ in either layer has the segment from $x$ to $x+h$ crossing the boundary of $\Omega$, so it lies within $|h|$ of that boundary. These terms must also be small uniformly in $f$. A condition on interior differences alone does not suffice, even with uniformity on every compact subset of the interior:

**Example (mass concentrating at the boundary).** Let $d=1$, $\Omega=(0,1)$ and $f_n=n^{1/p}\mathbf 1_{(0,1/n)}$ for $n\ge1$. Then $\|f_n\|_p=1$. For every $a\in(0,1/2)$ and every $n>1/a$, $f_n$ vanishes on $[a,1-a]$, so $\int_{[a,1-a]\cap([a,1-a]-h)}|f_n(x+h)-f_n(x)|^p\,dx=0$ for those $n$. The finitely many remaining $n$ are handled by Lemma 2. Hence for each fixed $a$ these interior differences tend to $0$ as $h\to0$, uniformly in $n$. But for $0<h<1$ and $n\ge1/h$, the extension $Ef_n$ and its translate $\tau_h(Ef_n)$ have disjoint supports $(0,1/n)$ and $(-h,1/n-h)$, so $\|\tau_h(Ef_n)-Ef_n\|_p^p=2$. The condition of the corollary fails, and so does compactness: $f_n\to0$ almost everywhere, so an $L^p$-convergent subsequence would have limit $0$, which is impossible with $\|f_n\|_p=1$.

## Examples and controls

<a id="frechet-kolmogorov-lp-examples"></a>

Write $Q_0=[0,1)^d$ and $\chi=\mathbf 1_{Q_0}$. For $h\in\mathbb R^d$ the sets $Q_0$ and $Q_0-h$ meet in a box with side lengths $(1-|h_i|)_+$, so
$$
\|\tau_h\chi-\chi\|_p^p=|Q_0\,\triangle\,(Q_0-h)|=2\Big(1-\prod_{i=1}^d(1-|h_i|)_+\Big)\le2\|h\|_1 .
$$
The inequality uses $1-\prod_i(1-t_i)\le\sum_it_i$ for $t_i\in[0,1]$, proved by induction on $d$; if some $|h_i|\ge1$ the right-hand side is already at least $2$.

**Example 1 (translates of one bump: tails fail).** Let $F_1=\{\tau_{-ne_1}\chi:n\in\mathbb N\}$, where $e_1$ is the first basis vector; the $n$th function is the indicator of $Q_0+ne_1$.

- (B) holds: every element has norm $1$.
- (E) holds uniformly: $\|\tau_h\tau_{-ne_1}\chi-\tau_{-ne_1}\chi\|_p=\|\tau_h\chi-\chi\|_p\le(2\|h\|_1)^{1/p}$ for every $n$, because translations commute and are isometries.
- (T) fails: for any $R$ and any $n>R+1$, the cube $Q_0+ne_1$ lies in $\{|x|>R\}$, so $\sup_{f\in F_1}\int_{|x|>R}|f|^p=1$.
- Direct check: for $n\ne m$ the supports are disjoint, so $\|\tau_{-ne_1}\chi-\tau_{-me_1}\chi\|_p=2^{1/p}$. No subsequence is Cauchy.

**Example 2 (high frequencies on one cube: translation uniformity fails).** Let $f_n(x)=e^{2\pi inx_1}\chi(x)$ for $n\ge1$ and $F_2=\{f_n\}$.

- (B) holds with $\|f_n\|_p=1$, and (T) holds because all supports lie in $Q_0\subseteq B(0,\sqrt d)$.
- Each single $f_n$ is continuous under translation by Lemma 2, with a threshold depending on $n$.
- (E) fails: take $h_n=e_1/(2n)$. On $Q_0\cap(Q_0-h_n)$, which has measure $1-1/(2n)\ge1/2$, we have $f_n(x+h_n)=e^{i\pi}f_n(x)=-f_n(x)$ and hence $|f_n(x+h_n)-f_n(x)|=2$. Therefore $\|\tau_{h_n}f_n-f_n\|_p\ge2\cdot2^{-1/p}\ge1$, while $|h_n|=1/(2n)\to0$.
- Direct check: for $n\ne m$ and $k=m-n$, Hölder's inequality on the unit cube gives
$$
\|f_n-f_m\|_p\ge\|f_n-f_m\|_1=\int_0^1|1-e^{2\pi ikt}|\,dt=\int_0^1 2|\sin(\pi kt)|\,dt=\frac4\pi .
$$
No subsequence is Cauchy.

**Example 3 (a smoothed family with an explicit net).** Let
$$
G=\{g\in L^p(\mathbb R^d)\ \text{real-valued}:\ g=0\ \text{a.e. off}\ Q_0,\ \|g\|_p\le1\},\qquad F_3=\{\chi*g:g\in G\},
$$
where $(\chi*g)(x)=\int\chi(x-y)g(y)\,dy=\int_{Q_0}g(x-y)\,dy$.

- *Size.* For any kernel $k\in L^1$ and $g\in L^p$, Hölder's inequality with the finite measure $|k(y)|\,dy$ gives $|(k*g)(x)|^p\le\|k\|_1^{p-1}\int|k(y)||g(x-y)|^p\,dy$. Integrating in $x$ and using Tonelli and translation invariance gives $\|k*g\|_p\le\|k\|_1\|g\|_p$. Hölder's inequality with exponents $p$ and $p'$ gives $|(k*g)(x)|\le\|k\|_{p'}\|g\|_p$, where $p'=\infty$ if $p=1$. For $k=\chi$ both bounds are at most $1$. On the real line these are the cases of [Young's inequality][young] used in Chapter 14.
- *Tails.* $(\chi*g)(x)\ne0$ requires $y\in Q_0$ and $x-y\in Q_0$, hence $x\in[0,2)^d$. So $\chi*g$ vanishes off the box $B=[0,2)^d$ and every tail beyond $|x|>2\sqrt d$ is zero.
- *Translations.* $\tau_h(\chi*g)=(\tau_h\chi)*g$, so
$$
\|\tau_h(\chi*g)-\chi*g\|_p=\|(\tau_h\chi-\chi)*g\|_p\le\|\tau_h\chi-\chi\|_1\|g\|_p\le2\|h\|_1 .
$$
Here the size estimate was applied to the kernel $\tau_h\chi-\chi$, and the modulus is uniform in $g$.

Now run the sufficiency proof with the box $B=[0,2)^d$ instead of $[-R,R)^d$. The tail term in Lemma 3 is zero. Split $B$ into $N=m^d$ cubes of side $s=2/m$. Every $h\in(-s,s)^d$ has $\|h\|_1<ds$, so Lemma 3 gives
$$
\|f-Pf\|_p^p\le\frac1{s^d}\int_{(-s,s)^d}(2ds)^p\,dh=2^d(2ds)^p,\qquad \|f-Pf\|_p\le2^{d/p}\cdot2ds .
$$
Every average satisfies $|c_j|\le\sup|\chi*g|\le1$. Use the real grid of Lemma 4 with $A=1$, so $|B|=2^d$ gives $\|Pf-G\|_p\le2^{d/p}\eta/2$. Altogether each $f\in F_3$ lies within
$$
2^{d/p}\big(2ds+\eta/2\big)
$$
of a step function from a grid of at most $(2/\eta+3)^{m^d}$ elements. For $d=1$, $p=2$ and $\varepsilon=0.1$, take $m=100$, so $s=1/50$, and $\eta=1/50$. The bound is $\sqrt2\,(0.04+0.01)=0.0707\ldots<0.1$. The averaged space has dimension $N=100$. Since $1/\eta=50$ is an integer, the multiple of $\eta$ nearest to a number in $[-1,1]$ lies in $[-1,1]$. The $101$ multiples of $1/50$ in $[-1,1]$ therefore suffice for each coordinate, and the net has at most $101^{100}$ elements. The accompanying check script in the run directory evaluates the averaging error for sample members of $F_3$ against this bound.

**Example 4 (the endpoint $p=\infty$).** Let $d=1$ and $u=\mathbf 1_{[0,1)}\in L^\infty(\mathbb R)$. The one-element family $\{u\}$ is compact. For $0<|h|<1$ the set where $\tau_hu\ne u$ is $[0,1)\triangle[-h,1-h)$, of measure $2|h|>0$, and there $|\tau_hu-u|=1$. Hence $\|\tau_hu-u\|_\infty=1$ for every $0<|h|<1$, and condition (E) with the essential supremum fails for a compact family. Similarly the constant function $1$ forms a compact family whose essential supremum over $\{|x|>R\}$ is $1$ for every $R$, so the tail condition fails as well. The necessity proof breaks at Lemma 2: compactly supported continuous functions are not dense in $L^\infty$, because their closure in the essential supremum norm consists of the classes of continuous functions tending to $0$ at infinity, and $u$ is not of that kind.

## Remarks

<a id="frechet-kolmogorov-lp-remarks"></a>

**Kernel operators.** Let $\Omega$ be bounded and measurable and let $k\in L^1(\mathbb R^d)\cap L^{p'}(\mathbb R^d)$. The operator $Tg=\mathbf 1_\Omega\,(k*g)$ maps the closed unit ball of $L^p(\mathbb R^d)$ to a relatively compact subset of $L^p(\Omega)$. Indeed, put $u=k*g$ with $\|g\|_p\le1$. As in Example 3, $\|u\|_p\le\|k\|_1$, $\|u\|_\infty\le\|k\|_{p'}$ and $\|\tau_hu-u\|_p\le\|\tau_hk-k\|_1$. With $f=\mathbf 1_\Omega u$, which is already its own zero extension,
$$
\tau_hf-f=(\tau_h\mathbf 1_\Omega)(\tau_hu-u)+(\tau_h\mathbf 1_\Omega-\mathbf 1_\Omega)\,u,\qquad \|\tau_hf-f\|_p\le\|\tau_hk-k\|_1+\|k\|_{p'}\,|\Omega\triangle(\Omega-h)|^{1/p}.
$$
Both terms tend to $0$ with $h$ uniformly in $g$, by Lemma 2(2) for the two single functions $k\in L^1$ and $\mathbf 1_\Omega\in L^p$. The corollary then shows that $T$ is a compact operator from $L^p(\mathbb R^d)$ to $L^p(\Omega)$. Composed with zero extension it is a compact operator on $L^p(\Omega)$, so the [Fredholm alternative][fredholm] applies to equations $g-\lambda Tg=v$ there. Brezis, Corollary 4.28, obtains relative compactness of the restrictions for $k\in L^1$ alone, using his restriction form of the criterion (Theorem 4.26). That form needs no tail condition and no bound on $\|k\|_{p'}$.

**The mollifier route.** Brezis proves sufficiency by mollifying: $\rho_n*f$ is within $\varepsilon$ of $f$ uniformly by (E). The mollified family is bounded and uniformly Lipschitz on a large closed ball, and the [Arzelà–Ascoli theorem][ascoli] gives a finite net in the supremum norm, hence in $L^p$ of that ball. The cube projection above replaces the mollifier by a piecewise constant average and the Arzelà–Ascoli theorem by the explicit grid of Lemma 4. The [Haar approximate identities][haar] of Chapter 15 use the same mechanism as step 4, transferred to locally compact groups: mass one and concentration near the identity turn translation continuity into norm approximation.

**Related A2 declarations.** The pinned A2 archive contains no $L^p$ compactness criterion. Two declarations use the same mechanisms in other norms. [Lean, read]

- `ReciprocityTheory.L2DbarEstimates.B.moll_tendsto_of_continuous` (`ReciprocityTheory/L2DbarEstimates/Mollifiers/MollTendstoOfContinuous.lean:8–57`) proves the $L^2$ mollifier estimate for one continuous compactly supported function, by uniform continuity and a support in the closed $1$-thickening of the original support, as in Lemma 2(2). `moll_l2Tendsto` (lines 59–104 of the same file) extends it to all of $L^2$ by the three-term argument, taking the approximant from `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` at line 65. Its direct consumer is `moll_graph` (`Mollifiers/MollGraph.lean:9–15`).
- `GlobalTheory.totallyBounded_sup_of_equicontinuous_tails` (`Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotallyBoundedSupOfEquicontinuousInvariantTails.lean:6–69`) is a supremum-norm analogue with tails on a topological group. It covers a compact set $C$ by finitely many translated identity neighborhoods, restricts the family to the finite set of centers, takes a finite net of the image in a closed ball of $\mathbb C^t$, and combines three errors of $\varepsilon/4$; points outside the translates of $C$ are handled by the tail hypothesis. Its consumer is `GlobalTheory.HCF.finiteDimensional_cuspGL` (`FiniteDimensionalCuspidalFormsGLTotallyComplex.lean:49`, through the wrapper statement file), where it feeds the finite-dimensionality of spaces of cusp forms.

Neither declaration is an instance of the $L^p$ theorem, and this page does not create a dependency of the Riemann hypothesis proof on the criterion.

**History.** Kolmogorov (1931) treated $1<p<\infty$ for functions supported in a fixed bounded set, with spherical means in place of translations. Tamarkin (1932) added the tail condition for unbounded supports. Tulajkov (1933) covered $p=1$, and M. Riesz (1933) proved the result for $1\le p<\infty$ essentially in the form above. Fréchet's earlier work treated $p=2$. The account follows Hanche-Olsen and Holden, §4. Their reference list gives volume 32 for Tamarkin's paper; zbMATH records Bull. Amer. Math. Soc. 38 (1932), 79–84.

## Sources and verification

<a id="frechet-kolmogorov-lp-sources"></a>

[Paper] H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Universitext, Springer, 2011, §4.5: Theorem 4.26 (Kolmogorov–M. Riesz–Fréchet), pp. 111–113; Remark 12 and Corollary 4.27, pp. 113–114; Remark 13 (converse, Exercise 4.34), Corollary 4.28 and Lemma 4.3, p. 114. H. Hanche-Olsen and H. Holden, *The Kolmogorov–Riesz compactness theorem*, Expo. Math. 28 (2010), 385–394, arXiv:0906.4883v2: Lemma 1, p. 2; Theorem 5 and its proof, pp. 3–4; history, §4, pp. 6–7. A. N. Kolmogorov, Nachr. Ges. Wiss. Göttingen 1931, 60–63, and M. Riesz, Acta Sci. Math. (Szeged) 6 (1933), 136–142, are cited from their zbMATH records and were not read directly. [Source register](../sources/SOURCES.md#ch03-frechet-kolmogorov-lp-sources)

[Lean, read] marks local author-level readings of the cited pinned Mathlib and A2 bodies at the given lines. [Expository] marks the theorem, its proof, the corollary, the examples and the remarks, which are written for this book. Kernel replay and independent review are [Open].

[ascoli]: ARZELA_ASCOLI_AND_INDEFINITE_INTEGRAL_COMPACTNESS_TEXTBOOK_EN.md#arzela-ascoli-and-indefinite-integrals
[ascoli-nets]: ARZELA_ASCOLI_AND_INDEFINITE_INTEGRAL_COMPACTNESS_TEXTBOOK_EN.md#finite-covers-and-completeness
[riesz-fischer]: 02-functional-equations-and-primitive-characters.md#lp-riesz-fischer-completeness
[cc-dense]: 14-masullos-trace-formula-route.md#14425-compactly-supported-continuous-functions-are-dense-in-l2
[strong-cont]: 14-masullos-trace-formula-route.md#bochner-production-of-convolution-and-its-representatives
[riesz-boundary]: 06-riesz-compactness-boundary.md#riesz-compactness-boundary
[haar]: 15-haar-approximate-identities.md#haar-approximate-identities
[fredholm]: COMPACT_BANACH_FREDHOLM_ALTERNATIVE_TEXTBOOK_EN.md
[young]: 14-young-convolution.md
[mathlib-cc]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean#L135-L185
[mathlib-comp]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/LpSpace/ContinuousCompMeasurePreserving.lean#L50-L65
[mathlib-domact]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/LpSpace/DomAct/Continuous.lean#L53-L59
[mathlib-closure]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/UniformSpace/Cauchy.lean#L569-L571
[mathlib-cauchy]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/UniformSpace/Cauchy.lean#L729-L757
[mathlib-pseudo]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/MetricSpace/Pseudo/Basic.lean#L95-L123
[mathlib-findim]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Module/FiniteDimension.lean#L553-L556
