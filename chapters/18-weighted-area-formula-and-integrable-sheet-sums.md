# Weighted area formula and integrable sheet sums

*Chapter 18 companion. Living draft.*

## Motivation

In one holomorphic coordinate chart, an invertible map transforms a source density by division by its real Jacobian. A projection can have several inverse branches, so its density at a target point is the sum of all the resulting terms. An overlapping atlas introduces a second kind of multiplicity. One geometric point can occur in several charts, and its chart contributions must add back to its original weight. The two sums also have different analytic requirements. A countable decomposition into injective pieces needs an absolute integral bound. The atlas sum uses finitely many charts, and the last rearrangement uses the same finite geometric fibre in every chart.

This is the analytic step in A2's resolution comparison for a single variety. The [divisor pushforward companion](18-divisor-pushforward-and-fibre-densities.md) supplies the separate arithmetic context. The [regular projection companion](18-regular-projections-and-null-critical-loci.md) supplies the projective chart and source zero-locus discussion. [Pinned declarations](../sources/SOURCES.md#ch18-weighted-area-sources)

## Worked examples

Throughout, $dA$ is ordinary planar Lebesgue area and $dV$ is its product in several complex coordinates.

### A radial signed weight for the power map

Fix an integer $m\ge 2$. On the unit disk take $Q(z)=z^m$ and the signed source density
$$
h(z)=\frac{1}{|z|}-\frac32 \quad(0<|z|<1),\qquad h(0)=0 .
$$
Extend the density by zero off the disk when integrating over the plane. Its sign changes at $|z|=2/3$. The complex derivative is $m z^{m-1}$. Multiplication by a complex number $a+ib$ has real matrix $\left(\begin{smallmatrix}a&-b\\ b&a\end{smallmatrix}\right)$, so the real Jacobian is $J_Q(z)=m^2|z|^{2m-2}$. The only critical point is $0$ and its image is $0$. For $y=\rho e^{i\theta}$ with $0<\rho<1$ all the inverse images in the disk are
$$
z_k=\rho^{1/m}\exp\!\left(\frac{i(\theta+2\pi k)}m\right),\qquad 0\le k<m .
$$
They are distinct, and any solution has the displayed radius and one of these arguments. The full fibre at $y=0$ consists of the single critical point, so its regular fibre is empty. For $|y|\ge 1$ the disk fibre is empty. Put $r=\rho^{1/m}$. The regular sheet sum for $0<\rho<1$ is
$$
F(y)=\frac{r^{-1}-3/2}{m r^{2m-2}} .
$$
On the source and on the target, respectively, polar coordinates give
$$
\begin{aligned}
\int_{|z|<1} h(z)\,dA(z)
 &=2\pi\int_0^1(1-3r/2)\,dr=\frac{\pi}{2},\\
\int_{\mathbb C} F(y)\,dA(y)
 &=2\pi\int_0^1 \frac{r^{-1}-3/2}{m r^{2m-2}}\rho\,d\rho
 =2\pi\int_0^1(1-3r/2)\,dr=\frac{\pi}{2},
\end{aligned}
$$
where $\rho\,d\rho=m r^{2m-1}\,dr$. The positive and negative masses on the source are $2\pi[r-3r^2/4]_0^{2/3}=2\pi/3$ and $-2\pi[r-3r^2/4]_{2/3}^{1}=\pi/6$. Every point in a given regular fibre has the same sign. The same substitution with absolute values gives positive and negative masses $2\pi/3$ and $\pi/6$ on the target as well, hence $5\pi/6$ for both absolute integrals. The set integral is unaffected by the chosen value at the critical point.

### Two complex dimensions with overlapping charts

Take $X=\mathbb P^1(\mathbb C)\times\mathbb P^1(\mathbb C)$ and integers $m,n\ge 2$. On the finite affine chart put $q(z,w)=(z^m,w^n)$ and assign $q=(0,0)$ at points of infinity. Use the exceptional set given by the two affine coordinate axes and the two divisors at infinity, equivalently the points with one coordinate $0$ or $\infty$. All these sets are chartwise null by product measure. For a target $(y,t)$ with $yt\ne 0$ there are exactly $mn$ regular points, obtained by independently taking the $m$ roots of $y$ and the $n$ roots of $t$ as in the first example. For $yt=0$ the geometric fibre outside the exceptional set is empty. In the finite chart the complex derivative is diagonal with entries $m z^{m-1},n w^{n-1}$ and the real Jacobian is
$$
J_1=m^2n^2 |z|^{2m-2}|w|^{2n-2}.
$$
The critical set in this chart consists of the two axes. At infinity the assigned value is outside the regular calculation.

On the bidisk use the signed coordinate density $f(z,w)=h(z)$ with $h$ from the first example, and set $f=0$ elsewhere on the affine chart. It can be written as a scalar weight $g$ against the smooth positive product density with affine coefficient
$$
\rho_1(z,w)=\frac{(2/\pi)^2}{(1+|z|^2)^2(1+|w|^2)^2}.
$$
Indeed the potentials $\log(1+|z|^2)$ and $\log(1+|w|^2)$ have complex Hessians supported on the two respective diagonal entries. In a reciprocal chart the corresponding potential changes by the real part of a local holomorphic function on the overlap. The mixed discriminant in dimension two is $\tfrac12(\det(H_1+H_2)-\det H_1-\det H_2+\det 0)$, half the product of the two nonzero entries, giving the displayed normalization. Take $g=f/\rho_1$ in the affine chart and extend it by zero at infinity. In any chart the weight times its density transforms by the real Jacobian of the transition, so absolute integrability follows from the bidisk calculation.

Start with the four product charts from the affine and reciprocal charts of each factor. Add the chart with source $|z|<2,\ w\ne\infty$ and coordinates $(\xi,\eta)=(2z,3w)$. For each factor choose a smooth radial cutoff $\beta$ equal to one for radius at most $1$, zero for radius at least $3/2$, and between zero and one everywhere. It extends by zero at infinity. The product weights built from $\beta$ and $1-\beta$ sum to one and are supported in the four original product charts. Split the affine product weight $B=\beta(z)\beta(w)$ into two weights
$$
\chi_1=(1-|z|^2/4)B,\qquad \chi_2=(|z|^2/4)B
$$
for the affine chart and the new chart. These functions extend smoothly by zero. Their supports are contained in their respective sources, and both are nonnegative since $B$ vanishes at $|z|\ge 3/2$. On the support of $f$, all other weights vanish and $\chi_1+\chi_2=1$.

The transition has real determinant $|2\cdot 3|^2=36$. In $(\xi,\eta)$ coordinates the weighted density before partitioning is $f(\xi/2,\eta/3)/36$, while the projection is $( (\xi/2)^m,(\eta/3)^n )$ with real Jacobian $J_2=J_1/36$ at corresponding points. Thus the two terms of one preimage point add to
$$
\frac{\chi_1 f}{J_1}+\frac{\chi_2(f/36)}{J_1/36}
=\frac{f}{J_1}.
$$
The transition factor cancels within the second term, and the partition removes the duplicate by adding its two weights. For $0<|y|,|t|<1$, put $r=|y|^{1/m}$ and $s=|t|^{1/n}$. Adding the $mn$ points gives
$$
F(y,t)=\frac{r^{-1}-3/2}{mn\,r^{2m-2}s^{2n-2}},
\qquad F_1=(1-r^2/4)F,\qquad F_2=(r^2/4)F .
$$
All three functions are zero off that punctured bidisk. Counting both chart lifts with unit weight would instead give $2F$ there. In each factor the target substitution has radial factor $m r^{2m-1}\,dr$ or $n s^{2n-1}\,ds$. Direct integration gives
$$
\int F\,dV=4\pi^2\int_0^1(1-3r/2)\,dr\int_0^1 s\,ds=\frac{\pi^2}{2}.
$$
The second chart gives $2\pi^2(1/4)(1/3-3/8)=-\pi^2/48$ and the first gives $25\pi^2/48$. On the source side the second chart integral makes the substitution $dA(\xi)dA(\eta)=36\,dA(z)dA(w)$, cancelling $1/36$. It is $\pi\cdot 2\pi\int_0^1(r^2/4)(1-3r/2)\,dr=-\pi^2/48$. The first chart uses $1-r^2/4$ and gives $25\pi^2/48$. With absolute values, the common sign of the terms on each fibre gives total mass $\pi(5\pi/6)=5\pi^2/6$ on both sides.

## Definitions and the two conditions on fibres

For $e\ge 0$ let $V=\mathbb C^e$ with real coordinate volume $\lambda$. In dimension zero take the unit measure on the one-point space and determinant $1$ in the empty basis. For a map $Q$ into $V$, at a point of holomorphy put $J_Q(u)=|\det_{\mathbb C} DQ(u)|^2$. On a set $D$ where $J_Q$ is positive use the notation
$$
\mathcal F_D(Q,h)(y)=\sum^{\mathrm f}_{u\in D,\ Q(u)=y}\frac{h(u)}{J_Q(u)} .
$$
This is A2's `fibSum` with `jacN` as denominator. The superscript denotes the finite-support sum of the zero extension from the fibre. On finite fibres this agrees with the ordinary sum, including the empty sum. In Lean the same notation gives zero if the set of nonzero summands is infinite. A locally invertible map has discrete fibres on the regular domain. A discrete subset of an open chart can accumulate at its boundary or escape to infinity. The theorem for an open chart assumes fibre finiteness for almost every target. The compact-atlas theorem below uses a different input, finiteness of the geometric fibre outside the exceptional set for **every** target. [Source register](../sources/SOURCES.md#ch18-weighted-area-sources)

For a finite holomorphic atlas $A$, write $a_j:U_j\to T_j$ for its chart homeomorphisms onto open subsets of $V$, with holomorphic transitions in both directions and the $U_j$ covering $X$. A family $\Phi=(\Phi_i)_{i<e}$ of A2 local potentials gives the chart coefficient $\rho_j=\operatorname{locDens}\ A\ \Phi\ j$. Each potential is smooth in its chart coordinates and differences of local representatives on overlaps are locally real parts of holomorphic functions. In a chosen chart at $u=a_j(x)$, use the local representatives centred at $x$. If $H_i$ are their matrices of mixed complex second derivatives at $u$, then $\rho_j$ is $e!(2/\pi)^e$ times the real part of their mixed discriminant. In A2 that discriminant is the alternating sum of the determinants $\det(\sum_{i\in I}H_i)$ over all subsets $I$ of the index set, with sign $(-1)^{e-|I|}$ and factor $1/e!$.

A chart partition consists of smooth functions $\chi_j\ge 0$ on $X$ whose closed supports lie in $U_j$, with $\sum_j\chi_j(x)=1$ at each $x$. The source condition $\operatorname{MIntegrable}\ A\ \Phi\ g$ for a real weight $g$ is that for **every** $j$ and **every compact** $K\subset T_j$, the function $(g\circ a_j^{-1})\rho_j$ is integrable on $K$. It allows signed densities and places the absolute integrability condition on the product with the density. The coordinate integral `integralWith` is the finite sum of the integrals of
$$
h_j(u)=\chi_j(a_j^{-1}u)\,g(a_j^{-1}u)\,\rho_j(u)
$$
over $T_j$. The archive's `mInt` uses one chosen chart partition when one exists. [Definitions in A2](../sources/SOURCES.md#ch18-weighted-area-sources)

## Lemmas

### Lemma 1. Jacobian and density transport

For every complex-linear endomorphism $B$ of $V$,
$$
\det_{\mathbb R}(B)=|\det_{\mathbb C}(B)|^2.
$$
For every point in an atlas overlap, with $\tau=a_k\circ a_j^{-1}$ there, the local coefficients satisfy $\rho_j(u)=\rho_k(\tau u)J_\tau(u)$. If $q:X\to V$ and $Q_\ell=q\circ a_\ell^{-1}$ are holomorphic with nonzero Jacobians at the coordinates of $x$ in the two charts, then
$$
\frac{\rho_j(a_j x)}{J_{Q_j}(a_j x)}=\frac{\rho_k(a_k x)}{J_{Q_k}(a_k x)} .
$$

**Proof.** Write $B=P+iR$ in a complex basis. Its real matrix in the basis ordered by real and imaginary coordinates has blocks $P,-R;R,P$. After complexifying this real matrix, the invertible change $(v,w)\mapsto(v+iw,v-iw)$ puts it into blocks $B,\overline B$. The determinant of the real matrix is therefore $\det B\,\overline{\det B}$. In A2 the actual call in the area proof is `abs_det_restrictScalars`, which uses the norm for the extension $\mathbb C/\mathbb R$. Restricting scalars of a complex derivative gives the real derivative, so its absolute determinant is $J_Q$.

For the transport of $\rho$, use the same local representatives centred at $x$ in the two charts. The representative in chart $j$ equals the one in chart $k$ composed with $\tau$ on an open neighbourhood of $u$. With the convention $H_{ab}=\partial_{z_a}\partial_{\bar z_b}\phi$, the mixed derivative in the chain rule gives $D\tau(u)^{\mathsf T}H_i\,\overline{D\tau(u)}$. Holomorphy makes the mixed derivatives of the coordinate map vanish. Every determinant in the alternating sum therefore picks up the same real factor $|\det_{\mathbb C}D\tau(u)|^2$. It survives taking real parts and multiplying by the normalizing constant. This proves the density law for the actual coefficients, also when some are negative or zero. Finally $Q_j=Q_k\circ\tau$ near $u$, so $J_{Q_j}(u)=J_{Q_k}(\tau u)J_\tau(u)$. Both denominators are positive. Cancel the transition factor. This is the cancellation in `fib_term`. [Lean, read] [Declarations](../sources/SOURCES.md#ch18-weighted-area-sources)

### Lemma 2. Partition and compact localization

For every finite holomorphic atlas of a compact Hausdorff $X$, there exists a chart partition. For every such partition and all $g$ satisfying $\operatorname{MIntegrable}\ A\ \Phi\ g$, each $h_j$ is integrable on all of $T_j$.

**Proof.** For empty $X$ take all partition functions zero. Otherwise, at each $x$ choose a containing source chart. In its coordinate target put a nonnegative smooth bump equal to one near the coordinate of $x$, with compact support in the target. Such a bump is obtained by a radial smooth cutoff in a ball with closure inside the target. Pull it back and extend by zero on $X$. The inverse image of its compact support is compact and closed in $X$ and lies in the chosen chart source. Consequently the extension is locally zero off that closed set, and holomorphic transitions make it smooth in every chart. The sets where the extended bumps exceed $1/2$ cover $X$. Take a finite subcover, group its bump functions by their chosen chart, and divide each group sum by the sum of all selected bumps. The denominator is everywhere positive. Each support lies in a finite union of the original compact supports in its chart. This proves every clause of the partition.

For fixed $j$, the coordinate image $K_j=a_j(\operatorname{supp}\chi_j)$ of the closed support is compact and contained in $T_j$. The multiplier $\chi_j\circ a_j^{-1}$ is bounded on $K_j$. The defining condition gives absolute integrability of $(g\circ a_j^{-1})\rho_j$ there, so multiplication preserves integrability. Outside $K_j$ in $T_j$ the product is zero. This proves the whole-target assertion via `integrableOn_chart`. [Lean, read] [Declarations](../sources/SOURCES.md#ch18-weighted-area-sources)

## The area theorem and the atlas theorem

<a id="weighted-area-on-an-open-chart"></a>

**Theorem 3 (weighted area on an open chart).** For every $e\ge 0$, every open $O\subset V$, every map $Q:V\to V$ holomorphic at each $u\in O$ with $\det_{\mathbb C} DQ(u)\ne 0$ there, and every real function $h$ integrable on $O$, assume that $O\cap Q^{-1}(\{y\})$ is finite for $\lambda$-almost every $y\in V$. Then $\mathcal F_O(Q,h)$ belongs to $L^1(V,\lambda)$ and
$$
\int_O h\,d\lambda=\int_V \mathcal F_O(Q,h)\,d\lambda,\qquad
\int_V \mathcal F_O(Q,|h|)\,d\lambda=\int_O |h|\,d\lambda .
$$
In particular $|\mathcal F_O(Q,h)|\le\mathcal F_O(Q,|h|)$ a.e. The source and target use the same coordinate volume. A2's `area_open` states the first identity and integrability. The absolute-mass identity follows by applying it to $|h|$. [Lean, read] [Declarations and classical reference](../sources/SOURCES.md#ch18-weighted-area-sources)

**Proof.** The inverse function theorem gives at every point of $O$ an open neighbourhood in $O$ on which $Q$ is a diffeomorphism onto an open set. Choose from a countable basis all open sets contained in such neighbourhoods. They cover $O$ and form a countable family of injectivity domains $W_\ell$. For $\ell\ge 0$ put $D_\ell=W_\ell\setminus\bigcup_{a<\ell}W_a$. These are Borel and disjoint, cover $O$ and remain inside their own inverse domains. The images $Q(D_\ell)$ are Borel as the restriction of $Q$ to each $W_\ell$ is a homeomorphism with open image.

Define $F_\ell$ to be $h(Q^{-1}y)/J_Q(Q^{-1}y)$ on $Q(D_\ell)$ using that inverse and zero elsewhere. On the inverse domain the diffeomorphism and its inverse are locally Lipschitz, hence preserve null sets. Thus a Lebesgue measurable representative of the restricted weight stays measurable under this change of coordinates, including changes on null sets. Ordinary real change of variables with the positive Jacobian of Lemma 1 gives
$$
\int_V |F_\ell|\,d\lambda=\int_{D_\ell}|h|\,d\lambda,\qquad
\int_V F_\ell\,d\lambda=\int_{D_\ell}h\,d\lambda.
$$
The first identity gives integrability before the signed identity is used. These are the two computations of `piece_change`, where the Mathlib substitution statements apply on a measurable injectivity set.

By disjointness, $\sum_\ell\int_V |F_\ell|\,d\lambda=\int_O|h|\,d\lambda<\infty$. Tonelli gives finiteness a.e. of the sum of absolute values, making $\sum_\ell F_\ell$ measurable there and dominated by an integrable function. Dominated convergence moves that series through the signed integral. On each finite fibre every source point lies in exactly one $D_\ell$ and each $D_\ell$ contributes at most one point. The series on such a fibre has finitely many nonzero terms and equals $\mathcal F_O(Q,h)$. The a.e. equality then gives integrability of the original totalized function and the first identity. Repeating for $|h|$ proves the second and the finite-fibre triangle inequality gives the bound. The two finiteness arguments serve separate purposes, namely domination in the target integral and identification with the archive's finite-support sum. $\square$

<a id="integrable-sheet-sums-on-a-finite-atlas"></a>

**Theorem 4 (integrable sheet sums on a finite atlas).** For every $e\ge 0$, compact Hausdorff space $X$, finite holomorphic atlas $A$ of complex dimension $e$ on $X$, and every family $\Phi$ of $e$ A2 local potentials satisfying `IsPotential`, take an arbitrary $q:X\to V$, an arbitrary $S\subset X$, and $g:X\to\mathbb R$. Assume all of the following.

1. For every chart $j$, $\lambda(T_j\cap (a_j^{-1})^{-1}(S))=0$.
2. For every $x\in X\setminus S$ and every $j$ with $x\in U_j$, the coordinate map $Q_j=q\circ a_j^{-1}$ is holomorphic at $a_jx$, with nonzero complex derivative determinant there.
3. For every $y\in V$, $E_y=q^{-1}(\{y\})\setminus S$ is finite.
4. For every $j$ and every compact $K\subset T_j$, $(g\circ a_j^{-1})\rho_j$ is integrable on $K$.

For each $x\notin S$ choose a containing chart $k=k(x)$ and set
$$
p(x)=\frac{\rho_k(a_kx)}{J_{Q_k}(a_kx)} .
$$
The quotient $p$ is the archive's `pushDens` off $S$. Then $F(y)=\sum_{x\in E_y}g(x)p(x)$ belongs to $L^1(V,\lambda)$ and, for **every** chart partition,
$$
\int_V F(y)\,d\lambda(y)
=\sum_j\int_{T_j}h_j(u)\,d\lambda(u)
=\operatorname{mInt}(A,\Phi,g) .
$$
Moreover, for every $j$ let $O_j\subset T_j$ be the locus where $Q_j$ is holomorphic with nonzero complex derivative determinant. Then the image
$$
N_j=Q_j\bigl(O_j\cap(a_j^{-1})^{-1}(S)\bigr)
$$
has target volume zero, $O_j\cap Q_j^{-1}(\{y\})$ is finite for every $y\notin N_j$, and each chart sum $\mathcal F_{O_j}(Q_j,h_j)$ is integrable. The absolute-mass identity for the individual sheet terms is
$$
\int_V \sum_{x\in E_y}|g(x)p(x)|\,d\lambda(y)
=\sum_j\int_{T_j}|h_j(u)|\,d\lambda(u)<\infty .
$$
The integrability conclusion is A2's `pushForward_integrable`. The signed integral identity is its parallel `pushForward_null'` in `InterBridgeI`, exported as `pushForward_null`. The extra absolute-mass identity is a textbook consequence of the same chart estimates. [Lean, read] [Declarations](../sources/SOURCES.md#ch18-weighted-area-sources)

**Proof.** The locus $O_j$ is open because holomorphy at a point is a neighbourhood condition and the derivative determinant is then continuous. The subset $T_j\setminus O_j$ is contained in the coordinate preimage of $S$ by assumption 2, so it is null. The subset of that preimage **inside** $O_j$ is also null. To see that its image $N_j$ is null, cover $O_j$ by countably many balls with closure in $O_j$. On each closed ball the real derivative of $Q_j$ is bounded, hence the restriction to that ball is Lipschitz by integrating along line segments. For real dimension $d>0$, a cover of the null subset by balls with sum of $d$th powers of their radii arbitrarily small yields a cover of its image by balls with radii at most twice the original radii times the Lipschitz constant. Centre each image ball at the image of one point from the corresponding nonempty intersection. This gives target outer measure zero. In dimension zero the null subset is empty. Taking the countable union yields the claim. A2 applies the equal-dimensional Mathlib null-image lemma for differentiable maps to the subset directly. This argument uses only the already assumed chartwise nullity of $S$.

Fix $j$ and $y\notin N_j$. We have the exact equality of inverse sets
$$
O_j\cap Q_j^{-1}(\{y\})=a_j(U_j\cap E_y).
$$
For the forward inclusion let $u$ belong to the left and take $x=a_j^{-1}u$. Then $q(x)=y$. If $x\in S$ the point $y$ belongs to $N_j$. For the reverse inclusion take $x\in U_j\cap E_y$. Assumption 2 puts $a_j x$ in $O_j$ and the chart identity gives $Q_j(a_jx)=y$. This is `goodT_fibre_eq`. The right-hand side is finite by assumption 3. Since $N_j$ is null, Theorem 3 applies to $O_j$ and to $h_j$ from Lemma 2. Also $\int_{O_j}h_j=\int_{T_j}h_j$, since their domains differ by a null set. This gives both the integrability and the signed integral of each chart sum.

Now work off the null set $N=\bigcup_j N_j$. By the inverse-set identity, chart injectivity and Lemma 1, the $j$th chart sum is
$$
\mathcal F_{O_j}(Q_j,h_j)(y)
=\sum_{x\in U_j\cap E_y}\chi_j(x)g(x)p(x)
=\sum_{x\in E_y}\chi_j(x)g(x)p(x).
$$
The extension of the sum uses the support condition on $\chi_j$. Each term has the **same** unpartitioned quotient $p(x)$, regardless of the chart $j$. We can now rearrange two finite sums pointwise:
$$
\sum_j\mathcal F_{O_j}(Q_j,h_j)(y)
=\sum_{x\in E_y}\Bigl(\sum_j\chi_j(x)\Bigr)g(x)p(x)
=F(y).
$$
The finite sum of the integrable chart sums is integrable and agrees with $F$ almost everywhere. Integrate and use the signed chart identities. The partition was arbitrary and the target function is independent of it, so the identity holds also for the partition chosen in `mInt`. Finally apply the chart identities to $|h_j|$. Since $\chi_j\ge 0$, each summand is then $\chi_j(x)|g(x)p(x)|$. Summing and using the partition again proves the absolute-mass identity, which also bounds $\int_V|F|$. $\square$

## Notes on exceptions, defaults and the resolution call

### Which image of the exceptional set is null?

Theorem 4 proves nullity of the image of the original chartwise null set **where it meets the regular chart domains**. The union of the regular chart sources intersects $S$ in a set whose image is the finite union of the sets $N_j$. This is the exceptional-image statement needed by `goodT_fibre_eq`. If every $Q_j$ is $C^1$ on $T_j$, the ball argument on $T_j$ also proves $\lambda(q(S))=0$, including values at critical points. The hypotheses of Theorem 4 allow arbitrary assigned values at removed points. For example, let $X=\mathbb P^1(\mathbb C)$ and let $S$ be a closed Cantor set in the real interval $[1,2]$ together with $\infty$. On the complement take $q$ to be the affine coordinate. The coordinate representatives are holomorphic and regular at every retained point and each retained fibre has at most one point. The set is null in both affine and reciprocal charts. Assign on the Cantor set a surjection onto the closed unit disk, possible because both have the cardinality of the continuum. Its image then has positive area. This example isolates the need for regularity where a null set is mapped.

### Absolute convergence and the finite-support convention

**Finite fibres with a nonintegrable signed weight.** On $0<|z|<1$ use $Q(z)=z^2$ and $h(z)=1+\operatorname{sgn}(\Re z)/|z|^2$, with $\operatorname{sgn}(0)=0$. The two roots of each $0<|y|<1$ are $z,-z$ with equal Jacobians $4|z|^2$. Their signed singular terms cancel exactly, leaving the integrable target sheet sum $1/(2|y|)$, of integral $\pi$. On each half disk the absolute radial integral of the singular part is $\pi\int_0^1 dr/r=\infty$. Adding the integrable constant leaves both the positive and the negative masses infinite. The signed Lebesgue source integral is undefined. Mathlib's totalized Bochner integral is zero in this situation, so it also differs from the sheet integral. The a.e. finite-fibre identity alone gives no valid signed change of variables.

**Infinite fibres even with an absolute integral budget.** On $\mathbb C$ take $Q(z)=\exp z$ and $J_Q(z)=|\exp z|^2$. On the strip rectangles $0<\Re z<\log 2$, $2\pi k<\Im z<2\pi(k+1)$, $k\in\mathbb Z$, set $h(z)=2^{-|k|}|\exp z|^2$, and set it to zero elsewhere. Each rectangle maps bijectively to the annulus $1<|y|<2$ cut along the positive real ray. Direct integration over that rectangle gives $2^{-|k|}(2\pi)(4-1)/2=3\pi\,2^{-|k|}$. Since $\sum_{k\in\mathbb Z}2^{-|k|}=3$, the source integral is $9\pi$. At each point of the slit annulus there is one root in every rectangle. The ordinary absolutely convergent series of ratios is $3$ there, while the archive's finite-support sum is zero there because the support is infinite. Off the slit annulus all terms are zero. This distinguishes convergence of the branch series from the identification with `fibSum`. Local injectivity everywhere still permits these infinite fibres. [Pinned conventions](../sources/SOURCES.md#ch18-weighted-area-sources)

### Substitution in the original resolution wrapper

The source theorem `PtsIntegrable.of_resExists` takes `ResExistsStatement` and returns `PtsIntegrableStatement`. The latter quantifies over a finite block index type and its finite coordinate types, an arithmetic prime $P$ satisfying the archive's dimension convention in $\operatorname{IsArithVar}\ P\ (e+1)$, an admissible projection $\Psi$, the $e$ metrics $L_i$, the section metric $A$ and a section $s$. It assumes the smooth Hermitian metric conditions and $\operatorname{IsSectionOn}\ P\ A\ s$. Its target is integrability over $\mathbb C^e$ of the original normalized Segre-fibre sum with $\operatorname{sheetDensity}\ P\ \Psi\ (\operatorname{pot}\ L)\ (\operatorname{logNorm}\ A\ s)$. The proof uses these inputs in order.

1. `exists_anLogRes` applies the given resolution existence supply and chooses $R$. The compact Hausdorff space and finite atlas are now $R.X$ and $R.A$. Use the potentials $\Phi_i=\operatorname{potOf}\ R\ (L_i)$ with `potOf_isPotential`.
2. Take $q=\operatorname{brQ}\ R\ \Psi$ and $S=\operatorname{brBad}\ R\ \Psi$. The hypotheses on $S$, the retained coordinate maps and the retained fibres are respectively `brBad_null`, `brGood` and `brFib_finite`. The original $g$ is $x\mapsto\operatorname{logNorm}\ A\ s\ (R.\mathrm{lift}\ x\ x)$. Its `MIntegrable` condition is supplied by `brIntegrable`.
3. Apply `pushForward_integrable` to obtain integrability of the resolved sheet sum for that very weight. The a.e. equality `brFibreSum_ae` is printed with the normalized Segre-fibre sum on the left and the resolved sum on the right. Reverse that equality in the integrability congruence to get the target.

This is the wrapper's [Lean, read] substitution, with the named suppliers retaining their separate source scopes. Resolution existence, `brIntegrable` and `brFibreSum_ae` enter as supplied facts. The proof of `brFibreSum_ae` is developed in the [resolution fibres companion](18-resolution-fibres-and-sheet-sum-comparison.md). The full projection density and the global `DivPushResSideStatement` and `DivPushPointStatement` comparisons retain the boundaries of the [divisor chapter](18-divisor-pushforward-and-fibre-densities.md). The proof above is a textbook derivation and the cited Lean readings are at source level. Independent review, kernel replay and reachability from Main remain [Open]. [Source register](../sources/SOURCES.md#ch18-weighted-area-sources)
