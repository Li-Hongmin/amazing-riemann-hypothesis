# Runge’s polynomial approximation theorem

## Motivation

The pointwise convergence counterexample in Chapter 17 calls for a polynomial that behaves like $z$ on a small disk and is small on a separate annular sector. A Taylor expansion about one center gives no such prescription on two pieces. Runge’s theorem starts with a function defined near those pieces. Cauchy’s formula turns its values into a finite sum of kernels with poles off the compact set. If the complement is connected, each pole can be moved through the complement to a point far enough away that Taylor polynomials finish the approximation. [Chapter 17, §17.4.14.1](17-behrends-sphere-lemma-and-host-geometry.md#174141-why-dirichlet-series-can-be-differentiated-term-by-term)

## Two worked examples

### A pole outside a closed disk

Fix $0<r<2$, and let $K=\{|z|\le r\}$. For $f(z)=1/(2-z)$ and $N\ge0$, put
$$
p_N(z)=\frac12\sum_{k=0}^N(z/2)^k.
$$
The finite geometric identity gives $f(z)-p_N(z)=(z/2)^{N+1}/(2-z)$. Since $|2-z|\ge2-r$ and equality holds at $z=r$, the uniform error is exactly
$$
\sup_{|z|\le r}|f(z)-p_N(z)|=\frac{(r/2)^{N+1}}{2-r}.
$$
On the unit disk with its boundary included, $p_6$ has error $1/128$, attained at $z=1$. For any tolerance $\varepsilon>0$, taking $N$ with $(r/2)^{N+1}<\varepsilon(2-r)$ suffices on the entire disk.

### A pole in the hole of an annulus

Fix $0<r<R$, let $K=\{r\le |z|\le R\}$ and take $f(z)=1/z$, holomorphic on $\mathbb C\setminus\{0\}$. For any polynomial $p$ and the counterclockwise circle $C_r=\{|z|=r\}$, the integral of $p$ vanishes by its polynomial primitive. Parametrizing $z=re^{it}$ for $0\le t\le2\pi$ gives $\int_{C_r} dz/z=2\pi i$. Consequently
$$
2\pi
=\left|\int_{C_r}(1/z-p(z))\,dz\right|
\le 2\pi r\sup_{z\in K}|1/z-p(z)|.
$$
Every polynomial has error at least $1/r$. The zero polynomial achieves $1/r$, so this is the exact distance to the polynomials in the uniform norm. For $1\le |z|\le2$ the distance is $1$. The circle integral detects the pole in the bounded component of the complement. [The circle version in Debray, p. 16](https://www.math.purdue.edu/~adebray/lecture_notes/116notes.pdf)

## Definitions

For a continuous function on a nonempty compact set $K$, write $\|g\|_K=\max_{z\in K}|g(z)|$. The convention for empty $K$ is $\|g\|_K=0$. A function is **holomorphic near $K$** if it is holomorphic on an open set $U$ containing $K$. The open set may be disconnected. This hypothesis gives values and holomorphy across every boundary point of $K$ as well as on its interior. On the interval $[-1,1]$ interior holomorphy is vacuous. The continuous function $x\mapsto |x|$ on that interval has no holomorphic extension through $0$, since its restriction has unequal left and right derivatives there.

A finite sum of terms $c/(z-a)^m$, with $m\ge1$ and $a\notin K$, is a rational function holomorphic near $K$. At one center these terms have the same form as a finite principal part. In this proof the poles belong to successive approximants, and the quantity controlled is the error on $K$. Chapter 3 uses Taylor subtraction to keep the principal parts at their prescribed points. [Chapter 3, prescribed principal parts](COMPLEX_PLANE_PRESCRIBED_PRINCIPAL_PARTS_TEXTBOOK_EN.md#a-taylor-subtraction-on-one-disk)

## Lemma 1. A finite Cauchy contour

Let $K$ be a nonempty compact subset of $U\subseteq\mathbb C$, where $U$ is open, and let $f$ be holomorphic on $U$. There is a finite collection $\Gamma$ of oriented line segments in $U\setminus K$ such that for every $z\in K$,
$$
f(z)=\frac{1}{2\pi i}\int_\Gamma\frac{f(\zeta)}{\zeta-z}\,d\zeta.
$$
The integral denotes the sum over the oriented segments. Corners at which several segments meet cause no ambiguity.

**Proof.** Choose $\rho>0$ so that the closed $\rho$-neighborhood of $K$ lies in $U$. One can take half the positive distance from $K$ to the closed complement of $U$, or any positive $\rho$ if $U=\mathbb C$. Tile the plane by closed squares of side $h$ with disjoint interiors and $h\sqrt2<\rho$. Take all the squares that meet $K$. There are finitely many because $K$ is bounded. Every point of a selected square is within $h\sqrt2$ of a point of $K$. Their union $S$ therefore lies in $U$.

Orient each selected square’s boundary counterclockwise. Cancel every pair of oppositely oriented copies of a shared edge. The surviving oriented edges form $\Gamma$. A point of a surviving closed edge cannot be in $K$, since the unselected square on the other side would then meet $K$ and would have been selected. Each point of $K$ is in the interior of $S$. Indeed all the grid squares containing that point are selected, and their union contains a small disk about it. Every surviving edge lies in the boundary of $S$, including its endpoints.

First take $z\in\operatorname{int}S$ off the grid lines. It lies in the interior of exactly one selected square $Q$. On each other square the kernel $\zeta\mapsto f(\zeta)/(\zeta-z)$ is holomorphic in a neighborhood of the square, so the rectangle Cauchy–Goursat theorem gives integral zero. On $\partial Q$ write
$$
\frac{f(\zeta)}{\zeta-z}
=\frac{f(z)}{\zeta-z}+\frac{f(\zeta)-f(z)}{\zeta-z}.
$$
The second quotient extends continuously at $z$ with value $f'(z)$ and is holomorphic away from $z$. Its integral vanishes by rectangle Cauchy–Goursat with a single exceptional interior point. For the first quotient, a ray from $z$ of angle $\theta$ meets $\partial Q$ at distance $s(\theta)>0$. As $\theta$ increases by $2\pi$ this traces the boundary counterclockwise once. The radius $s$ is continuous, periodic and piecewise smooth. On each smooth piece $d\zeta/(\zeta-z)=d\log s+i\,d\theta$. The changes in $\log s$ sum to zero and the angular integral is $2\pi i$. Thus the sum of all square integrals is $2\pi i f(z)$. Internal edge terms cancel because $z$ is off the grid.

The surviving integral depends continuously on $z\in\operatorname{int} S$, since around any such point its denominator is bounded away from zero on the finite union of edges. The off-grid points are dense in $\operatorname{int} S$. Passing to the limit extends the identity to the grid points in that interior and hence to all of $K$. $\square$ [Pinned rectangle Cauchy–Goursat and the compact-neighborhood supply](../sources/SOURCES.md#ch04-runge-sources)

## Lemma 2. Approximation by a finite rational sum

Under the hypotheses of Lemma 1, for every $\eta>0$ there is a finite sum
$$
R(z)=\sum_{j=1}^J\frac{c_j}{z-a_j},\qquad a_j\in\mathbb C\setminus K,
$$
with $\|f-R\|_K<\eta$.

**Proof.** The union $E$ of the surviving edges is a compact subset of $U\setminus K$. The distance between $E$ and $K$ is positive, so $F(\zeta,z)=f(\zeta)/(\zeta-z)$ is uniformly continuous on $E\times K$. Let $L>0$ be the total length of all the surviving edges. Such edges exist because the collection of selected squares is finite and nonempty. Choose a mesh small enough that, on a subsegment of that mesh size and with any tag $a$ on it,
$$
|F(\zeta,z)-F(a,z)|<\frac{2\pi\eta}{2L}
$$
for every $\zeta$ on the subsegment and every $z\in K$. Subdivide every edge with this mesh. If $\Delta_j$ is the signed complex displacement of subsegment $j$ in its given orientation and $a_j$ its tag, the Riemann sum divided by $2\pi i$ equals the displayed $R$ with $c_j=-f(a_j)\Delta_j/(2\pi i)$. The error of each subsegment is bounded by its length times $2\pi\eta/(2L)$ before division by $2\pi$. Summing gives $\|f-R\|_K\le\eta/2<\eta$. The same subdivision works for every $z\in K$. $\square$ [Classical rational approximation, Lebl, Lemma 9.2.1](../sources/SOURCES.md#ch04-runge-sources)

## Lemma 3. Moving a pole in the complement

Let $a,b\in\mathbb C\setminus K$ and $|a-b|<d_b=\min_{z\in K}|z-b|$. Each $(z-a)^{-m}$, for an integer $m\ge1$, can be uniformly approximated on $K$ by finite sums of negative powers of $z-b$. The same holds for every finite sum of negative powers at $a$.

**Proof.** For $z\in K$, write
$$
\frac1{(z-a)^m}
=\frac1{(z-b)^m}
\left(1-\frac{a-b}{z-b}\right)^{-m}
=\sum_{k=0}^{\infty}
\binom{m+k-1}{k}\frac{(a-b)^k}{(z-b)^{m+k}}.
$$
The coefficients come from multiplying $m$ geometric series and counting $m$-tuples of nonnegative integers with sum $k$. With $q=|a-b|/d_b<1$, the tail after degree $k=N$ is bounded on $K$ by
$$
d_b^{-m}\sum_{k>N}\binom{m+k-1}{k}q^k.
$$
The full scalar series sums to $(1-q)^{-m}$, so the bound tends to zero. For a finite sum at $a$, multiply each such tail bound by the modulus of its coefficient and add them. Taking a common sufficiently large truncation makes the total error smaller than any assigned positive tolerance. This allows all the higher powers created by an earlier step to be moved again. $\square$

## The polynomial approximation theorem [Paper]

**Runge’s theorem, polynomial form.** Let $K\subset\mathbb C$ be compact with $\mathbb C\setminus K$ connected. If $f$ is holomorphic near $K$, then for every $\varepsilon>0$ there is a polynomial $p$ with $\|f-p\|_K<\varepsilon$. Choosing tolerances $1,1/2,1/3,\ldots$ gives a sequence converging uniformly on $K$. [Runge’s original paper and modern statements](../sources/SOURCES.md#ch04-runge-sources)

**Proof [Expository].** The empty set is immediate. For nonempty $K$, apply Lemma 2 with $\eta=\varepsilon/3$ to write the first approximation as $R=\sum_{j=1}^J c_j/(z-a_j)$. If the sum is empty, take $p=0$. Otherwise choose a finite point $b$ with $|b|>\max_{z\in K}|z|$. We move all the poles to this one point before approximating by polynomials.

For each $a_j$, there is a polygonal path from $a_j$ to $b$ in $\mathbb C\setminus K$. In any open connected subset of the plane, the points reachable by polygonal paths from a given point form a relatively open set, because a small disk about a reachable point can be traversed by a segment. The remaining points also form a relatively open set, since a disk about any remaining point could contain no reachable point. Connectedness makes the reachable set the whole complement. The image of each polygonal path is compact and disjoint from $K$. Let $d_j>0$ be its distance to $K$. Subdivide the path into $n_j$ steps each of length less than $d_j/2$. If $a_j=b$, use zero steps. For successive endpoints $u,v$ the distance from $v$ to $K$ is at least $d_j$, so the hypothesis of Lemma 3 holds for the move from $u$ to $v$.

Start from the full term $c_j/(z-a_j)$ and at each step approximate the finite sum obtained at the preceding step with error less than $\varepsilon/(3J n_j)$ when $n_j>0$. The coefficient sizes can change at each step. The tail estimate in Lemma 3 lets us choose a new truncation after seeing those coefficients. The triangle inequality bounds the sum of all errors for this term by $\varepsilon/(3J)$, with zero error for a zero-step path. Summing over the original terms yields a finite sum $S_b(z)$ of negative powers at $b$ with $\|R-S_b\|_K<\varepsilon/3$.

To pass to infinity, expand each remaining power at the origin:
$$
(z-b)^{-m}=(-b)^{-m}\sum_{k=0}^{\infty}\binom{m+k-1}{k}(z/b)^k.
$$
Here $q_\infty=\max_{z\in K}|z|/|b|<1$. If $S_b(z)=\sum_{m=1}^M B_m(z-b)^{-m}$, truncating all these series at $k=N$ gives a polynomial with uniform error at most
$$
\sum_{m=1}^M |B_m|\,|b|^{-m}
\sum_{k>N}\binom{m+k-1}{k}q_\infty^k.
$$
This tends to zero, so choose $N$ to get $\|S_b-p\|_K<\varepsilon/3$. A polynomial has no finite pole and can have a pole at infinity, which is the meaning of moving the pole to infinity in this argument. The three errors add to less than $\varepsilon$. $\square$ [Lebl, Lemma 9.2.2 and Theorem 9.2.3](../sources/SOURCES.md#ch04-runge-sources)

## Remarks and the Chapter 17 consumer

- The neighborhood hypothesis is used to enclose $K$ by squares on which $f$ is holomorphic, with room for the surviving edges. Mergelyan’s theorem treats continuous data on $K$ that are holomorphic on $\operatorname{int}K$ when the complement is connected. The proof here uses the neighborhood hypothesis throughout. [Scope and classical sources](../sources/SOURCES.md#ch04-runge-sources)
- In the published disk and annular sector construction, the angular corridor makes the complement of the two compact pieces connected. The positive separation between the pieces allows compatible holomorphic data on their disjoint neighborhoods. Runge applies once for each compact set in that construction. Pointwise convergence permits the cutoff to depend on the individual $z$. Convergence uniformly on compact subsets would require, for each fixed compact set and tolerance, one cutoff for every $z$ in that set. The published polynomials converge pointwise to zero, while their derivatives at zero tend to one. The Cauchy estimate on any fixed circle about zero would force the derivatives to tend to zero if the convergence were uniform there. These are the same polynomials and the same counterexample in Chapter 17. [Published pointwise counterexample](17-behrends-sphere-lemma-and-host-geometry.md#174141-why-dirichlet-series-can-be-differentiated-term-by-term)
- Montel’s compact-neighborhood argument supplies a locally uniform subsequence under a common bound on each compact set. Vitali’s theorem, with those bounds and convergence on a set with an interior accumulation point, gives convergence of the whole sequence. In the situation of the published counterexample, Vitali would force locally uniform convergence if the common compact bounds held. The derivative-limit theorem explains how a locally uniform Cauchy comparison is used to identify the derivative of a holomorphic limit. [Montel](SCALAR_HOLOMORPHIC_MONTEL_NORMAL_FAMILIES_TEXTBOOK_EN.md) · [Vitali](HOLOMORPHIC_VITALI_CONVERGENCE_TEXTBOOK_EN.md) · [Chapter 4, §4.10.33](04-auxiliary-prime-pairs-and-host-fields.md#p13-derivative-limit)

**Source correspondence.** In the archive’s ray-class proof, the two calls to `LSeries_hasDerivAt` use the same strict-abscissa producer. Its common summable majorant feeds the locally uniform holomorphic limit and derivative results. Their proof reads a Cauchy circle on a compact thickening. The rectangle Cauchy–Goursat input to Lemma 1 is present in the same pinned Cauchy development. The finite edge cancellation, uniform Riemann sums and pole moves above are the classical [Expository] proof. The pinned-source search found no declaration for the Runge theorem used here. The source register records the exact read ranges. [Pinned declarations and direct consumers](../sources/SOURCES.md#ch04-runge-sources)
