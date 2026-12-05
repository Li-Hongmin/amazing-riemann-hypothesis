# Counting eigenvalues in separated Gershgorin disks

## Motivation

A row disk tells us where an eigenvalue may lie. If a group of disks is separated from all the others, the rows also tell us how many characteristic roots are in that group. Turning off the off-diagonal entries leaves each row's center fixed. We can count at that diagonal matrix and use a contour in the gap to keep the count as we turn the entries back on. [Chapter 7 finite-matrix companions](07-chains-of-theta-lifts.md#74329-why-fixed-vectors-complement-the-coinvariant-relations)

## Two calculations by hand

**One disk and a two-disk cluster.** Take the real matrix, viewed over $\mathbb C$,
$$
A=\begin{pmatrix}8&1&0\\0&2&2\\0&1&4\end{pmatrix}.
$$
The first diagonal entries of $AA^\dagger$ and $A^\dagger A$ are $65$ and $64$, so $A$ is nonnormal. Its row disks have centers $8,2,4$ and radii $1,2,1$. The last two disks overlap since the distance between their centers is $2<3$. The first disk is disjoint from both since the corresponding center distances are $6>3$ and $4>2$. Expansion along the first column gives
$$
\det(zI-A)=(z-8)\bigl((z-2)(z-4)-2\bigr)=(z-8)\bigl((z-3)^2-3\bigr).
$$
The root $8$ lies in the first disk. Since $1<\sqrt3<2$, the root $3-\sqrt3$ lies between $1$ and $2$ in the second disk, and $3+\sqrt3$ lies between $4$ and $5$ in the third. All three roots are simple. The general count below gives the split $1+2$ before we solve the quadratic.

**Overlapping disks can give a count of two for one disk and zero for the other.** For
$$
B=\begin{pmatrix}0&3\\1&1\end{pmatrix}
$$
the disks have centers $0,1$ and radii $3,1$, and the second disk is contained in the first. The polynomial $z(z-1)-3$ has two simple real roots $(1\pm\sqrt{13})/2$. Since $3<\sqrt{13}<4$, the smaller root is in $(-3/2,-1)$ and the larger in $(2,5/2)$. Both lie in the disk of radius $3$ and both lie outside the disk centered at $1$, whose real slice is $[0,2]$. The union contains two roots. Individual row counts require the separation hypothesis.

## Row disks and root counts

For $A=(a_{ij})\in\mathbb C^{n\times n}$ with rows indexed by $1,\ldots,n$, put
$$
r_i=\sum_{j\ne i}|a_{ij}|,\qquad D_i=\{z\in\mathbb C:|z-a_{ii}|\le r_i\},\qquad
p_A(z)=\det(zI-A).
$$
A radius-zero disk is a singleton. We count disks by their row indices, so equal disks can occur several times. The algebraic multiplicity of $\lambda$ is its order as a root of $p_A$, the exponent of $z-\lambda$ in the factorization over $\mathbb C$. Write $N_S(p)$ for the sum of the root orders of a nonzero polynomial $p$ in a set $S$. The characteristic polynomial is monic of degree $n$, and its roots are the eigenvalues by the determinant test for a nonzero kernel. We use the pinned inclusion $\sigma(A)\subseteq\bigcup_iD_i$ from `eigenvalue_mem_ball`. [Fixed Mathlib proof and the original consumer](../sources/SOURCES.md#ch07-gershgorin-sources)

## A fixed contour in the gap

**Lemma 1 [Expository] (separating compact sets).** Suppose $K,L$ are disjoint nonempty compact subsets of $\mathbb C$. There is a bounded open set $U$ containing $K$ with $\overline U\cap L=\varnothing$. It has a finite oriented boundary chain $\Gamma$ such that, for $w\notin\partial U$,
$$
\frac1{2\pi i}\int_\Gamma\frac{dz}{z-w}=\mathbf 1_U(w).
$$

**Proof.** The continuous distance function $(x,y)\mapsto |x-y|$ attains its minimum $d$ on $K\times L$. A minimum of zero would give a common point. Choose a square grid with square diameter less than $d/3$ and let $F$ be the union of all closed grid squares meeting $K$. There are finitely many because $K$ is bounded. Every $x\in K$ is interior to $F$: all squares incident to $x$ were selected, and together they contain a neighborhood of $x$, including when $x$ lies on an edge or at a vertex. Each point of $F$ is within one square diameter of $K$, so $F\cap L=\varnothing$. Take $U=\operatorname{int}F$. Each selected square is the closure of its interior, so $F=\overline U$.

Sum the counterclockwise boundaries of the selected squares, cancelling each common edge with its reverse. This gives $\Gamma$ supported on $\partial U$, since each surviving edge separates a selected square from an unselected one. Conversely, a boundary point in the interior of a grid edge has one selected and one unselected neighbor. A boundary vertex has both types among its incident squares, so is an endpoint of a surviving edge. The finite edge sum defines the integral even if two pieces meet at a vertex or the union has holes.

For $w$ off the grid lines, compute on each square before cancellation. If $w$ is interior, the counterclockwise square integral of $1/(z-w)$ is $2\pi i$. This is the simple-pole integral proved in Chapter 4 for a rectangle, with the pole strictly between both pairs of sides. If $w$ is exterior, the integrand is holomorphic on a neighborhood of the closed square and the integral vanishes by Cauchy's theorem. The interiors of the squares are disjoint, so the sum is precisely the asserted indicator. For $w\notin\partial U$ lying on a grid line, take points off the grid lines tending to $w$ in a small open ball avoiding $\partial U$. Membership in $U$ is constant in the ball. The integrands converge uniformly on the surviving edges because $w$ has positive distance from them. Passing to the limit proves the identity. [Chapter 4 rectangular simple-pole calculation](04-auxiliary-prime-pairs-and-host-fields.md#4874-the-conditional-shift-theorem)

**Lemma 2 [Expository] (counting with the fixed contour).** Let $p_t$ be monic polynomials of a common degree with coefficients continuous on $[0,1]$. If $p_t$ has no zeros on $\partial U$ for any $t$, then $N_U(p_t)$ is constant.

**Proof.** At a fixed $t$, factor $p_t$ into its distinct linear factors with their positive exponents $m_w$. Differentiation gives $p_t'(z)/p_t(z)=\sum_w m_w/(z-w)$ on $\Gamma$, where the prime is differentiation in $z$. Lemma 1 gives
$$
N_U(p_t)=\frac1{2\pi i}\int_\Gamma\frac{p_t'(z)}{p_t(z)}\,dz .
$$
This is the polynomial argument principle on the chosen contour. Each $p_t$ is entire and the boundary is free of zeros, so the factors and the logarithmic derivative can be used there. The continuous positive function $|p_t(z)|$ on the compact set $[0,1]\times\partial U$ has positive minimum. Both the numerator and denominator are jointly continuous there by their finite coefficient expansions, so the quotient varies uniformly on the edges as $t$ varies. If $\ell$ is the sum of their lengths, the change in the normalized integral is at most $\ell/(2\pi)$ times the supremum of the change of the quotient. The count is therefore a continuous integer-valued function on the connected interval $[0,1]$, hence constant. The factorization is used separately at each $t$. [Chapter 4 disk argument principle and its continuity proof](04-rouche-boundary-perturbation.md#the-argument-principle-on-a-disk)

## Counting the roots of the matrix

**Theorem 3 [Expository] (separated Gershgorin disks).** Let $J\subseteq\{1,\ldots,n\}$ have $k$ elements. If
$$
K=\bigcup_{i\in J}D_i,\qquad L=\bigcup_{i\notin J}D_i,\qquad K\cap L=\varnothing,
$$
then $N_K(p_A)=k$. The union $K$ may have several connected components.

**Proof.** For $k=0$ the union is empty and the count is zero. For $k=n>0$ every root is in the full union by inclusion and the monic degree gives total multiplicity $n$. When $n=0$ the determinant is the empty product $1$ and $k=0$.

Suppose $0<k<n$. Both unions are nonempty and compact, since each is a finite union of closed bounded disks. Use the same $U$ and $\Gamma$ from Lemma 1 for the entire path
$$
D=\operatorname{diag}(a_{11},\ldots,a_{nn}),\qquad A(t)=D+t(A-D),\qquad p_t(z)=\det(zI-A(t)).
$$
The centers for $A(t)$ are the original $a_{ii}$ and the radii are $tr_i\le r_i$. By the cited inclusion every root lies in $K\cup L$ for all $0\le t\le1$. Since $K\subset U$ and $L$ is outside $\overline U$, there is no boundary root and $N_U(p_t)=N_K(p_t)$. The determinant expansion writes $p_t(z)$ as a finite signed sum of products of entries affine in $(t,z)$. Its coefficients in $z$ are polynomials in $t$, with the coefficient of $z^n$ equal to $1$. Lemma 2 therefore applies.

At $t=0$ the polynomial is $\prod_{i=1}^n(z-a_{ii})$. Each index in $J$ contributes one factor with center in $U$ and every other center lies outside $\overline U$. If centers repeat, their factors add their exponents at the same root. Thus $N_U(p_0)=k$ and $N_K(p_A)=N_U(p_1)=k$. This argument also counts any multiple roots at intermediate parameters and at the endpoint.

**Corollary 4 [Expository] (strict row diagonal dominance).** If $|a_{ii}|>\sum_{j\ne i}|a_{ij}|$ for every $i$, every row disk excludes $0$. Gershgorin inclusion gives $p_A(0)\ne0$. Since $p_A(0)=(-1)^n\det A$, the matrix is invertible. The empty matrix is included with determinant $1$. For example, $B+4I$ from the overlap calculation has diagonal moduli $4,5$ and row radii $3,1$, so it is invertible. Direct multiplication of the diagonal terms and subtraction of the off-diagonal product give $4\cdot5-3\cdot1=17$. The pinned `det_ne_zero_of_sum_row_lt_diag` proves the consequence directly from inclusion. [Fixed Mathlib corollary](../sources/SOURCES.md#ch07-gershgorin-sources)

## Touching disks and the limits of the count

**Tangency.** For $\begin{pmatrix}0&1\\-1&2\end{pmatrix}$ the closed disks of radius $1$ centered at $0$ and $2$ meet at $1$. The characteristic polynomial is $z(z-2)+1=(z-1)^2$. One eigenvalue of order two lies at the point of contact, in both disks. A split into the two individual rows fails the disjointness test. Tangencies and overlaps among disks *inside* a selected union are allowed because the contour uses only the gap to the remaining disks. A root on the boundary of an original disk causes no difficulty when that disk is wholly inside $U$.

**Eigenvectors.** Even a separated union can contain a defective eigenvalue. For $\begin{pmatrix}8&1&0\\0&2&1\\0&0&2\end{pmatrix}$ the first row disk is disjoint from the last two. The last two account for the double root $2$, yet the eigenvector equations are $6x_1+x_2=0$ and $x_3=0$. The kernel consists of $(x_1,-6x_1,0)^{\mathsf T}$, a line. The disk count supplies no eigenbasis condition number. The related perturbation statements use their own eigenbasis or Hermitian hypotheses. [Bauer–Fike](07-bauer-fike.md) · [Davis–Kahan](07-davis-kahan.md)

## The fixed sources and the Gram application

**[Lean, read] Characteristic coefficients and spectrum.** The pinned universal characteristic polynomial specializes coefficientwise to the characteristic polynomial of a matrix. A2 uses this identity and continuity of multivariable polynomial evaluation in `GlobalTheory.TypeLeaf.continuous_charpoly_coeff_of_matrix`. The next proof, `charpoly_eq_of_dense`, extends coefficient equality from a dense subset, and the inertia argument uses the resulting equality at the original inertia element. The pinned `upperHemicontinuous_spectrum` gives local containment of the spectrum as a set. A2 also constructs continuous root branches near a separable specialization using the implicit function theorem and applies them to the embeddings associated with a primitive element. The fixed-contour proof here allows multiple roots. [Declaration and consumer locators](../sources/SOURCES.md#ch07-gershgorin-sources) · [Chapter 9 spectral containment](09-spectrum-upper-hemicontinuity.md)

**[Lean, read] The determinant of the same near-identity matrix.** In A2, `norm_det_one_add_sub_one_le_exp` takes an $m\times m$ complex matrix $M$ with entries bounded by $\varepsilon\ge0$. For each characteristic root $\mu$ of $I+M$, the proof shifts the spectral parameter to $\mu-1$ for $M$ and uses `eigenvalue_mem_ball` to get $|\mu-1|\le m\varepsilon$. The root multiset has cardinality $m$ and product $\det(I+M)$. The multiset estimate gives
$$
|\det(I+M)-1|\le \exp(m^2\varepsilon)-1.
$$
The signed-minor proof applies this to the actual perturbation $M=\operatorname{diag}(j\circ e)(G-\operatorname{diag}j)_{e,e}$, with $j$ a sign pattern and $e$ an injective index map for the principal submatrix. In `dmin_rmul_near_one` the full and leading minors of the perturbed Gram matrix then give domain membership, nonvanishing leading minors and bounds on their log norms. The chart consumer `chart_ball_sizes` uses the same near-identity matrix `nmat X z` with its entry bound, obtaining the domain and log estimates at the original chart point. [Perron companion’s original determinant reading](07-perron-frobenius.md#conventions-and-source-reading) · [Exact A2 calls](../sources/SOURCES.md#ch07-gershgorin-sources)

**[Expository] Scope for P17/P7.** The archived chain spends a uniform bound on every root and the total degree. The new count spends a gap between two unions of row disks. It gives spectral multiplicities for a specified finite matrix under that gap hypothesis. The book's separate Gram perturbation arguments use supplied frames and their own estimates. The counting theorem supplies no new Gram or RH existence assertion. [Chapter 7 Gram correction](07-unitary-newton-gram-defect.md#remarks-on-the-hypotheses-and-the-original-call)
