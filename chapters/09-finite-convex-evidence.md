# Carathéodory, Radon, and Helly in finite-dimensional convex geometry

[Expository] Three finite-dimensional proofs in the lattice setting of Chapter 9. [Chapter 9](09-heights-slopes-and-near-orthogonality.md#finite-convex-constraints) · [Source map](../sources/SOURCES.md#ch09-finite-convex-evidence-sources)

## Motivation

A finite-dimensional Hermitian space has a norm and an underlying real vector space. In real affine coordinates of dimension $d$, a list of lattice vectors generates a convex hull, and a family of norm bounds can define an intersection of convex regions. How many original points are enough to exhibit a given point of the hull? How many constraints are enough to exhibit infeasibility? Carathéodory answers the first question and Helly the second. Radon's partition supplies the intersection point in Helly's proof.

For a complex Hermitian space of complex dimension $m$, the underlying real dimension is $2m$. The coefficients of convex combinations are real. For a Euclidean lattice one may work in its real span. If $\lVert u-a\rVert,\lVert v-a\rVert\le r$ and $0\le t\le1$, then
$$
\lVert (1-t)u+tv-a\rVert\le (1-t)\lVert u-a\rVert+t\lVert v-a\rVert\le r.
$$
Thus each norm bound defines a convex set. Inverse images of balls under affine maps give further convex constraints, since an affine map preserves the displayed interpolation. A norm bound on a linear map at every member of a finite list holds on their convex hull with the same radius. [Chapter 9 interface](#the-chapter-9-interface)

## Two planar examples

**Four original points and one vanished weight.** Use the lattice points
$$
p_1=(0,0),\quad p_2=(2,0),\quad p_3=(2,2),\quad p_4=(0,2).
$$
The weights $\lambda=(1,2,3,4)/10$ sum to one and give
$$
x=(2(2+3)/10,\,2(3+4)/10)=(1,7/5).
$$
The signed vector $a=(1,-1,1,-1)$ has sum zero and $\sum_i a_i p_i=0$, since $p_1+p_3=p_2+p_4$. The two positive entries of $a$ give ratios $1/10$ and $3/10$. Subtracting $(1/10)a$ gives
$$
\lambda'=(0,3,2,5)/10,\qquad
\sum_i\lambda_i'=1,\qquad
\sum_i\lambda_i' p_i=(2(3+2)/10,\,2(2+5)/10)=(1,7/5).
$$
The sign classes also give the shared diagonal midpoint $(p_1+p_3)/2=(p_2+p_4)/2=(1,1)$.

**Three half-planes.** Take $C_1=\{(x,y):x\ge0\}$, $C_2=\{(x,y):y\ge0\}$, and $C_3=\{(x,y):x+y\le-1\}$. Their pairwise intersections contain $(0,0)$, $(0,-1)$ and $(-1,0)$ for the pairs $(1,2)$, $(1,3)$ and $(2,3)$, respectively. The first two bounds force $x+y\ge0$, so the triple intersection is empty. Testing pairs in the plane can miss infeasibility.

## Convex sets, hulls, and affine relations

A set $C$ is convex if it contains $(1-t)u+tv$ for all $u,v\in C$ and $0\le t\le1$. A finite convex combination is a sum $\sum_{i=1}^k\lambda_i p_i$ with $k\ge1$, $\lambda_i\ge0$, and $\sum_i\lambda_i=1$. The indices with positive weight are its support. The convex hull $\operatorname{conv} S$ is the smallest convex set containing $S$, equivalently the intersection of all convex supersets of $S$. In particular $\operatorname{conv}\varnothing=\varnothing$.

**Lemma (finite combinations).** The convex hull consists of all finite convex combinations of points of $S$.

**Proof.** A weight-one singleton gives each point of $S$. To combine two finite combinations with mixing parameter $t$, scale the first list of weights by $1-t$ and the second by $t$. The resulting weights are nonnegative and sum to one, so the set of all finite combinations is convex. Conversely, every convex set contains all finite combinations of its points by induction on the number of positive weights. With one positive weight the claim is membership of that point. With at least two, take a weight $b$ with $0<b<1$, divide the remaining weights by $1-b$, and apply convexity to the combination of the remaining points and the point with weight $b$. This proves both inclusions. $\square$

**Lemma (finite affine dependence).** For any list of $k>d+1$ points in $\mathbb R^d$ there is a nonzero coefficient vector $a$ with
$$
\sum_{i=1}^k a_i=0,\qquad \sum_{i=1}^k a_i p_i=0.
$$
Every such nonzero vector has a positive and a negative entry. A list is affinely independent if the two equations have only the zero solution.

**Proof.** The $k$ columns $(p_i,1)$ in $\mathbb R^{d+1}$ give a homogeneous system with more columns than rows. Take a nonzero kernel vector. The first $d$ rows give the vector identity, and the last row gives the scalar identity. If all coefficients had the same weak sign, a nonzero entry would force the sum to have strict sign. $\square$

## Carathéodory's convex-hull theorem

For any $S\subseteq\mathbb R^d$, each $x\in\operatorname{conv} S$ is a convex combination of at most $d+1$ points of $S$.

**Proof by weight elimination.** Start with a finite representation and discard zero weights. If the positive support has size $k>d+1$, solve the two affine equations of the lemma on that support. Compute
$$
t=\min_{a_i>0}\frac{\lambda_i}{a_i},\qquad
\lambda_i'=\lambda_i-ta_i.
$$
The minimum is over a finite nonempty set of strictly positive ratios. At an index attaining it the new weight is zero. For $a_i>0$, the minimum gives $ta_i\le\lambda_i$. For $a_i=0$ the weight stays positive, and for $a_i<0$ it increases. Both invariants follow from the affine equations:
$$
\sum_i\lambda_i'=\sum_i\lambda_i-t\sum_i a_i=1,\qquad
\sum_i\lambda_i' p_i=\sum_i\lambda_i p_i-t\sum_i a_i p_i=x.
$$
Discard every zero weight and repeat on the remaining support. Each iteration lowers the size by at least one, and total weight one keeps it nonempty. Starting from $k_0$ positive weights, at most $\max(0,k_0-d-1)$ steps reach the bound. One can also continue while any affine relation exists, obtaining an affinely independent support. $\square$

**Sharpness.** In $\mathbb R^d$ take $S=\{0,e_1,\ldots,e_d\}$, where $e_i$ are the coordinate vectors. At the centroid, each coordinate is $1/(d+1)$ and forces that weight on the corresponding $e_i$. The remaining weight at $0$ is $1/(d+1)$. All $d+1$ generators are required. If $S$ lies in a smaller affine space, the theorem applies in affine coordinates of that space.

## Radon's partition theorem

Any indexed list of $d+2$ points in $\mathbb R^d$ admits a partition of its indices into two nonempty parts such that the convex hulls of the corresponding points intersect.

**Proof.** Take a nonzero affine relation from the lemma. Let $P=\{i:a_i>0\}$, $N=\{i:a_i<0\}$ and $Z=\{i:a_i=0\}$. The scalar equation gives the common positive mass
$$
M=\sum_{i\in P} a_i=\sum_{i\in N}(-a_i)>0.
$$
The vector equation gives
$$
\sum_{i\in P}\frac{a_i}{M}p_i
=
\sum_{i\in N}\frac{-a_i}{M}p_i.
$$
Both sides are convex combinations with total weight one. Assign all zero indices to $P$ to obtain the partition $P\cup Z$ and $N$. Both parts are nonempty, and the equal vector lies in both hulls. $\square$

The proof applies to any affinely dependent finite list. The $d+1$ simplex vertices above give the lower limit for a dimension-only guarantee. If two disjoint groups of those vertices had intersecting hulls, subtracting their convex representations would give a nonzero affine relation. The first $d$ coordinates force the coefficients at $e_i$ to vanish and the sum condition then forces the coefficient at $0$ to vanish as well.

## Finite Helly's theorem

Let $C_1,\ldots,C_n$ be convex subsets of $\mathbb R^d$. If the intersection of every subfamily of at most $d+1$ members is nonempty, then $\bigcap_{i=1}^n C_i$ is nonempty.

**Proof.** Use induction on $n$. For $n\le d+1$ the hypothesis includes the whole family. For $n=d+2$, choose $p_i\in\bigcap_{j\ne i}C_j$ for each $i$ by the hypothesis. Apply Radon to these $d+2$ indexed points, giving parts $A,B$ and a point $q$ in both hulls. For any $j$, use the part that excludes $j$. Every point indexed by that part belongs to $C_j$ by its choice, so convexity places its hull in $C_j$. Thus $q$ belongs to every $C_j$.

For $n\ge d+3$, define $D=C_{n-1}\cap C_n$, which is convex, and consider the shorter list $C_1,\ldots,C_{n-2},D$. A subfamily with at most $d+1$ members that omits $D$ intersects by the original hypothesis. A subfamily containing $D$ and $k$ old sets has $k\le d$. Expand $D$ into its two defining sets. If $k+2\le d+1$, the original hypothesis applies. If $k+2=d+2$, every subfamily of that expanded list of at most $d+1$ members meets by the original hypothesis, so the already proved $d+2$ case applies. Thus the shorter list satisfies the hypothesis. By induction it has a common point, and membership in $D$ gives membership in both original sets. $\square$

The proof uses only convexity and finiteness, so the sets can be open or closed, bounded or unbounded. Equivalently, an empty intersection has a subfamily of at most $d+1$ members with empty intersection.

**Sharpness.** For $d\ge1$ take the $d$ half-spaces $x_i\ge0$ and the half-space $\sum_i x_i\le-1$. Omit the last one and use $0$. Omit the $i$th coordinate constraint and use $-e_i$. Every proper subfamily has a witness, while all $d+1$ inequalities are inconsistent.

## Conventions and the infinite version

- **Dimension zero.** The space $\mathbb R^0=\{0\}$ has just one point. The hull of a nonempty set is that singleton with weight one, and the empty hull is empty. A two-entry list splits into singleton index sets whose hulls both equal $\{0\}$. A family of subsets with all singleton subfamilies meeting consists entirely of copies of $\{0\}$. One test is necessary, since the family with one empty member passes the zero-member test.
- **Empty and short families.** The intersection indexed by the empty family is the whole ambient space. When $n<d+1$, testing exactly $d+1$ constraints is vacuous, whereas the at-most hypothesis includes the full family. For $n\ge d+1$ the exact-size version suffices because every smaller subfamily extends to one of size $d+1$ and its intersection contains the intersection of the larger family.
- **Repeated points and sets.** Radon's partition is a partition of indices. Two equal entries can lie on opposite sides and immediately give a shared point. For a set of distinct points, the indexed partition gives disjoint point sets as well. Repeated generators in a convex combination can be consolidated by adding their weights. Repeated constraints can retain their indices throughout Helly's proof.
- **Infinite families.** For a nonempty family of closed convex sets with at least one compact member $K$, the at-most hypothesis gives the finite intersection property by finite Helly. The sets $K\cap C_i$ are closed in the compact space $K$. If their common intersection were empty, their complements in $K$ would give an open cover with a finite subcover, contradicting the finite intersection property. Some extra hypothesis is essential. The closed rays $[j,\infty)$ for positive integers $j$ have all finite intersections nonempty and empty full intersection. The open intervals $(0,1/j)$ show that boundedness alone is insufficient.

## The Chapter 9 interface

The archive's short-vector proof uses the real Euclidean unit ball. It supplies compactness, convexity, symmetry and interior membership to the successive-minima vector construction and the Minkowski product bound. The resulting vectors are lattice members and linearly independent. The class-set finiteness proof consumes the short-vector theorem. P9's slope inequality uses slope characterization and saturation, and the height-chain argument uses local operator bounds and the composed height inequality. Static source inspection found no P9 call to the three convex-geometry theorems. The link is through the ambient real space and its convex norm constraints. In a finite list of real norm constraints with empty intersection, Helly gives at most $d+1$ original constraints that already force emptiness. If a point is furnished as a real convex combination of short lattice vectors, Carathéodory bounds the number of those vectors needed in its representation. [Pinned bodies and call sites](../sources/SOURCES.md#ch09-finite-convex-evidence-sources)

Real feasibility gives no integrality guarantee. In the standard $\mathbb Z^2$ lattice, the closed balls of radius $3/4$ around $(0,0)$ and $(1,1)$ contain their common midpoint $(1/2,1/2)$, since its squared distance from each center is $1/2<9/16$. The first ball has only $(0,0)$ as a lattice point, and this point lies outside the second. The finite convex results supply neither a replacement for Bost's slope inequality nor the original-vertex common deletion required by the unsuccessful discrete CBGJ arguments. Deleting a positive weight preserves a real barycenter. Deleting a graph vertex must satisfy the original discrete constraints.

The historical sources are Constantin Carathéodory's convex-domain argument, Johann Radon's partition and early published proof of Helly's result, and Eduard Helly's own paper. The shared surname also occurs in complex analysis, where the [Jordan-boundary theorem](CARATHEODORY_JORDAN_BOUNDARY_TEXTBOOK_EN.md) and Borel–Carathéodory answer different questions. [Original editions and attribution](../sources/SOURCES.md#ch09-finite-convex-evidence-sources)
