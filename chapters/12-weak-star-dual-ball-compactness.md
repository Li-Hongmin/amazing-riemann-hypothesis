# Weak-star compactness of dual balls

**Chapter 12 · Companion to quotient norms and dual distance**

## Motivation

The quotient distance theorem tests one vector against the family of continuous functionals that annihilate a subspace and have norm at most one. Hahn–Banach supplies a functional realizing the distance. A separate question concerns the whole family. If we retain the same norm budget, what kinds of limits of functionals can we take? The topology for this question records the value of a functional at each fixed vector. [Quotient norms and dual distance](12-closed-subspace-quotient-and-dual-distance.md#separation-and-the-distance-formula)

## Two worked examples

**The dual unit ball of $\ell^1$.** Write $e_j$ for the vector with a single one at $j$. For a bounded scalar sequence $a=(a_j)$, define
$$
L_a(x)=\sum_{j=1}^{\infty} a_jx_j,\qquad x\in\ell^1.
$$
Over either $\mathbb R$ or $\mathbb C$ this is linear in $x$. The series is absolutely convergent and $|L_a(x)|\le\sup_j|a_j|\,\|x\|_1$. Testing $e_j$ gives $\|L_a\|\ge |a_j|$ for every $j$, hence equality with the supremum. Conversely, for a bounded linear $L$, the coordinates $a_j=L(e_j)$ are bounded by $\|L\|$. On each truncation of $x$, linearity gives the corresponding partial sum, and the truncations converge in $\ell^1$. Continuity gives $L=L_a$. Thus the unit ball consists of all tuples with $|a_j|\le1$.

Suppose a net of such tuples converges in every coordinate to $a$. The scalar closed unit disk contains each $a_j$. Given $x\in\ell^1$ and $\epsilon>0$, take $N\ge1$ with $2\sum_{j>N}|x_j|<\epsilon/2$. Eventually all of the first $N$ coordinate differences are less than $\epsilon/(2(1+\sum_{j\le N}|x_j|))$, since there are finitely many tests. Then
$$
|L_{a^{(i)}}(x)-L_a(x)|\le
\sum_{j\le N}|a_j^{(i)}-a_j|\,|x_j|+2\sum_{j>N}|x_j|<\epsilon.
$$
The same estimate gives continuity of each $a\mapsto L_a(x)$ in the coordinate product topology. Each coordinate is the evaluation at $e_j$. The two topologies therefore coincide on the ball. It is the compact countable product of intervals over the reals and of disks over the complex numbers. For instance the tuple with its only one at $n$ gives $L_{e_n}(x)=x_n\to0$ for each $x\in\ell^1$, while $\|L_{e_n}\|=1$.

**Coordinate functionals on $\ell^2$.** Define $P_n(x)=x_n$ on $\ell^2$. The inequality $|x_n|^2\le\sum_j |x_j|^2$ gives $\|P_n\|\le1$, and $P_n(e_n)=1$ gives equality. For $m\ne n$,
$$
|P_n(x)-P_m(x)|^2\le 2(|x_n|^2+|x_m|^2)\le 2\|x\|_2^2.
$$
At $x=(e_n-e_m)/\sqrt{2}$ the difference is $\sqrt{2}$ and $\|x\|_2=1$. Thus $\|P_n-P_m\|=\sqrt{2}$. For every fixed $x\in\ell^2$ the summability of $|x_j|^2$ forces $x_n\to0$. The entire sequence converges in the weak-star topology to zero and has no norm-Cauchy subsequence.

## Definitions

Let $E$ be a normed space over $\mathbb K=\mathbb R$ or $\mathbb C$. Its continuous dual $E'$ has operator norm $\|L\|=\sup_{\|x\|\le1}|L(x)|$. The **weak-star topology** $\sigma(E',E)$ is the coarsest topology making each evaluation $p_x(L)=L(x)$ continuous. Neighborhoods have a basis given by finitely many inequalities $|(L-L_0)(x_j)|<\epsilon_j$ with $\epsilon_j>0$. This follows by taking inverse images of scalar open disks, then finite intersections. Hence a net converges precisely when it converges under every evaluation. The map $J(L)=(L(x))_{x\in E}$ into the product $\mathbb K^E$ is injective and induces the topology just defined. Its inverse onto its range is continuous by the same evaluation tests. In particular this topology is Hausdorff. The norm topology makes all $p_x$ continuous by $|(L-G)(x)|\le\|L-G\|\|x\|$. The weak topology on $E'$ uses all continuous linear functionals on the normed space $E'$, hence tests against $E''$.

The **polar** of $S\subset E$ is
$$
S^\circ=\{L\in E': |L(x)|\le1\text{ for every }x\in S\}.
$$
For a subspace $M$, $M^\circ=M^\perp$. Indeed, if some $L(x)\ne0$ on $M$, testing arbitrary scalar multiples of $x$ violates the polar bound. The converse follows by evaluating to zero. The polar of the closed unit ball of $E$ is the closed unit ball of $E'$ by definition of the operator norm.

## Product compactness and the closed image

**Product compactness.** Use the Tychonoff theorem proved in Chapter 15. In the pinned product step, an ultrafilter containing the product of the compact coordinate sets pushes forward to an ultrafilter containing each coordinate set. Choose a limit in that set for each pushforward. Finite intersections of inverse images of coordinate neighborhoods belong to the original ultrafilter, so it converges to the tuple of chosen limits. This applies to a product indexed by all vectors of $E$. [Tychonoff theorem and ultrafilter criterion](15-two-proofs-side-by-side.md#ch15-tychonoff-haar-content)

**Lemma (closure of a norm-bounded family). [Lean, read]** Suppose $A\subset E'$ satisfies $\|L\|\le C$ for all $L\in A$ with $C\ge0$. Every point of the product closure of $J(A)$ is $J(L)$ for some $L\in E'$ with $\|L\|\le C$. If $A$ is weak-star closed, $J(A)$ is closed in $\mathbb K^E$.

**Proof.** For every pair $x,y\in E$ the map $u\mapsto u(x+y)-u(x)-u(y)$ on the product is continuous because it combines finitely many projections with scalar operations. Its zero set is closed. For every $\lambda\in\mathbb K$ and $x\in E$, the zero set of $u\mapsto u(\lambda x)-\lambda u(x)$ is closed for the same reason. The constraint $|u(x)|\le C\|x\|$ is the inverse image of a closed interval under the continuous function $u\mapsto |u(x)|$. Every one of these closed conditions contains $J(A)$ and hence its closure. The equations make the limiting tuple a scalar-linear map $L(x)=u(x)$, including $L(0)=0$. The inequality gives $|L(x)-L(y)|\le C\|x-y\|$, so $L$ is continuous and $\|L\|\le C$. The closure point is therefore in the range of $J$. The embedding identifies closure in its range with weak-star closure. If $A$ is weak-star closed, this $L$ lies in $A$. $\square$

## Banach–Alaoglu

**Theorem. [Lean, read]** Every norm-bounded, weak-star closed subset $A$ of $E'$ is weak-star compact. In particular, the dual norm ball
$$
B_R(L_0)=\{L\in E':\|L-L_0\|\le R\}
$$
is weak-star closed and compact for every real radius $R$. The polar of every neighborhood of zero in $E$ is weak-star compact.

**Proof.** If $\|L\|\le C$ on $A$, then $J(A)$ lies in
$$
D=\prod_{x\in E}\{z\in\mathbb K: |z|\le C\|x\|\}.
$$
For each coordinate the scalar closed disk is compact by finite-dimensional Heine–Borel, with real disks given by closed intervals. The product lemma gives compactness of $D$. The closure lemma gives closedness of $J(A)$ in the product, hence in $D$. Thus $J(A)$ is compact, and its image under the continuous inverse of $J|_A$ is $A$. In particular, for $B_R(0)$ with $R\ge0$ the closed image in $D$ is exactly the set satisfying all the linear equations in the closure lemma. Each coordinate disk supplies the exact pointwise bound needed for the converse inclusion.

For a ball of radius $R\ge0$ centered at $L_0$, the condition is equivalent to $|L(x)-L_0(x)|\le R\|x\|$ for every $x$. One direction is the operator bound. The other follows by testing all vectors of norm at most one. These are weak-star closed inequalities, and the triangle inequality gives the common bound $\|L_0\|+R$. A negative radius gives the empty set.

For any $S$, $S^\circ$ is an intersection of inverse images of the scalar closed unit disk under evaluations. If $S$ contains an open ball about zero of radius $r>0$, then for each $x\ne0$ and $0<t<r$, the point $tx/\|x\|$ belongs to $S$. The polar bound gives $|L(x)|\le\|x\|/t$ and letting $t$ increase to $r$ gives $\|L\|\le1/r$. This uniform bound supplies compactness. $\square$

**Reading the fixed proof.** The five named declarations in `Analysis/Normed/Module/WeakDual.lean` use the topology induced by evaluation into a product. Mathlib gives `WeakDual` the operator-norm bornology of `StrongDual`, so `IsBounded` is a uniform operator-norm bound. The closed-image theorem for `ContinuousLinearMap` first produces a semilinear map from a point in the ambient product closure, then obtains its continuity from the coordinate inequalities with one common constant. Weak-star closedness puts the bundled map back in the original set. The compactness producer uses the closure of each evaluation image. Evaluation is Lipschitz in the operator norm, so its image is bounded, and in a proper codomain its closure is compact. The product contains the closure of the full image and gives its compactness by the ultrafilter product lemma. For a closed image, taking its closure changes nothing. The induced embedding then transfers compactness back to the weak dual. The ball wrapper uses both the centered evaluation constraints and norm boundedness. The polar wrapper uses evaluation closedness and a common bound from a neighborhood. [Pinned declaration map](../sources/SOURCES.md#ch12-weak-star-compactness-sources)

**Field and completeness.** At the pin the compactness declarations take a nontrivially normed field with `ProperSpace` on the scalar field. The continuous-map producer allows isometric scalar-ring homomorphisms and a proper codomain. Its source can be seminormed. Closed-image and ball-closedness statements use Hausdorff normed scalar values and require no scalar properness. For the polar over a general nontrivially normed field, choose $a$ with $|a|>1$. For $x$ of positive norm, choose an integer $n$ so that $r/|a|\le |a^n|\|x\|<r$. Then $a^nx\in S$ and $|L(x)|\le |a|\|x\|/r$. At a seminorm-zero vector, all $a^nx$ lie in the neighborhood and $|L(x)|\le |a|^{-n}$ for all positive integers $n$, so $L(x)=0$. This explains the scalar-power budget in the pinned polar proof. The sharp reciprocal bound above uses real scaling available over $\mathbb R$ and $\mathbb C$. The compactness proof uses no completeness of $E$. The scalar `ProperSpace.isCompact_closedBall` supplies compactness in the given scalar metric. `WeakDual.isCompact_closedBall` concerns the operator-norm ball as a set with the weak-star topology. For a general nontrivially normed field, the operator norm in this statement is the least constant in the global pointwise bound. The unit-ball supremum formula used here over the reals and complexes relies on the available scalar rescalings. [Fixed field and operator declarations](../sources/SOURCES.md#ch12-weak-star-compactness-sources)

## A metric from one dense sequence

**Theorem.** Let $E$ be separable and choose a norm-dense sequence $(x_n)_{n\ge1}$ in $E$. On $B_R(0)$ for $R\ge0$, the metric
$$
d(L,G)=\sum_{n=1}^{\infty}2^{-n}\min\{1,|(L-G)(x_n)|\}
$$
induces the weak-star topology. Every sequence in the ball has a weak-star convergent subsequence with limit in the ball.

**Proof.** The series converges by its geometric bound. Symmetry is immediate and the triangle inequality follows term by term from the scalar triangle inequality and subadditivity of $s\mapsto\min(1,s)$ on $s\ge0$. If $d(L,G)=0$, all tested values agree. Given $x$, choose $x_n$ arbitrarily close to $x$. Since $|(L-G)(x)|\le2R\|x-x_n\|+|(L-G)(x_n)|$, the evaluations agree everywhere and $L=G$. This includes the radius-zero ball.

For fixed $G$, each partial sum is weak-star continuous in $L$ and the tails are uniformly bounded by $2^{-N}$ past the $N$th term. Therefore $L\mapsto d(L,G)$ is weak-star continuous and metric balls are weak-star open. Conversely, given $x\in E$ and $\epsilon>0$, choose $x_n$ with $2R\|x-x_n\|<\epsilon/2$, taking any index when $R=0$. If $d(L,G)<2^{-n}\min(1,\epsilon/2)$ then $|(L-G)(x_n)|<\epsilon/2$ by the $n$th summand. The displayed estimate then gives $|(L-G)(x)|<\epsilon$. Thus every evaluation is continuous for the metric and it induces the claimed topology.

Compactness has already been proved. For any sequence in the ball, the closures within the ball of all its successive tails are nested nonempty closed sets. Compactness gives a common point $L$. Each ball about $L$ meets every tail, so recursively take an index larger than the preceding one with distance to $L$ less than $1/k$ at step $k$. This is a subsequence converging to $L$ in the metric and therefore weak-star. For an arbitrary center, translation gives the same conclusion. $\square$

The pinned sequential route proves continuity and separation for evaluation at `denseSeq E n` by extending equality from the dense range. On any compact subset it embeds into a countable product of metric scalar spaces by compactness of the domain and Hausdorffness of the target. The metric-space compactness instance gives sequential compactness of the subtype and the inclusion transfers subsequences to the weak dual. The explicit truncated sum and the $2R$ estimate above show directly why the dense tests suffice on the ball. [Sequential declarations](../sources/SOURCES.md#ch12-weak-star-compactness-sources)

## Boundaries and reading notes

**Compactness without subsequence extraction.** Let $I$ be the power set of $\mathbb N$ and take $E=\ell^1(I)$ over either scalar field. Each $x$ has countable support because for each positive integer $k$ the set of indices with $|x(S)|\ge1/k$ is finite. For each integer $n$, define $L_n(x)=\sum_{S\in I}\mathbf 1_S(n)x(S)$. The series is absolutely convergent and $|L_n(x)|\le\|x\|_1$, with equality at the unit coordinate indexed by $\{n\}$. Given any subsequence $(L_{n_j})$, take $S=\{n_{2j}:j\ge1\}$. Evaluation at $e_S$ alternates between zero and one. Thus no subsequence converges weak-star, while the ball is compact. The space is nonseparable since its uncountably many unit coordinates are pairwise at distance two. Compactness in general provides convergent subnets in the compact set.

**Where the two hypotheses enter.** The open dual unit ball in the one-dimensional real example $E=\mathbb R$ misses the limit of $L_n(x)=(1-1/n)x$, so weak-star closedness matters even with a uniform bound. To see failure of the closed-image conclusion without a norm bound, equip the finitely supported sequences $c_{00}$ with the $\ell^1$ norm. Put $L_N(x)=\sum_{n\le N}n x_n$. Every $L_N$ is continuous with norm $N$, while for every $x$ its values eventually equal $L(x)=\sum_{n\ge1}n x_n$. This algebraic limit is discontinuous because $L(e_n)=n$. The entire continuous dual is weak-star closed as a subset of itself and its ambient product image misses this limit. In particular, pointwise boundedness alone cannot provide the shared budget on this incomplete space. The Banach–Steinhaus interface supplies a uniform norm bound from pointwise boundedness for a Banach domain and normed target. The Banach closed graph interface gives continuity of a linear map between Banach spaces with closed graph in the norm product. The compactness proof uses the common bound explicitly and obtains continuity directly from it. [Uniform boundedness](07-uniform-boundedness-and-strongly-continuous-representations.md) · [Closed graph](09-banach-open-mapping-and-closed-graph.md)

**The scalar and polar boundaries.** Over $\mathbb Q$ with the usual absolute value, take $E=\mathbb Q$. Each continuous $\mathbb Q$-linear functional is multiplication by its value at one. Evaluation at one identifies the weak-star unit ball with $[-1,1]\cap\mathbb Q$, which has a rational sequence tending in $\mathbb R$ to an irrational interior point and no convergent rational subsequence. Scalar properness matters for this general normed-field formulation. For a polar whose primal set is just $\{0\}$, every functional is admissible. Already on $E=\mathbb R$, evaluation at one takes that polar onto $\mathbb R$, so the polar is noncompact. The neighborhood hypothesis ensures a uniform budget. Riesz's compact-ball criterion uses the norm topology. The $\ell^2$ calculation gives norm distances $\sqrt{2}$ among the same functionals that converge weak-star. Thus the weak-star compactness theorem agrees with the infinite-dimensional norm obstruction. [Riesz compactness boundary](06-riesz-compactness-boundary.md)

**Returning to quotient separation.** The annihilator $M^\perp=\bigcap_{m\in M}p_m^{-1}(\{0\})$ is weak-star closed. Its intersection with the unit ball is therefore weak-star compact. Pullback by the quotient map $q:E\to E/M$ is the previously proved isometry onto $M^\perp$. It is also a weak-star homeomorphism: evaluation at $x$ after pullback equals evaluation at $q(x)$, and every quotient vector is $q(x)$ for some $x$. For fixed $x$, $L\mapsto |L(x)|$ attains its supremum on this nonempty compact intersection. The preceding Hahn–Banach argument already identifies that supremum as $d(x,M)$ and supplies the signed norm-one witness at exterior points. Compactness gives another way to attain the supremum once its value is known. [Original separation proof](12-closed-subspace-quotient-and-dual-distance.md#separation-and-the-distance-formula)

**Where A2 uses this topology. [Lean, read]** The quotient isometry `GlobalTheory.dualQuotientEquivAnnihilator` compares ordinary operator norms using quotient lifting, and the Chapter 12 Schwarz estimates hold one norming functional fixed. This page is a classical companion to those proofs. There is a separate indirect A2 use in `PositivityTheory.Rg.BcB.F.ExponentialIntegralMeasures.finite_cover`. For the original star subalgebra $S$, the space of characters of $A=\overline S$ is a subtype of the weak dual of $A$. The pinned compact-space instance bounds each character by $\|1_A\|$ in operator norm using the spectral bound. The equations $\phi(1)=1$ and $\phi(ab)=\phi(a)\phi(b)$ are weak-star closed by continuity of evaluations and scalar multiplication in the field. Thus the instance uses the closed dual ball theorem on $A$ and takes a closed subset. For the original $b$ and family $(f_i)$ in $S$, the proof cuts out the closed set $K=\{\phi:\epsilon\le |\phi(b)|\}$ and covers it by the open sets $U_i=\{\phi:1<|\phi(f_i)|\}$, evaluating the images in $A$. Line 78 takes a finite subcover using this compact-space instance. The same finite index set is returned for algebra homomorphisms via the character equivalence. [Fixed source locations and other character-space uses](../sources/SOURCES.md#ch12-weak-star-compactness-sources)

**Sources and evidence.** [Paper] Haïm Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), §3.4, pp. 66–67, gives the real product proof. Section 3.6, pp. 74–75, gives the dense-test metrizability argument for a separable Banach space. Leon Alaoglu's original article appeared in *Annals of Mathematics* 41(1), 252–267 (1940). [Expository] The complex and incomplete-domain treatment, explicit truncated metric, hand calculations and boundary examples here are the book's proofs and explanations. [Lean, read] records author-level R3 reading for the designated proofs in the pinned sources. [Open] records section-specific kernel replay, compiled `Main` reachability, independent mathematical review and peer review. [Brezis](https://www.math.toronto.edu/almut/Brezis.pdf#page=81) · [Alaoglu](https://doi.org/10.2307/1968829) · [Source and evidence register](../sources/SOURCES.md#ch12-weak-star-compactness-sources)

The [weak sequential compactness companion](12-weak-sequential-compactness-of-probabilities.md) applies the dense-test metric to probabilities on a compact metric space and constructs their subsequential limits by positive real-linear representation.

**Reading on.** When the functionals integrate continuous tests on a compact metric space, the [Portmanteau theorem](12-compact-metric-portmanteau.md) gives the precise connection with probabilities of events.
