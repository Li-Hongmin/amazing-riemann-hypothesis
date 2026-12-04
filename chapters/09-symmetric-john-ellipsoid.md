# The John ellipsoid of a centrally symmetric convex body

**[Expository]** This companion to [Chapter 9, §9.3.1](09-heights-slopes-and-near-orthogonality.md#symmetric-john-ellipsoids) proves a classical result in a finite-dimensional real space.

## Motivation

A Hermitian metric gives a Euclidean norm on the underlying real space. In the place coordinates of Chapter 9, the norm is already Euclidean. If we start instead with the unit ball of an arbitrary real norm, how closely can an inner-product norm recover its geometry? We choose an inscribed ellipsoid by maximizing its volume, and use the points where it touches the original ball to control the latter in every direction.

The [finite convex geometry companion](09-finite-convex-evidence.md) gives three ways to obtain finite witnesses. Here the witness is a short convex combination in a space of matrices, and we use its Carathéodory theorem directly. Radon and Helly concern partitions and intersections. The containment argument here uses separation and a compactness estimate for every direction.

## Two examples to keep in mind

The unit disk touches the square $[-1,1]^2$ at the four side midpoints. Each pair of opposite midpoints gives the same rank-one matrix, so two of the four midpoints already give the two diagonal coordinate projections whose sum is the identity.

Rotate and shrink the square to get the diamond $|x_1|+|x_2|\le 1$. Its side midpoints lie along the two diagonal axes, and the projections onto those axes also sum to the identity. In each example the theorem below turns this calculation into a volume certificate.

## Definitions and two lemmas

Write $B=\{x:\|x\|_2\le 1\}$, $S^{d-1}=\partial B$, and let $\kappa_d$ be the Lebesgue volume of $B$. A convex body is a compact convex set with nonempty interior. Translate its center of symmetry to $0$, so that $K=-K$. If a closed ball $x+rB$ lies in $K$, its reflection does too, and averaging $x+z$ and $-x+z$ for each $z\in rB$ gives $rB\subseteq K$. Boundedness then gives $rB\subseteq K\subseteq RB$ for some $0<r\le R$.

**Lemma 1 (shape and volume).** Every full-dimensional ellipsoid $a+TB$ with $T$ invertible can be written $a+AB$ with $A$ symmetric positive definite. For a given center its positive definite shape $A$ is unique. With $Q=A^2$,
$$
AB=\{x:x^T Q^{-1}x\le 1\},
\qquad
\max_{x\in AB}\langle y,x\rangle=\|Ay\|_2=\sqrt{y^TQy},
\qquad
\operatorname{vol}(a+AB)=\kappa_d\det A=\kappa_d\sqrt{\det Q}.
$$

*Proof.* Use the orthonormal spectral decomposition to take $A=(TT^T)^{1/2}$. The matrix $A^{-1}T$ has product with its transpose equal to $I$, hence is orthogonal and preserves $B$. For the quadratic description use $\|A^{-1}x\|_2^2=x^T Q^{-1}x$. For the support maximum, write $x=Az$ and maximize $\langle Ay,z\rangle$ on $B$ by Cauchy–Schwarz, taking $z=Ay/\|Ay\|_2$ when $Ay\ne 0$. The support maximum determines $y^TQy$ for every $y$, hence determines $Q$ by polarization. The positive definite square root is unique. Indeed a symmetric positive root commutes with $Q$, and on each eigenspace of $Q$ its positive eigenvalues must all equal the square root of that eigenvalue of $Q$. The volume formula is the linear change of variables and translation invariance. We use the spectral decomposition for real symmetric matrices from the same [finite-dimensional spectral theory](07-hermitian-minmax.md#definitions-and-two-lemmas) used in Chapter 7. $\square$

**Lemma 2 (polar constraints and contacts).** Define
$$
K^\circ=\{y:|\langle y,x\rangle|\le 1\ \text{for all }x\in K\}.
$$
This is compact and convex with $R^{-1}B\subseteq K^\circ\subseteq r^{-1}B$, and $K=(K^\circ)^\circ$. For $Q=A^2$ with $A$ symmetric positive definite, $AB\subseteq K$ is equivalent to $y^TQy\le 1$ for every $y\in K^\circ$. If $B\subseteq K$, the active polar directions at the ball satisfy
$$
C=K^\circ\cap S^{d-1}=\partial K\cap S^{d-1}.
$$

*Proof.* Intersect the closed strips in the definition. Testing against $rB$ and $RB$ gives the radius bounds. If $z\notin K$, strict separation gives a nonzero $y$ with $\langle y,z\rangle>\max_{x\in K}\langle y,x\rangle$. This maximum is positive by $rB\subseteq K$ and equals the maximum of the absolute value by symmetry. Divide $y$ by that maximum to exclude $z$ from the bipolar. The reverse inclusion follows from the definition, and Lemma 1 now gives the feasibility test.

For $u\in K^\circ\cap S^{d-1}$, the hyperplane $\langle u,x\rangle=1$ supports $K$ at $u$, which belongs to $B$. For $u\in\partial K\cap S^{d-1}$, take a unit outward supporting normal $v$ at $u$. Such a normal follows by strictly separating exterior points converging to $u$ and taking a subsequential limit of their unit normals. The ball gives $1=\max_{x\in B}\langle v,x\rangle\le\langle v,u\rangle\le1$, so $v=u$. Symmetry gives $|\langle u,x\rangle|\le1$ for every $x\in K$. $\square$

## The symmetric John theorem

Let $d\ge1$ and let $K\subseteq\mathbb R^d$ be a convex body with $K=-K$. There exists a maximum-volume centered ellipsoid $E=AB\subseteq K$, with unique symmetric positive definite shape $A$. Its volume is maximal among all inscribed ellipsoids, including translated ones. In the coordinates given by $A^{-1}$, write $K$ for the transformed body, so that $E=B$. There exist $u_i\in\partial K\cap S^{d-1}$ and $c_i>0$ with
$$
\sum_{i=1}^{m}c_i u_i u_i^T=I,
\qquad
1\le m\le \frac{d(d+1)}2.
$$
Conversely, if $B\subseteq K$ and these contact points and weights exist, $B$ is the unique maximum-volume centered ellipsoid. In the original coordinates,
$$E\subseteq K\subseteq \sqrt d\,E.$$

### Existence, centering, and normalization

In the space of symmetric matrices, allow positive semidefinite $Q$ and impose $y^TQy\le1$ for every $y\in K^\circ$. The feasible set is closed, since positive semidefiniteness and each inequality are closed conditions. For a unit vector $v$, test with $v/R\in K^\circ$ to get $v^TQv\le R^2$. All eigenvalues belong to $[0,R^2]$, so the feasible set is bounded and compact. The determinant, a polynomial in the entries, attains a maximum there. The feasible $r^2 I$ has positive determinant, so the maximizer has strictly positive eigenvalues. By Lemma 1 its square root gives a maximum-volume centered ellipsoid.

If $a+AB\subseteq K$, then $-a+AB\subseteq K$ by symmetry. For each $z\in AB$, the average of $a+z$ and $-a+z$ gives $z\in K$. Thus $AB$ is a centered competitor of the same volume. Applying $A^{-1}$ preserves symmetry and multiplies all volumes by the same positive constant. We can therefore prove the contact statement with $B$ maximal.

### Necessity by separation and a feasible perturbation

Set $N=d(d+1)/2$ and work in the $N$-dimensional space $\operatorname{Sym}_d$ with inner product $(X,Y)=\operatorname{tr}(XY)$. For symmetric matrices this is the sum of the entrywise products. Let $P(u)=uu^T$ and let $\Gamma$ be the cone of finite nonnegative combinations of $P(u)$ for $u\in C$, including $0$. Each $P(u)$ has trace one.

We first show that $\Gamma$ is closed. If $C$ is empty then $\Gamma=\{0\}$. Otherwise $P(C)$ is compact by Lemma 2. Its convex hull $H$ lies in the affine hyperplane $\operatorname{tr} X=1$ of dimension $N-1$. Apply Carathéodory in affine coordinates on this hyperplane. Each point of $H$ is a combination of at most $N$ members of $P(C)$. Padding with zero weights, $H$ is the continuous image of $P(C)^N$ times the compact simplex of weights of length $N$. Given a convergent sequence $X_j=t_j Z_j\in\Gamma$, with $Z_j\in H$ and $t_j\ge0$, we have $t_j=\operatorname{tr} X_j$. This converges, and a subsequence of $Z_j$ converges in $H$. Their product is the original limit, so it belongs to $\Gamma$.

Suppose $I\notin\Gamma$. Strict separation of the point from the closed convex cone provides $D\in\operatorname{Sym}_d$ and a real bound above $(D,X)$ on $\Gamma$ strictly below $(D,I)$. Because the cone contains $0$ and all positive multiples of each $X$, this implies
$$
\operatorname{tr}D>0,\qquad u^TDu\le 0\quad (u\in C).
$$
Take $0<\varepsilon<\operatorname{tr}D/d$ and put $M=D-\varepsilon I$. Then $\operatorname{tr}M>0$ and $u^TMu\le-\varepsilon$ on $C$.

We now check the perturbed squared shape $Q_t=I+tM$ against the **whole polar**. Define the relatively open set $U=\{y\in K^\circ:y^TMy<-\varepsilon/2\}$, which contains $C$. For $y\in U$ and $t>0$,
$$y^TQ_t y=\|y\|_2^2+t\,y^TMy\le 1-t\varepsilon/2,$$
using $K^\circ\subseteq B$. On the compact complement $F=K^\circ\setminus U$, every $y$ has $\|y\|_2^2<1$ because $F$ misses $C$. If $F\ne\varnothing$, let $\eta=1-\max_{y\in F}\|y\|_2^2>0$. For an empty complement any $\eta>0$ works. With $L=\|M\|_{\mathrm{op}}>0$, take $0<t<\min\{1/(2L),\,\eta/(2L)\}$. All eigenvalues of $Q_t$ exceed $1/2$, and on $F$ we have
$$y^TQ_t y\le 1-\eta+tL<1-\eta/2.$$
This proves $Q_t^{1/2}B\subseteq K$ by Lemma 2. The same argument works when there are no contacts, since the complement still has a uniform gap whenever it is nonempty.

In an orthonormal eigenbasis of $M$ with eigenvalues $\lambda_j$, the polynomial
$$\det Q_t=\prod_{j=1}^d(1+t\lambda_j)=1+t\,\operatorname{tr}M+O(t^2)$$
has positive coefficient of $t$. Thus for all sufficiently small positive $t$ within those bounds it exceeds $1$. The actual volume is $\kappa_d\sqrt{\det Q_t}$, contradicting maximality.

Consequently $I\in\Gamma$. Its trace is $d$, so $I/d\in H$. Apply Carathéodory on the trace-one hyperplane again, discard zero weights and multiply the remaining weights by $d$. This gives the stated decomposition, the required support size, and $\sum_i c_i=d$.

### Sufficiency, uniqueness, and the outside radius

Suppose the normalized body has the stated certificate and let $AB\subseteq K$ be any centered competitor, with $A$ symmetric positive definite and $Q=A^2$. Each $u_i$ is in the polar, so $u_i^T Q u_i\le1$. Multiply these inequalities by $c_i$ and sum to get
$$
\operatorname{tr}Q
 =\operatorname{tr}\left(Q\sum_i c_i u_i u_i^T\right)
 =\sum_i c_i u_i^TQ u_i
 \le d.
$$
The arithmetic mean of the positive eigenvalues bounds their geometric mean. Thus $(\det Q)^{1/d}\le \operatorname{tr}Q/d\le 1$. Equality of volumes forces both inequalities to be equalities, so all eigenvalues of $Q$ equal $1$ and $A=I$. This also establishes uniqueness of the original centered shape by undoing the normalization and using Lemma 1.

For $x\in K$ each contact supports a strip $|\langle u_i,x\rangle|\le1$. Evaluate the identity decomposition on $x$ to obtain
$$\|x\|_2^2=\sum_i c_i\langle u_i,x\rangle^2\le\sum_i c_i=d.$$
Undoing the change of coordinates gives the asserted outer ellipsoid. $\square$

## Worked examples and boundaries

**Square and cube.** In $[-1,1]^d$ the points $e_j$ lie on the boundary and on the sphere. Take $c_j=1$ since $\sum_{j=1}^d e_j e_j^T=I$. If both signs are listed, give each of $\pm e_j$ weight $1/2$. The centered maximum is $B$, with area $\pi$ for the square and volume $\kappa_d$ in general. The vertex $(1,\ldots,1)$ has Euclidean length $\sqrt d$, so the factor is sharp in every dimension. In dimension one the same calculation says that the interval itself is the ellipsoid.

**Diamond.** For $K=\{x:|x_1|+|x_2|\le1\}$, the inscribed disk of radius $1/\sqrt2$ fits by Cauchy–Schwarz. Multiply the body by $\sqrt2$ to normalize that disk to $B$. The normalized contacts $u_\pm=(1,\pm1)/\sqrt2$ have matrices
$$
P(u_+)=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix},
\qquad
P(u_-)=\frac12\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
$$
Take weight $1$ for each, or weight $1/2$ per point if all four signed contacts are listed. The matrices sum to $I$, so the original maximum disk has area $\pi/2$ and touches at the four points $(\pm1/2,\pm1/2)$ with independent signs. Each vertex is at distance $1$ from the center, giving the outer radius $\sqrt2/\sqrt2=1$.

**A simplex.** A full-dimensional simplex in $d\ge2$ lacks a center of symmetry. A central reflection would pair up its vertices, since the center is interior and hence fixes no vertex. Two pairs would have the same midpoint, giving a nonzero affine dependence among the vertices. Having fewer than two pairs would give at most two vertices. The symmetric theorem therefore does not apply. In particular its strip estimate required two opposite supporting inequalities, whereas a single support of a general convex body supplies only one. For the simplex comparison in the general theory, see Ball, Lecture 3, printed p. 15. [Ball's text](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Ball/ball.pdf#page=15)

## What the comparison gives at Chapter 9

If $K$ is the closed unit ball of a norm $p$ on the real space, then the ellipsoid gauge is the inner-product norm $q(x)=\|A^{-1}x\|_2$. Apply both inclusions to positive dilations to get $p(x)\le q(x)\le\sqrt d\,p(x)$ for all $x$. Here $d$ counts real dimensions. An already Euclidean norm ball is its own maximum ellipsoid.

The archive uses the Euclidean coordinate norm at each infinite place, and the placewise bound is consumed by the mean slope argument. In the separate short-vector branch, an actual Euclidean unit ball is passed to the successive-minima bound. Finding a nonzero lattice point requires a discrete input such as the published [Minkowski volume threshold in §17.4.18](17-behrends-sphere-lemma-and-host-geometry.md#17418-minkowski-volume-and-small-ordinary-class-representatives). The present comparison alone only controls lengths of vectors.

The proof applies classical finite-dimensional geometry. The source map records the pinned Lean component bodies and the actual consumers, and gives a separate production reference for the community formalization of maximal determinant and contact decomposition. [Declaration and literature map](../sources/SOURCES.md#ch09-symmetric-john-sources) · [Chapter 9, §9.3.1](09-heights-slopes-and-near-orthogonality.md#symmetric-john-ellipsoids)
