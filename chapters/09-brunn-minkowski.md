# Brunn–Minkowski for compact convex sets

**[Expository]** The [finite convex constraints companion](./09-finite-convex-evidence.md) uses convex combinations to describe hulls and test feasibility. Here we take convex combinations of two whole sets and ask how much Euclidean volume they enclose. This is useful when the real space behind a Hermitian lattice carries a volume budget, for example when a region is enlarged by adding a norm ball.

## Two calculations in the plane

**Rectangles with different aspect ratios.** Let $A=[0,4]\times[0,1]$ and $B=[0,2]\times[0,2]$. The areas are $4$ and $4$. The sum is $[0,6]\times[0,3]$, since each pair of coordinate intervals adds independently. Its area is $18$, above the Brunn–Minkowski lower bound $(2+2)^2=16$. For the weighted combination the widths are $4-2t$ and $1+t$, so its area is $4+2t(1-t)$. The lower bound is $(2(1-t)+2t)^2=4$. The inequality is strict for $0<t<1$ and is an equality at both endpoints. For comparison, take $B'=2A$. The areas are $4$ and $16$, and the combination is $(1+t)A$, with area $4(1+t)^2=(2(1-t)+4t)^2$.

**A segment and a square.** Let $S=[0,2]\times\{0\}$ and $Q=[0,1]^2$. They have planar areas $0$ and $1$. Their sum is $[0,3]\times[0,1]$, with area $3$ and lower bound $(0+1)^2=1$. The weighted combination is $[0,2-t]\times[0,t]$, with area $t(2-t)$. The bound is $t^2$, and the difference is $2t(1-t)$. At $t=0$ the result is the original area-zero segment and at $t=1$ it is the original unit square. If the segment collapses to a point, the combination is a translate of $tQ$ and has area exactly $t^2$.

## Definitions and sections

Write $V_d$ for $d$-dimensional Lebesgue measure and $D_d=\{x\in\mathbb R^d:\lVert x\rVert_2\le 1\}$ for the closed Euclidean unit ball. A set is *convex* if it contains every segment between two of its points. For nonempty sets $E,F\subseteq\mathbb R^d$, define the Minkowski sum and dilation by
$$
E+F=\{x+y:x\in E,\ y\in F\},
\qquad rE=\{rx:x\in E\}\quad(r\ge 0).
$$
In particular, $0E=\{0\}$. If $E,F$ are compact convex, then $aE+bF$ for $a,b\ge0$ is nonempty compact convex. It is the continuous image of the compact product under $(x,y)\mapsto ax+by$, and a convex combination of two images is obtained by combining the respective witnesses in $E$ and $F$. For a nonempty convex set $E$ one also has $aE+bE=(a+b)E$. When $a+b>0$, divide each weighted sum by $a+b$ and use convexity. For the reverse inclusion use the same point twice. When $a+b=0$, both sides are $\{0\}$.

We use the Lebesgue scaling identity $V_d(rE)=r^dV_d(E)$ for compact $E$ and $r\ge0$. For $r>0$, the real linear change of variables has determinant $r^d$. For $r=0$, the singleton has zero volume since $d\ge1$. Lebesgue measure is also translation invariant.

A compact convex $K$ has positive ambient volume exactly when it contains an open ball. Indeed, if $K$ contains $d+1$ affinely independent points, their simplex is an invertible affine image of the standard simplex, whose strict barycentric inequalities define a nonempty open set. If $K$ contains no such tuple, its affine span lies in a proper affine hyperplane. That hyperplane has volume zero, by an orthogonal change of coordinates and the product measure formula on bounded boxes, followed by a countable exhaustion. An open ball has positive volume because it contains a box of positive side length.

**Lemma (section geometry and volume).** For $d\ge2$ and nonempty compact convex $K\subseteq\mathbb R\times\mathbb R^{d-1}$, put
$$
K_x=\{y:(x,y)\in K\},\qquad f_K(x)=V_{d-1}(K_x).
$$
The projection is a closed interval $[\alpha_K,\beta_K]$. Each section on that interval is nonempty compact convex. The function $f_K$ is measurable and bounded, vanishes off the interval, and
$$
V_d(K)=\int_{\mathbb R} f_K(x)\,dx.
$$
If $V_d(K)>0$, then $\alpha_K<\beta_K$ and every section at an interior height contains a $(d-1)$-dimensional ball of positive radius. For $C=(1-t)A+tB$ and arbitrary heights $x,y$ in the respective projections,
$$
(1-t)A_x+tB_y\subseteq C_{(1-t)x+ty}.
$$

*Proof.* A coordinate projection preserves compactness and convexity. The section is a closed bounded affine preimage, and convex combinations preserve its height. The indicator of $K$ is Borel, and its restriction to each section is Borel. Tonelli for the product of Lebesgue measures gives measurability of the section-volume function and the integral identity. A common bounding box for $K$ bounds every section volume.

An interior ball centered at $(x_0,y_0)$ gives a section ball at $x_0$, with $\alpha_K<x_0<\beta_K$. At $x_0<x<\beta_K$ take a point at height $\beta_K$ and combine it with the whole section ball at $x_0$, with weight $(x-x_0)/(\beta_K-x_0)$ on the endpoint. The resulting ball has positive radius. At $\alpha_K<x<x_0$ take a point at height $\alpha_K$ with weight $(x_0-x)/(x_0-\alpha_K)$. Both combinations lie in $K$ by convexity. For the inclusion, take $(x,u)\in A$ and $(y,v)\in B$. Their weighted sum has height $(1-t)x+ty$ and second coordinate $(1-t)u+tv$.

## The Brunn–Minkowski inequality

**Theorem.** Let $d\ge1$, let $A,B\subseteq\mathbb R^d$ be nonempty compact convex sets, and let $0\le t\le1$. Then
$$
V_d((1-t)A+tB)^{1/d}
\ge (1-t)V_d(A)^{1/d}+tV_d(B)^{1/d}.
$$

**Proof for positive volumes.** We first prove the theorem for positive-volume inputs in all dimensions. At $t=0$ and $t=1$ the combination is the corresponding input. For $d=1$, every nonempty compact convex set is a closed interval, possibly a singleton. The two extreme endpoints of the combination are the weighted combinations of the respective endpoints, so the length is exactly the weighted sum of the lengths.

Suppose the positive-volume theorem holds in dimension $m=d-1\ge1$. For any positive-volume compact convex $K\subseteq\mathbb R^d$, the function $f_K^{1/m}$ is concave on the open projection interval. To see this, apply the section inclusion with $A=B=K$, so $(1-t)K+tK=K$, and apply the induction hypothesis to the two positive-volume sections. The function is finite there. A finite concave function on an open interval is continuous. At each interior point, the secant slopes to nearby points are bounded between the slopes to two fixed points on either side, by the concavity inequality on triples of ordered points. Consequently $f_K$ is continuous and strictly positive on the open interval. Its endpoint sections may have positive volume. Each endpoint is a single height and contributes zero to the one-dimensional integral.

First take $V_d(A)=V_d(B)=1$ and $0<t<1$. Write $u=1-t$, $C=uA+tB$, and let $f,g,h$ denote the section-volume functions of $A,B,C$. Let $I=(a_0,a_1)$ and $J=(b_0,b_1)$ be the open projection intervals of $A$ and $B$. Define
$$
F(x)=\int_{a_0}^{x} f(s)\,ds,\qquad G(y)=\int_{b_0}^{y}g(s)\,ds.
$$
The section lemma makes the total integrals one. Boundedness gives continuous extension to the closed intervals, with endpoint values $0$ and $1$. Interior continuity and positivity of the densities give $F'=f>0$ and $G'=g>0$. They are increasing $C^1$ bijections from the open intervals to $(0,1)$. The inverse function theorem gives the increasing map $T=G^{-1}\circ F$ from $I$ onto $J$ and
$$
T'(x)=\frac{f(x)}{g(T(x))}.
$$
Thus $x$ and $T(x)$ cut off the same fraction of the volume. Their combined height $L(x)=ux+tT(x)$ has positive continuous derivative
$$
L'(x)=u+t\frac{f(x)}{g(T(x))}.
$$
The one-sided limits of $T$ at $a_0,a_1$ are $b_0,b_1$ by its monotonicity and surjectivity. The projection of $C$ is the weighted sum of the two projection intervals, so $L$ maps $I$ onto its interior. Also $C$ contains a translate of $uA$, and has positive volume.

At height $L(x)$ the inclusion and lower-dimensional theorem give
$$
h(L(x))\ge \bigl(u f(x)^{1/m}+t g(T(x))^{1/m}\bigr)^m
           \ge f(x)^u g(T(x))^t.
$$
The second step is weighted arithmetic–geometric mean, which follows from concavity of the logarithm on positive numbers. Applying it again to $1$ and $f(x)/g(T(x))$ gives
$$
h(L(x))L'(x)\ge f(x)^u g(T(x))^t
                 \left(\frac{f(x)}{g(T(x))}\right)^t=f(x).
$$
For a compact subinterval $[p,q]\subset I$, the change of variables $z=L(x)$ gives
$$
\int_{L(p)}^{L(q)} h(z)\,dz=\int_p^q h(L(x))L'(x)\,dx\ge\int_p^q f(x)\,dx.
$$
Here $h$ is continuous on the compact image interval by the section argument applied to $C$, and $L$ is $C^1$ with positive derivative there. Exhaust $I$ by nested compact subintervals. Their images exhaust the open projection interval of $C$. Monotone convergence on both sides and the measure-zero endpoint heights give $V_d(C)\ge1$. No endpoint value of $T'$ is needed.

For arbitrary positive volumes set $a=V_d(A)^{1/d}$, $b=V_d(B)^{1/d}$, $M=ua+tb$ and $s=tb/M$. Then $A/a$ and $B/b$ have volume one and
$$
uA+tB=M\bigl((1-s)(A/a)+s(B/b)\bigr).
$$
Taking the $d$th root of volume and using the unit-volume estimate gives at least $M$. This completes the induction for positive volumes.

**Passage to zero volume.** For every $\epsilon>0$ and $u=1-t$, let $A_\epsilon=A+\epsilon D_d$ and $B_\epsilon=B+\epsilon D_d$. Each contains a translate of $\epsilon D_d$, so the positive-volume theorem applies. Distributing the weights in the sum and using convexity of $D_d$ gives
$$
uA_\epsilon+tB_\epsilon=(uA+tB)+\epsilon D_d.
$$
For a nonempty compact $K$, $K+\epsilon D_d$ consists of the points at distance at most $\epsilon$ from $K$, since a nearest point exists by compactness. Hence $K+(1/n)D_d$ decreases to $K$ as $n\to\infty$. These are compact measurable sets and $K+D_d$ is bounded and has finite volume. Continuity of measure from above gives $V_d(K+(1/n)D_d)\to V_d(K)$. Apply this to $A$, $B$ and $uA+tB$, and use continuity of the nonnegative $d$th root, including at zero. This proves the stated theorem for all the specified compact convex sets.

## Consequences for parallel bodies and norm balls

For fixed $A,B$ the $d$th root of the volume is a concave function along the entire path $C_t=(1-t)A+tB$. In fact $(1-\lambda)C_p+\lambda C_q=C_{(1-\lambda)p+\lambda q}$ for $p,q,\lambda\in[0,1]$, by the same-set addition identity for $A$ and $B$. Apply the theorem to $C_p,C_q$. The section lemma and the theorem in dimension $d-1$ also give concavity of $f_K^{1/(d-1)}$ on the full projection interval, including nonempty sections of zero volume at its ends.

By scaling the weighted inequality, for nonempty compact convex $E,F$ and $a,b\ge0$,
$$
V_d(aE+bF)^{1/d}\ge aV_d(E)^{1/d}+bV_d(F)^{1/d}.
$$
For $a+b>0$, use $t=b/(a+b)$ and dilate by $a+b$. When $a=b=0$ both sides vanish. In particular, with $\kappa_d=V_d(D_d)$ and $r\ge0$,
$$
V_d(K+rD_d)\ge\bigl(V_d(K)^{1/d}+r\kappa_d^{1/d}\bigr)^d.
$$
Here $\kappa_d=\pi^{d/2}/\Gamma(1+d/2)$. Indeed, the product of $d$ one-dimensional Gaussian integrals gives $\int_{\mathbb R^d}e^{-\lVert x\rVert_2^2}\,dx=\pi^{d/2}$. Writing the integrand as $\int_{\lVert x\rVert_2^2}^{\infty}e^{-s}\,ds$ and applying Tonelli gives $\kappa_d\int_0^\infty s^{d/2}e^{-s}\,ds=\kappa_d\Gamma(1+d/2)$. [Radial Haar and the Gamma integral](./17-behrends-sphere-lemma-and-host-geometry.md#17425-radial-haar-measure-and-the-gamma-factor-in-minkowski-volume)

If $B=v+cA$ for $c>0$, then $(1-t)A+tB=tv+(1-t+tc)A$. Translation invariance and scaling give equality for every $t$. In the parallel-body bound a translated ball $K=v+\rho D_d$ with $\rho>0$ thus has exact volume $\kappa_d(\rho+r)^d$. The same formula holds directly for a point when $\rho=0$. These computations give sufficient conditions for equality.

A positive Hermitian form gives a Euclidean norm on the underlying real vector space. In orthonormal real coordinates of dimension $d$, a closed norm ball of radius $R$ has volume $\kappa_dR^d$. For any norm on a finite-dimensional real space, its closed unit ball $U$ is compact convex by equivalence of norms and the triangle inequality. With $R\ge0$, the weighted estimate gives the volume budget
$$
V_d(K+RU)\ge\bigl(V_d(K)^{1/d}+R V_d(U)^{1/d}\bigr)^d.
$$
Turning such a budget into a nonzero lattice point requires a discrete theorem. For example, the published Minkowski lattice-point theorem uses a full lattice of covolume $c$, a compact convex set symmetric about zero and the threshold $2^dc$. The closed ball $[-1/2,1/2]$ in $\mathbb R$ has positive length but contains no nonzero point of $\mathbb Z$. In a short-vector argument requiring independent vectors, the individual successive minima also matter. [Lattice-point theorem in Chapter 17](./17-behrends-sphere-lemma-and-host-geometry.md#17418-minkowski-volume-and-small-ordinary-class-representatives)

## Chapter 9 interface and attribution

The archive's Hermitian class-set branch supplies the compact Euclidean unit ball, its convexity and positive volume to the short-vector estimate. In that estimate, successive minima and the upper bound in Minkowski's second theorem supply independent short vectors under a covolume bound and a positive lower bound on nonzero lengths. The class-set assembly consumes the resulting frame on the realized trace lattice. P9's slope and height arguments use the Hermitian real realization, saturated submodules, degree comparisons and placewise Euclidean operator norms. In the source bodies traced for this companion, there is no direct Brunn–Minkowski call. Volume concavity is background for the norm-ball geometry. [Pinned declarations and actual consumers](../sources/SOURCES.md#ch09-brunn-minkowski-sources)

Brunn discovered the three-dimensional inequality around 1887. Minkowski pointed out a problem in Brunn's original proof, which Brunn corrected, and gave a different proof. Gardner records this history and the weighted and sum forms on printed pp. 355 and 359–360. Ball, Lecture 5, Theorems 5.1–5.2, printed pp. 27–28, gives the parallel-section interpretation and states the inequality. The proof here matches one-dimensional cumulative slice masses in equal-volume bodies, then uses induction and outer parallel approximation. [Gardner, 2002](https://doi.org/10.1090/S0273-0979-02-00941-2) · [Ball, 1997](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Ball/ball.pdf#page=27) · [Claim-by-claim source map](../sources/SOURCES.md#ch09-brunn-minkowski-sources)
