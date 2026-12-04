# Carathéodory’s boundary theorem for Jordan domains

## Motivation

Fix a point $a$ in a bounded Jordan domain $\Omega$. The [normalized Riemann mapping theorem](RIEMANN_MAPPING_AND_NORMALIZED_UNIQUENESS_TEXTBOOK_EN.md#the-riemann-mapping-theorem-paper) gives a biholomorphism from $\Omega$ to the unit disk with value $0$ and positive derivative at $a$. Write $f:\mathbb D\to\Omega$ for its inverse, so $f(0)=a$ and $f'(0)>0$. [Koebe’s one-quarter theorem](AREA_THEOREM_AND_KOEBE_QUARTER_TEXTBOOK_EN.md) compares the distance from $a$ to the boundary with the interior scale $f'(0)$. The boundary question is whether every approach to a point of the unit circle yields the same limit, and whether the limits distinguish points on that circle.

A short curve cutting off a disk cap can control the entire image of the cap. Finite area supplies short image curves. The Jordan boundary supplies a small side bounded by such a curve and a short boundary arc. These two facts give continuity. A separate argument gives boundary injectivity. [Classical sources and scope](../sources/SOURCES.md#ch04-jordan-boundary-sources)

## Two worked examples

### A disk with a prescribed base point

Let $\Omega=B(c,R)$ with $R>0$, let $a\in\Omega$, and set $b=(a-c)/R$. The normalized map from the unit disk is
$$
f(z)=c+R\,\frac{z+b}{1+\overline b z}.
$$
The denominator is nonzero for $|z|\le1$ since $|b|<1$. We have $f(0)=a$ and $f'(0)=R(1-|b|^2)>0$. For $T(z)=(z+b)/(1+\overline b z)$,
$$
1-|T(z)|^2=\frac{(1-|b|^2)(1-|z|^2)}{|1+\overline b z|^2}.
$$
Thus $T$ takes the open disk into itself and the circle into itself. Solving $T(z)=u$ gives $z=(u-b)/(1-\overline b u)$, with the same disk and circle property by the displayed identity applied to $-b$. Taking $u=(w-c)/R$ gives the inverse on the whole closed target disk. The two rational formulas are continuous there and holomorphic on neighborhoods of the respective closed disks. At a circle point $z=e^{it}$ the speed of the boundary parametrization is
$$
\left|\frac{d}{dt}f(e^{it})\right|
=\frac{R(1-|b|^2)}{|1+\overline b e^{it}|^2}.
$$
It is everywhere positive and is constant when $b=0$. [Disk automorphisms](DISK_SCHWARZ_PICK_CONTRACTION_AND_RIGIDITY_TEXTBOOK_EN.md#disk-coordinates-and-pseudohyperbolic-distance)

### A square and its corner behavior

Use the holomorphic square root of $1-z^4$ with value $1$ at $0$. It is the principal square root since $\Re(1-z^4)>0$ on $\mathbb D$. Set
$$
P(z)=\int_0^z\frac{dt}{\sqrt{1-t^4}},\qquad
A=\int_0^1\frac{dx}{\sqrt{1-x^4}}.
$$
The first integral is a primitive on the disk with $P(0)=0$ and $P'(0)=1$. The second is positive and finite since $1-x^4\ge 1-x$ on $[0,1]$. If $c_n=\binom{2n}{n}/4^n$, the binomial series gives
$$
P(z)=\sum_{n\ge0}\frac{c_n z^{4n+1}}{4n+1}.
$$
Indeed we integrate the derivative series on a smaller closed disk first. On the positive radius, monotone convergence as $z\uparrow1$ gives $\sum_{n\ge0}c_n/(4n+1)=A$. This summable sequence bounds the terms on the full closed disk. Thus the same series supplies a continuous extension there, with $P(1)=A$ and $P(iz)=iP(z)$.

For $0<t<\pi/2$, the integrand extends analytically across $e^{it}$ locally. A local primitive agrees with $P$ up to an additive constant on the connected disk intersection, so the boundary map is differentiable along this open arc. Since $1-e^{4it}=2\sin(2t)e^{i(2t-\pi/2)}$ and $-\pi/2<2t-\pi/2<\pi/2$,
$$
\frac{d}{dt}P(e^{it})
=\frac{e^{3\pi i/4}}{\sqrt{2\sin(2t)}}.
$$
Its direction is constant and its speed positive. It therefore traverses the segment from $A$ to $iA$ exactly once, including endpoints by continuity. Rotation gives the other three sides in order. The resulting positively oriented polygon is the boundary of
$$
Q=\{w:|\Re w|+|\Im w|<A\}.
$$

To verify the open image, fix $w\notin\partial Q$. The loops $t\mapsto P(re^{it})-w$ converge uniformly to $t\mapsto P(e^{it})-w$. For $r$ near $1$ the straight-line homotopy avoids $0$ because the uniform error is smaller than $\operatorname{dist}(w,\partial Q)$. The [argument principle](04-rouche-boundary-perturbation.md#the-argument-principle-on-a-disk) counts the zeros of $P-w$ in $|z|<r$ by that winding number, with multiplicity. It is $1$ for $w\in Q$ and $0$ in the exterior. As $r\uparrow1$, this proves exactly one preimage in the disk for each $w\in Q$ and none in the exterior. The open mapping theorem excludes interior preimages of $\partial Q$, since a neighborhood of a polygon boundary point contains exterior points. Thus $P:\mathbb D\to Q$ is the normalized biholomorphism at $0$. Its closed-disk extension is bijective by the interior and boundary calculations and has continuous inverse by compactness.

At $1$, put $u=1-z$. In the disk $\Re u>0$, and $1-z^4=4u(1-\tfrac32u+u^2-\tfrac14u^3)$. Take the square root of the factor in parentheses with value $1$ at $u=0$. Equality with the chosen factorization of the branch follows on the real radius and then throughout the connected overlap near $1$. Consequently
$$
P(1)-P(z)=\sqrt{1-z}+O\bigl(|1-z|^{3/2}\bigr)
\quad(z\to1,\ z\in\overline{\mathbb D}).
$$
To obtain this expansion, expand the inverse square root of the analytic factor as a convergent power series with constant term $1$. Integrating $(2\sqrt u)^{-1}$ times that series gives $\sqrt u$ plus terms of order at least $|u|^{3/2}$. The integration constant is fixed by continuity at $1$. Limits give the formula on the two incident circle arcs, and rotation gives it at the other corners. The inverse has quadratic leading behavior at each vertex. For example, at $A$ the formula gives $1-z=(A-P(z))^2(1+O(|A-P(z)|^2))$. [Classical polygon mapping and the local calculation](../sources/SOURCES.md#ch04-jordan-boundary-sources)

## Definitions and the Jordan separation input

A **Jordan curve** $J$ is the image of a continuous injective map $j:\partial\mathbb D\to\mathbb C$. Compactness of the circle and the Hausdorff property of the plane make $j$ a homeomorphism onto $J$. A **Jordan domain** $\Omega$ here is the bounded component of $\mathbb C\setminus J$.

We use the Jordan curve theorem in its general plane form. The complement of $J$ has a bounded component $\Omega$ and an unbounded component $E$, and each has boundary $J$. For a continuous parametrization of a Jordan curve, the winding number about a point of the exterior is $0$ and about a point of the bounded component is $1$ or $-1$ according to orientation. The winding number here is the increment of a continuous argument divided by $2\pi$. Increments add under concatenation and change sign under reversal. This form applies even when the Jordan curve has no rectifiable parametrization. [Jordan separation and winding for continuous curves](../sources/SOURCES.md#ch04-jordan-boundary-sources)

A **crosscut** of $\Omega$ is the trace of an injective continuous arc $\gamma:[0,1]\to\overline\Omega$ with distinct endpoints on $J$ and $\gamma((0,1))\subset\Omega$. Write $\gamma^\circ=\gamma((0,1))$ for its open trace. We also consider the case $\gamma(0)=\gamma(1)$, with $\gamma$ injective on $[0,1)$ and its open trace still in $\Omega$. In that case the trace is a Jordan loop touching $J$ at its common endpoint.

## Lemmas

### Separation by a crosscut or a loop

**Lemma 1.** A crosscut with endpoints $a_1,a_2$ divides $\Omega\setminus\gamma^\circ$ into exactly two components. Their boundaries are the crosscut joined to the two respective closed subarcs of $J$ between $a_1$ and $a_2$. In the loop case, the interior of the loop is a component of $\Omega\setminus\gamma^\circ$ and its closure meets $J$ only at the common endpoint.

**Proof.** First let $C$ be any Jordan curve contained in $\Omega\cup J$, with bounded complementary component $U_C$. The connected unbounded set $E$ is disjoint from $C$ and belongs to its unbounded complementary component. Each point of $J\setminus C$ is a limit of points of $E$ and lies off $C$. Since $U_C$ is open and disjoint from $E$, it excludes these points as well. Thus $U_C\subset\Omega$. Its closure is $U_C\cup C$.

For the crosscut, orient $J$ positively. Let $C_1$ follow $J$ from $a_1$ to $a_2$ and the crosscut in reverse. Let $C_2$ follow the crosscut forward and then the rest of $J$ from $a_2$ to $a_1$. The two curves are simple because the open trace lies in $\Omega$. For any $w\in\Omega\setminus\gamma^\circ$ the increments along the crosscut cancel, so
$$
\operatorname{ind}(C_1,w)+\operatorname{ind}(C_2,w)=\operatorname{ind}(J,w)=1.
$$
Each summand belongs to $\{-1,0,1\}$ and is nonzero exactly in the corresponding bounded component. Exactly one summand is $1$ and the other is $0$. The two bounded components, already contained in $\Omega$, are therefore disjoint and cover $\Omega\setminus\gamma^\circ$. They are open and connected, so they are exactly its components. The Jordan theorem identifies their boundaries.

For the loop, apply the first paragraph to its trace $C$. The set $U_C$ is open and relatively closed in $\Omega\setminus\gamma^\circ$, because its boundary in the plane is $C$ and the one common endpoint lies on $J$. It is connected and hence a component. Its closure meets $J$ exactly at the common endpoint. $\square$

### A small side away from a fixed point

**Lemma 2.** Fix $a\in\Omega$ and let $d=\operatorname{dist}(a,J)>0$. Given $0<\eta<d$, there is $\delta>0$ such that either kind of arc in Lemma 1 with closed trace of diameter less than $\delta$ cuts off a component whose closure is in $\overline{B(a_1,\eta)}$, where $a_1$ is its first endpoint. In particular this component misses $a$ and its closure has diameter at most $2\eta$.

**Proof.** Choose $\alpha\in(0,\pi)$ so small that the image under $j$ of a circle arc of angular length less than $\alpha$ lies in $B(j(u),\eta)$ when the arc starts at $u$. This follows from uniform continuity of $j$ and the fact that chord length is at most angular length. Uniform continuity of $j^{-1}$ on the compact set $J$ gives $\delta\in(0,\eta)$ such that $|a_1-a_2|<\delta$ implies $|j^{-1}(a_1)-j^{-1}(a_2)|<2\sin(\alpha/2)$. For distinct endpoints the shorter circle arc then has angular length less than $\alpha$ and its image lies in $B(a_1,\eta)$. Join this boundary subarc to the crosscut. In the coincident endpoint case take the loop alone. In either case the resulting Jordan curve lies in $B(a_1,\eta)$, because the arc itself has diameter less than $\delta$. Every point outside $\overline{B(a_1,\eta)}$ belongs to the unbounded component of its complement, since the outside of the closed ball is connected and unbounded. Its bounded component and closure therefore lie in the closed ball. Lemma 1 identifies the component in $\Omega\setminus\gamma^\circ$, and $|a-a_1|\ge d>\eta$ excludes $a$. $\square$

### Short image arcs and their endpoints

**Lemma 3.** For $\zeta\in\partial\mathbb D$ and $0<s<1/2$, some radius $s^2<r<s$ has the following property. The inside circle arc $C_r=\{z\in\mathbb D:|z-\zeta|=r\}$ has image length $L(r)$ with
$$
L(r)\le \left(\frac{2\pi\,\operatorname{area}(\Omega)}{\log(1/s)}\right)^{1/2}.
$$
The image arc extends continuously to both ends with values on $J$. Its closed trace has diameter at most $L(r)$, and it is one of the two types of arc in Lemma 1.

**Proof.** For $0<r<1$ the circles centered at $0$ and at $\zeta$ meet in two distinct points, since their centers are distance $1$ apart and their radii are $1$ and $r$. To parametrize the portion inside $\mathbb D$, use $z=\zeta+r e^{i\theta}$ and let $I_r$ be the angle interval, read modulo $2\pi$, where $2\Re(\overline\zeta e^{i\theta})<-r$. This inequality defines a single open arc. Its closure in the unit disk closure is an embedded closed arc whose only circle points are the two ends. The cap $V_r=\mathbb D\cap B(\zeta,r)$ is convex, connected and relatively closed in $\mathbb D\setminus C_r$, and it is open there. It is one component by connectedness and relative closedness. By Lemma 1 applied in the disk there are exactly two components, and the other contains $0$.

The image parametrization has speed $r|f'(\zeta+r e^{i\theta})|$. Its length is the integral of this speed over $I_r$, possibly infinite, by exhausting the open parameter interval by compact subintervals. Cauchy–Schwarz on the interval gives
$$
L(r)^2\le 2\pi r\int_{I_r}|f'(\zeta+r e^{i\theta})|^2\,r\,d\theta.
$$
The real derivative of $f$ is complex multiplication by $f'(z)$ and has determinant $|f'(z)|^2$. Because $f$ is biholomorphic, real change of variables on the open domains gives $\int_{\mathbb D}|f'|^2\,dA=\operatorname{area}(\Omega)<\infty$. Polar change of variables centered at $\zeta$ and Tonelli's theorem for the nonnegative integrand give
$$
\int_{s^2}^s L(r)^2\,\frac{dr}{r}
\le 2\pi \int_{\mathbb D\cap\{s^2<|z-\zeta|<s\}}|f'(z)|^2\,dA
\le 2\pi\,\operatorname{area}(\Omega).
$$
The measure $dr/r$ of $(s^2,s)$ is $\log(1/s)$. Some radius in that interval has $L(r)^2$ at most the displayed bound divided by this measure.

For this radius, the distance between any two image points on the parameter interval is at most the speed integral between their parameters. The speed has finite integral, so the integrals over intervals approaching either end tend to zero. Completeness gives two endpoint limits in $\overline\Omega$. If either were in $\Omega$, continuity of the interior inverse would make the source arc approach a point of $\mathbb D$, whereas it approaches an endpoint on $\partial\mathbb D$. Thus both limits lie on $J$. Injectivity on the open trace follows from that of $f$, and no endpoint meets the open trace. Allowing the parameter to tend to the ends keeps every distance at most $L(r)$. Distinct endpoints give a crosscut. Equal endpoints give a continuous injective parametrization on the quotient circle formed by identifying the ends, hence a Jordan loop. $\square$

## Carathéodory’s theorem and proof

**Theorem [Paper].** Let $\Omega$ be a bounded Jordan domain and $f:\mathbb D\to\Omega$ a biholomorphism, with $f(0)=a$ and $f'(0)>0$ in the normalized case. There is a unique continuous extension $F:\overline{\mathbb D}\to\overline\Omega$. It is a homeomorphism, and its restriction sends $\partial\mathbb D$ bijectively onto $\partial\Omega$. [Carathéodory’s theorem and modern accounts](../sources/SOURCES.md#ch04-jordan-boundary-sources)

### Boundary limits and continuity

For any $0<\eta<d$ take $\delta$ from Lemma 2. Choose $s$ so small that the length bound of Lemma 3 is less than $\delta$. For each $\zeta\in\partial\mathbb D$ use the radius $r$ supplied by that lemma. The interior map $f$ is a homeomorphism, so it takes the components of $\mathbb D\setminus C_r$ to the components of $\Omega\setminus f(C_r)$. There are exactly two, including in the coincident endpoint case by this correspondence. The component containing $a$ is the one coming from the disk side containing $0$. Lemma 2 gives a component missing $a$, which must be $f(V_r)$. Therefore
$$
\operatorname{diam}\overline{f(\mathbb D\cap B(\zeta,r))}\le 2\eta.
$$

The closure $\overline\Omega$ is compact. A sequence of interior points tending to $\zeta$, for example along the radius, has an image subsequence converging to some $p\in\overline\Omega$. For each $\eta$ the subsequence eventually lies in $V_r$, so $p\in\overline{f(V_r)}$. Every interior point $z$ with $|z-\zeta|<r$ satisfies $|f(z)-p|\le2\eta$. Since $\eta$ is arbitrary, every interior approach to $\zeta$ has this same limit. It belongs to $J$, by the inverse-continuity argument of Lemma 3. Set $F(\zeta)=p$ and $F=f$ on $\mathbb D$.

For every $w\in\overline{\mathbb D}\cap B(\zeta,r)$, approximate $w$ from $\mathbb D\cap B(\zeta,r)$. Its images converge to $F(w)$ by the just-proved boundary limit or by interior continuity. It follows that $F(w)\in\overline{f(V_r)}$ and $|F(w)-F(\zeta)|\le2\eta$. This proves continuity of $F$ on the closed disk. Density of $\mathbb D$ and uniqueness of limits prove uniqueness of the extension. Also $F(\overline{\mathbb D})$ is compact, hence closed in the plane, and contains $\Omega$. It equals $\overline\Omega$ since all its values lie there. Since $F(\partial\mathbb D)\subset J$ and $F(\mathbb D)=\Omega$, the boundary values cover $J$.

### Boundary injectivity

Suppose distinct $\zeta_1,\zeta_2\in\partial\mathbb D$ have the same value $p\in J$. The straight chord between them is a disk crosscut. Its image under $F$ is a Jordan loop $C$ with the single common endpoint $p$ on $J$, because $f$ is injective on the open chord and takes interior values in $\Omega$. By Lemma 1 the bounded component $U_C$ is a component of $\Omega$ minus the open image chord, and $\overline{U_C}\cap J=\{p\}$. The interior homeomorphism $f$ takes one component $V$ of the disk minus the open chord onto $U_C$. By Lemma 1 there is an open circle arc of positive length on the boundary of $V$. Every point $\xi$ of that arc can be approached from $V$, so $F(\xi)\in\overline{U_C}\cap J=\{p\}$ by continuity.

A nonconstant holomorphic function on the disk that is continuous up to an open circle arc cannot be constant on that arc. For this application choose an interior point $\xi_0$ of the arc and use the coordinate $w=i(1-\overline{\xi_0}z)/(1+\overline{\xi_0}z)$. It maps the disk to the upper half-plane and takes a subarc about $\xi_0$ to an open interval about $0$. In a sufficiently small upper half-disk in that coordinate, the composition of $f-p$ with the inverse coordinate is holomorphic and extends continuously to zero on the diameter. The [Schwarz reflection theorem](REAL_AXIS_SCHWARZ_REFLECTION_CONTINUATION_TEXTBOOK_EN.md#definitions-and-theorem) applies since the diameter values are real. The reflected holomorphic function vanishes on an interval in its open domain and hence vanishes identically there by analytic uniqueness. Analytic uniqueness on $\mathbb D$ now forces $f\equiv p$, contradicting bijectivity onto $\Omega$. Thus $F$ is injective on the circle.

Interior injectivity and the disjoint ranges $\Omega$ and $J$ now give injectivity on the whole closed disk. The inverse is continuous because $F$ takes every closed subset of the compact closed disk to a compact, hence closed, subset of the Hausdorff space $\overline\Omega$. This proves the theorem. $\square$

## Remarks

### A radial slit identifies two boundary approaches

Let $\Omega_{\mathrm{slit}}=\mathbb D\setminus[0,1)$ and $U=\{u:|u|<1,\ \Im u>0\}$. The closure of $\Omega_{\mathrm{slit}}$ is $\overline{\mathbb D}$, and its boundary is $\partial\mathbb D\cup[0,1]$. Removing $1$ disconnects that boundary into the punctured circle and $[0,1)$, which are both relatively open in the punctured boundary. Removing one point from a Jordan curve leaves a connected set. Thus the slit boundary is not a Jordan curve.

The squaring map $S(u)=u^2$ is a biholomorphism from $U$ onto $\Omega_{\mathrm{slit}}$. This is the same square-root geometry as in the [slit-plane example](RIEMANN_MAPPING_AND_NORMALIZED_UNIQUENESS_TEXTBOOK_EN.md#the-plane-slit-along-the-nonpositive-real-axis), now with $0<\arg(u^2)<2\pi$ and $|u|<1$. Explicitly, $w=\rho e^{i\theta}$ with $0<\rho<1$ and $0<\theta<2\pi$ has the unique preimage $\sqrt\rho\,e^{i\theta/2}$ in $U$. Since $S'(u)=2u\ne0$ there, its inverse is holomorphic by the local inverse theorem. The upper half-disk $U$ is convex and its boundary is the Jordan curve formed by the semicircle and diameter. Take an already supplied Riemann map $g:\mathbb D\to U$. The theorem just proved gives its extension $G:\overline{\mathbb D}\to\overline U$. Thus $S\circ G$ extends the disk map to the slit domain continuously. For every $0<t<1$, the two distinct circle points $G^{-1}(\sqrt t)$ and $G^{-1}(-\sqrt t)$ both map to $t$. Approaching the two points of the diameter from above, the imaginary part of $S(x+iy)$ is $2xy$, so the two approaches in the slit domain are from opposite sides. Precomposing with a disk automorphism sending $0$ to the preimage of the chosen base point, then choosing its rotation so the derivative at $0$ is positive, preserves this collision. Continuous extension alone does not imply one-to-one boundary correspondence. [Classical slit comparison](../sources/SOURCES.md#ch04-jordan-boundary-sources)

### The role of the hypotheses

Boundedness gives finite image area and a compact closure. The Jordan parametrization supplies the short boundary arc in Lemma 2, and Jordan separation supplies the region that a loop can cut off. A norm bound on $f$, even one giving the length estimate of Lemma 3, cannot replace those topological steps. The chosen base point and positive derivative fix the interior coordinate. The theorem asserts a homeomorphism of Euclidean closures. The square calculation shows how a corner can coexist with that conclusion and with unbounded derivative near the circle.

### The interior estimates in P13

In [§4.10.33](04-auxiliary-prime-pairs-and-host-fields.md#p13-derivative-limit) and [§4.10.34](04-auxiliary-prime-pairs-and-host-fields.md#p13-analytic-identity), the alternating and character Abel sums use a summable bound on an open neighborhood in $\Re s>0$. The first uses $B(s_0,1)$ and the second $B(0,|s_0|+1)$, each intersected with $\Re s>\Re s_0/2$. Each propagates its own equality germ at $s=2$. The alternating equality feeds the ordered truncation at $2N$. The character equality feeds the ordered truncation at $N$ and the near-one circle bound at the given modulus $q$. In the latter the radius is $1/(2\log(3q))$, and the Cauchy estimate uses the bound on that circle inside the half-plane. A2’s open-mapping and inverse-function calls in a separate local analytic-set argument concern neighborhoods of interior points. Carathéodory’s theorem here is classical [Paper] with the book’s proof [Expository]. [Fixed declarations and actual uses](../sources/SOURCES.md#ch04-jordan-boundary-sources)

The closure homeomorphism also transports Poisson averages and gives the continuous Dirichlet solution and a boundary probability at each interior point. [Dirichlet problem and harmonic measure](JORDAN_DIRICHLET_AND_HARMONIC_MEASURE_TEXTBOOK_EN.md)

On a regular real-analytic open boundary arc the same map and its inverse extend holomorphically across the boundary and have reciprocal nonzero derivatives there. [Local continuation and arclength density](ANALYTIC_BOUNDARY_ARCS_AND_HARMONIC_MEASURE_DENSITY_TEXTBOOK_EN.md)
