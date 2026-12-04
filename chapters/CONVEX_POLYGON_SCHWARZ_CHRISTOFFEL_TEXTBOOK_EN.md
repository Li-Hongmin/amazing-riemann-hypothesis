# Schwarz–Christoffel maps onto convex polygons

## Motivation

Between consecutive vertices of a polygon, the straight edge is a regular analytic boundary arc. The conformal map across its preimage has a nonzero derivative there, and the derivative points along one fixed direction on the edge. At a vertex of angle $\pi\alpha$, an upper half-disk has to fit into an opening of only $\pi\alpha$. The power $u^\alpha$ suggests a derivative of order $\alpha-1$. The Schwarz–Christoffel formula assembles these local powers into the full derivative. The global step is to prove that the quotient after removing the powers is constant. [Analytic boundary arcs and harmonic measure density](ANALYTIC_BOUNDARY_ARCS_AND_HARMONIC_MEASURE_DENSITY_TEXTBOOK_EN.md)

## Two examples of the data

Three prevertices $0,1,\infty$ and three angles $\pi/3$ give the kernel $z^{-2/3}(z-1)^{-2/3}$. Its three side lengths will be copies of the same beta integral. A rectangle uses four exponents $-1/2$. With prevertices $-2,-1,1,2$ the width and height come from different complete elliptic integrals. The [earlier square example](CARATHEODORY_JORDAN_BOUNDARY_TEXTBOOK_EN.md#a-square-and-its-corner-behavior) already computes the square in disk coordinates. These two upper half-plane computations follow the general proof below.

## Definitions and normalization

Let $\mathbb H=\{z:\Im z>0\}$ and let $\widehat{\mathbb R}=\mathbb R\cup\{\infty\}$ be its boundary in the Riemann sphere. Orient this circle by increasing real coordinate and continue from $+\infty$ to $-\infty$ through its one point at infinity. The chart $\zeta=-1/z$ preserves $\mathbb H$ and sends $\infty$ to $0$.

Let $P$ be the interior of a bounded convex polygon with $N\ge3$ distinct vertices $w_1,\ldots,w_N$ in positive (counterclockwise) order. The sides are the full segments $[w_j,w_{j+1}]$, with cyclic indices, and the angles are $\pi\alpha_j$, where $0<\alpha_j<1$ and $\sum_j\alpha_j=N-2$. Write $\beta_j=\alpha_j-1$, so $\sum_j\beta_j=-2$ and the positive exterior turn at $w_j$ is $-\pi\beta_j$. These conditions describe nondegenerate corners of the full convex polygon.

The [Riemann mapping theorem](RIEMANN_MAPPING_AND_NORMALIZED_UNIQUENESS_TEXTBOOK_EN.md#the-riemann-mapping-theorem-paper) and the [Jordan closure homeomorphism](CARATHEODORY_JORDAN_BOUNDARY_TEXTBOOK_EN.md) give a biholomorphism $F:\mathbb H\to P$ with a homeomorphic extension to the spherical closure. Its boundary map has positive orientation. Indeed, transport by an orientation-preserving Cayley chart from the disk, and apply the argument principle to the disk map minus an interior value on circles of radius $r$ approaching $1$. There is exactly one simple preimage, and uniform convergence of the loops gives boundary winding $1$. Thus the **prevertices** $x_j=F^{-1}(w_j)$ occur in the same cyclic order as the vertices.

In an all-finite normalization, place the source point $\infty$ on the preimage of the open side $w_Nw_1$, so $x_1<\cdots<x_N$ are real. In a vertex-at-infinity normalization take $x_N=\infty$ and $x_1<\cdots<x_{N-1}$ real. An automorphism of $\mathbb H$ is a real fractional linear map of positive determinant, considered up to a common scalar in its coefficients. It acts simply transitively on cyclically ordered triples of distinct boundary points. For instance a triple $a<b<c$ is sent to $0,1,\infty$ by $(b-c)(z-a)/((b-a)(z-c))$, whose determinant is positive. The limiting formulas handle an infinite member, and cyclic permutations are realized by automorphisms of $\mathbb H$ permuting $0,1,\infty$. Consequently one can prescribe three compatible prevertices, such as $0,1,\infty$ for $w_1,w_2,w_N$. This boundary normalization and an interior normalization are choices of source coordinates. [Upper half-plane and disk coordinates](RIEMANN_MAPPING_AND_NORMALIZED_UNIQUENESS_TEXTBOOK_EN.md#the-upper-half-plane)

For $u\in\mathbb H$ use $\operatorname{Log}_{\mathbb H}u=\log|u|+i\arg u$ with $0<\arg u<\pi$, and set $u^\lambda=\exp(\lambda\operatorname{Log}_{\mathbb H}u)$ for real $\lambda$. Each factor $(z-x_j)^{\beta_j}$ uses this branch. On the real line away from $x_j$, its upper trace is $(t-x_j)^{\beta_j}$ for $t>x_j$ and $|t-x_j|^{\beta_j}e^{i\pi\beta_j}$ for $t<x_j$. These traces specify the local analytic extensions of the factors across both open intervals. On the left interval the extension uses arguments near $\pi$. [Principal complex powers](04-principal-complex-power-differentiation.md)

Write $m=N$ in the all-finite normalization and $m=N-1$ when $x_N=\infty$. Set
$$
p(z)=\prod_{j=1}^{m}(z-x_j)^{\beta_j},\qquad s=\sum_{j=1}^{m}\beta_j .
$$
The Schwarz–Christoffel theorem for these data has two directions. For the given map $F$, the derivative is $Cp$ for one $C\ne0$. Conversely, given the indicated ordered prevertices and the angle data, every primitive $A+C\int_{z_0}^z p(t)\,dt$ with $C\ne0$ maps $\mathbb H$ biholomorphically onto the interior of a bounded convex polygon with just those corner angles and that boundary order. The integral starts at any fixed $z_0\in\mathbb H$ and is path independent there. Both proofs below are [Expository]. [Classical statement and source reading](../sources/SOURCES.md#ch04-convex-schwarz-christoffel-sources)

## Lemma 1. The local corner factor

At a vertex $w$ of angle $\pi\alpha$, let $v$ be its prevertex and take the local source coordinate $u=z-v$ for $v\in\mathbb R$ or $u=-1/z$ for $v=\infty$. Write $f(u)$ for $F$ in this coordinate. There is a real rotation angle $\theta$ and a holomorphic function $b$ on a full disk about $0$, with $b(0)>0$, such that
$$
f(u)=w+e^{i\theta}u^\alpha b(u)^\alpha,\qquad
f'(u)=u^{\alpha-1}V(u),\qquad V(0)=e^{i\theta}\alpha b(0)^\alpha\ne0,
$$
where $V$ is holomorphic near $0$. The power of $u$ uses $\operatorname{Log}_{\mathbb H}$. The power of $b$ uses a logarithm real at $b(0)$.

**Proof.** A sufficiently small disk about $w$ meets the polygon in exactly a sector of opening $\pi\alpha$. Choose $\theta$ so that $e^{-i\theta}(f(u)-w)$ has arguments in $(0,\pi\alpha)$ for all sufficiently small $u$ in the upper half-disk. This is possible by continuity of the closure map and by avoiding every nonincident side. On the sector use arguments in $(0,\pi\alpha)$ and form
$$
h(u)=\bigl(e^{-i\theta}(f(u)-w)\bigr)^{1/\alpha}.
$$
The argument division maps the two rays into the real line and the open sector into $\mathbb H$. This gives continuous real diameter values, including $h(0)=0$, and a holomorphic map on the upper half-disk with strictly positive imaginary part. Reflect across the real axis to obtain a holomorphic function on a full disk. Its Taylor coefficients at $0$ are real by the reflection symmetry. [Real-axis Schwarz reflection](REAL_AXIS_SCHWARZ_REFLECTION_CONTINUATION_TEXTBOOK_EN.md#definitions-and-theorem)

If the first nonzero term is $a_d u^d$, then along $u=r e^{i\phi}$ the leading imaginary part is $a_d r^d\sin(d\phi)$. For $d\ge2$ this takes both signs on rays with $0<\phi<\pi$, contradicting positivity for small $r$. Thus $d=1$ and $a_1>0$. Factor $h(u)=u b(u)$ with $b(0)=a_1$. On a small enough disk the logarithm of $b$ is holomorphic with imaginary part near $0$. The sum $\operatorname{Log}_{\mathbb H}u+\log b(u)$ is the upper logarithm of $h(u)$. Their difference lies in $2\pi i\mathbb Z$, is constant on the connected upper half-disk, and tends to zero along the positive imaginary axis. Raising to the power $\alpha$ and differentiating now gives the formulas, with
$$
V(u)=e^{i\theta}\bigl(\alpha b(u)^\alpha+u(b(u)^\alpha)'\bigr).
$$
In particular the leading displacement is $e^{i\theta}b(0)^\alpha u^\alpha$ with error $O(|u|^{\alpha+1})$. $\square$

## The derivative of a given polygon map

**Proof.** First examine both derivatives in the chart $\zeta=-1/z$. Put $f_\infty(\zeta)=F(-1/\zeta)$. In the all-finite normalization, the open-side continuation theorem applied in a Cayley disk chart gives $f_\infty'(0)\ne0$. In the vertex-at-infinity normalization, Lemma 1 gives
$f_\infty'(\zeta)=\zeta^{\alpha_N-1} V_\infty(\zeta)$ with $V_\infty(0)\ne0$. Since $d\zeta/dz=1/z^2=\zeta^2$, these statements express $F'(-1/\zeta)$ as $\zeta^2 f_\infty'(\zeta)$ in both cases. [Local biholomorphic continuation](ANALYTIC_BOUNDARY_ARCS_AND_HARMONIC_MEASURE_DENSITY_TEXTBOOK_EN.md#local-biholomorphic-continuation)

For $\zeta\in\mathbb H$ near $0$, direct comparison of logarithms gives
$$
p(-1/\zeta)=e^{i\pi s}\zeta^{-s}B(\zeta),\qquad
B(\zeta)=\prod_{j=1}^m(1+x_j\zeta)^{\beta_j},\qquad B(0)=1.
$$
The logarithms in $B$ are holomorphic near $0$ and vanish there. In each factor, $\operatorname{Log}_{\mathbb H}(-1/\zeta)=i\pi-\operatorname{Log}_{\mathbb H}\zeta$. Adding the small logarithm of $1+x_j\zeta$ gives the logarithm of $-1/\zeta-x_j$ with the prescribed upper branch: the potential integral multiple of $2\pi i$ vanishes along the positive imaginary axis near $0$ and is constant on the small upper half-disk. If $m=N$, then $s=-2$. If $m=N-1$, then $s=-1-\alpha_N$. In particular the product in the latter case has order $-1-\alpha_N$ in the original $z$ coordinate, with the phase in the displayed formula in the $\zeta$ coordinate.

Consider $Q(z)=F'(z)/p(z)$ on $\mathbb H$. It is holomorphic and zero-free there. At each finite prevertex, the factor from Lemma 1 cancels the factor of $p$ with the same branch. The other factors admit nonzero holomorphic extensions across the point on their local upper branches. Consequently $Q$ extends across every finite prevertex with nonzero value. At $\infty$ the powers of $\zeta$ in numerator and denominator are both $2$ or both $1+\alpha_N$, respectively. They cancel with the same branch. The quotient therefore has a holomorphic, nonzero germ in the $\zeta$ chart. At a finite open-edge point the analytic-arc result supplies the corresponding nonzero extension of $F'$, and $p$ is also locally holomorphic and nonzero.

On a real interval between prevertices, the upper trace of $p$ is a positive real speed times a fixed phase. This follows from the branch convention. The boundary derivative of $F$ also has a fixed direction there. It is nonzero by open-edge continuation and points along the positively traversed edge since the boundary map preserves order. Hence $Q$ has constant phase on each such interval. At a finite prevertex the two phases agree because there is a common nonzero limit of $Q$. Stepping through the finite prevertices gives a common phase on all real intervals, including both unbounded ones.

Choose a unit complex constant $\lambda$ so that $q=\overline\lambda Q$ is real along $\mathbb R$. The real-axis reflection theorem gives an entire function by continuing $q$ below $\mathbb R$ as $\overline{q(\overline z)}$. The chart calculation bounds it near infinity in the upper half-plane, and reflection gives the same bound below. It is bounded on the remaining compact disk, so Liouville’s theorem makes it constant. The constant is nonzero. Thus
$$
F'(z)=C\prod_{j=1}^N(z-x_j)^{\alpha_j-1}\quad(x_j\in\mathbb R\ \text{for all }j),
\qquad
F'(z)=C\prod_{j=1}^{N-1}(z-x_j)^{\alpha_j-1}\quad(x_N=\infty).
$$
The missing corner factor at $\infty$ is accounted for by the coordinate change in the differential:
$$
\frac{d}{d\zeta}F(-1/\zeta)
=C e^{-i\pi(1+\alpha_N)}\zeta^{\alpha_N-1} B(\zeta)
\qquad (x_N=\infty).
$$
Thus that corner has exponent $\alpha_N-1$ in a finite local coordinate, just like every other corner. Integrating the derivative on $\mathbb H$ gives $F(z)=F(z_0)+C\int_{z_0}^z p(t)\,dt$. $\square$

## Lemma 2. Closure of the integral and strict turns

For the prescribed data write $G(z)=A+C\int_{z_0}^z p(t)\,dt$. It extends continuously to the spherical closure of $\mathbb H$. Its oriented boundary is a closed chain of $N$ nonzero straight edges with consecutive left turns $-\pi\beta_j$.

**Proof.** Near each finite prevertex $x_j$, write $G'(x_j+u)=u^{\alpha_j-1}U_j(u)$ where $U_j$ is holomorphic in a disk and $U_j(0)\ne0$. If $U_j(u)=\sum_{n\ge0}a_nu^n$, a primitive on the small upper half-disk is
$$
\sum_{n\ge0}\frac{a_n u^{n+\alpha_j}}{n+\alpha_j}.
$$
It is obtained by differentiation on compact subsets and extends continuously to the diameter, with value zero at $0$ and leading term $a_0u^{\alpha_j}/\alpha_j$. The series converges uniformly up to the diameter on a smaller closed half-disk by comparison with the absolute Taylor series there. The difference from $G$ is constant on the connected upper half-disk. This gives a common limiting value at $x_j$, with error $O(|u|^{\alpha_j+1})$ after the leading term is removed. Away from the prevertices an ordinary local holomorphic primitive gives the boundary value and derivative.

At $\infty$, in the $\zeta$ chart the derivative of $G(-1/\zeta)$ is $C e^{i\pi s}\zeta^{-s-2}B(\zeta)$. In the finite case this is holomorphic with value $C$ at $0$, so
$$
G(z)=G(\infty)-C/z+O(|z|^{-2}).
$$
In the infinite-vertex case the same primitive series applies with $\alpha_N$ in place of $\alpha_j$, giving
$$
G(-1/\zeta)=G(\infty)+
  \frac{C e^{-i\pi(1+\alpha_N)}}{\alpha_N}\zeta^{\alpha_N}
  +O(|\zeta|^{\alpha_N+1}).
$$
In both cases the two ends of $\mathbb R$ have the same limiting value. The bounds $|G'(z)|=O(|z|^{-2})$ or $O(|z|^{-1-\alpha_N})$ also give absolute convergence on the real tails. The finite endpoints are integrable since $\alpha_j-1>-1$. These facts give continuous boundary values in the full spherical topology.

On each real interval $G'(t)$ has constant direction and positive speed $|C|\prod_{j\le m}|t-x_j|^{\beta_j}$. Integration therefore traces the straight segment between its endpoint values strictly monotonically. The finite prevertex $x_j$ removes the phase factor $e^{i\pi\beta_j}$ as $t$ increases across it, giving the turn $-\pi\beta_j\in(0,\pi)$. In the all-finite case the phases at the two real tails are the same since $s=-2$. They join through $\infty$ into one directed side, and both pieces have positive length. In the other case the phase on the leftmost tail relative to the rightmost one is $e^{i\pi s}=e^{i\pi(1-\alpha_N)}$, giving the required positive turn through $\infty$ from right tail to left tail. Every edge vector is the integral of its positive speed times its direction. Summing the boundary increments telescopes to zero by the common limiting value at $\infty$. $\square$

## Lemma 3. A closed chain with these turns bounds a convex polygon

Suppose a closed chain of $N\ge3$ nonzero edges has all left turns in $(0,\pi)$ and their sum is $2\pi$. Every vertex other than the endpoints of each edge lies strictly to its left. The chain is the positively oriented simple boundary of its convex hull.

**Proof.** Translate and rotate one edge to run along the positive real axis. Lift the directions of all later edges to increasing angles between $0$ and $2\pi$. The next edge has angle in $(0,\pi)$ and the last in $(\pi,2\pi)$ by the turn bounds. The increments of height are first positive, then possibly zero at angle $\pi$, and then negative. The total height change is zero by closure. At any intervening vertex other than the two endpoints of the fixed edge the height is positive. During the increasing part it has already received the first positive increment. During the decreasing part there is still a negative last increment to bring it back to zero. This proves strict support for every edge in cyclic order. It implies that the vertices are distinct and that the hull is two-dimensional. Each segment is an entire edge of the convex hull because the only vertices on its supporting line are its endpoints. The face boundary of the finite convex hull is a cycle, and the exhibited edges already give both incident edges at every vertex. Thus they give the full hull boundary with the interior to the left. $\square$

## The image of the integral

**Proof of the converse.** Apply Lemma 3 to the chain from Lemma 2, using $\sum_j(-\pi\beta_j)=2\pi$. Its turning and support properties give a bounded convex polygon $\Omega$ with angles $\pi\alpha_j$. The boundary parametrization from Lemma 2 is continuous and bijective onto $\partial\Omega$. In the all-finite case the two tail pieces form the same edge and their interiors are disjoint because each advances in the same direction to or from $G(\infty)$.

Compose $G$ with an orientation-preserving Cayley map $\eta:\mathbb D\to\mathbb H$. The result $g$ is holomorphic in the disk and continuous on the closed disk, with the positive polygon boundary traced once. For $w\notin\partial\Omega$, the circles $g(re^{it})-w$ converge uniformly to $g(e^{it})-w$. The segment homotopy avoids zero for $r$ sufficiently close to $1$ because the limiting curve has positive distance from zero. The [disk argument principle](04-rouche-boundary-perturbation.md#the-argument-principle-on-a-disk) counts zeros of $g-w$ inside $|z|<r$ with multiplicity. Their number is $1$ for $w\in\Omega$ and $0$ for exterior $w$. Taking radii increasing to $1$ gives the same assertions in the full disk. An interior point cannot map to the polygon boundary, because the open mapping theorem would give nearby exterior values. Thus $G$ is bijective onto $\Omega$, and its derivative $Cp$ never vanishes, giving a holomorphic inverse. It extends to a homeomorphism of closures by the boundary bijection and compactness of the spherical source closure. $\square$

For fixed prevertices, exponents and branch, replacing $(A,C)$ by $(A',C')$ gives $G_{\rm new}=A'+(C'/C)(G-A)$. This is exactly the freedom of orientation-preserving Euclidean similarities: translation, positive scale and rotation. Changing $z_0$ only changes the additive constant.

### Matching the side lengths of a prescribed polygon

For each oriented prevertex interval $I_j$ from $x_j$ to $x_{j+1}$, let $\ell_j=\int_{I_j}|p(t)|\,dt$, with both tails added if $\infty$ is inside the interval. Matching the prescribed polygon requires
$$
|w_{j+1}-w_j|=|C|\,\ell_j\quad\text{for every }j.
$$
These simultaneous relations are sufficient once the angles are fixed: choose the phase of $C$ to align the first edge, use the same consecutive turns to align all edge vectors, and translate one vertex. Arbitrary ordered prevertices produce a convex polygon with the requested angles but may produce different length ratios. Existence of the matching tuple follows from the published Riemann map onto the prescribed polygon, its Jordan boundary correspondence and the derivative formula just proved. The prevertices of that particular map satisfy all the length equations. If two tuples give the same labeled polygon up to an orientation-preserving similarity, compose one map with that similarity and then with the inverse of the other map. This identifies the tuples by an automorphism of $\mathbb H$. Prescribing the same three labeled prevertices removes that freedom. Counting free parameters by itself gives no existence argument for the length equations.

## Worked example 1. The equilateral triangle and the beta integral

Set $x_1=0$, $x_2=1$, $x_3=\infty$, all $\alpha_j=1/3$, and $C=e^{2\pi i/3}$. Choose the additive constant so that $G(0)=0$. The boundary derivative is a positive multiple of $1$ on $(0,1)$, of $e^{2\pi i/3}$ on $(1,\infty)$, and of $e^{-2\pi i/3}$ on $(-\infty,0)$. Its speed is $|x|^{-2/3}|x-1|^{-2/3}$. The three length integrals equal
$$
L=\int_0^1 t^{-2/3}(1-t)^{-2/3}\,dt
=\mathrm B(1/3,1/3)=\frac{\Gamma(1/3)^2}{\Gamma(2/3)}.
$$
For $(1,\infty)$ substitute $t=1/x$, so $x-1=(1-t)/t$ and $|dx|=t^{-2}dt$. For $(-\infty,0)$ take $x=-t/(1-t)$, so $|x|=t/(1-t)$, $1-x=1/(1-t)$ and $|dx|=(1-t)^{-2}dt$. Each substitution produces the displayed integral on $(0,1)$ after reversing limits. The gamma quotient is Euler’s beta identity. It follows by writing $\Gamma(a)\Gamma(b)$ as an integral over positive $u,v$ and setting $u=rt,\ v=r(1-t)$, with Jacobian $r$. The radial integral is then $\Gamma(a+b)$. [Euler’s beta integral](https://dlmf.nist.gov/5.12.E1)

The edge vectors sum to $L(1+e^{2\pi i/3}+e^{-2\pi i/3})=0$. The vertices are $0$, $L$ and $Le^{i\pi/3}$. By the converse, the primitive maps the whole upper half-plane onto the interior of this triangle. Multiplying $C$ by $1/L$ gives a unit side.

For the branch check at $0$, $(z-1)^{-2/3}$ has upper continuation with value $e^{-2\pi i/3}$, so $G(z)=3z^{1/3}+O(|z|^{4/3})$. At $1$ the other factor has value $1$, giving $G(1+u)=L+3e^{2\pi i/3}u^{1/3}+O(|u|^{4/3})$. At $\infty$, $s=-4/3$ and $C e^{i\pi s}=e^{-2\pi i/3}$. Thus $G(-1/\zeta)=G(\infty)+3e^{-2\pi i/3}\zeta^{1/3}+O(|\zeta|^{4/3})$. The tails converge absolutely since the speed is $O(|x|^{-4/3})$. All three corners have the same displacement order in their own finite coordinates.

## Worked example 2. A non-square rectangle and elliptic integrals

Take $0<k<1$ and the four prevertices $-1/k,-1,1,1/k$, all with $\alpha_j=1/2$. Set $C=-1/k$ with the prescribed branches. The boundary derivative is positive real on $(-1,1)$ because there are two negative factors before taking the powers. The right vertical side $(1,1/k)$ points upward, the two outer tails form the leftward top side, and $(-1/k,-1)$ points down. Write $k'=\sqrt{1-k^2}$ and define
$$
K(k)=\int_0^{\pi/2}\frac{d\theta}{\sqrt{1-k^2\sin^2\theta}}.
$$
Here $k$ is the modulus. The bottom width is
$$
W=\int_{-1}^1\frac{dx}{\sqrt{(1-x^2)(1-k^2x^2)}}=2K(k)
$$
using $x=\sin\theta$ on the positive half. The right-hand height is
$$
H=\int_1^{1/k}\frac{dx}{\sqrt{(x^2-1)(1-k^2x^2)}}=K(k').
$$
Indeed take $x=d^{-1/2}$ with $d=1-k'^2\sin^2\theta$. Then $x^2-1=k'^2\sin^2\theta/d$, $1-k^2x^2=k'^2\cos^2\theta/d$ and $dx=k'^2\sin\theta\cos\theta\,d^{-3/2}d\theta$. Division leaves $d^{-1/2}d\theta$ and the transformed limits are $0$ and $\pi/2$. [Legendre’s complete elliptic integral](https://dlmf.nist.gov/19.2.E8)

Evenness of the speed gives the same height on the left. Each outer tail has length $K(k)$. On the right tail, $x=1/(kt)$ and $0<t<1$ give
$$
\frac{|dx|}{\sqrt{(x^2-1)(k^2x^2-1)}}
=\frac{dt}{\sqrt{(1-k^2t^2)(1-t^2)}}.
$$
The left tail contributes the same by evenness. The total horizontal and vertical increments cancel. Choose $G(-1)=0$ so the continued boundary values in order starting there are $0,W,W+iH,iH$, and $G(\infty)=W/2+iH$. The converse gives the full rectangle interior.

For the specific prevertices $-2,-1,1,2$, take $k=1/2$. Then
$$
\frac{W}{H}=\frac{2K(1/2)}{K(\sqrt 3/2)}>1.
$$
The integrand for $K(\sqrt 3/2)$ is at most $2$ and strictly smaller before $\pi/2$, so $H<\pi$. The integrand for $K(1/2)$ is strictly greater than $1$ on $(0,\pi/2]$, so $W>\pi$. This gives a non-square example with an exact aspect ratio.

At any of the four prevertices $x_j$, put $a_j=C\prod_{l\ne j}(x_j-x_l)^{-1/2}$ with the upper traces used in the coefficients. Then $G(x_j+u)-G(x_j)=2a_j u^{1/2}+O(|u|^{3/2})$ and $a_j\ne0$. For example at $x_j=1$ with $k=1/2$, the other differences are $3,2,-1$, giving $a_j=2i/\sqrt 6$. At $\infty$, $G'(z)=Cz^{-2}(1+O(|z|^{-1}))$, so the tails are integrable and $G(-1/\zeta)=G(\infty)+C\zeta+O(|\zeta|^2)$. Infinity is a regular side point in this example.

## Remarks on scope and the formal reading

The theorem concerns the full interior of a bounded convex polygon with positive side lengths and angles strictly between $0$ and $\pi$. The earlier open-arc continuation applies on each open side. The [arclength density of harmonic measure](ANALYTIC_BOUNDARY_ARCS_AND_HARMONIC_MEASURE_DENSITY_TEXTBOOK_EN.md#arclength-density-on-the-arc) can be read there using the derivative of the same conformal correspondence.

The Schwarz–Christoffel proof and the two integral calculations are classical [Expository] material. The adjacent fixed A2 source reading follows a local analytic coordinate with nonzero derivative into an inverse used for a branch transition, and follows a double-conjugation and identity argument for real-character $L$-functions. P13 has its own analytic inputs: the alternating and nonprincipal Abel sums at their original interior neighborhoods, analytic identity from a germ at $2$, and the specified near-one interior Cauchy circle. The pinned Mathlib logarithm and complex-power derivatives clarify the branch conventions used here. The polygon theorem is classical background outside the formal P13 inputs. [Declaration map and reading bounds](../sources/SOURCES.md#ch04-convex-schwarz-christoffel-sources) · [P13 analytic identity](04-auxiliary-prime-pairs-and-host-fields.md#p13-analytic-identity) · [P13 derivative limit](04-auxiliary-prime-pairs-and-host-fields.md#p13-derivative-limit)
