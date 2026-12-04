# Analytic boundary arcs and the arclength density of harmonic measure

## Motivation

Carathéodory’s theorem gives a homeomorphism between the closed disk and the closure of a bounded Jordan domain. Harmonic measure then assigns a boundary arc the Poisson mass of its circle preimage. To find the mass per unit of Euclidean length, we need the speed of the boundary correspondence. On a regular real-analytic arc a local change of complex coordinate turns the arc into an interval. We can reflect the map and its inverse in that interval and recover their speeds from the inverse identities. [Jordan boundary theorem](CARATHEODORY_JORDAN_BOUNDARY_TEXTBOOK_EN.md) · [Harmonic measure on Jordan domains](JORDAN_DIRICHLET_AND_HARMONIC_MEASURE_TEXTBOOK_EN.md#one-boundary-probability-measure-at-each-interior-point)

## Two model coordinates

The affine map $z\mapsto c+Rz$ gives the disk of radius $R$ centered at $c$ and multiplies lengths by $R$. At the center the circle measure is $dt/(2\pi)$, so the mass per unit length on the image circle is $1/(2\pi R)$. Away from the center the circumference is unchanged while the angular weighting varies with the pole.

At a corner of opening $\pi\alpha$, dividing the argument by $\alpha$ straightens the two rays into a line. The corresponding complex power has derivative of magnitude $\alpha^{-1}r^{1/\alpha-1}$ at distance $r$ from the tip. This already suggests how harmonic measure can be small or large per unit length near a corner. We will verify the exact exponent using a bounded Jordan sector.

## Definitions and standing hypotheses

Write $\mathbb D=\{z:|z|<1\}$, $\mathbb T=\partial\mathbb D$, and $J=\partial\Omega$, where $\Omega$ is the bounded domain enclosed by a Jordan curve. Fix a normalization point $b\in\Omega$. Let $F:\mathbb D\to\Omega$ be the Riemann map with $F(0)=b$ and $F'(0)>0$, and put $\psi=F^{-1}$. We use the same symbols for the closure homeomorphisms given by Carathéodory’s theorem. The pole $a\in\Omega$ for harmonic measure is arbitrary. When $a=b$, $\psi(a)=0$. [Normalized Riemann mapping](RIEMANN_MAPPING_AND_NORMALIZED_UNIQUENESS_TEXTBOOK_EN.md) · [Closure homeomorphism](CARATHEODORY_JORDAN_BOUNDARY_TEXTBOOK_EN.md#carathéodorys-theorem-and-proof)

A **regular real-analytic Jordan arc** is a Jordan arc with a real-analytic injective parametrization $\gamma:I\to\mathbb C$ whose real derivative satisfies $\gamma'(t)\ne0$. Here we use an open interval $I$ and require a homeomorphism onto the trace. Real analyticity means that around every $t_0\in I$ the map equals a convergent power series in $t-t_0$ with complex coefficients. For an arc of $J$, we take its open trace $A=\gamma(I)$ to be an open subarc relative to $J$. On a closed subarc the local statements apply at its interior points, and at an endpoint when it belongs to a larger regular analytic boundary subarc.

For $r>0$ write $B_r=\{w:|w|<r\}$, $B_r^+=B_r\cap\{\Im w>0\}$, $B_r^-=B_r\cap\{\Im w<0\}$, and $I_r=(-r,r)$. A biholomorphic coordinate is an injective holomorphic chart with holomorphic inverse on its open image.

## Straightening an analytic arc

**Lemma 1.** For $p=\gamma(t_0)\in A$ there are $s>0$, an open neighborhood $V_0\subset\mathbb C$ of $p$, and a biholomorphic chart $\Gamma:B_s\to V_0$, with $\Gamma(0)=p$, such that
$$
\Gamma(I_s)=J\cap V_0,\qquad
\Gamma(B_s^+)=\Omega\cap V_0,\qquad
\Gamma(B_s^-)=V_0\setminus\overline\Omega.
$$
Consequently $\Gamma^{-1}$ straightens the arc and assigns the interior to the upper half-plane.

**Proof.** Write $\gamma(t_0+x)=\sum_{n\ge0}c_n x^n$ for $|x|<r_0$, with the interval contained in $I$. For $|w|<r_0$ this same series converges normally on every smaller closed disk. Indeed, for radii $r_1<r_2<r_0$ the sequence $c_n r_2^n$ is bounded by convergence at the real point $r_2$, and the terms on $|w|\le r_1$ are dominated by a multiple of $(r_1/r_2)^n$. The resulting map $\Gamma_0(w)=\sum_{n\ge0}c_n w^n$ is holomorphic and $\Gamma_0'(0)=c_1=\gamma'(t_0)\ne0$. Two such complexifications agree as germs by the identity theorem on a smaller disk containing a real interval of agreement.

The complex inverse function theorem gives a neighborhood of $0$ on which $\Gamma_0$ is biholomorphic onto its image. Choose $0<r_3<r_0$ with $B_{r_3}$ in this neighborhood. The trace $\gamma((t_0-r_3,t_0+r_3))$ is relatively open in $J$ by the arc homeomorphism and relative openness of $A$. Its complement in $J$ is compact and misses $p$. By continuity at $0$ choose $0<s<r_3$ so that $V_0=\Gamma_0(B_s)$ avoids this complement. Every $q\in J\cap V_0$ has the form $\Gamma_0(x)$ with $x$ real and $|x|<r_3$. Since $q$ also has a preimage in $B_s$, injectivity on $B_{r_3}$ forces $|x|<s$. Conversely every $\Gamma_0(x)$ for $x\in I_s$ belongs to $J\cap V_0$.

Each open half-disk has connected image disjoint from $J$, so each image lies wholly in one component of $\mathbb C\setminus J$. By Jordan separation, $p$ belongs to the boundary of both components, so both components meet $V_0$. Therefore the two half-disks have images in different components. If necessary compose $\Gamma_0|_{B_s}$ with $w\mapsto-w$ so that the upper half maps inside. The real diameter continues to have the same trace. This gives $\Gamma$ and the claimed three equalities. $\square$ [Classical analytic-curve reflection and separation sources](../sources/SOURCES.md#ch04-analytic-arcs-sources)

## Local biholomorphic continuation

**Theorem 2.** For each $\zeta_0\in A$ let $\xi_0=\psi(\zeta_0)\in\mathbb T$. There are open neighborhoods $U$ of $\xi_0$ and $V$ of $\zeta_0$ and inverse biholomorphisms $\widetilde F:U\to V$ and $\widetilde\psi:V\to U$ extending the corresponding restrictions of the closure maps. They carry the interior, boundary and exterior portions of these neighborhoods onto the respective portions. The extensions are unique as germs at the matched points. In particular,
$$
\widetilde\psi'(\zeta_0)\,\widetilde F'(\xi_0)=1.
$$
The derivatives on the arc and its circle preimage are thus well defined and nonzero. We write $\psi'(\zeta)$ and $F'(\xi)$ for these derivatives.

**Proof.** Use Lemma 1 at $\zeta_0$ and let $\beta=\Gamma^{-1}:V_0\to B_s$. At $\xi_0$ use the circle coordinate and its inverse
$$
\chi(z)=i\frac{1-\overline{\xi_0}z}{1+\overline{\xi_0}z},
\qquad
\eta(w)=\xi_0\frac{i-w}{i+w}.
$$
The imaginary part of $\chi(z)$ is $(1-|z|^2)/|1+\overline{\xi_0}z|^2$. Choose $0<r<1$ so that $B_r$ excludes the inverse pole $-i$. On $U_0=\eta(B_r)$ the coordinate $\chi$ is biholomorphic and $\chi(\xi_0)=0$. The upper half-disk, real diameter and lower half-disk correspond exactly to the disk, the circle and the exterior portions of $U_0$.

Continuity of $F$ on the closed disk at $\xi_0$ gives $0<r_1<r$ such that
$$
F\bigl(\eta(B_{r_1}^+\cup I_{r_1})\bigr)\subset V_0.
$$
Indeed $\eta$ is continuous at $0$, and the open preimage under $F$ of $V_0$ in $\overline{\mathbb D}$ contains a relative ball about $\xi_0$. Independently, continuity of $\psi$ on $\overline\Omega$ at $\zeta_0$ gives $0<s_1<s$ such that
$$
\psi\bigl(\Gamma(B_{s_1}^+\cup I_{s_1})\bigr)\subset U_0.
$$
Define
$$
f_0=\beta\circ F\circ\eta\quad\text{on } B_{r_1}^+\cup I_{r_1},
\qquad
g_0=\chi\circ\psi\circ\Gamma\quad\text{on } B_{s_1}^+\cup I_{s_1}.
$$
Each is continuous up to its diameter, is holomorphic on its open upper half-disk and takes $0$ to $0$. Their diameter values are real because the closure maps carry boundary to boundary, and their upper-half values are strictly upper because the interior maps carry interior to interior. Apply the published real-axis theorem to obtain holomorphic $f$ on $B_{r_1}$ and $g$ on $B_{s_1}$. Reflection takes lower-half inputs to lower-half outputs by conjugation. [Real-axis Schwarz reflection](REAL_AXIS_SCHWARZ_REFLECTION_CONTINUATION_TEXTBOOK_EN.md#definitions-and-theorem)

Since $f(0)=g(0)=0$, choose $0<r_2<r_1$ and $0<s_2<s_1$ by continuity with $f(B_{r_2})\subset B_{s_1}$ and $g(B_{s_2})\subset B_{r_1}$. For $w\in B_{r_2}^+$, the value $f(w)$ lies in $B_{s_1}^+$ and $\Gamma(f(w))=F(\eta(w))$. Hence $g(f(w))=\chi(\psi(F(\eta(w))))=w$. For $v\in B_{s_2}^+$, similarly $\eta(g(v))=\psi(\Gamma(v))$ and $f(g(v))=\beta(F(\psi(\Gamma(v))))=v$. The two compositions are holomorphic on the respective full disks, so the identity theorem gives $g\circ f=\operatorname{id}$ on $B_{r_2}$ and $f\circ g=\operatorname{id}$ on $B_{s_2}$. [Analytic identity theorem](04-auxiliary-prime-pairs-and-host-fields.md#p13-analytic-identity)

To get matching domains, use
$$
U_f=B_{r_2}\cap f^{-1}(B_{s_2}),\qquad
V_g=B_{s_2}\cap g^{-1}(B_{r_2}),
$$
where the set preimages use the extended functions. Both sets are open and contain $0$. For $w\in U_f$, $f(w)\in B_{s_2}$ and $g(f(w))=w\in B_{r_2}$, so $f(w)\in V_g$. For $v\in V_g$, the second identity gives $g(v)\in U_f$ and $f(g(v))=v$. Thus the restrictions are mutually inverse. One may take the component of $U_f$ containing $0$ and its image under $f$.

Set $U=\eta(U_f)$, $V=\Gamma(V_g)$, $\widetilde F=\Gamma\circ f\circ\chi$ and $\widetilde\psi=\eta\circ g\circ\beta$. These maps have the asserted interior and diameter values. The two-sided correspondence follows from the sign of the imaginary part in the flat coordinates, including on the reflected side. Differentiating $\widetilde\psi\circ\widetilde F=\operatorname{id}$ at $\xi_0$ gives the derivative identity. In particular the proof of a nonzero boundary derivative uses holomorphic inverse identities on open sets.

For uniqueness and compatibility, at a boundary point common to two source neighborhoods take a disk about that point in their intersection. The two representatives agree on the open portion in $\mathbb D$, so they agree on the disk. The reverse argument uses a disk about a common target boundary point and its nonempty open portion in $\Omega$. This proves agreement of both germs even if the larger overlap is disconnected. The inverse on each paired neighborhood is the continuation of the original $\psi$, so all local inverse germs used along the arc are consistent. $\square$

## Arclength density on the arc

**Corollary 3.** With the same $F$ and any pole $a\in\Omega$, let $ds$ denote Euclidean arclength measure on $A$. For every relative Borel set $E\subset A$,
$$
\omega_a^\Omega(E)=\int_E
\frac{(1-|\psi(a)|^2)\,|\psi'(\zeta)|}
     {2\pi|\psi(\zeta)-\psi(a)|^2}\,ds(\zeta).
$$
The integrand represents $d(\omega_a^\Omega|_A)/ds$. It is positive and continuous on $A$, and bounded above and away from zero on every nonempty compact subarc of $A$.

**Proof.** Start with a compact nondegenerate subarc $K\subset A$. Its preimage under the boundary homeomorphism is a proper compact circle arc, so take an angular lift $[t_0,t_1]$ with $0<t_1-t_0<2\pi$ giving $\psi(K)=\{e^{it}:t_0\le t\le t_1\}$. The parametrization $\lambda(t)=F(e^{it})$ is injective there and locally real analytic, including past both ends, by Theorem 2 and uniqueness of the continuations. By the chain rule and the inverse identity,
$$
|\lambda'(t)|=|F'(e^{it})|>0,\qquad
|\psi'(\lambda(t))|\,|\lambda'(t)|=1.
$$
The arclength coordinate $s(t)=\int_{t_0}^t|\lambda'(u)|\,du$ is strictly increasing, with a continuously differentiable inverse on the interior. It parametrizes $K$ by arclength on $[0,s(t_1)]$.

Put $w=\psi(a)$. The published measure formula evaluated on $K$ gives
$$
\omega_a^\Omega(K)=\frac{1}{2\pi}\int_{t_0}^{t_1}P_w(e^{it})\,dt,
\qquad
P_w(\xi)=\frac{1-|w|^2}{|\xi-w|^2}.
$$
The ordinary real change of variable from $t$ to $s$ gives $dt/ds=1/|\lambda'(t)|=|\psi'(\lambda(t))|$. Since $\psi(\lambda(t))=e^{it}$, this yields the asserted integral over $K$. The same computation applies to every closed subarc of $K$. Singletons have zero harmonic mass by the circle formula and zero arclength. On $K$ both sides define finite Borel measures. The closed initial subarcs, including the whole of $K$, correspond to the closed initial intervals in $[0,s(t_1)]$. They form an intersection-stable Borel generator, so finite-measure uniqueness extends the equality to every Borel subset of $K$.

Choose increasing compact intervals inside $I$ whose union is $I$ and take their images $K_n$ under $\gamma$. These are increasing compact subarcs exhausting $A$. Arclength on them agrees under restriction since any two regular parametrizations of the same arc give its length on every subarc and hence the same Borel measure. For a relative Borel $E\subset A$, $E\cap K_n$ is Borel on $K_n$ and $E$ is also Borel relative to $J$ by the relative openness of $A$. Continuity from below on both sides proves the formula on $E$. The denominator is positive since $|w|<1=|\psi(\zeta)|$, and local holomorphy and nonzero derivative give the stated continuity and bounds. $\square$ [Published Poisson pushforward](JORDAN_DIRICHLET_AND_HARMONIC_MEASURE_TEXTBOOK_EN.md#one-boundary-probability-measure-at-each-interior-point)

## Example 1. An eccentric pole in a round disk

Let $\Omega=B(c,R)$ and normalize at $b=c$, so $F(z)=c+Rz$. Write $a=c+R\rho e^{i\phi}$ with $0\le\rho<1$ and let $\zeta=c+Re^{it}$. At $\rho=0$ the choice of $\phi$ is immaterial. Then $|\psi'(\zeta)|=1/R$ and the density with respect to $ds=R\,dt$ is
$$
k_a(c+Re^{it})=\frac{1-\rho^2}{2\pi R\,[1-2\rho\cos(t-\phi)+\rho^2]}
=\frac{R^2-|a-c|^2}{2\pi R|\zeta-a|^2}.
$$
For $\rho>0$ the maximum is at $t=\phi$ and the minimum at $t=\phi+\pi$. Their ratio is $((1+\rho)/(1-\rho))^2$.

To check the normalization by hand put $u=t-\phi$. The real part of $(1+\rho e^{iu})/(1-\rho e^{iu})$ is $(1-\rho^2)/(1-2\rho\cos u+\rho^2)$. Expanding the geometric series gives $1+2\sum_{n\ge1}\rho^n\cos(nu)$, with uniform absolute convergence for this fixed $\rho$. The cosine terms integrate to zero over a full period and the constant integrates to $2\pi$. Multiplying by $R/(2\pi R)$ yields total mass one. When $\rho=0$ the calculation returns $1/(2\pi R)$.

## Example 2. Convex and reentrant sector tips

Fix $0<\alpha<2$ and take the bounded Jordan domain
$$
S_\alpha=\{re^{i\theta}:0<r<1,\ 0<\theta<\pi\alpha\}.
$$
The boundary is the union of two distinct radial segments and a simple circular arc whose only contacts with the segments are its endpoints. Use $\log z=\log r+i\theta$ on $S_\alpha$ and set $\nu=1/\alpha$. The map $u=z^\nu$ takes $S_\alpha$ biholomorphically onto the upper half of the unit disk. Its inverse uses arguments in $(0,\pi)$ and multiplies them by $\alpha$. For the next chart take the published upper-half-disk map
$$
H(u)=\frac{T(u)^2-i}{T(u)^2+i},\qquad T(u)=\frac{1+u}{1-u}.
$$
Here $T$ takes the upper half-disk to the first quadrant, squaring takes that quadrant to the upper half-plane, and the last fractional map takes the upper half-plane to $\mathbb D$. The rational function $H$ is holomorphic near $u=0$, with $H(0)=-i$ and $H'(0)=4$. Indeed $T(0)=1$, $T'(0)=2$ and the derivative of $v\mapsto(v-i)/(v+i)$ at $v=1$ is $1$. [Published half-disk coordinate](JORDAN_DIRICHLET_AND_HARMONIC_MEASURE_TEXTBOOK_EN.md#the-diameter-of-an-upper-half-disk)

For the fixed normalization point $b\in S_\alpha$, postcompose $H(z^\nu)$ with a disk automorphism $M$ sending $H(b^\nu)$ to zero and choose its rotation so the derivative at $b$ is positive. A disk automorphism is fractional linear with nonzero derivative and with its denominator bounded away from zero on the closed disk. Thus with $L=M\circ H$ and $\xi_\alpha=L(0)$ we have $\psi(z)=L(z^\nu)$, $|\xi_\alpha|=1$ and $L'(0)\ne0$. Directly from the Taylor series of $L$,
$$
\psi(z)=\xi_\alpha+L'(0)z^\nu+O(|z|^{2\nu}),
\qquad
|\psi'(z)|=\nu|L'(0)|\,|z|^{\nu-1}\bigl(1+O(|z|^\nu)\bigr).
$$
The derivative formula follows by differentiating the composition inside the sector. On either ray away from the tip the chosen branch has a local holomorphic continuation by choosing an argument interval about the ray’s angle. Hence the same magnitude estimate holds on the rays by continuity, with the continuations of Theorem 2 giving those same derivatives.

For acute openings with $\alpha<1$, $|\psi'|$ tends to zero. With $\alpha=1/2$ the power is $z^2$, so $\psi$ actually extends holomorphically with zero derivative at the tip. For reentrant openings with $1<\alpha<2$, $|\psi'|$ is unbounded as $z\to0$ in the sector. In the forward direction $|F'(\psi(z))|=1/|\psi'(z)|$, so the forward derivative grows without bound in the first case and tends to zero in the second. The leading term also gives $|\psi(z)-\xi_\alpha|\sim |L'(0)||z|^\nu$. Thus for $\xi$ approaching $\xi_\alpha$ inside the disk,
$$
|F'(\xi)|\sim \alpha |L'(0)|^{-\alpha}|\xi-\xi_\alpha|^{\alpha-1}.
$$
These are derivative limits from the interior even when there is no holomorphic extension at the tip.

On either radial edge $ds=dr$. At a fixed pole $a$, write $w=\psi(a)$ and let $k_a$ denote the density of Corollary 3. The disk Poisson factor has a positive finite limit at $\xi_\alpha$. Thus along either edge, at distance $r$ from the tip,
$$
k_a(\zeta)=C_a r^{\nu-1}\bigl(1+O(r^\nu)\bigr),
\qquad
C_a=\frac{(1-|w|^2)\,\nu|L'(0)|}{2\pi|\xi_\alpha-w|^2}>0.
$$
The nonvanishing denominator gives the indicated error since $\psi(\zeta)-\xi_\alpha=O(r^\nu)$. For a radial edge segment of length $\varepsilon$ adjacent to the tip, integrating this density gives mass $(C_a/\nu)\varepsilon^\nu+O(\varepsilon^{2\nu})$. The tip has zero mass by the published circle pushforward. This computes the corner effect with a power and the half-disk chart. [Classical sector powers and the earlier square example](../sources/SOURCES.md#ch04-analytic-arcs-sources)

## Remarks on scope and the formal reading

The arclength statement concerns the restriction of harmonic measure to the regular analytic arc. On a compact subarc the two measures bound one another by positive constants. At a nearby corner the example gives the actual power of the distance, which can have either sign. The proof uses analytic parametrizations locally and makes no global boundary regularity assertion.

The theorem, density and examples are classical textbook arguments [Expository]. The adjacent pinned Lean reading concerns open complex neighborhoods. In A2 a coordinate of a complex curve branch is shown to have nonzero derivative by an open-mapping argument, and an analytic inverse of that coordinate is used on an off-center graph to differentiate a branch transition. The formal conjugation argument for a real Dirichlet character compares two already entire functions and propagates their agreement near $2$. P13 uses its two Abel sums on the original open half-plane, the corresponding identities from the germs at $2$, and Cauchy’s estimate on a specified interior circle near $1$. These are the actual source uses. The analytic-arc continuation and the boundary arclength formula are classical companions to that reading. [Pinned declarations and direct consumers](../sources/SOURCES.md#ch04-analytic-arcs-sources) · [P13 interior derivative limit](04-auxiliary-prime-pairs-and-host-fields.md#p13-derivative-limit)

For straight sides meeting at a convex vertex, a sector power straightens the corner and leads to the global polygon integral. [Schwarz–Christoffel maps onto convex polygons](CONVEX_POLYGON_SCHWARZ_CHRISTOFFEL_TEXTBOOK_EN.md)
