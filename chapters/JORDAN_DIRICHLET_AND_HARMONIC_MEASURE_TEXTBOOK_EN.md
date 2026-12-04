# The Dirichlet problem and harmonic measure on Jordan domains

A continuous boundary temperature determines the temperature at every interior point of a bounded Jordan domain. The solution at a fixed point is an average with respect to a probability measure on the boundary. Moving that point changes the weights. Changing the conformal coordinate used to calculate the weights gives the same measure at the original point.

We use Carathéodory’s closure homeomorphism to transport continuous data in both directions. The disk theorem solves the problem in that coordinate. [Jordan boundary theorem](CARATHEODORY_JORDAN_BOUNDARY_TEXTBOOK_EN.md) · [Normalized Riemann mapping](RIEMANN_MAPPING_AND_NORMALIZED_UNIQUENESS_TEXTBOOK_EN.md) · [Disk Poisson integral and uniqueness](DISK_POISSON_BOUNDARY_VALUES_AND_HARNACK_TEXTBOOK_EN.md)

## A first example

Take the boundary function $h(e^{it})=\cos t$. The function $w\mapsto\Re w$ is harmonic on the disk with this trace. The solution has value zero at the center and $1/2$ at the point $1/2$. Uniform angular measure averages $h$ to zero. The measure for $1/2$ must favor a different part of the circle. We will calculate how much mass it gives to the right semicircle and then transfer that calculation to a straight segment of a noncircular boundary.

## Definitions and disk input

Write $\mathbb D=\{w\in\mathbb C:|w|<1\}$ and $\mathbb T=\partial\mathbb D$. Let $m$ be normalized angular measure on $\mathbb T$, given by $dt/(2\pi)$ under $\xi=e^{it}$. For $w\in\mathbb D$ set

$$
P_w(\xi)=\frac{1-|w|^2}{|\xi-w|^2},\qquad \xi\in\mathbb T.
$$

The disk result supplies positivity and $\int_{\mathbb T}P_w\,dm=1$. For $h\in C(\mathbb T;\mathbb R)$ the function $V_h(w)=\int_{\mathbb T}hP_w\,dm$ extends to a continuous $\widehat V_h:\overline{\mathbb D}\to\mathbb R$ with trace $h$. It is the unique such extension harmonic on $\mathbb D$. Its full continuity on the closed disk gives convergence along every interior approach to each boundary point.

Let $\Omega$ be the bounded component enclosed by a Jordan curve and write $J=\partial\Omega$. Choose a biholomorphism $f:\mathbb D\to\Omega$. Its continuous extension $F:\overline{\mathbb D}\to\overline\Omega$ is a homeomorphism with $F^{-1}|_\Omega=f^{-1}$. Write $\phi=F|_{\mathbb T}:\mathbb T\to J$. The normalized Riemann map in the earlier companion has the opposite direction. For a chosen base point $a\in\Omega$, its inverse is the choice of $f$ with $f(0)=a$ and $f'(0)>0$.

For an open set $O\subset\mathbb C$, write $\operatorname{Har}(O)$ for the real $C^2$ functions $u:O\to\mathbb R$ satisfying $\Delta u=0$. A **continuous Dirichlet solution** with datum $g:J\to\mathbb R$ is a continuous $U:\overline\Omega\to\mathbb R$ with $U|_\Omega\in\operatorname{Har}(\Omega)$ and $U|_J=g$. Complex data can be handled by solving for the two real components.

## Conformal transport and the continuous Dirichlet problem

**Lemma 1 (harmonicity under holomorphic substitution).** Let $A,B\subset\mathbb C$ be open, let $k:A\to B$ be holomorphic, and let $u\in C^2(B;\mathbb R)$. For $x\in A$,

$$
\Delta(u\circ k)(x)=|k'(x)|^2(\Delta u)(k(x)).
$$

**Proof.** Write $k=p+iq$ for real functions $p,q$ on $A$. The two-variable chain rule gives

$$
\begin{aligned}
\Delta(u\circ k)
&=(u_{11}\circ k)|\nabla p|^2+2(u_{12}\circ k)\nabla p\cdot\nabla q\\
&\quad +(u_{22}\circ k)|\nabla q|^2+(u_1\circ k)\Delta p+(u_2\circ k)\Delta q.
\end{aligned}
$$

The Cauchy–Riemann equations give orthogonal gradients with $|\nabla p|^2=|\nabla q|^2=|k'|^2$. Differentiating those equations gives $\Delta p=\Delta q=0$. This proves the identity. For a biholomorphism the same argument applies to its holomorphic inverse. [Literature and pinned formal supplies](../sources/SOURCES.md#ch04-jordan-harmonic-sources)

**Theorem 2 (continuous Dirichlet problem).** For every $g\in C(J;\mathbb R)$ there is a unique continuous Dirichlet solution $U_g$, given in the interior by

$$
U_g(f(w))=\int_{\mathbb T}g(\phi(\xi))P_w(\xi)\,dm(\xi),\qquad w\in\mathbb D.
$$

**Proof.** Pull back the datum to the continuous $h=g\circ\phi:\mathbb T\to\mathbb R$. Apply the disk theorem to get $\widehat V_h:\overline{\mathbb D}\to\mathbb R$ and set $U_g=\widehat V_h\circ F^{-1}:\overline\Omega\to\mathbb R$. Both factors are continuous on the stated spaces. At $\zeta\in J$, $F^{-1}(\zeta)=\phi^{-1}(\zeta)$, so $U_g(\zeta)=h(\phi^{-1}(\zeta))=g(\zeta)$. In the interior the formula is $V_h\circ f^{-1}:\Omega\to\mathbb R$, which is harmonic by Lemma 1.

If $U$ is another continuous solution, $U\circ F$ on $\overline{\mathbb D}$ has trace $h$ and harmonic restriction $(U|_\Omega)\circ f$. Disk uniqueness identifies it with $\widehat V_h$. Surjectivity of $F$ gives $U=U_g$ throughout the closure. In particular $U_g(z)\to g(\zeta)$ as $z\to\zeta$ through $\Omega$. [Classical inputs](../sources/SOURCES.md#ch04-jordan-harmonic-sources)

## One boundary probability measure at each interior point

**Definition.** For $z=f(w)\in\Omega$ let $\nu_w=P_w\,dm$ on the Borel sets of $\mathbb T$. Define $\omega^f_z$ by pushing $\nu_w$ forward by $\phi$:

$$
\omega^f_z=\phi_{\#}\nu_w,\qquad
\omega^f_z(E)=\int_{\phi^{-1}(E)}P_w(\xi)\,dm(\xi),\qquad E\subset J\text{ Borel}.
$$

Continuity of $\phi$ makes the inverse image Borel. Inverse images preserve disjoint unions, so countable additivity follows from that of $\nu_w$. Positivity and unit mass follow from the disk kernel. The pushforward identity for integrals follows first for indicators, then for simple functions and by monotone convergence for nonnegative Borel data. Taking positive and negative parts gives the identity for bounded real Borel data. In particular,

$$
U_g(z)=\int_J g(\zeta)\,d\omega^f_z(\zeta)\qquad (g\in C(J;\mathbb R)).
$$

**Lemma 3 (continuous tests determine the measure).** Two Borel probabilities $\mu,\nu$ on $J$ with the same integrals against all real continuous functions are equal.

**Proof.** For each nonempty closed set $K\subset J$, the continuous functions $\max(0,1-n\,\operatorname{dist}(\,\cdot\,,K))$ decrease pointwise to $\mathbf 1_K$. Dominated convergence gives $\mu(K)=\nu(K)$. Agreement also holds on the empty set. The closed sets contain $J$, are closed under finite intersections, and generate its Borel sigma algebra. The sets on which the measures agree contain $J$, are closed under complement and under countable disjoint unions. The pi-lambda theorem gives agreement on all Borel sets.

**Theorem 4 (independence of the conformal coordinate).** For each fixed $z\in\Omega$, $\omega^f_z$ is the same Borel probability for every choice of $f:\mathbb D\to\Omega$. Denote it by $\omega^\Omega_z$, or $\omega_z$ when the domain is fixed.

**Proof.** For a second choice $f_1:\mathbb D\to\Omega$ use its closure extension $F_1$, its boundary map $\phi_1$, and $w_1=f_1^{-1}(z)$. Both constructions integrate every $g\in C(J;\mathbb R)$ to the value of the unique $U_g$ at the same $z$. Lemma 3 therefore gives equality on all Borel subsets of the same $J$. This applies when $f_1$ is obtained by precomposing $f$ with a rotation and when $f_1$ is normalized at any other point of $\Omega$. The coordinate changes from $w$ to $w_1$ while the pole stays fixed. In particular, at $z$ one may choose a chart with $f(0)=z$, in which case $P_0=1$ and $\omega_z=\phi_{\#}m$. [Centered formulation in the literature](../sources/SOURCES.md#ch04-jordan-harmonic-sources)

**Remark (comparing domains).** Let $\Psi:\Omega_1\to\Omega_2$ be a biholomorphism between bounded Jordan domains. Choose $f_j:\mathbb D\to\Omega_j$ with extensions $F_j$. The disk automorphism $f_2^{-1}\circ\Psi\circ f_1$ extends homeomorphically to the closed disk by the same Jordan theorem. Composing the extensions gives a homeomorphism $\widehat\Psi:\overline{\Omega_1}\to\overline{\Omega_2}$ extending $\Psi$. The chart $\Psi\circ f_1$ has boundary map $(\widehat\Psi|_{\partial\Omega_1})\circ\phi_1$. Its pole coordinate for $\Psi(z)$ is $f_1^{-1}(z)$. The definition and Theorem 4 give

$$
\omega^{\Omega_2}_{\Psi(z)}=(\widehat\Psi|_{\partial\Omega_1})_{\#}\omega^{\Omega_1}_z.
$$

## Borel data and boundary limits

**Proposition 5 (harmonicity in the pole).** For each bounded real Borel function $b:J\to\mathbb R$, the function $z\mapsto\int_J b\,d\omega_z$ is harmonic on $\Omega$. In particular $z\mapsto\omega_z(E)$ is harmonic for each fixed Borel set $E\subset J$ and takes values in $[0,1]$.

**Proof.** Write $h=b\circ\phi$, a bounded Borel function on $\mathbb T$. For each $\xi\in\mathbb T$ the function $w\mapsto(\xi+w)/(\xi-w)$ is holomorphic on $\mathbb D$ and has real part $P_w(\xi)$. On $|w|\le r<1$ its first and second complex derivatives have absolute values at most $2/(1-r)^2$ and $4/(1-r)^3$, since the derivatives are $2\xi/(\xi-w)^2$ and $4\xi/(\xi-w)^3$. The complex kernel is bounded there by $(1+r)/(1-r)$. The real partial derivatives up to order two of $P_w(\xi)$ inherit the bounds for their respective orders by the Cauchy–Riemann equations. Multiplication by the bounded $h$ gives an integrable majorant for each derivative.

At any interior point choose such an $r$ with the point strictly inside its disk. Dominated convergence applied to local difference quotients and to the derivatives shows that $\int_{\mathbb T}P_w h\,dm$ is $C^2$ and its Laplacian is the integral of the zero Laplacians. Lemma 1 transports it by $f^{-1}$. For $b=\mathbf 1_E$ the integral equals the mass by the pushforward formula. [Related fixed disk production](../sources/SOURCES.md#ch04-jordan-harmonic-sources)

**Proposition 6 (boundary continuity points).** As $z\to\zeta\in J$ through $\Omega$, $\omega_z$ converges weakly to the point mass $\delta_\zeta$. If $\mathbf 1_E$ is continuous at $\zeta$ in the relative topology of $J$, then $\omega_z(E)\to\mathbf 1_E(\zeta)$.

**Proof.** Theorem 2 gives convergence against every continuous test to its value at $\zeta$, which is the definition of weak convergence here. If $\zeta$ is in the relative interior of $E$, choose $\delta>0$ with $J\cap B(\zeta,\delta)\subset E$. The test $v(\eta)=\max(0,1-|\eta-\zeta|/\delta)$ has $v(\zeta)=1$ and $0\le v\le\mathbf 1_E$. Its limiting integral is one, so the mass of $E$ tends to one. If $\zeta$ is in the relative interior of $J\setminus E$, use the same test for the complement. These are exactly the continuity cases for the indicator. The estimate allows any approach through $\Omega$.

**Example (a jump on a circle arc).** In $\mathbb D$ take $E=\{\xi\in\mathbb T:\Im\xi>0\}$. Let $T(w)=(1+w)/(1-w)$, which is in the right half-plane on $\mathbb D$. The harmonic function

$$
v(w)=\frac12+\frac{1}{\pi}\arg T(w),\qquad -\frac{\pi}{2}<\arg T(w)<\frac{\pi}{2},
$$

has radial limits one on the upper arc and zero on the lower arc. Indeed, $T(e^{it})=i\cot(t/2)$ for $0<t<2\pi$, and the argument is the imaginary part of a holomorphic logarithm on the right half-plane. To identify $v$ with the integral of the indicator, apply the disk representation to $u\mapsto v(\rho u)$ on the closed unit disk for $|w|<\rho<1$. It represents $v(w)$ by $\int_{\mathbb T}v(\rho\xi)P_{w/\rho}(\xi)\,dm$. For fixed $w$ the kernels converge uniformly to $P_w$ as $\rho\uparrow1$. The bounded data converge at every $\xi$ except possibly $\pm1$, which have zero $m$-mass. Dominated convergence gives $v(w)=\omega^{\mathbb D}_w(E)$.

At the endpoint $1$ the radial limit is $1/2$. For each $\theta\in(-\pi/2,\pi/2)$ let $w=(s e^{i\theta}-1)/(s e^{i\theta}+1)$ with $s>0$. This lies in $\mathbb D$, tends to $1$ as $s\to\infty$, and has $v(w)=1/2+\theta/\pi$. The unrestricted limit fails to exist. Transporting these paths by $f$ gives the same failure at $\phi(1)$ for the image arc in any Jordan chart. Also, $\omega_z$ has zero mass on each singleton because its preimage under $\phi$ is a singleton and $\nu_w$ has a density with respect to $m$. Thus adding or omitting arc endpoints leaves the interior function unchanged. An indicator can therefore define an interior harmonic function while failing to have a continuous extension with the prescribed trace.

## Two explicit probabilities

### A disk arc seen from an off-center point

Take $0<r<1$, $0<\alpha<\pi$, and the arc $E_\alpha=\{e^{it}:-\alpha<t<\alpha\}$ centered at $1$. Put $x=\tan(t/2)$. Then $dt=2\,dx/(1+x^2)$ and $\cos t=(1-x^2)/(1+x^2)$, so

$$
\begin{aligned}
\omega^{\mathbb D}_r(E_\alpha)
&=\frac{1}{2\pi}\int_{-\alpha}^{\alpha}
  \frac{1-r^2}{1-2r\cos t+r^2}\,dt\\
&=\frac{1-r^2}{\pi}
  \int_{-\tan(\alpha/2)}^{\tan(\alpha/2)}
  \frac{dx}{(1-r)^2+(1+r)^2x^2}\\
&=\left[\frac{1}{\pi}\arctan\!\left(\frac{1+r}{1-r}x\right)\right]_{-\tan(\alpha/2)}^{\tan(\alpha/2)}\\
&=\frac{2}{\pi}\arctan\!\left(\frac{1+r}{1-r}\tan\frac{\alpha}{2}\right).
\end{aligned}
$$

At $r=0$ the expression gives $\alpha/\pi$. For fixed $\alpha>0$ it tends to one as $r\uparrow1$. In particular the right semicircle at $r=1/2$ has mass $(2/\pi)\arctan 3$. Simultaneous rotation of the arc and pole preserves the value by rotation invariance of $m$ and the identity $P_{\lambda w}(\lambda\xi)=P_w(\xi)$ for $|\lambda|=1$.

### The diameter of an upper half-disk

Let $S=\{z:|z|<1,\ \Im z>0\}$. Its Jordan boundary consists of the diameter $[-1,1]$ and the upper semicircle. The Cayley function $T(z)=(1+z)/(1-z)$ maps $S$ onto $Q=\{u:\Re u>0,\ \Im u>0\}$. Indeed,

$$
\Re T(z)=\frac{1-|z|^2}{|1-z|^2},\qquad
\Im T(z)=\frac{2\Im z}{|1-z|^2},
$$

and its inverse $(u-1)/(u+1)$ has modulus less than one exactly when $\Re u>0$ and has imaginary part $2\Im u/|u+1|^2$. Squaring maps $Q$ biholomorphically onto $\mathbb H=\{v:\Im v>0\}$ with inverse the square root with argument in $(0,\pi/2)$. The map $w\mapsto iT(w)$ sends $\mathbb D$ biholomorphically onto $\mathbb H$. Hence the chart $f:\mathbb D\to S$ and its inverse are

$$
f(w)=\frac{\sqrt{iT(w)}-1}{\sqrt{iT(w)}+1},\qquad
f^{-1}(z)=\frac{T(z)^2-i}{T(z)^2+i}.
$$

For $\xi=e^{it}$ with $0<t<2\pi$, $iT(\xi)=-\cot(t/2)$. For $\pi<t<2\pi$ this runs over the positive real axis. The limiting square root is positive real, so $F(\xi)$ runs along $(-1,1)$. For $0<t<\pi$, $iT(\xi)$ runs over the negative real axis. The limiting root is positive imaginary, so $F(\xi)$ runs along the open upper semicircle. The extension sends $-1$ to $-1$ (the root tends to zero) and $1$ to $1$ (its modulus tends to infinity). In particular the lower semicircle is exactly the inverse image of the open diameter.

Choose $z_0=f(-i/2)$. Since $iT(-i/2)=(4+3i)/5$ and its stated square root is $(3+i)/\sqrt{10}$, this point is $(3+i-\sqrt{10})/(3+i+\sqrt{10})$. The lower semicircle and pole $-i/2$ are obtained by rotating the right semicircle and $1/2$ by $-i$. Consequently

$$
\omega^{S}_{z_0}([-1,1])=\frac{2}{\pi}\arctan 3,\qquad
\omega^{S}_{z_0}(\text{upper semicircle})=1-\frac{2}{\pi}\arctan 3.
$$

The common endpoints have mass zero. At the pole $f(0)=i\tan(\pi/8)$ both parts have mass $1/2$, while their Euclidean lengths are $2$ and $\pi$.

## Angular measure, arclength, and scope

On an arbitrary Jordan curve the reference measure in the construction is $\phi_{\#}m$. A Jordan curve may have infinite length. A homeomorphic parametrization alone supplies neither a regular arclength parametrization nor a boundary derivative for changing variables in the Poisson integral.

For a conditional arclength formula, assume that $f$ extends $C^1$ to the closed disk with nonvanishing boundary derivative. Then $\gamma(t)=F(e^{it})$ is an injective regular parametrization modulo $2\pi$, and $d\sigma(\gamma(t))=|\gamma'(t)|\,dt=|f'(e^{it})|\,dt$ for arclength $\sigma$ on $J$. Substituting into the defining integral for each Borel set gives the density

$$
\frac{d\omega_z}{d\sigma}(\phi(\xi))
=\frac{P_{f^{-1}(z)}(\xi)}{2\pi |f'(\xi)|},\qquad \xi\in\mathbb T.
$$

This derivation uses the regular extension hypothesis. The pushforward definition already works with the homeomorphism alone.

A regular real-analytic open boundary arc supplies that regularity locally. The proof uses two reflected charts and gives the arclength formula for every Borel subset of the arc. [Analytic boundary arcs and arclength density](ANALYTIC_BOUNDARY_ARCS_AND_HARMONIC_MEASURE_DENSITY_TEXTBOOK_EN.md)

**Source-reading scope.** The pinned formal disk development has kernel and harmonic representation declarations. The external A2 archive also constructs a continuous closed-ball extension with all contained subdisk means. Its direct consumers use those disk means or a punctured-disk comparison. In P13 the two specified Abel sums use summable majorants for holomorphy and an identity from the germ at $2$. The near-one estimate uses Cauchy on its specified interior circle. The Jordan-domain Dirichlet problem, harmonic measure, and the examples here are classical analysis. Their proofs carry no new arithmetic, zero-count, or RH claim. [P13 local limit](04-auxiliary-prime-pairs-and-host-fields.md#p13-derivative-limit) · [Source map and bibliography](../sources/SOURCES.md#ch04-jordan-harmonic-sources)
