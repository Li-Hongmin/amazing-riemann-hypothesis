# Planar Green identities and logarithmic mass

*Living draft. Companion to [Arithmetic Poincaré–Lelong](18-arithmetic-poincare-lelong.md).*

## Motivation

The arithmetic Poincaré–Lelong formula needs a one-variable calculation.
A log norm near a zero includes a multiple of $\log|z|$. Its ordinary
Laplacian vanishes off the origin, yet moving the Laplacian from a
compactly supported test function onto this logarithm produces a point
mass. The radial derivative is $1/r$, and the length of the circle is
$2\pi r$. The product suggests a mass of $2\pi$. To obtain it we need
absolute integrability near the pole and control of both boundary terms.

## First example: an exact radial test

Put $F(t)=(1-t)_+^3$, where $s_+=\max(s,0)$, and take
$u(z)=F(|z|^2)$. The value and the first two derivatives of the cubic
match the zero branch at $t=1$. Thus $F$ is $C^2$ on $\mathbb R$ and $u$
is real $C^2$ on the plane, with support the closed unit disk. Near the
origin it is a polynomial in the real coordinates.

For $t=|z|^2$, the chain rule gives
$\Delta u=4(F'(t)+tF''(t))=-12+48|z|^2-36|z|^4$ inside the unit
disk. The Laplacian vanishes outside and on the boundary. The weighted
integrand is absolutely integrable since $\int_0^1 r|\log r|\,dr=1/4$.
For $k>-1$, an antiderivative of $r^k\log r$ is
$r^{k+1}(\log r/(k+1)-1/(k+1)^2)$, with limit zero at the origin.
The left side is therefore
$$
\begin{aligned}
\int_{\mathbb C}\log|z|\,\Delta u(z)\,dA
 &= 2\pi\int_0^1(-12r+48r^3-36r^5)\log r\,dr\\
 &=2\pi\left(\frac{12}{4}-\frac{48}{16}+\frac{36}{36}\right)=2\pi .
\end{aligned}
$$
The right side is $2\pi u(0)=2\pi F(0)=2\pi$. Multiplying the
Laplacian by $1/(2\pi)$ gives $1$ on each side.

## Definitions and conventions

Identify $\mathbb C$ with the oriented real plane, use area
$dA=dx\,dy$, and set $\Delta=\partial_x^2+\partial_y^2$.
The support is the closure of the nonzero set. A test in this chapter
is a real-valued function $u\in C_c^2(\mathbb C)$, twice continuously
differentiable in the real variables with compact support.
Write $L_a(z)=\log|z-a|$ for $z\ne a$. We set $L_a(a)=0$ as in
Lean's total real logarithm. Its value there has no effect on Lebesgue
integrals. The Dirac mass acts by $\langle\delta_a,u\rangle=u(a)$.
Once $L_a$ is locally integrable, the definition of distributional
derivatives gives $\langle\Delta L_a,u\rangle=\int L_a\,\Delta u\,dA$
for smooth compactly supported $u$. The theorem below also evaluates
the integral on $C_c^2$ tests.

The archive's scalar density is
$\operatorname{ddcDens}u=\Delta u/(2\pi)$. It is the coefficient of
$dd^cu=(i/\pi)\partial\bar\partial u$ relative to $dA$, with
$d^c=(i/(2\pi))(\bar\partial-\partial)$. Indeed,
$u_{z\bar z}=\Delta u/4$ and $i\,dz\wedge d\bar z=2\,dx\wedge dy$.
[A2, GreenSt.lean:11–12](../sources/SOURCES.md#ch18-planar-green-sources)

## Lemma 1. Absolute integrability at the pole

For every $a\in\mathbb C$, $L_a$ is locally absolutely integrable.
For $0<\epsilon\le1$, its absolute integral on the disk of radius
$\epsilon$ about $a$ is
$$
2\pi\int_0^\epsilon -r\log r\,dr
=2\pi\left(\frac{\epsilon^2}{4}-\frac{\epsilon^2}{2}\log\epsilon\right).
$$
In particular, $L_a\,\Delta u\in L^1(dA)$ for every $u\in C_c^2(\mathbb C)$.

**Proof.** Integrate first over a punctured disk in polar coordinates
about $a$ and use monotone convergence for the absolute integral.
The antiderivative is $-r^2\log r/2+r^2/4$, with limit zero at $0$.
Away from $a$ the logarithm is continuous and bounded on compact sets.
The Laplacian of $u$ is bounded and supported in $\operatorname{supp}u$,
since $u$ vanishes on a neighborhood of every point outside its support.
Multiplying by $\Delta u$ gives absolute integrability, and the display
bounds the error from omitting the small disk.

**The direct Cartesian estimate in A2.** Write $z=x+iy$ and
$r=|z|$. For $r\ge1$, $|\log r|=\log r\le r-1\le |x|+|y|$.
For $0<r<1$, choose a nonzero coordinate $s$ of $z$. Since
$0<|s|\le r<1$, we have $-\log r\le -\log|s|$. At $0$ the
chosen representative has value zero. Together these cases give
$$
|\log|z||\le |\log|x||+|\log|y||+|x|+|y|,
$$
using the zero convention for the coordinate logarithms.
Each coordinate logarithm is locally integrable by
$\int_0^1-\log t\,dt=1$, evenness and continuity away from zero.
Over a bounded rectangle, integrating each one-variable term in the
other variable gives a finite factor. Lebesgue area on $\mathbb C$
agrees with product Lebesgue measure in $(x,y)$. This is the route
of `norm_log_norm_le` and `logNormLocIntC_thm`. The separate ball
estimate used directly by `green_at` reduces the norm integral to
one dimension with weight $r$, where $r\log r$ extends continuously
by zero. [Lean, read] [A2, LogInt.lean:43–141 and GreenPolar.lean:233–274](../sources/SOURCES.md#ch18-planar-green-sources)

## Theorem 2. Green's identity on the plane

For every $a\in\mathbb C$ and every real $u\in C_c^2(\mathbb C)$,
the two integrands below belong to $L^1(dA)$ and
$$
\int_{\mathbb C} L_a(z)\,\Delta u(z)\,dA=2\pi u(a),
\qquad
\int_{\mathbb C} L_a(z)\,\operatorname{ddcDens}u(z)\,dA=u(a).
$$
In distribution notation, $\Delta L_a=2\pi\delta_a$ and
$dd^c L_a=\delta_a$, where the planar current of degree two acts
on scalar tests.

**Proof by cutting out a circle.** Choose $R>0$ so that the support
lies strictly inside $|z-a|<R$. Both $u$ and its first derivatives
vanish in a neighborhood of the outer circle. On the closed annulus
$\epsilon\le |z-a|\le R$, $L_a$ is smooth and harmonic, since
$(\log r)''+(\log r)'/r=0$. The divergence of $L_a\nabla u-u\nabla L_a$
is $L_a\Delta u-u\Delta L_a$ there. Integrate over the annulus and
apply the divergence theorem. The outer circle contributes zero.
On the inner circle the outward normal for the annulus is
$-\partial_r$, so $\partial_n L_a=-1/\epsilon$ and
$ds=\epsilon\,d\theta$. With $e_\theta=e^{i\theta}$ the result is
$$
\int_{\epsilon<|z-a|<R} L_a\,\Delta u\,dA
=-\epsilon\log\epsilon\int_{-\pi}^{\pi}\partial_r u(a+\epsilon e_\theta)\,d\theta
 +\int_{-\pi}^{\pi}u(a+\epsilon e_\theta)\,d\theta .
$$
Here $\partial_r$ differentiates along the ray pointing away from $a$.
If $M$ bounds $|\nabla u|$ on the closed disk, the absolute value of the
first boundary term is at most $2\pi M|\epsilon\log\epsilon|$, which
tends to zero. The second term differs from $2\pi u(a)$ by at most
$2\pi M\epsilon$, by integrating the first derivative along each radial
segment. By Lemma 1 the missing inner disk contributes a quantity
tending to zero, and the exterior of the outer circle contributes
zero. This proves the first formula. Multiplication by $1/(2\pi)$
preserves absolute integrability and gives the second.

**The polar proof in the archive.** For $U(r,\theta)=u(a+r e_\theta)$,
the chain rule along the radial and angular directions gives
$$
r\log r\,\Delta u(a+r e_\theta)
 =\log r\,\partial_r(rU_r)
   +\frac{\log r}{r}U_{\theta\theta},\qquad r>0 .
$$
Indeed, for the real Hessian $H$ of $u$ at $a+r e_\theta$,
$U_{rr}=H(e_\theta,e_\theta)$ and
$U_{\theta\theta}=r^2H(ie_\theta,ie_\theta)-rU_r$.
The $U_r$ terms cancel in the displayed decomposition, and the two
Hessian entries add to the Laplacian by orthonormality.
This is `decomp`, with terms `Arad` and `AngularPart`.

Both terms are absolutely integrable in $(r,\theta)$ on
$(0,\infty)\times(-\pi,\pi)$. After substituting the chain rule,
each is $\log r$ times a continuous bounded factor on
$[0,R]\times[-\pi,\pi]$, and both vanish beyond $R$.
Since $\int_0^R|\log r|\,dr<\infty$, Fubini allows us to integrate
the two terms in different orders. At every positive $r$, integrating
$U_{\theta\theta}$ over $(-\pi,\pi)$ gives zero by the equality of
$U_\theta$ at the endpoints. For the radial term, integration by parts
in one variable takes the form
$$
\log r\,\partial_r(rU_r)=\partial_r(r\log r\,U_r-U).
$$
The primitive vanishes at the outer radius and extends continuously
to $r=0$ with value $-u(a)$. These are the two inner boundary limits
above, before angular integration. Applying the fundamental theorem
on $[\epsilon,R]$ and then taking $\epsilon$ to zero gives $u(a)$
for every angle. The angular integral of this constant is
$2\pi u(a)$. Lean uses $R+1$ as the outer endpoint in `integral_Arad`:
`green_at` assumes $u=0$ when $|z-a|\ge R$, and the strict margin
at $R+1$ gives a neighborhood of zero values. [Lean, read]
[A2, GreenPolar.lean:105–220,252–309](../sources/SOURCES.md#ch18-planar-green-sources)

## Theorem 3. Parameters and a common support radius

Let $E$ be a finite-dimensional real normed vector space and let
$u:\mathbb C\times E\to\mathbb R$ be real $C^2$ with compact support.
For every fixed $p\in E$, write $u_p(w)=u(w,p)$ and use $\Delta_w$
for the real Laplacian in the two $w$ coordinates. Then
$L_0\,\Delta_w u_p$ and $L_0\,\Delta_w u_p/(2\pi)$ are absolutely
integrable in $w$, and
$$
\int_{\mathbb C}\log|w|\,\Delta_w u_p(w)\,dA(w)=2\pi u(0,p),
\qquad
\int_{\mathbb C}\log|w|\,\frac{\Delta_w u_p(w)}{2\pi}\,dA(w)=u(0,p).
$$

**Proof.** The affine inclusion $w\mapsto(w,p)$ is smooth, so $u_p$
is real $C^2$. For the maximum product norm, compactness of the
joint support puts it inside $\|(w,p)\|\le R_0$ for some $R_0>0$.
As $|w|\le\|(w,p)\|$, every slice vanishes outside $|w|\le R_0$.
Its support is closed inside that disk and hence compact. In
particular $R_0+1$ is a legal radius for `green_at` on every slice,
including an identically zero slice. Theorem 2 gives both assertions.
The first is the exact fibre statement in A2. The second is its
scalar rescaling. The theorem is pointwise in $p$ and requires no
measure on $E$. [Lean, read]
[A2, GreenSt.lean:37–41 and LeviOneEqLaplacianThm.lean:67–77](../sources/SOURCES.md#ch18-planar-green-sources)

## Second example: a translated disk and a parameter cutoff

Take $a=1+2i$, put $\xi=(z-a)/2$, and use the same $F$ as in the
first example. Define $v_a(z)=(3+\operatorname{Re}\xi)F(|\xi|^2)$.
It is real $C^2$ and is supported in the closed radius-two disk
about $a$. In the variables $\xi=x+iy$, $t=x^2+y^2$, the product rule
gives $\Delta_\xi(xF(t))=x\Delta_\xi F(t)+4xF'(t)$. Put
$$
P(t)=-12+48t-36t^2,\qquad Q(t)=-24+72t-48t^2 .
$$
In $|\xi|<1$ we obtain $\Delta_z v_a=(3P(t)+xQ(t))/4$,
and outside the disk the Laplacian is zero. Area changes by a factor
of $4$, while $\log|z-a|=\log 2+\log|\xi|$. All terms are absolutely
integrable by the disk estimate. The $xQ(t)$ term integrates to zero
by reflection in $x$, which preserves the disk and logarithmic weight.
For the radial part,
$$
\begin{aligned}
\int_0^1 rP(r^2)\,dr &= -6+12-6=0,\\
\int_0^1 rP(r^2)\log r\,dr &= 3-3+1=1,\\
\int_{\mathbb C}\log|z-a|\,\Delta_z v_a(z)\,dA(z)
 &=6\pi\bigl((\log 2)\cdot 0+1\bigr)=6\pi .
\end{aligned}
$$
The point evaluation gives $2\pi v_a(a)=6\pi$, and the normalized
integral gives $3$. An origin-centered support bound is $|a|+2$.
The formula in `greenPoint_main` turns that bound into $2|a|+3$.
The radius $3$ already works when centered at $a$.

For a parameter example take $E=\mathbb R$ and
$u(w,p)=F(p^2)v_0(w)$, where $v_0$ uses center $0$ in the preceding
formula. This is jointly real $C^2$ and supported in
$|w|\le2$, $|p|\le1$, with common legal radius $3$ in $w$.
For fixed $p$ the factor $F(p^2)$ is constant under $\Delta_w$.
Using $w=2\xi$ and the same reflection, we obtain
$$
\begin{aligned}
\int_{\mathbb C}\log|w|\,\Delta_w u(w,p)\,dA(w)
 &=6\pi F(p^2)\int_0^1 rP(r^2)(\log 2+\log r)\,dr
 =6\pi F(p^2),\\
2\pi u(0,p)&=2\pi F(p^2)\cdot 3=6\pi F(p^2).
\end{aligned}
$$
At $p=1/2$ the two values are $81\pi/32$, with normalized values
$81/64$. At $p=1$ and at $p=2$ both sides vanish. The test varies
with $p$ even though its legal support radius is fixed.

## Notes on normalization and source scope

**Check the logarithm and the operator together.** Since
$\log(|z-a|^2)=2L_a$ away from the pole, its Laplacian has mass
$4\pi$. More generally, the operator $c\,i\partial\bar\partial$
has density $(c/2)\Delta u$ on a smooth test. Applied to $L_a$
and $2L_a$ its masses are $c\pi$ and $2c\pi$, respectively.

| Operator | Mass for $\log\lvert z-a\rvert$ | Mass for $\log(\lvert z-a\rvert^2)$ |
| --- | ---: | ---: |
| $(i/\pi)\partial\bar\partial$ | $1$ | $2$ |
| $(i/(2\pi))\partial\bar\partial$ | $1/2$ | $1$ |
| $i\partial\bar\partial$ | $\pi$ | $2\pi$ |

The unit radial test detects a factor-of-two error even when both
conventions are written $dd^c$. Demailly's Lelong–Poincaré equation
uses $(i/\pi)\partial\bar\partial$ with the ordinary log modulus.
[Paper] [Demailly, Ch. III §2.C, (2.15), pp. 143–144](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/agbook.pdf)

**From the production body to the wrappers.** `greenOrigin_main`
uses the compact-support bound and radius $R_0+1$ with $a=0$.
`greenDdcOrigin_main` multiplies the integrand and its integral
by $1/(2\pi)$. `greenPoint_main` uses $|a|+R_0+1$, since
$|z-a|\le |z|+|a|$. `greenParamFiber_main` uses the affine
inclusion and product-norm bound from Theorem 3. Each wrapper
retains the absolute integrability assertion. [Lean, read]
[A2, LeviOneEqLaplacianThm.lean:12–18,39–77,190–196](../sources/SOURCES.md#ch18-planar-green-sources)

**Downstream use.** The [arithmetic companion](18-arithmetic-poincare-lelong.md#remarks-on-producers-and-consumers)
already reads the role of `greenCoord_thm` in the coordinate formula.
Further parameter integration in `greenParam_thm`, the `mixedDisc`
and cofactor reduction, compatible-atlas integrability and partition
inputs retain their inherited source status. The divisor chapter
retains `DivPushPointStatement` as a separate almost-everywhere comparison
of weighted densities. The scope of [Lean, read] here is local source
reading of the named bodies. Kernel replay and reachability from `Main`
remain outside this record. [Declaration map](../sources/SOURCES.md#ch18-planar-green-sources)
