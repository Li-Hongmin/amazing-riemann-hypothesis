# Morera’s theorem, local primitives, and countable exceptions

The removable-point argument in [§1.2.2.2](01-statement-and-fidelity.md#1222-removing-the-gamma-factor-at-zero-and-at-one) uses a test for holomorphy phrased in terms of integrals. After filling in the missing value of $(z-c)f(z)$, the argument has continuity and zero integrals around triangles. We will use these data to construct a local primitive. The countable-exception theorem used by Mathlib starts with differentiability off an exceptional set and produces a Cauchy series.

## Two calculations on the same triangle

Take the positively oriented triangle $0\to 1\to i\to 0$. On an edge $z=\gamma(t)$, $0\le t\le1$, integrate $f(\gamma(t))\gamma'(t)$ with respect to $t$.

**Conjugation.** For $f(z)=\overline z$, the three affine parametrizations are $t$, $1+(i-1)t$ and $i(1-t)$. The respective edge integrals are
$$
\begin{aligned}
\int_0^1 t\,dt&=\tfrac12,\\
\int_0^1 [1+(-1-i)t](i-1)\,dt
 &=\int_0^1(i-1+2t)\,dt=i,\\
\int_0^1[-i(1-t)](-i)\,dt&=-\tfrac12.
\end{aligned}
$$
The loop integral is $i$. The function is continuous, but its difference quotient $\overline h/h$ takes the values $1$ and $-1$ on real and purely imaginary increments.

**A polynomial plus an exponential.** Take $f(z)=z^2+e^z$. For $\gamma(t)=u+(v-u)t$, the real derivatives of $\gamma(t)^3/3$ and $e^{\gamma(t)}$ are $\gamma(t)^2(v-u)$ and $e^{\gamma(t)}(v-u)$. Integrating these derivatives on each edge gives
$$
\begin{array}{c|cc}
\text{edge}&\int z^2\,dz&\int e^z\,dz\\ \hline
0\to1 &1/3 & e-1\\
1\to i &(-i-1)/3 & e^i-e\\
i\to0 &i/3 & 1-e^i
\end{array}
$$
Both columns sum to zero. Taking $u=0$ and $v=z$ in the same computation gives the segment primitive $F(z)=z^3/3+e^z-1$. Complex differentiation gives $F'(z)=z^2+e^z$ and $F(0)=0$.

## Segment integrals and the triangle criterion

**[Expository]**

For a segment $[u,v]$ contained in an open set $U\subset\mathbb C$, write
$$
J(u,v)=(v-u)\int_0^1 f(u+t(v-u))\,dt.
$$
Orientation reversal gives $J(v,u)=-J(u,v)$ by $t\mapsto 1-t$, and $J(u,u)=0$. For a triangle, the boundary integral is the sum of $J$ over its three oriented edges. A triangle contained in $U$ means that its **closed convex hull** is contained in $U$. A primitive of $f$ on an open set is a complex differentiable function $F$ with $F'=f$ there.

**Lemma (the short-segment identity).** If $f$ is continuous on an open disk $D$ and its boundary integrals vanish for all nondegenerate triangles contained in $D$, then for any $a,z,w\in D$,
$$
J(a,w)-J(a,z)=J(z,w).
$$

**Proof.** Convexity puts the triangle with vertices $a,z,w$ in $D$. If it is nondegenerate, sum the three oriented edges and reverse the last one. Either orientation gives zero. If two vertices coincide, the identity follows from reversal and the zero-length integral. If the vertices are distinct and collinear, parametrize their line by $u+tv$ with real $t$ and nonzero $v$. Each directed integral between parameters $t_1,t_2$ is $v\int_{t_1}^{t_2} f(u+tv)\,dt$. The signed interval sums cancel by additivity, independently of the order of the vertices. $\square$

**Theorem (Morera, triangle form).** Let $U$ be open and $f:U\to\mathbb C$ continuous. If $\int_{\partial T}f(\zeta)\,d\zeta=0$ for every closed triangle $T\subset U$, then $f$ is holomorphic on $U$. On every open disk $D\subset U$ with center $a$, the integral along the segment from $a$ gives a primitive with value zero at $a$. [Paper] [Bruce K. Driver, *Math 120A Complex Variables Notes*, revised 3 December 2003, Theorem 19.1, p. 53](https://mathweb.ucsd.edu/~bdriver/120A-F03/Lecture%20Notes/Fall03-Lecture-Notes.pdf#page=53)

**Proof.** Fix $a\in U$ and choose a disk about it contained in $U$. Define $F(z)=J(a,z)$ on that disk. The lemma gives $F(z+h)-F(z)=J(z,z+h)$ whenever both points are in the disk. For a nonzero complex increment,
$$
\frac{F(z+h)-F(z)}{h}-f(z)=\int_0^1[f(z+th)-f(z)]\,dt.
$$
For each $\varepsilon>0$, continuity at $z$ makes the integrand have modulus at most $\varepsilon$ for all $t$ once $|h|$ is sufficiently small, since $|th|\le |h|$. Thus the full complex difference quotient tends to $f(z)$. We obtain $F'(z)=f(z)$ at every point of the disk.

To pass from $F$ to $f$, use the ordinary Cauchy formula for the already holomorphic $F$. At any $p$ of the disk choose $\rho>0$ with the closed disk of radius $\rho$ about $p$ still inside it. Put $A=\zeta-p$ on its boundary. The series $(A-h)^{-1}=\sum_{n\ge0}h^n/A^{n+1}$ converges uniformly in $\zeta$ for $|h|\le r<\rho$, by comparison with $\rho^{-1}\sum_{n\ge0}(r/\rho)^n$. Integrating it in the Cauchy formula expresses $F(p+h)$ as a power series with coefficients
$$
b_n=\frac{1}{2\pi i}\oint_{|\zeta-p|=\rho}
                       \frac{F(\zeta)}{(\zeta-p)^{n+1}}\,d\zeta,
\qquad |b_n|\le \max_{|\zeta-p|=\rho}|F(\zeta)|\,\rho^{-n}.
$$
The coefficient bound gives locally uniform convergence of the differentiated series, since $\sum_{n\ge1} n(r/\rho)^{n-1}$ converges for $r<\rho$. By termwise differentiation of power series, $F'(p+h)=\sum_{n\ge1}nb_nh^{n-1}$ is holomorphic. Hence $f=F'$ is holomorphic on the disk and therefore on $U$ by locality. [Chapter 3, Cauchy coefficients and the uniform remainder](03-landau-window-criterion.md#from-complex-differentiability-to-a-power-series)

For any piecewise $C^1$ path in the disk from $u$ to $v$, the chain rule and the real fundamental theorem on each piece give the integral $F(v)-F(u)$. In particular every such path from $a$ to $z$ gives the same $F(z)$. $\square$

## Where the hypotheses enter

**Continuity detects the assigned point value.** On $\mathbb C$ let $g(0)=1$ and $g(z)=0$ for $z\ne0$. On a nonconstant affine edge the parameter integrand is zero except possibly at one parameter, so its Riemann integral is zero. A constant edge has velocity zero and integral zero. Thus all triangle integrals exist and vanish, including when a vertex equals $0$ or an edge passes through $0$. Yet $g$ is discontinuous at $0$, and along any nonzero segment starting at $0$ its average is zero while $g(0)=1$. The contour condition alone cannot enforce the assigned value.

**The disk is local.** For $f(z)=1/z$ on $\mathbb C\setminus\{0\}$, ordinary Cauchy–Goursat gives zero on triangles whose closed hull avoids zero. On the unit circle $z=e^{it}$ gives $\oint dz/z=2\pi i$. Thus the local primitives can coexist with a nonzero period on a larger domain.

## What the pinned Mathlib proves

**Rectangles give a primitive. [Lean, read]** Mathlib’s <code>Complex.IsConservativeOn</code> imposes vanishing on every contained axis-parallel rectangle. <code>Complex.IsConservativeOn.isExactOn_ball</code> takes this condition and continuity on a disk. It uses <code>wedgeIntegral</code>, integrating from the center first horizontally and then vertically. The increment is the short wedge integral because a contained rectangle accounts for the path difference. The horizontal error uses real endpoint differentiation and the vertical error uses continuity at the base point uniformly along the shrinking edge. <code>Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn</code> gives the rectangle characterization on an open set. Its forward direction localizes to balls and uses <code>IsExactOn.differentiableOn</code>, which differentiates the analytic primitive. Splitting a contained rectangle along a diagonal gives the rectangle hypothesis from the triangle hypothesis by cancellation. The segment proof above uses a single triangle for each increment. [Mathlib, HasPrimitives.lean:92–287](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/HasPrimitives.lean#L92-L287) · [Chapter 3, the normalized logarithm](03-landau-window-criterion.md#a-normalized-holomorphic-logarithm-on-a-zero-free-disk)

**A countable exceptional set gives a Cauchy series. [Lean, read]** For $R>0$, <code>Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable</code> assumes continuity on the closed disk $\overline{D(c,R)}$ and complex differentiability in $D(c,R)\setminus S$ for a countable set $S$. It gives a power series centered at $c$ representing $f$ throughout $D(c,R)$, with the normalized Cauchy coefficients of the boundary values. The statement also allows values in a complete complex normed space. From the differentiability input, the proof supplies the contour identities, including evaluations at points of $S$. [Mathlib, CauchyIntegral.lean:586–602](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/CauchyIntegral.lean#L586-L602)

The rectangle Cauchy–Goursat theorem with countable exceptions uses real divergence with a summable error budget at the exceptional points. Complex linearity cancels the real derivative terms. On a logarithmic rectangle the map $u\mapsto c+e^u$ pulls back the weighted circular integral. A countable set has countable preimage under this map because the exponential fibers are countable. The horizontal integrals cancel by periodicity, giving invariance between the inner and outer circles. Shrinking the inner circle and using continuity at $c$ gives the centered formula. Applied to $(z-c)f(z)$, it gives the zero circle integral.

At an interior point $w\notin S$, the filled difference quotient $(f(z)-f(w))/(z-w)$ is continuous across $w$. It is differentiable outside $S\cup\{w\}$ in the disk and has zero circle integral by the preceding step. Evaluating the inverse kernel gives $2\pi i$ and yields the Cauchy formula at $w$. The normalized Cauchy integral is already continuous throughout the open disk by the geometric series for its kernel. Every small horizontal interval through an interior point meets the complement of $S$. Continuity of both sides extends the identity to every interior point, and the same power series represents $f$ there. Countability thus enters both in obtaining the integral identities and in extending the pointwise formula. [Chapter 3, weighted circle integrals](03-landau-window-criterion.md#weighted-circle-integrals-and-the-rectangle-theorem) · [Chapter 3, rectangular divergence](03-landau-window-criterion.md#rectangular-divergence-with-countable-exceptions) · [Mathlib, CircleIntegral.lean:616–746](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Integral/CircleIntegral.lean#L616-L746)

**The original consumers. [Lean, read]** In §1.2.2.2, <code>Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt</code> chooses a positive-radius closed disk inside the punctured-neighborhood data, uses continuity at the center and differentiability elsewhere, and passes $S=\{c\}$ to the power-series theorem. The little-$o$ update uses this via the continuous-center and divided-difference lemmas already established in that section. Those lemmas supply the earlier Hurwitz/Gamma and Laurent calculations. The outer A2 archive also calls the continuous-center lemma explicitly in <code>continuation_ne_zero_of_sq_eq_one</code> for a zeta product with its value filled in at $1$. A separate A2 call, <code>Formalism.ZF.zflb_exists_log</code>, takes an already holomorphic logarithmic derivative and uses <code>DifferentiableOn.isExactOn_ball</code>, the rectangle primitive wrapper. [Mathlib, RemovableSingularity.lean:34–86](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/RemovableSingularity.lean#L34-L86) · [Declaration and attribution notes](../sources/SOURCES.md#chapter-1-morera-and-the-countable-exception-cauchy-supply)
