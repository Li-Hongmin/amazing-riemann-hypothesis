# The truncated explicit formula and the prime number theorem with classical error term

> **[Expository]** Classical companion to Chapter 4. This page proves, from statements already established elsewhere in the book, the truncated explicit formula $\psi(x)=x-\sum_{\lvert\gamma\rvert\le T}x^\rho/\rho+O\bigl(x\log^2(xT)/T\bigr)$, the prime number theorem with de la Vallée Poussin's error term $x\exp(-c\sqrt{\log x})$, and the equivalence of the Riemann hypothesis with $\psi(x)=x+O(x^{1/2+\varepsilon})$. The archive does not prove the sharp truncated formula; it reaches primes through a Riesz-smoothed explicit formula and a differencing step, whose statements and local lemmas are compared with this page in the last section [Lean, read].

## Motivation

The von Mangoldt function is $\Lambda(n)=\log p$ if $n=p^k$ for a prime $p$ and an integer $k\ge1$, and $\Lambda(n)=0$ otherwise; $\psi(x)=\sum_{n\le x}\Lambda(n)$. The prime number theorem is $\psi(x)\sim x$. Riemann's insight, made rigorous by von Mangoldt in 1895, is that the error $\psi(x)-x$ is a superposition of oscillations, one for each nontrivial zero $\rho=\beta+i\gamma$ of $\zeta$:

$$
\psi(x)\;\approx\;x-\sum_{\rho}\frac{x^\rho}{\rho}-\log 2\pi .
$$

A zero contributes a wave of amplitude $x^{\beta}/\lvert\rho\rvert$. So the size of $\psi(x)-x$ is governed by how far to the right the zeros reach. If all $\beta$ equal $1/2$, the error is about $\sqrt x$ times a logarithmic factor. If zeros come close to the line $\beta=1$, the error is nearly as large as $x$.

The full sum over zeros converges only conditionally, so every application uses a version truncated at height $T$ with an explicit remainder. That truncated formula is the bridge between zero-free regions and prime counting. This page builds it in four steps:

1. A truncated Perron formula expresses $\psi(x)$ as a contour integral of $-\zeta'/\zeta(s)\,x^s/s$ over a vertical segment of height $T$, with error $O(x\log^2x/T+\log x)$ (Theorem A).
2. A local zero count and a partial-fraction formula for $\zeta'/\zeta$ (Lemma 3) control the integrand near any height.
3. Moving the segment to $\operatorname{Re}s=-1$ picks up the residues $x$, $-x^\rho/\rho$ and $-\zeta'(0)/\zeta(0)$ (Theorem B).
4. Feeding in the zero-free region of the [companion page](04-zero-free-region.md#theorem-and-proof) gives $\psi(x)=x+O(x e^{-c\sqrt{\log x}})$ (Theorem C). Feeding in the Riemann hypothesis gives $O(\sqrt x\log^2x)$, and conversely a bound $O(x^{\theta})$ forbids zeros with $\beta>\theta$ (Theorem D).

The main chapter works with the archive's smoothed kernel $y^s/(s(s-1))$ and with Dirichlet characters ([§4.10.6](04-auxiliary-prime-pairs-and-host-fields.md#4106-the-differenced-explicit-formula-differenced_explicit_formula), [§4.10.11](04-auxiliary-prime-pairs-and-host-fields.md#p13-finite-height-explicit-formula)). The sharp kernel $x^s/s$ used here decays only like $1/\lvert s\rvert$. That costs a factor in the error, but it produces $\psi(x)$ directly and keeps the zero terms in the classical form $x^\rho/\rho$.

## Examples

### Example 1. The Perron kernel at $y=2$, $y=1/2$ and $y=1$

For $y>0$, $c>0$ and $T>0$ put

$$
I(y,T)=\frac1{2\pi i}\int_{c-iT}^{c+iT}\frac{y^s}{s}\,ds,\qquad
\delta(y)=\begin{cases}0,&0<y<1,\\ 1/2,&y=1,\\ 1,&y>1.\end{cases}
$$

At $y=1$ the integral is elementary. With $s=c+it$,

$$
I(1,T)=\frac1{2\pi}\int_{-T}^{T}\frac{dt}{c+it}=\frac1{\pi}\int_0^T\frac{c\,dt}{c^2+t^2}=\frac12-\frac1\pi\arctan\frac cT .
$$

For $c=2$ this is $0.43716704$ at $T=10$ and $0.49363465$ at $T=100$. A Simpson quadrature with $2\cdot10^5$ steps reproduces both values to eight digits and gives the other two cases [Checked]:

| $y$ | $T$ | $I(y,T)$ | $\lvert I-\delta(y)\rvert$ | bound of Lemma 1 |
| --- | --- | --- | --- | --- |
| $2$ | $10$ | $0.86309818$ | $1.369\cdot10^{-1}$ | $1.837\cdot10^{-1}$ |
| $2$ | $100$ | $0.98202064$ | $1.798\cdot10^{-2}$ | $1.837\cdot10^{-2}$ |
| $1/2$ | $10$ | $0.01016321$ | $1.016\cdot10^{-2}$ | $1.148\cdot10^{-2}$ |
| $1/2$ | $100$ | $0.00113151$ | $1.132\cdot10^{-3}$ | $1.148\cdot10^{-3}$ |
| $1$ | $10$ | $0.43716704$ | $6.283\cdot10^{-2}$ | $6.366\cdot10^{-2}$ |
| $1$ | $100$ | $0.49363465$ | $6.365\cdot10^{-3}$ | $6.366\cdot10^{-3}$ |

The error decays like $1/T$, and the bound $y^c/(\pi T\lvert\log y\rvert)$ of Lemma 1 is nearly attained at $T=100$. The slow decay is the price of the sharp cutoff: $\delta$ jumps at $y=1$, so its transform $1/s$ cannot decay faster than $1/\lvert s\rvert$.

### Example 2. $\psi(10^6)$ against truncated zero sums

A sieve to $10^8$ and exact summation (`math.fsum`) give

$$
\psi(10^6)=999586.597496,\qquad \psi(10^6)-10^6=-413.402504 .
$$

The number $10^6=2^65^6$ is not a prime power, so $\psi=\psi_0$ there. Take the zero ordinates $0<\gamma\le T$ from Odlyzko's table of the first $10^5$ zeros, all known to lie on $\beta=1/2$ [Platt and Trudgian](#sources-and-reading-boundary), and compute

$$
E(x,T)=x-2\operatorname{Re}\sum_{0<\gamma\le T}\frac{x^{\rho}}{\rho}-\log2\pi-\tfrac12\log(1-x^{-2}).
$$

The last term is the contribution of the trivial zeros. It is $5\cdot10^{-13}$ here and is irrelevant numerically. The table records $-\sum_{\lvert\gamma\rvert\le T}x^\rho/\rho$ and the residual $\psi_0(x)-E(x,T)$ [Checked].

| $T$ | zeros with $0<\gamma\le T$ | $-\sum_{\lvert\gamma\rvert\le T}x^\rho/\rho$ | $\psi_0(x)-E(x,T)$ | $x\log^2x/T$ |
| --- | --- | --- | --- | --- |
| $100$ | $29$ | $-283.251910$ | $-128.312717$ | $1.9\cdot10^{6}$ |
| $1000$ | $649$ | $-344.346338$ | $-67.218289$ | $1.9\cdot10^{5}$ |
| $10^4$ | $10142$ | $-418.955173$ | $7.390545$ | $1.9\cdot10^{4}$ |
| $74920$ | $99998$ | $-408.343799$ | $-3.220829$ | $2.5\cdot10^{3}$ |

The first $29$ zeros already produce two thirds of the deviation $-413.4$. The residual shrinks with $T$, though not monotonically, and stays far below the guaranteed $x\log^2x/T$.

### Example 3. $\psi(10^8)$ and the scale $\sqrt x$

With the same data at $x=10^8$ (again not a prime power),

$$
\psi(10^8)=99998242.796627,\qquad \frac{\psi(10^8)-10^8}{10^4}=-0.175720 .
$$

| $T$ | $-\sum_{\lvert\gamma\rvert\le T}x^\rho/\rho$ | $\psi_0(x)-E(x,T)$ | $x\log^2x/T$ |
| --- | --- | --- | --- |
| $100$ | $-1710.143601$ | $-45.221895$ | $3.4\cdot10^{8}$ |
| $1000$ | $-1870.600665$ | $115.235169$ | $3.4\cdot10^{7}$ |
| $10^4$ | $-1610.244853$ | $-145.120644$ | $3.4\cdot10^{6}$ |
| $74920$ | $-1726.369145$ | $-28.996351$ | $4.5\cdot10^{5}$ |

At $x=10^4,10^6,10^8$ the deviation $\psi(x)-x$ equals $0.134$, $-0.413$, $-0.176$ times $\sqrt x$. That is the scale predicted by Theorem D under the Riemann hypothesis. Schoenfeld's explicit form of Theorem D(i), $\lvert\psi(x)-x\rvert<\frac1{8\pi}\sqrt x\log^2x$ for $x\ge73.2$, gives $337.5$, $7594.4$, $135011.7$ at these points, against the observed $13.4$, $413.4$, $1757.2$ [Checked].

At $x=10^4$ and $T=74920$ the residual is $0.015$. This also confirms the constant $\zeta'(0)/\zeta(0)=\log2\pi$: with any other constant the residual would be shifted by the difference.

### Anti-controls [Checked]

- **The half jump at a prime.** At the prime $p=1000003$ with $T=74920$, $\psi(p)-E(p,T)=7.825$ while $\psi_0(p)-E(p,T)=0.917$. The difference is $\tfrac12\log p=6.908$. The truncated formula approximates the normalized $\psi_0$, which takes the mean of the two one-sided limits at a jump.
- **A wrong real part.** Replacing every zero $\tfrac12+i\gamma$ by $0.6+i\gamma$ at $x=10^6$, $T=10^4$ changes the residual from $7.39$ to $1259.74$. The data distinguish $\beta=1/2$ from $\beta=0.6$ for the low zeros.
- **Dropping the conjugates.** Summing only over $\gamma>0$ (without the factor $2\operatorname{Re}$) gives the complex number $209.48+5.50i$ in place of the real $418.96$ at $x=10^6$, $T=10^4$. The real part then misses $\psi_0(x)$ by $-202.09$. The symmetry $\rho\mapsto\overline\rho$ is what makes the zero sum real.
- **A model off-line zero.** A single hypothetical zero $0.6+14.1347i$ and its conjugate would add $2\lvert x^\rho/\rho\rvert=8919.7$ at $x=10^8$, five times the observed $\lvert\psi(x)-x\rvert=1757.2$. This illustrates Theorem D(ii) at one scale. It proves nothing, since one value of $x$ cannot rule out a zero.

All numbers on this page come from `numerics.py` in run `rhbook-ch04-pnt-explicit-error-12060057` (no arguments, pure Python, 4.3 s CPU). The script checks the SHA-256 of the zero table and asserts every bound it prints.

## Definitions and inputs

**Prime sums.** For real $x>0$ put $\psi(x)=\sum_{n\le x}\Lambda(n)$ and $\psi_0(x)=\psi(x)-\tfrac12\Lambda(x)$, where $\Lambda(x)=0$ unless $x$ is a prime power. Thus $\psi_0=\psi$ except at prime powers, where $\psi_0$ is the average of the left and right limits.

**Zeros.** A *nontrivial zero* is a zero $\rho=\beta+i\gamma$ of $\zeta$ with $0<\beta<1$. Its order is $m_\rho\ge1$. Every sum $\sum_\rho$ counts each zero $m_\rho$ times, so $\sum_\rho g(\rho)$ means $\sum m_\rho g(\rho)$ over distinct zeros. For $T\ge0$, $\sum_{\lvert\gamma\rvert\le T}$ is a finite sum by Lemma 4 below.

**Constants.** Letters $A,A_1,A_2,\ldots$ denote positive absolute constants whose values we do not track. The two constants $23$ and $15$ of Theorem A are explicit.

We consume the following statements. Each is proved elsewhere in the book or in the pinned Mathlib.

- **(I1) Dirichlet series.** For $\operatorname{Re}s>1$, $\zeta(s)\ne0$ and $-\zeta'(s)/\zeta(s)=\sum_{n\ge1}\Lambda(n)n^{-s}$, absolutely convergent. Mathlib `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`; see [§4.8.7.7](04-auxiliary-prime-pairs-and-host-fields.md#p13-twisted-von-mangoldt) [Lean].
- **(I2) Real-axis bound.** For real $\sigma>1$, $0\le-\zeta'/\zeta(\sigma)\le1/(\sigma-1)+1+1/e$. [Lemma 2 of the zero-free-region page](04-zero-free-region.md#lemmas) [Expository].
- **(I3) Continuation and functional equation.** $f(s)=(s-1)\zeta(s)$ extends to an entire function with $f(1)=1$. With $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$, the completed function $\Lambda_\zeta(s)=\Gamma_{\mathbb R}(s)\zeta(s)$ satisfies $\Lambda_\zeta(1-s)=\Lambda_\zeta(s)$. Moreover $\zeta(s)\ne0$ for $\operatorname{Re}s\ge1$, $s\ne1$, and $\zeta(0)=-1/2$. [Definition 2.2 in Chapter 2](02-functional-equations-and-primitive-characters.md#232-archimedean-gamma-factors-and-completed-l-functions); Mathlib `completedRiemannZeta_one_sub`, `riemannZeta_def_of_ne_zero`, `riemannZeta_ne_zero_of_one_le_re`, `riemannZeta_zero`, `riemannZeta_residue_one` [Lean].
- **(I4) Growth on the right half-plane.** For $\operatorname{Re}s>0$, $s\ne1$: $\lvert\zeta(s)\rvert\le1+1/\lvert s-1\rvert+\lvert s\rvert(1+1/\operatorname{Re}s)$. [Lemma 4.10.15](04-auxiliary-prime-pairs-and-host-fields.md#4109-uniform-polynomial-growth-in-the-half-plane-lfunction_polynomial_growth-and-exlf_growth) [Lean, read].
- **(I5) Gamma ratio.** For $s=\sigma+it$, $t\ne0$, $\lvert t\rvert\ge\max(\lvert\sigma\rvert,\lvert1-\sigma\rvert)$: $\lvert\Gamma_{\mathbb R}(1-s)/\Gamma_{\mathbb R}(s)\rvert=(\lvert t\rvert/2\pi)^{1/2-\sigma}e^{E}$ with $\lvert E\rvert\le(2+\sqrt2)/\lvert t\rvert+4(B(x_1)+B(x_0))/t^2$, $x_1=(1-\sigma)/2$, $x_0=\sigma/2$, $B(x)=(\tfrac12\lvert x-\tfrac12\rvert+\tfrac13\lvert x\rvert)x^2$. [Corollary 7 of the Stirling page](02-stirling-in-a-sector.md#corollary-7-the-ratio-of-gamma-factors) [Expository].
- **(I6) Local Landau expansion.** Let $f$ be holomorphic on $B(c,r)$, continuous on $\overline B(c,r)$, $f(c)\ne0$ and $\lvert f\rvert\le H\lvert f(c)\rvert$ on $\overline B(c,r)$ with $H\ge1$. Let $Z$ be the zeros in $\overline B(c,r/3)$ with orders $m_\rho$. Then $n=\sum_Z m_\rho\le\log H/\log2$. At every $s$ with $\lvert s-c\rvert\le r/6$ and $f(s)\ne0$, $f'(s)/f(s)=\sum_Z m_\rho/(s-\rho)+E(s)$ with $\lvert E(s)\rvert\le72\log H/r$. [Lemma 4.8.8.3](04-auxiliary-prime-pairs-and-host-fields.md#4883-definitions-and-the-local-disc-lemma) [Lean, read].
- **(I7) Coordinate gaps.** An interval $[a,b]$ with $b>a$ contains a point at distance at least $(b-a)/(2(n+1))$ from each of $n$ given reals. [Lemma 4.10.23](04-auxiliary-prime-pairs-and-host-fields.md#41011-finite-height-contours-and-weighted-zero-sums) [Lean, read].
- **(I8) Zero-free region.** There is $c_0>0$ with $\zeta(s)\ne0$ whenever $s\ne1$ and $\operatorname{Re}s\ge1-c_0/\log(\lvert\operatorname{Im}s\rvert+2)$. [Theorem 12 of the zero-free-region page](04-zero-free-region.md#theorem-and-proof) [Lean, read].
- **(I9) A value.** $\zeta'(0)=-\tfrac12\log2\pi$, so $\zeta'(0)/\zeta(0)=\log2\pi$. [DLMF 25.6.11](#sources-and-reading-boundary) [Paper]. Only the numerical examples use this value; the theorems carry the constant $\zeta'(0)/\zeta(0)$.

## Lemmas

### Lemma 0 (where the zeros are)

**Lemma 0.** (a) If $\operatorname{Re}s\le0$, then $\zeta(s)=0$ exactly when $s\in\{-2,-4,-6,\ldots\}$. (b) Every other zero of $\zeta$ is nontrivial. (c) The nontrivial zeros, with their orders, are invariant under $\rho\mapsto\overline\rho$ and $\rho\mapsto1-\rho$. (d) $\zeta$ has no zero on the line $\operatorname{Re}s=-1$. The entire function $f(s)=(s-1)\zeta(s)$ has exactly the zeros of $\zeta$, with the same orders.

*Proof.* (a) At $s=0$, $\zeta(0)=-1/2$. Let $\operatorname{Re}s\le0$ and $s\notin\{0,-2,-4,\ldots\}$. Then $s/2$ is not a pole of $\Gamma$ and $\Gamma$ has no zeros, so $\Gamma_{\mathbb R}(s)$ is finite and nonzero. By (I3), $\Gamma_{\mathbb R}(s)\zeta(s)=\Lambda_\zeta(1-s)=\Gamma_{\mathbb R}(1-s)\zeta(1-s)$. Here $\operatorname{Re}(1-s)\ge1$ and $1-s\ne1$, so $\zeta(1-s)\ne0$, and $\Gamma_{\mathbb R}(1-s)\ne0$. Hence $\zeta(s)\ne0$. At $s=-2k$ with $k\ge1$, the same identity holds on a punctured neighbourhood. There $\Lambda_\zeta(1-s)$ is holomorphic and nonzero at $s=-2k$, while $1/\Gamma_{\mathbb R}(s)=\pi^{s/2}/\Gamma(s/2)$ has a simple zero. So $\zeta(-2k)=0$.
(b) This follows from (a) and $\zeta(s)\ne0$ on $\operatorname{Re}s\ge1$.
(c) $\zeta$ is real on $(1,\infty)$, so $\zeta(\overline s)=\overline{\zeta(s)}$ by the [identity theorem for the reflected function](REAL_AXIS_SCHWARZ_REFLECTION_CONTINUATION_TEXTBOOK_EN.md), and orders are preserved. For $0<\operatorname{Re}s<1$ the factor $\Gamma_{\mathbb R}$ is holomorphic and nonzero at $s$ and at $1-s$. So $\zeta$ and $\zeta(1-\cdot)$ differ by a holomorphic unit near $s$, and orders agree.
(d) and the statement about $f$ follow from (a), (b) and $f(1)=1$. $\square$ [Expository]

### Lemma 1 (the truncated Perron kernel)

**Lemma 1.** Let $y>0$, $c>0$, $T>0$. If $y\ne1$, then

$$
\lvert I(y,T)-\delta(y)\rvert\le y^c\min\Bigl(1,\frac1{\pi T\lvert\log y\rvert}\Bigr).
$$

If $y=1$, then $\lvert I(1,T)-\tfrac12\rvert=\frac1\pi\arctan\frac cT\le\frac{c}{\pi T}$.

*Proof.* The case $y=1$ is the computation of Example 1, together with $\arctan u\le u$.

Let $y>1$ and $U>c$. The function $y^s/s$ is holomorphic except for a simple pole at $0$ with residue $1$. Integrate over the boundary of the rectangle $[-U,c]\times[-T,T]$, counterclockwise. The residue theorem gives

$$
I(y,T)-1=-\frac1{2\pi i}\Bigl(\int_{c+iT}^{-U+iT}+\int_{-U+iT}^{-U-iT}+\int_{-U-iT}^{c-iT}\Bigr)\frac{y^s}{s}\,ds .
$$

On the left side $\lvert y^s/s\rvert\le y^{-U}/U$, so that integral is at most $2Ty^{-U}/U\to0$. On each horizontal side $\lvert s\rvert\ge T$, so each is at most $T^{-1}\int_{-\infty}^cy^\sigma d\sigma=y^c/(T\log y)$. Letting $U\to\infty$ gives $\lvert I-1\rvert\le y^c/(\pi T\log y)$.

For the other bound, let $R=\sqrt{c^2+T^2}$. Close the segment instead by the arc of $\lvert s\rvert=R$ through $-R$. The closed curve winds once around $0$. On the arc, $\operatorname{Re}s\le c$, so $\lvert y^s\rvert\le y^c$ and $\lvert y^s/s\rvert\le y^c/R$. The arc has length at most $2\pi R$, so $\lvert I-1\rvert\le y^c$.

For $0<y<1$, argue in the same way to the right. The rectangle $[c,U]\times[-T,T]$ and the arc of $\lvert s\rvert=R$ through $+R$ enclose no pole. On them $\operatorname{Re}s\ge c$ and $\lvert y^s\rvert\le y^c$. The horizontal integrals give $T^{-1}\int_c^\infty y^\sigma d\sigma=y^c/(T\lvert\log y\rvert)$, and the arc gives $y^c$. $\square$ [Expository]

### Lemma 2 (polynomial growth to the left)

**Lemma 2.** For every $K\ge1$ there are $A_K\ge1$ and $B_K\ge1$ such that $\lvert(s-1)\zeta(s)\rvert\le A_K(\lvert s\rvert+2)^{B_K}$ for all $s$ with $\operatorname{Re}s\ge-K$.

*Proof.* Write $s=\sigma+it$ and $f(s)=(s-1)\zeta(s)$.

*Case $\sigma\ge1/2$.* For $s\ne1$, (I4) gives $\lvert f(s)\rvert\le\lvert s-1\rvert+1+3\lvert s-1\rvert\lvert s\rvert\le4(\lvert s\rvert+2)^2$. By continuity this also holds at $s=1$.

*Case $-K\le\sigma\le1/2$, $\lvert t\rvert\ge K+2$.* Here $t\ne0$, so neither $s$ nor $1-s$ is a pole of $\Gamma_{\mathbb R}$, and (I3) gives $\zeta(s)=\zeta(1-s)\,\Gamma_{\mathbb R}(1-s)/\Gamma_{\mathbb R}(s)$. The hypothesis of (I5) holds because $\lvert\sigma\rvert\le K$ and $\lvert1-\sigma\rvert\le K+1$. The arguments of $B$ satisfy $\lvert x_0\rvert,\lvert x_1\rvert\le(K+1)/2$, so $\lvert E\rvert\le E_K$ for a constant $E_K$. Also $(\lvert t\rvert/2\pi)^{1/2-\sigma}\le(\lvert s\rvert+2)^{K+1/2}$. Since $\operatorname{Re}(1-s)\ge1/2$, the first case gives $\lvert\zeta(1-s)\rvert\le1+1/\lvert s\rvert+3\lvert1-s\rvert\le4(\lvert s\rvert+2)$. Hence $\lvert f(s)\rvert\le4e^{E_K}(\lvert s\rvert+2)^{K+5/2}$.

*Case $-K\le\sigma\le1/2$, $\lvert t\rvert\le K+2$.* This is a compact rectangle on which the entire function $f$ is bounded, say by $M_K$.

Take $A_K=\max(4,4e^{E_K},M_K)$ and $B_K=K+5/2$. $\square$ [Expository]

### Lemma 3 (local zero count and partial fractions)

**Lemma 3.** There is an absolute constant $A_1$ such that for every real $t$ with $\lvert t\rvert\ge2$:

(a) $\displaystyle\sum_{\rho:\ \lvert\gamma-t\rvert\le1}1\le A_1\log\lvert t\rvert$ (with multiplicity);

(b) for every $s=\sigma+it$ with $-1\le\sigma\le3$ and $\zeta(s)\ne0$,

$$
\Bigl\lvert\frac{\zeta'}{\zeta}(s)-\sum_{\rho:\ \lvert\gamma-t\rvert\le1}\frac1{s-\rho}\Bigr\rvert\le A_1\log\lvert t\rvert .
$$

*Proof.* Apply (I6) to $f(s)=(s-1)\zeta(s)$ with centre $c=3+it$ and radius $r=25$.

*Lower bound at the centre.* For $\operatorname{Re}w=\sigma_0>1$ the Euler product gives $\lvert\zeta(w)\rvert\ge\prod_p(1+p^{-\sigma_0})^{-1}=\zeta(2\sigma_0)/\zeta(\sigma_0)$. At $\sigma_0=3$ this is $\zeta(6)/\zeta(3)>0.84$. With $\lvert c-1\rvert\ge2$ we get $\lvert f(c)\rvert>1$.

*Upper bound on the disc.* Points $w$ with $\lvert w-c\rvert\le25$ satisfy $\operatorname{Re}w\ge-22$ and $\lvert w\rvert\le\lvert t\rvert+28$. Lemma 2 with $K=22$ gives $\lvert f(w)\rvert\le A_{22}(\lvert t\rvert+30)^{B_{22}}\le A_{22}(16\lvert t\rvert)^{B_{22}}$, using $\lvert t\rvert\ge2$. So (I6) applies with $H=\max\bigl(1,A_{22}(16\lvert t\rvert)^{B_{22}}\bigr)$, and $\log H\le A'\log\lvert t\rvert$ for an absolute $A'$ because $\log\lvert t\rvert\ge\log2$.

*Count.* Every nontrivial zero with $\lvert\gamma-t\rvert\le1$ has $\lvert\rho-c\rvert\le\lvert3-\beta\rvert+1\le4<25/3$. So it lies in $Z$, and (a) follows from $n\le\log H/\log2$.

*Partial fractions.* For $s=\sigma+it$ with $-1\le\sigma\le3$ we have $\lvert s-c\rvert=3-\sigma\le4\le25/6$. If $\zeta(s)\ne0$ then $f(s)\ne0$, and $f'/f(s)=1/(s-1)+\zeta'/\zeta(s)$. By (I6),

$$
\frac{\zeta'}{\zeta}(s)=\sum_{\rho\in Z}\frac{m_\rho}{s-\rho}-\frac1{s-1}+E(s),\qquad\lvert E(s)\rvert\le\frac{72\log H}{25}.
$$

The set $Z$ contains all nontrivial zeros with $\lvert\gamma-t\rvert\le1$. Its other members are of two kinds. Trivial zeros $-2k$ satisfy $\lvert s+2k\rvert\ge\sigma+2k\ge1$. Nontrivial zeros with $\lvert\gamma-t\rvert>1$ satisfy $\lvert s-\rho\rvert>1$. Their total contribution is at most $n$. Finally $\lvert1/(s-1)\rvert\le1/\lvert t\rvert\le1/2$. So the left side of (b) is at most $n+\tfrac12+72\log H/25\le A_1\log\lvert t\rvert$. $\square$ [Expository]

The same argument with the disc centred at $2+it$ is Tao's Propositions 16 and 19 [Tao2014]; Davenport derives the partial fractions from the Hadamard product of $\xi$ instead [Davenport1980, Ch. 15]. The centre $3+it$ and radius $25$ are chosen so that the band $-1\le\sigma\le3$ sits inside the inner sixth of the disc required by (I6).

### Lemma 4 (sums over zeros)

**Lemma 4.** (a) For $T\ge2$, the zeros with $T\le\lvert\gamma\rvert\le T+1$ number at most $2A_1\log(T+1)$. (b) For $T\ge0$ the sum $\sum_{\lvert\gamma\rvert\le T}1/\lvert\rho\rvert$ is finite and at most $A_2\log^2(T+3)$.

*Proof.* (a) Apply Lemma 3(a) at $t=\pm(T+\tfrac12)$. (b) The nontrivial zeros with $\lvert\gamma\rvert\le2$ lie in the compact rectangle $[0,1]\times[-2,2]$. They are zeros of the nonzero entire function $f$, so there are finitely many, and none is $0$. Their contribution is a constant. For an integer $k\ge2$, the zeros with $k<\lvert\gamma\rvert\le k+1$ number at most $2A_1\log(k+1)$ by Lemma 3(a) at $t=\pm(k+\tfrac12)$, and each has $\lvert\rho\rvert>k$. Hence

$$
\sum_{2<\lvert\gamma\rvert\le T}\frac1{\lvert\rho\rvert}\le2A_1\sum_{2\le k\le T}\frac{\log(k+1)}k\le2A_1\log(T+1)\bigl(1+\log T\bigr). \qquad\square
$$

[Expository]

## Theorems and proofs

### Theorem A (truncated Perron formula for $\psi_0$)

**Theorem A.** Let $x\ge2$, $T\ge2$ and $c=1+1/\log x$. Then

$$
\Bigl\lvert\psi_0(x)-\frac1{2\pi i}\int_{c-iT}^{c+iT}\Bigl(-\frac{\zeta'}{\zeta}(s)\Bigr)\frac{x^s}{s}\,ds\Bigr\rvert\le\frac{23\,x\log^2x}{T}+15\log x .
$$

*Proof.* On the segment, $\lvert\Lambda(n)n^{-s}x^s/s\rvert\le\Lambda(n)n^{-c}x^c/c$, and $\sum\Lambda(n)n^{-c}<\infty$ by (I1). So the series (I1) may be integrated term by term:

$$
\frac1{2\pi i}\int_{c-iT}^{c+iT}\Bigl(-\frac{\zeta'}{\zeta}(s)\Bigr)\frac{x^s}{s}\,ds=\sum_{n\ge1}\Lambda(n)\,I(x/n,T).
$$

Since $\psi_0(x)=\sum_n\Lambda(n)\delta(x/n)$, the difference $R_1$ to be bounded satisfies, by Lemma 1,

$$
\lvert R_1\rvert\le\sum_{n\ne x}\Lambda(n)\Bigl(\frac xn\Bigr)^c\min\Bigl(1,\frac1{\pi T\lvert\log(x/n)\rvert}\Bigr)+\Lambda(x)\frac{c}{\pi T}.
$$

We use $x^{c}=e\,x$, so that $(x/n)^c=(x/n)\,e\,n^{-1/\log x}\le e\,x/n$. Split the integers $n\ge1$ into four groups.

(i) $n\le3x/4$ or $n\ge5x/4$. Then $\lvert\log(x/n)\rvert\ge\log(5/4)$. Using the second entry of the minimum and (I2) at $\sigma=c$, this group contributes at most

$$
\frac{x^c}{\pi T\log(5/4)}\sum_n\frac{\Lambda(n)}{n^c}\le\frac{e\,x\,(\log x+1+1/e)}{\pi T\log(5/4)}\le\frac{11.64\,x\log x}{T}\le\frac{16.8\,x\log^2x}{T},
$$

because $e/(\pi\log\frac54)<3.88$, $\log x+1+1/e\le3\log x$ and $\log x\ge\log2$ for $x\ge2$.

(ii) $3x/4<n<5x/4$ and $\lvert n-x\rvert\ge1$. Here $(x/n)^c\le e\,x/n<4e/3$ and $\Lambda(n)\le\log(5x/4)\le2\log x$. If $n<x$ then $\log(x/n)\ge(x-n)/x$. If $n>x$ then $\log(n/x)\ge(n-x)/n\ge4(n-x)/(5x)$. So in both cases $1/\lvert\log(x/n)\rvert\le5x/(4\lvert n-x\rvert)$. On each side of $x$, the distances $\lvert n-x\rvert$ are at least $1$, increase in steps of $1$ and stay below $x/4$. So $\sum1/\lvert n-x\rvert\le2(1+\log(x/4))\le2\log x$. The group is empty when $x<4$. The contribution is at most

$$
\frac{4e}{3}\cdot2\log x\cdot\frac{5x}{4\pi T}\cdot2\log x=\frac{20e}{3\pi}\,\frac{x\log^2x}{T}\le\frac{5.77\,x\log^2x}{T}.
$$

(iii) $0<\lvert n-x\rvert<1$. There are at most two such $n$, none when $x$ is an integer, and each has $n\ge2$ if $\Lambda(n)\ne0$. From $x<n+1$ we get $x/n<3/2$, so $(x/n)^c<3e/2$. Also $\Lambda(n)\le\log(x+1)\le\log(3x/2)\le1.585\log x$. With the first entry of the minimum, this group contributes at most $2\cdot\frac{3e}{2}\cdot1.585\log x<13\log x$.

(iv) $n=x$, possible only for integer $x$, when group (iii) is empty. Its contribution is $\Lambda(x)c/(\pi T)\le\log x\,(1+1/\log2)/(2\pi)<0.39\log x$.

Adding, $\lvert R_1\rvert\le(16.8+5.77)x\log^2x/T+13\log x$. $\square$ [Expository]

A direct evaluation of the majorant $\sum_n\Lambda(n)(x/n)^c\min(1,1/(\pi T\lvert\log(x/n)\rvert))$ at $21$ pairs $(x,T)$ with $2\le x\le10^5$, $2\le T\le1000$ stays below $2.5\%$ of $23x\log^2x/T+15\log x$ [Checked]. The constants are generous. The shape $x\log^2x/T$ is forced by group (ii), the $n$ near $x$ for which the kernel has not yet settled.

### Theorem B (truncated explicit formula)

**Theorem B.** There is an absolute constant $A_5$ such that for all $x\ge2$ and $T\ge2$,

$$
\psi_0(x)=x-\sum_{\lvert\gamma\rvert\le T}\frac{x^\rho}{\rho}-\frac{\zeta'(0)}{\zeta(0)}+R(x,T),\qquad
\lvert R(x,T)\rvert\le A_5\Bigl(\frac{x\log^2(xT)}{T}+\log x+\frac{\log^2(xT)}{x}\Bigr).
$$

*Proof.* **Step 1: a good height.** Cover $[T-1,T+2]$ by the windows $\lvert\gamma-T\rvert\le1$ and $\lvert\gamma-(T+2)\rvert\le1$. By Lemma 3(a) at most $n_0\le2A_1\log(T+2)$ distinct ordinates lie in $[T-1,T+2]$. By (I7) on $[T,T+1]$ there is $T'\in[T,T+1]$ with $\lvert T'-\gamma\rvert\ge d:=1/(2(n_0+1))$ for these ordinates. Every other ordinate lies outside $[T-1,T+2]$ and is at distance more than $1\ge d$ from $T'$. By Lemma 0(c) the same holds for $-T'$.

**Step 2: the horizontal sides.** Let $s=\sigma\pm iT'$ with $-1\le\sigma\le3$. By Step 1, $\zeta(s)\ne0$. Each zero with $\lvert\gamma\mp T'\rvert\le1$ has $\lvert s-\rho\rvert\ge d$. Lemma 3 at $t=\pm T'$ gives

$$
\Bigl\lvert\frac{\zeta'}{\zeta}(s)\Bigr\rvert\le\frac{A_1\log(T+1)}{d}+A_1\log(T+1)\le A_3\log^2(T+2).
$$

**Step 3: the left side.** For $s=-1+it$ with $\lvert t\rvert\ge2$, every nontrivial zero satisfies $\lvert s-\rho\rvert\ge1+\beta>1$. Lemma 3 gives $\lvert\zeta'/\zeta(s)\rvert\le2A_1\log\lvert t\rvert$. On the compact segment $\lvert t\rvert\le2$ there are no zeros by Lemma 0(d), so $\zeta'/\zeta$ is bounded there. Hence $\lvert\zeta'/\zeta(-1+it)\rvert\le A_4\log(\lvert t\rvert+2)$ for all real $t$.

**Step 4: residues.** Let $F(s)=-\frac{\zeta'}{\zeta}(s)\frac{x^s}{s}$ and let $\mathcal R$ be the rectangle with corners $c\pm iT'$ and $-1\pm iT'$, where $c=1+1/\log x$. By Lemma 0, (I1) and Step 1, $F$ has no pole on $\partial\mathcal R$. Inside $\mathcal R$ the poles of $F$ are:

- $s=1$. Here $\zeta$ has a simple pole, so $-\zeta'/\zeta$ has residue $1$ and $F$ has residue $x$.
- $s=0$. Here $\zeta(0)\ne0$, so $F$ has residue $-\zeta'(0)/\zeta(0)$.
- Each nontrivial zero with $\lvert\gamma\rvert<T'$. Here $-\zeta'/\zeta$ has residue $-m_\rho$, so $F$ has residue $-m_\rho x^\rho/\rho$.

The trivial zeros lie to the left of $\mathcal R$. Write $J$ for the integral over the right side, $c-iT'$ to $c+iT'$, divided by $2\pi i$. The residue theorem gives

$$
J=x-\frac{\zeta'(0)}{\zeta(0)}-\sum_{\lvert\gamma\rvert<T'}\frac{x^\rho}{\rho}-\frac1{2\pi i}\Bigl(\int_{c+iT'}^{-1+iT'}+\int_{-1+iT'}^{-1-iT'}+\int_{-1-iT'}^{c-iT'}\Bigr)F(s)\,ds .
$$

By Step 2 and $\lvert s\rvert\ge T'\ge T$, each horizontal integral is at most $A_3\log^2(T+2)T^{-1}\int_{-\infty}^cx^\sigma d\sigma=eA_3\,x\log^2(T+2)/(T\log x)$. By Step 3 and $\sqrt{1+t^2}\ge(t+2)/\sqrt5$ for $t\ge0$ (equivalent to $(2t-1)^2\ge0$), the left integral is at most

$$
\frac{2A_4}{x}\int_0^{T+1}\frac{\log(t+2)}{\sqrt{1+t^2}}\,dt\le\frac{2\sqrt5A_4}{x}\int_0^{T+1}\frac{\log(t+2)}{t+2}\,dt\le\frac{\sqrt5A_4\log^2(T+3)}{x}.
$$

**Step 5: assembly.** Theorem A at height $T'$ compares $\psi_0(x)$ with $J$, with error $23x\log^2x/T+15\log x$, since $T'\ge T$. Replace $\sum_{\lvert\gamma\rvert<T'}$ by $\sum_{\lvert\gamma\rvert\le T}$. The difference runs over zeros with $T<\lvert\gamma\rvert<T'\le T+1$. By Lemma 4(a) there are at most $2A_1\log(T+1)$ of them, and each has $\lvert x^\rho/\rho\rvert\le x/T$. Collect the errors and use $T+2\le xT$, $T+3\le\tfrac54xT$ and $\log x\ge\log2$. Every error is then a constant multiple of one of the three displayed terms. $\square$ [Expository]

**Corollary B′.** There is $A_6$ such that for $x\ge2$ and $2\le T\le x$,

$$
\Bigl\lvert\psi(x)-x+\sum_{\lvert\gamma\rvert\le T}\frac{x^\rho}{\rho}\Bigr\rvert\le A_6\,\frac{x\log^2x}{T}.
$$

*Proof.* Here $\lvert\psi-\psi_0\rvert\le\tfrac12\log x$ and $\log(xT)\le2\log x$. Since $x/T\ge1$, the quantity $x\log^2x/T\ge\log^2x\ge\log^22$ dominates $\log x$ and the constant $\zeta'(0)/\zeta(0)$ up to absolute factors. Also $\log^2(xT)/x\le4\log^2x\le4x\log^2x/T$. $\square$

For $T\le x$ we have $\log(xT)\asymp\log x$, so Corollary B′ is the formula $\psi(x)=x-\sum_{\lvert\gamma\rvert\le T}x^\rho/\rho+O(x\log^2(xT)/T)$ of the title.

### Theorem C (the prime number theorem with classical error term)

**Theorem C.** Let $c_0$ be the constant of (I8). There is $A_8$ such that for all $x\ge2$,

$$
\lvert\psi(x)-x\rvert\le A_8\,x\exp\Bigl(-\frac{c_0}4\sqrt{\log x}\Bigr).
$$

*Proof.* Put $L=\log x$. For $2\le x<e^4$ both sides are bounded above and below by positive constants, so assume $L\ge4$. Take $T=e^{\sqrt L}$. Then $T\ge e^2>2$ and $T\le x$, so Corollary B′ applies.

Every nontrivial zero with $\lvert\gamma\rvert\le T$ satisfies $\beta<1-c_0/\log(\lvert\gamma\rvert+2)\le1-c_0/\log(T+2)$ by (I8). Since $T+2\le2T$ and $\log2\le\sqrt L$, we have $\log(T+2)\le2\sqrt L$. Hence $\lvert x^\rho\rvert=x^\beta\le x\,e^{-c_0L/(2\sqrt L)}=x\,e^{-(c_0/2)\sqrt L}$. By Lemma 4(b), $\sum_{\lvert\gamma\rvert\le T}1/\lvert\rho\rvert\le A_2\log^2(T+3)\le9A_2L$. Therefore

$$
\lvert\psi(x)-x\rvert\le9A_2\,xL\,e^{-(c_0/2)\sqrt L}+A_6\,xL^2e^{-\sqrt L}\le(9A_2+A_6)\,xL^2e^{-(c_0/2)\sqrt L},
$$

using $c_0/2\le1$. Finally $L^2e^{-(c_0/4)\sqrt L}=u^4e^{-(c_0/4)u}\le(16/c_0)^4e^{-4}$ with $u=\sqrt L$. $\square$ [Expository]

The proof balances two errors. The truncation error $x\log^2x/T$ wants $T$ large. The zero-free region gives $x^{\beta-1}\le\exp(-c_0\log x/\log T)$, which wants $T$ small. The two exponents $\log T$ and $\log x/\log T$ are equal when $\log T=\sqrt{\log x}$. Any wider zero-free region moves the balance point and improves the exponent in the same way.

### Theorem D (the Riemann hypothesis and the square-root error)

**Theorem D.** (i) If every nontrivial zero has $\beta=1/2$, then $\lvert\psi(x)-x\rvert\le A_9\sqrt x\log^2x$ for $x\ge2$.

(ii) Let $0\le\theta<1$ and suppose $\lvert\psi(x)-x\rvert\le Cx^\theta$ for all $x\ge1$. Then $\zeta(s)\ne0$ for $\operatorname{Re}s>\theta$.

(iii) The Riemann hypothesis holds if and only if for every $\varepsilon>0$ there is $C_\varepsilon$ with $\lvert\psi(x)-x\rvert\le C_\varepsilon x^{1/2+\varepsilon}$ for all $x\ge1$.

*Proof.* (i) Take $T=x$ in Corollary B′. Each term of the zero sum has modulus $\sqrt x/\lvert\rho\rvert$. Lemma 4(b) gives $\lvert\psi(x)-x\rvert\le A_2\sqrt x\log^2(x+3)+A_6\log^2x$, and $\log(x+3)\le3\log x$ for $x\ge2$.

(ii) For $\operatorname{Re}s=\sigma>1$, write $n^{-s}=s\int_n^\infty u^{-s-1}du$. Since $\sum_n\Lambda(n)\int_n^\infty\lvert s\rvert u^{-\sigma-1}du=(\lvert s\rvert/\sigma)\sum_n\Lambda(n)n^{-\sigma}<\infty$, Fubini's theorem gives

$$
-\frac{\zeta'}{\zeta}(s)=\sum_n\Lambda(n)n^{-s}=s\int_1^\infty\psi(u)u^{-s-1}\,du=\frac{s}{s-1}+s\,G(s),\qquad G(s)=\int_1^\infty(\psi(u)-u)\,u^{-s-1}\,du .
$$

On $\operatorname{Re}s\ge\sigma_1>\theta$ the integrand of $G$ is dominated by $Cu^{\theta-\sigma_1-1}$, which is integrable. So $G$ is holomorphic on $D=\{\operatorname{Re}s>\theta\}$, and $h(s)=s/(s-1)+sG(s)$ is meromorphic on $D$ with its only pole at $1$. The function $-\zeta'/\zeta$ is also meromorphic on the connected set $D$ and agrees with $h$ on $\operatorname{Re}s>1$. So the two agree on $D$ away from their poles. If $\zeta(\rho)=0$ with $\rho\in D$, then $\rho\ne1$ and $-\zeta'/\zeta$ has a pole at $\rho$ with residue $-m_\rho\ne0$, while $h$ is holomorphic there. This is a contradiction.

(iii) The forward implication follows from (i). Conversely, (ii) with $\theta=\tfrac12+\varepsilon$ shows that no zero has $\beta>\tfrac12+\varepsilon$, for every $\varepsilon>0$. So $\beta\le\tfrac12$ for every nontrivial zero. Since $1-\rho$ is also a nontrivial zero (Lemma 0(c)), also $1-\beta\le\tfrac12$. Hence $\beta=\tfrac12$. $\square$ [Expository]

**Corollary D′.** Let $\Theta=\sup\beta$ over the nontrivial zeros. Since $\rho\mapsto1-\rho$ preserves the zeros and zeros exist (the first is $\tfrac12+14.1347\ldots i$), $\tfrac12\le\Theta\le1$. Then $\psi(x)-x=O(x^{\Theta}\log^2x)$, and for no $\theta<\Theta$ is $\psi(x)-x=O(x^{\theta})$.

*Proof.* The first claim is the proof of (i) with $\sqrt x$ replaced by $x^\Theta$. For the second, a bound $O(x^\theta)$ with $\theta<0$ implies the bound with $\theta=0$, so assume $0\le\theta<\Theta$. The proof of (ii) uses only $\theta<1$, so it shows that no zero has $\beta>\theta$. This contradicts the definition of $\Theta$. $\square$ [Expository]

So the exponent of the error in the prime number theorem is exactly the supremum of the real parts of the zeros. The prime number theorem itself, $\Theta\le1$ with no zeros on $\beta=1$, sits at the far end of this dictionary, and the Riemann hypothesis at the near end.

## Remarks

**Remark 1 (history).** Riemann's 1859 memoir wrote the prime-counting function as a sum over the zeros of $\zeta$, without proof. Von Mangoldt proved the explicit formula for $\psi$ in 1895 [Mangoldt1895]. De la Vallée Poussin's 1899 memoir derived the error term $x\exp(-c\sqrt{\log x})$ from the zero-free region [ValleePoussin1899]. Von Koch (1901) showed that the Riemann hypothesis gives an error of order $\sqrt x\log^2x$ [Koch1901]. Schoenfeld made the constant explicit: under the hypothesis, $\lvert\psi(x)-x\rvert<\frac1{8\pi}\sqrt x\log^2x$ for $x\ge73.2$ [Schoenfeld1976, Theorem 10, (6.2), p. 337]. Schoenfeld states there that von Koch's estimate has the same strength with an unspecified constant. For textbook treatments see Davenport's chapters "The Explicit Formula for $\psi(x)$" and "The Prime Number Theorem" [Davenport1980, Ch. 17, pp. 104–110; Ch. 18, pp. 111–114] and Tao's Theorem 21 [Tao2014]. Tao's version keeps only the zeros with $\operatorname{Re}\rho\ge\varepsilon$ and has the error $O_\varepsilon(x^\varepsilon\log^2T+x\log^2x/T)$, which avoids the functional equation.

**Remark 2 (the left edge).** We stopped the contour at $\operatorname{Re}s=-1$, which costs the harmless term $\log^2(xT)/x$ in Theorem B. Moving it further left, along the lines $\operatorname{Re}s=-2k-1$, removes that term and adds the residues $x^{-2k}/(2k)$ at the trivial zeros. Their sum is $-\tfrac12\log(1-x^{-2})$, the last term of $E(x,T)$ in Examples 2–3. This needs a bound for $\zeta'/\zeta$ on those lines, which follows from the functional equation and the digamma function. We do not need it.

**Remark 3 (the error near prime powers).** The term $15\log x$ in Theorem A comes from at most two prime powers within distance $1$ of $x$. If $x$ is at distance $\lVert x\rVert\ge1$ from every prime power other than itself, group (iii) contributes nothing and only $x\log^2x/T$ and $0.39\log x$ remain. With the first entry of the minimum replaced by the second, group (iii) contributes $O(\log x\cdot x/(T\lVert x\rVert))$. This gives the refined term $\log x\min(1,x/(T\lVert x\rVert))$. The first anti-control shows what the normalization at a jump does numerically.

**Remark 4 (the bounds are worst case).** At $x=10^8$ and $T=74920$, Theorem B's main error term is about $4.5\cdot10^5$, while the observed residual is $-29$. The proof bounds every prime near $x$ and every zero term in absolute value. The actual sums cancel. Nothing in this page explains the cancellation, and the theorems use only the absolute bounds.

**Remark 5 (what each input does).** Lemma 3 needs growth to the left of the critical strip only through the radius-$25$ disc, and Lemma 2 is where the functional equation enters. Without (I8) the method gives nothing of the form $o(x)$. The truncation error $x\log^2x/T$ forces $T\ge\log^2x$, and the zero sum up to that height needs a gap $1-\beta$ that is uniform in $\lvert\gamma\rvert\le T$. Without the symmetry $\rho\mapsto1-\rho$, Theorem D(iii) would only bound $\beta$ from above.

## Relation to the archive's route

The archive proves the prime number theorem in progressions, `PNTAPRelW` (consumed in [§4.7.5](04-auxiliary-prime-pairs-and-host-fields.md#475-mean-squares-and-siegels-lower-bound-the-other-classical-inputs)), not the statements of this page. Its assembly is `PNTFinal.lean:22–24` [Lean, read]:

```text
pnt_progressions_relative_weak_holds := prime_count_of_psi (glue_ranges psi_relative_near_range
  (psi_relative_far_range explicitS_proof' differenced_explicit_formula
    (zero_sum_bound_lossy logDensityM_proof' deuringHeilbronnM_proof')))
```

with `explicitS_proof' := smoothed_explicit_formula` at `:16`. The three named analytic inputs correspond to the steps of this page as follows.

| This page | Archive declaration (definition, producer) | Difference |
| --- | --- | --- |
| Theorems A and B (sharp kernel $x^s/s$, left edge $\operatorname{Re}s=-1$, error $x\log^2(xT)/T$) | `ExplicitS` (`DeuringHeilbronnM.lean:53–66`), produced by `smoothed_explicit_formula` (`PNTExplMain.lean:15–97`) | Kernel $y^s/(s(s-1))$, so $S_\chi(y)/y$ is approximated in place of $\psi$. The left edge is $\operatorname{Re}s=\sigma_1\in[1-\kappa,1-3\kappa/4]$, so only zeros with $\operatorname{Re}\rho>1-\kappa$ appear, and neither the functional equation nor the zeros in the rest of the strip are needed. Error $C\bigl((MT)^Cy^{-\kappa/2}+\log y\log^2(MT)/T\bigr)$, uniform in the modulus $M$. |
| Passage from the integrated sum to $\psi$ (here unnecessary, since Theorem A works with $\psi_0$ directly) | `SharpenS` (`:68–75`), produced by `differenced_explicit_formula` (`PNTSharp.lean:69–156`) | Differencing between $y$ and $(1+\delta)y$ recovers $\psi_\chi(y)$ with error $4yE/\delta+20\delta y\sum m\,y^{\beta-1}+4(\delta y+1)\log(2y)$. |
| The zero sum in Theorem C, bounded by the zero-free region | `ZeroSum` (`:92–103`), produced by `zero_sum_bound_lossy` (`PNTZSumL.lean:30`) from `LogDensityM` and `DeuringHeilbronnM` | The weighted sum $\sum(m-\text{excW})y^{\beta-1}$ is bounded uniformly over all characters modulo $M$. A possible exceptional zero is set aside, and zero density and Deuring–Heilbronn repulsion are needed. For $\zeta$ alone (modulus $1$) (I8) suffices. |

The differencing step has exact counterparts of two computations above. `sharp_log_term` (`PNTSharp.lean:44–67`) proves $\bigl\lvert y\frac{1+\delta}\delta\bigl(\log((1+\delta)y)-\log y\bigr)-y\bigr\rvert\le\delta y$. This is the residue $x$ at $s=1$ seen through the smoothed kernel. `sharp_kernel` (`PNTSharpA.lean:62–81`) proves $\bigl\lvert\frac{1+\delta}\delta\cdot\frac{(1+\delta)^{\rho-1}-1}{\rho-1}-1\bigr\rvert\le2\delta\lvert\rho\rvert$ for $\operatorname{Re}\rho\le1$. Through `sharp_zero_term` (`PNTSharp.lean:13–42`) this turns each smoothed zero term $y^{\rho-1}/(\rho(\rho-1))$ into the term $y^\rho/\rho$ of Theorem B. The prime powers in $(y,(1+\delta)y]$ are handled by the exact identity `sharp_identity` (`PNTSharpB.lean:39–69`): $c\bigl(S_\chi(u)/u-S_\chi(y)/y\bigr)-\psi_\chi(y)=\sum_{y<n\le u}\Lambda(n)\chi(n)\,c\,(1/n-1/u)$ with $c=yu/(u-y)$. Each weight lies in $[0,1]$. It plays the role of group (ii) in Theorem A: the integers just above $x$ are where both kernels lose accuracy. We read these bodies line by line (R3). Their textbook form is [§4.10.6](04-auxiliary-prime-pairs-and-host-fields.md#4106-the-differenced-explicit-formula-differenced_explicit_formula).

For $\zeta$ itself the archive proves only the Riesz-mean bound `Formalism.ZF.gzPNT`, $\lvert G_\zeta(y)\rvert\le Ky\exp(-c\sqrt{\log y})$. That route is described on the [zero-free-region page](04-zero-free-region.md#from-the-region-to-the-prime-number-theorem-route-not-proved-here). Theorem C is the de-smoothed statement mentioned there, proved here by the sharp kernel instead of a difference quotient. A search of `src/Formalism` for `chebyshevPsi` and for a declaration relating `RiemannHypothesis` to a bound on $\psi$ found nothing, so Theorems C and D have no archive counterpart in this form [Open].

## Sources and reading boundary

| Statement on this page | Source | Status |
| --- | --- | --- |
| Lemma 0 | (I3); Mathlib `completedRiemannZeta_one_sub`, `riemannZeta_def_of_ne_zero`, `riemannZeta_zero`, `riemannZeta_ne_zero_of_one_le_re` | [Expository] from [Lean] inputs |
| Lemma 1, Theorem A | proofs here; [Davenport1980, Ch. 17]; [Tao2014, Theorem 21] | [Expository], constants [Checked] |
| Lemma 2 | (I3)–(I5): Lemma 4.10.15, Stirling Corollary 7 | [Expository] |
| Lemma 3, Lemma 4 | (I6) = Lemma 4.8.8.3; [Tao2014, Propositions 16 and 19]; [Davenport1980, Ch. 15, pp. 97–100] | [Expository] |
| Theorem B, Corollary B′ | (I7) = Lemma 4.10.23; Lemmas 0–4 | [Expository] |
| Theorem C | (I8) = Theorem 12 of the zero-free-region page (`Formalism.ZF.zeroFreeRegion`, [Lean, read] there); [ValleePoussin1899]; [Davenport1980, Ch. 18, pp. 111–114] | [Expository] |
| Theorem D, Corollary D′ | proofs here; [Koch1901]; [Schoenfeld1976, Theorem 10, p. 337] | [Expository] |
| $\zeta'(0)=-\frac12\log2\pi$ | DLMF 25.6.11 | [Paper] |
| Zero ordinates, Examples 2–3 | Odlyzko's table `zeros1` (first $10^5$ zeros); RH verified to height $3\cdot10^{12}$ [PlattTrudgian2021] | [Community] data, [Checked] arithmetic |
| `PNTFinal.lean:16–24`, `PNTExplDefs.lean:12–20` | archive | [Lean, read], R3 |
| `ExplicitS`, `SharpenS`, `ZeroSum`, `LogDensityM`, `DeuringHeilbronnM` (`DeuringHeilbronnM.lean:53–103`) | archive | [Lean, read], definitions read in full |
| `smoothed_explicit_formula` assembly (`PNTExplMain.lean:15–97`) | archive; inputs `ex_choose`, `ex_box`, `exm_core` read in §§4.10.7–4.10.11 | [Lean, read], R3 for the assembly |
| `sharp_zero_term`, `sharp_log_term`, `differenced_explicit_formula` (`PNTSharp.lean:13–156`); `sharp_cpow_sub_one`, `differenced_kernel_bound`, `sharp_kernel` (`PNTSharpA.lean:9–81`); `sharp_schi_div`, `sharp_identity` (`PNTSharpB.lean:25–69`) | archive | [Lean, read], R3 here |
| `sharp_term`, `sharp_arith` (`PNTSharpB.lean:71–125`); `zeroSum_core` (`PNTZSum.lean:240`); `zero_sum_bound_lossy` (`PNTZSumL.lean:30`) | archive | [Lean], statements read (R2) |

Archive A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Paths without a directory are relative to `src/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/`. The export-reachability of `pnt_progressions_relative_weak_holds` from `riemannHypothesis` is recorded in the [zero-free-region source register](../sources/SOURCES.md#ch04-zero-free-region-sources). Bibliographic details, retrieval dates and hashes are in the [source register](../sources/SOURCES.md#ch04-truncated-explicit-formula-sources).

**Reading boundary.** The proofs of Lemmas 0–4 and Theorems A–D are complete given (I1)–(I9). We did not re-read the bodies behind (I1)–(I8), which carry the statuses of the pages cited. The archive bodies listed as R3 were read line by line for the comparison above. Nothing on this page changes the status of any archive declaration.
