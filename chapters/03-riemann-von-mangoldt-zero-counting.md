# Counting the zeros of $\zeta$: the Riemann–von Mangoldt formula and short windows

<a id="riemann-von-mangoldt"></a>

> **[Expository]** Classical companion to Chapter 3. It proves the exact counting identity $N(T)=\theta(T)/\pi+1+S(T)$, the Riemann–von Mangoldt formula $N(T)=\frac{T}{2\pi}\log\frac{T}{2\pi e}+\frac78+S(T)+O(1/T)$ with an explicit remainder, and Backlund's bound $S(T)=O(\log T)$ with explicit constants. It derives the inputs that sums over zeros need: at most $O(\log T)$ zeros in $[T,T+1]$, convergence of $\sum_\rho\lvert\rho\rvert^{-1-\delta}$ for $\delta>0$ and divergence for $\delta=0$, the asymptotic $\sum_{0<\gamma\le T}1/\gamma=\frac1{4\pi}\log^2\frac T{2\pi}+C+O(\log T/T)$, and the tail $\sum_{\gamma>T}\gamma^{-2}$. The published [window count and $\log^2T$ bound](04-truncated-explicit-formula-pnt.md#lemma-4-sums-over-zeros), [Stirling's formula in a sector](02-stirling-in-a-sector.md#corollary-4-the-uniform-o1s-remainder-in-a-sector) and [Jensen's inner count](DISK_JENSEN_FORMULA_AND_ZERO_COUNT_TEXTBOOK_EN.md#the-disk-formula-and-the-inner-count) are used, not repeated. [Sources and declaration map](../sources/SOURCES.md#ch03-riemann-von-mangoldt-sources)

## Motivation

Chapter 3 and its companions write prime sums as sums over the zeros $\rho=\beta+i\gamma$ of $\zeta$. The [Landau-oscillation page](03-landau-oscillation.md#examples) uses the Riesz-smoothed formula
$$G(y)=\log 2\pi-\sum_\rho\frac{y^\rho}{\rho(\rho-1)}-\sum_{n\ge1}\frac{y^{-2n}}{2n(2n+1)},$$
and the [truncated explicit formula](04-truncated-explicit-formula-pnt.md#theorem-b-truncated-explicit-formula) cuts the sharp sum $\sum_\rho x^\rho/\rho$ at height $T$. Before such a formula means anything, one must know how many zeros there are. The zero sum $\sum_\rho y^\rho/(\rho(\rho-1))$ converges absolutely only if $\sum\lvert\rho\rvert^{-2}<\infty$, and its truncation error is the tail $\sum_{\lvert\gamma\rvert>T}\lvert\rho\rvert^{-2}$. The sharp formula needs $\sum_{\lvert\gamma\rvert\le T}1/\lvert\rho\rvert$. Both are sums of a decreasing function of $\lvert\gamma\rvert$, so both are controlled by the counting function
$$N(T)=\#\{\rho:\ 0<\gamma<T\}\qquad\text{(with multiplicity)}.$$

Riemann stated in 1859, without proof, that this number is about $\frac T{2\pi}\log\frac T{2\pi}-\frac T{2\pi}$. Von Mangoldt proved it in 1895 with an error $O(\log^2T)$ and in 1905 with error $O(\log T)$. Backlund (1914, 1918) gave the short proof used here. The error is organized by the function $S(T)$, $\pi^{-1}$ times the argument of $\zeta$ on the critical line. The proof has two halves. The argument principle and the functional equation give an *exact* identity $N(T)=\theta(T)/\pi+1+S(T)$, in which $\theta$ is an explicit Gamma-function term. Stirling's formula evaluates $\theta$, and Jensen's formula bounds $S$.

## Examples

All numbers in this section come from the no-argument script `check.py` in the run directory listed in the [source register](../sources/SOURCES.md#ch03-riemann-von-mangoldt-sources). It is pure Python, uses Odlyzko's table of the first $10^5$ zeros (SHA-256 checked), and all 62 assertions pass. The numbers are a computation certificate, not part of any proof. [Checked]

**1. The count against the main term.** Write $N_0(T)=\frac T{2\pi}\log\frac T{2\pi e}+\frac78$ for the smooth part of Theorem 2 below.

| $T$ | $N(T)$ | $N_0(T)$ | $N(T)-N_0(T)$ | $S(T)$ |
|---|---|---|---|---|
| $100$ | $29$ | $29.0023$ | $-0.0023$ | $-0.0024$ |
| $1000$ | $649$ | $648.6162$ | $+0.3838$ | $+0.3838$ |
| $10000$ | $10142$ | $10142.9653$ | $-0.9653$ | $-0.9653$ |
| $50000$ | $63519$ | $63518.8267$ | $+0.1733$ | $+0.1733$ |

The last two columns differ by $E(T)/\pi$ of Lemma C, which is $6.6\cdot10^{-5}$ at $T=100$. The smooth term predicts the integer $N(T)$ to within $1$ at these heights. The function $S(T)$ is computed here as $N(T)-\theta(T)/\pi-1$, with $\theta$ evaluated from the Stirling series of $\log\Gamma$. At $T=100$ and $T=1000$ the script also computes $S(T)$ the other way, as $\pi^{-1}$ times the continuous change of $\arg\zeta$ along $2\to2+iT\to\frac12+iT$, using an Euler–Maclaurin evaluation of $\zeta$. The two values agree to $10^{-6}$, which is a numerical check of Theorem 1.

**2. The first ordinates.** An independent check of the table: the script evaluates Hardy's function $Z(t)=e^{i\theta(t)}\zeta(\frac12+it)$, which is real, on a grid of step $0.005$ in $(0,100]$. It finds $29$ sign changes, and bisection reproduces the first $29$ ordinates of the table to $10^{-7}$. Theorem 1 says that $S$ jumps by $+1$ at each simple zero and, above $t=7$ where $\theta$ increases, decreases between zeros. At the first ten zeros:

| $n$ | $\gamma_n$ | $\theta(\gamma_n)/\pi+1$ | $S(\gamma_n-0)$ | $S(\gamma_n+0)$ |
|---|---|---|---|---|
| 1 | $14.134725$ | $0.4497$ | $-0.4497$ | $+0.5503$ |
| 2 | $21.022040$ | $1.5702$ | $-0.5702$ | $+0.4298$ |
| 3 | $25.010858$ | $2.3936$ | $-0.3936$ | $+0.6064$ |
| 4 | $30.424876$ | $3.6711$ | $-0.6711$ | $+0.3289$ |
| 5 | $32.935062$ | $4.3173$ | $-0.3173$ | $+0.6827$ |
| 6 | $37.586178$ | $5.5936$ | $-0.5936$ | $+0.4064$ |
| 7 | $40.918719$ | $6.5651$ | $-0.5651$ | $+0.4349$ |
| 8 | $43.327073$ | $7.2944$ | $-0.2944$ | $+0.7056$ |
| 9 | $48.005151$ | $8.7708$ | $-0.7708$ | $+0.2292$ |
| 10 | $49.773832$ | $9.3483$ | $-0.3483$ | $+0.6517$ |

So the $n$-th zero sits where the smooth count $\theta(t)/\pi+1$ is within $0.8$ of $n-\frac12$.

**3. How small $S(T)$ is.** Over the whole table range $(0,74920.83]$ the extreme values of $S$ are $+1.6287$ and $-1.5774$. The bound $\lvert S(T)\rvert<1$ holds for all $T\le280$, and $\lvert S\rvert$ first reaches $1$ at the $127$th zero, $\gamma_{127}=282.4651$. Both facts agree with the bounds $\lvert S(T)\rvert\le1$ for $T\le280$ and $\lvert S(T)\rvert\le2$ for $T\le6.8\cdot10^6$ quoted by Trudgian [Trudgian2014, (1.2)]. The bound proved below is far weaker:

| $T$ | $50$ | $100$ | $500$ | $1000$ | $10^4$ | $5\cdot10^4$ |
|---|---|---|---|---|---|---|
| $S(T)$ | $+0.577$ | $-0.002$ | $-0.587$ | $+0.384$ | $-0.965$ | $+0.173$ |
| Theorem 3 bound | $44.6$ | $48.8$ | $59.0$ | $63.5$ | $78.4$ | $88.9$ |
| Trudgian, Theorem 1 | $3.26$ | $3.38$ | $3.64$ | $3.75$ | $4.08$ | $4.31$ |

The proof of Theorem 3 counts the zeros $q(T)$ of $\sigma\mapsto\Re\zeta(\sigma+iT)$ on $[\frac12,2]$. Jensen's formula gives $q(100)\le47.3$ and $q(1000)\le62.0$; the actual values are $q(100)=q(1000)=0$.

**4. Sums over zeros.** Proposition 6 predicts that $\sum_{0<\gamma\le T}1/\gamma-\frac1{4\pi}\log^2\frac T{2\pi}$ tends to a constant:

| $T$ | $100$ | $1000$ | $10^4$ | $74000$ |
|---|---|---|---|---|
| $\sum_{0<\gamma\le T}1/\gamma$ | $0.592244$ | $2.028657$ | $4.308035$ | $6.975382$ |
| difference | $-0.017154$ | $-0.016776$ | $-0.017256$ | $-0.017155$ |

The tail sum $\sum_{T<\gamma\le\gamma_{100000}}\gamma^{-2}$ is $5.9734\cdot10^{-3}$ at $T=100$ and $9.4360\cdot10^{-4}$ at $T=1000$. The main terms of Proposition 6(b), taken between $T$ and $\gamma_{100000}$, give $5.9738\cdot10^{-3}$ and $9.4399\cdot10^{-4}$. With $\delta=0$ the partial sums of $\sum\gamma^{-1-\delta}$ grow from $2.03$ (to $T=1000$) to $6.99$ (to $T=74921$). With $\delta=\frac12$ they grow only from $0.177$ to $0.235$.

## Definitions

Throughout, $s=\sigma+it$, $\rho=\beta+i\gamma$ runs over the nontrivial zeros of $\zeta$ (those with $0<\beta<1$) with multiplicity, and an *ordinate* is a number $\gamma$ with $\zeta(\beta+i\gamma)=0$ for some $0<\beta<1$.

**The completed function.** With $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$, put
$$\xi(s)=\tfrac12s(s-1)\Gamma_{\mathbb R}(s)\zeta(s).$$

**Continuous argument.** If $w:[a,b]\to\mathbb C\setminus\{0\}$ is continuous, there is a continuous $\alpha:[a,b]\to\mathbb R$ with $w(u)=\lvert w(u)\rvert e^{i\alpha(u)}$, unique up to adding a constant in $2\pi\mathbb Z$. The *change of argument* is $\Delta\arg w=\alpha(b)-\alpha(a)$. For a path $C$ and a function $f$ that is continuous and nonzero on $C$, $\Delta_C\arg f$ is the change of argument of $f$ along a parametrization of $C$. It is additive over products, $\Delta\arg(fg)=\Delta\arg f+\Delta\arg g$, and over concatenation of paths. If $F$ is a continuous logarithm of $f$ on $C$ ($e^F=f$), then $\Delta_C\arg f=\Im F(\text{end})-\Im F(\text{start})$. If $f$ is holomorphic near a piecewise smooth $C$, then $\Delta_C\arg f=\Im\int_Cf'/f$.

**The three counting functions.** For $T>0$ that is not an ordinate,

- $N(T)$ is the number of nontrivial zeros with $0<\gamma<T$, counted with multiplicity;
- $\theta(T)=\Im\log\Gamma\bigl(\tfrac14+\tfrac{iT}2\bigr)-\tfrac T2\log\pi$, where $\log\Gamma$ is the holomorphic logarithm of $\Gamma$ on $\mathbb C\setminus(-\infty,0]$ that is real on $(0,\infty)$ ([Stirling page, Theorem 3](02-stirling-in-a-sector.md#theorem-3-stirlings-formula-on-the-slit-plane)); $\theta$ is defined for every real $T$;
- $S(T)=\frac1\pi\Delta_L\arg\zeta$, where $L$ is the polygonal path $2\to2+iT\to\frac12+iT$.

The path $L$ meets no zero or pole of $\zeta$: on $\Re s=2$ the Euler product does not vanish, and the horizontal segment would contain a zero only if $T$ were an ordinate. So $S(T)$ is well defined, and it is the continuous argument of $\zeta(\frac12+iT)$ normalized by $\arg\zeta(2)=0$. At an ordinate one may set $N$ and $S$ equal to the average of their one-sided limits; nothing below depends on this convention.

**Inputs consumed.** Each is proved elsewhere in the book or in the pinned Mathlib.

- **(I1) Continuation, functional equation, trivial zeros.** $(s-1)\zeta(s)$ is entire with value $1$ at $s=1$; $\Lambda_\zeta(s)=\Gamma_{\mathbb R}(s)\zeta(s)$ satisfies $\Lambda_\zeta(1-s)=\Lambda_\zeta(s)$; $\zeta(s)\ne0$ for $\Re s\ge1$; $\zeta(-2k)=0$ for $k\ge1$; and $\zeta(\overline s)=\overline{\zeta(s)}$. [Chapter 2, Definition 2.2](02-functional-equations-and-primitive-characters.md#232-archimedean-gamma-factors-and-completed-l-functions); pinned Mathlib `completedRiemannZeta_one_sub` (`NumberTheory/LSeries/RiemannZeta.lean:106`), `riemannZeta_neg_two_mul_nat_add_one` (`:173`), `riemannZeta_conj` (`NumberTheory/Harmonic/ZetaAsymp.lean:458`) [Lean].
- **(I2) Where the zeros are.** The zeros of $\zeta$ with $\Re s\le0$ are $-2,-4,\ldots$; every other zero is nontrivial; nontrivial zeros and their orders are symmetric under $\rho\mapsto\overline\rho$ and $\rho\mapsto1-\rho$. [Lemma 0 of the explicit-formula page](04-truncated-explicit-formula-pnt.md#lemma-0-where-the-zeros-are) [Expository].
- **(I3) Growth.** For $\Re s>0$, $s\ne1$: $\lvert\zeta(s)\rvert\le1+1/\lvert s-1\rvert+\lvert s\rvert(1+1/\Re s)$. [Lemma 4.10.15](04-auxiliary-prime-pairs-and-host-fields.md#4109-uniform-polynomial-growth-in-the-half-plane-lfunction_polynomial_growth-and-exlf_growth) [Lean, read].
- **(I4) Stirling.** For $\Re z\ge0$, $z\ne0$: $\log\Gamma(z)=(z-\frac12)\operatorname{Log}z-z+\frac12\log2\pi+\mu(z)$ with $\lvert\mu(z)\rvert\le1/(4\lvert z\rvert)$. This is [Corollary 4 of the Stirling page](02-stirling-in-a-sector.md#corollary-4-the-uniform-o1s-remainder-in-a-sector) with $\delta=\pi/2$ [Expository].
- **(I5) Jensen's inner count.** If $g$ is holomorphic near $\lvert z-c\rvert\le R$, has no zeros on $\lvert z-c\rvert=R$, $g(c)\ne0$, and $\lvert g\rvert\le M$ on that circle, then for $0<r<R$ the number of zeros of $g$ in $\lvert z-c\rvert\le r$, with multiplicity, is at most $\log(M/\lvert g(c)\rvert)/\log(R/r)$. [Jensen page, inner count](DISK_JENSEN_FORMULA_AND_ZERO_COUNT_TEXTBOOK_EN.md#the-disk-formula-and-the-inner-count) (translated to centre $c$) [Expository].
- **(I6) The alternating series and $\zeta(2)$.** For $\Re s>0$ the series $\eta(s)=\sum_{n\ge1}(-1)^{n-1}n^{-s}$ converges and $\eta(s)=(1-2^{1-s})\zeta(s)$, as used in the [first control of the Landau-oscillation page](03-landau-oscillation.md#controls-what-fails-without-positivity) [Montgomery–Vaughan, Ch. 1, p. 16, Paper]. Also $\zeta(2)=\pi^2/6$: pinned `riemannZeta_two` (`NumberTheory/LSeries/HurwitzZetaValues.lean:226`) [Lean].

## Lemmas

### Lemma A (the argument principle on a rectangle)

**Lemma A.** Let $Q=[a,b]\times[c,d]$ be a closed rectangle and $f$ holomorphic on an open set containing $Q$, with no zeros on $\partial Q$. Then $f$ has finitely many zeros in the interior of $Q$, and the sum of their orders is $\frac1{2\pi}\Delta_{\partial Q}\arg f$, the boundary traversed counterclockwise once.

*Proof.* If $f$ vanished identically on the component containing $Q$ it would vanish on $\partial Q$, so its zeros in $Q$ are isolated and, by compactness, finite: $\rho_1,\ldots,\rho_k$ with orders $m_j$, all interior. The finite stripping lemma used on the [Jensen page](DISK_JENSEN_FORMULA_AND_ZERO_COUNT_TEXTBOOK_EN.md#lemmas) writes $f=q\prod_j(s-\rho_j)^{m_j}$ with $q$ holomorphic and zero-free on $Q$. The zero set of $q$ is closed and misses the compact $Q$, so $q$ is zero-free on an open rectangle $Q_\varepsilon\supset Q$. On the convex set $Q_\varepsilon$ the holomorphic function $q'/q$ has a primitive, so $\oint_{\partial Q}q'/q=0$. For an interior point $\rho$, $\oint_{\partial Q}ds/(s-\rho)=2\pi i$. Hence $\oint_{\partial Q}f'/f=2\pi i\sum_jm_j$, and taking imaginary parts gives the claim. $\square$ [Expository]

The disk version is the [argument principle on a disk](04-rouche-boundary-perturbation.md#the-argument-principle-on-a-disk); the rectangle is needed because the count is taken by height.

### Lemma B (the completed function)

**Lemma B.** (a) $\xi$ is entire, $\xi(s)=\xi(1-s)$, $\xi(\overline s)=\overline{\xi(s)}$, and $\xi(0)=\xi(1)=\frac12$.
(b) The zeros of $\xi$ are exactly the nontrivial zeros of $\zeta$, with the same orders.
(c) $\xi(\sigma)>0$ for every real $\sigma$.

*Proof.* (a) Write $\xi(s)=\pi^{-s/2}\Gamma(\frac s2+1)\cdot(s-1)\zeta(s)$, using $\frac s2\Gamma(\frac s2)=\Gamma(\frac s2+1)$. The second factor is entire by (I1). The first is holomorphic except for simple poles at $s=-2,-4,\ldots$, where $(s-1)\zeta(s)$ vanishes by (I1). So $\xi$ is entire. The symmetry $s(s-1)=(1-s)(-s)$ and $\Lambda_\zeta(1-s)=\Lambda_\zeta(s)$ give $\xi(1-s)=\xi(s)$. Conjugation symmetry follows from that of $\zeta$ and of $\Gamma$. At $s=1$, $\Gamma_{\mathbb R}(1)=\pi^{-1/2}\Gamma(\frac12)=1$ and $(s-1)\zeta(s)\to1$, so $\xi(1)=\frac12$, and $\xi(0)=\xi(1)$.

(b) In the strip $0<\Re s<1$ the factor $\frac12s(s-1)\Gamma_{\mathbb R}(s)$ is holomorphic and nonzero, so $\xi$ and $\zeta$ have the same zeros with the same orders there. For $\Re s\ge1$: $\zeta(s)\ne0$ for $s\ne1$, the other factors are nonzero, and $\xi(1)=\frac12$. For $\Re s\le0$ use $\xi(s)=\xi(1-s)$.

(c) $\xi$ is real on $\mathbb R$ by (a). For $0<\sigma<1$, group the alternating series in pairs: $\eta(\sigma)=\sum_{k\ge1}\bigl((2k-1)^{-\sigma}-(2k)^{-\sigma}\bigr)>0$. Since $1-2^{1-\sigma}<0$, (I6) gives $\zeta(\sigma)<0$. There $\frac12\sigma(\sigma-1)<0$ and $\Gamma_{\mathbb R}(\sigma)>0$, so $\xi(\sigma)>0$. For $\sigma>1$ every factor is positive. With $\xi(0)=\xi(1)=\frac12$ and $\xi(\sigma)=\xi(1-\sigma)$, $\xi>0$ on all of $\mathbb R$. $\square$ [Expository]

### Lemma C (the Gamma term)

**Lemma C.** For every $T>0$,
$$\theta(T)=\frac T2\log\frac T{2\pi}-\frac T2-\frac\pi8+E(T),\qquad\lvert E(T)\rvert\le\frac{11}{16T}.$$

*Proof.* Put $z=\frac14+\frac{iT}2$, so $\Re z>0$, $\lvert z\rvert\ge T/2$, $\operatorname{Arg}z=\frac\pi2-\arctan\frac1{2T}$ and $\log\lvert z\rvert=\log\frac T2+\frac12\log\bigl(1+\frac1{4T^2}\bigr)$. With $z-\frac12=-\frac14+\frac{iT}2$,
$$\Im\Bigl(\bigl(z-\tfrac12\bigr)\operatorname{Log}z-z\Bigr)=-\tfrac14\operatorname{Arg}z+\tfrac T2\log\lvert z\rvert-\tfrac T2 .$$
By (I4), $\Im\log\Gamma(z)$ is this plus $\Im\mu(z)$, with $\lvert\mu(z)\rvert\le1/(4\lvert z\rvert)\le1/(2T)$. Subtracting $\frac T2\log\pi$,
$$E(T)=\frac T4\log\Bigl(1+\frac1{4T^2}\Bigr)+\frac14\arctan\frac1{2T}+\Im\mu(z).$$
Using $\log(1+u)\le u$ and $\arctan u\le u$, $\lvert E(T)\rvert\le\frac1{16T}+\frac1{8T}+\frac1{2T}=\frac{11}{16T}$. $\square$ [Expository]

Using [Theorem 5 of the Stirling page](02-stirling-in-a-sector.md#theorem-5-the-second-term-112s) instead, $\mu(z)=\frac1{12z}+O(\lvert z\rvert^{-2})$, and $\Im\frac1{12z}=-\frac1{6T}+O(T^{-3})$. The three terms then combine to $E(T)=\frac1{48T}+O(T^{-2})$. The script finds $48T\,E(T)=1.000585,\ 1.0000058,\ 1.00000007$ at $T=10,100,1000$. [Checked]

### Lemma D (the right edge)

**Lemma D.** For every real $t$, $\Re\zeta(2+it)\ge2-\frac{\pi^2}6>0.355$.

*Proof.* $\Re\zeta(2+it)=1+\sum_{n\ge2}n^{-2}\cos(t\log n)\ge1-\sum_{n\ge2}n^{-2}=2-\zeta(2)$, and $\zeta(2)=\pi^2/6$ by (I6). $\square$ [Expository]

### Lemma E (argument and sign changes of the real part)

**Lemma E.** Let $w:[a,b]\to\mathbb C\setminus\{0\}$ be continuous, and suppose $\Re w$ vanishes at no more than $q$ points of $[a,b]$. Then $\lvert\Delta\arg w\rvert\le(q+1)\pi$.

*Proof.* The zeros $u_1<\cdots<u_k$ of $\Re w$ ($k\le q$) cut $[a,b]$ into $k+1$ closed intervals. On the interior of each, $\Re w$ has no zero and so, by the intermediate value theorem, a constant sign. Hence on the closed interval $w$ lies in a closed half-plane $\{\pm\Re w\ge0\}$ with $0$ removed. There the principal argument, or the principal argument of $-w$, is continuous with values in $[-\frac\pi2,\frac\pi2]$. It differs from the lift $\alpha$ by a constant, so $\alpha$ varies by at most $\pi$ on that interval. Adding over the $k+1$ intervals gives the claim. $\square$ [Expository]

### Lemma F (Jensen controls the sign changes)

**Lemma F.** Let $T\ge2$, and let $q(T)$ be the number of $\sigma\in[\frac12,2]$ with $\Re\zeta(\sigma+iT)=0$. Then
$$q(T)\le\frac{\log\bigl((5T+23.75)/(2-\pi^2/6)\bigr)}{\log(7/6)}.$$

*Proof.* Put $g(z)=\frac12\bigl(\zeta(z+iT)+\zeta(z-iT)\bigr)$. It is holomorphic except at $z=1\pm iT$. For real $\sigma$, (I1) gives $\zeta(\sigma-iT)=\overline{\zeta(\sigma+iT)}$, so $g(\sigma)=\Re\zeta(\sigma+iT)$. Hence every point counted by $q(T)$ is a zero of $g$ in the closed disk $\lvert z-2\rvert\le\frac32$.

The disk $D=\{\lvert z-2\rvert\le\frac74\}$ does not contain $1\pm iT$, because $\lvert2-(1\pm iT)\rvert=\sqrt{1+T^2}>\frac74$. For $z\in D$ and $w=z\pm iT$ we have $\Re w\ge\frac14$, $\lvert w-1\rvert\ge\lvert\Im w\rvert\ge T-\frac74\ge\frac14$ and $\lvert w\rvert\le\lvert z\rvert+T\le\frac{15}4+T$. By (I3),
$$\lvert\zeta(w)\rvert\le1+4+5\bigl(T+\tfrac{15}4\bigr)=5T+23.75,$$
so $\lvert g\rvert\le M:=5T+23.75$ on $D$. At the centre, $g(2)=\Re\zeta(2+iT)\ge2-\pi^2/6>0$ by Lemma D.

The zeros of $g$ in $D$ are finitely many, so all but finitely many radii $R\in(\frac32,\frac74]$ have no zero on $\lvert z-2\rvert=R$. For each such $R$, (I5) with $r=\frac32$ gives
$$q(T)\le\frac{\log(M/g(2))}{\log(2R/3)}.$$
Let $R$ increase to $\frac74$ through such radii. $\square$ [Expository]

## Theorems and proofs

### Theorem 1 (the exact counting identity)

**Theorem 1.** For every $T>0$ that is not an ordinate,
$$N(T)=\frac{\theta(T)}\pi+1+S(T).$$

*Proof.* Let $Q=[-1,2]\times[0,T]$. By Lemma B(b), the zeros of $\xi$ in the interior of $Q$ are the nontrivial zeros with $0<\gamma<T$, since all of them have $0<\beta<1$. On $\partial Q$ there is no zero: the bottom edge is real (Lemma B(c)), the vertical edges lie in $\Re s\le0$ or $\Re s\ge1$ (Lemma B(b) and (I2)), and the top edge is at a height that is not an ordinate. Lemma A gives $2\pi N(T)=\Delta_{\partial Q}\arg\xi$.

*The bottom edge.* $\xi$ is real and positive there, so its argument does not change.

*Halving.* Let $P_1$ be the path $2\to2+iT\to\frac12+iT$ and $P_2$ the path $\frac12+iT\to-1+iT\to-1$. Together with the bottom edge they make up $\partial Q$. The map $\phi(s)=1-\overline s$ carries the reversed path of $P_1$, namely $\frac12+iT\to2+iT\to2$, onto $P_2$ point by point. By Lemma B(a), $\xi(\phi(s))=\xi(\overline s)=\overline{\xi(s)}$. If $\alpha$ is a continuous argument of $\xi$ along $P_1$, then $-\alpha$, read backwards, is a continuous argument of $\xi$ along $P_2$. Reversal and conjugation each change the sign of the total change, so $\Delta_{P_2}\arg\xi=\Delta_{P_1}\arg\xi$. Hence $\pi N(T)=\Delta_{P_1}\arg\xi$.

*The factors along $P_1$.* On $P_1$ we have $\Re s\ge\frac12$ and every factor of $\xi$ is nonzero. The constant $\frac12$ contributes nothing.

- $s$ stays in $\Re s>0$, where the principal argument is continuous. It moves from $0$ to $\operatorname{Arg}(\frac12+iT)=\frac\pi2-\arctan\frac1{2T}$.
- $s-1$ stays in $\{\Re w>0\}\cup\{\Im w>0\}$, which misses $(-\infty,0]$. Its principal argument moves from $0$ to $\operatorname{Arg}(-\frac12+iT)=\frac\pi2+\arctan\frac1{2T}$.
- $\pi^{-s/2}=e^{-(s/2)\log\pi}$ has the continuous logarithm $-\frac s2\log\pi$, whose imaginary part moves from $0$ to $-\frac T2\log\pi$.
- $\Gamma(s/2)$: the points $s/2$ stay in $\Re z>0$, where $\log\Gamma$ is a holomorphic logarithm that is real at $s/2=1$. Its imaginary part moves from $0$ to $\Im\log\Gamma(\frac14+\frac{iT}2)$.
- $\zeta$ contributes $\Delta_L\arg\zeta=\pi S(T)$ by definition, since $P_1=L$.

The two arctangents cancel, and the sum is $\pi N(T)=\pi+\theta(T)+\pi S(T)$. $\square$ [Expository]

Von Mangoldt's 1905 paper begins with the same halving: $2\pi N$ is twice the increase of $\Im\log\xi$ along two segments [Mangoldt1905, §1, p. 2].

### Theorem 2 (the Riemann–von Mangoldt formula)

**Theorem 2.** For every $T>0$ that is not an ordinate,
$$N(T)=\frac T{2\pi}\log\frac T{2\pi e}+\frac78+S(T)+\frac{E(T)}\pi,\qquad\Bigl\lvert\frac{E(T)}\pi\Bigr\rvert\le\frac{11}{16\pi T}<\frac{0.22}T.$$

*Proof.* Insert Lemma C into Theorem 1: $\frac1\pi\bigl(\frac T2\log\frac T{2\pi}-\frac T2-\frac\pi8\bigr)+1=\frac T{2\pi}\log\frac T{2\pi e}+\frac78$. $\square$ [Expository]

### Theorem 3 (Backlund's bound for $S(T)$)

**Theorem 3.** For $T\ge2$ not an ordinate,
$$\lvert S(T)\rvert<\frac32+q(T)\le\frac32+\frac{\log\bigl((5T+23.75)/(2-\pi^2/6)\bigr)}{\log(7/6)}.$$
In particular $\lvert S(T)\rvert\le6.49\log T+26.6$ for $T\ge2$.

*Proof.* Split $L$ into the vertical segment $V:2\to2+iT$ and the horizontal segment $H:2+iT\to\frac12+iT$. On $V$, $\Re\zeta>0$ by Lemma D, so the principal argument is a continuous argument there, starting at $\operatorname{Arg}\zeta(2)=0$. Hence $\lvert\Delta_V\arg\zeta\rvert=\lvert\operatorname{Arg}\zeta(2+iT)\rvert<\frac\pi2$. On $H$, apply Lemma E to $w(\sigma)=\zeta(\sigma+iT)$, $\sigma$ running from $2$ down to $\frac12$. It gives $\lvert\Delta_H\arg\zeta\rvert\le(q(T)+1)\pi$. Then $\pi\lvert S(T)\rvert<\frac\pi2+(q(T)+1)\pi$, and Lemma F bounds $q(T)$.

For the numerical form: $1/\log(7/6)<6.4872$ and $1/(2-\pi^2/6)<2.8164$, so $(5T+23.75)/(2-\pi^2/6)\le14.09T+66.9\le47.6\,T$ for $T\ge2$. Hence $\lvert S(T)\rvert\le\frac32+6.4872(\log T+\log47.6)\le6.49\log T+26.6$. $\square$ [Expository]

The constant $6.49$ is about sixty times Trudgian's $0.111$ [Trudgian2014, Theorem 1]. The loss comes from the crude growth bound (I3) on a disk that reaches $\Re s=\frac14$ and from the ratio $7/6$ of the radii. Backlund's 1918 paper and its successors choose the disks and the convexity bounds more carefully. Only the order $\log T$ matters below.

### Corollary 4 (short windows and the size of $N(T)$)

**Corollary 4.** (a) For $T\ge3$, the number of nontrivial zeros with $T\le\gamma\le T+1$ is at most $13.3\log(T+2)+54$.
(b) For $T\ge2$ not an ordinate, $\bigl\lvert N(T)-\frac T{2\pi}\log\frac T{2\pi e}\bigr\rvert\le6.49\log T+28$. In particular $N(T)\sim\frac T{2\pi}\log T$, and $\zeta$ has infinitely many nontrivial zeros.

*Proof.* (b) is Theorems 2 and 3 together with $\frac78+0.22/T<1.4$.
(a) Choose non-ordinates $T_1\in[T-\frac12,T)$ and $T_2\in(T+1,T+\frac32]$, which is possible because ordinates in a bounded interval are finite. The zeros in question number at most $N(T_2)-N(T_1)$. By Theorem 2,
$$N(T_2)-N(T_1)=\int_{T_1}^{T_2}\frac1{2\pi}\log\frac t{2\pi}\,dt+S(T_2)-S(T_1)+\frac{E(T_2)-E(T_1)}\pi .$$
The integral is at most $\frac2{2\pi}\log(T+2)$. Since $T_1,T_2\ge2$, Theorem 3 bounds each $\lvert S(T_i)\rvert$ by $6.49\log(T+2)+26.6$, and each $\lvert E(T_i)/\pi\rvert$ is below $0.22$. The total is at most $(\frac1\pi+12.98)\log(T+2)+53.7\le13.3\log(T+2)+54$. $\square$ [Expository]

### Corollary 5 (which series over zeros converge)

**Corollary 5.** (a) For every $\delta>0$, $\sum_\rho\lvert\gamma\rvert^{-1-\delta}<\infty$, hence $\sum_\rho\lvert\rho\rvert^{-1-\delta}<\infty$.
(b) $\sum_\rho1/\lvert\rho\rvert=\infty$.
(c) For $y>1$ the series $\sum_\rho y^\rho/(\rho(\rho-1))$ converges absolutely, and the zeros with $\lvert\gamma\rvert>T$ contribute at most $y\sum_{\lvert\gamma\rvert>T}\gamma^{-2}$ in absolute value.

*Proof.* By (I2) the zeros are symmetric under $\rho\mapsto\overline\rho$, and none is real by Lemma B. So it suffices to sum over $\gamma>0$.
(a) Finitely many zeros have $0<\gamma<3$: they are zeros of the entire function $\xi\not\equiv0$ in a compact rectangle. For an integer $k\ge3$, Corollary 4(a) bounds the number of zeros with $k\le\gamma\le k+1$ by $13.3\log(k+2)+54$, and each contributes at most $k^{-1-\delta}$. The series $\sum_k(13.3\log(k+2)+54)k^{-1-\delta}$ converges. Finally $\lvert\rho\rvert\ge\lvert\gamma\rvert$.
(b) For $\gamma\ge1$, $\lvert\rho\rvert\le\beta+\gamma\le2\gamma$. For $T\ge2$ not an ordinate, the zeros with $1\le\gamma<T$ contribute at least $\frac12\sum_{1\le\gamma<T}\gamma^{-1}\ge(N(T)-N(1))/(2T)$. By Corollary 4(b) this is at least $\frac1{4\pi}\log\frac T{2\pi e}-(6.49\log T+28+N(1))/(2T)$, which tends to infinity.
(c) $\lvert\rho\rvert\ge\lvert\gamma\rvert$ and $\lvert\rho-1\rvert\ge\lvert\gamma\rvert$, so $\lvert y^\rho/(\rho(\rho-1))\rvert\le y^\beta\gamma^{-2}\le y\gamma^{-2}$. Apply (a) with $\delta=1$. $\square$ [Expository]

Part (b) shows that the exponent in (a) cannot be lowered to $1$. This is why the sharp explicit formula for $\psi(x)$, whose terms are $x^\rho/\rho$, must be truncated and does not converge absolutely, while the Riesz-smoothed formula for $G(y)$ does.

### Proposition 6 (the sums used for truncation)

**Proposition 6.** There is a constant $C_\zeta$ such that for every $T\ge2$ that is not an ordinate:

(a) $\displaystyle\sum_{0<\gamma\le T}\frac1\gamma=\frac1{4\pi}\log^2\frac T{2\pi}+C_\zeta+r_1(T)$, with $\lvert r_1(T)\rvert\le\dfrac{13\log T+61}T$;

(b) $\displaystyle\sum_{\gamma>T}\frac1{\gamma^2}=\frac{\log(T/2\pi)+1}{2\pi T}+r_2(T)$, with $\lvert r_2(T)\rvert\le\dfrac{13\log T+57}{T^2}$.

Consequently $\sum_{\lvert\gamma\rvert\le T}1/\lvert\rho\rvert\le\frac1{2\pi}\log^2\frac T{2\pi}+2C_\zeta+2(13\log T+61)/T$ and $\sum_{\lvert\gamma\rvert>T}1/\lvert\rho(\rho-1)\rvert\le\frac{\log(T/2\pi)+1}{\pi T}+2(13\log T+57)/T^2$.

*Proof.* Let $N_0(t)=\frac t{2\pi}\log\frac t{2\pi e}+\frac78$ and $R(t)=N(t)-N_0(t)$ at non-ordinates. By Theorems 2 and 3, $\lvert R(t)\rvert\le B(t):=6.49\log t+26.82$ for $t\ge2$. Choose $a\in(0,1]$ below every positive ordinate; this is possible because there are finitely many zeros with $0<\gamma\le1$ and none with $\gamma=0$. On $[a,2]$, $R$ is bounded, since $N$ is bounded there and $N_0$ is continuous.

(a) Since $N$ is a step function with $N(a)=0$, summation by parts gives
$$\sum_{0<\gamma\le T}\frac1\gamma=\int_{(a,T]}\frac{dN(t)}t=\frac{N(T)}T+\int_a^T\frac{N(t)}{t^2}\,dt .$$
For the smooth part, $N_0(t)/t^2=\frac1{2\pi t}\bigl(\log\frac t{2\pi}-1\bigr)+\frac7{8t^2}$, and a direct computation gives
$$\frac{N_0(T)}T+\int_a^T\frac{N_0(t)}{t^2}\,dt=\frac1{4\pi}\log^2\frac T{2\pi}+c_a,\qquad c_a=\frac1{2\pi}\Bigl(\log\frac a{2\pi}-1\Bigr)-\frac1{4\pi}\log^2\frac a{2\pi}+\frac7{8a}.$$
All terms containing $T$ other than $\frac1{4\pi}\log^2\frac T{2\pi}$ cancel. The rest is
$$\frac{R(T)}T+\int_a^T\frac{R(t)}{t^2}\,dt=\int_a^\infty\frac{R(t)}{t^2}\,dt+r_1(T),\qquad r_1(T)=\frac{R(T)}T-\int_T^\infty\frac{R(t)}{t^2}\,dt,$$
where the integral over $[a,\infty)$ converges absolutely because $B(t)/t^2$ is integrable. Put $C_\zeta=c_a+\int_a^\infty R(t)t^{-2}dt$. It does not depend on $a$, because the left side does not. Finally $\lvert r_1(T)\rvert\le B(T)/T+\int_T^\infty B(t)t^{-2}dt=(12.98\log T+60.13)/T$.

(b) In the same way, with $N(t)/t^2\to0$,
$$\sum_{\gamma>T}\frac1{\gamma^2}=\int_{(T,\infty)}\frac{dN(t)}{t^2}=-\frac{N(T)}{T^2}+2\int_T^\infty\frac{N(t)}{t^3}\,dt .$$
For $N_0$ the right side equals $\frac{\log(T/2\pi)+1}{2\pi T}$ exactly, using $\int_T^\infty t^{-2}\log\frac t{2\pi}\,dt=\bigl(\log\frac T{2\pi}+1\bigr)/T$. For $R$ it is at most $B(T)/T^2+2\int_T^\infty B(t)t^{-3}dt=(12.98\log T+56.89)/T^2$ in absolute value.

The consequences follow from $\lvert\rho\rvert\ge\lvert\gamma\rvert$, $\lvert\rho(\rho-1)\rvert\ge\gamma^2$ and the symmetry $\gamma\mapsto-\gamma$. $\square$ [Expository]

The script estimates $C_\zeta\approx-0.0172$ from the table (Example 4). This value assumes that the table lists every zero up to its last ordinate, which is the content of the large-scale verifications of the Riemann hypothesis [Community]. The page uses only the existence of $C_\zeta$.

## What the zero sums of Chapter 3 take from this page

- **The Riesz-smoothed formula.** The formula for $G(y)$ on the [Landau-oscillation page](03-landau-oscillation.md#examples) is stated there without proof and used as a numerical check. Corollary 5(c) makes its zero sum absolutely convergent. Proposition 6 bounds the zeros above height $T$ by $y\bigl(\frac{\log(T/2\pi)+1}{\pi T}+2\frac{13\log T+57}{T^2}\bigr)$. On the Riemann hypothesis the factor $y$ becomes $y^{1/2}$, which is the normalization of the residuals quoted there.
- **The sharp truncated formula.** Theorem B of the [explicit-formula page](04-truncated-explicit-formula-pnt.md#theorem-b-truncated-explicit-formula) uses the window count [Lemma 4(a)](04-truncated-explicit-formula-pnt.md#lemma-4-sums-over-zeros), $\#\{T\le\lvert\gamma\rvert\le T+1\}\le2A_1\log(T+1)$, and Lemma 4(b), $\sum_{\lvert\gamma\rvert\le T}1/\lvert\rho\rvert\le A_2\log^2(T+3)$, with constants that are not computed. Corollary 4(a) and Proposition 6(a) are explicit versions, and Proposition 6(a) identifies the leading coefficient $\frac1{2\pi}$ of $\log^2T$. The published proof of that page's Lemma 4 is local. It counts the zeros in one disk by the [local Landau expansion](04-auxiliary-prime-pairs-and-host-fields.md#4883-definitions-and-the-local-disc-lemma), which also yields the partial-fraction formula for $\zeta'/\zeta$ in [Lemma 3](04-truncated-explicit-formula-pnt.md#lemma-3-local-zero-count-and-partial-fractions). The route here is global: it subtracts two values of an asymptotic formula. It gives the count and the constants but no information about $\zeta'/\zeta$, so it does not replace that page's Lemma 3.

## Anti-controls: what fails without the Jensen control

The proof of Theorem 3 spends exactly one estimate: the number of sign changes of $\Re\zeta$ on a horizontal segment of fixed length is bounded by $\log(\max\lvert g\rvert/\lvert g(\text{centre})\rvert)$, and this is $O(\log T)$ for $\zeta$. The following functions keep everything else and lose this bound. All numbers are from `check.py`. [Checked]

1. **Exponential oscillation.** Let $f_n(z)=e^{inz}$. On $[\frac12,2]$ the real part $\cos(n\sigma)$ vanishes $4,48,478$ times for $n=10,100,1000$, and the argument changes by $\frac32n=15,150,1500$. The centre value $\lvert f_n(2)\rvert=1$ is as good as Lemma D, but $\max_{\lvert z-2\rvert\le7/4}\lvert f_n\rvert=e^{7n/4}$, so the ratio in Lemma F is $e^{7n/4}$ rather than a power of $n$. Jensen still holds, with bounds $113.5,\ 1135,\ 11352$, but it no longer gives a bounded count. The number of sign changes, and the argument change, are unbounded in $n$.
2. **One entire function at increasing heights.** Let $F(s)=e^{s^2}$. Then $\Re F(\sigma+iT)=e^{\sigma^2-T^2}\cos(2\sigma T)$ has $10,95,955$ sign changes on $[\frac12,2]$ at $T=10,100,1000$, and $\arg F$ changes by exactly $3T$ along the segment. Here $g(z)=e^{z^2-T^2}\cos(2zT)$ and $\log(\max_D\lvert g\rvert/\lvert g(2)\rvert)\le\frac72T+10.1-\log\lvert\cos4T\rvert$ grows linearly in $T$. The analogue of $S(T)$ for $F$ is of order $T$, not $\log T$. For $\zeta$ the same ratio is at most $(5T+23.75)/0.355$, and the observed counts are $q(100)=q(1000)=0$.
3. **A centre on the critical line.** If the Jensen disk were centred at $\frac12+iT$ instead of $2+iT$, the centre value $\Re\zeta(\frac12+iT)$ would vanish at $T=\gamma_1$ and is unbounded below in logarithm near every zero. Lemma F would give nothing. Lemma D, the lower bound $2-\pi^2/6$ on $\Re s=2$, is the only place where the Dirichlet series of $\zeta$ enters the bound for $S(T)$.
4. **The exponent $1+\delta$.** Without $\delta>0$, Corollary 5(b) applies: the partial sums $\sum\gamma^{-1}$ grow like $\frac1{4\pi}\log^2T$ (Example 4), while $\sum\gamma^{-3/2}$ is nearly constant.

## Relation to the archive

The A2 archive does not contain the Riemann–von Mangoldt formula, the function $S(T)$ or Backlund's argument. A search of `src/Formalism` for `Backlund`, for the constant `7 / 8` and for an argument principle found only unrelated matches. Its zero counts are of two other kinds, and both are weaker than Corollary 4 in the critical strip. The statements below were read locally [Lean, read]; their proofs were not re-read here (R2). Paths are relative to `src/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/`.

| Archive declaration | What it counts | Relation to this page |
| --- | --- | --- |
| `ex_local` (`PNTExplLocL.lean:86–92`) | zeros of a completed Dirichlet $L$-function in the disk $B(\frac{101}{100}+it,\frac2{15})$, at most $C\log(M(\lvert t\rvert+2))$, with the partial-fraction formula for $L'/L$ | The disk analogue of Corollary 4(a), near the line $\Re s=1$ only. It is proved by the local Landau expansion, as [Lemma 3 of the explicit-formula page](04-truncated-explicit-formula-pnt.md#lemma-3-local-zero-count-and-partial-fractions) is. |
| `exbox_window` (`PNTExplBox.lean:62–69`) | zeros with $\Re\rho\ge\frac9{10}$ and $\lvert\gamma-t\rvert\le1$, at most $30C_0\log(M(\lvert t\rvert+2))$ | Covers the window by $15$ disks. It supplies the hypothesis `hwin` of `ZeroSum` (`DeuringHeilbronnM.lean:92–103`), which is where a window count enters the archive's prime number theorem. |
| `Count0`, `Count1` (`PNTDensSt.lean:89–104`), produced by `zero_count_first` (`ZeroCountFirst.lean:90`) and `zero_count_second` (`SecondBlockCount.lean:87`); combined in `log_density_bound` (`PNTDens.lean:19`) into `LogDensityM` (`DeuringHeilbronnM.lean:77–82`) | zeros with $\Re\rho\ge\sigma\ge\frac12$, $\lvert\gamma\rvert\le T$, pairwise $1$-separated in height: at most $C(MT)^{24(1-\sigma)}\log^{10}(MT)$ | A zero-density estimate. At $\sigma=\frac12$ it gives $C(MT)^{12}\log^{10}(MT)$, far weaker than $N(T)\ll T\log T$; its strength is the decay as $\sigma\to1$. Consumed by `PNTFinal.lean:18`. |
| `trivial_bound` (`PNTDensSpace.lean:140`) | $1$-separated zeros of all characters modulo $M$ with $\lvert\gamma\rvert\le T$: at most $3MT$ | The separated analogue of $N(T)\ll T\log T$. Separation removes the factor $\log T$, and the window count `hwin` puts it back. |

So the archive never needs $N(T)$ itself. Its explicit formula keeps only zeros near $\Re s=1$, as the [explicit-formula page](04-truncated-explicit-formula-pnt.md#relation-to-the-archives-route) explains. The main theorems of this page have no archive counterpart [Open], and nothing here changes the status of an archive declaration.

## Remarks

**History.** Riemann's memoir states that the number of roots of $\xi(t)=0$ with real part between $0$ and $T$ is about $\frac T{2\pi}\log\frac T{2\pi}-\frac T{2\pi}$, and sketches the contour integral of $d\log\xi$ [Riemann1859; Wilkins transcription, p. 3]. In Riemann's variable $t$ the critical line is the real axis. Von Mangoldt's 1905 paper recalls that his 1895 paper bounded the error by $0.34(\log T)^2+1.35\log T+2.58$ for $T>12$, and proves the bound $0.43200\log T+1.91662\log\log T+13.07873$ for $T>28.558$ [Mangoldt1905, p. 1]. Backlund published sharper constants in a 1914 note in the *Comptes rendus* and in *Acta Mathematica* 41 [Backlund1918]. The reduction to sign changes of $\Re\zeta$ is known under his name; Trudgian calls it "Backlund's trick" [Trudgian2014, §3, p. 4]. Trudgian's Table 1 lists the constants of von Mangoldt, Grossmann, Backlund and Rosser, and his Theorem 1 gives $\lvert S(T)\rvert\le0.111\log T+0.275\log\log T+2.450$ for $T\ge e$ [Trudgian2014, pp. 1–2]. Davenport proves the formula with an $O(\log T)$ remainder in Chapter 15, and Tao sets it as Exercise 17 of his 246B Notes 4 with the same rectangle and the functional equation [Davenport1980, Ch. 15, pp. 97–100; Tao2021, Exercise 17].

**The constant $\frac78$.** It is $1-\frac18$: the $1$ is the argument change $\pi$ of $s(s-1)$ in Theorem 1, and $-\frac18$ is the $-\frac\pi8$ of Stirling's formula at $\frac14+\frac{iT}2$.

**What is not done here.** Finer facts about $S(T)$, such as the bound for its integral and its distribution, need other tools and are not treated. The bound of Theorem 3 is not optimized.

## Sources and reading boundary

| Statement on this page | Source | Status |
| --- | --- | --- |
| Lemma A | proof here; finite stripping as on the [Jensen page](DISK_JENSEN_FORMULA_AND_ZERO_COUNT_TEXTBOOK_EN.md#lemmas) | [Expository] |
| Lemma B | (I1), (I2), (I6); [Montgomery–Vaughan, Ch. 1, p. 16] for $\eta$ | [Expository] |
| Lemma C, Theorem 2 | (I4) = Stirling page, Corollary 4; Theorem 5 there for the $1/(48T)$ remark | [Expository] |
| Lemmas D–F, Theorem 3 | (I3) = Lemma 4.10.15; (I5) = Jensen inner count; [Backlund1918] (not read directly); [Trudgian2014, Theorem 1, Table 1, (1.2)] | [Expository] |
| Theorem 1 | Lemmas A–B; [Mangoldt1905, §1, p. 2]; [Davenport1980, Ch. 15]; [Tao2021, Exercise 17] | [Expository] |
| Corollaries 4–5, Proposition 6 | Theorems 2–3 | [Expository] |
| Examples, anti-controls | `check.py` (62 assertions); Odlyzko's table `zeros1` | [Checked] computation, [Community] data |
| `ex_local`, `exbox_window`, `ZeroSum`, `Count0`, `Count1`, `LogDensityM`, `log_density_bound`, `trivial_bound` | archive A2 | [Lean, read], statements read (R2) |

Bibliographic details, retrieval dates and hashes are in the [source register](../sources/SOURCES.md#ch03-riemann-von-mangoldt-sources).

**Reading boundary.** The proofs of Lemmas A–F, Theorems 1–3, Corollaries 4–5 and Proposition 6 are complete given (I1)–(I6). We did not re-read the proofs behind (I1)–(I6); they carry the statuses of the pages and files cited.
