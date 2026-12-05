# The Hardy–Littlewood–Karamata Tauberian theorem

<a id="karamata-tauberian"></a>

> **[Expository]** Classical companion to Chapter 3 and outline node P5. It supplies the background for the phrase "a one-sided bound on a Laplace transform forces an asymptotic", and it is read alongside the published [Wiener–Ikehara companion](03-wiener-ikehara-tauberian.md), which it consumes but does not rewrite. [Sources and declaration map](../sources/SOURCES.md#ch03-karamata-tauberian-sources)

## Motivation

The Landau-window criterion of Chapter 3 takes a real, nondecreasing-in-spirit prime sum, forms its Laplace transform $\Phi(s)=\int_0^\infty g(u)e^{-su}\,du$ on $\Re s>2$, and reads information about $g$ off the poles of $\Phi$. The direction of inference there is from a *spatial* one-sided bound on $g$ to the *absence* of poles. [Chapter 3, `PoleData`](03-landau-window-criterion.md#333-abstract-laplace-pole-packages-poledata) · [Theorem 3.6](03-landau-window-criterion.md#345-the-landau-window-criterion-landau_window-lemmal-zerofree_of_rpow_window)

Tauberian theorems run the other way. They start from the behaviour of a transform at the edge of its region of convergence and conclude the behaviour of the original function at infinity. This is impossible without a side condition. The classical side condition is positivity, in the form of monotonicity of the cumulative function, and the classical conclusion is a power-law asymptotic with an explicit Gamma-function constant. The theorem below is due to Hardy and Littlewood for power series and Dirichlet series with positive coefficients, and its short proof, which rests on nothing more than the Weierstrass approximation theorem and the Gamma integral, is Karamata's. [Hardy–Littlewood 1914 · Karamata 1930, 1931](../sources/SOURCES.md#ch03-karamata-tauberian-sources)

Two features distinguish it from Wiener–Ikehara. The hypothesis is *real*: only the behaviour of the transform along the positive real axis as $s\downarrow0$ enters, with no continuity along a vertical boundary line. The conclusion is correspondingly weaker: it concerns the growth of $U$ on the scale $x^\rho$, and it cannot see an oscillation of order one in $U(x)/x^\rho$ once that oscillation has been averaged away by the Laplace kernel. Section [Examples](#examples) and the [Notes](#notes) make this boundary explicit in the case of the von Mangoldt function, where Karamata's theorem gives $\sum_{n\le y}\Lambda(n)/n\sim\log y$ but not the prime number theorem.

## Examples

**1. Counting integers.** Let $U(x)=\lfloor x\rfloor$ for $x\ge0$. The Stieltjes measure $dU$ is the unit mass at each positive integer, so for $s>0$
$$
 \omega(s)=\int_{[0,\infty)}e^{-sx}\,dU(x)=\sum_{n\ge1}e^{-sn}=\frac{1}{e^{s}-1}=\frac1s-\frac12+O(s).
$$
Thus $\omega(s)\sim 1/s$ as $s\downarrow0$. The theorem with $\rho=1$, $A=1$ predicts $U(x)\sim x/\Gamma(2)=x$, which is correct.

**2. A power-law count.** Let $U(x)=\lfloor x\rfloor^2$. The jumps are $n^2-(n-1)^2=2n-1$ at $x=n$, so
$$
 \omega(s)=\sum_{n\ge1}(2n-1)e^{-sn}=\frac{2e^{-s}}{(1-e^{-s})^2}-\frac{e^{-s}}{1-e^{-s}}\sim\frac{2}{s^{2}}.
$$
The theorem with $\rho=2$, $A=2$ predicts $U(x)\sim 2x^2/\Gamma(3)=x^2$. Note the Gamma factor: the transform constant $2$ and the spatial constant $1$ differ by $\Gamma(\rho+1)=2$.

**3. The von Mangoldt weights with the logarithmic factor.** For $x\ge0$ put
$$
 U(x)=\sum_{n\le e^{x}}\frac{\Lambda(n)}{n},
$$
a nondecreasing step function with jumps $\Lambda(n)/n\ge0$ at $x=\log n$. For $s>0$ its Laplace–Stieltjes transform is the absolutely convergent Dirichlet series
$$
 \omega(s)=\sum_{n\ge1}\frac{\Lambda(n)}{n^{1+s}}=-\frac{\zeta'(1+s)}{\zeta(1+s)}.
$$
The meromorphic continuation of $\zeta$ has a simple pole at $1$ with residue $1$, so $-\zeta'(1+s)/\zeta(1+s)=1/s+O(1)$ as $s\downarrow0$. Karamata's theorem with $\rho=1$, $A=1$ gives $U(x)\sim x$, that is
$$
 \sum_{n\le y}\frac{\Lambda(n)}{n}\sim\log y\qquad(y\to\infty).
$$
This is Mertens' estimate in asymptotic form. It uses only the pole at $s=1$ and the positivity of $\Lambda$. The Dirichlet series identity is the one recorded in the Wiener–Ikehara corollary, shifted by one. [Pole, DLMF §25.2(i)](https://dlmf.nist.gov/25.2#i) · [Wiener–Ikehara corollary](03-wiener-ikehara-tauberian.md#corollary-the-prime-number-theorem-in-chebyshev-form)

**4. A nonmonotone count for which the conclusion fails.** Let $U(x)=x+x\sin x+\cos x-1$ for $x\ge0$, so $U(0)=0$ and $dU(x)=(1+x\cos x)\,dx$. The density changes sign on every interval of length $2\pi$ beyond $x=1$, so $U$ is not monotone. Its transform is
$$
 \omega(s)=\int_0^\infty e^{-sx}(1+x\cos x)\,dx=\frac1s+\Re\frac{1}{(s-i)^2}=\frac1s+\frac{s^2-1}{(s^2+1)^2}=\frac1s-1+O(s^2),
$$
so $\omega(s)\sim1/s$. Yet $U(x)/x=1+\sin x+O(1/x)$ has lower limit $0$ and upper limit $2$. The hypothesis of the theorem holds with $\rho=1$, $A=1$, and the conclusion $U(x)\sim x$ is false. The only hypothesis violated is monotonicity.

**5. What the logarithmic weight hides.** Let $V(x)=\int_0^x e^{t}(1+\cos t)\,dt$ for $x\ge0$. Since $1+\cos t\ge0$, $V$ is nondecreasing, and
$$
 V(x)=e^{x}-1+\tfrac12\bigl(e^{x}(\cos x+\sin x)-1\bigr),\qquad e^{-x}V(x)=1+\tfrac12(\cos x+\sin x)+O(e^{-x}),
$$
which oscillates between $1-\tfrac{\sqrt2}2$ and $1+\tfrac{\sqrt2}2$. Now weight the measure $dV$ by $e^{-t}$: $U(x)=\int_0^x e^{-t}\,dV(t)=x+\sin x\sim x$, and $\int_0^\infty e^{-sx}dU(x)=1/s+s/(s^2+1)\sim1/s$. Karamata's theorem recovers $U(x)\sim x$ correctly. It says nothing about $V$. In the Dirichlet-series picture, $\int_0^\infty e^{-sx}dV(x)=\int_0^\infty e^{-(s-1)x}dU(x)$ has abscissa of convergence $1$, and the weighted transform $\omega$ records only its real-axis behaviour near $s=1$; the oscillation of $e^{-x}V(x)$ is produced by the poles at $1\pm i$, which lie on the boundary line but off the real axis. This is the same phenomenon as Example 2 of the Wiener–Ikehara companion. [Wiener–Ikehara, Example 2](03-wiener-ikehara-tauberian.md#examples)

## Definitions and theorem

Throughout, $U$ is a real nondecreasing function on $[0,\infty)$, extended by zero to $(-\infty,0)$, and taken right-continuous. The Lebesgue–Stieltjes measure $\mu=dU$ is then the positive Borel measure with $\mu([0,x])=U(x)$ for $x\ge0$; it has an atom of mass $U(0)$ at zero. For a nondecreasing $U$ which is not right-continuous, replace it by $U_+(x)=U(x+)$; the measure is unchanged, and for $x\ge h>0$ one has $U_+(x-h)\le U(x)\le U_+(x)$, so every asymptotic statement below for $U_+$ transfers to $U$ on letting $h\downarrow0$ after $x\to\infty$. In the pinned Mathlib this passage from a monotone function to a right-continuous one is `Monotone.stieltjesFunction`, and the resulting measure is `StieltjesFunction.measure` with `measure_Icc`. [Declaration map](../sources/SOURCES.md#ch03-karamata-tauberian-sources)

The **Laplace–Stieltjes transform** of $U$ is
$$
 \omega(s)=\int_{[0,\infty)}e^{-sx}\,dU(x)\qquad(s>0),
$$
and we assume throughout that it converges, that is, is finite, for every $s>0$. Since the integrand is positive, finiteness for one $s_0$ implies finiteness for all $s\ge s_0$; the assumption is that it holds for arbitrarily small $s$.

For $\rho>0$ let $\nu_\rho$ be the Borel measure on $(0,1]$ with density
$$
 \frac{d\nu_\rho}{du}=\frac{1}{\Gamma(\rho)}\Bigl(\log\frac1u\Bigr)^{\rho-1}.
$$
The substitution $u=e^{-t}$ turns $\int_{(0,1]}\phi\,d\nu_\rho$ into $\Gamma(\rho)^{-1}\int_0^\infty \phi(e^{-t})e^{-t}t^{\rho-1}\,dt$. In particular $\nu_\rho$ is a probability measure, by Euler's integral $\Gamma(\rho)=\int_0^\infty e^{-t}t^{\rho-1}\,dt$. Its density is continuous and strictly positive on $(0,1)$; it is unbounded near $u=1$ when $\rho<1$ and near $u=0$ when $\rho>1$, but integrable at both endpoints, since the total mass is one. [Euler's integral, `Real.Gamma_eq_integral`](../sources/SOURCES.md#ch03-karamata-tauberian-sources)

**Theorem (Hardy–Littlewood–Karamata, Laplace–Stieltjes form).** Let $U$ be as above, let $\rho\ge0$ and $A>0$, and suppose
$$
 \omega(s)\sim\frac{A}{s^{\rho}}\qquad(s\downarrow0).
$$
Then
$$
 U(x)\sim\frac{A}{\Gamma(\rho+1)}\,x^{\rho}\qquad(x\to\infty).
$$
If instead $\omega(s)=o(s^{-\rho})$ with $\rho>0$, then $U(x)=o(x^{\rho})$.

**Proposition (Abelian direction).** Conversely, if $U(x)\sim Bx^{\rho}$ as $x\to\infty$ with $B>0$ and $\rho\ge0$, and $\omega(s)$ converges for all $s>0$, then $\omega(s)\sim B\,\Gamma(\rho+1)\,s^{-\rho}$ as $s\downarrow0$.

The two statements together say that, *for nondecreasing $U$*, the relations $\omega(s)\sim As^{-\rho}$ at $0$ and $U(x)\sim Ax^{\rho}/\Gamma(\rho+1)$ at infinity are equivalent. Example 4 shows that the Tauberian half fails without monotonicity; the Abelian half needs no monotonicity beyond what makes $\omega$ meaningful. [Widder, Theorem 4.3 · Titchmarsh §7.51](../sources/SOURCES.md#ch03-karamata-tauberian-sources)

## Lemmas

**Lemma 1 (The transform as a Laplace integral; a crude bound).** For $s>0$,
$$
 \omega(s)=s\int_0^\infty e^{-sx}U(x)\,dx ,
$$
both sides being finite or infinite together. If $\omega(s)<\infty$ for all $s>0$, then $U(x)\le e\,\omega(1/x)$ for every $x>0$. In particular, under the hypothesis of the theorem, $U(x)=O(x^{\rho})$.

**Proof.** For $x\ge0$ write $e^{-sx}=s\int_x^\infty e^{-sy}\,dy$. Since all quantities are nonnegative, Tonelli's theorem gives
$$
 \int_{[0,\infty)}e^{-sx}\,d\mu(x)=s\int_0^\infty e^{-sy}\,\mu([0,y])\,dy=s\int_0^\infty e^{-sy}U(y)\,dy .
$$
For the bound, drop the part of the measure outside $[0,x]$ and use $e^{-sy}\ge e^{-sx}$ there: $\omega(s)\ge e^{-sx}\mu([0,x])=e^{-sx}U(x)$. Put $s=1/x$. Under the hypothesis, $\omega(1/x)\le 2Ax^{\rho}$ for large $x$, so $U(x)\le 2eA\,x^{\rho}$ there, and $U$ is bounded on bounded sets by monotonicity. $\square$

**Lemma 2 (The polynomial case).** Let $\rho>0$ and suppose $\omega(s)\sim As^{-\rho}$ as $s\downarrow0$. Then for every real polynomial $P$,
$$
 \lim_{s\downarrow0}\ s^{\rho}\int_{[0,\infty)}e^{-sx}P(e^{-sx})\,dU(x)=A\int_{(0,1]}P\,d\nu_\rho .
$$
Each integral on the left is absolutely convergent.

**Proof.** By linearity it suffices to take $P(u)=u^{k}$ with $k\in\mathbb N$. Then $e^{-sx}P(e^{-sx})=e^{-(k+1)sx}$, so the left side is
$$
 s^{\rho}\,\omega\bigl((k+1)s\bigr)=\frac{1}{(k+1)^{\rho}}\cdot\bigl((k+1)s\bigr)^{\rho}\omega\bigl((k+1)s\bigr)\longrightarrow\frac{A}{(k+1)^{\rho}} ,
$$
because $(k+1)s\downarrow0$ together with $s$. On the right, the substitution $u=e^{-t}$ and Euler's integral give
$$
 \int_{(0,1]}u^{k}\,d\nu_\rho(u)=\frac{1}{\Gamma(\rho)}\int_0^\infty e^{-(k+1)t}t^{\rho-1}\,dt=\frac{1}{\Gamma(\rho)}\cdot\frac{\Gamma(\rho)}{(k+1)^{\rho}}=\frac{1}{(k+1)^{\rho}} .
$$
The scaling identity $\int_0^\infty t^{\rho-1}e^{-rt}\,dt=r^{-\rho}\Gamma(\rho)$ for $r>0$ is the pinned `integral_rpow_mul_exp_neg_mul_Ioi` with $a=\rho$, $r=k+1$. Absolute convergence of each term is finiteness of $\omega((k+1)s)$. $\square$

**Lemma 3 (Polynomial squeeze of a function with one jump).** Let $\rho>0$ and let
$$
 g(u)=\begin{cases}u^{-1},& e^{-1}\le u\le1,\\ 0,& 0\le u<e^{-1}.\end{cases}
$$
For every $\varepsilon>0$ there exist real polynomials $p$ and $P$ with
$$
 p(u)\le g(u)\le P(u)\quad(0\le u\le1),\qquad \int_{(0,1]}(P-p)\,d\nu_\rho<\varepsilon .
$$

**Proof.** Write $c=e^{-1}$. The function $g$ is bounded by $e$ on $[0,1]$, continuous on $[0,c)$ and on $[c,1]$, and jumps from $0$ to $e$ at $c$. The density of $\nu_\rho$ is continuous at $c$ with value $1/\Gamma(\rho)$ there, so there are $\delta_0\in(0,c/2)$ and $M<\infty$ with density at most $M$ on $[c-\delta_0,c+\delta_0]$; hence
$$
 \nu_\rho\bigl([c-\delta,c+\delta]\bigr)\le 2M\delta\qquad(0<\delta\le\delta_0).
$$

*Upper envelope.* For $0<\delta\le\delta_0$ define $h_\delta$ on $[0,1]$ by $h_\delta=g$ outside $[c-\delta,c)$, and on $[c-\delta,c)$ let $h_\delta$ be the linear function with $h_\delta(c-\delta)=0$ and $h_\delta(c)=e$. Then $h_\delta$ is continuous on $[0,1]$: at $c-\delta$ both one-sided values are $0$, and at $c$ both are $e=g(c)$. Moreover $h_\delta\ge g$, since $g=0$ on $[c-\delta,c)$ while $h_\delta\ge0$ there, and $0\le h_\delta-g\le e\cdot\mathbf 1_{[c-\delta,c)}$. By the Weierstrass approximation theorem there is a polynomial $Q$ with $|Q-h_\delta|<\eta$ on $[0,1]$. Put $P=Q+\eta$. Then $P\ge h_\delta\ge g$ on $[0,1]$ and $0\le P-g\le 2\eta+e\,\mathbf 1_{[c-\delta,c)}$, so
$$
 \int_{(0,1]}(P-g)\,d\nu_\rho\le 2\eta+e\,\nu_\rho([c-\delta,c))\le 2\eta+2eM\delta .
$$

*Lower envelope.* Define $k_\delta=g$ outside $[c,c+\delta]$, and on $[c,c+\delta]$ let $k_\delta$ be linear with $k_\delta(c)=0$ and $k_\delta(c+\delta)=1/(c+\delta)$. It is continuous: at $c$ the left value is $g(c-)=0$, and at $c+\delta$ the right value is $g(c+\delta)=1/(c+\delta)$. It satisfies $k_\delta\le g$: on $[c,c+\delta]$ the linear piece lies between $0$ and $1/(c+\delta)\le 1/u$. Also $0\le g-k_\delta\le e\,\mathbf 1_{[c,c+\delta]}$. Take a polynomial $q$ with $|q-k_\delta|<\eta$ on $[0,1]$ and put $p=q-\eta$. Then $p\le k_\delta\le g$ and
$$
 \int_{(0,1]}(g-p)\,d\nu_\rho\le 2\eta+2eM\delta .
$$
Adding, $\int(P-p)\,d\nu_\rho\le 4\eta+4eM\delta$, which is below $\varepsilon$ for $\eta$ and $\delta$ small. The Weierstrass step is the pinned `exists_polynomial_near_of_continuousOn` on $[0,1]$, applied to the continuous functions $h_\delta$ and $k_\delta$. $\square$

**Remark.** The same construction works for any bounded $g$ on $[0,1]$ with finitely many jumps and continuous elsewhere, since such a $g$ is a finite sum of a continuous function and multiples of one-jump step functions; Widder's Lemma 4.1 states it for $g$ bounded and continuous almost everywhere. Only the single function above is needed here. [Widder, Lemma 4.1](../sources/SOURCES.md#ch03-karamata-tauberian-sources)

## Proof of the theorem

**The case $\rho=0$.** The hypothesis is $\omega(s)\to A$ as $s\downarrow0$. Since $U$ is nondecreasing, $U(x)$ increases to a limit $L\in(0,\infty]$ as $x\to\infty$, and $L=\mu([0,\infty))$. For $s\downarrow0$ the integrands $e^{-sx}$ increase pointwise to $1$, so by monotone convergence $\omega(s)\uparrow\mu([0,\infty))=L$. Hence $L=A$, which is the assertion $U(x)\to A/\Gamma(1)=A$. No approximation is needed.

**The case $\rho>0$: reduction to a single test function.** Let $g$ be the function of Lemma 3. For $s>0$ and $x\ge0$,
$$
 e^{-sx}g(e^{-sx})=\begin{cases}1,& sx\le1,\\0,& sx>1,\end{cases}
$$
because $e^{-sx}\ge e^{-1}$ exactly when $x\le1/s$, and on that set $e^{-sx}\cdot(e^{-sx})^{-1}=1$. Therefore
$$
 s^{\rho}\int_{[0,\infty)}e^{-sx}g(e^{-sx})\,dU(x)=s^{\rho}\,\mu\bigl([0,1/s]\bigr)=s^{\rho}\,U(1/s).
$$
This is the whole point of the choice of $g$: the Laplace kernel is cancelled exactly on $[0,1/s]$ and annihilated beyond it, so that the smoothed quantity *is* the unsmoothed one.

On the other side, by the substitution $u=e^{-t}$,
$$
 \int_{(0,1]}g\,d\nu_\rho=\frac{1}{\Gamma(\rho)}\int_0^\infty e^{-t}g(e^{-t})t^{\rho-1}\,dt=\frac{1}{\Gamma(\rho)}\int_0^1 t^{\rho-1}\,dt=\frac{1}{\rho\,\Gamma(\rho)}=\frac{1}{\Gamma(\rho+1)} ,
$$
using $e^{-t}g(e^{-t})=\mathbf 1_{[0,1]}(t)$ and the recursion $\Gamma(\rho+1)=\rho\Gamma(\rho)$ (pinned `Real.Gamma_add_one`). So the theorem is the statement
$$
 \lim_{s\downarrow0}\ s^{\rho}\int_{[0,\infty)}e^{-sx}g(e^{-sx})\,dU(x)=A\int_{(0,1]}g\,d\nu_\rho ,
$$
that is, Lemma 2 extended from polynomials to the one discontinuous function $g$.

**The squeeze.** Fix $\varepsilon>0$ and take $p\le g\le P$ from Lemma 3. For every $s>0$ and $x\ge0$ the number $e^{-sx}$ lies in $(0,1]$, so
$$
 e^{-sx}p(e^{-sx})\le e^{-sx}g(e^{-sx})\le e^{-sx}P(e^{-sx})\qquad(x\ge0).
$$
*Here monotonicity of $U$ is used:* $\mu=dU$ is a positive measure, so integrating a pointwise inequality between $\mu$-integrable functions preserves it. The outer functions are integrable by Lemma 2 and the middle one is $\mathbf 1_{[0,1/s]}$, integrable because $U(1/s)<\infty$. Multiplying by $s^{\rho}>0$,
$$
 s^{\rho}\int e^{-sx}p(e^{-sx})\,dU\ \le\ s^{\rho}U(1/s)\ \le\ s^{\rho}\int e^{-sx}P(e^{-sx})\,dU .
$$
Let $s\downarrow0$. By Lemma 2 the outer terms converge to $A\int p\,d\nu_\rho$ and $A\int P\,d\nu_\rho$. Since $p\le g\le P$ and $\int(P-p)\,d\nu_\rho<\varepsilon$,
$$
 A\int g\,d\nu_\rho-A\varepsilon\ \le\ \liminf_{s\downarrow0}s^{\rho}U(1/s)\ \le\ \limsup_{s\downarrow0}s^{\rho}U(1/s)\ \le\ A\int g\,d\nu_\rho+A\varepsilon .
$$
The order of operations is: first $s\downarrow0$ with $\varepsilon$, $p$, $P$ fixed, then $\varepsilon\downarrow0$. Hence $s^{\rho}U(1/s)\to A/\Gamma(\rho+1)$. Writing $x=1/s$, which runs through all large positive reals as $s$ runs through all small positive reals, $U(x)/x^{\rho}\to A/\Gamma(\rho+1)$. This is the theorem.

**The $o$-version.** If $\omega(s)=o(s^{-\rho})$ with $\rho>0$, Lemma 2 holds with $A=0$ by the same computation, since $(k+1)^{\rho}s^{\rho}\omega((k+1)s)\to0$. The squeeze then gives $\limsup s^{\rho}U(1/s)\le 0\cdot\int P\,d\nu_\rho=0$, and $U\ge0$. $\square$

**Where each hypothesis entered.** Convergence of $\omega$ for all $s>0$: finiteness of every $\omega((k+1)s)$ in Lemma 2. The real-axis asymptotic $\omega(s)\sim As^{-\rho}$: only through its scaled copies $\omega((k+1)s)$, $k\in\mathbb N$, in Lemma 2. Monotonicity: once, to integrate the pointwise squeeze against a positive measure. Nothing was assumed about $\omega$ off the real axis.

## Proof of the Abelian proposition

Write $B'=B\Gamma(\rho+1)$ and fix $\varepsilon\in(0,1)$. Choose $X$ with $|U(x)-Bx^{\rho}|\le\varepsilon Bx^{\rho}$ for $x\ge X$. By Lemma 1, $\omega(s)=s\int_0^\infty e^{-sx}U(x)\,dx$. Split at $X$. On $[0,X]$, $0\le U\le U(X)$ by monotonicity, so that part contributes at most $sXU(X)=O(s)$. On $[X,\infty)$,
$$
 (1-\varepsilon)B\,s\int_X^\infty e^{-sx}x^{\rho}\,dx\ \le\ s\int_X^\infty e^{-sx}U(x)\,dx\ \le\ (1+\varepsilon)B\,s\int_X^\infty e^{-sx}x^{\rho}\,dx .
$$
Now $s\int_0^\infty e^{-sx}x^{\rho}\,dx=s\cdot s^{-\rho-1}\Gamma(\rho+1)=\Gamma(\rho+1)s^{-\rho}$ by the same pinned scaling identity with $a=\rho+1$, $r=s$, while $s\int_0^X e^{-sx}x^{\rho}\,dx\le sX^{\rho+1}=O(s)$. Multiplying by $s^{\rho}$ and letting $s\downarrow0$,
$$
 (1-\varepsilon)B'\le\liminf_{s\downarrow0}s^{\rho}\omega(s)\le\limsup_{s\downarrow0}s^{\rho}\omega(s)\le(1+\varepsilon)B' ,
$$
and $\varepsilon\downarrow0$ finishes. Monotonicity was used only to bound $U$ on $[0,X]$; local boundedness would do. $\square$

## Notes

**Why the proof needs a discontinuous test function.** Lemma 2 is an Abelian statement: it is true for every polynomial without any Tauberian condition, because polynomials in $e^{-sx}$ are finite combinations of the scaled transforms $\omega((k+1)s)$. The Tauberian content is entirely in passing from polynomials to the one function $g$ with a jump, and Example 4 shows that this passage is false in general. Positivity of $dU$ is what lets a uniform *one-sided* approximation of $g$ on $[0,1]$ produce one-sided bounds on the integrals; a two-sided $L^1$ approximation would not suffice, since $dU$ could be concentrated where $P-g$ is large. The jump of $g$ at $e^{-1}$ is unavoidable: a continuous $g$ would give, in place of $U(1/s)$, a smoothed average $\int e^{-sx}g(e^{-sx})\,dU(x)$, and the point of the theorem is to remove the smoothing. [Titchmarsh §7.53 · Widder §4](../sources/SOURCES.md#ch03-karamata-tauberian-sources)

**Comparison with Wiener–Ikehara.** The published companion proves: if $f(s)=\int e^{-sx}dA(x)$ converges for $\Re s>1$ and $f(s)-c/(s-1)$ extends continuously to the closed half-plane $\Re s\ge1$, then $e^{-x}A(x)\to c$. Set $U(x)=\int_{[0,x]}e^{-t}dA(t)$, so that $\omega(s)=f(1+s)$. Wiener–Ikehara's hypothesis implies $\omega(s)\sim c/s$ on the real axis, and Karamata's theorem then yields only $U(x)\sim cx$, the logarithmically weighted average, exactly as in Examples 3 and 5. To pass from $U(x)\sim cx$ to $e^{-x}A(x)\to c$ one must *un-weight* by $e^{x}$, and Example 5 exhibits a nondecreasing $A$ with $U(x)\sim x$ for which $e^{-x}A(x)$ oscillates. What Wiener–Ikehara adds is continuity of the pole-subtracted transform along the whole line $\Re s=1$, which rules out exactly the boundary singularities at $1\pm i$ that produce the oscillation. The two theorems are therefore complementary: Karamata uses a real hypothesis and gives the power-scale asymptotic of a positive measure; Wiener–Ikehara uses a boundary-line hypothesis and gives the exponential-scale asymptotic. [Wiener–Ikehara companion](03-wiener-ikehara-tauberian.md#definitions-and-theorem)

**The boundary of Karamata for primes.** Example 3 is the sharpest arithmetic consequence Karamata's theorem can draw from the simple pole of $\zeta$ at $1$ with positive coefficients: $\sum_{n\le y}\Lambda(n)/n\sim\log y$. The prime number theorem $\psi(y)\sim y$ is the un-weighted statement, and by the preceding paragraph it is equivalent, given positivity and the pole, to the additional information that $-\zeta'/\zeta$ has no other singularity on $\Re s=1$, which is the classical nonvanishing $\zeta(1+it)\ne0$ used in the Wiener–Ikehara corollary. Karamata's theorem does not see this nonvanishing and cannot replace it. The Landau-window criterion of Chapter 3 lives at a third point of this landscape: it takes the one-sided spatial bound as hypothesis and uses positivity of residues at real poles to exclude poles to the right of $\theta$; it is not a Tauberian theorem, but its positive-residue mechanism is the same one that makes the real-axis behaviour of $\omega$ informative here. [Chapter 3, Theorem 3.6](03-landau-window-criterion.md#345-the-landau-window-criterion-landau_window-lemmal-zerofree_of_rpow_window) · [Nonvanishing, DLMF §25.10(i)](https://dlmf.nist.gov/25.10#i)

**Regular variation.** Karamata's later work replaces the power $x^{\rho}$ by $x^{\rho}L(x)$ with $L$ slowly varying, $L(tx)/L(x)\to1$ for each $t>0$: for nondecreasing $U$, $\omega(s)\sim s^{-\rho}L(1/s)$ at $0$ if and only if $U(x)\sim x^{\rho}L(x)/\Gamma(\rho+1)$ at infinity. The proof above goes through with $\nu_\rho$ unchanged once Lemma 2 is re-proved from the slowly varying hypothesis. The book does not use this extension; it is recorded for orientation, with the standard references. [Bingham–Goldie–Teugels, Chapter 1 · Korevaar, Chapters I and IV](../sources/SOURCES.md#ch03-karamata-tauberian-sources)

**Reading alongside the archive.** The pinned Mathlib supplies the three analytic inputs as separate declarations: the Weierstrass theorem, Euler's Gamma integral with its scaling, and the construction of a Stieltjes measure from a monotone function. Archive A2 calls the first and second in unrelated places, and never calls the third; it contains no Tauberian theorem of this type. Its nearest object is the Riesz-smoothed prime sum $\sum_{n\le x}\Lambda(n)(x/n-1)$ with its Mellin identity, consumed by the Perron formula in the zero-free-region tree; that is a Laplace–Stieltjes transform in the variable $\log x$ of exactly the kind studied here, but the archive estimates it by contour shifts, not by a Tauberian argument. The declaration map lists what was read. [Declaration map](../sources/SOURCES.md#ch03-karamata-tauberian-sources)
