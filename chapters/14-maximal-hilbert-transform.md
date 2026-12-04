# Maximal truncations and almost-everywhere Hilbert principal values

## Motivation

The [Hilbert transform on the real line](14-hilbert-transform.md) constructs compatible operator classes $Hf$. On $L^2$ the inner truncations converge to that class in norm. For a pointwise principal value we need a different estimate, because at a given $x$ the troublesome radius can depend on $x$. The maximal truncation measures all such radii at once. Its bound also lets us compare two sufficiently small radii on the same set of points.

## First example: an interval and its two endpoints

Take $f=\mathbf 1_{[0,1]}$. With the sign $1/(\pi(x-y))$, fix $\epsilon>0$ and split at $x$. The two pieces before multiplication by $1/\pi$ are
$$
\begin{aligned}
 A_\epsilon(x)&=
 \begin{cases}
 \log x-\log\max(\epsilon,x-1),&x>\epsilon,\\
 0,&x\le\epsilon,
 \end{cases}\\
 B_\epsilon(x)&=
 \begin{cases}
 \log\max(\epsilon,-x)-\log(1-x),&x+\epsilon<1,\\
 0,&x+\epsilon\ge1 .
 \end{cases}
\end{aligned}
$$
The first piece integrates over $0\le y<\min(1,x-\epsilon)$ when nonempty, and the second over $\max(0,x+\epsilon)<y\le 1$. Use the primitive $-\log|x-y|$ on each. Thus $H_\epsilon f(x)=(A_\epsilon(x)+B_\epsilon(x))/\pi$ for every $x$ and $\epsilon>0$.

At an interior point and for $\epsilon<\min(x,1-x)$, the two terms in $\log\epsilon$ cancel. At an exterior point the cutoff becomes inactive once $\epsilon$ is smaller than the distance to the interval. Both give the inherited value $\pi^{-1}\log|x/(x-1)|$. At $0$ and $1$, only one piece contributes for $0<\epsilon<1$. The values are $\log\epsilon/\pi$ and $-\log\epsilon/\pi$, respectively, and diverge in opposite directions. The maximal truncation is infinite at those two points and finite at every other point, by the formula for small $\epsilon$ and the bound $|H_\epsilon f(x)|\le 1/(\pi\epsilon)$ for larger $\epsilon$. The class $Hf$ may be represented by assigning finite values at the two endpoints. Such a choice has no effect on the truncations, which integrate with respect to Lebesgue measure.

## Definitions and inherited bounds

Write $|E|$ for Lebesgue measure. We use finite Borel representatives of real or complex $L^p$ classes. For $1\le p<\infty$, define
$$
 H_\epsilon f(x)=\frac1\pi\int_{|x-y|>\epsilon}\frac{f(y)}{x-y}\,dy,\qquad
 H^{*}f(x)=\sup_{\epsilon>0}|H_\epsilon f(x)| .
$$
Equivalently the integration variable is $t=x-y$ and the integrand is $f(x-t)/(\pi t)$. Let $K_\epsilon(t)=\mathbf 1_{\{|t|>\epsilon\}}(t)/(\pi t)$, with zero at $t=0$. For $p=1$, $\|K_\epsilon\|_\infty=1/(\pi\epsilon)$. For $1<p<\infty$, put $p'=p/(p-1)$. Then
$$
 \|K_\epsilon\|_{p'}=\frac1\pi
 \left(\frac{2\epsilon^{1-p'}}{p'-1}\right)^{1/p'}.
$$
Hölder's inequality gives absolute convergence for every $x$ and the uniform estimate $|H_\epsilon(f-g)(x)|\le \|K_\epsilon\|_{p'}\|f-g\|_p$, with $p'=\infty$ when $p=1$. With $R$ in place of $\epsilon$, the same norm bounds the absolute tail beyond $R$ and tends to zero as $R\to\infty$. Thus one may first remove an outer cutoff at fixed inner radius. The limit studied below concerns the remaining inner cutoff. Each of these integrals depends only on the input class at every $x$.

For a fixed radius the integrand is jointly Borel in $x,y$. Integrating the positive and negative parts of its real and imaginary components gives a measurable $H_\epsilon f$. At a fixed $x$ and radius $\epsilon_0>0$, the integrands for $\epsilon\to\epsilon_0$ converge for $y\ne x\pm\epsilon_0$. For all nearby radii they are dominated by the absolutely integrable kernel with inner radius $\epsilon_0/2$ applied to $|f|$. Dominated convergence proves continuity in $\epsilon$ on $(0,\infty)$ for every $x$. In particular the supremum defining $H^{*}$ equals the supremum over positive rational radii. It is measurable, and the ordinary triangle inequality at each radius gives subadditivity.

Let $M$ denote the [noncentered interval maximal operator](14-marcinkiewicz-interpolation.md#proof-of-the-maximal-estimates-on-the-line), the supremum of averages of $|g|$ over bounded open intervals containing the given point. Use the inherited bounds
$$
 |\{Mg>\lambda\}|\le \frac{3}{\lambda}\|g\|_1,\qquad
 \|Mg\|_r\le D_r\|g\|_r,\qquad
 D_r=2\left(\frac{3r}{r-1}\right)^{1/r},\quad 1<r<\infty .
$$
Write $H$ for the preceding companion's compatible class operators, with Fourier multiplier $-i\operatorname{sgn}\xi$ on $L^2$ in the phase convention $e^{-2\pi ix\xi}$. We use $W=11+4/\pi$ for the [weak $(1,1)$ bound](14-hilbert-transform.md#proof-of-weak-type-11) and any inherited bound $C_p$ for [the strong $L^p$ bound](14-hilbert-transform.md#strong-bounds). The common core for the comparison will be $L^1\cap L^2$. If an interval has a positive gap from the support of a core input, the cutoff there stabilizes to the ordinary integral. The inherited $L^2$ convergence identifies that ordinary integral with the same class $H$ almost everywhere on the interval, by uniqueness of the limit along an almost-everywhere convergent subsequence.

## Lemma 1: local averages and a weak-space bound

For $q\ge1$ define the weak size $[u]_{q,\infty}=\sup_{s>0}s|\{|u|>s\}|^{1/q}$. For $0<\delta<1$ set $M_\delta u=(M(|u|^\delta))^{1/\delta}$. The strict inequality $\delta<1$ is used in the following local Kolmogorov estimate. For $0<|J|<\infty$ and $A=[u]_{1,\infty}<\infty$,
$$
 \frac1{|J|}\int_J |u|^\delta
 \le \frac1{1-\delta}\left(\frac{A}{|J|}\right)^\delta .
$$
For $A=0$ the input is zero almost everywhere. Otherwise the layer integral is bounded by $\delta\int_0^\infty s^{\delta-1}\min(|J|,A/s)\,ds$. Splitting at $A/|J|$ gives the stated constant. In particular $|u|^\delta$ is locally integrable, so its interval averages are defined and depend only on its class.

For $q>1$ and $B=[v]_{q,\infty}<\infty$, $M$ obeys
$$
 |\{Mv>s\}|\le \frac{3q\,2^q}{q-1}\frac{B^q}{s^q}\quad(s>0).
$$
To see this, for $b>0$ put $v_b=|v|\mathbf 1_{\{|v|>b\}}$. Its integral is at most
$$
 b|\{|v|>b\}|+\int_b^\infty |\{|v|>t\}|\,dt
 \le \frac{q}{q-1}B^q b^{1-q}.
$$
The remaining part is bounded by $b$, also showing that $v$ is locally integrable. Set $b=s/2$. The inclusion $\{Mv>s\}\subseteq\{Mv_b>s/2\}$ allows the inherited weak $(1,1)$ bound to be used on the integrable part and gives the displayed inequality. Applied at $q=2$ to $v=|u|^{1/2}$ it yields
$$
 |\{M_{1/2}u>\lambda\}|\le \frac{24}{\lambda}[u]_{1,\infty}.
$$
Here $[v]_{2,\infty}^2=[u]_{1,\infty}$, and the threshold for $Mv$ is $\lambda^{1/2}$. The integrable high part is essential to this argument. For strong norms and $1<p<\infty$, the ordinary $L^{2p}$ bound also gives $\|M_{1/2}u\|_p\le D_{2p}^{\,2}\|u\|_p$. $\square$

## Lemma 2: a Cotlar estimate on the common core

For $f\in L^1\cap L^2$, with $B_0=24/\pi+24W$, we have
$$
 H^{*}f(x)\le 3M_{1/2}(Hf)(x)+B_0 Mf(x).
$$
Fix $x$ and $\epsilon>0$. Let $g(y)=f(y)\mathbf 1_{\{|x-y|\le\epsilon\}}(y)$, $h=f-g$, and $J=(x-\epsilon/2,x+\epsilon/2)$. Both pieces belong to the core. On $J$ the ordinary integral for $h$ represents $Hh$ almost everywhere, by the positive gap to its support. For each $z\in J$ and $|x-y|>\epsilon$,
$$
 \left|\frac1{x-y}-\frac1{z-y}\right|
 =\frac{|x-z|}{|x-y|\,|z-y|}
 \le \frac{\epsilon}{|x-y|^2}.
$$
Over the shell $2^k\epsilon<|x-y|\le 2^{k+1}\epsilon$, the mass of $|f|$ is at most $2^{k+2}\epsilon Mf(x)$, by the centered interval of radius $2^{k+1}\epsilon$ and its null boundary. Summing the difference bound gives $\pi^{-1}\sum_{k\ge0}2^{2-k}Mf(x)=8Mf(x)/\pi$. By linearity of the inherited classes, for almost every $z\in J$,
$$
 |H_\epsilon f(x)|\le |Hf(z)|+|Hg(z)|+\frac8\pi Mf(x).
$$
This a.e. assertion in $z$ is made for the fixed pair $(x,\epsilon)$. The next step integrates over $J$ for that pair, so the exceptional set of $z$ may depend on $(x,\epsilon)$.

Take square roots using subadditivity of the square root and average over $J$. The average of $|Hf|^{1/2}$ is at most $(M_{1/2}(Hf)(x))^{1/2}$. The local Kolmogorov bound gives
$$
 \frac1{|J|}\int_J |Hg|^{1/2}\le 2\left(\frac{W\|g\|_1}{\epsilon}\right)^{1/2}
 \le 2(2W Mf(x))^{1/2},
$$
since $\|g\|_1\le2\epsilon Mf(x)$. Square the resulting bound using $(a+b+c)^2\le3(a^2+b^2+c^2)$ for nonnegative $a,b,c$. This proves the stated right-hand side for each radius, and hence for the supremum. Points where the right side is infinite satisfy the inequality in the extended sense. $\square$

## The maximal theorem

The physical truncations satisfy the following bounds for $L^1$ and for every finite $p>1$.
$$
 \begin{aligned}
 |\{H^{*}f>\lambda\}|&\le A_*\|f\|_1/\lambda\quad (f\in L^1,\ \lambda>0),
 &A_*&=144W+6B_0,\\
 \|H^{*}f\|_p&\le A_p\|f\|_p\quad(f\in L^p,\ 1<p<\infty),
 &A_p&=3D_{2p}^{\,2}C_p+B_0D_p .
 \end{aligned}
$$
On the common core the weak superlevel is contained in the union of $\{M_{1/2}(Hf)>\lambda/6\}$ and $\{Mf>\lambda/(2B_0)\}$. Lemma 1 bounds the first measure by $144[Hf]_{1,\infty}/\lambda$, and the inherited $M$ estimate bounds the second by $6B_0\|f\|_1/\lambda$. For the strong bound on core inputs also in $L^p$, use the strong estimate of Lemma 1 and the original strong bounds of $H$ and $M$. This proves both inequalities on their respective cores.

For arbitrary data, take $f_n\in C_c^\infty(\mathbb R)$ converging to $f$ in the desired input norm. For finite $p$ this density follows by first approximating by finite-measure simple classes, approximating their sets in measure by finite unions of bounded intervals using Lebesgue regularity, and smoothing the interval indicators in arbitrarily small endpoint neighborhoods. The smoothed indicators can be taken between zero and one, so the $p$-th power of each error is bounded by the length of the affected neighborhoods. For every $x$ and fixed $\epsilon$, the bound by $\|K_\epsilon\|_{p'}$ gives $H_\epsilon f_n(x)\to H_\epsilon f(x)$. Thus
$$
 H^{*}f(x)\le\liminf_{n\to\infty} H^{*}f_n(x),
$$
by taking the supremum after the limit inequality for each radius. Fatou for strict superlevels gives the endpoint estimate, since at points with $H^{*}f(x)>\lambda$ the approximants' maxima eventually exceed $\lambda$. Fatou for $p$-th powers gives the strong estimate. In particular the output is finite almost everywhere. The argument estimates the original pointwise supremum for general data. $\square$

## The principal value and its class

For each $f\in L^1$ or $f\in L^p$ with $1<p<\infty$, the finite limit $\lim_{\epsilon\downarrow0}H_\epsilon f(x)$ exists almost everywhere and represents the preceding companion's class $Hf$.

For a smooth compactly supported $g$, pairing positive and negative $t$ gives the integrand $(g(x-t)-g(x+t))/(\pi t)$ for $t>0$. It has modulus at most $2\|g'\|_\infty/\pi$ near zero, and the tail is absolutely integrable. Thus the full limit exists at every $x$. Its class is $Hg$ by the inherited smooth-input identification.

For general $f$ define its oscillation by
$$
 \Omega f(x)=\inf_{n\ge1}\ \sup_{0<r,s<1/n}|H_r f(x)-H_s f(x)|.
$$
By continuity in the two radii the suprema can be taken over rational pairs. This makes the oscillation measurable and gives the Cauchy test for all real radii. For each smooth compactly supported $g$ the triangle inequality, followed by $n\to\infty$, gives $\Omega f\le2H^{*}(f-g)$. Approximate in the input norm by such $g$. For any $\eta>0$ the maximal theorem then gives
$$
 \begin{aligned}
 |\{\Omega f>\eta\}|&\le (2A_*/\eta)\|f-g\|_1 &&(p=1),\\
 |\{\Omega f>\eta\}|&\le (2A_p/\eta)^p\|f-g\|_p^p &&(1<p<\infty).
 \end{aligned}
$$
The right sides tend to zero. Taking $\eta=1,1/2,\ldots$ shows that $\Omega f=0$ almost everywhere. The Cauchy criterion in $\mathbb C$ now gives the finite limit as $\epsilon\downarrow0$ through the full continuum of radii. Denote it by $Pf$, with value zero on the exceptional set. It is measurable by taking the limit along $1/n$ on the measurable set $\{\Omega f=0\}$.

Finally, choose smooth $g_n\to f$ in the input norm. On the common full-measure set where the limits exist and each $Pg_n$ represents $Hg_n$, we have $|Pf-Hg_n|\le H^{*}(f-g_n)$. The maximal theorem gives convergence of $Hg_n$ to $Pf$ in measure on the whole line. The inherited weak estimate at $p=1$, or the inherited strong estimate and Chebyshev at $p>1$, also gives convergence of $Hg_n$ to the original $Hf$ in measure on the whole line. These limits agree almost everywhere. For each $\eta>0$ use the two strict superlevel sets at height $\eta/2$ to bound the measure of $\{|Pf-Hf|>\eta\}$ and let $n\to\infty$. Hence $Pf$ represents the original extension on every input space. On intersections the physical family is the same at every point and the inherited class agreements are preserved. $\square$

## Second example: the Poisson kernel and the removed interval

Let $a>0$ and $P_a(x)=a/(\pi(a^2+x^2))$. The [previous calculation](14-hilbert-transform.md#smooth-test) gives the conjugate Poisson kernel $Q_a(x)=x/(\pi(a^2+x^2))$. To compare the same closed form with a nonzero cutoff, put $D_\pm(t)=a^2+(x\pm t)^2$. Pairing the two sides of the truncated integral gives
$$
 H_\epsilon P_a(x)=\frac{4ax}{\pi^2}\int_\epsilon^\infty
 \frac{dt}{D_-(t)D_+(t)} .
$$
For $x=0$ this is zero by symmetry. For $x\ne0$ the identity
$$
 \frac{4(a^2+x^2)}{D_-(t)D_+(t)}
 =\frac{2-t/x}{D_-(t)}+\frac{2+t/x}{D_+(t)}
$$
follows by clearing the denominators. On $[0,R]$ the right side integrates to
$$
 \int_{-R}^{R}\frac{dt}{a^2+(t-x)^2}
 -\frac1{2x}\log\frac{a^2+(R-x)^2}{a^2+(R+x)^2}.
$$
This follows by reflecting the second term and writing $2-t/x=1-(t-x)/x$. The arctangent integral tends to $\pi/a$ and the logarithm tends to zero. Substitution yields $Q_a(x)$ for the full principal value. Subtracting the cutoff formula gives the exact error and an elementary bound.
$$
 Q_a(x)-H_\epsilon P_a(x)
   =\frac{4ax}{\pi^2}\int_0^\epsilon\frac{dt}{D_-(t)D_+(t)},\qquad
 |Q_a(x)-H_\epsilon P_a(x)|\le\frac{4|x|}{\pi^2a^3}\epsilon .
$$
The bound uses $D_\pm\ge a^2$. The error has the sign of $x$ for $x\ne0$, and it vanishes at $x=0$. Dividing the error by $\epsilon$ and using continuity of the integrand at $0$ gives the first-order coefficient $4ax/(\pi^2(a^2+x^2)^2)$ at fixed $x$.

## Notes

**Scope of the endpoint.** The estimates above concern $1\le p<\infty$. Since $H^{*}f\ge |Pf|$ almost everywhere, the interval example's nonintegrable tail from the [preceding companion](14-hilbert-transform.md#example-the-transform-of-an-interval) also rules out a strong $(1,1)$ bound for $H^{*}$. The hypotheses provide absolute tail control for each fixed radius and almost-everywhere control of the singular limit.

**Classical proof and formal source.** This is a classical textbook proof [Expository]. The fixed A2 convolution uses a continuous compactly supported operator kernel and an absolutely integrable translated orbit. Its representative and Fourier results concern that integral. Here the absolute norm of $1/(\pi t)$ diverges near zero, and the passage from class convergence to a simultaneous pointwise limit uses the maximal theorem and oscillation argument above. The [source ledger](../sources/SOURCES.md#ch14-maximal-hilbert-sources) records the classical literature and the separate fixed Lean bodies. The [Chapter 14 Fourier–Mellin discussion](14-masullos-trace-formula-route.md#mellinplancherel-on-the-positive-multiplicative-group) supplies the surrounding setting. Masullo's strip trace question keeps its existing scope.

The [Hardy boundary companion](14-hardy-boundary-and-riesz-projections.md) uses the same Hilbert transform to identify the boundary values of upper-half-plane Hardy functions.
