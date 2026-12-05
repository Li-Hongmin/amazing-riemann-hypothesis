# Landau's theorem on nonnegative Laplace transforms and the oscillation of $\psi(x)-x$

<a id="landau-oscillation"></a>

> **[Expository]** Classical companion to Chapter 3 and outline node P5. It proves the global theorem that the Landau-window criterion localizes: a Laplace transform or Dirichlet series with nonnegative weights is singular at the real point of its abscissa of convergence. It then derives the Landau–Pólya continuation principle, E. Schmidt's oscillation theorem for $\psi(x)-x$ with the constant $1/\lvert\rho_1\rvert$ from the first zero of $\zeta$, and the sign changes of $\sum_{n\le x}(\Lambda(n)-1)$. The final section compares the global argument with [Definition 3.3 (`PoleData`)](03-landau-window-criterion.md#333-abstract-laplace-pole-packages-poledata) and [Theorem 3.6 (`landau_window`)](03-landau-window-criterion.md#345-the-landau-window-criterion-landau_window-lemmal-zerofree_of_rpow_window) without rewriting them. The published companions on [Wiener–Ikehara](03-wiener-ikehara-tauberian.md), [Karamata](03-karamata-tauberian.md) and [Abel–Plana](03-abel-plana-summation.md) are used but not repeated. [Sources and declaration map](../sources/SOURCES.md#ch03-landau-oscillation-sources)

## Motivation

A power series with nonnegative coefficients and radius of convergence $1$ is singular at $z=1$. This is the theorem of Vivanti and Pringsheim: positivity forces the singularity on the boundary circle to sit on the positive real axis. In 1905 Landau proved the analogue for Dirichlet series $\sum a_nn^{-s}$ with $a_n\ge0$ and for the corresponding Laplace integrals. Such a function cannot be continued analytically across the real point of its line of convergence. [MNT, Thm 1.7 and Notes, pp. 16–17, 32](../sources/SOURCES.md#ch03-landau-oscillation-sources)

The theorem is useful in reverse. Suppose that a real function $A(x)$ satisfies a one-sided bound, for example $\psi(x)-x\le x^{\theta}$ for all large $x$. Then $x^\theta-\psi(x)+x$ is eventually nonnegative, and its Mellin transform is an explicit combination of $\zeta'/\zeta$ and elementary terms. If that combination is holomorphic on the real ray $(\theta,\infty)$, Landau's theorem forces the Mellin integral to converge on the whole half-plane $\Re s>\theta$. A convergent integral defines a holomorphic function, so $\zeta'/\zeta$ has no poles there, and $\zeta$ has no zeros. Read contrapositively, every zero $\rho$ of $\zeta$ forces $\psi(x)-x$ to be large in *both* directions, on the scale $x^{\Re\rho}$. This is the oscillation theorem of E. Schmidt (1903), in the form given by Landau's method. [MNT, Lemma 15.1, Thms 15.2–15.3 and Notes, pp. 463–466, 482](../sources/SOURCES.md#ch03-landau-oscillation-sources)

Chapter 3 needs the same contrapositive, but its one-sided bound holds only on sparse windows $[Y,Y^{1+\delta}]$. Landau's argument cannot be applied there as it stands: it sums the Taylor coefficients of the transform over *all* orders, and each coefficient is nonnegative only if the weight is nonnegative on the whole ray. The last section of this page shows how the chapter replaces that infinite sum by one well-chosen coefficient. [Chapter 3, §3.1 item 2](03-landau-window-criterion.md#31-motivation)

## Examples

The numerical values below are produced by the no-argument script `check.py` in the run directory listed in the [source register](../sources/SOURCES.md#ch03-landau-oscillation-sources). It uses pure Python and Odlyzko's table of the first $10^5$ zeros, and all 16 checks pass. These numbers are a computation certificate, not part of any proof.

**1. $\zeta$ at its abscissa.** The series $\zeta(s)=\sum_{n\ge1}n^{-s}$ has nonnegative coefficients and abscissa of convergence $1$. Landau's theorem says $s=1$ is singular, and it is: $\zeta(s)-1/(s-1)$ extends holomorphically to $\Re s>0$, so the whole singularity is the simple pole. Computing $\zeta(s)=\eta(s)/(1-2^{1-s})$ from the alternating series $\eta(s)=\sum(-1)^{n-1}n^{-s}$ gives

| $s$ | $1.1$ | $1.01$ | $1.001$ | $0.999$ | $0.99$ | $0.9$ |
|---|---|---|---|---|---|---|
| $\zeta(s)-\frac1{s-1}$ | $0.5844$ | $0.57794$ | $0.57729$ | $0.57714$ | $0.57649$ | $0.56989$ |

The limit is Euler's constant $\gamma=0.5772157$, which also appears as $\sum_{n\le N}1/n-\log N=0.58221,\ 0.577266,\ 0.5772162$ for $N=10^2,10^4,10^6$. On the other side of the abscissa the series diverges, but the continuation is finite: $\zeta(1/2)=-1.4603545$, while $\eta(1/2)>0$.

**2. A singular point where the function stays finite.** Let
$$f(s)=\sum_{n\ge2}\frac{n^{-1-s}}{(\log n)^2}.$$
The coefficients are positive and the abscissa of convergence is $0$. At $s=0$ the series converges: by comparison with $\int_N^\infty dt/(t\log^2t)=1/\log N$, the tail after $N$ is at most about $1/\log N$, and the partial sums are $1.8928,\ 2.0012,\ 2.0374,\ 2.0477$ at $N=10^2,10^4,10^6,10^7$. The derivative series $-f'(0)=\sum n^{-1}(\log n)^{-1}$ diverges: its partial sums $2.32,\ 3.02,\ 3.42,\ 3.57$ track $\log\log N+0.80$. So $f$ is continuous up to $s=0$ from the right and still not analytic there. Landau's singularity need not be a pole, or even a point where $f$ is unbounded.

**3. The sign of $\psi(x)-x$ and the first zero.** Here $\psi(x)=\sum_{n\le x}\Lambda(n)$ and $\rho_1=\tfrac12+i\,14.134725142$ is the lowest zero of $\zeta$ in the upper half-plane, so $1/\lvert\rho_1\rvert=0.0707$ and $\gamma_1/\pi=4.4993$.

- On $[1,10^6]$ the function $\psi(x)-x$ changes sign $V(10^6)=7314$ times. Most of these changes are local: between consecutive prime powers $\psi(x)-x$ decreases with slope $-1$, and each prime power lifts it by $\log p$, so near the zero level the sign flips many times.
- On $[10^3,10^6]$ the normalized remainder $(\psi(x)-x)/\sqrt x$ ranges from $-0.8032$ to $0.7102$. Both extremes lie beyond the levels $\pm1/\lvert\rho_1\rvert$ that Theorem 3 below forces to be crossed infinitely often.
- The Riesz-smoothed remainder $G(y)=\sum_{n\le y}\Lambda(n)(y/n-1)-y\log y+(1+\gamma)y$ of [Definition 3.1](03-landau-window-criterion.md#331-riesz-weighted-prime-sums-and-normalized-remainders) has the explicit formula
$$G(y)=\log 2\pi-\sum_\rho\frac{y^\rho}{\rho(\rho-1)}-\sum_{n\ge1}\frac{y^{-2n}}{2n(2n+1)}\qquad(y>1),$$
which comes from shifting the contour in Proposition 3.1(2) for $\chi=1$. The page does not prove this formula; it is used only as a numerical check. At $s=1$ the normalization makes the integrand regular; $s=0$ contributes $\zeta'(0)/\zeta(0)=\log 2\pi$, and the trivial zeros contribute the last sum. Summing the first $K$ zeros at $41$ points $y\in[10^3,10^6]$ gives the maximal errors $\lvert G-\text{(formula)}\rvert/\sqrt y$ of $1.0\cdot10^{-2},\ 3.6\cdot10^{-3},\ 4.6\cdot10^{-4},\ 2.0\cdot10^{-6}$ for $K=1,10,100,10^4$.
- The first zero alone gives the wave $-2\Re\bigl(y^{\rho_1}/(\rho_1(\rho_1-1))\bigr)$ of amplitude $2/\lvert\rho_1\rvert^2=0.0100\sqrt y$. It predicts $31.1$ sign changes of $G(y)-\log 2\pi$ for $\log y\in[\log10^3,\log10^6]$. The actual count is $45$, that is $6.51$ per unit of $\log y$, above Pólya's rate $\gamma_1/\pi$. The sign of $G(y)-\log2\pi$ agrees with the sign of the $\rho_1$-wave on $86\%$ of a fine logarithmic grid. The higher zeros contribute at the same order (the one-zero residual is $0.0102\sqrt y$), so the first zero does *not* fix the sign pattern by itself. It is the theorems below, not the numerics, that guarantee infinitely many sign changes.

## Definitions

Throughout, $\mu$ is a nonnegative Borel measure on $[0,\infty)$ that is finite on bounded sets. Its **Laplace–Stieltjes transform** is
$$f_\mu(s)=\int_{[0,\infty)}e^{-st}\,d\mu(t).$$

**Definition 1 (abscissa of convergence).** The abscissa of $\mu$ is
$$\sigma_c(\mu)=\inf\Bigl\{\sigma\in\mathbb R:\int e^{-\sigma t}\,d\mu(t)<\infty\Bigr\}\in[-\infty,\infty].$$
For a locally integrable real function $g$ on $[0,\infty)$, $\sigma_c(g)$ is the abscissa of the measure $\lvert g(t)\rvert\,dt$, so it is the abscissa of *absolute* convergence of $G(s)=\int_0^\infty g(t)e^{-st}\,dt$.

Since $\lvert e^{-st}\rvert=e^{-(\Re s)t}$ and $\mu\ge0$, the integral $f_\mu(s)$ converges absolutely exactly when $\int e^{-(\Re s)t}d\mu<\infty$. For nonnegative weights there is no difference between conditional and absolute convergence, and this is where positivity first enters.

**Dirichlet series as a special case.** If $a_n\ge0$ and $\mu=\sum_n a_n\delta_{\log n}$, then $f_\mu(s)=\sum_na_nn^{-s}$ and $\sigma_c(\mu)$ is the abscissa of convergence of the series. A Mellin integral $\int_1^\infty A(x)x^{-s-1}dx$ becomes the Laplace integral $\int_0^\infty A(e^t)e^{-st}dt$ under $x=e^t$, as in [Proposition 3.1(3)](03-landau-window-criterion.md#341-mellin-transforms-and-realization-of-poledata).

**Notation for $\zeta$.** $\Lambda$ is the von Mangoldt function, $\psi(x)=\sum_{n\le x}\Lambda(n)$, and $\Theta=\sup\{\Re\rho:\zeta(\rho)=0,\ \Re\rho>0\}$. Zeros are counted with multiplicity $m(\rho)$.

## Lemmas

**Lemma 1 (holomorphy and Taylor coefficients).** *If $\sigma_c(\mu)<\infty$, then $f_\mu$ is holomorphic on $\Re s>\sigma_c(\mu)$, and for every real $a>\sigma_c(\mu)$ and $k\ge0$*
$$\frac{f_\mu^{(k)}(a)}{k!}=\frac{(-1)^k}{k!}\int t^ke^{-at}\,d\mu(t).$$

*Proof.* Fix $\sigma_1>\sigma_c(\mu)$ with $I:=\int e^{-\sigma_1t}d\mu<\infty$ and a compact set $K\subset\{\Re s>\sigma_1+\eta\}$, $\eta>0$. For $s\in K$ and $j\ge0$,
$$\lvert t^je^{-st}\rvert\le t^je^{-\eta t}\,e^{-\sigma_1t}\le\Bigl(\frac{j}{e\eta}\Bigr)^je^{-\sigma_1t},$$
because $t^je^{-\eta t}$ is maximal at $t=j/\eta$. The right side is $\mu$-integrable and independent of $s$. Hence $s\mapsto\int e^{-st}d\mu$ is continuous on $K$, and differentiation under the integral sign is allowed for every order $j$, which gives holomorphy and $f_\mu^{(k)}(s)=\int(-t)^ke^{-st}d\mu$. Since $\sigma_1$ and $\eta$ were arbitrary, this holds on $\Re s>\sigma_c(\mu)$. $\square$

**Lemma 2 (bounded pieces are entire).** *If $h$ is integrable on $[0,T]$, then $s\mapsto\int_0^Th(t)e^{-st}dt$ is entire.*

*Proof.* Apply the argument of Lemma 1 to the finite measure $\lvert h\rvert\mathbf 1_{[0,T]}dt$, with the bound $\lvert t^je^{-st}\rvert\le T^je^{RT}$ for $\lvert s\rvert\le R$. $\square$

**Lemma 3 (the geometry of the disk).** *Let $\sigma_c\in\mathbb R$, $r>0$, $\Omega=\{\Re s>\sigma_c\}\cup B(\sigma_c,r)$ and $a=\sigma_c+1$. Then $B(a,\sqrt{1+r^2})\subset\Omega$.*

*Proof.* Let $w\notin\Omega$, so $x:=\sigma_c-\Re w\ge0$ and $\lvert w-\sigma_c\rvert\ge r$. Then
$$\lvert a-w\rvert^2=(1+x)^2+(\Im w)^2=1+2x+\lvert w-\sigma_c\rvert^2\ge1+r^2.$$
So no point outside $\Omega$ lies in the open disk of radius $\sqrt{1+r^2}$ about $a$. $\square$

## Landau's theorem

**Theorem 1 (Landau 1905; Laplace–Stieltjes form).** *Let $\mu\ge0$ be finite on bounded sets with $\sigma_c=\sigma_c(\mu)\in\mathbb R$. Then there are no $r>0$ and holomorphic $F$ on $\Omega=\{\Re s>\sigma_c\}\cup B(\sigma_c,r)$ with $F=f_\mu$ on $\Re s>\sigma_c$. In words: $\sigma_c$ is a singular point of $f_\mu$.* [Expository]

*Proof.* Suppose such $F$ and $r$ exist, and put $a=\sigma_c+1$, $R=\sqrt{1+r^2}>1$. By Lemma 3, $F$ is holomorphic on $B(a,R)$, so its Taylor series at $a$ converges to $F$ on that disk (Cauchy–Taylor; see [Chapter 3, "From complex differentiability to a power series"](03-landau-window-criterion.md#from-complex-differentiability-to-a-power-series)). Near $a$ we have $F=f_\mu$, so by Lemma 1 for real $s\in(a-R,a]$
$$F(s)=\sum_{k\ge0}\frac{f_\mu^{(k)}(a)}{k!}(s-a)^k=\sum_{k\ge0}\frac{(a-s)^k}{k!}\int t^ke^{-at}\,d\mu(t).$$
Every term is nonnegative, because $(s-a)^k(-t)^k=(a-s)^kt^k\ge0$. Tonelli's theorem therefore allows the exchange of sum and integral:
$$F(s)=\int e^{-at}\sum_{k\ge0}\frac{((a-s)t)^k}{k!}\,d\mu(t)=\int e^{-st}\,d\mu(t).$$
Choose $R'$ with $1<R'<R$ and $s=a-R'=\sigma_c-(R'-1)<\sigma_c$. The left side is a finite number, so $\int e^{-st}d\mu<\infty$ at a point $s<\sigma_c$. This contradicts the definition of $\sigma_c$. $\square$

The proof spends positivity exactly once, in the Tonelli step: the Taylor coefficients at $a$ are integrals of the nonnegative weights $t^ke^{-at}/k!$ against $\mu$, so the series and the integral are sums of nonnegative terms. These are the same coefficients that Chapter 3 estimates one at a time; see the last section.

**Corollary 1 (Dirichlet series).** *Let $a_n\ge0$ for all $n>n_0$ and let $\sum a_nn^{-s}$ have finite abscissa of convergence $\sigma_c$. Then $\sigma_c$ is a singular point of $\alpha(s)=\sum a_nn^{-s}$.* [Expository]

*Proof.* The finite sum $\sum_{n\le n_0}a_nn^{-s}$ is entire, and the rest is $f_\mu$ for $\mu=\sum_{n>n_0}a_n\delta_{\log n}$, whose abscissa is $\sigma_c$ because the first $n_0$ terms do not affect convergence. An analytic continuation of $\alpha$ across $\sigma_c$ would continue $f_\mu$, against Theorem 1. $\square$

This is [MNT, Theorem 1.7, pp. 16–17]; Widder proves the Laplace–Stieltjes form for monotone $\alpha(t)$ as [Widder, Ch. II §5, Theorem 5b, pp. 58–59]. [Sources](../sources/SOURCES.md#ch03-landau-oscillation-sources)

## The Landau–Pólya continuation principle

In applications one does not know the abscissa. One knows a function $H$, built from $\zeta$, that agrees with the transform far to the right, and one knows where $H$ is holomorphic. The next theorem turns that knowledge into convergence.

**Theorem 2 (continuation forces convergence).** *Let $g:[0,\infty)\to\mathbb R$ be locally integrable with $g(t)\ge0$ for $t\ge T_0$, and suppose $\int_0^\infty\lvert g(t)\rvert e^{-\sigma_1t}dt<\infty$ for some $\sigma_1\in\mathbb R$. Let $\theta<\sigma_1$, and let $H$ be meromorphic on $P_\theta=\{\Re s>\theta\}$ and holomorphic at every point of the real ray $(\theta,\infty)$. If*
$$H(s)=\int_0^\infty g(t)e^{-st}\,dt\qquad(\Re s>\sigma_1),$$
*then $\sigma_c(g)\le\theta$, $H$ has no poles in $P_\theta$, and the integral converges absolutely and equals $H(s)$ for every $s$ with $\Re s>\theta$. The same holds if $g(t)\le0$ for $t\ge T_0$.* [Expository]

*Proof.* Write $\sigma_c=\sigma_c(g)\le\sigma_1$ and $G(s)=\int_0^\infty g(t)e^{-st}dt$, holomorphic on $\Re s>\sigma_c$ by Lemma 1 applied to the positive and negative parts of $g$.

*Step 1: $G=H$ wherever both half-planes overlap.* Let $\tau=\max(\theta,\sigma_c)$ when $\sigma_c>-\infty$ and $\tau=\theta$ otherwise. On $P_\tau$, the function $H$ is meromorphic and $G$ is holomorphic. The pole set $E$ of $H$ is discrete and closed in $P_\tau$, so $P_\tau\setminus E$ is open and connected. Both functions are holomorphic there and agree on the nonempty open set $\Re s>\sigma_1$, so $G=H$ on $P_\tau\setminus E$ by the identity theorem. At a point $p\in E$, $G$ is bounded near $p$ while $\lvert H\rvert\to\infty$; since $G=H$ on a punctured neighbourhood of $p$, this is impossible. Hence $E=\emptyset$ and $H=G$ on $P_\tau$.

*Step 2: $\sigma_c\le\theta$.* Suppose $\sigma_c>\theta$. Then $\sigma_c$ lies on the ray $(\theta,\infty)$, so $H$ is holomorphic on a disk $B(\sigma_c,r)$ with $0<r<\sigma_c-\theta$. By Step 1, $F:=H$ is holomorphic on $\{\Re s>\sigma_c\}\cup B(\sigma_c,r)$ and equals $G$ on $\Re s>\sigma_c$. Split $g=g_1+g_2$ with $g_1=g\mathbf 1_{[0,T_0)}$ and $g_2=g\mathbf 1_{[T_0,\infty)}\ge0$. By Lemma 2, $G_1(s)=\int g_1e^{-st}dt$ is entire, and $\sigma_c(g_2\,dt)=\sigma_c$ because $\int\lvert g_1\rvert e^{-\sigma t}dt$ is finite for every $\sigma$. Then $F-G_1$ is holomorphic on $\{\Re s>\sigma_c\}\cup B(\sigma_c,r)$ and equals $f_{g_2dt}$ on $\Re s>\sigma_c$, which contradicts Theorem 1.

*Step 3.* With $\sigma_c\le\theta$, Step 1 holds with $\tau=\theta$: $H$ has no poles in $P_\theta$ and equals the absolutely convergent integral there. For $g\le0$ eventually, apply the result to $-g$ and $-H$. $\square$

Two features matter later. Only the real ray must avoid the poles of $H$: complex poles are allowed in the hypothesis and then excluded by the conclusion. And the sign condition is needed on a whole tail $[T_0,\infty)$; the next sections use it in that form, and the window criterion of Chapter 3 is built to avoid exactly this requirement.

## Schmidt's oscillation theorem

We use four classical facts about $\zeta$, all [Paper]:

- **(Z1)** $\zeta(s)-1/(s-1)$ extends holomorphically to $\Re s>0$, so $\zeta$ is meromorphic there with only a simple pole at $1$ of residue $1$ [MNT, Thm 1.12 and Cor 1.13, pp. 24–25].
- **(Z2)** $\zeta(\sigma)<0$ for $0<\sigma<1$ [MNT, Cor 1.14, p. 25], and $\zeta(\sigma)>1$ for $\sigma>1$. So $\zeta$ has no zero on $(0,\infty)$, and $\zeta(s)\ne0$ for $\Re s>1$ by the Euler product.
- **(Z3)** $\zeta(\bar s)=\overline{\zeta(s)}$, so $\bar\rho$ is a zero of the same multiplicity as $\rho$.
- **(Z4)** $\rho_1=\tfrac12+i\gamma_1$ with $\gamma_1=14.134725\ldots$ is a zero [Odlyzko's table]. Consequently $\tfrac12\le\Theta\le1$.

**Lemma 4 (Mellin form of $\psi$).** *For $\Re s>1$,*
$$\Phi(s):=\frac{\zeta'(s)}{s\,\zeta(s)}+\frac1{s-1}=-\int_1^\infty(\psi(x)-x)\,x^{-s-1}\,dx.$$
*$\Phi$ is meromorphic on $\Re s>0$ and holomorphic on $(0,\infty)$. Its poles in $\Re s>0$ are the zeros $\rho$ of $\zeta$, with residue $m(\rho)/\rho$.* [Expository]

*Proof.* For $\Re s>1$, $-\zeta'(s)/\zeta(s)=\sum\Lambda(n)n^{-s}$ and $n^{-s}=s\int_n^\infty x^{-s-1}dx$. The double sum-integral converges absolutely because $\sum\Lambda(n)n^{-\sigma}<\infty$ for $\sigma>1$, so $-\zeta'(s)/\zeta(s)=s\int_1^\infty\psi(x)x^{-s-1}dx$ [MNT, Thm 1.3, p. 13]. Together with $\int_1^\infty x\cdot x^{-s-1}dx=1/(s-1)$ this gives the identity. By (Z1), $\zeta'/\zeta=-1/(s-1)+h(s)$ near $1$ with $h$ holomorphic, so
$$\Phi(s)=-\frac1{s(s-1)}+\frac{h(s)}s+\frac1{s-1}=\frac1s+\frac{h(s)}s$$
is holomorphic at $1$. At real $\sigma\ne1$ in $(0,\infty)$, (Z2) shows $\zeta(\sigma)\ne0$. At a zero $\rho$ of order $m$, $\zeta'/\zeta$ has a simple pole of residue $m$, and the factor $1/s$ turns it into $m/\rho$. $\square$

**Theorem 3 (E. Schmidt 1903; Landau's method).** [Expository]

1. *For every $\varepsilon>0$, $\psi(x)-x>x^{\Theta-\varepsilon}$ for arbitrarily large $x$, and $\psi(x)-x<-x^{\Theta-\varepsilon}$ for arbitrarily large $x$.*
2. *If $\rho_0=\Theta+i\gamma_0$ is a zero of multiplicity $m_0$, then*
$$\limsup_{x\to\infty}\frac{\psi(x)-x}{x^\Theta}\ge\frac{m_0}{\lvert\rho_0\rvert},\qquad\liminf_{x\to\infty}\frac{\psi(x)-x}{x^\Theta}\le-\frac{m_0}{\lvert\rho_0\rvert}.$$
3. *Unconditionally,*
$$\limsup_{x\to\infty}\frac{\psi(x)-x}{\sqrt x}\ge\frac1{\lvert\rho_1\rvert}=0.07069\ldots,\qquad\liminf_{x\to\infty}\frac{\psi(x)-x}{\sqrt x}\le-\frac1{\lvert\rho_1\rvert}.$$
*In particular $\psi(x)-x$ changes sign infinitely often.*

*Proof of 1.* It suffices to take $0<\varepsilon<\Theta$. Suppose that $\psi(x)-x\le x^{\Theta-\varepsilon}$ for all $x\ge X_0$. Then $A(x)=x^{\Theta-\varepsilon}-\psi(x)+x$ is $\ge0$ for $x\ge X_0$, and $g(t)=A(e^t)$ is eventually nonnegative. Since $\psi(x)\le x\log x$, $\int_0^\infty\lvert g(t)\rvert e^{-\sigma t}dt<\infty$ for $\sigma>2$. For $\Re s>1$, Lemma 4 and $\int_1^\infty x^{\Theta-\varepsilon}x^{-s-1}dx=1/(s-\Theta+\varepsilon)$ give
$$\int_0^\infty g(t)e^{-st}\,dt=\int_1^\infty A(x)x^{-s-1}\,dx=\frac1{s-\Theta+\varepsilon}+\Phi(s)=:H(s).$$
$H$ is meromorphic on $\Re s>\Theta-\varepsilon$ and holomorphic on the ray $(\Theta-\varepsilon,\infty)$, because $\Phi$ is holomorphic on $(0,\infty)$ and the first term has its only pole at $\Theta-\varepsilon$. Theorem 2 says that $H$ has no poles in $\Re s>\Theta-\varepsilon$. But by the definition of $\Theta$ there is a zero $\rho$ with $\Re\rho>\Theta-\varepsilon$. It is not real by (Z2), so $1/(s-\Theta+\varepsilon)$ is holomorphic at $\rho$ while $\Phi$ has a pole there with residue $m(\rho)/\rho\ne0$. This contradiction proves the first claim. For the second, use $A(x)=x^{\Theta-\varepsilon}+\psi(x)-x$ and $H=1/(s-\Theta+\varepsilon)-\Phi$. $\square$

*Proof of 2.* Let $c<m_0/\lvert\rho_0\rvert$ and suppose $\psi(x)\le x+cx^\Theta$ for all $x\ge X_0$. Then $A(x)=cx^\Theta-\psi(x)+x\ge0$ for $x\ge X_0$, and as in part 1
$$\int_1^\infty A(x)x^{-s-1}\,dx=\frac c{s-\Theta}+\Phi(s)=:H(s)\qquad(\Re s>1).$$
$H$ is meromorphic on $\Re s>\Theta$ and holomorphic on $(\Theta,\infty)$. By Theorem 2 the integral converges absolutely and equals $H(s)$ on all of $\Re s>\Theta$. Fix $\varphi\in\mathbb R$ and, for real $\sigma>\Theta$, put
$$K(\sigma)=H(\sigma)+\tfrac12e^{i\varphi}H(\sigma+i\gamma_0)+\tfrac12e^{-i\varphi}H(\sigma-i\gamma_0)=\int_1^\infty A(x)\bigl(1+\cos(\varphi-\gamma_0\log x)\bigr)x^{-\sigma-1}\,dx,$$
using $\tfrac12e^{i\varphi}x^{-i\gamma_0}+\tfrac12e^{-i\varphi}x^{i\gamma_0}=\cos(\varphi-\gamma_0\log x)$. The kernel $1+\cos(\cdot)$ is nonnegative. So the integral over $[X_0,\infty)$ is $\ge0$, and the integral over $[1,X_0]$ is bounded below by a constant $-B$ independent of $\sigma\in(\Theta,\Theta+1)$. Hence $K(\sigma)\ge-B$.

Now let $\sigma\downarrow\Theta$. By Lemma 4, $\Phi$ is holomorphic at the real point $\Theta>0$, so $(\sigma-\Theta)H(\sigma)\to c$. Near $\rho_0$, $\Phi(s)=(m_0/\rho_0)/(s-\rho_0)+O(1)$, and $c/(s-\Theta)$ is bounded near $\rho_0$ because $\gamma_0\ne0$. Since $\sigma+i\gamma_0-\rho_0=\sigma-\Theta$, this gives $(\sigma-\Theta)H(\sigma+i\gamma_0)\to m_0/\rho_0$, and likewise $(\sigma-\Theta)H(\sigma-i\gamma_0)\to m_0/\bar\rho_0$ by (Z3). Therefore
$$(\sigma-\Theta)K(\sigma)\to c+m_0\Re\Bigl(\frac{e^{i\varphi}}{\rho_0}\Bigr).$$
Choose $\varphi$ with $e^{i\varphi}/\rho_0=-1/\lvert\rho_0\rvert$. The limit is $c-m_0/\lvert\rho_0\rvert<0$, so $K(\sigma)\to-\infty$, which contradicts $K\ge-B$. Hence $\psi(x)>x+cx^\Theta$ for arbitrarily large $x$, for every $c<m_0/\lvert\rho_0\rvert$. For the lower limit take $A(x)=cx^\Theta+\psi(x)-x$, $H=c/(s-\Theta)-\Phi$ and $e^{i\varphi}/\rho_0=1/\lvert\rho_0\rvert$. $\square$

*Proof of 3.* If $\Theta>\tfrac12$, part 1 with $\varepsilon=(\Theta-\tfrac12)/2$ shows that $(\psi(x)-x)/\sqrt x$ exceeds $x^{(\Theta-1/2)/2}$, and is below $-x^{(\Theta-1/2)/2}$, for arbitrarily large $x$; both limits are infinite. If $\Theta=\tfrac12$, then $\rho_1$ is a zero with real part $\Theta$ by (Z4), and part 2 applies with $m_0\ge1$. $\square$

Theorem 3 is [MNT, Theorems 15.2–15.3, pp. 464–466], and MNT credits it "in substance" to E. Schmidt (1903) [MNT, Notes §15.3, p. 482]. The nonnegative kernel $1+\cos(\varphi-\gamma_0\log x)$ is what lets a *complex* zero be seen by a theorem about *real* singularities: it shifts the pole at $\rho_0$ onto the real point $\Theta$ with a residue of the chosen sign.

**Corollary 2 (the global one-sided criterion).** *If there are $C$ and $\theta<1$ with $\psi(x)-x\le Cx^\theta$ for all large $x$, then $\zeta(s)\ne0$ for $\Re s>\theta$.* [Expository]

*Proof.* If $\Theta>\theta$, part 1 of Theorem 3 with $\varepsilon=(\Theta-\theta)/2$ gives $\psi(x)-x>x^{(\Theta+\theta)/2}>Cx^\theta$ for arbitrarily large $x$. $\square$

Corollary 2 is the global ancestor of [Theorem 3.6](03-landau-window-criterion.md#345-the-landau-window-criterion-landau_window-lemmal-zerofree_of_rpow_window), whose hypothesis is a bound of the same kind on windows only.

## The sign of $\sum_{n\le x}(\Lambda(n)-1)$

The question of the sign of the remainder in the prime number theorem is the subject of Pólya's 1930 note in the Göttingen *Nachrichten*. Landau's theorem gives the qualitative answer for the plain partial sums $S(x)=\sum_{n\le x}(\Lambda(n)-1)=\psi(x)-\lfloor x\rfloor$ with very little input.

**Proposition 4.** *Neither $S(x)\ge0$ for all large $x$ nor $S(x)\le0$ for all large $x$. The proof uses only (Z1), (Z2) and the existence of one zero of $\zeta$ with positive real part.* [Expository]

*Proof.* For $\Re s>1$, partial summation gives
$$\int_1^\infty S(x)x^{-s-1}\,dx=\frac1s\sum_{n\ge1}\frac{\Lambda(n)-1}{n^s}=\frac1s\Bigl(-\frac{\zeta'(s)}{\zeta(s)}-\zeta(s)\Bigr)=:H(s).$$
By (Z1), $-\zeta'/\zeta=1/(s-1)+O(1)$ and $\zeta=1/(s-1)+O(1)$ near $1$, so the poles cancel and $H$ is holomorphic at $1$. By (Z2), $H$ is holomorphic on the whole ray $(0,\infty)$, and it is meromorphic on $\Re s>0$. If $S$ had eventually constant sign, Theorem 2 with $\theta=0$ would make $H$ holomorphic on $\Re s>0$. But at a zero $\rho$ with $\Re\rho>0$, $\zeta$ is holomorphic and $-\zeta'/\zeta$ has a pole of residue $-m(\rho)$, so $H$ has a pole. $\square$

No size information enters, and none comes out. Pólya's quantitative statement concerns the number $V(T)$ of sign changes of $\psi(x)-x$ on $[1,T]$: as quoted by Grześkowiak–Kaczorowski–Pańkowski–Radziejewski, Pólya proved
$$\limsup_{T\to\infty}\frac{V(T)}{\log T}\ge\frac{\gamma_1}\pi=4.4993\ldots.$$
Kaczorowski later proved the same constant for the $\liminf$, and the bound has since been raised to $\gamma_1/\pi+1/60$ [GKPR 2024/2026, Introduction, pp. 1–2]. The constant has a direct reading: the slowest wave $\cos(\gamma_1\log x+\varphi)$ in the explicit formula changes sign $\gamma_1/\pi$ times per unit of $\log x$. [Paper; Pólya's note itself was not accessible to us (EuDML returned 403), so its statement is taken from GKPR.] Example 3 shows both sides of this reading. The smoothed remainder $G$ changes sign $6.51$ times per unit of $\log y$ on $[10^3,10^6]$, more than the $4.50$ of the first wave, because higher zeros add sign changes of their own.

## Controls: what fails without positivity

**1. Alternating coefficients.** $\eta(s)=\sum(-1)^{n-1}n^{-s}$ converges for $\Re s>0$ and diverges at $s=0$, so its abscissa of convergence is $0$. Yet $\eta(s)=(1-2^{1-s})\zeta(s)$ is entire [MNT, p. 16], so Theorem 1 fails without the sign condition. Theorem 2 fails as well: $H=\eta$ is holomorphic everywhere, but the series converges absolutely only for $\Re s>1$.

**2. Widder's integral.** For $g(t)=e^t\sin(e^t)$, the integral $F(s)=\int_0^\infty g(t)e^{-st}dt=\int_1^\infty\sin(x)x^{-s}dx$ has abscissa of convergence $0$. Integration by parts gives
$$F(s)=\cos1-s\int_1^\infty\cos(x)\,x^{-s-1}\,dx,$$
valid for $\Re s>-1$, and repeating the step continues $F$ to an entire function [Widder, Ch. II §5, p. 58]. At $s=-1/2$ the raw integrals $\int_1^X\sin(x)\sqrt x\,dx$ take the values $20.0,\ -17.5,\ 4.5,\ 16.7$ for $X=500,1000,1500,2000$, while the continued value is $F(-1/2)\approx0.27$.

**3. A one-sided bound that is not eventual.** In Theorems 2 and 3 the sign must hold on a whole tail $[T_0,\infty)$. A bound $g\le R$ that holds only on scattered windows $[U,(1+\delta)U]$ gives no control of the Taylor series in the proof of Theorem 1, because the coefficients $\int t^ke^{-at}g(t)\,dt/k!$ need not be nonnegative. That is precisely the situation of Chapter 3.

## How Chapter 3 localizes the global theorem

The chapter keeps the analytic package of Theorem 1 and changes how positivity is spent. The comparison below cites the chapter's statements and the archive declarations, all read locally [Lean, read]; it does not restate their proofs.

1. **The package.** [Definition 3.3 (`PoleData g Φ Z`)](03-landau-window-criterion.md#333-abstract-laplace-pole-packages-poledata) asks for a Laplace transform on $\Re s>2$ of a function with $\lvert g(u)\rvert\le C_0e^{2u}$, meromorphic continuation to $\Re s>0$ with simple poles on a discrete set $Z$, and a *strictly positive real residue at every real pole* (`Deduction.PoleData`, `LandauZeroFreeCriterion.lean:15–23`). The last clause replaces the positivity of the measure in Theorem 1. In Theorem 3 the analogous fact is that $\Phi$ has residue $m/\rho$ at a zero and that $\zeta$ has no real zeros; in `PoleData` it is an axiom of the package, verified for character families in Theorem 3.2.
2. **The coefficients.** The proof of Theorem 1 uses the Taylor coefficients $\frac{(-1)^k}{k!}f^{(k)}(a)=\int t^ke^{-at}d\mu/k!$ at $a=\sigma_c+1$ and sums them over all $k$. Chapter 3 uses the same coefficients at a fixed $\sigma>2$ (`landau_coeff`, `LandauCoeff.lean:10–28`). It looks at a *single* index $k\approx(1+\delta/2)\sigma U$, where the kernel $u^ke^{-\sigma u}/k!$ concentrates on the window $[U,(1+\delta)U]$ ([Lemma 3.4](03-landau-window-criterion.md#343-one-sided-kernel-inequality-and-tail-concentration), `landau_window_key`, `landauWindow.lean:40–73`). Positivity is needed only where the kernel lives, which is why a bound on windows suffices.
3. **Real poles.** In Theorem 1 the contradiction comes from convergence to the left of $\sigma_c$. In `landau_window` (`landauWindow.lean:83–166`), Case B treats a real pole $\beta$ nearest to $\sigma$: its positive residue makes $\Re A_k(\sigma)\approx c/(\sigma-\beta)^{k+1}$ large and positive, which contradicts the window bound at the same $k$ (`landau_window_contra`, `landauWindow.lean:20–38`).
4. **Complex poles.** Theorem 3(2) moves a complex zero to the real axis with the kernel $1+\cos(\varphi-\gamma_0\log x)$, which needs the sign of $A$ on a full tail. The chapter instead moves the *expansion point* to $\sigma+i\gamma$, chosen so that a single pole is strictly nearest (`landau_nearest_equi`, `landau_nearest`, `LandauNearest.lean:10–109`; [§3.2.2](03-landau-window-criterion.md#322-two-complex-poles-and-why-vertical-perturbation-avoids-turáns-lemma), [§3.4.4](03-landau-window-criterion.md#344-geometric-pole-dichotomy-and-vertical-perturbation)). The inequality $\lvert A_k(\sigma+i\gamma)\rvert+\Re A_k(\sigma)\le2\int R\,w_k$ plays the role of the nonnegative kernel.
5. **The normalization.** Theorem 3 uses $\psi(x)-x$ and the Mellin weight $x^{-s-1}$. The chapter uses the Riesz ramp $(y/n-1)_+$, whose Mellin transform is $n^{-s}/(s(s-1))$ (`mellin_ramp`, `MellinRamp.lean:10–51`; [Proposition 3.1](03-landau-window-criterion.md#341-mellin-transforms-and-realization-of-poledata)). A zero then contributes $-y^\rho/(\rho(\rho-1))$, which decays like $\lvert\gamma\rvert^{-2}$; Example 3 checks the resulting explicit formula numerically.
6. **The conclusion.** Corollary 2 is the global statement "one-sided bound for all large $x$ $\Rightarrow$ no zeros in $\Re s>\theta$". [Theorem 3.6](03-landau-window-criterion.md#345-the-landau-window-criterion-landau_window-lemmal-zerofree_of_rpow_window) proves the same implication for the positive character combination $G_m$ when the bound holds only on windows $[Y,Y^{1+\delta}]$ for arbitrarily large $Y$ (`WindowHypU`, `LandauZeroFreeCriterion.lean:25–29`).

## Notes

- **Status.** Theorems 1–3, Corollaries 1–2 and Proposition 4 are textbook proofs written for this page [Expository]. The A2 archive contains no formal version of Landau's global theorem; the declarations in the last section are its windowed replacements and were read in full. The facts (Z1)–(Z4) are cited from Montgomery–Vaughan and Odlyzko's table [Paper]. The numerical examples are a computation certificate, not part of any proof.
- **History.** Theorem 1 is Landau's (1905), extending Vivanti (1893) and Pringsheim (1894) for power series [MNT, Notes §1.4, p. 32]. Schmidt (1903) proved $\psi(x)-x=\Omega_\pm(x^{1/2})$; MNT present Theorems 15.2–15.3 by Landau's method. Chapter 3, §3.1 cites Landau (1905) and Pólya (1930) for the same positivity mechanism.
- **What is not proved here.** Littlewood's $\Omega_\pm(x^{1/2}\log\log\log x)$ [MNT, Thm 15.11] and Pólya's sign-change count need finer tools (Dirichlet's approximation theorem, Riesz products) and are only quoted.
