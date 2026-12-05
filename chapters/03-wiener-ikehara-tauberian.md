# The Wiener–Ikehara Tauberian theorem

> **[Expository]** Classical companion to Chapter 3 and outline node P5. [Sources and declaration map](../sources/SOURCES.md#ch03-wiener-ikehara-sources)

## Motivation

The Landau-window criterion starts with a real, Riesz-smoothed remainder $g_F(u)$, where $u=\log y$. On arbitrarily late intervals $[U,(1+\delta)U]$, it has a one-sided bound of size $Ce^{\theta u}$. The Laplace transform in `PoleData` initially converges for $\Re s>2$ and has specified isolated poles in $\Re s>0$, with strictly positive residues at real poles. Chapter 3 compares derivatives at an interior real center and at a vertically displaced center. The window bound controls the derivatives through positive gamma weights, and a pole to the right of $\theta$ would force faster growth. The output is exclusion of those poles, and hence zero-freeness for the admissible character family. [Chapter 3, `PoleData`](03-landau-window-criterion.md#333-abstract-laplace-pole-packages-poledata) · [Theorem 3.6](03-landau-window-criterion.md#345-the-landau-window-criterion-landau_window-lemmal-zerofree_of_rpow_window)

Wiener–Ikehara starts with a nondecreasing count $A$ and asks whether the pole of its Laplace–Stieltjes transform at $1$ describes the count at every large argument. Its analytic input is continuity *along the entire boundary* $\Re s=1$ after subtraction of $c/(s-1)$. On each finite frequency interval this supplies ordinary integrable boundary data and uniform convergence from the right. Positive Fejér kernels turn those data into limits of translated averages, and monotonicity turns the averages into a pointwise asymptotic. P5 takes a spatial inequality as input and obtains pole exclusion. Here boundary regularity is the input, and the asymptotic of a positive measure is the output.

## Examples

**1. A main term and a smaller exponential.** For $x\ge0$ let $A(x)=e^x+e^{x/2}-2$. Then $A(0)=0$ and $A'(x)=e^x+\tfrac12 e^{x/2}>0$. Direct integration gives
$$
 f(s)=\frac{1}{s-1}+\frac{1}{2(s-1/2)}.
$$
The second term is holomorphic on a neighborhood of the closed right half-plane $\Re s\ge1$, and $e^{-x}A(x)\to1$.

**2. A pair of additional boundary poles.** Choose $0<a<1$ and let $A(x)=\sum_{1\le n\le e^x}(1+a\cos(\log n))$ for $x\ge0$. Every jump is positive. The transform is absolutely convergent for $\Re s>1$ and equals
$$
 f(s)=\zeta(s)+\frac{a}{2}\bigl(\zeta(s-i)+\zeta(s+i)\bigr).
$$
Subtracting $1/(s-1)$ leaves simple poles at $1+i$ and $1-i$, each of residue $a/2$. In the original variable $y=e^x$, compare the sum of $n^i$ with $\int_1^y t^i\,dt$. On each full unit interval the sum–integral error is bounded by the integral of $|(t^i)'|=1/t$ there. The final endpoint and partial interval cost $O(1)$, so
$$
 \sum_{n\le y}n^i=\frac{y^{1+i}-1}{1+i}+O(1+\log y),
 \qquad
 e^{-x}A(x)=1+\frac{a}{2}(\cos x+\sin x)+O((1+x)e^{-x}).
$$
At $x=2\pi k$ and $x=(2k+1)\pi$ this gives distinct limits $1+a/2$ and $1-a/2$. Even though the pole-subtracted transform is holomorphic near the real point $1$, the count still oscillates on its main-term scale.

**3. A continuous boundary and a nonmonotone count.** For integers $n\ge1$ put $w_n=e^{-n}/4$ and $b_n(x)=\max(1-|x-n|/w_n,0)$. The triangular tents have disjoint supports. With $b(x)=\sum_{n\ge1}b_n(x)$, let $A(x)=e^x(1+b(x))$ on $[0,\infty)$, extended by zero on the negative half-line. This function has locally bounded variation and $A(0)=1$. It drops from $2e^n$ at $n$ to $e^{n+w_n}$ at $n+w_n$. The weighted total variation of $d(e^x b_n(x))$ is bounded by a constant depending on $\sigma$ times $e^{-(\sigma-1)n}$ for $\Re s=\sigma>1$. Indeed, $\int |b_n'|=2$, $\int b_n=w_n$, and the support lies within $1/4$ of $n$. The sum of these bounds is finite, and the base function contributes its atom at $0$ and the density $e^x$.

Integration by parts, including the atom at zero and using $|A(x)|\le2e^x$, gives
$$
 f(s)=\frac{s}{s-1}+s\int_0^\infty e^{-(s-1)x}b(x)\,dx
 \qquad(\Re s>1).
$$
Since $\int_0^\infty b(x)\,dx=\sum_n w_n<\infty$, dominated convergence extends the integral continuously to $\Re s\ge1$. Thus $f(s)-1/(s-1)$ has the required continuity. The normalized count equals $2$ at the centers and $1$ at the right endpoints of the tents. Narrow deviations can survive the pointwise limit even when they have finite total normalized area.

## Definitions and theorem

Use a right-continuous, nondecreasing real function $A$ on $[0,\infty)$ and extend it by zero to $x<0$. In the cumulative-mass convention $dA$ is the possibly signed Lebesgue–Stieltjes measure, with $dA([0,x])=A(x)$ and an atom of size $A(0)$ at zero. We first take $A(0)\ge0$. For a general nondecreasing $A$, subtract its initial value from $A$ on $[0,\infty)$. This replaces $f$ by $f-A(0)$ and preserves the asserted limit. A non-right-continuous monotone representative can be handled by taking $A_+(x)=A(x+)$ to define its Stieltjes measure. For $x\ge h>0$, $A_+(x-h)\le A(x)\le A_+(x)$, so the limit for $A_+$ implies the limit for $A$ on letting $h\downarrow0$.

**Theorem (Wiener–Ikehara).** Suppose
$$
 f(s)=\int_{[0,\infty)} e^{-s x}\,dA(x)
$$
converges for $\Re s>1$, and $H(s)=f(s)-c/(s-1)$ extends continuously to $\Re s\ge1$. Then
$$
 \lim_{x\to\infty} e^{-x}A(x)=c.
$$
In particular $c\ge0$. For $c>0$ this says $A(x)\sim c e^x$, and for $c=0$ it says $A(x)=o(e^x)$. Continuity here is in the relative topology of the closed half-plane. It gives uniform convergence $H(1+\epsilon+it)\to H(1+it)$ for $t$ in each compact interval by uniform continuity on compact rectangles. [Classical statement and stronger boundary hypotheses](../sources/SOURCES.md#ch03-wiener-ikehara-sources)

## Lemmas

**Lemma 1 (From cumulative mass to a Laplace transform).** Set $B(x)=e^{-x}A(x)$ for $x\ge0$ and $B(x)=0$ for $x<0$. For $\Re z>0$,
$$
 \int_0^\infty e^{-zx}B(x)\,dx=\frac{f(1+z)}{1+z}.
$$
Consequently the Laplace transform of $B-c\mathbf 1_{[0,\infty)}$ is
$$
 G(z)=\frac{H(1+z)-c}{1+z},\qquad \Re z>0,
$$
and $G$ is continuous up to the imaginary axis.

**Proof.** Monotonicity and the positive normalization give a positive measure $\mu=dA$. For $\sigma>1$, Tonelli and $A(x)=\mu([0,x])$ give $\int_0^\infty e^{-\sigma x}A(x)\,dx=f(\sigma)/\sigma$. This also supplies absolute integrability for complex Fubini:
$$
 \int_0^\infty e^{-s x}A(x)\,dx
 =\int_{[0,\infty)}\int_t^\infty e^{-s x}\,dx\,d\mu(t)
 =\frac{f(s)}s.
$$
Use $s=1+z$ and subtract $c/z$. For real $\epsilon>0$, $\epsilon f(1+\epsilon)\ge0$, and it tends to $c$ by continuity of $H$. Thus $c$ is real and nonnegative. $\square$

**Lemma 2 (The real-line Fejér kernels).** For $R>0$ let
$$
 K_R(v)=\frac{1}{2\pi}\int_{-R}^R (1-|t|/R)e^{itv}\,dt
       =\frac{R}{2\pi}\left(\frac{\sin(Rv/2)}{Rv/2}\right)^2 .
$$
The quotient at $v=0$ is defined by continuity. The kernel is even, nonnegative, has integral $1$, and for $d>0$ its mass on $|v|>d$ is at most $4/(\pi R d)$.

**Proof.** Integrate the even cosine integral on $[0,R]$ to get $(1-\cos(Rv))/(\pi R v^2)$ for $v\ne0$. In the book's Fourier convention with phase $-2\pi itv$, the transform of $\mathbf 1_{[-1/2,1/2]}$ is $\sin(\pi v)/(\pi v)$, and Plancherel gives its squared integral as $1$. Scaling by $Rv/(2\pi)$ gives the asserted mass. The estimate $K_R(v)\le2/(\pi Rv^2)$ gives the tail bound by integration on both half-lines. The factor $1/(2\pi)$ in the display accounts for using angular frequency $t$. [Paley–Wiener companion, rectangular-band example](REAL_LINE_L2_PALEY_WIENER_TEXTBOOK_EN.md#two-frequency-windows) $\square$

**Lemma 3 (Boundary averages).** For every fixed $R>0$, the integral
$$
 I_R(X)=\int_{\mathbb R}B(x)K_R(X-x)\,dx
$$
is finite at every real $X$ and tends to $c$ as $X\to+\infty$.

**Proof.** Fix $\epsilon>0$. The first lemma makes $e^{-\epsilon x}(B(x)-c)$ integrable on the positive half-line. The finite frequency interval and this absolute integrability permit Fubini:
$$
 \int_0^\infty e^{-\epsilon x}(B(x)-c)K_R(X-x)\,dx
 =\frac{1}{2\pi}\int_{-R}^R (1-|t|/R)G(\epsilon+it)e^{itX}\,dt .
$$
Take $\epsilon\downarrow0$ with $R$ and $X$ fixed. The right side converges by uniform convergence on the compact frequency interval. On the left use monotone convergence on the term with $B(x)K_R(X-x)$, which is nonnegative by the positive normalization and monotonicity of $A$. Use dominated convergence on the constant term, bounded in modulus by $cK_R(X-x)$. This proves finiteness and the identity
$$
 I_R(X)-c\int_0^\infty K_R(X-x)\,dx
 =\frac{1}{2\pi}\int_{-R}^R (1-|t|/R)G(it)e^{itX}\,dt .
$$
The integral on the right tends to zero by Riemann–Lebesgue. In this case its amplitude is continuous on $[-R,R]$, so it can be approximated in $L^1$ by a finite step function. Each step contributes a multiple of $(e^{ibX}-e^{iaX})/(iX)$ for endpoints $a,b$, which tends to zero. The error is at most the $L^1$ approximation error divided by $2\pi$. Finally $\int_0^\infty K_R(X-x)\,dx=\int_{-\infty}^{X}K_R(v)\,dv\to1$. $\square$

## Proof of the theorem

**Boundedness from monotonicity to the right.** For $v\ge0$ and $X\ge0$,
$$
 B(X+v)\ge e^{-v}B(X).
$$
This is precisely $A(X+v)\ge A(X)$ after multiplying by $e^{-X-v}$. For one fixed $R>0$, $K_R$ is strictly positive at zero and continuous there. Fix $d>0$ and write $m_0=\int_0^d K_R(v)\,dv>0$. By evenness and nonnegativity of the kernel and $B$,
$$
 I_R(X)\ge \int_0^d B(X+v)K_R(v)\,dv\ge e^{-d}m_0 B(X).
$$
Lemma 3 bounds $I_R(X)$ for all sufficiently large $X$. On a bounded interval $[0,T]$, monotonicity gives $0\le B(X)\le A(T)$. Thus $0\le B(X)\le M$ on the whole real line for some finite $M$. Only one finite band was needed for this step.

**Upper bound from a kernel centered just to the right.** Fix $h>0$, choose $R>0$, and write $m_R=\int_{-h/2}^{h/2}K_R(v)\,dv$. Centering at $X+h/2$ puts mass $m_R$ on $[X,X+h]$. There $B(x)\ge e^{-h}B(X)$ by monotonicity. Dropping the nonnegative remainder gives
$$
 I_R(X+h/2)\ge e^{-h} m_R B(X).
$$
Taking the upper limit as $X\to\infty$ yields $\limsup B(X)\le e^h c/m_R$.

**Lower bound from a kernel centered just to the left.** For $X\ge h$ and $x\in[X-h,X]$, monotonicity now gives $B(x)\le e^h B(X)$. Center at $X-h/2$, and use the previously obtained bound $M$ on the complement of that interval:
$$
 I_R(X-h/2)\le e^h m_R B(X)+M(1-m_R).
$$
Taking the lower limit yields $\liminf B(X)\ge e^{-h}(c-M(1-m_R))/m_R$. For each $h>0$, the Fejér tail estimate gives $m_R\to1$ as $R\to\infty$. Hence
$$
 e^{-h}c\le\liminf_{X\to\infty} B(X)\le
 \limsup_{X\to\infty} B(X)\le e^h c .
$$
Let $h\downarrow0$. The order is to take $X\to\infty$ for each fixed band, then widen the band, then shrink the spatial interval. The proof uses continuity only on compact pieces of the boundary, with no bound as $|t|\to\infty$. $\square$

### Corollary (The prime number theorem in Chebyshev form)

Let $\Lambda(p^k)=\log p$ for prime powers with $k\ge1$, with $\Lambda(n)=0$ otherwise, and put $\psi(y)=\sum_{n\le y}\Lambda(n)$. Then $\psi(y)\sim y$.

**Proof.** Take $A(x)=\psi(e^x)$. It is nondecreasing and right-continuous, with jumps $\Lambda(n)$ at $\log n$. Its transform is the absolutely convergent series $\sum_{n\ge1}\Lambda(n)n^{-s}$ for $\Re s>1$, by $0\le\Lambda(n)\le\log n$. The Euler product gives $\zeta(s)\ne0$ there and yields
$$
 f(s)=\sum_p\sum_{k\ge1}(\log p)p^{-ks}
     =-\frac{\zeta'(s)}{\zeta(s)}.
$$
The differentiation and regrouping are valid by absolute locally uniform convergence on $\Re s>1$, using the same $\log n$ majorant. [Korevaar, §2, (2.3)–(2.6)](../sources/SOURCES.md#ch03-wiener-ikehara-sources)

The meromorphic continuation of $\zeta$ has a simple pole at $1$ of residue $1$ and is holomorphic at the other points on $\Re s=1$. The classical nonvanishing theorem gives $\zeta(1+it)\ne0$ for $t\ne0$. Thus $-\zeta'/\zeta$ is holomorphic in a neighborhood of each such point. Near $1$ write $\zeta(s)=U(s)/(s-1)$, with $U$ holomorphic and $U(1)=1$. Then on a punctured neighborhood
$$
 -\frac{\zeta'(s)}{\zeta(s)}=\frac1{s-1}-\frac{U'(s)}{U(s)}.
$$
The final quotient is holomorphic at $1$. These local continuations give the continuous extension of $f(s)-1/(s-1)$, with $c=1$. Wiener–Ikehara gives $e^{-x}\psi(e^x)\to1$, hence $\psi(y)/y\to1$ by putting $x=\log y$. [Pole and continuation, DLMF §25.2(i)](https://dlmf.nist.gov/25.2#i) · [Nonvanishing, DLMF §25.10(i)](https://dlmf.nist.gov/25.10#i) · [Chapter 3, Theorem 3.6(2)](03-landau-window-criterion.md#345-the-landau-window-criterion-landau_window-lemmal-zerofree_of_rpow_window) $\square$

## Notes

**Newman and Korevaar.** Newman’s 1980 proof uses a modified Cauchy contour for an analytic continuation problem with bounded Dirichlet coefficients, then applies the resulting convergence theorem in the prime number theorem. Korevaar’s 2006 paper adapts the contour method to bounded functions with Laplace transforms. Theorem 3.1 controls integrals over translated intervals by a finite boundary integral and a bandwidth error, and §5 obtains the boundedness needed in the general Wiener–Ikehara theorem. Here the sinc-squared kernel supplies an exact identity for the *smoothed* integrals. Riemann–Lebesgue gives their limit, and translating and concentrating that same positive kernel gives the upper and lower bounds. Newman’s second proof uses monotonicity on short intervals on both sides of the evaluation point. Korevaar formulates the corresponding one-sided control as slow decrease. [Newman, pp. 693–696 · Korevaar, §§3–5](../sources/SOURCES.md#ch03-wiener-ikehara-sources)

**Reading alongside Chapter 3.** The real-line Paley–Wiener companion supplies the sinc normalization, Abel–Plana illustrates a boundary identity obtained by contour shifting, and Jensen explains how zeros are counted inside a disk. The latter two are comparisons in method. This proof works by approaching a vertical line from the right. Its arithmetic corollary uses the classical zeta inputs shared with Chapter 3’s `PoleData` construction. The archive records a separate quantitative route through contour shifts and prime-sum estimates. [Abel–Plana](03-abel-plana-summation.md) · [Jensen](DISK_JENSEN_FORMULA_AND_ZERO_COUNT_TEXTBOOK_EN.md) · [Paley–Wiener](REAL_LINE_L2_PALEY_WIENER_TEXTBOOK_EN.md) · [Source map](../sources/SOURCES.md#ch03-wiener-ikehara-sources)
