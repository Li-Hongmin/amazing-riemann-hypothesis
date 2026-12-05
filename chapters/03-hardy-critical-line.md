# Hardy's theorem: infinitely many zeros on the critical line

<a id="hardy-critical-line"></a>

> **[Expository]** Classical companion to Chapter 3. It defines Hardy's function $Z(t)=e^{i\theta(t)}\zeta(\frac12+it)$, proves that it is real and even, and gives a complete proof of Hardy's theorem (1914): $\zeta$ has infinitely many zeros on the line $\Re s=\frac12$. The route is Landau's: a theta-function (Mellin) identity bounds a weighted integral of $Z$ by $O(\delta^{-1/2})$, while the mean of $\zeta$ on the line forces $\int_T^{2T}\lvert Z\rvert\ge T-O(\sqrt T)$, and the two orders of magnitude cannot coexist if $Z$ keeps one sign. Every estimate carries an explicit constant. The page also states the Hardy–Littlewood, Selberg, Levinson and Conrey theorems (statements only), computes Gram points and the first failure of Gram's law, and shows by an anti-control why the two integral estimates alone cannot give a positive proportion of zeros. The function $\theta$, its Stirling expansion and the count $N(T)$ are taken from the published [Riemann–von Mangoldt page](03-riemann-von-mangoldt-zero-counting.md#riemann-von-mangoldt), and the Gamma bounds from [Stirling's formula in a sector](02-stirling-in-a-sector.md#corollary-4-the-uniform-o1s-remainder-in-a-sector). [Sources and declaration map](../sources/SOURCES.md#ch03-hardy-critical-line-sources)

## Motivation

The [Landau-window criterion](03-landau-window-criterion.md#345-the-landau-window-criterion-landau_window-lemmal-zerofree_of_rpow_window) of Chapter 3 is a statement about where zeros are *not*: one-sided bounds on prime sums rule out zeros with $\Re s>\theta$. The archive applies it with $\theta=\frac12$. Can $\frac12$ be lowered? Already one zero says no: Riemann's first zero $\frac12+14.1347\ldots i$ lies on the line, so no zero-free statement for $\Re s>\theta$ with $\theta<\frac12$ can hold for $\zeta$. Hardy's theorem says much more. There are zeros on the line at arbitrarily large height, so the exponent $\frac12$ cannot be improved even if finitely many zeros are discarded.

Before 1914 it was known that $\zeta$ has infinitely many zeros in the strip $0<\Re s<1$, and Bohr and Landau had just shown that most of them lie within any distance $\varepsilon$ of the line. That a single line could carry infinitely many of them was not known; Hardy's note in the *Comptes rendus* begins with exactly this announcement [Hardy1914, p. 1012]. The key object is a real function. On the critical line the functional equation makes $\Lambda(\frac12+it)=\pi^{-s/2}\Gamma(\frac s2)\zeta(s)$ real; dividing by the positive size of the Gamma factor leaves
$$Z(t)=e^{i\theta(t)}\zeta(\tfrac12+it),$$
which is real with $\lvert Z(t)\rvert=\lvert\zeta(\frac12+it)\rvert$. A zero of $\zeta$ on the line is a real zero of $Z$, and a sign change of $Z$ forces one. So the problem becomes: show that $Z$ changes sign infinitely often.

The proof compares two integrals. If $Z$ had one sign for $t>t_0$, then $\int_T^{2T}\lvert Z\rvert=\lvert\int_T^{2T}Z\rvert$. The second integral is small because $Z$ is a Fourier-type transform of a theta function, which is bounded in a precise sense. The first is large because $\zeta$ has mean value $1$ on the line. Titchmarsh's 1930 tract gives this argument in two pages [Titchmarsh1930, §3.31, pp. 47–49]; below every step is written out with constants.

## Examples

All numbers in this section come from the no-argument script `check.py` in the run directory listed in the [source register](../sources/SOURCES.md#ch03-hardy-critical-line-sources). It is pure Python, evaluates $\zeta$ by Euler–Maclaurin summation (and, above height $120$, by the Riemann–Siegel main sum with its first correction, checked against Euler–Maclaurin to $5\cdot10^{-4}$), and uses Odlyzko's table of the first $10^5$ zeros (SHA-256 checked). All 43 assertions pass. The numbers are a computation certificate, not part of any proof. [Checked]

**1. The first sign changes.** $Z(0)=\zeta(\frac12)=-1.460355$, and $Z$ stays negative on $(0,14.1347)$. Then
$$Z(14.0)=-0.1056,\quad Z(14.2)=+0.0520,\quad Z(20.0)=+1.1478,\quad Z(21.1)=-0.0882,\quad Z(25.0)=-0.0149,\quad Z(25.1)=+0.1236 .$$
On a grid of step $0.01$ in $(0,50]$, $Z$ changes sign exactly $10$ times, and bisection reproduces the first ten ordinates of the table to $10^{-8}$: $14.134725$, $21.022040$, $25.010858$, and so on. The imaginary part of $e^{i\theta(t)}\zeta(\frac12+it)$, computed in complex arithmetic, is below $10^{-9}$ at all seven test heights, as Lemma 1 predicts.

**2. Gram points and the first failure of Gram's law.** The Gram point $g_n$ is the solution of $\theta(g_n)=n\pi$ with $g_n\ge8$ (Lemma 7). At a Gram point $\zeta(\frac12+ig_n)=(-1)^nZ(g_n)$ is real, and *Gram's law* is the observation that it is usually positive, $(-1)^nZ(g_n)>0$.

| $n$ | $-1$ | $0$ | $1$ | $125$ | $126$ | $127$ |
|---|---|---|---|---|---|---|
| $g_n$ | $9.666908$ | $17.845600$ | $23.170283$ | $280.8024$ | $282.4547$ | $284.1045$ |
| $(-1)^nZ(g_n)$ | $>0$ | $>0$ | $>0$ | $+7.0032$ | $-0.0276$ | $+1.4283$ |

Gram's law holds for $-1\le n\le125$ and fails first at $n=126$. The interval $[g_{125},g_{126})$ contains no zero, and $[g_{126},g_{127})$ contains two, $\gamma_{127}=282.4651$ and $\gamma_{128}=283.2112$. This is the same place where the [Riemann–von Mangoldt page](03-riemann-von-mangoldt-zero-counting.md#examples) finds $\lvert S\rvert$ reaching $1$ for the first time: by its Theorem 1, $N(g_n)=n+1+S(g_n)$, so a Gram interval without a zero is exactly a drop of $S$ by $1$. Among the $10143$ Gram points below $10^4$, Gram's law holds at $9304$ ($91.7\%$) and fails at $839$.

**3. Sign changes in $[T,2T]$.** Hardy's theorem asserts only that sign changes never stop. The actual numbers are much larger. On grids of step $0.01$ or $0.02$:

| $[T,2T]$ | $[10,20]$ | $[100,200]$ | $[1000,2000]$ | $[5000,10000]$ |
|---|---|---|---|---|
| sign changes of $Z$ | $1$ | $50$ | $868$ | $5622$ |
| $N(2T)-N(T)$ from the table | $1$ | $50$ | $868$ | $5622$ |

Each sign change is a zero on the line, and $N$ counts all zeros in the strip, so in these four ranges every zero lies on the line and has odd order. [Checked, against [Community] data]

**4. The identity behind the proof.** Lemma 5 below states $\int_0^\infty W_\delta(t)Z(t)\,dt=\pi\bigl(2e^{i\varphi/4}\omega(e^{i\varphi})-e^{-i\varphi/4}\bigr)$ with $\varphi=\frac\pi2-\delta$. Numerically:

| $\delta$ | $\pi/2$ | $1$ | $1/2$ | $1/4$ |
|---|---|---|---|---|
| $\int_0^\infty W_\delta Z$ | $-2.870050$ | $-3.102324$ | $-4.140532$ | $-5.391024$ |
| right side | $-2.870050$ | $-3.102324$ | $-4.140532$ | $-5.391024$ |
| bound $\pi((\sin\delta)^{-1/2}+1)$ | $6.28$ | $6.57$ | $7.68$ | $9.46$ |
| $\int_0^\infty W_\delta\lvert Z\rvert$ | $2.8701$ | $3.1044$ | $4.2919$ | $7.0136$ |

The two sides agree to $10^{-9}$ for $\delta\ge1$ and to $10^{-5}$ for $\delta\le\frac12$. The right side is real, as it must be. As $\delta\to0$ it stays bounded: $-5.8554$, $-5.8109$, $-5.8055$, $-5.80497$ at $\delta=10^{-1},10^{-2},10^{-3},10^{-4}$, approaching $-2\pi\cos\frac\pi8=-5.804906$, while the crude bound used in the proof grows like $\delta^{-1/2}$. The integral of $W_\delta\lvert Z\rvert$ grows instead. Their ratio, $1.000$, $1.001$, $1.037$, $1.301$, measures how much cancellation the sign changes of $Z$ produce; the proof shows that this ratio is unbounded.

## Definitions

Throughout, $s=\sigma+it$. Powers of a complex number $x$ with $\Re x>0$ are principal, $x^{w}=e^{w\operatorname{Log}x}$, and $\operatorname{Arg}x\in(-\frac\pi2,\frac\pi2)$.

- **Completed zeta.** $\Lambda(s)=\pi^{-s/2}\Gamma(\frac s2)\zeta(s)$, holomorphic on $\mathbb C\setminus\{0,1\}$ (pinned Mathlib `completedRiemannZeta`).
- **Hardy's function.** With $\Phi$ the holomorphic logarithm of $\Gamma$ on $\mathbb C\setminus(-\infty,0]$ that is real on $(0,\infty)$ ([Stirling page, Theorem 3](02-stirling-in-a-sector.md#theorem-3-stirlings-formula-on-the-slit-plane)), put, for real $t$,
$$\theta(t)=\Im\Phi\bigl(\tfrac14+\tfrac{it}2\bigr)-\tfrac t2\log\pi,\qquad g(t)=\pi^{-1/4}\bigl\lvert\Gamma\bigl(\tfrac14+\tfrac{it}2\bigr)\bigr\rvert,\qquad Z(t)=e^{i\theta(t)}\zeta\bigl(\tfrac12+it\bigr).$$
This $\theta$ is the function of the [Riemann–von Mangoldt page](03-riemann-von-mangoldt-zero-counting.md#definitions).
- **Theta series.** For $\Re x>0$, $\omega(x)=\sum_{n\ge1}e^{-\pi n^2x}$.
- **Weights.** For $0<\delta<\frac\pi2$ put $\varphi=\frac\pi2-\delta$ and $W_\delta(t)=g(t)\cosh(\varphi t/2)$ for $t\ge0$.
- **Gram points.** For an integer $n\ge-1$, $g_n$ is the unique $t\ge8$ with $\theta(t)=n\pi$ (Lemma 7).
- **Counting functions.** $N(T)$ counts the nontrivial zeros with $0<\gamma<T$, as on the Riemann–von Mangoldt page; $N_0(T)$ counts the zeros $\frac12+i\gamma$ with $0<\gamma<T$.

**Inputs consumed.** Each is proved elsewhere in the book or in the pinned Mathlib.

- **(J1) The completed function.** $\Lambda(1-s)=\Lambda(s)$; $\Lambda(\overline s)=\overline{\Lambda(s)}$; $(s-1)\Lambda(s)\to1$ as $s\to1$; for $\Re s>1$, $\Lambda(s)=\sum_{n\ge1}\pi^{-s/2}\Gamma(\frac s2)n^{-s}$. Pinned Mathlib `completedRiemannZeta_one_sub` (`NumberTheory/LSeries/RiemannZeta.lean:106`), `completedRiemannZeta_residue_one` (`:111`), `completedZeta_eq_tsum_of_one_lt_re` (`:192`), `riemannZeta_conj` (`NumberTheory/Harmonic/ZetaAsymp.lean:458`) [Lean]; [Chapter 2, §2.3.2](02-functional-equations-and-primitive-characters.md#232-archimedean-gamma-factors-and-completed-l-functions).
- **(J2) Stirling.** $e^{\Phi}=\Gamma$, $\Phi(\overline z)=\overline{\Phi(z)}$, and $\Phi(z)=(z-\frac12)\operatorname{Log}z-z+\frac12\log2\pi+\mu(z)$ with $\mu$ holomorphic on the slit plane and $\lvert\mu(z)\rvert\le1/(8\sin^2(\delta/2)\lvert z\rvert)$ when $\lvert\operatorname{Arg}z\rvert\le\pi-\delta$; in particular $\lvert\mu(z)\rvert\le1/(4\lvert z\rvert)$ for $\Re z\ge0$ and $\le1/(2\lvert z\rvert)$ for $\lvert\operatorname{Arg}z\rvert\le\frac{2\pi}3$. [Stirling page, Theorem 3 and Corollary 4](02-stirling-in-a-sector.md#corollary-4-the-uniform-o1s-remainder-in-a-sector) [Expository].
- **(J3) Reflection and recursion.** $\Gamma(z)\Gamma(1-z)=\pi/\sin\pi z$ and $\Gamma(z+1)=z\Gamma(z)$; $\Gamma$ has simple poles at $0,-1,-2,\ldots$ and no zeros. [Chapter 2, §2.3.2.1](02-functional-equations-and-primitive-characters.md#2321-why-gamma-has-no-zeros-in-the-right-half-plane).
- **(J4) The Gamma term.** $\theta(t)=\frac t2\log\frac t{2\pi}-\frac t2-\frac\pi8+E(t)$ with $\lvert E(t)\rvert\le\frac{11}{16t}$ for $t>0$, and $E(t)=\frac1{48t}+O(t^{-2})$. [Riemann–von Mangoldt page, Lemma C](03-riemann-von-mangoldt-zero-counting.md#lemma-c-the-gamma-term) [Expository].
- **(J5) Contour integration.** Cauchy's theorem and the residue theorem on a rectangle, and the identity theorem, as used for the [finite rectangle in §4.8.7](04-auxiliary-prime-pairs-and-host-fields.md#487-mellin-inversion-and-the-finite-rectangle) and in [Lemma A of the Riemann–von Mangoldt page](03-riemann-von-mangoldt-zero-counting.md#lemma-a-the-argument-principle-on-a-rectangle).

## Lemmas

### Lemma 1 (Hardy's function is real)

**Lemma 1.** For real $t$:
(a) $\pi^{-s/2}\Gamma(\frac s2)=g(t)e^{i\theta(t)}$ at $s=\frac12+it$, hence $\Lambda(\frac12+it)=g(t)Z(t)$ with $g(t)>0$;
(b) $\Lambda(\frac12+it)$ and $Z(t)$ are real;
(c) $g$ and $Z$ are even and $\theta$ is odd;
(d) $\lvert Z(t)\rvert=\lvert\zeta(\frac12+it)\rvert$, and $Z(t)=0$ exactly when $\zeta(\frac12+it)=0$. If $Z(a)$ and $Z(b)$ have opposite signs, $\zeta$ vanishes at some $\frac12+i\gamma$ with $\gamma$ between $a$ and $b$.

*Proof.* (a) By (J2), $\Gamma(\frac14+\frac{it}2)=e^{\Re\Phi}e^{i\Im\Phi}=\lvert\Gamma(\frac14+\frac{it}2)\rvert e^{i\Im\Phi}$, and $\pi^{-s/2}=\pi^{-1/4}e^{-\frac{it}2\log\pi}$. Multiplying gives $g(t)e^{i\theta(t)}$; $g(t)>0$ because $\Gamma$ has no zeros (J3).
(b) Put $s=\frac12+it$, so $\overline s=1-s$. By (J1), $\overline{\Lambda(s)}=\Lambda(\overline s)=\Lambda(1-s)=\Lambda(s)$. Then $Z(t)=\Lambda(s)/g(t)$ is real.
(c) $\Phi(\overline z)=\overline{\Phi(z)}$ gives $\theta(-t)=-\theta(t)$ and $g(-t)=g(t)$. Then $Z(-t)=e^{-i\theta(t)}\zeta(\frac12-it)=\overline{e^{i\theta(t)}\zeta(\frac12+it)}=\overline{Z(t)}=Z(t)$, using $\zeta(\overline s)=\overline{\zeta(s)}$ and (b).
(d) $\lvert e^{i\theta}\rvert=1$, and $Z$ is continuous, so the intermediate value theorem applies. $\square$ [Expository]

### Lemma 2 (two Gamma estimates)

**Lemma 2.** (a) For $0\le u\le1$ and $\lvert v\rvert\ge1$, $\lvert\Gamma(u+iv)\rvert\le4\lvert v\rvert^{1/2}e^{-\pi\lvert v\rvert/2}$; and $\lvert\Gamma(\frac12+iv)\rvert=(\pi/\cosh\pi v)^{1/2}\le\sqrt{2\pi}\,e^{-\pi\lvert v\rvert/2}$ for all real $v$.
(b) For $t>0$, with $z=\frac14+\frac{it}2$,
$$g(t)e^{\pi t/4}=\pi^{-1/4}\sqrt{2\pi}\,\lvert z\rvert^{-1/4}e^{\varepsilon(t)},\qquad\lvert\varepsilon(t)\rvert\le\frac1{48t^2}+\frac1{2t}.$$

*Proof.* (a) By conjugation take $v\ge1$. With $z=u+iv$, $\operatorname{Arg}z=\frac\pi2-\arctan\frac uv$, and (J2) gives
$$\log\lvert\Gamma(z)\rvert=\bigl(u-\tfrac12\bigr)\log\lvert z\rvert-v\operatorname{Arg}z-u+\tfrac12\log2\pi+\Re\mu(z).$$
Here $v\arctan\frac uv\le u$, so $-v\operatorname{Arg}z-u\le-\frac{\pi v}2$; also $1\le\lvert z\rvert\le\sqrt2v$ gives $(u-\frac12)\log\lvert z\rvert\le\frac12\log(\sqrt2v)$, and $\lvert\mu(z)\rvert\le\frac14$. Hence $\lvert\Gamma(z)\rvert\le\sqrt{2\pi}\,2^{1/4}e^{1/4}v^{1/2}e^{-\pi v/2}<3.9\,v^{1/2}e^{-\pi v/2}$. For the second statement, (J3) at $z=\frac12+iv$ gives $\Gamma(\frac12+iv)\Gamma(\frac12-iv)=\pi/\sin(\frac\pi2+i\pi v)=\pi/\cosh\pi v$, and $\Gamma(\frac12-iv)=\overline{\Gamma(\frac12+iv)}$; finally $\cosh x\ge\frac12e^{\lvert x\rvert}$.
(b) Now $\Re z=\frac14$, $\Im z=\frac t2$, $\operatorname{Arg}z=\frac\pi2-\arctan\frac1{2t}$, and the same expansion gives $\log\lvert\Gamma(z)\rvert+\frac{\pi t}4=-\frac14\log\lvert z\rvert+\frac12\log2\pi+\varepsilon(t)$ with
$$\varepsilon(t)=\tfrac t2\arctan\tfrac1{2t}-\tfrac14+\Re\mu(z).$$
From $u-\frac{u^3}3\le\arctan u\le u$, the first two terms lie in $[-\frac1{48t^2},0]$, and $\lvert\mu(z)\rvert\le1/(4\lvert z\rvert)\le\frac1{2t}$. $\square$ [Expository]

So $W_\delta(t)$ behaves like a constant times $t^{-1/4}e^{-\delta t/2}$: the factor $e^{-\pi t/4}$ of the Gamma function is almost cancelled by $\cosh(\varphi t/2)$, and $\delta$ is the leftover rate of decay.

### Lemma 3 (Cahen–Mellin)

**Lemma 3.** For $\Re y>0$,
$$e^{-y}=\frac1{2\pi i}\int_{1-i\infty}^{1+i\infty}\Gamma(w)\,y^{-w}\,dw,$$
and the integral converges absolutely.

*Proof.* Let $\alpha=\lvert\operatorname{Arg}y\rvert<\frac\pi2$. For $w=u+iv$, $\lvert y^{-w}\rvert=\lvert y\rvert^{-u}e^{v\operatorname{Arg}y}\le\lvert y\rvert^{-u}e^{\alpha\lvert v\rvert}$. On $u=1$, Lemma 2(a) and $e^{\alpha\lvert v\rvert-\pi\lvert v\rvert/2}$ give absolute convergence.

Fix an integer $K\ge0$ and $V\ge1$, and integrate $\Gamma(w)y^{-w}$ around the rectangle with vertical sides $\Re w=1$ and $\Re w=-K-\frac12$ and horizontal sides $\Im w=\pm V$. Inside lie the poles $w=-k$, $0\le k\le K$. From $\Gamma(w)=\Gamma(w+k+1)/(w(w+1)\cdots(w+k))$ (J3), the residue of $\Gamma$ at $-k$ is $\Gamma(1)/((-k)(-k+1)\cdots(-1))=(-1)^k/k!$, so the residue of $\Gamma(w)y^{-w}$ is $(-y)^k/k!$.

*Horizontal sides.* For $w=u\pm iV$ with $-K-\frac12\le u\le1$, choose an integer $m\ge0$ with $u+m\in[0,1]$. Then $\lvert\Gamma(w)\rvert=\lvert\Gamma(w+m)\rvert/\prod_{j<m}\lvert w+j\rvert\le\lvert\Gamma(w+m)\rvert\le4V^{1/2}e^{-\pi V/2}$, since each $\lvert w+j\rvert\ge V\ge1$. With $\lvert y^{-w}\rvert\le\max(\lvert y\rvert^{-1},\lvert y\rvert^{K+1/2})e^{\alpha V}$, both sides tend to $0$ as $V\to\infty$.

*Left side.* On $w=-K-\frac12+iv$, $\Gamma(w)=\Gamma(\frac12+iv)/\prod_{j=0}^{K}(w+j)$ and $\lvert w+j\rvert\ge K-j+\frac12$, so $\lvert\Gamma(w)\rvert\le\lvert\Gamma(\frac12+iv)\rvert/\prod_{m=0}^K(m+\frac12)\le2\lvert\Gamma(\frac12+iv)\rvert/K!$. By Lemma 2(a) the left side contributes at most
$$\frac{\lvert y\rvert^{K+1/2}}{2\pi}\cdot\frac2{K!}\int_{-\infty}^\infty\sqrt{2\pi}\,e^{-(\pi/2-\alpha)\lvert v\rvert}\,dv=\frac{2\sqrt{2\pi}\,\lvert y\rvert^{K+1/2}}{\pi(\pi/2-\alpha)K!}.$$

Letting $V\to\infty$, the residue theorem (J5) gives $\frac1{2\pi i}\int_{(1)}=\sum_{k=0}^K(-y)^k/k!+R_K$ with $\lvert R_K\rvert$ at most the last display, which tends to $0$ as $K\to\infty$. $\square$ [Expository]

Hardy's note starts from this formula, which he attributes to Cahen's thesis [Hardy1914, p. 1012].

### Lemma 4 (an approximate formula and a bound for $\zeta$)

**Lemma 4.** (a) For every integer $N\ge1$ and every $s$ with $\Re s>0$, $s\ne1$,
$$\zeta(s)=\sum_{n\le N}n^{-s}+\frac{N^{1-s}}{s-1}-s\int_N^\infty\{u\}u^{-s-1}\,du.$$
(b) For $\frac12\le\sigma\le2$ and $\lvert t\rvert\ge4$, $\lvert\zeta(\sigma+it)\rvert\le5\lvert t\rvert^{1/2}$.

*Proof.* (a) For $\Re s>1$, partial summation with $\lfloor u\rfloor=u-\{u\}$ gives
$$\sum_{n>N}n^{-s}=\int_N^\infty u^{-s}\,d\lfloor u\rfloor=-N^{1-s}+s\int_N^\infty\lfloor u\rfloor u^{-s-1}\,du=\frac{N^{1-s}}{s-1}-s\int_N^\infty\{u\}u^{-s-1}\,du .$$
The last integral converges absolutely and locally uniformly on $\Re s>0$, so the right side of (a) is holomorphic on $\{\Re s>0\}\setminus\{1\}$. This set is connected, and the identity theorem (J5) extends the equality from $\Re s>1$.
(b) By $\zeta(\overline s)=\overline{\zeta(s)}$ take $t\ge4$, and let $N=\lfloor t\rfloor$, so $N\ge t-1\ge\frac34t$. The three terms of (a) are bounded by: $\sum_{n\le N}n^{-1/2}\le1+\int_1^Nu^{-1/2}du\le2\sqrt t-1$; $N^{1-\sigma}/\lvert s-1\rvert\le\sqrt N/t\le\frac12$; and $\lvert s\rvert\int_N^\infty u^{-\sigma-1}du=\lvert s\rvert N^{-\sigma}/\sigma\le2\lvert s\rvert N^{-1/2}\le2(t+\frac12)(\frac34t)^{-1/2}\le2.6\sqrt t$, using $\lvert s\rvert\le\sqrt{4+t^2}\le t+\frac12$. The total is below $4.6\sqrt t$. $\square$ [Expository]

The script finds $\max\lvert\zeta(\sigma+it)\rvert/\sqrt t=0.554$ over $\sigma\in\{\frac12,\frac34,1,\frac32,2\}$ and $t\in[4,200]$, so the constant $5$ is generous; only the exponent $\frac12$ matters below. [Checked]

### Lemma 5 (the theta identity and the weighted integral of $Z$)

**Lemma 5.** (a) For $\Re x>0$,
$$\frac1{2\pi}\int_{-\infty}^{\infty}\Lambda\bigl(\tfrac12+it\bigr)\,x^{-1/4-it/2}\,dt=2\omega(x)-x^{-1/2},$$
the integral converging absolutely.
(b) For $0<\delta<\frac\pi2$ and $\varphi=\frac\pi2-\delta$, the integral $\int_0^\infty W_\delta(t)Z(t)\,dt$ converges absolutely and
$$\int_0^\infty W_\delta(t)Z(t)\,dt=\pi\Bigl(2e^{i\varphi/4}\omega(e^{i\varphi})-e^{-i\varphi/4}\Bigr),\qquad\Bigl\lvert\int_0^\infty W_\delta(t)Z(t)\,dt\Bigr\rvert\le\pi\bigl((\sin\delta)^{-1/2}+1\bigr).$$

*Proof.* (a) Let $\alpha=\lvert\operatorname{Arg}x\rvert<\frac\pi2$. On the line $\Re s=2$, (J1) gives $\Lambda(s)x^{-s/2}=\sum_n\Gamma(\frac s2)(\pi n^2x)^{-s/2}$; here $(\pi n^2x)^{-s/2}=\pi^{-s/2}n^{-s}x^{-s/2}$ because $\pi n^2>0$. Substituting $w=\frac s2$ in Lemma 3 with $y=\pi n^2x$ gives $\frac1{2\pi i}\int_{(2)}\Gamma(\frac s2)(\pi n^2x)^{-s/2}ds=2e^{-\pi n^2x}$. The sum and the integral may be exchanged, since by Lemma 2(a)
$$\sum_n\int_{-\infty}^\infty\bigl\lvert\Gamma(1+\tfrac{iv}2)\bigr\rvert\,\lvert\pi n^2x\rvert^{-1}e^{\alpha\lvert v\rvert/2}\,dv<\infty .$$
Hence $\frac1{2\pi i}\int_{(2)}\Lambda(s)x^{-s/2}ds=2\omega(x)$.

Now move the line to $\Re s=\frac12$. On the rectangle $[\frac12,2]\times[-V,V]$, $\Lambda(s)x^{-s/2}$ is holomorphic except for a simple pole at $s=1$ with residue $x^{-1/2}$ by (J1). On the horizontal sides, $s=\sigma\pm iV$ with $V\ge8$, Lemma 2(a) with $u=\frac\sigma2\in[\frac14,1]$ and Lemma 4(b) give
$$\lvert\Lambda(s)x^{-s/2}\rvert\le\pi^{-\sigma/2}\cdot4\bigl(\tfrac V2\bigr)^{1/2}e^{-\pi V/4}\cdot5V^{1/2}\cdot\lvert x\rvert^{-\sigma/2}e^{\alpha V/2},$$
which tends to $0$ uniformly in $\sigma$ because $\alpha<\frac\pi2$. The same bound with $\sigma=\frac12$ shows that the integral on $\Re s=\frac12$ converges absolutely. The residue theorem (J5) and $V\to\infty$ give $\frac1{2\pi i}\int_{(1/2)}\Lambda(s)x^{-s/2}ds=2\omega(x)-x^{-1/2}$. With $s=\frac12+it$, $ds=i\,dt$, this is (a).

(b) Take $x=e^{i\varphi}$, so $\operatorname{Log}x=i\varphi$, $x^{-it/2}=e^{\varphi t/2}$ and $x^{-1/4}=e^{-i\varphi/4}$. By Lemma 1(a), $\Lambda(\frac12+it)=g(t)Z(t)$, and (a) becomes
$$\frac{e^{-i\varphi/4}}{2\pi}\int_{-\infty}^\infty g(t)Z(t)e^{\varphi t/2}\,dt=2\omega(e^{i\varphi})-e^{-i\varphi/2}.$$
Since $g$ and $Z$ are even (Lemma 1(c)), the integral is $2\int_0^\infty g(t)Z(t)\cosh(\varphi t/2)\,dt=2\int_0^\infty W_\delta Z$, and the identity follows on multiplying by $\pi e^{i\varphi/4}$. For the bound, $\Re e^{i\varphi}=\cos\varphi=\sin\delta$, and since $v\mapsto e^{-\pi v^2\sin\delta}$ decreases on $[0,\infty)$,
$$\lvert\omega(e^{i\varphi})\rvert\le\sum_{n\ge1}e^{-\pi n^2\sin\delta}\le\int_0^\infty e^{-\pi v^2\sin\delta}\,dv=\tfrac12(\sin\delta)^{-1/2}. \qquad\square$$
[Expository]

The left side of (b) is real, so the right side is real too; Example 4 confirms this numerically. Titchmarsh's formula 3.31(1) is (a) with $x$ replaced by $x/\pi$ and $Z$ normalized differently [Titchmarsh1930, p. 48].

### Lemma 6 (the mean of $\zeta$ on the line)

**Lemma 6.** For $T\ge4$,
$$\Bigl\lvert\int_T^{2T}\zeta\bigl(\tfrac12+it\bigr)\,dt-T\Bigr\rvert\le18.2\sqrt T+1.22,\qquad\text{hence}\qquad\int_T^{2T}\lvert Z(t)\rvert\,dt\ge T-18.2\sqrt T-1.22 .$$

*Proof.* The function $\zeta$ is holomorphic on the rectangle $[\frac12,2]\times[T,2T]$, which does not contain $1$. By Cauchy's theorem (J5),
$$i\int_T^{2T}\zeta\bigl(\tfrac12+it\bigr)\,dt=\int_{\frac12+iT}^{2+iT}\zeta(s)\,ds+\int_{2+iT}^{2+2iT}\zeta(s)\,ds+\int_{2+2iT}^{\frac12+2iT}\zeta(s)\,ds .$$
On $\Re s=2$ the Dirichlet series converges absolutely, and
$$\int_{2+iT}^{2+2iT}\zeta(s)\,ds=i\int_T^{2T}\Bigl(1+\sum_{n\ge2}n^{-2-it}\Bigr)dt=iT+i\sum_{n\ge2}n^{-2}\int_T^{2T}e^{-it\log n}\,dt,$$
with $\bigl\lvert\int_T^{2T}e^{-it\log n}dt\bigr\rvert\le2/\log n$. So the right edge is $iT$ up to $c_2=\sum_{n\ge2}2/(n^2\log n)=1.2110\ldots\le1.22$. The horizontal sides have length $\frac32$, and by Lemma 4(b) they contribute at most $\frac32\cdot5\sqrt T+\frac32\cdot5\sqrt{2T}=7.5(1+\sqrt2)\sqrt T\le18.2\sqrt T$. Finally $\int_T^{2T}\lvert Z\rvert=\int_T^{2T}\lvert\zeta(\frac12+it)\rvert\,dt\ge\bigl\lvert\int_T^{2T}\zeta(\frac12+it)\,dt\bigr\rvert$ by Lemma 1(d). $\square$ [Expository]

At $T=100$ and $T=1000$ the integral is $101.46+1.44i$ and $999.41-0.58i$, far closer to $T$ than the bound, while $\int_T^{2T}\lvert Z\rvert=159.9$ and $1781.0$. [Checked]

### Lemma 7 (Gram points)

**Lemma 7.** For $t\ge8$, $\theta'(t)\ge\frac12\bigl(\log\frac t{2\pi}-\frac{8.5}{t^2}\bigr)>0$. Moreover $\theta(8)<-\pi$ and $\theta(t)\to\infty$. Hence for every integer $n\ge-1$ there is exactly one $g_n\ge8$ with $\theta(g_n)=n\pi$, and $\zeta(\frac12+ig_n)=(-1)^nZ(g_n)$ is real.

*Proof.* Put $z=\frac14+\frac{it}2$; then $\theta'(t)=\frac12\Re\Phi'(z)-\frac12\log\pi$, and by (J2) $\Phi'(z)=\operatorname{Log}z-\frac1{2z}+\mu'(z)$. Every $w$ with $\lvert w-z\rvert\le\frac12\lvert z\rvert$ satisfies $\lvert w\rvert\ge\frac12\lvert z\rvert$ and $\lvert\operatorname{Arg}w-\operatorname{Arg}z\rvert\le\frac\pi6$, so $\lvert\operatorname{Arg}w\rvert\le\frac{2\pi}3$ and $\lvert\mu(w)\rvert\le1/(2\lvert w\rvert)\le1/\lvert z\rvert$ by (J2). Cauchy's estimate on that disk gives $\lvert\mu'(z)\rvert\le2/\lvert z\rvert^2\le8/t^2$. Also $\Re\operatorname{Log}z\ge\log\frac t2$ and $\Re\frac1{2z}=\frac1{8\lvert z\rvert^2}\le\frac1{2t^2}$. Together, $\theta'(t)\ge\frac12(\log\frac t{2\pi}-\frac{8.5}{t^2})$, which is positive for $t\ge8$ because $\log\frac8{2\pi}=0.2416>\frac{8.5}{64}$. By (J4), $\theta(8)\le4\log\frac8{2\pi}-4-\frac\pi8+\frac{11}{128}<-3.34<-\pi$, and $\theta(t)\to\infty$. Finally $Z(g_n)=e^{in\pi}\zeta(\frac12+ig_n)$. $\square$ [Expository]

So Gram's law, $(-1)^nZ(g_n)>0$, says that $\zeta(\frac12+ig_n)>0$. Heuristically $\zeta(\frac12+it)$ is $1$ plus oscillating terms, which explains why the law usually holds, and the Riemann–von Mangoldt identity $N(g_n)=n+1+S(g_n)$ explains why it must fail whenever $S$ moves by $1$ (Example 2).

## Hardy's theorem

### Theorem 8 (Hardy, 1914)

**Theorem 8.** For every $t_0\ge0$, $Z$ takes both signs on $(t_0,\infty)$. Consequently $\zeta$ has infinitely many zeros on the line $\Re s=\frac12$, at arbitrarily large heights, and $N_0(T)\to\infty$.

*Proof.* Suppose, for a contradiction, that there are $t_0\ge0$ and $\epsilon\in\{1,-1\}$ with $\epsilon Z(t)\ge0$ for all $t\ge t_0$. Put
$$K(t_0)=\int_0^{t_0}g(t)\cosh\bigl(\tfrac{\pi t}4\bigr)\lvert Z(t)\rvert\,dt<\infty .$$
Let $T\ge\max(t_0,4)$ and take $\delta=1/T$ in Lemma 5, so $\varphi=\frac\pi2-\frac1T$.

*Upper bound.* Since $0\le W_\delta(t)\le g(t)\cosh(\pi t/4)$ and $\epsilon Z\ge0$ on $[t_0,\infty)$,
$$\int_{t_0}^\infty W_\delta\lvert Z\rvert=\Bigl\lvert\int_{t_0}^\infty W_\delta Z\Bigr\rvert\le\Bigl\lvert\int_0^\infty W_\delta Z\Bigr\rvert+\int_0^{t_0}W_\delta\lvert Z\rvert\le\pi\bigl((\sin\tfrac1T)^{-1/2}+1\bigr)+K(t_0).$$
For $0<\delta\le\frac14$, $\sin\delta\ge\delta(1-\frac{\delta^2}6)\ge\delta(1-\frac1{96})$, so $\pi(\sin\frac1T)^{-1/2}\le3.16\sqrt T$. Thus
$$\int_T^{2T}W_\delta\lvert Z\rvert\le\int_{t_0}^\infty W_\delta\lvert Z\rvert\le3.16\sqrt T+\pi+K(t_0).\tag{U}$$

*Lower bound.* For $T\le t\le2T$: $\cosh(\varphi t/2)\ge\frac12e^{\pi t/4}e^{-\delta t/2}\ge\frac12e^{\pi t/4}e^{-1}$. By Lemma 2(b), $\lvert z\rvert^2=\frac1{16}+\frac{t^2}4\le(1.004\,T)^2$ and $\varepsilon(t)\ge-(\frac1{768}+\frac18)>-0.127$, so
$$W_\delta(t)\ge\tfrac12\pi^{-1/4}\sqrt{2\pi}\,e^{-1.127}(1.004\,T)^{-1/4}>0.30\,T^{-1/4}.$$
With Lemma 6,
$$\int_T^{2T}W_\delta\lvert Z\rvert\ge0.30\,T^{-1/4}\bigl(T-18.2\sqrt T-1.22\bigr).\tag{L}$$

Combining (L) and (U) and dividing by $\sqrt T$,
$$0.30\,T^{1/4}-5.46\,T^{-1/4}-0.37\,T^{-3/4}\le3.16+\frac{\pi+K(t_0)}{\sqrt T}$$
for every $T\ge\max(t_0,4)$. The left side tends to $\infty$ and the right side to $3.16$, a contradiction. So $Z$ takes both signs on $(t_0,\infty)$, and by Lemma 1(d) $\zeta$ has a zero $\frac12+i\gamma$ with $\gamma>t_0$. As $t_0$ is arbitrary, there are infinitely many. $\square$ [Expository]

The orders of magnitude are the whole proof. A one-signed $Z$ would make $\int_T^{2T}W_\delta\lvert Z\rvert$ as small as the weighted integral of $Z$ itself, which the theta series keeps at $O(\sqrt T)$. But $\lvert Z\rvert=\lvert\zeta\rvert$ has mean at least about $1$ on $[T,2T]$, and the weight is about $T^{-1/4}$ there, which forces order $T^{3/4}$. Example 4 shows the true size of the left side of Lemma 5(b): it stays bounded. Only its crude bound $O(\delta^{-1/2})$ is used.

The proof does not say where the sign changes are: $K(t_0)$ enters, so it gives no explicit $T$ by which a sign change beyond $t_0$ must occur. Littlewood's refinement $N_0(T)\gg T$ below, and its short-interval form, do locate them.

### Corollary 9 (comparison with the zero count)

**Corollary 9.** $N_0(T)\le N(T)=\frac T{2\pi}\log\frac T{2\pi e}+\frac78+S(T)+O(1/T)$ and $N_0(T)\to\infty$. [Expository]

*Proof.* Every zero on the line with $0<\gamma<T$ is a nontrivial zero, so $N_0\le N$; the formula for $N$ is [Theorem 2 of the Riemann–von Mangoldt page](03-riemann-von-mangoldt-zero-counting.md#theorem-2-the-riemannvon-mangoldt-formula), and $N_0\to\infty$ is Theorem 8. $\square$

Theorem 8 gives no rate. The gap between "$N_0(T)\to\infty$" and $N(T)\sim\frac T{2\pi}\log T$ is the subject of the remarks below. In the tested ranges of Example 3 the two counts agree on every interval.

## Anti-control: what the two integral estimates cannot give

The proof of Theorem 8 uses exactly two facts about $Z$: the bound $\lvert\int_0^\infty W_\delta Z\rvert=O(\delta^{-1/2})$ of Lemma 5(b), and the lower bound $\int_T^{2T}\lvert Z\rvert\ge T-O(\sqrt T)$ of Lemma 6. The weight satisfies $W_\delta(t)=\kappa\,t^{-1/4}e^{-\delta t/2}(1+r(t))$ with $\kappa=\frac12\pi^{-1/4}\sqrt{2\pi}\,2^{1/4}$ and $\lvert r(t)\rvert\le C/t$ for $t\ge1$ and $\delta\le\frac\pi4$, by Lemma 2(b). The next proposition exhibits a function with both properties and very few sign changes.

**Proposition 10.** Let $F(t)=\cos(t^{1/4})$. Then:
(a) for $0<\delta\le1$, $\bigl\lvert\int_1^\infty t^{-1/4}e^{-\delta t/2}F(t)\,dt\bigr\rvert\le16e^{-1/2}\delta^{-1/2}$;
(b) $\bigl\lvert\int_T^{2T}\lvert F(t)\rvert\,dt-\frac2\pi T\bigr\rvert\le27\,T^{3/4}$ for $T\ge1$;
(c) $F$ has at most $T^{1/4}/\pi+\frac12$ sign changes in $(0,T]$.

*Proof.* (a) With $t=u^4$ the integral becomes $\int_1^\infty A(u)\cos u\,du$, $A(u)=4u^2e^{-\delta u^4/2}$. Since $A'(u)=8u(1-\delta u^4)e^{-\delta u^4/2}$, $A$ increases on $[1,\delta^{-1/4}]$ and decreases afterwards, with maximum $4e^{-1/2}\delta^{-1/2}$. On each monotone piece the second mean value theorem bounds $\lvert\int A\cos\rvert$ by $2\max A$, since every integral of $\cos$ over an interval has modulus at most $2$.
(b) With $t=u^4$, $a=T^{1/4}$, $b=(2T)^{1/4}$, the integral is $\int_a^b4u^3\lvert\cos u\rvert\,du$. The function $P(u)=\int_0^u(\lvert\cos v\rvert-\frac2\pi)\,dv$ is $\pi$-periodic with $\lvert P\rvert\le2$. Integration by parts gives $\bigl\lvert\int_a^b4u^3(\lvert\cos u\rvert-\frac2\pi)\,du\bigr\rvert=\bigl\lvert[4u^3P]_a^b-\int_a^b12u^2P\,du\bigr\rvert\le16b^3\le27T^{3/4}$, and $\int_a^b4u^3\frac2\pi\,du=\frac2\pi(b^4-a^4)=\frac2\pi T$.
(c) The sign changes are at $t=(\frac\pi2+k\pi)^4$, $k\ge0$. $\square$ [Expository]

For the actual weight, $\int_1^\infty W_\delta F=\kappa\int_1^\infty t^{-1/4}e^{-\delta t/2}F+O\bigl(\int_1^\infty t^{-5/4}\bigr)$, so $F$ also satisfies the first property with $W_\delta$. Any argument that uses only these two estimates must therefore remain valid for $F$. Such an argument can show that sign changes never stop, but it can never give more than $O(T^{1/4})$ of them up to $T$. In particular it cannot give $N_0(T)\gg T$, and still less a positive proportion of the roughly $\frac T{2\pi}\log T$ zeros. The script confirms the shapes. [Checked] The integral in (a) is $-38.9$, $+5.95$ and $-0.96$ at $\delta=10^{-2},10^{-4},10^{-6}$, inside the bounds $97$, $970$ and $9705$. The ratio $T^{-1}\int_T^{2T}\lvert F\rvert$ is $0.6332$ at $T=10^8$ and $0.6353$ at $T=10^{12}$, against $\frac2\pi=0.6366$. Up to $2T$ there are $38$ and $379$ sign changes, against $N(2T)\approx5.2\cdot10^8$ and $8.1\cdot10^{12}$.

What is missing is *local* information. Hardy and Littlewood replaced the single long interval by many intervals $[t,t+H]$ of fixed length. They showed that $\lvert\int_t^{t+H}Z\rvert$ is small in mean square over $t\in[T,2T]$ while $\int_t^{t+H}\lvert Z\rvert$ is not, and so obtained $\gg T/H$ sign changes [HardyLittlewood1921, Theorem A; Titchmarsh1930, Theorem 32, p. 49]. A positive proportion needs intervals of length about $1/\log T$, the mean gap between zeros. On such short intervals the large values of $\lvert\zeta\rvert$ dominate both integrals. Selberg's idea was to multiply $\zeta$ by the square of a short Dirichlet polynomial, a *mollifier* that damps those large values, before counting sign changes; the introduction of [PRZZ2020] describes the mollifier in these terms.

## Remarks

**Hardy's original proof.** Hardy's 1914 note uses the same Cahen formula and the same identity, but in the opposite way. In our notation he differentiates Lemma 5(b) $2p$ times in $\varphi$, which multiplies the integrand by $(t/2)^{2p}$. He then lets $\varphi\to\frac\pi2$. The theta series tends to its value at the cusp, where $1+2\omega(x)\to0$ together with all its derivatives. If $Z$ kept one sign, the resulting moment identities would contradict each other for large $p$ [Hardy1914, pp. 1012–1014]. Our Example 4 shows the case $p=0$: the right side of Lemma 5(b) tends to $-2\pi\cos\frac\pi8$. The comparison of $\int Z$ with $\int\lvert Z\rvert$ needs only the crude bound. Titchmarsh's tract gives it as the proof of Theorem 31, and its footnote cites Hardy's note together with later papers of Landau, de la Vallée Poussin, Hardy and Littlewood, Fekete and Pólya [Titchmarsh1930, p. 47]. Among these is Landau's 1915 paper on Hardy's discovery [Landau1915]. We did not read it, so we do not say which simplification is Landau's.

**What is known beyond Theorem 8.** The following are stated without proof. [Paper]
- *Hardy–Littlewood (1921).* There are $K>0$ and $T_0$ with $N_0(T)>KT$ for $T>T_0$ (Theorem A). Moreover, for $U=T^a$ with $a>\frac12$, $N_0(T+U)-N_0(T)>K(a)U$ (Theorem B) [HardyLittlewood1921, p. 283].
- *Selberg (1942).* A positive proportion of the zeros lie on the line: $\kappa>0$, equivalently $N_0(T)\ge cT\log T$ for some $c>0$ and large $T$ [Selberg1942; statement as quoted in PRZZ2020, p. 6].
- *Levinson (1974).* More than one third of the zeros lie on the line [Levinson1974].
- *Conrey (1989).* More than two fifths [Conrey1989]; PRZZ quote the constant $\kappa>0.4088$.
- *Pratt–Robles–Zaharescu–Zeindler (2020).* More than five twelfths: $\kappa\ge0.417293962$ [PRZZ2020, Theorem 1.2, p. 9; the constant on p. 56].

Here $\kappa=\liminf N_0(T)/N(T)$. PRZZ contrast the two methods. Selberg's counts sign changes of a mollified, normalized $\zeta$. Levinson's applies a mollifier to a combination $Q(-\frac1{\log T}\frac d{ds})\zeta(s)$ of $\zeta$ and its derivatives and counts zeros through a mean value [PRZZ2020, pp. 6–7].

**Gram's law, Gram points and the Riemann–Siegel formula.** Gram observed in 1903 that each of the first fifteen zeros lies between consecutive Gram points. Hutchinson introduced the name "Gram's law" and found its first two exceptions [Korolev2012, p. 2, describing Gram1903 and Hutchinson1925]. The interval $[g_{125},g_{126})$ without a zero, followed by $[g_{126},g_{127})$ with two, is the first exception in the indexing used here; Example 2 recomputes it. Above height $120$ the script evaluates $Z$ by the Riemann–Siegel formula $Z(t)=2\sum_{n\le\sqrt{t/2\pi}}n^{-1/2}\cos(\theta(t)-t\log n)+O(t^{-1/4})$, keeping its first correction term. That formula is not proved on this page. It is used only numerically and is checked against Euler–Maclaurin. [Checked]

**Relation to the Riemann–von Mangoldt page.** The function $\theta$ and the smooth count $\theta(T)/\pi+1$ come from there, and Corollary 9 uses its Theorem 2. That page's Example 2 already counted the sign changes of $Z$ up to $100$ as a check of the table. The present page proves why $Z$ is real and why its sign changes never stop. Conversely, nothing on that page depends on this one.

## Relation to Chapter 3 and to the archive

**The Landau-window criterion.** [Theorem 3.6](03-landau-window-criterion.md#345-the-landau-window-criterion-landau_window-lemmal-zerofree_of_rpow_window) turns one-sided window bounds $G_m(F,y)\le Cy^\theta$ into `ZeroFree F θ`, that is, $L(s,\chi_i)\ne0$ for $\Re s>\theta$. The set of zeros it rules out is `zeroSet F` (`Deduction.zeroSet`, `LandauZeroFreeCriterion.lean:11–13`). For an admissible family containing the trivial character modulo $1$, so that $L=\zeta$, Theorem 8 puts infinitely many points of `zeroSet F` on $\Re s=\frac12$, at unbounded heights. Hence `ZeroFree F θ` is false for every $\theta<\frac12$. By the contrapositive of Theorem 3.6, `WindowHyp F θ δ` fails for every $\theta<\frac12$ and $\delta>0$. Discarding finitely many zeros, or all zeros below a fixed height, does not change this. The exponent $\frac12$ in `Formalism.HC.ZeroFreeAll` and in the `Level` windows of §3.4.6 is therefore optimal. One zero already shows that $\frac12$ cannot be lowered. Hardy's theorem shows that it cannot be lowered for any tail of the zero set either.

**The archive.** The A2 archive contains no Hardy function, no Gram points and no statement about zeros *on* the line other than the main theorem itself. A search of `src/Formalism` for `hardy`, `criticalLine`, `critical_line`, `ZFunction`, `riemannSiegel` and `gramPoint` found nothing, and the pinned Mathlib has no critical-line result either. The relevant declarations, read locally (statements, R2):

| Declaration | File and lines | Content | Relation to this page |
|---|---|---|---|
| `Deduction.zeroSet` | `src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauZeroFreeCriterion.lean:11–13` | $\{\rho:\Re\rho>0,\ \exists i,\ L(\rho,\chi_i)=0\lor L(\overline\rho,\chi_i)=0\}$ | Theorem 8 shows it meets $\Re s=\frac12$ infinitely often when $\zeta$ is in the family |
| `Deduction.ZeroFree` | `src/Development/AutomorphicArithmetic/DedekindLFunctions/CharFamily.lean:38–39` | $\Re s>\theta\Rightarrow L(s,\chi_i)\ne0$ | False for $\theta<\frac12$ by Theorem 8 |
| `Formalism.HC.PChar.ZeroFreeAbove`, `ZeroFreeAll` | `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ExplicitFormulaErrorOfHostConditions.lean:11–18` | zero-free for $\Re s>\frac12$, all primitive $\psi$ | The threshold $\frac12$ is sharp |
| `riemannHypothesis` | `src/Main.lean:4` | Mathlib's `RiemannHypothesis` (`NumberTheory/LSeries/RiemannZeta.lean:185`) | Would give $N_0=N$; Theorem 8 is the unconditional statement $N_0\to\infty$ |

The main proof of the archive does not use Hardy's theorem, and this page claims no dependency edge. Theorem 8 and Lemmas 1–7 have no archive counterpart [Open]. Nothing here changes the status of an archive declaration. [Lean] for the declarations above, statements read.

## Sources and reading boundary

| Statement on this page | Source | Status |
|---|---|---|
| Lemma 1 | (J1)–(J3) | [Expository] |
| Lemmas 2, 7 | (J2) = Stirling page, Theorem 3 and Corollary 4; (J3); (J4) = Riemann–von Mangoldt page, Lemma C | [Expository] |
| Lemma 3 | (J3), Lemma 2; [Hardy1914, p. 1012] for the attribution to Cahen | [Expository] |
| Lemma 4 | partial summation; identity theorem | [Expository] |
| Lemmas 5–6, Theorem 8 | (J1), Lemmas 1–4; [Titchmarsh1930, §3.31, pp. 47–49]; [Landau1915] (not read directly) | [Expository] |
| Corollary 9 | Theorem 8; Riemann–von Mangoldt page, Theorem 2 | [Expository] |
| Proposition 10 | proof here | [Expository] |
| Hardy–Littlewood, Selberg, Levinson, Conrey, PRZZ | [HardyLittlewood1921, p. 283]; [PRZZ2020, pp. 6–7, Theorem 1.2]; Selberg, Levinson and Conrey via Crossref/zbMATH and PRZZ | [Paper] |
| Gram's law history | [Korolev2012, p. 2]; [Gram1903], [Hutchinson1925] metadata only; first failure recomputed | [Paper], [Checked] |
| Examples, anti-control numbers | `check.py` (43 assertions); Odlyzko's table `zeros1` | [Checked] computation, [Community] data |
| `zeroSet`, `ZeroFree`, `ZeroFreeAbove`, `ZeroFreeAll`, `riemannHypothesis` | archive A2; pinned Mathlib | [Lean], statements read (R2) |

Bibliographic details, retrieval dates and hashes are in the [source register](../sources/SOURCES.md#ch03-hardy-critical-line-sources).

**Reading boundary.** The proofs of Lemmas 1–7, Theorem 8, Corollary 9 and Proposition 10 are complete given (J1)–(J5). We did not re-read the proofs behind (J1)–(J5); they carry the statuses of the pages and files cited. We found no open copy of Titchmarsh's 1951 book (2nd ed. 1986), so its Chapter X is not cited by page. The page follows his 1930 tract, read in full at §3.31 and §3.41. Gram's and Hutchinson's papers were not read; their content is taken from Korolev's account.
