<a id="ingham-zero-density"></a>

# Ingham's zero-density estimate and primes in short intervals

> **[Expository]** Classical companion to [Chapter 4](04-auxiliary-prime-pairs-and-host-fields.md). Let $N(\sigma,T)$ count the zeros of $\zeta$ with real part at least $\sigma$ and height at most $T$. This page proves Ingham's estimate $N(\sigma,T)\ll T^{3(1-\sigma)/(2-\sigma)}(\log T)^{9}$. The proof combines a mollified zero detector, the Montgomery–Vaughan mean value theorem and the fourth moment of $\zeta$ on the critical line. The fourth moment is cited, not proved. Ingham's own power of the logarithm is $5$, and we cite it. The page then proves that a density bound $T^{A(1-\sigma)}$, together with a zero-free region wider than de la Vallée Poussin's, puts primes in every interval $[x,x+x^\theta]$ with $\theta>1-1/A$. It states the exponents $5/8$ (Ingham), $7/12$ (Huxley) and $17/30$ (Guth–Maynard) with their sources. The last section compares the classical theorem with the zero-density statements in the archive: the box count `ZeroDensityBox` of Definition 4.3 and the spaced counts `Count0`, `Count1` and `LogDensityM` of §§4.10.28–4.10.29.

## Motivation

By the [truncated explicit formula](04-truncated-explicit-formula-pnt.md#theorem-b-truncated-explicit-formula), for $2\le T\le x$ and $0<h\le x$,
$$
\psi(x+h)-\psi(x)=h-\sum_{\lvert\gamma\rvert\le T}\frac{(x+h)^\rho-x^\rho}{\rho}+O\Bigl(\frac{x\log^2x}{T}\Bigr).
$$
Each zero term has modulus at most $h\,x^{\beta-1}$. To get $\psi(x+h)-\psi(x)\sim h$ we need two things. The error must be $o(h)$, which forces $T\ge x\log^3x/h$. And the zero sum $\sum_{\lvert\gamma\rvert\le T}x^{\beta-1}$ must be $o(1)$. Under the Riemann hypothesis every term is $x^{-1/2}$, and $N(T)\asymp T\log T$ terms give $o(1)$ once $h\ge x^{1/2+\varepsilon}$. Without it, a zero with $\beta$ close to $1$ costs almost a full unit. What saves us is that such zeros are rare. If at most $T^{A(1-\sigma)}$ zeros have $\beta\ge\sigma$, then the zeros at real part $\sigma$ contribute about $T^{A(1-\sigma)}x^{\sigma-1}=(T^A/x)^{1-\sigma}$, and this is small for every $\sigma$ as soon as $T^A<x^{1-\varepsilon}$. With $T=x/h$ this means $h>x^{1-1/A+\varepsilon}$.

So short intervals need a *zero-density estimate*, and the exponent $A$ controls the length. Hoheisel (1930) was the first to get some $\theta<1$. Ingham's estimate gives $A=3$ in general and $A=8/3$ with Weyl's bound for $\zeta(\frac12+it)$. The conjectured *density hypothesis* is $A=2$, which would give $\theta=\frac12+\varepsilon$, as the Riemann hypothesis does.

Where does a density estimate come from? A zero $\rho$ of $\zeta$ is a point where $\zeta$ is small. Multiplying by a partial sum $M_X$ of $1/\zeta$ turns $\zeta$ into a Dirichlet series $\sum a_nn^{-s}$ with $a_1=1$ and $a_n=0$ for $1<n\le X$. At a zero, $1$ must be cancelled by the tail $\sum_{n>X}a_nn^{-\rho}$. A tail with small coefficients cannot be large at many well-spaced points, by a mean value theorem. Counting those points counts the zeros.

## Examples

The numbers in this section are reproduced by `verify.py` in run `rhbook-ch04-ingham-zero-density-12060351-r-12060415` (no arguments, mpmath only, about 50 s CPU). It asserts every comparison below.

<a id="ingham-example-exponents"></a>

**Example 1 (exponents at $\sigma=3/4$).** Write each bound as $N(\sigma,T)\ll T^{E(\sigma)+\varepsilon}$.

| $\sigma$ | trivial | Carlson $4\sigma(1-\sigma)$ | Ingham $\frac{3(1-\sigma)}{2-\sigma}$ | Huxley | Guth–Maynard $\frac{30(1-\sigma)}{13}$ | density hypothesis $2(1-\sigma)$ | archive `Count0` $24(1-\sigma)$ |
|---|---|---|---|---|---|---|---|
| $0.60$ | $1$ | $0.960$ | $0.857$ | $0.857$ | $0.923$ | $0.800$ | $9.6$ |
| $0.75$ | $1$ | $0.750$ | $0.600$ | $0.600$ | $0.577$ | $0.500$ | $6.0$ |
| $0.80$ | $1$ | $0.640$ | $0.500$ | $0.429$ | $0.462$ | $0.400$ | $4.8$ |
| $0.90$ | $1$ | $0.360$ | $0.273$ | $0.176$ | $0.231$ | $0.200$ | $2.4$ |
| $0.95$ | $1$ | $0.190$ | $0.143$ | $0.081$ | $0.115$ | $0.100$ | $1.2$ |

The Huxley column is $3(1-\sigma)/(3\sigma-1)$ for $\sigma\ge3/4$ and Ingham's exponent below. At $\sigma=3/4$ the two meet at $3/5$, and the maximum of $E(\sigma)/(1-\sigma)$ is $12/5$. The Guth–Maynard column is the uniform form $(1.4)$ of [GuthMaynard2026], which is a bound for all $\sigma$ at once; below $\sigma=7/10$ Ingham's exponent is smaller, and above it their Theorem 1.2 gives the smaller exponent $15(1-\sigma)/(3+5\sigma)$. Huxley's exponent remains the smallest near $\sigma=1$. The last column is the archive's spaced count, discussed [below](#ingham-archive). It is nontrivial only for $\sigma>23/24$.

In the proof below, the choice $X=T$, $Y=T^{3/(4-2\sigma)}$ balances the two kinds of zeros. At $\sigma=3/4$, $Y=T^{6/5}$. The type I count is $TX^{1-2\sigma}+Y^{2-2\sigma}=T^{1/2}+T^{3/5}$, and the type II count is $TY^{-(2/3)(2\sigma-1)}=T^{3/5}$. The script checks this balance at $\sigma=0.6$, $0.75$ and $0.9$.

<a id="ingham-example-zeros"></a>

**Example 2 ($N(\sigma,T)$ for small $T$, and when the theorem starts to say something).** Hardy's function $Z(t)$ changes sign at every zero of odd order on the critical line. Counting sign changes on a grid of step $0.02$ and comparing with mpmath's `nzeros` gives

| $T$ | $50$ | $100$ | $200$ | $400$ |
|---|---|---|---|---|
| sign changes of $Z$ on $[1,T]$ | $10$ | $29$ | $79$ | $202$ |
| $N(T)$ | $10$ | $29$ | $79$ | $202$ |

So every zero with $0<\gamma\le400$ is simple and lies on $\Re s=\frac12$, and $N(\sigma,400)=0$ for every $\sigma>\frac12$. The first ordinates are $14.134725$, $21.022040$, $25.010858$, $30.424876$, $32.935062$. Platt and Trudgian verified that all zeros up to height $3\cdot10^{12}$ lie on the line [PlattTrudgian2021], so $N(\sigma,T)=0$ for $\sigma>\frac12$ and $T\le3\cdot10^{12}$ [Community].

The theorem is asymptotic, and its content appears only at enormous heights. At $\sigma=3/4$, Ingham's bound $T^{3/5}\log^5T$ drops below the main term $\frac T{2\pi}\log\frac T{2\pi e}$ of $N(T)$ only for $T>10^{18.3}$. The bound $T^{3/5}\log^9T$ proved below does so only for $T>10^{41.7}$, before any constant is inserted. Example 2 is therefore not a test of the theorem. It shows what the theorem is about: the possible zeros off the line, at heights no computation reaches.

<a id="ingham-example-detector"></a>

**Example 3 (the detector).** Lemma 3 below is the identity behind the detector. At a point $s$ that is not a zero it reads
$$
\sum_na_nn^{-s}e^{-n/Y}=\zeta(s)M_X(s)+M_X(1)\Gamma(1-s)Y^{1-s}+\frac1{2\pi}\int_{-\infty}^{\infty}(\zeta M_X)\bigl(\tfrac12+it+iv\bigr)\Gamma\bigl(\tfrac12-\sigma+iv\bigr)Y^{\frac12-\sigma+iv}\,dv ,
$$
with $s=\sigma+it$. At $s=0.75+20i$, $X=5$, $Y=20$, the left side is $1.11265258244-0.308457684502i$. On the right, $\zeta(s)M_X(s)=1.287552911-0.435223464i$, the pole term is below $2\cdot10^{-15}$, and the line integral is $-0.174900328+0.126765780i$. The two sides agree to $10^{-20}$. At a zero $\rho$ the first term on the right vanishes, and the identity says that $e^{-1/Y}$ plus the tail $\sum_{n>X}$ equals the line integral.

The mollifier makes $\zeta M_X$ close to $1$ in mean. On $\sigma=3/4$, sampling $t\in[1000,1010]$ at step $0.05$:

| $X$ | $1$ | $10$ | $100$ | $1000$ |
|---|---|---|---|---|
| mean of $\lvert\zeta M_X-1\rvert^2$ | $2.568$ | $0.295$ | $0.075$ | $0.022$ |
| $X^{1-2\sigma}$ | $1$ | $0.316$ | $0.100$ | $0.032$ |

The decay follows $X^{1-2\sigma}$, the size of the coefficient mass $\sum_{n>X}d(n)^2n^{-2\sigma}$ up to logarithms. A zero at real part $3/4$ would need $\lvert\zeta M_X-1\rvert=1$ there, an event of mean-square cost $X^{-1/2}$ in this sample.

<a id="ingham-example-short"></a>

**Example 4 (primes in short intervals).** Counting primes in $(x,x+h]$ with $h=\lfloor x^\theta\rfloor$ by a segmented sieve:

| $x$ | $\theta=\frac12$: count / $\frac h{\log x}$ | $\theta=\frac7{12}$: count / $\frac h{\log x}$ | $\theta=\frac58$: count / $\frac h{\log x}$ |
|---|---|---|---|
| $10^7$ | $197/196.2$ | $746/751.6$ | $1486/1471.2$ |
| $10^8$ | $551/542.9$ | $2531/2519.7$ | $5411/5428.7$ |
| $10^9$ | $1510/1525.9$ | $8543/8581.0$ | $20300/20348.9$ |
| $10^{10}$ | $4306/4342.9$ | $29558/29588.1$ | $77235/77229.7$ |

All twelve ratios lie in $[0.99,1.015]$. The largest gap between consecutive primes below $10^8$ is $220$, after $47326693$, against $\sqrt{47326693}\approx6879$ and $\log^2(47326693)\approx312$. The theorems only reach $\theta>7/12$ (Huxley) and $\theta>17/30$ (Guth–Maynard). Even the Riemann hypothesis gives only $\sqrt p\log p$ for the gap. The data sit near Cramér's $\log^2p$.

<a id="ingham-counter-control"></a>

**Counter-control (convexity alone gives no density).** Let $\chi_1$ be the character modulo $5$ with $\chi_1(2)=i$, put $\chi_2=\overline{\chi_1}$ and $\xi=(\sqrt{10-2\sqrt5}-2)/(\sqrt5-1)$, and set
$$
f(s)=\frac{1-i\xi}2L(s,\chi_1)+\frac{1+i\xi}2L(s,\chi_2).
$$
This is the Davenport–Heilbronn function [DavenportHeilbronn1936]. It satisfies $f(s)=5^{1/2-s}\,2(2\pi)^{s-1}\Gamma(1-s)\cos(\frac{\pi s}2)f(1-s)$, the functional equation of an odd character of conductor $5$; the script checks it at $s=0.3+7i$ to $3\cdot10^{-25}$. It is a combination of two $L$-functions, so it obeys the same convexity bound $f(\sigma+it)\ll(1+\lvert t\rvert)^{(1-\sigma)/2+\varepsilon}$. On $t\in[80,90]$ its maximum modulus is $4.11$ on $\sigma=\frac12$ and $2.60$ on $\sigma=\frac34$, the same order as the convexity scale $(5t/2\pi)^{(1-\sigma)/2}$, which is $2.91$ and $1.71$ at $t=90$. Yet Newton's method started at Spira's value finds the zero
$$
\rho_f=0.8085171824\ldots+85.6993484854\ldots i
$$
with $\lvert f(\rho_f)\rvert<10^{-24}$, in agreement with the value $0.808517+85.699348i$ that Ivić quotes from [Spira1994]. Davenport and Heilbronn showed that functions of this kind, without an Euler product, can have infinitely many zeros in $\Re s>1$ [DavenportHeilbronn1936] [Paper]. So no argument that uses only a functional equation and a growth bound can give a density estimate. Ingham's proof uses the Euler product twice. The mollifier coefficients $a_n=\sum_{d\mid n,\,d\le X}\mu(d)$ vanish for $1<n\le X$ because $\mu*1=\delta$, that is, because $1/\zeta=\sum\mu(n)n^{-s}$. And the fourth moment of $\zeta$ is a statement about the coefficients $d(n)$ of $\zeta^2$. Neither holds for $f$.

The same point in another form: Jensen's formula turns a growth bound $\lvert\zeta(s)\rvert\le T^{c}$ on discs of radius $1$ into a zero count $O(\log T)$ per disc. Summed over $T$ discs this gives $N(\sigma,T)\ll T\log T$ for every $\sigma$, the trivial bound and nothing better.

## Definitions and inputs

For $\frac12\le\sigma\le1$ and $T>0$ let
$$
N(\sigma,T)=\#\{\rho=\beta+i\gamma:\ \zeta(\rho)=0,\ \beta\ge\sigma,\ 0<\gamma\le T\},
$$
counted with multiplicity. Let $N(T)=N(0,T)$ be the number of nontrivial zeros with $0<\gamma\le T$, and let $N^\ast(\sigma,T)$ be the number with $\beta\ge\sigma$ and $T<\gamma\le2T$. Since $\zeta(s)\ne0$ for $\Re s\ge1$, $N(1,T)=0$. By the symmetry $\rho\mapsto1-\overline\rho$, $N(\frac12,T)\ge\frac12N(T)$.

**Trivial bound.** $N(\sigma,T)\le N(T)=\frac T{2\pi}\log\frac T{2\pi e}+O(\log T)$ by [Corollary 4(b) of the zero-counting page](03-riemann-von-mangoldt-zero-counting.md#corollary-4-short-windows-and-the-size-of-nt). Ingham's theorem replaces the exponent $1$ by $3(1-\sigma)/(2-\sigma)<1$ for $\sigma>\frac12$.

Throughout, $X\ge1$, $\mu$ is the Möbius function, $d(n)$ is the number of divisors of $n$, and
$$
M_X(s)=\sum_{n\le X}\mu(n)n^{-s},\qquad a_n=\sum_{d\mid n,\ d\le X}\mu(d).
$$
Then $a_1=1$, $a_n=\sum_{d\mid n}\mu(d)=0$ for $2\le n\le X$, and $\lvert a_n\rvert\le d(n)$. For $\Re s>1$ the product of two absolutely convergent series gives $\zeta(s)M_X(s)=\sum_{n\ge1}a_nn^{-s}$. Constants $C,C_1,\ldots$ and the threshold $T_0$ are absolute.

**Inputs consumed.** Each is proved or cited elsewhere in the book, except (4M), which is cited here.

- **(W) Zero windows.** For $t\ge3$ the zeros with $t\le\gamma\le t+1$ number at most $m(t)=13.3\log(t+2)+54$, with multiplicity. [Corollary 4(a) of the zero-counting page](03-riemann-von-mangoldt-zero-counting.md#corollary-4-short-windows-and-the-size-of-nt) [Expository].
- **(G) Growth.** For $\Re s>0$, $s\ne1$: $\lvert\zeta(s)\rvert\le1+1/\lvert s-1\rvert+\lvert s\rvert(1+1/\Re s)$. Input (I4) of the [truncated-formula page](04-truncated-explicit-formula-pnt.md#definitions-and-inputs), from Lemma 4.10.15 [Lean, read]. On $\Re s=\frac12$ it gives $\lvert\zeta(\frac12+it)\rvert\le3\lvert t\rvert+5$.
- **(Z) Continuation.** $(s-1)\zeta(s)$ is entire, $\zeta$ has a simple pole with residue $1$ at $s=1$, and $\zeta(s)\ne0$ for $\Re s\ge1$. Input (I3) of the truncated-formula page [Lean].
- **(S) Stirling.** For $\sigma\in[a,b]$, $\lvert\Gamma(\sigma+it)\rvert=\sqrt{2\pi}\lvert t\rvert^{\sigma-1/2}e^{-\pi\lvert t\rvert/2}(1+O_{a,b}(1/\lvert t\rvert))$ as $\lvert t\rvert\to\infty$. [Corollary 6 of the Stirling page](02-stirling-in-a-sector.md#corollary-6-every-vertical-strip) [Expository].
- **(MV) Mean value theorem.** For $a_n$ supported on $M<n\le M+N$, $\int_{T_0}^{T_0+T}\lvert\sum a_nn^{-it}\rvert^2dt\le(T+2\pi(M+N))\sum\lvert a_n\rvert^2$. [Theorem 3 of the mean value page](04-mean-value-dirichlet-polynomials.md#mvt-theorem) [Expository].
- **(Ga) Gallagher's lemma.** For $f$ continuously differentiable on $I=[x-\frac12,x+\frac12]$, $\lvert f(x)\rvert\le\int_I\lvert f\rvert+\frac12\int_I\lvert f'\rvert$. [Lemma 2 of the large sieve page](04-analytic-large-sieve.md#large-sieve-gallagher-lemma) with $\delta=1$ [Expository].
- **(4M) The fourth moment.** There is $C_4$ with $\int_0^T\lvert\zeta(\frac12+it)\rvert^4dt\le C_4T\log^4T$ for $T\ge2$. Ingham proved the asymptotic $\frac1{2\pi^2}T\log^4T+O(T\log^3T)$ [Ingham1928]. The book does not prove it [Paper].

## Lemmas

<a id="ingham-lemma-gamma"></a>

**Lemma 1 (Gamma bounds).** *(a) For $x>0$ and real $v$, $\lvert\Gamma(x+iv)\rvert\le\Gamma(x)$, and $\Gamma(x)\le3$ for $\frac12\le x\le1$.*
*(b) For $a<b$ there is $C_{a,b}$ with $\lvert\Gamma(x+iv)\rvert\le C_{a,b}(1+\lvert v\rvert)^{b}e^{-\pi\lvert v\rvert/2}$ for $a\le x\le b$, $\lvert v\rvert\ge1$.*
*(c) There is $C_\Gamma$ such that $\lvert\Gamma(x+iv)\rvert\le C_\Gamma e^{-\lvert v\rvert}$ for $-\frac12\le x\le\frac12$ and $\lvert v\rvert\ge1$.*
*(d) For $0<\delta\le\frac12$ and real $v$, $\lvert\Gamma(-\delta+iv)\rvert\le3/\sqrt{\delta^2+v^2}$. Hence*
$$
W(\delta):=\int_{-\infty}^{\infty}\lvert\Gamma(-\delta+iv)\rvert\,dv\le6\log\frac3\delta+2C_\Gamma .
$$

*Proof.* (a) $\lvert\int_0^\infty e^{-u}u^{x+iv-1}du\rvert\le\int_0^\infty e^{-u}u^{x-1}du$. For $\frac12\le x\le1$, $u^{x-1}\le u^{-1/2}$ on $(0,1]$ and $u^{x-1}\le1$ on $[1,\infty)$, so $\Gamma(x)\le2+e^{-1}<3$.
(b) By (S) there is $v_0\ge1$ with $\lvert\Gamma(x+iv)\rvert\le2\sqrt{2\pi}\lvert v\rvert^{x-1/2}e^{-\pi\lvert v\rvert/2}$ for $x\in[a,b]$, $\lvert v\rvert\ge v_0$. On the compact set $[a,b]\times\{1\le\lvert v\rvert\le v_0\}$, $\Gamma$ is continuous, because its poles are on the real axis.
(c) Apply (b) with $[a,b]=[-\frac12,\frac12]$ and use $(1+\lvert v\rvert)^{1/2}e^{-\pi\lvert v\rvert/2}\le Ce^{-\lvert v\rvert}$.
(d) $\Gamma(-\delta+iv)=\Gamma(1-\delta+iv)/(-\delta+iv)$, and (a) bounds the numerator by $3$. For $\lvert v\rvert\le1$ integrate: $\int_{-1}^13(\delta^2+v^2)^{-1/2}dv=6\operatorname{arsinh}(1/\delta)\le6\log(3/\delta)$, since $y+\sqrt{y^2+1}\le3y$ for $y\ge1$. For $\lvert v\rvert\ge1$ use (c). $\square$

<a id="ingham-lemma-mellin"></a>

**Lemma 2 (Cahen–Mellin).** *For $y>0$ and $c>0$,*
$$
e^{-y}=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}\Gamma(w)y^{-w}\,dw ,
$$
*and the integral converges absolutely.*

*Proof.* Absolute convergence follows from Lemma 1(b). Fix an integer $K\ge0$ and $H\ge1$, and integrate $\Gamma(w)y^{-w}$ around the rectangle with vertical sides $\Re w=c$ and $\Re w=-K-\frac12$ and horizontal sides $\Im w=\pm H$. Inside lie the poles $w=-k$, $0\le k\le K$, with residues $(-1)^ky^k/k!$. On the horizontal sides, Lemma 1(b) gives $\lvert\Gamma(w)y^{-w}\rvert\le C_K(1+H)^ce^{-\pi H/2}\max(y^{-c},y^{K+1/2})$, so they vanish as $H\to\infty$. On $\Re w=-K-\frac12$, write $\Gamma(w)=\Gamma(w+K+1)/\prod_{j=0}^K(w+j)$. Each factor has modulus at least $\lvert\Re(w+j)\rvert=K-j+\frac12$, and $\prod_{i=0}^K(i+\frac12)\ge K!/2$. So
$$
\Bigl\lvert\frac1{2\pi i}\int_{\Re w=-K-1/2}\Gamma(w)y^{-w}dw\Bigr\rvert\le\frac{y^{K+1/2}}{\pi K!}\int_{-\infty}^\infty\bigl\lvert\Gamma(\tfrac12+iv)\bigr\rvert dv ,
$$
and the last integral is finite by Lemma 1(a), (b). This tends to $0$ as $K\to\infty$. Hence the line integral equals $\sum_{k\ge0}(-y)^k/k!=e^{-y}$. $\square$

<a id="ingham-lemma-detector"></a>

**Lemma 3 (the detector identity).** *Let $\rho=\beta+i\gamma$ be a zero of $\zeta$ with $\frac12<\beta<1$, and let $X\ge1$, $Y>0$. Then*
$$
e^{-1/Y}+\sum_{n>X}a_nn^{-\rho}e^{-n/Y}=M_X(1)\Gamma(1-\rho)Y^{1-\rho}+\frac1{2\pi}\int_{-\infty}^{\infty}(\zeta M_X)\bigl(\tfrac12+i\gamma+iv\bigr)\,\Gamma\bigl(\tfrac12-\beta+iv\bigr)\,Y^{\frac12-\beta+iv}\,dv .
$$

*Proof.* By Lemma 2 with $y=n/Y$ and $c=2$, and since $\sum_n\lvert a_n\rvert n^{-\beta-2}<\infty$,
$$
\sum_na_nn^{-\rho}e^{-n/Y}=\frac1{2\pi i}\int_{(2)}\zeta(\rho+w)M_X(\rho+w)\Gamma(w)Y^w\,dw ,
$$
with the interchange justified by absolute convergence. The left side is the left side of the lemma, because $a_1=1$ and $a_n=0$ for $2\le n\le X$. Move the line to $\Re w=\frac12-\beta\in(-\frac12,0)$. In the strip $\frac12-\beta<\Re w<2$ the integrand has two poles. At $w=0$, $\Gamma$ has residue $1$ and the residue is $\zeta(\rho)M_X(\rho)=0$. At $w=1-\rho$, which has real part $1-\beta\in(0,\frac12)$, $\zeta(\rho+w)$ has a simple pole with residue $1$ by (Z), giving $M_X(1)\Gamma(1-\rho)Y^{1-\rho}$. The next pole of $\Gamma$, at $-1$, lies to the left of the new line. On the horizontal segments $\Im w=\pm H$, $\frac12-\beta\le\Re w\le2$, we have $\Re(\rho+w)\ge\frac12$, so (G) gives $\lvert\zeta(\rho+w)\rvert\le2+3\lvert\rho+w\rvert\le C(H+\lvert\gamma\rvert)$ once $H\ge\lvert\gamma\rvert+2$; also $\lvert M_X\rvert\le X$, $\lvert Y^w\rvert\le\max(Y^2,Y^{-1/2})$, and Lemma 1(b) gives $\lvert\Gamma(w)\rvert\le C(1+H)^2e^{-\pi H/2}$. So the horizontal integrals vanish as $H\to\infty$. On the new line $w=\frac12-\beta+iv$ and $dw=i\,dv$. $\square$

Example 3 checks the same identity at a point that is not a zero, where the residue at $w=0$ is $\zeta(s)M_X(s)$.

<a id="ingham-lemma-discrete"></a>

**Lemma 4 (well-spaced values of a Dirichlet polynomial).** *Let $U\ge1$, $F(t)=\sum_{U<n\le2U}c_nn^{-it}$, and let $t_1,\dots,t_R\in[T_1,T_2]$ be points, repetitions allowed. Suppose every real $t$ has at most $m$ indices $r$ with $\lvert t_r-t\rvert\le\frac12$. Then*
$$
\sum_{r=1}^R\lvert F(t_r)\rvert^2\le m\,(T_2-T_1+1+4\pi U)(1+\log2U)\sum_n\lvert c_n\rvert^2 .
$$

*Proof.* Apply (Ga) to $f=F^2$ on $I_r=[t_r-\frac12,t_r+\frac12]$. Since $(F^2)'=2FF'$, $\lvert F(t_r)\rvert^2\le\int_{I_r}(\lvert F\rvert^2+\lvert F\rvert\lvert F'\rvert)$. Each $t$ lies in at most $m$ of the intervals $I_r$, so the sum over $r$ is at most $m\int_{T_1-1/2}^{T_2+1/2}(\lvert F\rvert^2+\lvert F\rvert\lvert F'\rvert)$. Put $L=T_2-T_1+1$. By (MV), $\int\lvert F\rvert^2\le(L+4\pi U)\sum\lvert c_n\rvert^2$. The derivative $F'(t)=\sum(-i\log n)c_nn^{-it}$ has coefficients of modulus at most $\log(2U)\lvert c_n\rvert$, so $\int\lvert F'\rvert^2\le(L+4\pi U)\log^2(2U)\sum\lvert c_n\rvert^2$. Cauchy–Schwarz gives $\int\lvert F\rvert\lvert F'\rvert\le(L+4\pi U)\log(2U)\sum\lvert c_n\rvert^2$. $\square$

<a id="ingham-lemma-divisor"></a>

**Lemma 5 (divisor sums).** *For $x\ge1$, $\sum_{n\le x}d(n)^2\le x(1+\log x)^3$.*

*Proof.* Let $d_k$ be the $k$-fold divisor function, so $d_1=1$, $d_2=d$ and $d_k=1*d_{k-1}$. Both $d^2$ and $d_4$ are multiplicative. At $p^a$ they equal $(a+1)^2$ and $\binom{a+3}3$, and $6(a+1)\le(a+2)(a+3)$ because $a\le a^2$. So $d(n)^2\le d_4(n)$. By induction, $\sum_{n\le x}d_k(n)=\sum_{m\le x}\sum_{l\le x/m}d_{k-1}(l)\le\sum_{m\le x}\frac xm(1+\log x)^{k-2}\le x(1+\log x)^{k-1}$, using $\sum_{m\le x}1/m\le1+\log x$. Take $k=4$. $\square$

<a id="ingham-lemma-weights"></a>

**Lemma 6 (Gamma weights over zeros).** *Let $T'\ge3$, $T\ge T'$, $\frac12+\frac1{\log T}\le\sigma\le1$, and let $\mathcal Z$ be a set of zeros with $\beta\ge\sigma$ and $T'<\gamma\le2T'$, with multiplicity. Then for every real $t$,*
$$
\sum_{\rho\in\mathcal Z}\bigl\lvert\Gamma\bigl(\tfrac12-\beta+i(t-\gamma)\bigr)\bigr\rvert\le2m(2T')\bigl(3\log T+C_\Gamma\bigr).
$$

*Proof.* Put $\delta=\beta-\frac12\ge1/\log T$. For $k\ge0$, the zeros of $\mathcal Z$ with $k\le\lvert\gamma-t\rvert<k+1$ lie in two intervals of length $1$ inside $(T',2T']$, so by (W) there are at most $2m(2T')$ of them. For $k=0$ each term is at most $3/\delta\le3\log T$ by Lemma 1(d). For $k\ge1$ each term is at most $C_\Gamma e^{-k}$ by Lemma 1(c). Sum over $k$, using $\sum_{k\ge1}e^{-k}<1$. $\square$

## Ingham's theorem

<a id="ingham-theorem"></a>

**Theorem 1 (Ingham's zero-density estimate).** *There is an absolute constant $C$ such that for $T\ge2$ and $\frac12\le\sigma\le1$,*
$$
N(\sigma,T)\le C\,T^{3(1-\sigma)/(2-\sigma)}(\log T)^9 .
$$

Ingham proved this with $(\log T)^5$ [Ingham1940]. The proof below follows the detection route of [Montgomery1971, Ch. 12] and is not optimised in the logarithm.

The theorem follows from a dyadic count.

**Proposition 7 (one dyadic range).** *There are $T_0$ and $C$ such that for $T_0\le T'\le T$ and $\frac12+\frac1{\log T}\le\sigma\le1$,*
$$
N^\ast(\sigma,T')\le C\,T'^{3(1-\sigma)/(2-\sigma)}(\log T)^8 .
$$

*Proof.* Write $E=3(1-\sigma)/(2-\sigma)$ and choose
$$
X=T',\qquad Y=T'^{3/(4-2\sigma)},\qquad Z=4Y\log T' .
$$
Since $\frac12\le\sigma\le1$, $T'\le Y\le T'^{3/2}$. Let $\mathcal Z$ be the zeros counted by $N^\ast(\sigma,T')$, with multiplicity. Every $\rho\in\mathcal Z$ has $\frac12<\beta<1$, by (Z) and $\sigma>\frac12$.

**Step 1: two kinds of zeros.** In Lemma 3 write the identity as $e^{-1/Y}+S(\rho)=P(\rho)+I(\rho)$. By the triangle inequality, $\lvert M_X(1)\rvert\le\sum_{n\le X}1/n\le1+\log X$. Since $0<1-\beta<\frac12$ and $\lvert\gamma\rvert>T'$, Lemma 1(c) gives $\lvert\Gamma(1-\rho)\rvert\le C_\Gamma e^{-T'}$. So $\lvert P(\rho)\rvert\le(1+\log T')C_\Gamma e^{-T'}T'^{3/4}\le\frac1{20}$, and $e^{-1/Y}\ge\frac{19}{20}$, for $T'\ge T_0$. Hence $\lvert S(\rho)\rvert+\lvert I(\rho)\rvert\ge\frac9{10}$, and each zero is of at least one of two types:

- *type I:* $\lvert S(\rho)\rvert\ge\frac12$;
- *type II:* $\lvert I(\rho)\rvert\ge\frac25$.

**Step 2: type I zeros.** First cut the series at $Z$. Since $\lvert a_n\rvert\le d(n)\le n$ and $\lvert n^{-\rho}\rvert\le1$, and $ue^{-u/Y}$ decreases for $u\ge Y$,
$$
\Bigl\lvert\sum_{n>Z}a_nn^{-\rho}e^{-n/Y}\Bigr\rvert\le\int_{Z-1}^\infty ue^{-u/Y}du=Y(Z-1+Y)e^{-(Z-1)/Y}\le5e\,Y^2\log T'\cdot T'^{-4}\le\frac1{10}
$$
for $T'\ge T_0$, because $Y^2\le T'^3$. So a type I zero has $\lvert\sum_{X<n\le Z}b_nn^{-\rho}\rvert\ge\frac25$, where $b_n=a_ne^{-n/Y}$. Split $(X,Z]$ into the blocks $(U_j,2U_j]\cap(X,Z]$ with $U_j=2^jX$, $0\le j<J$, $J=\lceil\log_2(Z/X)\rceil$. Since $Z/X\le4T'^{1/2}\log T'$, $J\le\log T'$ for $T'\ge T_0$. Each type I zero has some $j$ with
$$
\lvert D_j(\rho)\rvert\ge\frac2{5J},\qquad D_j(s)=\sum_{U_j<n\le V_j}b_nn^{-s},\quad V_j=\min(2U_j,Z).
$$
Let $\mathcal Z_j$ be the zeros for which this holds. Fix $j$, write $U=U_j$, $V=V_j$, and put $f_u(t)=\sum_{U<n\le u}b_nn^{-\sigma-it}$ for $U\le u\le V$. Partial summation against $g(u)=u^{-(\beta-\sigma)}$, with $\lvert g\rvert\le1$ and $\int_U^V\lvert g'\rvert\,du\le(\beta-\sigma)\int_U^V du/u$, gives
$$
\lvert D_j(\rho)\rvert\le\lvert f_V(\gamma)\rvert+(\beta-\sigma)\int_U^V\lvert f_u(\gamma)\rvert\frac{du}u .
$$
Since $\beta-\sigma\le\frac12$ and $\int_U^Vdu/u\le\log2$, Cauchy–Schwarz gives
$$
\lvert D_j(\rho)\rvert^2\le2\lvert f_V(\gamma)\rvert^2+\frac{\log2}2\int_U^V\lvert f_u(\gamma)\rvert^2\frac{du}u .
$$
Sum over $\rho\in\mathcal Z_j$. The ordinates lie in $(T',2T']$, and by (W) every $t$ has at most $m(2T')$ of them within distance $\frac12$. Lemma 4, applied to each $f_u$ with $c_n=b_nn^{-\sigma}$, gives
$$
\frac{4\lvert\mathcal Z_j\rvert}{25J^2}\le\sum_{\rho\in\mathcal Z_j}\lvert D_j(\rho)\rvert^2\le3\,m(2T')\,(T'+1+4\pi U)(1+\log2U)\sum_{U<n\le2U}d(n)^2e^{-2n/Y}n^{-2\sigma}.
$$
By Lemma 5 the last sum is at most $2U(1+\log2U)^3e^{-2U/Y}U^{-2\sigma}$. Since $U\ge X$, $1-2\sigma\le0$, and $x^ae^{-2x}\le1$ for $x>0$, $0\le a\le1$,
$$
(T'+1+4\pi U)U^{1-2\sigma}e^{-2U/Y}\le2T'X^{1-2\sigma}+4\pi U^{2-2\sigma}e^{-2U/Y}\le2T'X^{1-2\sigma}+4\pi Y^{2-2\sigma}.
$$
With $1+\log2U\le1+\log2Z\le3\log T'$ and $m(2T')\le15\log T$, summing over $j<J\le\log T'$ gives
$$
\#\{\text{type I}\}\le\sum_j\lvert\mathcal Z_j\rvert\le C(\log T)^8\bigl(T'X^{1-2\sigma}+Y^{2-2\sigma}\bigr).
$$

**Step 3: type II zeros.** Write $w_\rho(v)=\lvert\Gamma(\frac12-\beta+iv)\rvert$ and $G(t)=\lvert\zeta(\frac12+it)\rvert$, $H(t)=\lvert M_X(\frac12+it)\rvert$. A type II zero has
$$
\int_{-\infty}^\infty G(\gamma+v)H(\gamma+v)w_\rho(v)\,dv\ge\frac{4\pi}5Y^{\beta-\frac12}\ge2Y^{\sigma-\frac12}.
$$
The part with $\lvert v\rvert>T'/2$ is at most $1$ for $T'\ge T_0$. There $G(\gamma+v)\le3(2T'+\lvert v\rvert)+5\le15\lvert v\rvert+5$ by (G), $H\le\sum_{n\le X}n^{-1/2}\le2\sqrt{T'}$, and $w_\rho(v)\le C_\Gamma e^{-\lvert v\rvert}$ by Lemma 1(c). Hence, with $\int'$ denoting the integral over $\lvert v\rvert\le T'/2$,
$$
Y^{\sigma-\frac12}\le\int'G(\gamma+v)H(\gamma+v)w_\rho(v)\,dv\le\Bigl(\int'G^4w_\rho\Bigr)^{1/4}\Bigl(\int'H^2w_\rho\Bigr)^{1/2}\Bigl(\int'w_\rho\Bigr)^{1/4},
$$
by Hölder's inequality for the measure $w_\rho(v)\,dv$ with exponents $4,2,4$. By Lemma 1(d), $\int w_\rho\le W(\beta-\frac12)\le6\log(3\log T)+2C_\Gamma\le C\log T$. Raise to the power $\frac43$ and sum over the type II zeros. Hölder's inequality for sums with exponents $3$ and $\frac32$ gives
$$
\#\{\text{type II}\}\cdot Y^{\frac23(2\sigma-1)}\le(C\log T)^{1/3}\Bigl(\sum_\rho\int'G^4w_\rho\Bigr)^{1/3}\Bigl(\sum_\rho\int'H^2w_\rho\Bigr)^{2/3}.
$$
In each sum substitute $t=\gamma+v\in[T'/2,5T'/2]$ and exchange sum and integral. By Lemma 6 the weight $\sum_\rho w_\rho(t-\gamma)$ is at most $C\log^2T$ for every $t$. So by (4M) and (MV),
$$
\sum_\rho\int'G^4w_\rho\le C\log^2T\int_0^{5T'/2}\bigl\lvert\zeta(\tfrac12+it)\bigr\rvert^4dt\le CT'\log^6T,
$$
$$
\sum_\rho\int'H^2w_\rho\le C\log^2T\int_{T'/2}^{5T'/2}\bigl\lvert M_X(\tfrac12+it)\bigr\rvert^2dt\le C\log^2T\,(2T'+2\pi X)(1+\log X)\le CT'\log^3T .
$$
Therefore
$$
\#\{\text{type II}\}\le C\,T'Y^{-\frac23(2\sigma-1)}(\log T)^{1/3+2+2}\le C\,T'Y^{-\frac23(2\sigma-1)}(\log T)^{5}.
$$

**Step 4: the choice of $X$ and $Y$.** With $X=T'$ and $Y=T'^{3/(4-2\sigma)}$:
$$
Y^{2-2\sigma}=T'^{\frac{3(2-2\sigma)}{4-2\sigma}}=T'^{E},\qquad T'Y^{-\frac23(2\sigma-1)}=T'^{1-\frac{2\sigma-1}{2-\sigma}}=T'^{E},\qquad T'X^{1-2\sigma}=T'^{2-2\sigma}\le T'^{E},
$$
the last because $2\le3/(2-\sigma)$ for $\sigma\ge\frac12$. Steps 2 and 3 give $N^\ast(\sigma,T')\le CT'^E(\log T)^8$. $\square$

*Proof of Theorem 1.* For $T\le2T_0$ the bound holds with a large $C$, since $N(\sigma,T)\le N(2T_0)$ and $T^E(\log T)^9\ge(\log2)^9$. Let $T>2T_0$.

If $\sigma<\frac12+\frac1{\log T}$, then $N(\sigma,T)\le N(T)\le CT\log T$ by Corollary 4(b) of the zero-counting page, and
$$
T^{E}=T\cdot T^{-\frac{2\sigma-1}{2-\sigma}}\ge T\cdot T^{-2/\log T}=e^{-2}T .
$$
If $\sigma\ge\frac12+\frac1{\log T}$, cover $(0,T]$ by $(0,2T_0]$ and the ranges $(T2^{-k-1},T2^{-k}]$ for $0\le k<K$, where $K$ is the least integer with $T2^{-K}\le2T_0$. Then $K\le\log_2T$, and each $T'=T2^{-k-1}$ satisfies $T_0\le T'\le T$. Proposition 7 gives at most $CT^E(\log T)^8$ zeros in each range, and $N(2T_0)\le C$ in the first. $\square$

**Remarks.** (1) *Where each input enters.* The type I count uses only the mollifier, the divisor bound and the mean value theorem. It needs $X$ large, so that $TX^{1-2\sigma}$ is small, and $Y$ small, so that $Y^{2-2\sigma}$ is small. The type II count is the only place where $\zeta$ on the critical line enters. It needs $Y$ large. The fourth moment controls $\zeta$ and the mean square controls $M_X$. Hölder's inequality with exponents $4,2,4$ is what turns these into the factor $Y^{-\frac23(2\sigma-1)}$. If one uses instead Cauchy–Schwarz and the second moment $\int\lvert\zeta M_X\rvert^2\ll T^{1/2}(T+X^2)^{1/2}$ (up to logarithms), the type II count becomes $Y^{1-2\sigma}T^{1/2}(T+X^2)^{1/2}$. Optimising $X$ and $Y$ then gives the exponent $(1+2\sigma)(1-\sigma)$, which is Ingham's 1937 exponent; `verify.py` checks this on a grid at $\sigma=0.6$, $0.75$, $0.9$. Since $(1+2\sigma)(2-\sigma)-3=(2\sigma-1)(1-\sigma)\ge0$, it is weaker than $3(1-\sigma)/(2-\sigma)$ for every $\sigma\in(\frac12,1)$.

(2) *Ingham's 1937 form.* If $\zeta(\frac12+it)\ll t^{c+\varepsilon}$, Ingham obtained $N(\sigma,T)\ll T^{\lambda(1-\sigma)}\log^5T$ with $\lambda=\min(1+2\sigma,2+4c)$ [Ingham1937]. The 1940 paper replaced $\lambda$ by $3/(2-\sigma)$ unconditionally [Ingham1940]. Its maximum is $3$, at $\sigma=1$. The 1937 bound with Weyl's exponent $c=\frac16$ gives $\lambda\le\frac83$ for all $\sigma$ [Paper].

(3) *Later exponents.* Huxley's large values estimate gives $N(\sigma,T)\ll T^{3(1-\sigma)/(3\sigma-1)}(\log T)^{C}$ for $\sigma\ge\frac34$, hence $T^{\frac{12}5(1-\sigma)}(\log T)^C$ for all $\sigma$ [Huxley1972]. Guth and Maynard proved $N(\sigma,T)\le T^{30(1-\sigma)/13+o(1)}$ [GuthMaynard2026, (1.4)]. The density hypothesis $N(\sigma,T)\ll T^{2(1-\sigma)+\varepsilon}$ remains open [Open]. It follows from the Lindelöf hypothesis, by Remark (2) with $c=0$, and trivially from the Riemann hypothesis.

## Density and gaps between primes

<a id="ingham-short-intervals"></a>

**Theorem 2 (from density to short intervals).** *Assume:*

- *(D) there are $A>0$, $B\ge0$ and $C_D$ with $N(\sigma,T)\le C_DT^{A(1-\sigma)}(\log T)^B$ for $\frac12\le\sigma\le1$ and $T\ge2$;*
- *(R) there is a nonincreasing function $\eta(T)\in(0,\frac12]$ with $\eta(T)\log T/\log\log T\to\infty$, such that $\zeta(\beta+i\gamma)\ne0$ whenever $3\le\lvert\gamma\rvert\le T$ and $\beta\ge1-\eta(T)$.*

*Then $A\ge2$, and for every fixed $\theta$ with $1-\frac1A<\theta\le1$,*
$$
\psi(x+x^\theta)-\psi(x)=x^\theta\bigl(1+o(1)\bigr)\qquad(x\to\infty).
$$
*Consequently $p_{n+1}-p_n\le p_n^{\theta}$ for all large $n$.*

*Proof.* At $\sigma=\frac12$, (D) gives $\frac12N(T)\le C_DT^{A/2}(\log T)^B$, and $N(T)\gg T\log T$, so $A\ge2$. In particular $\theta>\frac12$.

Let $h=x^\theta$ and $T=x^{1-\theta}\log^3x$, so $2\le T\le x$ for large $x$. Apply [Corollary B′](04-truncated-explicit-formula-pnt.md#theorem-b-truncated-explicit-formula) at $x$ and at $x+h\le2x$ and subtract. The errors are $O(x\log^2x/T)=O(h/\log x)$. For each zero, $\lvert((x+h)^\rho-x^\rho)/\rho\rvert=\lvert\int_x^{x+h}u^{\rho-1}du\rvert\le hx^{\beta-1}$. It remains to show $\Sigma:=\sum_{\lvert\gamma\rvert\le T}x^{\beta-1}\to0$. By the symmetry $\rho\mapsto\overline\rho$, $\Sigma=2\sum_{0<\gamma\le T}x^{\beta-1}$.

The zeros with $\beta\le\frac12$ contribute at most $2N(T)x^{-1/2}\ll x^{\frac12-\theta}\log^4x\to0$. For the others write $x^{\beta-1}=x^{-1/2}+\log x\int_{1/2}^\beta x^{u-1}du$ and exchange sum and integral:
$$
\sum_{0<\gamma\le T,\ \beta>\frac12}x^{\beta-1}\le N(T)x^{-1/2}+\log x\int_{1/2}^{1}x^{u-1}N(u,T)\,du .
$$
No zero has $\lvert\gamma\rvert<3$ and $\beta$ close to $1$, by the zero-free region at bounded height ([Lemma 8 of the zero-free-region page](04-zero-free-region.md#lemmas)). So by (R), $N(u,T)=0$ for $u>1-\eta(T)$ once $x$ is large. On $[\frac12,1-\eta(T)]$, (D) gives
$$
x^{u-1}N(u,T)\le C_D(\log T)^B\Bigl(\frac{T^A}x\Bigr)^{1-u},\qquad\frac{T^A}x=x^{-\varepsilon}(\log x)^{3A},\quad\varepsilon=1-A(1-\theta)>0 .
$$
For large $x$, $T^A/x\le x^{-\varepsilon/2}$, so the integral term is at most
$$
C_D(\log x)^{B+1}\int_{\eta(T)}^{\infty}x^{-\varepsilon v/2}dv=\frac{2C_D}{\varepsilon}(\log x)^{B}x^{-\varepsilon\eta(T)/2}.
$$
Since $\eta$ is nonincreasing and $\log T\le\log x$, $\varepsilon\eta(T)\log x\ge\varepsilon\eta(x)\log x$, and this exceeds $2(B+1)\log\log x$ for large $x$ by (R). So the term tends to $0$, and $\psi(x+h)-\psi(x)=h+o(h)$.

Prime powers $p^k$ with $k\ge2$ in $(x,x+h]$ contribute at most $(h/\sqrt x+1)\log_2(2x)\log(2x)=o(h)$ to $\psi(x+h)-\psi(x)$, because $\theta>\frac12$. So $(x,x+h]$ contains a prime for large $x$. Take $x=p_n$. $\square$

**Remark (why the classical zero-free region is not enough).** With de la Vallée Poussin's $\eta(T)=c_0/\log(T+2)$ ([Theorem 12 of the zero-free-region page](04-zero-free-region.md#theorem-and-proof)) and $\theta<1$, $x^{-\varepsilon\eta(T)/2}$ tends to the constant $\exp(-\varepsilon c_0/(2(1-\theta)))$, and the factor $(\log x)^B$ is not beaten. Condition (R) is satisfied by the Vinogradov–Korobov region $\eta(T)=c(\log T)^{-2/3}(\log\log T)^{-1/3}$, with $c=1/57.54$ for $\lvert t\rvert\ge3$ [Ford2002]. We do not prove it [Paper]. Any region with $\eta(T)\log T/\log\log T\to\infty$ serves.

**Corollary 3.** *(a) Theorem 1, Theorem 2 and the Vinogradov–Korobov region give $\psi(x+x^\theta)-\psi(x)\sim x^\theta$ for every $\theta>\frac23$ [Expository, from the cited region].*
*(b) The following are stated with their sources and not proved here [Paper]:*

| density exponent $A$ | source | $\theta$ |
|---|---|---|
| $\frac83$: Ingham 1937 with $c=\frac16$ | [Ingham1937] | $\frac58$ |
| $\frac{12}5$ | [Huxley1972] | $\frac7{12}$ |
| $\frac{30}{13}$ | [GuthMaynard2026, Cor. 1.3] | $\frac{17}{30}$ |
| $2$ (density hypothesis) | conjecture | $\frac12$ |

*Proof of (a).* Since $2-\sigma\ge1$, Theorem 1 gives (D) with $A=3$, $B=9$. Then $1-\frac1A=\frac23$. $\square$

Ingham's statement is $\pi(x+x^\theta)-\pi(x)\sim x^\theta/\log x$ for $\theta>(1+4c)/(2+4c)$, which is $\frac58$ for $c=\frac16$. The zbMATH and JFM reviews record the general form; the value $\frac58$ is the substitution. Huxley's $\frac7{12}$ is the case $A=\frac{12}5$ of the same deduction. The Riemann hypothesis gives $p_{n+1}-p_n\ll\sqrt{p_n}\log p_n$ (Cramér), slightly more than $\theta=\frac12+\varepsilon$.

<a id="ingham-archive"></a>

## Relation to the archive's density statements

The archive contains three zero-density statements. We read their statements in the pinned A2 archive (read only; nothing copied). Paths are relative to `lean/src/Formalism/GL3MeanSquares/`, and `J/` abbreviates `GenusMeanAsymptotics/JacobiCharacterSums/`.

| Archive statement | What it counts | Bound | Proof route |
|---|---|---|---|
| `ZeroDensityBox` (`J/CountSt.lean:7`; also `ZeroDensityBox.lean:8`), proved by `zero_density_box` (`J/CountZAll.lean:13`) | primitive characters of conductor $\le Q$, modulus $1$ (that is, $\zeta$) included, having **some** zero with $\Re s>1-\frac1{400}$, $\lvert\Im s\rvert\le Q$ | $\le CQ^{1/4}$ | Lemma 4.13: partial sums of $L(s,\chi)$ converge on the box, so a zero makes a mollified block large; Bombieri's duality with trivial off-diagonal terms [§4.7](04-auxiliary-prime-pairs-and-host-fields.md#47-zero-density-mean-squares-and-siegels-lower-bound-from-the-large-sieve-to-pairgood) |
| `Count0` (`J/PNTDensSt.lean:97`), proved by `zero_count_first` (`J/ZeroCountFirst.lean:90`) | zeros of $L(s,\mathbf1_M)$, $M\ge3$, with $\sigma\le\beta<1$, $\lvert\gamma\rvert\le T$, pairwise $1$-separated; $\sigma\ge\frac34$ | $\le C(MT)^{24(1-\sigma)}\log^{10}(MT)$ | detector from two alternating partial sums, Gram rows with a harmonic term from the spacing [§4.10.29](04-auxiliary-prime-pairs-and-host-fields.md#p13-first-zero-count) |
| `Count1` (`J/PNTDensSt.lean:90`), by `zero_count_second` (`J/SecondBlockCount.lean:87`); both combined by `log_density_bound` (`J/PNTDens.lean:19`) into `LogDensityM` (`J/DeuringHeilbronnM.lean:77`) | the same for nonprincipal $\chi\bmod M$, spacing within each character; `LogDensityM` for all $\sigma\ge\frac12$ | $\le C(MT)^{24(1-\sigma)}\log^{10}(MT)$ | [§4.10.28](04-auxiliary-prime-pairs-and-host-fields.md#p13-spaced-zero-density) |

All statements are [Lean, read]; the proofs carry the reading status given in the sections linked.

**`ZeroDensityBox` and Theorem 1.** The box statement is a family statement in the conductor aspect. For $\zeta$ alone it is empty: one function contributes at most one element. Ingham's theorem concerns one function in the height aspect. Read at $\sigma=1-\frac1{400}$ and $T=Q$, Theorem 1 counts zeros of $\zeta$ up to $Q^{0.0075}(\log Q)^9$, while the box allows $Q^{1/4}$ characters. The classical family analogues are Montgomery's $(Q^2T)^{5(1-\sigma)/2}$ and Huxley's exponent $\frac{12}5$, which give $Q^{3/160}$ and $Q^{9/500}$ here, as §4.7.1 records. The two proofs share the first step, a mollifier $M_X$ with $a_1=1$ and $a_n=0$ for $1<n\le X$. They diverge at once. The box lies in $\Re s>1-\frac1{400}$, where the Dirichlet series of a nonprincipal $L(s,\chi)$ converges, so a zero is detected directly by a partial sum, with no contour shift, no Gamma factor and no type II zeros. For $\zeta$ the series diverges on $\Re s<1$, and Lemma 3 is needed: the smoothing $e^{-n/Y}$ and the shift to the critical line are exactly where the fourth moment enters. The archive's mean value step is Bombieri's duality with off-diagonal entries bounded trivially by $8Q^3$. Ours is the Montgomery–Vaughan mean value theorem, whose off-diagonal cost is additive, $T+O(N)$.

**`Count0` and Theorem 1.** For $M=3$, $L(s,\mathbf1_3)=\zeta(s)(1-3^{-s})$, and the factor $1-3^{-s}$ vanishes only on $\Re s=0$. So the zeros counted by `Count0` at $M=3$ with $\Re\rho\ge\frac34$ are zeros of $\zeta$. Choosing one zero from each unit window, as in Lemma 6, `Count0` gives [Expository, from the Lean statement]
$$
N(\sigma,T)\le2m(T)\cdot C(3T)^{24(1-\sigma)}\log^{10}(3T)\ll T^{24(1-\sigma)}\log^{11}T\qquad(\sigma\ge\tfrac34,\ T\ge T_1).
$$
This is a zero-density estimate for $\zeta$ of the same shape as Theorem 1 with $A=24$ in place of $A\le\frac{12}5$ on $\sigma\ge\frac34$. It beats the trivial bound only for $\sigma>\frac{23}{24}$ (Example 1). Its detector avoids the critical line altogether. It uses the difference $P_{2N}(\rho)-2^{1-\rho}P_N(\rho)$ of two partial sums of $\zeta$, which is a partial sum of the alternating series $(1-2^{1-s})\zeta(s)=\sum(-1)^{n-1}n^{-s}$, convergent on $\Re s>0$ ([§4.10.30](04-auxiliary-prime-pairs-and-host-fields.md#p13-eta-tail)). So the archive never needs a moment of $\zeta$ on $\Re s=\frac12$. The price is the exponent.

**Why the weaker exponent suffices.** `LogDensityM` enters the progression theorem through `logDensityM_proof'`, which `pnt_progressions_relative_weak_holds` passes to `zero_sum_bound_lossy` (`J/PNTFinal.lean:18–24`). There it bounds the zeros within distance $v/\log(MT)$ of $\Re s=1$, after normalisation by `density_norm` ([§4.10.28, "Where the witness is used"](04-auxiliary-prime-pairs-and-host-fields.md#p13-spaced-zero-density)). Near $\sigma=1$ every finite $A$ gives a count $e^{A v}$ in that layer, so the size of $A$ only changes constants. Theorem 2 has the opposite need: the length $x^{1-1/A}$ of a short interval depends on $A$ itself.

**Does the main proof consume these statements?** The archive's density statements, yes. This page's theorems, no. We traversed Simon DeDeo's [V8 main-theorem export](../sources/SOURCES.md#v8) from `riemannHypothesis` with the Chapter 19 `closure` program, as in [Chapter 16](16-open-problems-and-what-remains.md), for the declarations above (194 s CPU; log in the [source register](../sources/SOURCES.md#ch04-ingham-zero-density-sources)) [Lean, export graph]:

| Declaration | Reachable from `riemannHypothesis` | First steps of the path found |
|---|---|---|
| `ZD.zero_density_box`, `ZeroDensityBox` (`PrimitiveCharacterCasts`) | yes | `QH.count_bad_core` ← `QH.count_bad` ← `QH.stage` |
| `Dens.log_density_bound`, `LogDensityM`, `logDensityM_proof'` | yes | `pnt_progressions_relative_weak_holds` ← `QH.stage` |
| `Dens.zero_count_first`, `Dens.zero_count_second`, `Count0`, `Count1` | yes | `log_density_bound` ← `logDensityM_proof'` ← … |
| `ZeroDensityInBoxes.ZeroDensityBox` (the duplicate in `ZeroDensityBox.lean`) | not in the export | — |

All reachable paths continue `QH.stage2` ← `QH.pair_share` ← `QH.pair_exists` ← `QH.pairEx` ← … ← `allChi` ← `rhOfAll` ← `riemannHypothesis`. So both the box count and the spaced counts are used by the auxiliary-prime-pair step `PairEx` of Chapter 4. Reachability shows that a declaration is used, not which instance is used.

Theorem 1, Theorem 2 and the fourth moment (4M) have no counterpart in the archive. A search of the A2 source tree (2026-12-06) for `Ingham`, `fourth_moment`, `FourthMoment`, `density_hypothesis`, `Hoheisel` and `Huxley` found nothing. The one hit for `fourthMoment` is `fourthMomentBound_nonneg`, a bound on Gram-pair quadruples in `SharpRestriction/CuspSpanNormBounds`, unrelated to $\zeta$. The identifier `short_interval` occurs only in statements about norms of prime ideals of imaginary quadratic fields, such as `GlobalTheory.T.normPrimesImagQuad_short_interval_lower_bound`; we read their statements only. The main proof therefore uses zero-density estimates of exponent $24$ for its progression theorem and never a short-interval theorem of Hoheisel–Ingham type for $\zeta$. No statement of the main chapter changes status.

## Sources and reading boundary

| Statement on this page | Source | Status |
|---|---|---|
| Lemma 1 | (S); integral representation of $\Gamma$ | [Expository] |
| Lemma 2 (Cahen–Mellin) | proof here | [Expository] |
| Lemma 3 (detector identity) | proof here from (G), (Z), Lemmas 1–2; [Montgomery1971, Ch. 12] | [Expository]; numerics [Checked] |
| Lemma 4 | (Ga) and (MV) | [Expository] |
| Lemma 5 | proof here | [Expository] |
| Lemma 6 | (W) and Lemma 1 | [Expository] |
| Proposition 7, Theorem 1 with $(\log T)^9$ | proof here; route of [Montgomery1971, Ch. 12] | [Expository], given (4M) |
| (4M) fourth moment | [Ingham1928] | [Paper] |
| Theorem 1 with $(\log T)^5$ | [Ingham1940, pp. 291–292] | [Paper] |
| Remark (2) | [Ingham1937] | [Paper] |
| Remark (3), Corollary 3(b) | [Huxley1972]; [GuthMaynard2026] | [Paper] |
| Theorem 2 | proof here from Corollary B′ and the zero-free-region page | [Expository], given (D), (R) |
| Vinogradov–Korobov region with $57.54$ | [Ford2002] | [Paper] |
| Corollary 3(a) | Theorems 1–2 with [Ford2002] | [Expository] |
| Counter-control | [DavenportHeilbronn1936]; zero digits [Spira1994] via Ivić; recomputed by `verify.py` | [Paper]; numerics [Checked] |
| Example 2 | `verify.py`; [PlattTrudgian2021] | [Checked]; [Community] |
| `ZeroDensityBox`, `Count0`, `Count1`, `LogDensityM`, `log_density_bound`, `logDensityM_proof'` | A2 statements, read in place | [Lean, read] |
| Translation of `Count0` into $N(\sigma,T)\ll T^{24(1-\sigma)}\log^{11}T$ | Lean statement with (W) | [Expository] |

Bibliographic details, verified pages, file hashes and the reachability log are in the [source register](../sources/SOURCES.md#ch04-ingham-zero-density-sources).

**Reading boundary.** The proofs on this page are complete given (W), (G), (Z), (S), (MV), (Ga) and (4M), which carry the statuses of the pages cited. We read the archive statements listed above and not their proofs, which are read in §§4.7 and 4.10.28–4.10.29.
