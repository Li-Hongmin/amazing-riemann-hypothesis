# The Guinand–Weil explicit formula and Weil's positivity criterion

> **[Expository]** Classical companion to Chapter 4. This page proves the explicit formula of Guinand and Weil for $\zeta$: for every test function $g$ in an explicit class containing $C_c^2(\mathbb R)$ and all Gaussians, a sum of values of the Fourier transform of $g$ over the nontrivial zeros equals a sum of $g$-values over prime powers plus a Gamma-factor integral. It then proves Weil's criterion: the Riemann hypothesis holds if and only if the zero sum is nonnegative for every test function of the form $f\ast f^\ast$ with $f\in C_c^\infty(\mathbb R)$. Both directions are proved in full. The page complements the [truncated explicit formula](04-truncated-explicit-formula-pnt.md), which uses the sharp cutoff $x^s/s$. Nothing here is formalized in the archive, and the main proof does not consume these statements.

## Motivation

The [truncated explicit formula](04-truncated-explicit-formula-pnt.md#theorem-b-truncated-explicit-formula) writes $\psi(x)$ as $x-\sum_{\lvert\gamma\rvert\le T}x^\rho/\rho$ plus an error $O(x\log^2(xT)/T)$. Its weight on the primes is the indicator of $n\le x$, and its weight on the zeros, $x^\rho/\rho$, decays only like $1/\lvert\rho\rvert$. The zero sum therefore converges only conditionally, and every use of it must carry a truncation error.

Guinand and Weil replaced the indicator by a smooth weight. If a weight $g$ on the logarithmic scale $u=\log n$ is smooth, its Fourier transform $h$ decays fast, and both sides of the explicit formula converge absolutely. The formula then becomes an exact identity between two absolutely convergent sums:

$$
\sum_\rho h(z_\rho)\;=\;h\bigl(\tfrac i2\bigr)+h\bigl(-\tfrac i2\bigr)-g(0)\log\pi+\frac1{2\pi}\int_{-\infty}^{\infty}h(r)\operatorname{Re}\frac{\Gamma'}{\Gamma}\Bigl(\frac14+\frac{ir}2\Bigr)dr-\sum_{n\ge1}\frac{\Lambda(n)}{\sqrt n}\bigl(g(\log n)+g(-\log n)\bigr),
$$

where $h(r)=\int g(u)e^{iru}\,du$ and $\rho=\tfrac12+iz_\rho$. The Riemann hypothesis says exactly that every $z_\rho$ is real. If $g=f\ast f^\ast$ with $f^\ast(u)=\overline{f(-u)}$, then $h=\lvert h_f\rvert^2$ on the real line. Under the hypothesis the left side is then a sum of squares and is $\ge0$. Weil observed in 1952 that the converse also holds. So the Riemann hypothesis is equivalent to the positivity of a quadratic form whose other expression involves only primes and the Gamma function.

The page proves:

1. **Theorem 1** (the explicit formula) for every *admissible* $g$ (Definition 2), by integrating $\xi'/\xi$ against the Mellin transform of $g$ over rectangles, folding the left edge onto the right edge with $\xi(s)=\xi(1-s)$, and moving each piece to the critical line.
2. **Theorem 2** (Weil's criterion). Here $\mathrm{RH}\Rightarrow$ positivity is one line. The converse uses Proposition 3: a single zero off the line makes the form negative on a modulated Gaussian. A continuity estimate (Lemma 7) then passes from Gaussians to $C_c^\infty$.

## Examples

All zero ordinates below are taken from Odlyzko's table of the first $10^5$ zeros. These zeros lie on the critical line [PlattTrudgian2021], so the zero side of the formula is $2\sum_{\gamma>0}h(\gamma)$ for even $h$. The digamma function is computed from its asymptotic series after shifting $\operatorname{Re}z$ upwards; the script checks it against $\psi(1)=-\gamma_E$, $\psi(\tfrac12)=-\gamma_E-2\log2$ and $\operatorname{Im}\psi(\tfrac12+3i)=\tfrac\pi2\tanh3\pi$. The integrals use Simpson's rule, and the prime sums run over all prime powers up to $10^6$. Every comparison printed below is asserted by the script [Checked].

### Example 1. Gaussian test functions: both sides with the first 1000 zeros

Take $g_s(u)=e^{-u^2/(2s^2)}$, so $h_s(r)=s\sqrt{2\pi}\,e^{-s^2r^2/2}$. The width $s$ controls which side dominates. A small $s$ makes $h_s$ wide, so many zeros matter, and makes $g_s$ narrow, so no prime power reaches the window. A large $s$ does the opposite. The table lists the zero side over the first $1000$ zeros ($\gamma_{1000}=1419.42$) and the four terms of the right side.

| $s$ | zero side | $h(\frac i2)+h(-\frac i2)$ | $-g(0)\log\pi$ | Gamma integral | prime sum | difference |
| --- | --- | --- | --- | --- | --- | --- |
| $0.05$ | $0.742196038169$ | $0.250741171837$ | $-1.144729885849$ | $1.636184752187$ | $-1.8\cdot10^{-42}$ | $-5.8\cdot10^{-12}$ |
| $0.1$ | $0.269308113210$ | $0.501952703819$ | $-1.144729885849$ | $0.912085295286$ | $-3.6\cdot10^{-11}$ | $-9.2\cdot10^{-12}$ |
| $0.2$ | $0.018590450438$ | $1.007677120458$ | $-1.144729885849$ | $0.158059668260$ | $-0.002416452427$ | $-2.8\cdot10^{-12}$ |
| $0.3$ | $0.000187367426$ | $1.520992237081$ | $-1.144729885849$ | $-0.306564378056$ | $-0.069510605750$ | $-6.3\cdot10^{-14}$ |
| $0.5$ | $3.6\cdot10^{-11}$ | $2.586197197401$ | $-1.144729885849$ | $-0.929131717892$ | $-0.512335593624$ | $-2.0\cdot10^{-15}$ |

At $s=0.5$ the zero side is below $10^{-10}$, because $h_{0.5}(14.13)\approx10^{-11}$. The right side is then a cancellation among terms of size $1$ to $2.6$, down to $10^{-15}$. At $s=0.05$ the primes contribute nothing (the first prime power $2$ sits at $u=\log2=13.9\,s$), and the zeros are balanced by the archimedean terms alone. At $s=0.2$ and $s=0.3$ all four ingredients contribute.

### Example 2. Truncating the zero sum

Take $s=0.003$, so $h$ has width about $1/s\approx333$ and thousands of zeros matter. The right side of the formula is $3.349244693627$, with no prime power in range. Summing the zero side over the first $K$ zeros gives the residual in the third column. The fourth column is the tail predicted by the zero density $\frac1{2\pi}\log\frac r{2\pi}$ of the [Riemann–von Mangoldt formula](03-riemann-von-mangoldt-zero-counting.md), namely $2\int_{\gamma_K}^\infty h(r)\frac1{2\pi}\log\frac r{2\pi}\,dr$ [Checked].

| $K$ | $\gamma_K$ | right side minus first $K$ zero terms | density model of the tail |
| --- | --- | --- | --- |
| $100$ | $236.524$ | $1.990853$ | $1.993075$ |
| $300$ | $541.847$ | $0.4821727$ | $0.4861515$ |
| $1000$ | $1419.422$ | $1.116517\cdot10^{-4}$ | $1.126540\cdot10^{-4}$ |
| $2000$ | $2515.286$ | $-2.4\cdot10^{-11}$ | $2.7\cdot10^{-13}$ |
| $10^4$ | $9877.783$ | $-2.4\cdot10^{-11}$ | $4\cdot10^{-192}$ |

The truncation error is governed by $h$ at the last zero used, so it falls like a Gaussian in $\gamma_K$. From $K=2000$ on, the residual is the numerical floor $2.4\cdot10^{-11}$ of the computation. Compare the sharp formula, whose truncation error decays only like $1/T$ ([Example 2 there](04-truncated-explicit-formula-pnt.md#example-2-ψ106-against-truncated-zero-sums)).

### Example 3. The Weil functional on several squares $f\ast f^\ast$

For $f\in\mathcal P$ (Definition 4) write $W(f)=\sum_\rho h_{f\ast f^\ast}(z_\rho)$. On the critical line each term is $\lvert h_f(\gamma)\rvert^2\ge0$. The right side of Theorem 1, the *arithmetic side*, uses only primes and the digamma function. The two are compared below.

*(a) Modulated Gaussians.* Let $h_f(r)=e^{-\lambda(r-a)^2}$. Then $W(f)=\sum_\rho e^{-2\lambda(z_\rho-a)^2}$, and $g=f\ast f^\ast$ is $g(u)=(8\pi\lambda)^{-1/2}e^{-iau}e^{-u^2/(8\lambda)}$, a complex function when $a\ne0$.

| $\lambda$ | $a$ | zero side ($10^5$ zeros) | arithmetic side | difference |
| --- | --- | --- | --- | --- |
| $0.5$ | $0$ | $3.4\cdot10^{-87}$ | $-3.8\cdot10^{-15}$ | $3.8\cdot10^{-15}$ |
| $0.5$ | $14.134725$ | $1.000000000000$ | $1.000000000000$ | $1.6\cdot10^{-15}$ |
| $0.5$ | $20$ | $0.3518448303$ | $0.3518448304$ | $-1.6\cdot10^{-10}$ |
| $0.05$ | $17$ | $0.6399914802$ | $0.6399914801$ | $3.1\cdot10^{-11}$ |
| $0.02$ | $0$ | $6.766145537\cdot10^{-4}$ | $6.766145539\cdot10^{-4}$ | $-2.0\cdot10^{-13}$ |

Centred at the first zero ($a=14.134725$), the form equals $1$: the zero $\tfrac12+14.1347i$ contributes $e^0$ and every other zero is negligible.

*(b) Compactly supported $f$.* Let $f(u)=(1-u^2/L^2)^3$ on $[-L,L]$ and $f=0$ elsewhere. Then $f\in C^2$, and $g=f\ast f$ is supported in $[-2L,2L]$, so only prime powers $n<e^{2L}$ enter. The transform $h_f$ is computed in closed form by six integrations by parts.

| $L$ | prime powers used | zero side ($10^5$ zeros) | arithmetic side |
| --- | --- | --- | --- |
| $0.25$ | none | $2.6354618265\cdot10^{-2}$ | $2.6354618267\cdot10^{-2}$ |
| $0.5$ | $2$ | $1.3272716987\cdot10^{-5}$ | $1.3272716992\cdot10^{-5}$ |
| $1$ | $2,3,4,5,7$ | $2.4472174964\cdot10^{-6}$ | $2.4472175402\cdot10^{-6}$ |
| $1.5$ | $12$ prime powers up to $19$ | $8.3849678045\cdot10^{-7}$ | $8.3849683641\cdot10^{-7}$ |
| $2$ | $24$ prime powers up to $53$ | $1.7699531983\cdot10^{-7}$ | $1.7699542143\cdot10^{-7}$ |

All values are positive, as Theorem 2 predicts under the Riemann hypothesis. For $L=0.25$ the support of $g$ lies inside $(-\log2,\log2)$, where no prime term occurs; positivity there is unconditional (Remark 4). The absolute agreement is better than $2\cdot10^{-12}$ in every row. The relative agreement worsens as $L$ grows, because the arithmetic side becomes a cancellation of terms of size $1$ down to $10^{-7}$.

### Example 4. What one off-line zero would do

Suppose, hypothetically, that $\zeta$ had the zero pair $\rho=\tfrac12\pm0.1+14.134725i$, that is $z=14.134725\mp0.1i$. Choose $a=14.184725$ (offset $\delta=0.05$) and $\lambda_k=(2k+1)\pi/(4\cdot0.1\cdot0.05)$. By the computation in Proposition 3, this pair would contribute $2e^{2\lambda_kQ}\cos\bigl((2k+1)\pi\bigr)$ with $Q=0.1^2-0.05^2=0.0075$. The table compares this with the zero side of the first $2000$ actual zeros, all on the line [Checked].

| $k$ | $\lambda_k$ | contribution of the hypothetical pair | zero side of the actual first $2000$ zeros |
| --- | --- | --- | --- |
| $0$ | $157.080$ | $-21.10$ | $0.4559$ |
| $1$ | $471.239$ | $-2349.0$ | $0.0948$ |
| $2$ | $785.398$ | $-261481.7$ | $0.0197$ |

The negative term grows like $e^{2\lambda Q}$, while the actual terms are at most $1$ each and decay. This is the mechanism of the converse direction. The arithmetic side for these $\lambda$ cannot be checked here: $g$ has width $\sqrt{8\lambda}\approx35$ to $79$ in $u=\log n$, far beyond a sieve to $10^6$.

### Anti-controls [Checked]

- **(A) Exponential weights at the threshold.** Let $g(u)=e^{-\alpha\lvert u\rvert}$, so $h(r)=2\alpha/(\alpha^2+r^2)$. The zero side converges absolutely: over $10^5$ zeros it is $0.0461472907$ for $\alpha=\tfrac12$ and $0.0276955022$ for $\alpha=0.3$. For $\alpha=\tfrac12$ it is $\sum_\rho1/(\rho(1-\rho))=2+\gamma_E-\log4\pi=0.0461914179$; the missing $4.4\cdot10^{-5}$ is the tail beyond $\gamma=74920$. The right side, however, is not defined. $h(-\tfrac i2)=\int e^{-\alpha\lvert u\rvert}e^{u/2}du=+\infty$, and the prime partial sums $2\sum_{n\le N}\Lambda(n)n^{-1/2-\alpha}$ grow without bound:

  | $N$ | $10^3$ | $10^4$ | $10^5$ | $10^6$ |
  | --- | --- | --- | --- | --- |
  | $\alpha=\tfrac12$ | $12.66$ | $17.27$ | $21.87$ | $26.48$ |
  | $\alpha=0.3$ | $28.56$ | $51.88$ | $88.78$ | $147.24$ |

  The growth follows $2\log N$ and $10N^{0.2}$ respectively, up to bounded differences. Condition (A1) of Definition 2, $\int\lvert g\rvert e^{b\lvert u\rvert}<\infty$ with $b>3/2$, excludes such $g$. Some exponential decay beyond $e^{-\lvert u\rvert/2}$ is necessary.

- **(B) A sharp cutoff.** Let $g$ be the indicator of $[-1,1]$, so $h(r)=2\sin r/r$. Then $\sum_\rho\lvert h(z_\rho)\rvert$ diverges. Over the first $K$ zeros it is $2.593$, $5.871$, $10.893$, $17.770$ for $K=10^2,10^3,10^4,10^5$, following $(2/\pi^2)\log^2(\gamma_K/2\pi)$ (respectively $2.668$, $5.953$, $10.978$, $17.853$). The signed partial sums stay near $0.31$, but Theorem 1 asserts nothing about them. Condition (A2) fails, and the indicator is exactly the kind of weight the sharp formula uses (§[Sharp versus smooth](#sharp-versus-smooth-relation-to-the-truncated-explicit-formula)).

- **(C) Dropping a term.** In Example 1 with $s=0.1$, omitting the Gamma integral leaves a residual $0.912085$. Omitting the two pole terms $h(\pm\tfrac i2)$ leaves $0.501953$. Neither term is a small correction.

All numbers on this page come from `numerics.py` in run `rhbook-ch04-weil-explicit-positivity-12060303` (no arguments, pure Python, 3.9 s CPU). The script checks the SHA-256 of the zero table and asserts every comparison it prints.

## Definitions and inputs

**Zeros.** A *nontrivial zero* is a zero $\rho=\beta+i\gamma$ of $\zeta$ with $0<\beta<1$, of order $m_\rho$. Sums $\sum_\rho$ count each zero $m_\rho$ times. Put

$$
z_\rho=-i\bigl(\rho-\tfrac12\bigr)=\gamma-i\bigl(\beta-\tfrac12\bigr),\qquad\text{so}\qquad\rho=\tfrac12+iz_\rho .
$$

The Riemann hypothesis says that every $z_\rho$ is real.

**Transforms.** For a function $g:\mathbb R\to\mathbb C$ put

$$
\Phi_g(s)=\int_{-\infty}^{\infty}g(u)\,e^{(s-1/2)u}\,du,\qquad h_g(z)=\Phi_g\bigl(\tfrac12+iz\bigr)=\int_{-\infty}^{\infty}g(u)\,e^{izu}\,du,
$$

wherever the integral converges absolutely. On the real line $h_g$ is the Fourier transform of $g$ with the sign $e^{+iru}$. With $x=e^u$, $\Phi_g$ is the Mellin transform of $x^{-1/2}g(\log x)$. Hence $\Phi_g(\rho)=h_g(z_\rho)$. For $c\ge0$ write $\lVert F\rVert_c=\int\lvert F(u)\rvert e^{c\lvert u\rvert}du$, and for $F\in C^2(\mathbb R)$

$$
N_c(F)=\lVert F\rVert_c+\lVert F'\rVert_c+\lVert F''\rVert_c\in[0,\infty] .
$$

The reflection is $f^\ast(u)=\overline{f(-u)}$, and $(f\ast k)(u)=\int f(v)k(u-v)\,dv$.

**Gamma factors.** $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$, and $\psi=\Gamma'/\Gamma$ is the digamma function.

We consume the following statements.

- **(I1)–(I3), (I6), (I7)** of the [truncated explicit formula page](04-truncated-explicit-formula-pnt.md#definitions-and-inputs): the Dirichlet series $-\zeta'/\zeta(s)=\sum\Lambda(n)n^{-s}$ for $\operatorname{Re}s>1$ [Lean]; the entire continuation of $(s-1)\zeta(s)$, the functional equation $\Lambda_\zeta(1-s)=\Lambda_\zeta(s)$ for $\Lambda_\zeta=\Gamma_{\mathbb R}\zeta$, nonvanishing on $\operatorname{Re}s\ge1$ and $\zeta(0)=-\tfrac12$ [Lean]; the local Landau expansion; and the coordinate-gap lemma [Lean, read].
- **(Z) Zeros.** [Lemma 0](04-truncated-explicit-formula-pnt.md#lemma-0-where-the-zeros-are) there: the zeros with $\operatorname{Re}s\le0$ are $-2,-4,\ldots$, and near each of them $\Gamma_{\mathbb R}(s)\zeta(s)=\Lambda_\zeta(1-s)$; the nontrivial zeros, with orders, are invariant under $\rho\mapsto\overline\rho$ and $\rho\mapsto1-\rho$. [Lemma 3](04-truncated-explicit-formula-pnt.md#lemma-3-local-zero-count-and-partial-fractions): for $\lvert t\rvert\ge2$ at most $A_1\log\lvert t\rvert$ zeros have $\lvert\gamma-t\rvert\le1$, and for $-1\le\sigma\le3$, $\zeta(\sigma+it)\ne0$, $\bigl\lvert\zeta'/\zeta(s)-\sum_{\lvert\gamma-t\rvert\le1}(s-\rho)^{-1}\bigr\rvert\le A_1\log\lvert t\rvert$. [Lemma 4(a)](04-truncated-explicit-formula-pnt.md#lemma-4-sums-over-zeros): at most $2A_1\log(T+1)$ zeros have $T\le\lvert\gamma\rvert\le T+1$ [Expository].
- **(S) Stirling.** [Theorem 3 of the Stirling page](02-stirling-in-a-sector.md#theorem-3-stirlings-formula-on-the-slit-plane): on $\mathbb C^-=\mathbb C\setminus(-\infty,0]$, $\Gamma=e^{L}$ with $L(z)=(z-\tfrac12)\operatorname{Log}z-z+\tfrac12\log2\pi+\mu(z)$ and $\mu(z)=\int_0^\infty P(u)(z+u)^{-2}du$, where $0\le P\le\tfrac18$ is continuous and $\mu$ is holomorphic on $\mathbb C^-$ [Expository].
- **(F) Fourier inversion.** If $g\in L^1(\mathbb R)$ is continuous and $h_g\in L^1(\mathbb R)$, then $g(u)=\frac1{2\pi}\int h_g(r)e^{-iru}dr$ for every $u$. Pinned Mathlib `Continuous.fourierInv_fourier_eq` (`Mathlib/Analysis/Fourier/Inversion.lean:174`), stated for $\mathcal Fg(\xi)=\int e^{-2\pi iu\xi}g(u)\,du$, so that $h_g(r)=\mathcal Fg(-r/2\pi)$ [Lean].

## Lemmas

### Lemma 1 (the transform of a weighted-integrable function)

**Lemma 1.** Let $g$ be continuous with $\lVert g\rVert_b<\infty$ for some $b>0$. (a) $\Phi_g$ is holomorphic on the strip $\lvert\operatorname{Re}s-\tfrac12\rvert<b$, and $\lvert\Phi_g(s)\rvert\le\lVert g\rVert_c$ when $\lvert\operatorname{Re}s-\frac12\rvert\le c\le b$. (b) If moreover $g\in C^2$ and $N_b(g)<\infty$, then $g(u)\to0$ as $u\to\pm\infty$, and for $\lvert\operatorname{Re}s-\tfrac12\rvert\le c\le b$, $s\ne\tfrac12$,

$$
\Phi_g(s)=\frac1{(s-\frac12)^2}\int g''(u)e^{(s-1/2)u}du,\qquad \lvert\Phi_g(s)\rvert\le\frac{\lVert g''\rVert_c}{\lvert s-\frac12\rvert^2}.
$$

*Proof.* (a) For $\lvert\operatorname{Re}s-\frac12\rvert\le c$ the integrand is bounded by $\lvert g(u)\rvert e^{c\lvert u\rvert}$, which gives the bound and, by dominated convergence, continuity on each closed substrip. For a closed triangle $\Delta$ in the open strip, Fubini and Cauchy's theorem for the entire function $s\mapsto e^{(s-1/2)u}$ give $\oint_{\partial\Delta}\Phi_g=\int g(u)\oint_{\partial\Delta}e^{(s-1/2)u}ds\,du=0$, so $\Phi_g$ is holomorphic by Morera's theorem.

(b) Put $w=s-\frac12$, so $\lvert\operatorname{Re}w\rvert\le c$. The function $F=ge^{wu}$ is integrable, and $F'=(g'+wg)e^{wu}$ is integrable. Hence $F(u)=F(0)+\int_0^uF'$ has limits at $\pm\infty$, and they are $0$ because $F$ is integrable. The same holds for $g'e^{wu}$. Two integrations by parts give $\int ge^{wu}=-w^{-1}\int g'e^{wu}=w^{-2}\int g''e^{wu}$, and the bound follows. The case $w=0$ of the limit argument gives $g(\pm\infty)=0$. $\square$ [Expository]

### Definition 2 (admissible test functions)

A function $g:\mathbb R\to\mathbb C$ is **admissible** if

- **(A1)** $g$ is continuous and $\lVert g\rVert_b<\infty$ for some $b>3/2$, and
- **(A2)** there is $C_g$ with $\lvert\Phi_g(s)\rvert\le C_g(1+\lvert\operatorname{Im}s\rvert)^{-2}$ for $-1\le\operatorname{Re}s\le2$.

By Lemma 1, $\Phi_g$ is then holomorphic on an open strip containing $-1\le\operatorname{Re}s\le2$. In particular $h_g$ is holomorphic on $\lvert\operatorname{Im}z\rvert<b$, and $\lvert h_g(r)\rvert\le C_g(1+\lvert r\rvert)^{-2}$ on the real line, so $h_g\in L^1(\mathbb R)$.

### Definition 4 and Lemma 3 (classes of admissible functions)

**Definition 4.** $\mathcal P_c=\{F\in C^2(\mathbb R):N_c(F)<\infty\}$, and $\mathcal P=\mathcal P_2$.

$\mathcal P$ contains $C_c^2(\mathbb R)$, $C_c^\infty(\mathbb R)$ and every function $e^{-iau}p(u)e^{-u^2/\kappa}$ with $a\in\mathbb R$, $\kappa>0$ and $p$ a polynomial.

**Lemma 3.** (a) Every $g\in\mathcal P_c$ with $c>3/2$ is admissible, with $C_g=4\,N_{3/2}(g)$.
(b) Let $f,k\in\mathcal P_c$ with $c\ge1$. Then $f\ast k\in\mathcal P_c$, $(f\ast k)'=f'\ast k$, $(f\ast k)''=f'\ast k'$, and $N_c(f\ast k)\le N_c(f)N_c(k)$. Also $f^\ast\in\mathcal P_c$ with $N_c(f^\ast)=N_c(f)$.
(c) For $f\in\mathcal P$, $g=f\ast f^\ast$ is admissible and

$$
\Phi_g(s)=\Phi_f(s)\,\overline{\Phi_f(1-\overline s)},\qquad h_g(z)=h_f(z)\,\overline{h_f(\overline z)},\qquad h_g(r)=\lvert h_f(r)\rvert^2\ (r\in\mathbb R).
$$

*Proof.* (a) Lemma 1 with $c=3/2$ gives $\lvert\Phi_g(s)\rvert\le\min\bigl(\lVert g\rVert_{3/2},\lVert g''\rVert_{3/2}/\lvert s-\frac12\rvert^2\bigr)$ on $-1\le\operatorname{Re}s\le2$. If $\lvert t\rvert\ge1$, then $\lvert s-\frac12\rvert^2\ge t^2\ge(1+\lvert t\rvert)^2/4$. If $\lvert t\rvert<1$, then $1\le4(1+\lvert t\rvert)^{-2}$.

(b) Since $e^{c\lvert u\rvert}\le e^{c\lvert v\rvert}e^{c\lvert u-v\rvert}$, Tonelli gives $\lVert F\ast K\rVert_c\le\lVert F\rVert_c\lVert K\rVert_c$ for measurable $F,K$. As in Lemma 1(b), $f$ and $f'$ tend to $0$ at $\pm\infty$, so both are bounded and uniformly continuous. Differentiate $(f\ast k)(u)=\int f(u-v)k(v)dv$ under the integral. The difference quotients of $f$ are bounded by $\sup\lvert f'\rvert$ and $k\in L^1$, so $(f\ast k)'=f'\ast k$. Writing $f'\ast k(u)=\int f'(v)k(u-v)dv$ and using that $k'$ is bounded gives $(f\ast k)''=f'\ast k'$, a continuous function. The norm bound follows from the three products $\lVert f\rVert_c\lVert k\rVert_c$, $\lVert f'\rVert_c\lVert k\rVert_c$, $\lVert f'\rVert_c\lVert k'\rVert_c$. The statement about $f^\ast$ is immediate.

(c) By (b) and (a), $g\in\mathcal P_2$ is admissible. For $\lvert\operatorname{Re}w\rvert\le2$, Fubini gives

$$
\int g(u)e^{wu}du=\iint f(v)\overline{f(v-u)}e^{wu}\,du\,dv=\int f(v)e^{wv}dv\cdot\int\overline{f(y)}e^{-wy}dy .
$$

With $w=s-\frac12$, the last factor is $\overline{\int f(y)e^{(-\overline w)y}dy}$ and $-\overline w=(1-\overline s)-\frac12$. This is the first identity. Put $s=\frac12+iz$; then $1-\overline s=\frac12+i\overline z$, which gives the second. For real $z=r$ it reads $h_g(r)=\lvert h_f(r)\rvert^2$. $\square$ [Expository]

### Lemma 4 (the digamma function off the real axis)

**Lemma 4.** For $z\in\mathbb C$ with $\lvert\operatorname{Im}z\rvert\ge\frac12$, $\lvert\psi(z)\rvert\le\log\lvert z\rvert+8$. There is an absolute constant $A_3$ with $\lvert\psi(\frac s2)\rvert\le A_3\log(\lvert\operatorname{Im}s\rvert+2)$ for $\frac12\le\operatorname{Re}s\le2$, and $\psi(\overline z)=\overline{\psi(z)}$.

*Proof.* By (S), $\psi=L'$ on $\mathbb C^-$, and $L'(z)=\operatorname{Log}z-\frac1{2z}+\mu'(z)$. Let $\lvert\operatorname{Im}z\rvert=y\ge y_0>0$. Then $\lvert z+u\rvert^2\ge(\operatorname{Re}z+u)^2+y_0^2$ for all $u\ge0$, so the $z$-derivative $-2P(u)(z+u)^{-3}$ of the integrand of $\mu$ is dominated by an integrable function of $u$, uniformly for such $z$ in a bounded set. Hence $\mu'(z)=-2\int_0^\infty P(u)(z+u)^{-3}du$ and

$$
\lvert\mu'(z)\rvert\le\frac14\int_{-\infty}^{\infty}\frac{dv}{(v^2+y^2)^{3/2}}=\frac1{2y^2}\le2 .
$$

Also $\lvert z\rvert\ge\frac12$, so $\lvert\operatorname{Log}z\rvert\le\bigl\lvert\log\lvert z\rvert\bigr\rvert+\pi\le\log\lvert z\rvert+2\log2+\pi$, and $\lvert1/(2z)\rvert\le1/(2y)\le1$. So $\lvert\psi(z)\rvert\le\log\lvert z\rvert+\pi+3+2\log2<\log\lvert z\rvert+8$. For the second claim, $\lvert\operatorname{Im}(s/2)\rvert\ge\frac12$ when $\lvert\operatorname{Im}s\rvert\ge1$, and $\lvert s/2\rvert\le\lvert\operatorname{Im}s\rvert+1$. On the compact rectangle $\frac12\le\operatorname{Re}s\le2$, $\lvert\operatorname{Im}s\rvert\le1$ the function $\psi(s/2)$ is continuous because $\operatorname{Re}(s/2)>0$. Finally $\Gamma$ is real on $(0,\infty)$, so $\psi(\overline z)=\overline{\psi(z)}$ by the identity theorem. $\square$ [Expository]

### Lemma 5 (the completed function)

**Lemma 5.** The function $\xi(s)=\frac12s(s-1)\Gamma_{\mathbb R}(s)\zeta(s)$ extends to an entire function with $\xi(1-s)=\xi(s)$ and $\xi(\overline s)=\overline{\xi(s)}$. Its zeros are exactly the nontrivial zeros of $\zeta$, with the same orders. Wherever $\xi(s)\ne0$, $s\ne0,1$ and $s\notin\{-2,-4,\ldots\}$,

$$
\frac{\xi'}{\xi}(s)=\frac1s+\frac1{s-1}-\frac12\log\pi+\frac12\psi\Bigl(\frac s2\Bigr)+\frac{\zeta'}{\zeta}(s).
$$

*Proof.* Write $\xi(s)=\frac12\,s\,\Gamma_{\mathbb R}(s)\,f(s)$ with $f(s)=(s-1)\zeta(s)$ entire and $f(1)=1$ (I3). $\Gamma_{\mathbb R}$ has no zeros and has simple poles exactly at $0,-2,-4,\ldots$. At $s=0$ the factor $s$ cancels the pole, and $\xi(0)=\frac12\cdot2\cdot f(0)=-\zeta(0)=\frac12$. At $s=-2k$ ($k\ge1$), (Z) gives $\xi(s)=\frac12s(s-1)\Lambda_\zeta(1-s)$ near $-2k$. The right side is holomorphic there, and $\xi(-2k)=\frac12(-2k)(-2k-1)\Gamma_{\mathbb R}(1+2k)\zeta(1+2k)\ne0$. At $s=1$, $\xi(1)=\frac12\Gamma_{\mathbb R}(1)=\frac12$. At every other point the factor $\frac12s\Gamma_{\mathbb R}(s)$ is holomorphic and nonzero, so the zeros of $\xi$ are the zeros of $\zeta$ outside $\{0,1,-2,-4,\ldots\}$, with orders. By (Z) these are the nontrivial zeros. The functional equation of $\Lambda_\zeta$ gives $\xi(1-s)=\frac12(1-s)(-s)\Lambda_\zeta(1-s)=\xi(s)$. All factors are real on $(1,\infty)$, which gives the reflection. The formula for $\xi'/\xi$ is the logarithmic derivative of the product $\frac12\cdot s\cdot(s-1)\cdot e^{-(s/2)\log\pi}\cdot\Gamma(s/2)\cdot\zeta(s)$. $\square$ [Expository]

Differentiating $\xi(1-s)=\xi(s)$ gives $\frac{\xi'}{\xi}(1-s)=-\frac{\xi'}{\xi}(s)$.

### Lemma 6 (good heights)

**Lemma 6.** There is an absolute constant $A_4$ such that for every integer $k\ge2$ there is $T_k\in[k,k+1]$ with: no nontrivial zero has $\lvert\gamma\rvert=T_k$, and

$$
\Bigl\lvert\frac{\xi'}{\xi}(\sigma\pm iT_k)\Bigr\rvert\le A_4\log^2(k+1)\qquad(-1\le\sigma\le2).
$$

*Proof.* The zeros with $\gamma\in[k-1,k+2]$ satisfy $\lvert\gamma-k\rvert\le1$ or $\lvert\gamma-(k+1)\rvert\le1$. By (Z) there are at most $n_k\le2A_1\log(k+1)$ of them. By (I7) there is $T_k\in[k,k+1]$ at distance at least $1/(2(n_k+1))$ from each of their ordinates. Zeros with $\gamma\notin[k-1,k+2]$ have $\lvert\gamma-T_k\rvert\ge1$.

Let $s=\sigma+iT_k$ with $-1\le\sigma\le2$. Then $\zeta(s)\ne0$: a zero there would be nontrivial (trivial zeros are real) with ordinate $T_k$. By (Z) with $t=T_k\ge2$,

$$
\Bigl\lvert\frac{\zeta'}{\zeta}(s)\Bigr\rvert\le\sum_{\lvert\gamma-T_k\rvert\le1}\frac1{\lvert s-\rho\rvert}+A_1\log T_k\le n_k\cdot2(n_k+1)+A_1\log(k+1),
$$

since $\lvert s-\rho\rvert\ge\lvert T_k-\gamma\rvert$. Next $\lvert1/s\rvert,\lvert1/(s-1)\rvert\le1/T_k\le\frac12$, and Lemma 4 at $z=s/2$, where $\lvert\operatorname{Im}z\rvert=T_k/2\ge1$, gives $\frac12\lvert\psi(s/2)\rvert\le\frac12\log(k+3)+4$. Lemma 5 combines these. At $\sigma-iT_k$ use $\frac{\xi'}{\xi}(\overline s)=\overline{\frac{\xi'}{\xi}(s)}$. $\square$ [Expository]

### Lemma 7 (moving a line integral)

**Lemma 7.** Let $a<b$ and let $F$ be holomorphic on an open set containing $a\le\operatorname{Re}s\le b$, with $\lvert F(s)\rvert\le C(1+\lvert\operatorname{Im}s\rvert)^{-3/2}$ there. Then $\int_{(a)}F(s)\,ds=\int_{(b)}F(s)\,ds$, both lines oriented upwards and both integrals absolutely convergent.

*Proof.* Apply Cauchy's theorem to the rectangle $[a,b]\times[-T,T]$. Each horizontal side contributes at most $(b-a)C(1+T)^{-3/2}$, which tends to $0$. $\square$ [Expository]

## Theorems and proofs

### Theorem 1 (the Guinand–Weil explicit formula)

**Theorem 1.** Let $g$ be admissible and $h=h_g$. Then

$$
\sum_\rho h(z_\rho)=h\bigl(\tfrac i2\bigr)+h\bigl(-\tfrac i2\bigr)-g(0)\log\pi+\frac1{2\pi}\int_{-\infty}^{\infty}h(r)\operatorname{Re}\psi\Bigl(\frac14+\frac{ir}2\Bigr)dr-\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}\bigl(g(\log n)+g(-\log n)\bigr).
$$

The sum over zeros, the integral and the sum over $n$ converge absolutely.

*Proof.* Write $\Phi=\Phi_g$, so $\Phi(\rho)=h(z_\rho)$, $\Phi(0)=h(\frac i2)$ and $\Phi(1)=h(-\frac i2)$. Put $F(s)=\Phi(s)+\Phi(1-s)$. If $-1\le\operatorname{Re}s\le2$ then also $-1\le\operatorname{Re}(1-s)\le2$, so (A2) gives $\lvert F(s)\rvert\le2C_g(1+\lvert\operatorname{Im}s\rvert)^{-2}$ on that strip.

*Step 1 (the rectangle).* For $k\ge2$ let $R_k$ be the rectangle with vertices $2\pm iT_k$ and $-1\pm iT_k$, with $T_k$ from Lemma 6. $\Phi$ is holomorphic on a neighbourhood of $R_k$ (Definition 2). $\xi'/\xi$ is meromorphic with simple poles at the zeros of $\xi$, of residue equal to the order. No zero of $\xi$ lies on $\partial R_k$: the vertical sides have $\operatorname{Re}s\notin(0,1)$, and the horizontal sides avoid all ordinates by Lemma 6. The residue theorem and Lemma 5 give

$$
\frac1{2\pi i}\oint_{\partial R_k}\Phi(s)\frac{\xi'}{\xi}(s)\,ds=\sum_{\lvert\gamma\rvert<T_k}\Phi(\rho)=\sum_{\lvert\gamma\rvert<T_k}h(z_\rho).
$$

*Step 2 (folding the left side).* The left side runs from $-1+iT_k$ down to $-1-iT_k$. Substitute $s=1-w$, so that $w$ runs up from $2-iT_k$ to $2+iT_k$ and $ds=-dw$. Since $\frac{\xi'}{\xi}(1-w)=-\frac{\xi'}{\xi}(w)$,

$$
\int_{-1+iT_k}^{-1-iT_k}\Phi(s)\frac{\xi'}{\xi}(s)\,ds=-\int_{2-iT_k}^{2+iT_k}\Phi(1-w)\frac{\xi'}{\xi}(1-w)\,dw=\int_{2-iT_k}^{2+iT_k}\Phi(1-w)\frac{\xi'}{\xi}(w)\,dw .
$$

Together with the right side, the two vertical sides give $\int_{2-iT_k}^{2+iT_k}F(s)\frac{\xi'}{\xi}(s)\,ds$.

*Step 3 (horizontal sides).* By (A2) and Lemma 6, each horizontal side contributes at most $3\,C_g(1+T_k)^{-2}A_4\log^2(k+1)$, which tends to $0$.

*Step 4 (the limit).* On the left, $\lvert h(z_\rho)\rvert=\lvert\Phi(\rho)\rvert\le C_g(1+\lvert\gamma\rvert)^{-2}$. With at most $2A_1\log(T+1)$ zeros in each band $T\le\lvert\gamma\rvert\le T+1$ (Z), the sum over all zeros converges absolutely, so the left side of Step 1 tends to $\sum_\rho h(z_\rho)$. On $\operatorname{Re}s=2$, $\lvert\zeta'/\zeta(s)\rvert\le\sum\Lambda(n)n^{-2}$ by (I1), $\lvert1/s\rvert+\lvert1/(s-1)\rvert\le2$, and $\lvert\psi(s/2)\rvert\le A_3\log(\lvert t\rvert+2)$ by Lemma 4. So $\lvert\frac{\xi'}{\xi}(2+it)\rvert\le A\log(\lvert t\rvert+2)$, and $F\,\xi'/\xi$ is absolutely integrable on the line. Hence

$$
\sum_\rho h(z_\rho)=\frac1{2\pi i}\int_{(2)}F(s)\frac{\xi'}{\xi}(s)\,ds .\tag{1}
$$

*Step 5 (the four pieces).* Insert Lemma 5 into (1). Each of the four resulting integrals converges absolutely on $\operatorname{Re}s=2$ by the bounds of Step 4.

(a) *Poles.* Let $G(s)=F(s)\bigl(\frac1s+\frac1{s-1}\bigr)$. Then $G(1-s)=-G(s)$, since $F(1-s)=F(s)$ and $\frac1{1-s}+\frac1{-s}=-\bigl(\frac1s+\frac1{s-1}\bigr)$. On the rectangle $[-1,2]\times[-T,T]$, $G$ has simple poles at $0$ and $1$ with residues $F(0)$ and $F(1)$, both equal to $\Phi(0)+\Phi(1)$. The computation of Step 2 with $G$ in place of $\Phi\,\xi'/\xi$ shows that the left side equals the right side. The horizontal sides are $O(T^{-3})$. Hence $2\cdot\frac1{2\pi i}\int_{(2)}G=2(\Phi(0)+\Phi(1))$, that is,

$$
\frac1{2\pi i}\int_{(2)}F(s)\Bigl(\frac1s+\frac1{s-1}\Bigr)ds=h\bigl(\tfrac i2\bigr)+h\bigl(-\tfrac i2\bigr).
$$

(b) *The constant.* By Lemma 7 move $\int_{(2)}F$ to $\operatorname{Re}s=\frac12$, where $s=\frac12+ir$, $ds=i\,dr$ and $F(\frac12+ir)=h(r)+h(-r)$. By (F) at $u=0$, $\frac1{2\pi}\int h(\pm r)\,dr=g(0)$. So the term $-\frac12\log\pi$ contributes $-\frac12\log\pi\cdot2g(0)=-g(0)\log\pi$.

(c) *The Gamma factor.* $F(s)\psi(s/2)$ is holomorphic on $\operatorname{Re}s>0$, and on $\frac12\le\operatorname{Re}s\le2$ it is $O((1+\lvert t\rvert)^{-2}\log(\lvert t\rvert+2))$ by Lemma 4. Lemma 7 moves it to $\operatorname{Re}s=\frac12$:

$$
\frac1{2\pi i}\int_{(2)}F(s)\tfrac12\psi\bigl(\tfrac s2\bigr)ds=\frac1{4\pi}\int\bigl(h(r)+h(-r)\bigr)\psi\Bigl(\frac14+\frac{ir}2\Bigr)dr=\frac1{2\pi}\int h(r)\operatorname{Re}\psi\Bigl(\frac14+\frac{ir}2\Bigr)dr .
$$

For the last step substitute $r\mapsto-r$ in the $h(-r)$ part and use $\psi(\frac14-\frac{ir}2)=\overline{\psi(\frac14+\frac{ir}2)}$ (Lemma 4). The integral converges absolutely because $h\in L^1$ decays like $(1+\lvert r\rvert)^{-2}$ and $\psi$ grows logarithmically.

(d) *The primes.* On $\operatorname{Re}s=2$, $\frac{\zeta'}{\zeta}(s)=-\sum\Lambda(n)n^{-s}$ by (I1). Since $\sum_n\Lambda(n)n^{-2}\int\lvert F(2+it)\rvert dt<\infty$, sum and integral may be interchanged:

$$
\frac1{2\pi i}\int_{(2)}F(s)\frac{\zeta'}{\zeta}(s)\,ds=-\sum_{n\ge2}\Lambda(n)\,\frac1{2\pi i}\int_{(2)}F(s)n^{-s}\,ds ,
$$

and the series converges absolutely. For each $n$, $\lvert n^{-s}\rvert\le n^{-1/2}$ on $\frac12\le\operatorname{Re}s\le2$, so Lemma 7 moves the inner integral to $\operatorname{Re}s=\frac12$:

$$
\frac1{2\pi i}\int_{(1/2)}F(s)n^{-s}ds=\frac{n^{-1/2}}{2\pi}\int\bigl(h(r)+h(-r)\bigr)e^{-ir\log n}dr=n^{-1/2}\bigl(g(\log n)+g(-\log n)\bigr),
$$

by (F) at $u=\log n$ and at $u=-\log n$ (after $r\mapsto-r$).

Adding (a)–(d) gives the theorem. $\square$ [Expository]

**Corollary 1′ (even real test functions).** If $g$ is admissible, real and even, then $h$ is real and even on $\mathbb R$, the Gamma term is $\frac1\pi\int_0^\infty h(r)\operatorname{Re}\psi(\frac14+\frac{ir}2)dr$, the prime term is $-2\sum\Lambda(n)n^{-1/2}g(\log n)$, and $h(\frac i2)=h(-\frac i2)=\int g(u)\cosh(u/2)\,du$. This is the form used in Examples 1, 2 and 3(b). $\square$

### Weil's functional

For $f\in\mathcal P$ define

$$
W(f)=\sum_\rho h_{f\ast f^\ast}(z_\rho)=\sum_\rho h_f(z_\rho)\,\overline{h_f(\overline{z_\rho})} .
$$

The sum converges absolutely by Lemma 3(c) and Theorem 1, which also expresses $W(f)$ through primes. **$W(f)$ is real.** The map $\rho\mapsto1-\overline\rho$ permutes the nontrivial zeros, preserves orders (Z), and sends $z_\rho$ to $\overline{z_\rho}$. It therefore sends the term for $\rho$ to its complex conjugate. A zero on the line is fixed by the map and its term is $\lvert h_f(z_\rho)\rvert^2$.

### Proposition 3 (one off-line zero makes $W$ negative)

**Proposition 3.** Suppose some nontrivial zero has $\beta\ne\frac12$. Then there are $\lambda>0$ and $a\in\mathbb R$ such that

$$
f(u)=\frac1{2\sqrt{\pi\lambda}}\,e^{-iau}\,e^{-u^2/(4\lambda)},\qquad h_f(r)=e^{-\lambda(r-a)^2},
$$

satisfies $W(f)<0$.

*Proof.* The formula for $h_f$ is the Gaussian integral $\int e^{-u^2/(4\lambda)}e^{i(r-a)u}du=\sqrt{4\pi\lambda}\,e^{-\lambda(r-a)^2}$. By Lemma 3(c), $h_{f\ast f^\ast}(z)=e^{-\lambda(z-a)^2}\cdot\overline{e^{-\lambda(\overline z-a)^2}}=e^{-2\lambda(z-a)^2}$. For a zero $\rho=\beta+i\gamma$ put $\eta_\rho=\beta-\frac12\in(-\frac12,\frac12)$, so $z_\rho-a=(\gamma-a)-i\eta_\rho$ and

$$
e^{-2\lambda(z_\rho-a)^2}=e^{2\lambda Q_a(\rho)}\,e^{4i\lambda\eta_\rho(\gamma-a)},\qquad Q_a(\rho)=\eta_\rho^2-(\gamma-a)^2 .\tag{2}
$$

*Choice of $a$.* Fix a zero $\rho_1$ with $\eta_1=\eta_{\rho_1}\ne0$ and ordinate $\gamma_1$. Let $J=[\gamma_1-\frac{\lvert\eta_1\rvert}2,\gamma_1+\frac{\lvert\eta_1\rvert}2]$. For $a\in J$, $Q_a(\rho_1)\ge\frac34\eta_1^2>0$. Let $\mathcal Z_1$ be the finite set of zeros with $\lvert\gamma-\gamma_1\rvert\le1$ (finite because they are zeros of the nonzero entire function $(s-1)\zeta(s)$ in a compact set). A zero $\rho\notin\mathcal Z_1$ has $\lvert\gamma-a\rvert\ge\frac34$ for $a\in J$, so $Q_a(\rho)<\frac14-\frac9{16}<0$. Let $P$ be the finite set of points $p=(\gamma_\rho,\eta_\rho^2)$ for $\rho\in\mathcal Z_1$, and $Q_p(a)=\eta_\rho^2-(\gamma_\rho-a)^2$. For two distinct points $p,p'$ of $P$, $Q_p(a)-Q_{p'}(a)$ is an affine function of $a$: nonconstant if the ordinates differ, and a nonzero constant if they agree. So it vanishes at most once. Let $E$ consist of these finitely many crossing points and the ordinates of the zeros in $\mathcal Z_1$. Pick $a\in J\setminus E$.

Then exactly one $p_0=(\gamma_0,\eta_0^2)\in P$ maximizes $Q_p(a)$, and $Q_0:=Q_{p_0}(a)\ge\frac34\eta_1^2>0$. Hence $\eta_0^2>(\gamma_0-a)^2>0$, so $\eta_0\ne0$ and $\gamma_0\ne a$. Take $\eta_0>0$. The zeros with point $p_0$ are $\rho_0=\frac12+\eta_0+i\gamma_0$ and $1-\overline{\rho_0}=\frac12-\eta_0+i\gamma_0$, both of order $m_0$ by (Z). Let $\kappa>0$ be the gap between $Q_0$ and the largest $Q_p(a)$ with $p\in P\setminus\{p_0\}$ (or $\kappa=Q_0$ if there is none).

*Estimate.* By (2) the two zeros at $p_0$ contribute $2m_0e^{2\lambda Q_0}\cos\bigl(4\lambda\eta_0(\gamma_0-a)\bigr)$. The other zeros of $\mathcal Z_1$, of total order $M_1$, contribute at most $M_1e^{2\lambda(Q_0-\kappa)}$ in absolute value. For $\rho\notin\mathcal Z_1$ write $x=\lvert\gamma-a\rvert\ge\frac34$. For $\lambda\ge1$,

$$
2\lambda Q_a(\rho)\le2\lambda\bigl(\tfrac14-x^2\bigr)=-\tfrac58\lambda-2\lambda\bigl(x^2-\tfrac9{16}\bigr)\le-\tfrac58\lambda-2\bigl(x^2-\tfrac9{16}\bigr),
$$

so these zeros contribute at most $M_2e^{-5\lambda/8}$ with $M_2=\sum_{\rho\notin\mathcal Z_1}e^{-2((\gamma-a)^2-9/16)}$, finite by the band count in (Z). Now take $\lambda_j=(2j+1)\pi/(4\eta_0\lvert\gamma_0-a\rvert)$, so that the cosine equals $-1$. For $\lambda_j\ge1$,

$$
W(f)\le-e^{2\lambda_jQ_0}\Bigl(2m_0-M_1e^{-2\lambda_j\kappa}-M_2e^{-\lambda_j(2Q_0+5/8)}\Bigr),
$$

which is negative for all large $j$. $\square$ [Expository]

The proof uses only the zero side. Weil's own argument multiplies the Gaussian by a polynomial that vanishes at the finitely many other zeros near $\rho_0$ (Remark 2). Here the centre $a$ is chosen so that a single pair dominates, and the scale $\lambda$ so that its phase is $-1$.

### Lemma 8 (continuity of $W$) and Lemma 9 (approximation)

**Lemma 8.** There is an absolute constant $K$ such that for $f_1,f_2\in\mathcal P$,

$$
\lvert W(f_1)-W(f_2)\rvert\le K\,N_2(f_1-f_2)\bigl(N_2(f_1)+N_2(f_2)\bigr).
$$

*Proof.* For $g\in\mathcal P_1$ let $A(g)$ denote the right side of Theorem 1. We show that every term converges absolutely and $\lvert A(g)\rvert\le K\,N_1(g)$.

- $\lvert h_g(\pm\frac i2)\rvert\le\int\lvert g\rvert e^{\lvert u\rvert/2}\le N_1(g)$.
- $g(u)\to0$ as $u\to\pm\infty$ (Lemma 1(b)), so $\lvert g(0)\rvert\le\int\lvert g'\rvert\le N_1(g)$.
- By Lemma 1 on $\operatorname{Re}s=\frac12$, $\lvert h_g(r)\rvert\le\min\bigl(\lVert g\rVert_1,\lVert g''\rVert_1r^{-2}\bigr)\le4N_1(g)(1+\lvert r\rvert)^{-2}$, so by Lemma 4 the Gamma term is at most $K_1N_1(g)$ with $K_1=\frac2\pi\int(1+\lvert r\rvert)^{-2}A_3\log(\lvert r\rvert+2)\,dr$.
- For $u\ge0$, $\lvert g(u)\rvert\le\int_u^\infty\lvert g'\rvert\le e^{-u}\int\lvert g'(v)\rvert e^{\lvert v\rvert}dv$, and likewise for $u\le0$. So $\lvert g(\pm\log n)\rvert\le N_1(g)/n$, and the prime term is at most $2N_1(g)\sum\Lambda(n)n^{-3/2}$.

$A$ is linear. By Theorem 1, $W(f)=A(f\ast f^\ast)$. Write $f_1\ast f_1^\ast-f_2\ast f_2^\ast=(f_1-f_2)\ast f_1^\ast+f_2\ast(f_1-f_2)^\ast$. Lemma 3(b) and $N_1\le N_2$ give $N_1(f_1\ast f_1^\ast-f_2\ast f_2^\ast)\le N_2(f_1-f_2)\bigl(N_2(f_1)+N_2(f_2)\bigr)$. $\square$ [Expository]

**Lemma 9.** Let $f\in\mathcal P\cap C^\infty$. Fix $\chi\in C_c^\infty(\mathbb R)$ with $0\le\chi\le1$ and $\chi=1$ on $[-1,1]$, and put $f_n(u)=\chi(u/n)f(u)$. Then $f_n\in C_c^\infty(\mathbb R)$ and $N_2(f_n-f)\to0$.

*Proof.* $f_n-f=(\chi(u/n)-1)f$ vanishes on $[-n,n]$. Its first two derivatives are combinations of $f,f',f''$ with coefficients bounded by $1+\sup\lvert\chi'\rvert+\sup\lvert\chi''\rvert$ for $n\ge1$. Hence $N_2(f_n-f)\le C_\chi\int_{\lvert u\rvert\ge n}(\lvert f\rvert+\lvert f'\rvert+\lvert f''\rvert)e^{2\lvert u\rvert}du\to0$. $\square$ [Expository]

### Theorem 2 (Weil's criterion)

**Theorem 2.** The following are equivalent.

(a) The Riemann hypothesis: every nontrivial zero has $\beta=\frac12$.
(b) $W(f)\ge0$ for every $f\in\mathcal P$.
(c) $W(f)\ge0$ for every $f\in C_c^\infty(\mathbb R)$.

*Proof.* (a)$\Rightarrow$(b). Under (a) every $z_\rho$ is real, so each term of $W(f)$ is $h_f(z_\rho)\overline{h_f(z_\rho)}=\lvert h_f(z_\rho)\rvert^2\ge0$.

(b)$\Rightarrow$(c). $C_c^\infty(\mathbb R)\subset\mathcal P$.

(c)$\Rightarrow$(a). Suppose (a) fails. Proposition 3 gives a modulated Gaussian $f$, which lies in $\mathcal P\cap C^\infty$, with $W(f)<0$. Lemma 9 gives $f_n\in C_c^\infty$ with $N_2(f_n-f)\to0$, so $N_2(f_n)$ stays bounded, and Lemma 8 gives $W(f_n)\to W(f)<0$. Then $W(f_n)<0$ for large $n$, contradicting (c). $\square$ [Expository]

**Corollary 2′ (the arithmetic form).** The Riemann hypothesis holds if and only if, for every $f\in C_c^\infty(\mathbb R)$ and $g=f\ast f^\ast$,

$$
\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}\bigl(g(\log n)+g(-\log n)\bigr)\le h_g\bigl(\tfrac i2\bigr)+h_g\bigl(-\tfrac i2\bigr)-g(0)\log\pi+\frac1{2\pi}\int h_g(r)\operatorname{Re}\psi\Bigl(\frac14+\frac{ir}2\Bigr)dr .
$$

*Proof.* Theorems 1 and 2. $\square$

In this form the zeros have disappeared. The inequality is a statement about primes and the Gamma function alone, and Example 3 checks it numerically for a few $f$.

## Remarks

**Remark 1 (history and normalizations).** For Riemann's formula and von Mangoldt's proof of the form for $\psi(x)$ see the [truncated explicit formula page](04-truncated-explicit-formula-pnt.md#remarks). Bombieri credits Guinand with the first study of the explicit formula in a general setting, in 1942 [Guinand1942] [Bombieri2000Weil, p. 183]. Guinand's paper [Guinand1948] gives a summation formula of this kind for prime numbers; we have checked its bibliographic record but have not read its text, so no statement on this page depends on it. Weil [Weil1952] proved the formula for Hecke $L$-functions with test functions $F$ that are piecewise $C^1$ (normalized at jumps to the mean value) with $F,F'=O(e^{-(1/2+b)\lvert x\rvert})$ for some $b>0$ (his conditions (A), (B)). His equation (11) is the explicit formula. Bombieri states the formula for $\zeta$ with $f\in C_0^\infty((0,\infty))$ and the Mellin transform $\int f(x)x^{s-1}dx$ [Bombieri2000Weil, §2, pp. 186–190]. With $f(x)=x^{-1/2}g(\log x)$ that transform is our $\Phi_g(s)$. Our class (A1)–(A2) is narrower than Weil's, which allows jumps and needs only $F,F'=O(e^{-(1/2+b)\lvert x\rvert})$, and wider than Bombieri's, which has compact support in $\log x$.

**Remark 2 (Weil's proof of the converse).** Weil's criterion is the unnumbered lemma following (11) [Weil1952]: for $L(s)$ to satisfy the Riemann hypothesis it is necessary and sufficient that the common value of the two sides of (11) be $\ge0$ for every $F=F_0(x)\ast\overline{F_0(-x)}$ with $F_0$ satisfying (A), (B). For the converse he takes $\Psi_0(z)=P(z)e^{-Az^2}$ in the shifted variable $z=i(s-\frac12-i\gamma_0)$, with $P(z)=zQ(z)Q(-z)$, where $Q$ has a simple zero at every other zero $\eta$ with $\lvert\operatorname{Re}\eta\rvert\le2$, and lets $A\to\infty$. Proposition 3 replaces the polynomial by the choice of centre and phase.

**Remark 3 (Bombieri's strict form).** Write $\mathcal Mg(s)=\int_0^\infty g(x)x^{s-1}dx$. Bombieri proves the strict version: the Riemann hypothesis holds if and only if $\sum_\rho\mathcal Mg(\rho)\overline{\mathcal Mg(1-\overline\rho)}>0$ for every nonzero $g\in C_0^\infty((0,\infty))$ [Bombieri2000Weil, Theorem 1, p. 191]. Under the hypothesis, equality would force the entire function of exponential type $\mathcal Mg$ to vanish at every zero. It would then have at least $(1/\pi+o(1))R\log R$ zeros in $\lvert s\rvert\le R$, whereas such a function has $O(R)$. For the converse he sketches an argument through Li's criterion rather than Weil's [Bombieri2000Weil, pp. 191–193]. We have not reproduced the strict form, so it carries the status [Paper].

**Remark 4 (small support).** If $f$ is supported in an interval of length less than $\log2$, then $g=f\ast f^\ast$ is supported in $(-\log2,\log2)$, the prime sum in Theorem 1 is empty, and positivity becomes a statement about the archimedean terms only. Yoshida studied the form on functions supported in short intervals $[-t,t]$ [Bombieri2000Weil, p. 184]. Bombieri proves positivity for $F$ supported in an interval $I$ with $\lvert I\rvert<\log2$, with a lower bound of the form $\bigl(\log(1/\lvert I\rvert)-\log\log(1/\lvert I\rvert)-O(1)\bigr)\lVert F\rVert^2$ in his normalization [Bombieri2000Weil, §12, Theorem 12, p. 226] [Paper]. Example 3(b) with $L=0.25$ lies in this range. The ledger records a computer-assisted positivity certificate for localized Weil forms on a larger finite window by this book's author ([Contributions](../CONTRIBUTIONS.md), `riemann_hypothesis_45`); like every finite-window result, it does not decide the Riemann hypothesis.

**Remark 5 (what the hypotheses do).** (A1) with $b>3/2$ makes $\Phi_g$ holomorphic on the closed strip $-1\le\operatorname{Re}s\le2$ used in Step 1. Anti-control (A) shows that some decay beyond $e^{-\lvert u\rvert/2}$ is needed for the pole terms and the prime sum. The exponent in (A2) can be anything above $1$ for the argument as written (Lemma 7 needs $>1$, and Step 3 needs the decay to beat $\log^2T$). The left edge $\operatorname{Re}s=-1$ is a convenience. Any edge $\operatorname{Re}s=-\delta$ with $0<\delta\le1$ would do, with the right edge at $1+\delta$ and (A1) relaxed to $b>\frac12+\delta$; Lemma 6 applies unchanged because the band $-\delta\le\sigma\le1+\delta$ lies inside $-1\le\sigma\le3$.

## Sharp versus smooth: relation to the truncated explicit formula

The sharp formula of the [truncated explicit formula page](04-truncated-explicit-formula-pnt.md#theorem-b-truncated-explicit-formula) is formally the case

$$
g_x(u)=e^{u/2}\,\mathbf 1_{[0,\log x]}(u),\qquad h_{g_x}(z_\rho)=\int_0^{\log x}e^{\rho u}\,du=\frac{x^\rho-1}\rho .
$$

Indeed $n^{-1/2}g_x(\log n)=\mathbf 1_{n\le x}$, so the prime sum of Theorem 1 becomes $\psi(x)$, the zero sum carries the terms $x^\rho/\rho$, and $h_{g_x}(-\frac i2)=x-1$ produces the main term. But $g_x$ is discontinuous at $0$ and at $\log x$, and $h_{g_x}$ decays only like $1/\lvert r\rvert$. So (A2) fails, $\sum_\rho\lvert h(z_\rho)\rvert$ diverges as in Anti-control (B), and Theorem 1 does not apply. That page instead truncates at height $T$ and pays the error $O(x\log^2(xT)/T)$ (its Theorem B). Smoothing the two jumps of $g_x$ over a width $\delta$ in $u$ makes the weight admissible, and Theorem 1 then gives an absolutely convergent formula for a smoothed $\psi$. That is the trade-off of Example 2: the truncation error after $K$ zeros falls like $h(\gamma_K)$, a Gaussian here, against $1/T$ for the sharp cutoff.

The two pages also differ in what they use about the zeros. Theorem B of the sharp page uses the functional equation only to bound $\zeta$ to the left of the critical strip (its Lemma 2). Theorem 1 here uses it as an exact symmetry, to fold the left edge onto the right one. That is why its zero side is symmetric under $z\mapsto-z$ and $z\mapsto\overline z$, and why it can be made into a quadratic form.

## Relation to Chapter 14

[§14.1.2](14-masullos-trace-formula-route.md#1412-why-weilconnes-need-positivity-whereas-masullo-tries-to-filter-by-strips) explains why the trace of a convolution operator on Masullo's Fréchet space only reproduces "Weil's classical explicit formula", and contrasts the Weil–Connes route, where everything reduces to the positivity $W(\varphi\ast\varphi^\ast)\ge0$, with Masullo's strip filtering, which renounces that positivity. Theorem 1 is the formula quoted there in the case $F=\mathbb Q$ with trivial character, written on $\mathbb R_{>0}$ via $x=e^u$. Theorem 2 is the positivity statement, proved here in both directions for $\zeta$. We do not restate the adelic version or Masullo's claims; Chapter 14 records their status.

## Relation to the archive

The archive contains no Guinand–Weil formula and no Weil positivity criterion. A search of `lean/src` for `guinand`, `weil_explicit`, `weil_positiv`, `weil_criterion`, `WeilQuadratic` and `weil_distribution` (2026-12-06) finds only `GlobalTheory.WeilCriterion` (`Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeilCriterionInvariantMeasureHomogeneousSpace.lean`). That is Weil's criterion for the existence of an invariant measure on a homogeneous space $G/H$, a different theorem with the same name. The `LinearWeilFunctional…` declarations of `DivisorProofs/` concern Weil representations of theta lifts, also unrelated.

The archive's explicit formula for Chapter 4 is `ExplicitS` (`DeuringHeilbronnM.lean:53–66`), produced by `smoothed_explicit_formula` (`PNTExplMain.lean:15`) and used in `pnt_progressions_relative_weak_holds` (`PNTFinal.lean:22–24`) [Lean, read in [§4.10.6](04-auxiliary-prime-pairs-and-host-fields.md#4106-the-differenced-explicit-formula-differenced_explicit_formula)]. It differs from Theorem 1 in four ways:

| Theorem 1 here | `ExplicitS` in the archive |
| --- | --- |
| $\zeta$ only | every Dirichlet character $\chi$ modulo $M\ge3$ |
| two-sided weight $g(\pm\log n)$, Mellin transform of $x^{-1/2}g(\log x)$ | one-sided Riesz kernel `exKer y w` $=y^w/(w(w-1))$ (`PNTExplDefs.lean:18`) |
| contour folded by the functional equation; every nontrivial zero appears | left edge at $\operatorname{Re}s=\sigma_1\in[1-\kappa,1-3\kappa/4]$; only zeros with $\operatorname{Re}\rho>1-\kappa$, $\lvert\operatorname{Im}\rho\rvert\le T+1$ appear; no functional equation |
| exact identity, absolutely convergent | inequality with error $C((MT)^Cy^{-\kappa/2}+\log y\log^2(MT)/T)$ |

So the main proof consumes neither theorem of this page. The archive's explicit formula serves the prime number theorem in progressions and needs zeros only near $\operatorname{Re}s=1$, where a one-sided formula suffices. Its route to the Riemann hypothesis runs through the [Landau-window criterion of Chapter 3](03-landau-window-criterion.md), which [Chapter 15](15-two-proofs-side-by-side.md) compares with Masullo's route; no step of it is a positivity statement of Weil's type.

## Sources and reading boundary

| Statement on this page | Source | Status |
| --- | --- | --- |
| Lemmas 1, 3, 7 | proofs here; Morera, Fubini, Cauchy | [Expository] |
| Lemma 4 | (S) = Theorem 3 of the Stirling page | [Expository] |
| Lemma 5 | (I3), (Z); Mathlib `completedRiemannZeta_one_sub`, `riemannZeta_zero` via the truncated-formula page | [Expository] from [Lean] inputs |
| Lemma 6 | (Z) = Lemmas 3, 4 of the truncated-formula page; (I7) = Lemma 4.10.23 | [Expository] |
| Theorem 1, Corollary 1′ | proofs here; (F) = Mathlib `Continuous.fourierInv_fourier_eq`; [Weil1952, (11)]; [Bombieri2000Weil, §2] | [Expository]; numerics [Checked] |
| Proposition 3, Lemmas 8, 9, Theorem 2, Corollary 2′ | proofs here; [Weil1952, lemma after (11)]; [Bombieri2000Weil, Theorem 1, p. 191] | [Expository] |
| Remark 3 (strict positivity) | [Bombieri2000Weil, Theorem 1 and proof, pp. 191–193] | [Paper] |
| Remark 4 (small support) | [Bombieri2000Weil, Theorem 12, p. 226]; Yoshida 1992 as cited there | [Paper] |
| [Guinand1948] content | not read (publisher access only) | bibliographic record [Checked], content [Open] |
| Zero ordinates | Odlyzko's table `zeros1`; RH verified to height $3\cdot10^{12}$ [PlattTrudgian2021] | [Community] data, [Checked] arithmetic |
| `ExplicitS`, `exKer`, `PNTFinal.lean:16–24` | archive | [Lean, read] |
| `GlobalTheory.WeilCriterion` | archive, homonym | [Lean], statement and namespace read |

Bibliographic details, page checks and hashes are in the [source register](../sources/SOURCES.md#ch04-guinand-weil-sources).

**Reading boundary.** The proofs of Lemmas 1–9, Theorems 1–2 and Proposition 3 are complete given (I1)–(I3), (I6), (I7), (Z), (S) and (F). We did not re-read the bodies behind those inputs, which carry the statuses of the pages cited. Nothing on this page changes the status of any archive declaration.
