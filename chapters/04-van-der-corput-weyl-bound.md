<a id="van-der-corput-weyl"></a>

# Van der Corput's exponential sums and the Weyl bound for ζ(1/2+it)

> **[Expository]** Classical companion to [Chapter 4](04-auxiliary-prime-pairs-and-host-fields.md). Write $e(x)=e^{2\pi ix}$. The page proves the Kusmin–Landau first-derivative bound $\bigl\lvert\sum e(f(n))\bigr\rvert\le\cot(\pi\delta/2)$, the second-derivative test $\bigl\lvert\sum_{a<n\le b}e(f(n))\bigr\rvert\le4\alpha(b-a)\lambda^{1/2}+7\lambda^{-1/2}$, the Weyl–van der Corput differencing inequality (the A-process) and the third-derivative test, all with explicit constants. From these and the [approximate functional equation](03-riemann-siegel-turing.md#theorem-1-hardylittlewood-with-constants) it proves $\lvert\zeta(\frac12+it)\rvert\le9\,t^{1/6}\log t+4\,t^{1/6}+73$ for $t\ge2\pi$. The Poisson-summation step (the B-process), exponent pairs and Bourgain's exponent $13/84$ are stated with their sources and not proved. A check script recomputes every example. Chapter 4's main line does not use any of these bounds; the last section says where the nearest archive objects sit.

## Motivation

The [convexity companion](04-phragmen-lindelof-convexity.md#why-the-exponent-14-is-called-the-convexity-exponent) shows that $\zeta(\frac12+it)\ll_\varepsilon t^{1/4+\varepsilon}$, and that the exponent $1/4$ is the best that interpolation between the lines $\sigma=1+\varepsilon$ and $\sigma=-\varepsilon$ can give. The [Riemann–Siegel companion](03-riemann-siegel-turing.md#theorem-1-hardylittlewood-with-constants) gives the same exponent by a different route: at $\sigma=\frac12$ and $x=y=\sqrt{t/2\pi}$ the approximate functional equation reduces $\zeta(\frac12+it)$ to two sums of length about $t^{1/2}$,
$$
\zeta(\tfrac12+it)=\sum_{n\le x}n^{-1/2-it}+\chi(\tfrac12+it)\sum_{n\le x}n^{-1/2+it}+O(t^{-1/4}),
$$
and the trivial bound $\sum_{n\le x}n^{-1/2}\le2x^{1/2}$ gives $O(t^{1/4})$. The companion ends by noting that anything better needs cancellation in $\sum n^{-it}$. This page supplies that cancellation.

Write $n^{-it}=e(f(n))$ with $f(u)=-\frac t{2\pi}\log u$. On a block $N<n\le2N$ the derivatives have sizes $\lvert f'\rvert\approx t/N$, $\lvert f''\rvert\approx t/N^2$ and $\lvert f'''\rvert\approx t/N^3$. Exponential sums with a smooth phase are controlled by the size of some derivative:

1. If $f'$ stays away from the integers, the sum is bounded independently of its length (Theorem 1).
2. If $f''$ is small but of fixed sign, $f'$ crosses each integer once and quickly, and the sum is $O(N\lambda^{1/2}+\lambda^{-1/2})$ with $\lambda\approx\lvert f''\rvert$ (Theorem 2).
3. Squaring the sum and shifting the variable (Weyl's differencing, Lemma 3) replaces $f$ by $f(n+r)-f(n)$, whose second derivative is $r$ times the third derivative of $f$. This gives the third-derivative test (Theorem 4).

For $\sum n^{-it}$ the third derivative is the right one on every block $N\le t^{1/2}$, and the resulting bound $N^{1/2}t^{1/6}$ per block, after partial summation and $O(\log t)$ blocks, gives $\zeta(\frac12+it)\ll t^{1/6}\log t$. The Lindelöf hypothesis asks for the exponent $0$; it is implied by the Riemann hypothesis and is open.

## Examples

All numbers below are computed by the [check script](../sources/SOURCES.md#ch04-van-der-corput-weyl-sources) in double precision or with mpmath. They illustrate the statements; they are not proofs.

**Example 1 (linear phase: the first-derivative bound is sharp up to a factor 2).** For $f(x)=\delta x$ with $0<\delta\le\frac12$, the geometric sum gives $\bigl\lvert\sum_{n=1}^Ne(\delta n)\bigr\rvert=\lvert\sin(\pi N\delta)\rvert/\sin(\pi\delta)$, whose supremum over $N$ is $1/\sin(\pi\delta)$. Theorem 1 gives $\cot(\pi\delta/2)$. The ratio is $0.5125$ at $\delta=0.1$ and $0.5000$ at $\delta=0.001$. Landau constructed phases for which $\cot(\pi\delta/2)$ is attained [HPY2024, arXiv v1 p. 1]. With the slowly varying phases $f(x)=\delta x+cx^2$ of the script, for example $\delta=0.01$, $c=10^{-7}$ and $N=4\cdot10^4$, the largest partial sum is $31.82$ against the bound $63.66$.

**Example 2 (quadratic Weyl sums).** For $f(x)=\alpha x^2$, $f''=2\alpha$, so Theorem 2 applies with $\lambda=2\alpha$ and ratio $1$. With $\alpha=\sqrt2\cdot10^{-k}$:

| $\alpha$ | $N$ | $\bigl\lvert\sum_{n\le N}e(\alpha n^2)\bigr\rvert$ | $4N\lambda^{1/2}+7\lambda^{-1/2}$ |
|---|---|---|---|
| $1.414\cdot10^{-3}$ | $20\,000$ | $130.47$ | $4386.3$ |
| $1.414\cdot10^{-5}$ | $50\,000$ | $165.34$ | $2379.9$ |
| $1.414\cdot10^{-7}$ | $50\,000$ | $944.30$ | $13\,268.5$ |

The bound is between $14$ and $34$ times too large here. The constants of Theorem 2 are not optimized, and these sums are smaller than the worst case.

**Example 3 (the real kernel $\sum n^{it}$).** For $f(u)=\frac t{2\pi}\log u$ on $[N,2N]$, $\lvert f''\rvert$ lies between $\lambda=t/(8\pi N^2)$ and $4\lambda$. At $t=10^6$:

| $N$ | $\lambda$ | $\bigl\lvert\sum_{N<n\le2N}n^{it}\bigr\rvert$ | Theorem 2 with $\alpha=4$ |
|---|---|---|---|
| $400$ | $0.249$ | $17.91$ | $3205.6$ |
| $1000$ | $0.0398$ | $30.22$ | $3226.6$ |
| $4000$ | $0.00249$ | $75.12$ | $3331.9$ |
| $20\,000$ | $9.95\cdot10^{-5}$ | $60.38$ | $3893.4$ |

The second-derivative bound $\approx N(t/N^2)^{1/2}+(N^2/t)^{1/2}\approx t^{1/2}$ does not depend on $N$ to first order. On the blocks $N\le\sqrt{t/2\pi}\approx399$ it is no better than the trivial bound, which is why the third derivative is needed there.

**Example 4 (the A-process on ten terms).** Take $u_n=e(f(n))$ with $f(n)=\sqrt2\,n^2+n^3/7$, $N=10$ and $H=3$. Then $\lvert S\rvert^2=12.7088$, the exact right side of Lemma 3 before taking absolute values is $31.8830$ (a real number, as it must be), and the right side with absolute values is $62.9582$. The differenced sums are $\lvert S_1\rvert=3.0132$ over $9$ terms and $\lvert S_2\rvert=2.5830$ over $8$ terms. With $H=1$ the inequality is Cauchy–Schwarz, $\lvert S\rvert^2\le N\cdot N$, with equality for a constant phase.

**Example 5 (a cubic phase and the B-process).** Let $S_K=\sum_{\lvert m\rvert\le K}e(m^3/K^2)$. Here $f''(x)=6x/K^2$ changes sign at $0$, so Theorem 2 does not apply to the whole range, while $f'''=6/K^2$ is constant and Theorem 4 does. The values are $\lvert S_K\rvert=71.50$, $405.42$, $2409.13$ and $10\,582.2$ for $K=10^3,10^4,10^5,10^6$, against third-derivative bounds of order $K^{5/6}$ ($4172$ at $K=10^3$, $164\,147$ at $K=10^5$). The B-process of Theorem 5 predicts the shape. The degenerate stationary point $x=0$ contributes the Airy integral $\int_{\mathbb R}e(x^3/K^2)\,dx=2\Gamma(\frac43)\cos(\frac\pi6)(2\pi/K^2)^{-1/3}$, and the points $x=\pm K\sqrt{\nu/3}$ where $f'(x)=\nu\in\{1,2\}$ contribute $e(f(x)-\nu x\pm\frac18)/\sqrt{\lvert f''(x)\rvert}$. At $K=10^6$ the Airy term alone leaves an error of $2200.3$, and adding the four stationary terms reduces it to $289.7<0.35K^{1/2}$; at $K=10^5$ the errors are $603.3$ and $92.3$. (At $K=10^4$ the stationary terms do not yet improve the fit: $16.4$ against $29.9$.) The remaining error includes the endpoint terms at $f'(\pm K)=3$.

**Example 6 ($\zeta$ on the critical line).** With mpmath:

| $t$ | $\lvert\zeta(\frac12+it)\rvert$ | $\lvert\zeta\rvert/(t^{1/6}\log t)$ | $\lvert\zeta\rvert/t^{1/4}$ | Theorem 7 bound |
|---|---|---|---|---|
| $10^2$ | $2.6927$ | $0.2714$ | $0.8515$ | $170.9$ |
| $10^3$ | $0.9978$ | $0.0457$ | $0.1774$ | $282.2$ |
| $10^4$ | $0.3414$ | $0.0080$ | $0.0341$ | $476.3$ |
| $10^5$ | $5.8796$ | $0.0750$ | $0.3306$ | $806.2$ |
| $10^6$ | $2.8061$ | $0.0203$ | $0.0887$ | $1356.4$ |
| $10^7$ | $14.3526$ | $0.0607$ | $0.2552$ | $2260.9$ |
| $10^8$ | $3.6454$ | $0.0092$ | $0.0365$ | $3730.9$ |

On a grid of $2001$ points in $[1000,1050]$ the largest value is $9.0385$ at $t=1006.725$, where $\lvert\zeta\rvert/(t^{1/6}\log t)=0.413$ and $\lvert\zeta\rvert/t^{1/4}=1.605$; in $[10^5,10^5+50]$ it is $17.2604$, with ratios $0.220$ and $0.971$. Hiary reports a computation showing $\max_{t\ge3}\lvert\zeta(\frac12+it)\rvert/(t^{1/6}\log t)>0.507$, so no constant below $0.507$ is possible [Hiary2016, p. 2]; Hiary, Patel and Yang prove $\lvert\zeta(\frac12+it)\rvert\le0.618\,t^{1/6}\log t$ for $t\ge3$ [HPY2024, Theorem 1.1, arXiv v1 p. 2]. Our constant $41$ (Corollary 8) is far from theirs: we optimize nothing. The main sum itself is small at these heights: $\bigl\lvert\sum_{n\le x}n^{-1/2-it}\bigr\rvert=1.8709$ at $t=10^4$ and $2.1392$ at $t=10^6$.

## Definitions and inputs

- $e(x)=e^{2\pi ix}$ and $\lVert x\rVert=\min_{k\in\mathbb Z}\lvert x-k\rvert$.
- For $a<b$ and a real function $f$ on $[a,b]$, $S(f;a,b)=\sum_{a<n\le b}e(f(n))$, the sum over the integers in $(a,b]$. Replacing $f$ by $-f$ conjugates $S$, and replacing $f(x)$ by $f(x)+kx$ with $k\in\mathbb Z$ does not change $S$.
- $\zeta(\frac12+it)\ll g(t)$ means $\lvert\zeta(\frac12+it)\rvert\le Cg(t)$ for $t\ge t_0$. The Lindelöf function $\mu(\sigma)$ is defined on the [convexity page](04-phragmen-lindelof-convexity.md#setting-and-the-inputs-consumed).

**Inputs consumed.**

- **(I1) Van der Corput's inequality.** For complex $u_1,\ldots,u_M$ and an integer $1\le H\le M$, with $u_n=0$ for $n\notin[1,M]$,
$\bigl\lvert\sum_nu_n\bigr\rvert^2\le\frac{M+H-1}H\sum_{\lvert r\rvert<H}\bigl(1-\frac{\lvert r\rvert}H\bigr)\sum_nu_{n+r}\overline{u_n}$.
[Erdős–Turán page, Lemma 5](05-erdos-turan-discrepancy.md) [Expository].
- **(I2) Approximate functional equation.** For $0<\sigma<1$, $x\ge y\ge1$ and $2\pi xy=t$, $\bigl\lvert\zeta(s)-\sum_{n\le x}n^{-s}-\chi(s)\sum_{n\le y}n^{s-1}\bigr\rvert\le\bigl(6+\frac3{(1-\sigma)t}\bigr)x^{-\sigma}+66\,t^{1/2-\sigma}y^{\sigma-1}$. [Riemann–Siegel page, Theorem 1(a)](03-riemann-siegel-turing.md#theorem-1-hardylittlewood-with-constants) [Expository].
- **(I3) The factor $\chi$ on the critical line.** $\chi(\frac12+it)=e^{-2i\theta(t)}$ with $\theta(t)$ real, so $\lvert\chi(\frac12+it)\rvert=1$. [Riemann–Siegel page, Lemma 1(c)](03-riemann-siegel-turing.md#lemma-1-the-factor-chi) [Expository].

## Lemmas and theorems

### Theorem 1 (Kusmin–Landau)

**Theorem 1.** Let $a<b$ and let $f$ be real and $C^1$ on $[a,b]$ with $f'$ monotone. Suppose there are $k\in\mathbb Z$ and $0<\delta\le\frac12$ with $k+\delta\le f'(x)\le k+1-\delta$ for all $x\in[a,b]$. Then
$$
\lvert S(f;a,b)\rvert\le\cot\frac{\pi\delta}2<\frac2{\pi\delta}.
$$

*Proof.* Replacing $f(x)$ by $f(x)-kx$ we may take $k=0$. If $f'$ is nonincreasing, replace $f(x)$ by $x-f(x)$: the new derivative $1-f'$ is nondecreasing with values in $[\delta,1-\delta]$, and $S$ is replaced by its conjugate. So assume $f'$ is nondecreasing with $\delta\le f'\le1-\delta$.

Let the integers in $(a,b]$ be $m,m+1,\ldots,m+L$. If there are none, $S=0$; if $L=0$, $\lvert S\rvert=1\le\cot(\pi/4)\le\cot(\pi\delta/2)$. Let $L\ge1$. For $m\le n<m+L$ put $\theta_n=f(n+1)-f(n)=\int_n^{n+1}f'$. Then $\delta\le\theta_n\le1-\delta$, and $\theta_{n+1}-\theta_n=\int_n^{n+1}(f'(x+1)-f'(x))\,dx\ge0$, so $\theta_n$ is nondecreasing. Put $u_n=e(f(n))$. From $u_{n+1}=u_ne(\theta_n)$,
$$
u_n=c_n(u_{n+1}-u_n),\qquad c_n=\frac1{e(\theta_n)-1}=-\frac12-\frac i2\cot(\pi\theta_n),
$$
where the last identity follows from $e(\theta)-1=2ie(\theta/2)\sin(\pi\theta)$. Summation by parts gives
$$
S=\sum_{n=m}^{m+L-1}c_n(u_{n+1}-u_n)+u_{m+L}=-c_mu_m+\sum_{n=m+1}^{m+L-1}(c_{n-1}-c_n)u_n+(1+c_{m+L-1})u_{m+L}.
$$
Here $\lvert c_n\rvert=\lvert1+c_n\rvert=1/(2\sin\pi\theta_n)\le1/(2\sin\pi\delta)$, and $c_{n-1}-c_n=\frac i2(\cot\pi\theta_n-\cot\pi\theta_{n-1})$. Since $\cot\pi\theta_n$ is nonincreasing in $n$ with values in $[-\cot\pi\delta,\cot\pi\delta]$, the middle sum has total absolute value at most $\frac12\cdot2\cot\pi\delta$. Hence
$$
\lvert S\rvert\le\frac1{\sin\pi\delta}+\cot\pi\delta=\frac{1+\cos\pi\delta}{\sin\pi\delta}=\cot\frac{\pi\delta}2,
$$
and $\cot y<1/y$ for $0<y<\pi/2$. $\square$ [Expository]

This is Landau's form [Landau1928, p. 21] of Kusmin's inequality [Kusmin1927]; the history, and the warning that the constant $2/\pi$ cannot be replaced by $1/\pi$, are on p. 1 of [HPY2024]. The proof above follows the summation by parts in Elkies' notes [Elkies-kmv, p. 1].

### Theorem 2 (the second-derivative test)

**Theorem 2.** Let $a<b$ with $b-a\ge1$, let $f$ be real and $C^2$ on $[a,b]$, and let $\lambda>0$ and $\alpha\ge1$ satisfy $\lambda\le\lvert f''(x)\rvert\le\alpha\lambda$ on $[a,b]$. Then
$$
\lvert S(f;a,b)\rvert\le4\alpha(b-a)\lambda^{1/2}+7\lambda^{-1/2}.
$$

*Proof.* Since $f''$ is continuous and does not vanish, it has one sign; replacing $f$ by $-f$ we may assume $f''>0$, so $f'$ is increasing. Put $L=b-a$.

If $\lambda>\frac14$, the trivial bound gives $\lvert S\rvert\le L+1\le2L<4\alpha L\lambda^{1/2}$.

Let $\lambda\le\frac14$ and $\delta=\lambda^{1/2}\le\frac12$. For $k\in\mathbb Z$ let $I_k=\{x\in[a,b]:\lvert f'(x)-k\rvert<\delta\}$. Each $I_k$ is an interval, and since $f'$ increases with slope at least $\lambda$, its length is at most $2\delta/\lambda$; it contains at most $2\delta/\lambda+1$ integers. $I_k$ is nonempty only if $k\in(f'(a)-\delta,f'(b)+\delta)$, an open interval of length at most $\alpha\lambda L+1$, so the number $R$ of nonempty $I_k$ satisfies $R\le\alpha\lambda L+2$. The rest of $[a,b]$ consists of at most $R+1$ intervals, on each of which $f'$ is continuous, increasing and avoids every $(k-\delta,k+\delta)$, so $k+\delta\le f'\le k+1-\delta$ for one $k$. Theorem 1 bounds each of these sums by $2/(\pi\delta)$. Therefore
$$
\lvert S\rvert\le R\Bigl(\frac{2\delta}\lambda+1\Bigr)+\frac{2(R+1)}{\pi\delta}\le(\alpha\lambda L+2)(2\lambda^{-1/2}+1)+(\alpha\lambda L+3)\frac2\pi\lambda^{-1/2}.
$$
Expand and use $\lambda\le\frac12\lambda^{1/2}$ and $2\le\lambda^{-1/2}$ (both from $\lambda\le\frac14$): the right side is at most $\alpha L\lambda^{1/2}(2+\frac12+\frac2\pi)+\lambda^{-1/2}(4+1+\frac6\pi)\le4\alpha L\lambda^{1/2}+7\lambda^{-1/2}$. $\square$ [Expository]

Van der Corput's original statement assumes only the lower bound: if $\alpha_0-\frac12$ and $\beta_0-\frac12$ are integers and the difference quotients of $f'$ are at least $\rho$, $0<\rho\le1$, then $\bigl\lvert\sum_{\alpha_0<n<\beta_0}e(f(n))\bigr\rvert<4\,(\lvert f'(\beta_0)-f'(\alpha_0)\rvert+1)/\sqrt\rho$ [vdCorput1921, (5), p. 54; Satz 2, (29), p. 62]. With $\lvert f'(\beta_0)-f'(\alpha_0)\rvert\le\alpha\lambda L$ this is Theorem 2 with the constants $4$ and $4$. His proof goes through integrals and Poisson summation; the proof above, from Theorem 1, is the one in Elkies' notes [Elkies-vdc, p. 1], with the constants kept.

### Lemma 3 (Weyl–van der Corput differencing: the A-process)

**Lemma 3.** Let $a<b$, let $M\ge1$ be the number of integers in $(a,b]$, and let $1\le H\le M$ be an integer. For complex numbers $u_n$ indexed by the integers in $(a,b]$,
$$
\Bigl\lvert\sum_{a<n\le b}u_n\Bigr\rvert^2\le\frac{M+H-1}H\Bigl(\sum_{a<n\le b}\lvert u_n\rvert^2+2\sum_{r=1}^{H-1}\Bigl(1-\frac rH\Bigr)\Bigl\lvert\sum_{a<n\le b-r}u_{n+r}\overline{u_n}\Bigr\rvert\Bigr).
$$
In particular, for $u_n=e(f(n))$,
$$
\lvert S(f;a,b)\rvert^2\le\frac{M+H-1}H\Bigl(M+2\sum_{r=1}^{H-1}\lvert S(f_r;a,b-r)\rvert\Bigr),\qquad f_r(x)=f(x+r)-f(x).
$$

*Proof.* Renumber the integers of $(a,b]$ as $1,\ldots,M$ and apply (I1). In its right side the term $r=0$ is $\sum\lvert u_n\rvert^2$. For $r\ge1$ the substitution $n\mapsto n+r$ shows that $\sum_nu_{n-r}\overline{u_n}=\overline{\sum_nu_{n+r}\overline{u_n}}$, so the terms $r$ and $-r$ add up to twice a real part, which is at most twice the absolute value. The pairs $(n,n+r)$ with both entries in $(a,b]$ are those with $a<n\le b-r$. For $u_n=e(f(n))$ we have $\lvert u_n\rvert^2=1$, $u_{n+r}\overline{u_n}=e(f_r(n))$, and $1-r/H\le1$. $\square$ [Expository]

The point is that $f_r''(x)=f''(x+r)-f''(x)=rf'''(\xi)$ for some $\xi$: differencing lowers by one the order of the derivative that controls the sum. Weyl introduced the squaring for polynomial phases [Weyl1916]; van der Corput's version with general $H$ is (I1). Tao states it as Proposition 7 of [Tao2015].

### Theorem 4 (the third-derivative test)

**Theorem 4.** Let $a<b$ with $N=b-a\ge1$, let $f$ be real and $C^3$ on $[a,b]$, and let $\lambda>0$ and $\alpha\ge1$ satisfy $\lambda\le\lvert f'''(x)\rvert\le\alpha\lambda$ on $[a,b]$. Then
$$
\lvert S(f;a,b)\rvert\le4.4\,\alpha^{1/2}N\lambda^{1/6}+9N^{1/2}\lambda^{-1/6}.
$$

*Proof.* Let $M$ be the number of integers in $(a,b]$, so $\lfloor N\rfloor\le M\le N+1\le2N$.

If $\lambda>1$, then $\lvert S\rvert\le M\le2N<2N\lambda^{1/6}$. If $\lambda^{-1/3}>N$, then $N^{1/2}<\lambda^{-1/6}$ and $\lvert S\rvert\le2N<2N^{1/2}\lambda^{-1/6}$. Assume now $\lambda\le1$ and $\lambda^{-1/3}\le N$, and put $H=\lfloor\lambda^{-1/3}\rfloor$. Then $1\le H\le\lfloor N\rfloor\le M$ and $\frac12\lambda^{-1/3}<H\le\lambda^{-1/3}$.

For $1\le r\le H-1$ the function $f_r(x)=f(x+r)-f(x)$ on $[a,b-r]$ has $f_r''(x)=rf'''(\xi)$ with $\xi\in(x,x+r)$, so $r\lambda\le\lvert f_r''\rvert\le\alpha r\lambda$, and $b-r-a=N-r\ge1$ because $r\le H-1\le N-1$. Theorem 2 gives $\lvert S(f_r;a,b-r)\rvert\le4\alpha N(r\lambda)^{1/2}+7(r\lambda)^{-1/2}$. Summing with $\sum_{r<H}r^{1/2}\le\frac23H^{3/2}$ and $\sum_{1\le r<H}r^{-1/2}\le2H^{1/2}$,
$$
\sum_{r=1}^{H-1}\lvert S(f_r;a,b-r)\rvert\le\tfrac83\alpha N\lambda^{1/2}H^{3/2}+14\lambda^{-1/2}H^{1/2}.
$$
Lemma 3 with $M\le2N$ and $M+H-1\le2N$ gives
$$
\lvert S\rvert^2\le\frac{2N}H\Bigl(2N+\tfrac{16}3\alpha N\lambda^{1/2}H^{3/2}+28\lambda^{-1/2}H^{1/2}\Bigr)=\frac{4N^2}H+\tfrac{32}3\alpha N^2\lambda^{1/2}H^{1/2}+56N\lambda^{-1/2}H^{-1/2}.
$$
With $H^{-1}<2\lambda^{1/3}$, $H^{1/2}\le\lambda^{-1/6}$ and $H^{-1/2}<\sqrt2\lambda^{1/6}$ this is at most $(8+\frac{32}3\alpha)N^2\lambda^{1/3}+56\sqrt2\,N\lambda^{-1/3}\le18.67\,\alpha N^2\lambda^{1/3}+79.2\,N\lambda^{-1/3}$. Taking square roots, $\lvert S\rvert\le4.33\,\alpha^{1/2}N\lambda^{1/6}+8.9\,N^{1/2}\lambda^{-1/6}$. $\square$ [Expository]

The choice $H\approx\lambda^{-1/3}$ balances the diagonal term $N^2/H$ against the differenced terms. Elkies states the same bound with unspecified constants [Elkies-vdc, III, p. 1]; the general $k$-th derivative test, with exponent $1/(2^k-2)$, follows by induction from Lemma 3 [Elkies-vdc, p. 1] [Tao2015, Theorem 2(i)].

### Theorem 5 (the B-process: van der Corput's transformation) [Paper]

**Theorem 5** [vdCorput1922, Satz 1, p. 43]. Let $a<b$ and let $f$ be real and three times differentiable on $[a,b]$, with $f''$ either always positive or always negative. Put $\alpha_0=\min(f'(a),f'(b))$ and $\beta_0=\max(f'(a),f'(b))$, and for each integer $\nu\in[\alpha_0,\beta_0]$ let $x_\nu\in[a,b]$ be the point with $f'(x_\nu)=\nu$. Suppose that $\delta f_2\le\lvert f''\rvert\le f_2$ and $\lvert f'''\rvert\le f_3$ on $[a,b]$, with $\delta>0$ fixed. Then
$$
\sum_{a\le n\le b}e(f(n))=e\bigl(\pm\tfrac18\bigr)\sum_{\alpha_0\le\nu\le\beta_0}\frac{e\bigl(f(x_\nu)-\nu x_\nu\bigr)}{\sqrt{\lvert f''(x_\nu)\rvert}}+O_\delta\Bigl(f_2^{-1/2}+\log\bigl(2+(b-a)f_2\bigr)+(b-a)(f_2f_3)^{1/5}\Bigr),
$$
with the sign of $f''$.

The proof (not given here) applies Poisson summation to the sum, which turns it into $\sum_\nu\int_a^be(f(x)-\nu x)\,dx$, and evaluates each integral by stationary phase at $x_\nu$; integrals without a stationary point are bounded by the first-derivative estimate for integrals, the integral analogue of Theorem 1 [RS page, Lemma 5](03-riemann-siegel-turing.md#lemma-5-oscillatory-integrals). The new sum has about $(b-a)f_2$ terms, each of size $f_2^{-1/2}$, and a new phase $g(\nu)=f(x_\nu)-\nu x_\nu$ with $g'(\nu)=-x_\nu$ and $g''(\nu)=-1/f''(x_\nu)$. So the B-process exchanges a long sum with small $f''$ for a short sum with large $g''$. The power $1/5$ in the error is read from the printed statement and confirmed by the fifth roots in the proof on p. 47. Example 5 shows the main terms numerically. Later versions with sharper error terms are in Graham and Kolesnik's book [GrahamKolesnik1991, Ch. 3, pp. 21–37]; we did not check their lemma numbers.

### Lemma 6 (partial summation)

**Lemma 6.** If $w_1\ge w_2\ge\cdots\ge w_m\ge0$ and $a_1,\ldots,a_m\in\mathbb C$ with partial sums $A_j=a_1+\cdots+a_j$, then $\bigl\lvert\sum_{n=1}^mw_na_n\bigr\rvert\le w_1\max_{j\le m}\lvert A_j\rvert$.

*Proof.* With $w_{m+1}=0$, $\sum_nw_na_n=\sum_{j=1}^mA_j(w_j-w_{j+1})$, and the weights $w_j-w_{j+1}\ge0$ add up to $w_1$. $\square$ [Expository]

### Theorem 7 (the Weyl bound with explicit constants)

**Theorem 7.** For $t\ge2\pi$,
$$
\bigl\lvert\zeta(\tfrac12+it)\bigr\rvert\le9\,t^{1/6}\log t+4\,t^{1/6}+73.
$$

*Proof.* Let $s=\frac12+it$ and $x=\sqrt{t/2\pi}\ge1$. By (I2) with $\sigma=\frac12$ and $x=y$, the error is at most $(6+\frac6t)x^{-1/2}+66x^{-1/2}\le73$. Since $n^{s-1}=n^{-1/2+it}=\overline{n^{-s}}$ and $\lvert\chi(s)\rvert=1$ by (I3),
$$
\lvert\zeta(s)\rvert\le2\lvert U\rvert+73,\qquad U=\sum_{n\le x}n^{-1/2-it}.
$$
*Blocks.* Let $J\ge0$ be the least integer with $x2^{-J}\le t^{1/3}$. The terms with $n\le x2^{-J}$ contribute at most $\sum_{n\le t^{1/3}}n^{-1/2}\le2t^{1/6}$. The other terms fall into the blocks $B_j=(N_j,2N_j]$ with $N_j=x2^{-j}$, $1\le j\le J$. If $J\ge1$, minimality gives $x2^{1-J}>t^{1/3}$, so
$$
J<1+\frac{\log(xt^{-1/3})}{\log2}=1+\frac{\frac16\log t-\frac12\log2\pi}{\log2}<0.2405\log t,
$$
because $\frac1{6\log2}<0.24045$ and $1-\frac{\log2\pi}{2\log2}<-0.32$. Also $N_j\ge x2^{-J}>\frac12t^{1/3}\ge\frac12(2\pi)^{1/3}>0.92$.

*One block.* Fix $N=N_j$ and put $f(u)=-\frac t{2\pi}\log u$, so that $e(f(n))=n^{-it}$ and $f'''(u)=-\frac t\pi u^{-3}$. On $[N,2N]$, $\lambda\le\lvert f'''\rvert\le8\lambda$ with $\lambda=t/(8\pi N^3)$. For $N<u\le2N$ let $P(u)=\sum_{N<n\le u}n^{-it}$. If $u-N<1$, then $\lvert P(u)\rvert\le1$. Otherwise Theorem 4 on $[N,u]$, whose length is at most $N$, gives
$$
\lvert P(u)\rvert\le4.4\sqrt8\,N\lambda^{1/6}+9N^{1/2}\lambda^{-1/6}.
$$
Here $N\lambda^{1/6}=N^{1/2}(t/8\pi)^{1/6}$, and, using $N\le x$, $N^{1/2}\lambda^{-1/6}=N(8\pi/t)^{1/6}\le N^{1/2}x^{1/2}(8\pi/t)^{1/6}=N^{1/2}(8\pi)^{1/6}(2\pi)^{-1/4}t^{1/12}$. Since $t^{1/12}\le t^{1/6}$,
$$
\lvert P(u)\rvert\le N^{1/2}t^{1/6}\bigl(4.4\sqrt8\,(8\pi)^{-1/6}+9(8\pi)^{1/6}(2\pi)^{-1/4}\bigr)\le17.1\,N^{1/2}t^{1/6},
$$
and this also covers the case $\lvert P(u)\rvert\le1$, because $N^{1/2}t^{1/6}>0.95\cdot1.35>1$. The weights $n^{-1/2}$ decrease on the block and the first one is below $N^{-1/2}$, so Lemma 6 gives $\bigl\lvert\sum_{n\in B_j}n^{-1/2-it}\bigr\rvert\le17.1\,t^{1/6}$.

*Total.* $\lvert U\rvert\le2t^{1/6}+17.1\cdot0.2405\,t^{1/6}\log t\le t^{1/6}(4.12\log t+2)$, and $\lvert\zeta(s)\rvert\le8.24\,t^{1/6}\log t+4t^{1/6}+73$. $\square$ [Expository]

**Corollary 8.** For $t\ge2\pi$, $\lvert\zeta(\frac12+it)\rvert\le41\,t^{1/6}\log t$. Consequently $\mu(\frac12)\le\frac16$.

*Proof.* The ratio $(4t^{1/6}+73)/(t^{1/6}\log t)$ decreases in $t$, and at $t=2\pi$ the bound of Theorem 7 is $100.9<41(2\pi)^{1/6}\log2\pi=102.4$. $\square$ [Expository]

The structure is the one in Elkies' notes [Elkies-vdc, Theorem, p. 1], which use the one-sided sum $\sum_{n\le t/\pi}$ and both the second- and third-derivative tests; with the symmetric approximate functional equation the third-derivative test suffices on every block.

## Anti-controls: when $f''$ changes sign

Theorem 2 needs $f''$ of one sign. The proof uses it twice: $f'$ is monotone, so it crosses each integer at most once, and Theorem 1 applies between crossings. Without the sign condition the conclusion fails, even with $\lvert f''\rvert=\lambda$ almost everywhere.

**Anti-control 1 (a zigzag derivative).** Let $\lambda=10^{-4}$ and $p=20$. Let $f'$ be the $p$-periodic continuous function with $f'(x)=\lambda(x-p/4)$ on $[0,p/2]$ and $f'(x)=\lambda(3p/4-x)$ on $[p/2,p]$, and let $f(x)=\int_0^xf'$. Then $f\in C^1$, $f''=\pm\lambda$ away from the points $p\mathbb Z/2$, $f'$ has mean $0$ over a period and $f$ is $p$-periodic. The phase stays in $\lvert f\rvert\le\lambda p^2/16$, so $e(f(n))\approx1$ for every $n$. The script gives $\bigl\lvert\sum_{n\le10^6}e(f(n))\bigr\rvert=999\,983.6$, while the formula of Theorem 2 with this $\lambda$ and $\alpha=1$ would give $4\cdot10^6\lambda^{1/2}+7\lambda^{-1/2}=40\,700$: it is wrong by a factor $24.6$. The derivative $f'$ stays within $\lambda p/4=5\cdot10^{-4}$ of the integer $0$ for the whole range; Theorem 1 never applies, and the excised intervals $I_0$ of the proof cover everything.

**Anti-control 2 (smooth).** The same happens for $f(x)=A\cos(2\pi x/p)$ with $A=\lambda(p/2\pi)^2$, for which $\max\lvert f''\rvert=\lambda$: the sum over $n\le10^6$ has modulus $999\,989.9$. Here $\lvert f''\rvert$ is not bounded below, and no choice of $\lambda$ in Theorem 2 is admissible.

**What survives.** If $f''$ changes sign only at finitely many points, Theorem 2 applies on each interval of constant sign, at the cost of one $\lambda^{-1/2}$ term per piece; near a zero of $f''$ the correct tool is a higher derivative. In Example 5 the cubic phase has $f''(0)=0$, the third-derivative test of Theorem 4 holds, and the degenerate stationary point produces the Airy term of size $K^{2/3}$, larger than the $K^{1/2}$ that a second-derivative bound with $\lambda\approx\lvert f''\rvert$ on most of the range would suggest.

## Remarks

**Convexity, Weyl and Lindelöf.** On the critical line the three exponents are: $\frac14$ from convexity ([Theorem 7 of the convexity page](04-phragmen-lindelof-convexity.md#theorem-7-the-convexity-bound) and the [remark there](04-phragmen-lindelof-convexity.md#why-the-exponent-14-is-called-the-convexity-exponent)); $\frac16$ from Corollary 8; and $0$, the Lindelöf hypothesis. Both bounds use the functional equation: convexity through interpolation, the Weyl bound through the approximate functional equation, which reduces the problem to sums of length $t^{1/2}$ and is where the gain from $\frac14$ starts. By Lindelöf's convexity ([Corollary 2 of the convexity page](04-phragmen-lindelof-convexity.md#corollary-2-log-convexity-on-vertical-lines-and-convexity-of-μf)), $\mu(\frac12)\le\frac16$ improves the whole chord: $\mu(\sigma)\le\frac13(1-\sigma)$ for $\frac12\le\sigma\le1$ and $\mu(\sigma)\le\frac12-\frac23\sigma$ for $0\le\sigma\le\frac12$ [Expository]. The [Ingham companion](04-ingham-zero-density.md) quotes Ingham's 1937 theorem with the hypothesis $\zeta(\frac12+it)=O(t^c)$; Corollary 8 supplies $c=\frac16$ up to the logarithm.

**Exponent pairs [Community].** Fix $N$ and a size parameter $F\ge N$. Roughly, a pair $(k,l)$ with $0\le k\le\frac12\le l\le1$ is an *exponent pair* if $\sum_{N<n\le N'\le2N}e(f(n))\ll(F/N)^kN^l$ for every $f$ whose derivatives behave like those of $F\log x$ (or $Fx^{-s}$) on $[N,2N]$, uniformly in the class. The trivial bound gives $(0,1)$. The A-process (Lemma 3 followed by the bound for the differenced sums) maps $(k,l)$ to $\bigl(\frac k{2k+2},\frac{k+l+1}{2k+2}\bigr)$, and the B-process (Theorem 5) maps $(k,l)$ to $(l-\frac12,k+\frac12)$. Then $B(0,1)=(\frac12,\frac12)$ is the second-derivative test, and $AB(0,1)=(\frac16,\frac23)$ is Theorem 4: with $\lambda\approx F/N^3$, $N\lambda^{1/6}=(F/N)^{1/6}N^{2/3}$. An exponent pair $(k,l)$ gives $\zeta(\frac12+it)\ll t^{(k+l-1/2)/2}\log t$; for $(\frac16,\frac23)$ this is $\frac16$ again. These maps and the corollary for $\zeta$ are stated in the [Wikipedia article on van der Corput's method](https://en.wikipedia.org/wiki/Van_der_Corput%27s_method#Exponent_pairs) (accessed 2026-12-06); the theory goes back to Phillips [Phillips1933] and is developed in [GrahamKolesnik1991, Ch. 3, pp. 21–37]. We did not check the precise class of phases or the theorem numbers in either source, so the definition above is informal. The *exponent pair conjecture*, that $(\varepsilon,\frac12+\varepsilon)$ is an exponent pair for every $\varepsilon>0$, implies the Lindelöf hypothesis.

**Later exponents [Paper].** Walfisz obtained $\zeta(\frac12+it)=O(t^{163/988})$ by van der Corput's method [Titchmarsh1930, Theorem 16, p. 26]. Huxley's exponents $89/570$ and $32/205$ are quoted by Bourgain [Bourgain2017, arXiv v2, p. 2] and by Hiary [Hiary2016, p. 1]. Bourgain proved
$$
\zeta(\tfrac12+it)\ll_\varepsilon\lvert t\rvert^{13/84+\varepsilon},\qquad\tfrac{13}{84}=0.15476\ldots,
$$
by decoupling [Bourgain2017, Theorem 5, arXiv v2 p. 2], and showed that $(\frac{13}{84}+\varepsilon,\frac{55}{84}+\varepsilon)$ is an exponent pair [Bourgain2017, Theorem 6, arXiv v2 p. 20]. These statements are recorded, not used.

**History [Paper].** Weyl introduced differencing for sums with polynomial phases [Weyl1916] and applied his estimates to $\zeta(1+it)$ [Weyl1921]. Titchmarsh's 1930 tract derives $\zeta(\frac12+it)=O(t^{1/6}\log^{3/2}t)$ by Weyl's method [Titchmarsh1930, Theorem 15(2), p. 25], crediting the underlying inequalities to Weyl, Littlewood and Landau [Titchmarsh1930, footnote, p. 20; Landau1924]. Hiary attributes $t^{1/6}\log^{3/2}t$ to the Weyl–Hardy–Littlewood method and the removal of $\sqrt{\log t}$ to van der Corput's method [Hiary2016, p. 1; vdCorput1929]. Van der Corput's first and second papers on the method contain the second-derivative estimate [vdCorput1921] and the transformation of Theorem 5 [vdCorput1922]. Kusmin's inequality is [Kusmin1927], and the form $\cot(\pi\delta/2)$ is Landau's [Landau1928].

**Explicit constants.** Hiary proved $\lvert\zeta(\frac12+it)\rvert\le0.63\,t^{1/6}\log t$ for $t\ge3$ [Hiary2016, Theorem 1.1, p. 2]. Hiary, Patel and Yang found that this proof used a Kusmin–Landau lemma with the constant $1/\pi$ in place of $2/\pi$; the corrected argument gives $0.77$, and their own method gives $0.618$; they note that any proof using the Riemann–Siegel–Lehman bound cannot go below $0.541$ [HPY2024, arXiv v1 pp. 1–2]. Our Theorem 1 has the correct $2/\pi$. Our constant $41$ is far larger because each step is estimated crudely; Example 6 shows how much room there is.

## Relation to Chapter 4 and to the archive

**Chapter 4 does not consume subconvexity.** The polynomial-growth suppliers read in [§4.10.9](04-auxiliary-prime-pairs-and-host-fields.md#4109-uniform-polynomial-growth-in-the-half-plane-lfunction_polynomial_growth-and-exlf_growth) feed disc lemmas centred just right of $\operatorname{Re}s=1$, which use only $\log B$ of a growth bound $B$ on $\operatorname{Re}s\ge\frac12$; §4.10.9.1 states that none of the consumers needs subconvexity or the functional equation. The growth bound the archive actually proves for $\zeta$ is `ZetaGrowth` (`Formalism/ZeroFreeRegion/SmallHeightLogDeriv.lean:29`), proved as `growthBound` (`Formalism/ZeroFreeRegion/ZetaLogDerivativeBounds/ZetaGrowth.lean:78`): for $\operatorname{Re}s>0$, $s\ne1$,
$$
\lvert\zeta(s)\rvert\le1+\frac1{\lvert s-1\rvert}+\lvert s\rvert\Bigl(1+\frac1{\operatorname{Re}s}\Bigr),
$$
which on $\sigma=\frac12$ is of order $\lvert t\rvert^1$, weaker even than convexity [Lean, read: statement]. Exponents $1$, $\frac14$ and $\frac16$ all give the same $O(\log(M(\lvert t\rvert+2)))$ budget after the logarithm, so the main line has no use for Theorem 7.

**No archive counterpart.** In the pinned archive, a search of all `.lean` files for van der Corput, Kusmin/Kuzmin, subconvexity, exponent pairs, the Lindelöf hypothesis, and second- or third-derivative tests finds nothing; the only `Lindelof` matches are the topological notion (`countable_of_Lindelof_of_discrete`, `isLindelof_univ`). The pinned Mathlib has no such statement either. The nearest object is the continuous differencing lemma `Weyl.weyl_differencing` (`Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSeminormDiffSLe.lean:240`), which squares an integral of a Schwartz function against a quadratic phase; its consumer is a Hua-type orbital-integral bound (`ArchimedeanOrbitalIntegralHuaBound.lean:284`). That is the integral analogue of Lemma 3, recorded already on the [Erdős–Turán page](05-erdos-turan-discrepancy.md). The exponential sums of the [Pólya–Vinogradov](04-polya-vinogradov.md) and [Kloosterman](05-kloosterman-sums-and-the-weil-bound.md) companions are complete or incomplete sums over residues modulo $q$, controlled by orthogonality and by the Weil bound; the sums here have smooth real phases. They are different objects.

## Sources and reading boundary

| Statement on this page | Source | Status |
|---|---|---|
| Theorem 1 | proof here; statement [Landau1928, p. 21] via [HPY2024, p. 1]; [Elkies-kmv, p. 1] | [Expository] |
| Theorem 2 | proof here from Theorem 1 as in [Elkies-vdc, p. 1]; original form [vdCorput1921, pp. 54, 62] | [Expository]; original [Paper] |
| Lemma 3 | (I1) = Erdős–Turán page Lemma 5 | [Expository] |
| Theorem 4 | proof here; statement [Elkies-vdc, III, p. 1] | [Expository] |
| Theorem 5 | [vdCorput1922, Satz 1, p. 43]; proof not given | [Paper] |
| Lemma 6, Theorem 7, Corollary 8 | (I2), (I3), Theorems 1–4; route of [Elkies-vdc, p. 1] | [Expository], given (I1)–(I3) |
| Examples 1–6, anti-controls | `verify.py` (45 assertions) | [Checked] |
| Exponent pairs | Wikipedia; [Phillips1933]; [GrahamKolesnik1991, Ch. 3] | [Community]; [Paper] chapter level |
| Later exponents, history, explicit constants | [Bourgain2017]; [Titchmarsh1930]; [Hiary2016]; [HPY2024]; [Weyl1916]; [Weyl1921]; [Landau1924]; [vdCorput1929] | [Paper] |
| `ZetaGrowth`, `growthBound`, `Weyl.weyl_differencing` | archive A2 | [Lean], statements read |

Bibliographic details, verified pages, hashes and the archive search log are in the [source register](../sources/SOURCES.md#ch04-van-der-corput-weyl-sources).

**Reading boundary.** The proofs of Theorems 1, 2 and 4, Lemmas 3 and 6, Theorem 7 and Corollary 8 are complete given (I1)–(I3), which carry the statuses of the pages cited. Theorem 5 and the exponent-pair maps are quoted, not proved. We read the archive statements named above, not their proofs.
