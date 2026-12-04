# Vitali’s convergence theorem for holomorphic sequences

## Motivation

Montel’s theorem gives a locally uniform limit along a subsequence. For the alternating and character Abel sums in this chapter, the approximation index is the original cutoff. A limit along selected cutoffs would leave the other partial sums untreated. Vitali’s theorem gives convergence of the whole sequence when there is a common bound on each compact subset of the domain and the function values converge on a set with an interior accumulation point. Even a sequence of distinct test points tending to a single point inside the domain suffices. [Montel and Hurwitz](SCALAR_HOLOMORPHIC_MONTEL_NORMAL_FAMILIES_TEXTBOOK_EN.md) · [The alternating Abel sum](04-auxiliary-prime-pairs-and-host-fields.md#p13-eta-tail)

## Two worked examples [Expository]

### Euler polynomials on the plane

For integers $n\ge1$ let $F_n(z)=(1+z/n)^n$. On $|z|\le R$ we have $|F_n(z)|\le(1+R/n)^n\le e^R$. On $E=\{1/j:j\ge1\}$, the real inequalities
$$
\frac{x}{1+x/n}\le n\log(1+x/n)\le x\qquad(x\ge0)
$$
follow by integrating the bounds for $1/(1+t)$ over $0\le t\le x/n$. Thus the limiting values on $E$ are $e^x$, and $E$ accumulates at $0\in\mathbb C$. Vitali identifies the holomorphic limit as $e^z$ and gives convergence of the original sequence at every fixed derivative order.

The binomial coefficients also give a direct error calculation. Define
$$
P_{n,\ell}=
\begin{cases}
\displaystyle\prod_{j=0}^{\ell-1}(1-j/n),&0\le\ell\le n,\\
0,&\ell>n,
\end{cases}
$$
where the empty product is $1$. The binomial theorem gives coefficient $P_{n,\ell}/\ell!$ at $z^\ell$. Hence the coefficient at $z^k$ of $F_n^{(m)}$ is $P_{n,k+m}/k!$. For $\ell\le n$, subtract the product from $1$ one factor at a time. Each loss is at most $j/n$, so
$$
0\le 1-P_{n,\ell}\le\frac{\ell(\ell-1)}{2n}.
$$
For $\ell>n$ the same bound holds because its right side is at least $(n+1)/2\ge1$. Summing the absolute coefficient differences on the disk gives
$$
\begin{aligned}
\sup_{|z|\le R}|F_n^{(m)}(z)-e^z|
&\le \frac1{2n}\sum_{k\ge0}\frac{(k+m)(k+m-1)R^k}{k!}\\
&=\frac{e^R}{2n}\bigl(R^2+2mR+m(m-1)\bigr).
\end{aligned}
$$
The last line uses the expansions with factors $k(k-1)$, $k$ and $1$ in the exponential series. Every compact set is contained in such a disk. At $z=0$, the order-zero and order-one errors vanish, and the order-two error equals $1/n$ for every $n\ge1$, including the case $n=1$ when the second derivative vanishes.

### A truncated Laplace integral on the right half-plane

Let $U=\{s:\Re s>0\}$ and
$$
H_n(s)=\int_0^n (1-t/n)e^{-st}\,dt\qquad(n\ge1).
$$
Integration by parts gives
$$
H_n(s)=\frac1s-\frac{1-e^{-ns}}{n s^2}.
$$
This expression is holomorphic on $U$. On a nonempty compact $K\subset U$, let $\sigma=\min_{s\in K}\Re s>0$. The integral gives $|H_n(s)|\le\int_0^\infty e^{-\sigma t}\,dt=1/\sigma$ on $K$, independently of $n$. At $x=1+1/j$ for $j\ge1$, the closed formula gives $H_n(x)\to1/x$. These test points accumulate at $1\in U$. Vitali gives $1/s$ as the holomorphic limit on $U$ and gives locally uniform convergence at every fixed derivative order.

The closed formula bounds the order-zero error by $(1+e^{-n\sigma})/(n\sigma^2)$. To calculate the derivatives, expand the exponential about any fixed $s$ on the finite $t$-interval. The expansion in the increment $h$ converges uniformly absolutely for $|h|\le1$ and $0\le t\le n$ by the term bounds $e^{n|s|}n^k/k!$. Integrating the coefficients gives
$$
H_n^{(m)}(s)=(-1)^m\int_0^n(1-t/n)t^m e^{-st}\,dt.
$$
Integration by parts on $[0,\infty)$ gives $\int_0^\infty t^m e^{-st}\,dt=m!/s^{m+1}$, starting from $1/s$ and using decay at infinity. Subtract the two integrals and use $1\le t/n$ in the tail $t\ge n$ to obtain
$$
\begin{aligned}
\left|H_n^{(m)}(s)-\frac{(-1)^m m!}{s^{m+1}}\right|
&\le \frac1n\int_0^n t^{m+1}e^{-\sigma t}\,dt+
\int_n^\infty t^m e^{-\sigma t}\,dt\\
&\le\frac{(m+1)!}{n\sigma^{m+2}}\qquad(s\in K).
\end{aligned}
$$
For example, $H_n(2)=1/2-(1-e^{-2n})/(4n)$. Differentiating the closed expression gives
$$
H_n'(2)=-\frac14-\frac{e^{-2n}}4+\frac{1-e^{-2n}}{4n}.
$$
The integral estimates hold at each real $s\ge2$ with $\sigma=2$, so $n>1/(4\varepsilon)$ makes the errors at orders zero and one less than $\varepsilon$ throughout that half-line.

## Definitions

A domain $U$ is a nonempty connected open subset of $\mathbb C$. For compact $K\subset U$ write $\|h\|_K=\sup_{z\in K}|h(z)|$, with value zero on the empty set. Write $\mathbb D=\{z:|z|<1\}$ and $B(a,r)=\{z:|z-a|<r\}$. A sequence $(f_n)$ is **locally bounded** if for each such $K$ there is a finite $M_K$ with $\|f_n\|_K\le M_K$ for all $n$. **Locally uniform convergence** means $\|f_n-f\|_K\to0$ on every compact $K\subset U$. A point $a\in U$ is an **accumulation point** of $E\subset U$ if every punctured disk about $a$ meets $E$. The point $a$ may lie outside $E$. [Definitions and compact-set formulation](../sources/SOURCES.md#ch04-vitali-sources)

## A uniqueness lemma [Expository]

Suppose $f_n$ converges pointwise on $E$ to $g:E\to\mathbb C$ and $E$ has an accumulation point in $U$. Every holomorphic locally uniform subsequential limit of $(f_n)$ restricts to $g$ on $E$, and any two holomorphic extensions of $g$ to $U$ are equal.

*Proof.* If $f_{n_j}\to h$ locally uniformly, convergence on the singleton $\{z\}$ gives $f_{n_j}(z)\to h(z)$ for $z\in E$. These same values tend to $g(z)$ because the original sequence converges there and $n_j\to\infty$. Uniqueness of scalar limits gives $h(z)=g(z)$. If two holomorphic functions extend $g$, their agreement set contains $E$. The interior-accumulation form of the identity theorem on the connected domain gives equality on $U$. $\square$ [Chapter 4, analytic identity](04-auxiliary-prime-pairs-and-host-fields.md#p13-analytic-identity)

## Vitali–Porter theorem [Paper]

Let $(f_n)$ be a locally bounded sequence of scalar holomorphic functions on a domain $U$. Suppose the finite limit $g(z)=\lim_{n\to\infty}f_n(z)$ exists for every $z\in E\subset U$, where $E$ has an accumulation point in $U$. There is a unique holomorphic extension $f$ of $g$ to $U$. For every fixed integer $m\ge0$ and compact $K\subset U$,
$$
\lim_{n\to\infty}\|f_n^{(m)}-f^{(m)}\|_K=0,
$$
Order zero denotes the functions themselves. The order-zero theorem is classical [Paper]. The fixed-order conclusion is obtained here by the Cauchy estimate [Expository]. [Vitali source and derivative inputs](../sources/SOURCES.md#ch04-vitali-sources)

*Proof. [Expository]*

1. **Existence of a subsequential limit.** By the scalar Montel theorem, there are strictly increasing indices $n_j$ and a holomorphic $f$ on $U$ such that $f_{n_j}\to f$ locally uniformly. The same Montel theorem applies to any subsequence because it inherits every $M_K$. [Scalar Montel theorem](SCALAR_HOLOMORPHIC_MONTEL_NORMAL_FAMILIES_TEXTBOOK_EN.md#montels-theorem-and-the-common-subsequence)

2. **Identification using $E$.** The uniqueness lemma makes $f$ the unique holomorphic extension of $g$. Every locally uniform limit obtained from any subsequence equals this same $f$.

3. **Convergence of the whole sequence.** If convergence to $f$ fails on some compact $K\subset U$, there is $\varepsilon>0$ such that arbitrarily large indices $n$ satisfy $\|f_n-f\|_K\ge\varepsilon$. Choose these indices in strictly increasing order $b_j$. By Step 1 there is a further subsequence $f_{b_{j_\ell}}$ converging locally uniformly to a holomorphic function. By Step 2 that function is $f$. Its errors on $K$ are eventually less than $\varepsilon$, contradicting the defining inequality at every $b_{j_\ell}$. Thus the original sequence converges on every compact set.

4. **Transport to the derivatives.** Fix $m\ge1$ and a nonempty compact $K\subset U$. Use the compact thickening from the Montel companion to choose $r>0$ such that $K_r=\{w:\operatorname{dist}(w,K)\le r\}$ is compact and contained in $U$. For each $z\in K$ the closed radius-$r$ disk about $z$ lies in $K_r$. Apply the order-$m$ Cauchy estimate to $f_n-f$ on these disks to obtain
   $$
   \|f_n^{(m)}-f^{(m)}\|_K\le m!r^{-m}\|f_n-f\|_{K_r}.
   $$
   For a tolerance $\varepsilon>0$, use Step 3 on $K_r$ with tolerance $\varepsilon r^m/m!$. The resulting cutoff applies to every later index of the original sequence. It may depend on $m$, $K$ and $\varepsilon$. For finitely many orders take the largest of their cutoffs. The empty compact case is immediate. $\square$ [Cauchy and locally uniform differentiation](../sources/SOURCES.md#ch04-vitali-sources)

## Remarks on the hypotheses and the error

- **Finitely many test points.** For any finite nonempty $E\subset\mathbb D$, take $p(z)=\prod_{a\in E}(z-a)$ and $f_n(z)=(-1)^n p(z)$. The sequence shares a bound on each compact set and is constantly zero at the test points. At every $z\in\mathbb D\setminus E$ the parity subsequences give distinct values.
- **A boundary accumulation point.** On $\mathbb D$ put $p(z)=\sin(\log(1-z))$, taking the principal logarithm on the right half-plane. Since $\Re(1-z)>0$, the imaginary part of the logarithm has absolute value less than $\pi/2$. For real $x,y$, $|\sin(x+iy)|^2=\sin^2 x+\sinh^2 y$, so $|p|\le\cosh(\pi/2)$ throughout the disk. The points $z_j=1-e^{-j\pi}$ for $j\ge1$ tend to $1$, and $p(z_j)=0$. Yet $p(1-e^{-\pi/2})=-1$. Thus $(-1)^n p$ gives zero data on $E=\{z_j:j\ge1\}$ and still fails to converge on the disk.
- **Bounded values at a single point.** On $\mathbb C$, take $f_n(z)=e^{nz}$. On $E=\{-1-1/j:j\ge1\}$ these values tend to zero, with accumulation point $-1\in U$. At $0$ all values equal $1$. At each positive real point they tend to infinity, so no neighborhood of $0$ has a common bound. Single-point boundedness together with the required convergence on $E$ is insufficient.
- **A disconnected open set.** Take $U=B(0,1)\cup B(3,1)$, and set $f_n=0$ on the first disk and $f_n=(-1)^n$ on the second. The test points $1/(j+1)$ accumulate at $0$ in the first disk. All compact bounds hold, and the second disk still has two different parity limits.
- **Holomorphy.** The continuous sequence $f_n(z)=\overline z$ on $\mathbb D$ satisfies the bounds and converges everywhere. Its limit is nowhere complex differentiable, as the horizontal and vertical difference quotients are $1$ and $-1$.
- **Rates.** The Euler error bound proportional to $1/n$ comes from its binomial coefficients. Even with a fixed limit and fixed compact bounds, the hypotheses alone give no common rate. For any proposed nonnegative bound $r_n\to0$, take $a_n=\min(1,2r_n+1/n)$ and $f_n(z)=(1+a_n)e^z$ on $\mathbb C$. These functions share the bounds $2e^R$ on $|z|\le R$ and converge to $e^z$ on the same $E=\{1/j:j\ge1\}$. At $0$ their error is $a_n>r_n$ for all sufficiently large $n$. The same error occurs at $0$ for every fixed derivative order. The Cauchy estimate transports an available function error on a larger compact set into a derivative error on the smaller one.

If the approximants are also zero-free on $U$, the locally uniform limit is the input to [Hurwitz’s zero-free limit theorem](SCALAR_HOLOMORPHIC_MONTEL_NORMAL_FAMILIES_TEXTBOOK_EN.md#hurwitzs-zero-free-limit-theorem), which gives its two alternatives for the single limit $f$.

## The fixed Abel consumers

**[Lean, read]** Fix the coefficient sequence $c_n$ of one A2 application and write $A_c(N)=\sum_{n=1}^N c_n$, with $|A_c(N)|\le B$ for all $N$. Let $d_n(s)=A_c(n)(n^{-s}-(n+1)^{-s})$ for $n\ge1$, $d_0=0$ and $G(s)=\sum_{n\ge0}d_n(s)$. Both `G_differentiableOn` proofs use the majorant $B(|s_0|+1)n^{-1-\Re s_0/2}$ for $n\ge1$ near $s_0$ with $\Re s_0>0$. The alternating branch intersects $\{\Re s>\Re s_0/2\}$ with $B(s_0,1)$ and uses the periodic weight with values $-1,1$ at $0,1$ modulo two. The character branch intersects the same half-plane with $B(0,|s_0|+1)$ and uses a fixed nonprincipal character $\chi$ at its original modulus. In both branches Mathlib’s summable-majorant theorem passes from uniformly converging finite-subset sums to holomorphy of the specified $G$. Their respective `LFunction_eq_G` proofs use the same ordered partial-sum identity on $\Re s>1$ and propagate the resulting germ at $2$ by analytic uniqueness on $\Re s>0$. [Both producer chains](../sources/SOURCES.md#ch04-vitali-sources)

**[Expository]** On any nonempty compact $K\subset\{\Re s>0\}$, set $\sigma=\min_K\Re s>0$ and $R=\max_K|s|$. The original term estimate yields $|d_n(s)|\le BRn^{-1-\sigma}$ there. Abel’s finite identity writes the ordered partial sum $\sum_{n=1}^N c_n n^{-s}$ as $\sum_{n=0}^N d_n(s)+A_c(N)(N+1)^{-s}$. The first part is bounded by $BR\sum_{n\ge1}n^{-1-\sigma}$ and the endpoint term by $B(N+1)^{-\sigma}\le B$. For each fixed sequence, therefore, these ordered sums satisfy the common compact bounds and converge on $E=\{1+1/j:j\ge1\}$ by the existing comparison on $\Re s>1$. Vitali gives a second way to deduce locally uniform convergence of the same ordered sums and their fixed-order derivatives to the original holomorphic $G$. Identification with $G$ follows from the original pointwise Abel limit or from equality on $E$ and the identity theorem. [Abel estimate and ordered limits](../sources/SOURCES.md#ch04-vitali-sources)

**[Lean, read]** The actual `eta_partial_sums` consumer rewrites through the alternating equality and uses the ordered tail at $2N$. The character `l_function_partial_sum` and `lfunction_norm_le_near_one` use the character equality and the original tail and endpoint bounds. The two detector calls inherit the partial-sum estimate at their original cutoffs. The Vitali comparison concerns the fixed sequences on the right half-plane where the common local bounds are available. [Consumer declarations and scope](../sources/SOURCES.md#ch04-vitali-sources)
