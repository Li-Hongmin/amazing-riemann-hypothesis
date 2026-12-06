# Littlewood's reciprocal-zeta bound under RH

> **[Expository]** A companion to the Nyman–Beurling criterion. Throughout the conditional arguments we assume the Riemann hypothesis (RH). [Sources and declaration map](../sources/SOURCES.md#ch01-reciprocal-zeta-sources)

## Motivation

In the [proof of the discrete Nyman–Beurling criterion](01-nyman-beurling-criterion.md#discrete-sufficiency), the reciprocal $1/\zeta$ is evaluated at a complex shift of points on the critical line. A zero-free open half-plane gives holomorphy of that reciprocal. To continue an integral in the shift parameter, we also need a bound that is uniform as the shift ranges over a compact set and the integration variable goes to either end of the real line. Littlewood's estimate provides this bound on every closed half-plane strictly to the right of the critical line.

## Two examples

**Example 1 (growth).** Suppose a holomorphic function on a neighborhood of a closed disk has circle maxima bounded by $B$ at radius $1/2$ and by $C\log X$ at radius $11/8$, where $X\ge e$ and $B,C>0$. At radius $5/4$ the three-circles weight on the outer bound is
$$
q=\frac{\log((5/4)/(1/2))}{\log((11/8)/(1/2))}
=\frac{\log(5/2)}{\log(11/4)}\approx 0.906 .
$$
The intermediate maximum is at most $B^{1-q}C^q(\log X)^q$. If the function is a logarithm $L$, then $|e^{-L}|\le\exp(B^{1-q}C^q(\log X)^q)$ there. With $D=B^{1-q}C^q$, the last expression is at most $X^\varepsilon$ once $\log X\ge(D/\varepsilon)^{1/(1-q)}$. These radii will occur in the proof with left endpoint $3/4$.

**Example 2 (branch and pole).** Write $w=s-1$ and $P(s)=(s-1)\zeta(s)$. The pole has residue $1$, so $P(1)=1$ and $P$ has a holomorphic logarithm $J$ with $J(1)=0$ on a sufficiently small disk about $1$. A logarithm of $\zeta$ there requires a choice for $\log w$. For small $r>0$, continue from $w=r$ to $w=-r$ along the upper and lower semicircles. The two continuations of $J(1+w)-\log w$ arrive at $J(1-r)-\log r-i\pi$ and $J(1-r)-\log r+i\pi$. Their difference is $-2\pi i$, while both exponentiate to the same value of $\zeta$. The reciprocal is single valued and has expansion $w/P(1+w)=w+O(w^2)$. Thus the small-height reciprocal may be bounded across $s=1$ even though the logarithm cannot be continued around the pole as a single-valued function.

## Definitions and classical inputs

Write $s=\sigma+it$ with real $\sigma,t$ and put $X(t)=|t|+2$. RH asserts that all nontrivial zeros lie on $\sigma=1/2$. The trivial zeros lie at negative even integers. Thus, under RH, $\zeta$ is zero-free in $\Re s>1/2$ wherever it is holomorphic. Its only pole there is $s=1$. We write $H$ for $1/\zeta$ on this half-plane with $H(1)=0$. By the local factorization from Example 2, $H$ is holomorphic on the entire half-plane. The nonvanishing on $\Re s=1$ can also be consumed from the [classical zero-free-region theorem](04-zero-free-region.md#theorem-and-proof).

We use the Euler product in $\Re s>1$, and the [fractional-part formula (I2)](01-nyman-beurling-criterion.md#definitions-and-inputs)
$$
\zeta(s)=\frac{s}{s-1}-s I(s),\qquad I(s)=\int_1^\infty \{u\}u^{-s-1}\,du
\quad(\sigma>0,\ s\ne1).
$$
In particular $|I(s)|\le 1/\sigma$ by integration of $u^{-\sigma-1}$. The two complex-analytic inputs are the [normalized Borel–Carathéodory inequality](04-zero-free-region.md) and the [disk form of Hadamard's three-circles theorem](HADAMARD_THREE_CIRCLES_LOG_CONVEXITY_TEXTBOOK_EN.md). We state the inequalities at their points of use.

## Lemma 1. A branch with a bounded center value

Assume RH. On each of the convex domains $U_+=\{\Re s>1/2,\ \Im s>1\}$ and $U_-=\{\Re s>1/2,\ \Im s<-1\}$ there is a unique holomorphic logarithm $L_\pm$ of $\zeta$ agreeing with its Euler logarithm on the intersection with $\Re s>1$. On either domain, $\Re L_\pm=\log|\zeta|$, and on $\sigma\ge3/2$ we have $|L_\pm|\le B$, with $B=\max(1,\log\zeta(3/2))$.

**Proof.** The Euler logarithm is the holomorphic sum $E(s)=\sum_p\sum_{k\ge1}p^{-ks}/k$ on $\Re s>1$. Absolute convergence is locally uniform there, since at each real $b>1$ the sum at $b$ is $\log\zeta(b)$ by the positive-real Euler product. Exponentiating the absolutely convergent logarithms gives $e^E=\zeta$. On each $U_\pm$, $\zeta'/\zeta$ is holomorphic and has a primitive by Cauchy's theorem on the simply connected domain. Normalize the primitive $L_\pm$ by setting $L_\pm(2\pm3i)=E(2\pm3i)$. The derivative of $\zeta e^{-L_\pm}$ is zero, so the normalization gives $\zeta e^{-L_\pm}=1$ throughout the domain. On the connected overlap, $L_\pm-E$ takes values in $2\pi i\mathbb Z$ and vanishes at the chosen point. The same argument gives uniqueness. Taking the modulus of the exponential gives the real part, and bounding the absolutely convergent Euler sum at $b=3/2$ gives the bound. $\square$

## Theorem 2. Uniform growth of the reciprocal

Assume RH. For every real $\sigma_0>1/2$ and then every real $\varepsilon>0$, there is a constant $C_{\sigma_0,\varepsilon}$ such that
$$
|H(\sigma+it)|\le C_{\sigma_0,\varepsilon}(|t|+2)^\varepsilon
\qquad(\sigma\ge\sigma_0,\ t\in\mathbb R).
$$
For $|t|\ge3$ the same bound holds for $|\zeta(\sigma+it)|$, with a common constant if desired.

**Proof.** Fix $\sigma_0>1/2$. Set $a=\min(\sigma_0,1)$ and $d=a-1/2>0$. Fix the radii, independent of $t$ and $\varepsilon$,
$$
r_1=\tfrac12,\qquad r_2=\tfrac32-d,\qquad
r_3=\tfrac32-\tfrac d2,\qquad R=\tfrac32-\tfrac d4 .
$$
We have $0<r_1<r_2<r_3<R<3/2$. For $|t|\ge3$ let $c_t=2+it$ and let $L$ denote the appropriate branch from Lemma 1. The closed disk $|s-c_t|\le R$ lies in its domain: the real part is at least $1/2+d/4$ and $|\Im s|\ge |t|-R>1$, with the same sign as $t$. In particular neither zeros nor the pole occur in this disk.

For $s$ in this disk, $|s|\le |t|+4$, $|s-1|>1$ and $|I(s)|\le 2$. The fractional-part formula gives $|\zeta(s)|\le 3(|t|+4)\le6X(t)$. Consequently for $g(z)=L(c_t+z)-L(c_t)$ we have $g(0)=0$ and $\Re g(z)\le A_t:=\log(6X(t))+B$ when $|z|<R$. The normalized Borel–Carathéodory inequality gives
$$
|g(z)|\le\frac{2 A_t |z|}{R-|z|}.
$$
On $|z|\le r_3$ it follows that $|L(c_t+z)|\le C_d\log X(t)$, where we may take
$$
C_d=B+\frac{2r_3}{R-r_3}(1+\log6+B)
$$
because $\log X(t)\ge1$. On $|z|\le r_1$ the Euler logarithm bound gives $|L|\le B$, since $\Re(c_t+z)\ge3/2$.

For the function $z\mapsto L(c_t+z)$, write $M(r)$ for the maximum modulus on $|z|=r$. The three-circles inequality is $M(r_2)\le M(r_1)^{1-q}M(r_3)^q$, where $q=\log(r_2/r_1)/\log(r_3/r_1)\in(0,1)$. The maximum modulus principle extends the resulting bound to $|z|\le r_2$. Every point $\sigma+it$ with $a\le\sigma\le3/2$ lies in that disk, so with $D_d=B^{1-q}C_d^q$,
$$
|L(\sigma+it)|\le D_d(\log X(t))^q .
$$
Both $|\zeta|=e^{\Re L}$ and $|H|=e^{-\Re L}$ are at most $\exp(D_d(\log X(t))^q)$ there. For $\sigma\ge3/2$ and all $t$, the Euler sum gives both bounds by $e^B$.

Now fix $\varepsilon>0$ and put $T=\max(3,\exp((D_d/\varepsilon)^{1/(1-q)}))$. For $|t|\ge T$ the exponential bound in the disk is at most $X(t)^\varepsilon$. The remaining rectangle $a\le\sigma\le3/2$, $|t|\le T$ is compact and $H$ is continuous on it, including at $1$. Its maximum there, together with $1$ and $e^B$, supplies $C_{\sigma_0,\varepsilon}$ for the reciprocal, since $X(t)^\varepsilon\ge1$. For the positive-power estimate use the compact subset $3\le|t|\le T$ of that rectangle, where $\zeta$ is continuous. The Euler product covers the unbounded part in $\sigma$ in both estimates. $\square$

## Corollary 3. The positive-power bound on the critical line

Assume RH. For every $\varepsilon>0$ there is $C_\varepsilon$ such that $|\zeta(1/2+it)|\le C_\varepsilon X(t)^\varepsilon$ for every real $t$.

**Proof.** Use $P(s)=(s-1)\zeta(s)=s-s(s-1)I(s)$, including at $1$. For $\sigma\in[1/4,3/4]$, the fractional-part formula bounds $P$ uniformly by $K X(t)^2$ for an absolute $K$, since $|I(s)|\le4$. Fix $h=\min(1/4,\varepsilon/8)>0$ and apply the [polynomially weighted three-lines lemma](04-phragmen-lindelof-convexity.md#lemma-1-three-lines-with-polynomial-weights) on $1/4\le\sigma\le1/2+h$. The strip growth hypothesis follows from the same polynomial bound. At the left boundary the exponent is $2$. The right boundary has exponent $1+\varepsilon/2$ by Theorem 2 for $\zeta$, with $|t|\le3$ covered by continuity on that line. Replacing $1+|t|$ by $X(t)$ only changes constants for these fixed exponents. At $\sigma=1/2$, the weight on the left exponent is $\lambda=h/(1/4+h)\le4h$. The interpolated exponent is
$$
2\lambda+(1+\varepsilon/2)(1-\lambda)
\le 1+\varepsilon/2+4h\le 1+\varepsilon .
$$
Finally $|1/2+it-1|=\sqrt{1/4+t^2}\ge X(t)/6$ for all $t$: for $|t|\le1$ use $1/2$ and for $|t|\ge1$ use $|t|$. Division gives the claim. $\square$

## The shift in Nyman–Beurling

In Theorem 2 of the [criterion companion](01-nyman-beurling-criterion.md#discrete-sufficiency), write $s=1/2+it$, $G\in L^2(\mathbb R)$ and $h(t)=\zeta(s)\overline{G(t)}/s$. The shift domain is $D=\{0<\Re\delta<3/4,\ |\Im\delta|<1\}$. Fix a nonempty compact $\Lambda\subset D$ and take $\sigma_0=1/2+\min_{\Lambda}\Re\delta>1/2$. Since $X(t+\Im\delta)\le X(t)+1\le(3/2)X(t)$, Theorem 2 bounds $|H(s+\delta)|$ uniformly on $\Lambda$ by $C_{\Lambda,\varepsilon}X(t)^\varepsilon$. The zero at $s+\delta=1$ is included.

Corollary 3 and $|s|\ge X(t)/6$ now give
$$
|h(t)H(s+\delta)|\le C'_{\Lambda,\varepsilon}|G(t)|X(t)^{-1+2\varepsilon}.
$$
Choose any $0<\varepsilon<1/4$. The square of the weight is integrable since $-2+4\varepsilon<-1$, so Cauchy–Schwarz gives an integrable majorant independent of $\delta\in\Lambda$. For each $t$ the shifted reciprocal is holomorphic on $D$. On the closed interior of any triangle in $D$, the same majorant permits Fubini and Cauchy's theorem. Dominated convergence gives continuity on $D$, and Morera gives holomorphy of the integral. This supplies Step 4 of the original proof. Step 5 still uses its separate $\xi$ ratio estimate to pass to $\delta\to0^+$, since the constants above are for compact subsets that stay to the right of the line.

## Notes and reading status

- The classical precedent is Littlewood's theorem as presented in Titchmarsh's 1930 tract, Theorem 53 and §5.13, printed pp. 77–78 [Paper]. The book proof fixes one set of radii for the entire target interval, and records the compact-height and pole arguments explicitly. [Original scan, printed p. 77](https://archive.org/details/zetafunctionofri032076mbp/page/n88/mode/2up)
- The proof uses the analytic tools already presented in Chapter 4. The A2 normalized disk logarithm and real-part estimate occur in its unconditional zero-free-region work. That use feeds a Cauchy bound for a logarithmic derivative. Here RH supplies the zero-free domains and the three-circles step controls a branch of the logarithm itself. The pinned Mathlib and A2 proof-body windows are listed in the [source register](../sources/SOURCES.md#ch01-reciprocal-zeta-sources).
- The theorem, its corollary and both worked examples are author-level textbook exposition. The source reading has the scope of the listed proof bodies. Independent review and kernel replay of this new companion are open.
