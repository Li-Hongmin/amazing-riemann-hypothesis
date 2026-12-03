# A Herglotz bound for lower semicontinuous lattice samples

**Motivation [Expository].** A Fourier integral sees a function only up to equality almost everywhere. A lattice sum samples its specified point values. Lower semicontinuity lets an integral detect those values from below by testing all points in a finite lattice sample with one neighborhood. In the curvature argument, the available summable data can include a complex positive definite correction to the Fourier coefficients. Its contribution has a sign when tested against a squared trigonometric polynomial.

## Two one-dimensional calculations

**A continuous hat.** Take $N(t)=(1-|t|)_+$, where $x_+=\max(x,0)$, and take $A=0$. The hat is the convolution of $\mathbf 1_{[-1/2,1/2]}$ with itself, since the length of overlap of the two intervals is $(1-|t|)_+$. The two-variable integral for its positive-sign coefficient is absolutely integrable with total absolute mass one. Thus Fubini and the change of variables $t=u+v$ give
$$
 F(k)=\left(\int_{-1/2}^{1/2}e^{2\pi iku}\,du\right)^2
 =\begin{cases}1&k=0,\\0&k\ne0.\end{cases}
$$
The coefficient moduli sum to one. At $z_0=1/4$ and $S=\{-1,0,1\}$ the sample is $1/4+3/4+0=1$. More generally, if $z_0=\ell+s$ with $\ell\in\mathbb Z$ and $0\le s<1$, the contributions at $m=-\ell,-\ell-1$ are $1-s,s$. All other samples vanish. The bound can therefore be sharp.

**A nonreal positive definite character.** Take $\chi(k)=i^k$. For a finite test set $B$ and coefficients $c_\sigma$, its quadratic form in the convention used here is
$$
 \sum_{\sigma,\tau\in B}i^{\sigma-\tau}c_\sigma\overline{c_\tau}
 =\left|\sum_{\sigma\in B}i^\sigma c_\sigma\right|^2.
$$
For $B=\{0,1\}$ the coefficients $(1,i)$ give zero and $(1,-i)$ give four. In particular $\chi(1)=i$ and $\chi(2)=-1$. With the hat, $A=\chi$ fails the summability premise because $|F(k)+\chi(k)|=1$ for every $k\ne0$.

For a nonreal positive definite correction that meets the premise with the same hat, use $A(k)=2^{-|k|}i^k$. To verify the sign directly, put $r=1/2$ and sum the two geometric series to obtain
$$
 \sum_{j\in\mathbb Z}r^{|j|}e^{2\pi ijt}
 =\frac{1-r^2}{|1-re^{2\pi it}|^2}=:p_r(t).
$$
Absolute uniform convergence and integration over an interval of length one give
$\int_{-1/2}^{1/2}p_r(t)e^{2\pi ikt}\,dt=r^{|k|}$.
In the quadratic form, $A$ therefore gives the integral of
$p_r(t)|\sum_{\sigma\in B}c_\sigma i^\sigma e^{2\pi i\sigma t}|^2$ over the interval. The integrand is nonnegative. For $B=\{0,1\}$ the same pairs $(1,i)$ and $(1,-i)$ now give $2-2r=1$ and $2+2r=3$. The combined coefficient sum for the hat is $|1+1|+2\sum_{k\ge1}2^{-k}=4$, and the same sample sum is one.

## Definitions and the exact statement

Use product Lebesgue measure on $\mathbb R^d$ and identify $\mathbb Z^d$ with its coordinatewise embedding. Write
$$
 e_\sigma(z)=\exp(2\pi i\,\sigma\cdot z),\quad
 F(\sigma)=\int_{\mathbb R^d}N(z)e_\sigma(z)\,dz,\quad
 C(\sigma)=F(\sigma)+A(\sigma).
$$
Here $N:\mathbb R^d\to\mathbb R$ and $A:\mathbb Z^d\to\mathbb C$. The finite-matrix condition on $A$ is
$$
 \operatorname{Re}\sum_{\sigma,\tau\in B}
 A(\sigma-\tau)c_\sigma\overline{c_\tau}\ge0
$$
for all finite $B\subset\mathbb Z^d$ and all complex coefficient families $c$. This is the real-part test in A2, with the second coefficient conjugated. Lower semicontinuity of $N$ means that $\{z:N(z)>a\}$ is open for every real $a$.

**Theorem [Lean, read].** Suppose $N$ is pointwise nonnegative, lower semicontinuous and integrable, $A$ has the finite-matrix property above, and $K=\sum_{\sigma\in\mathbb Z^d}|C(\sigma)|<\infty$. Then for every $z_0\in\mathbb R^d$ and every finite $S\subset\mathbb Z^d$,
$$
 \sum_{m\in S}N(z_0+m)\le K.
$$
The source is A2, `Formalism/HermitianCurvature/StatementE.lean:42–55`, with production in `HermitianCurvatureProofs/HerglotzLowerSemicontinuous.lean:426–482`. The summability premise applies to the moduli of the combined coefficients.

## The full-space upper bound

**Lemma (finite polynomial bound).** Put $T(z)=\sum_{\sigma\in B}c_\sigma e_\sigma(z)$ and $Q=[-1/2,1/2]^d$. Then
$$
 \int_{\mathbb R^d} N(z)|T(z)|^2\,dz
 \le K\sum_{\sigma\in B}|c_\sigma|^2
 =K\int_Q |T(y)|^2\,dy.
$$

**Proof.** The characters have modulus one and satisfy $e_\sigma\overline{e_\tau}=e_{\sigma-\tau}$. Each term in the expansion of $N|T|^2$ is bounded in modulus by $|N|\,|c_\sigma|\,|c_\tau|$. Its integral is absolutely convergent. Even their sum of absolute values is bounded by $|N|(\sum_B|c_\sigma|)^2$, so linearity gives the full-space integral as $\operatorname{Re}\sum_{\sigma,\tau}F(\sigma-\tau)c_\sigma\overline{c_\tau}$. Adding the nonnegative real part from the finite-matrix test bounds it above by the form for $C$. Real part bounded by modulus and the triangle inequality then give the upper estimate
$$
 \sum_{\sigma,\tau\in B}\kappa(\sigma-\tau)a_\sigma a_\tau,
 \qquad\kappa(u)=|C(u)|,\qquad a_\sigma=|c_\sigma|.
$$
For fixed $\sigma$, the differences $\sigma-\tau$ are distinct as $\tau$ varies, so the row sum of $\kappa$ is at most $K$. For fixed $\tau$, the column sum has the same bound by injectivity in $\sigma$. Thus $2a_\sigma a_\tau\le a_\sigma^2+a_\tau^2$ bounds the double sum by $K\sum_\sigma a_\sigma^2$. This is the finite Schur estimate used in `key_upper`.

On the cube, Fubini factors $\int_Q e_{\sigma-\tau}(y)\,dy$ into integrals of bounded characters over the one-dimensional intervals. For a nonzero integer $k$, the integral is $(e^{\pi ik}-e^{-\pi ik})/(2\pi ik)=0$. At $k=0$ it is one. Expanding $|T|^2$ leaves exactly the diagonal and proves the final equality. This finite Parseval identity uses the cube's volume-one normalization.

**Remark (periodization and absolute integrability).** The source expands the polynomials on $\mathbb R^d$. The same integral can be read on the half-open cell $Q_0=[-1/2,1/2)^d$ as follows. The sets $z_0+m+Q_0$ tile $\mathbb R^d$ disjointly, so translation invariance and Tonelli give
$$
 \int_{Q_0}\sum_{m\in\mathbb Z^d}|N(z_0+m+y)|\,dy
 =\int_{\mathbb R^d}|N(z)|\,dz<\infty.
$$
The series defining $P_{z_0}(y)=\sum_m N(z_0+m+y)$ is therefore absolutely convergent almost everywhere, and $P_{z_0}$ is integrable on the cell. Multiplying the summands by a bounded periodic test, written as $b(y)$ on the cell, gives an integrated sum of absolute values at most $\sup|b|\,\|N\|_1$. This permits the sum and integral to commute, and gives $\int_{Q_0} P_{z_0}(y)b(y)\,dy=\int_{\mathbb R^d}N(z)b(z-z_0)\,dz$. In particular its positive-sign coefficient against $e_\sigma(y)$ is $e_\sigma(-z_0)F(\sigma)$. For $d>0$ the closed and half-open cubes differ by a null boundary. These integral identities impose no pointwise finiteness condition on the periodization at the sample center.

**The particular peak.** For $n\ge0$ put
$$
 p(y)=\prod_{j=1}^d|1+e^{2\pi i y_j}|^2,\qquad
 V_n(y)=\prod_{j=1}^d(1+e^{2\pi i y_j})^n,\qquad
 Z_n=\int_Q p(y)^n\,dy.
$$
Each factor of $p$ is $2+2\cos(2\pi y_j)$. The product is continuous, periodic and lies in $[0,4^d]$, with $p(0)=4^d$. On $Q$, any nonzero coordinate makes its factor strictly smaller than four, so zero is the unique maximizer. The binomial expansion writes $V_n$ as the finite trigonometric polynomial on $B=\{0,\ldots,n\}^d$ with coefficients $\prod_j\binom{n}{\sigma_j}$. We have $|V_n|^2=p^n$, also for $n=0$ when all zeroth powers are one. Translating by $-z_0$ multiplies each coefficient by $e_\sigma(-z_0)$ and preserves its modulus. Applying the lemma to the translated polynomial and using Parseval for the original polynomial gives
$$
 I_n:=\int_{\mathbb R^d}N(z)p(z-z_0)^n\,dz\le K Z_n.
$$
The original full-space integrand has integrable absolute value bounded by $(4^d)^n|N(z)|$. This is `upper_pk`, with the integrability check in `integrable_mul_pk`.

## The full-space lower bound and the limit

**Lemma (one neighborhood for the finite sample).** For every $\eta>0$ there is an open $U$ containing zero, inside $(-1/2,1/2)^d$, on which
$$
 N(z_0+m)-\eta<N(z_0+m+y)\qquad(m\in S,\ y\in U).
$$
Indeed, for each $m$, translate the open strict superlevel set with threshold $N(z_0+m)-\eta$ back by $z_0+m$. All these sets contain zero. Intersect them and the open cube to get the required single neighborhood.

**Proof of the lower bound.** Suppose $d>0$ and $S\ne\varnothing$. Set $G_n(y)=p(y)^n\mathbf 1_U(y)$. It is measurable, bounded and vanishes off the finite-measure cube. For distinct $m,m'\in S$, the translates $z_0+m+U$ and $z_0+m'+U$ are disjoint. Otherwise $m-m'$ would have each integer coordinate strictly between $-1$ and $1$, forcing equality. On $z_0+m+U$ only the $m$ term can contribute to the following sum. Periodicity gives $p(z-z_0-m)=p(z-z_0)$ there. Off the union, the sum is zero and the right side is nonnegative. Consequently
$$
 \sum_{m\in S}\bigl(N(z_0+m)-\eta\bigr)G_n(z-z_0-m)
 \le N(z)p(z-z_0)^n
 \quad(z\in\mathbb R^d).
$$
This uses the sign of the weight, even when $N(z_0+m)-\eta<0$. Each translated $G_n$ is integrable and multiplied by a finite scalar. Integrate, interchange the finite sum with the integral, and translate each term back. With $L_\eta=\sum_{m\in S}(N(z_0+m)-\eta)$, we obtain the lower bound from `lower_pk` and the previously proved upper bound:
$$
 L_\eta\int_Q p(y)^n\mathbf 1_U(y)\,dy\le I_n\le K Z_n.
$$

**Proof of the theorem.** For $d>0$ the cube is compact and zero is interior. Lebesgue measure is finite on the cube and positive on nonempty open sets. The continuous $p$ has its strictly positive unique maximum at zero. In particular $Z_n>0$, since on a small open box about zero $p\ge p(0)/2>0$. The indicator of $U$ is integrable on the cube and is identically one near zero, hence continuous there relative to the cube. The integrable-input peak-kernel theorem proved in Chapter 15 applies with this input. It gives
$$
 Z_n^{-1}\int_Q p(y)^n\mathbf 1_U(y)\,dy\longrightarrow 1.
$$
After dividing the two-sided inequality by $Z_n$, pass to the limit with the fixed scalar $L_\eta$. This gives $L_\eta\le K$ for either sign of $L_\eta$. For any $\varepsilon>0$ choose $\eta=\varepsilon/(|S|+1)$. The cost is exactly $|S|\eta=\varepsilon |S|/(|S|+1)\le\varepsilon$. Hence the unadjusted sum is at most $K+\varepsilon$ for every $\varepsilon>0$, and so at most $K$. [Chapter 15, §15.4.3.10](15-two-proofs-side-by-side.md#154310-how-powers-of-a-unique-peak-concentrate-at-a-point)

For empty $S$ the sum is zero and $K\ge0$. In dimension zero both groups have one element, the empty product measure has mass one, and $F(0)=N(0)$. Apply the finite test to $B=\{0\}$ and $c_0=1$ to get $\operatorname{Re}A(0)\ge0$. For the only nonempty $S$, the bound is $N(0)\le \operatorname{Re}(N(0)+A(0))\le |N(0)+A(0)|=K$. Equivalently the zero-dimensional peak profile is the empty product one, with $Z_n=1$. A2 uses the same proof across dimensions.

## What the hypotheses protect

**Lower semicontinuity.** In dimension one take $N=\mathbf 1_{\{0\}}$ and $A=0$. The nonnegative function is zero almost everywhere and integrable. Every coefficient is zero, so the moduli are summable with sum zero. Yet $S=\{0\}$ at $z_0=0$ samples one. The strict superlevel set at threshold $1/2$ is the singleton, which is not open.

**Positive definiteness.** With the continuous hat, take $A(0)=-1$ and $A(k)=0$ for $k\ne0$. Then $C$ is identically zero, and the finite test at $B=\{0\}$ gives $-1$. The sum at $z_0=0$, $S=\{0\}$ is one, so the bound fails when that test is dropped.

**Pointwise nonnegativity.** With $H(t)=(1-|t|)_+$, let $N(t)=H(t)-H(t-1)$ and $A=0$. This is continuous and integrable. Integer translation preserves every integer coefficient, so the combined coefficients are zero and the summability premise holds. The same singleton sample is one, but $N(1)=-1$. In the lower estimate a finite sample cannot discard this negative contribution.

**Finiteness and the domain of integration.** The character example gives a divergent sum of moduli. Allowing an extended right side of $+\infty$ makes the inequality there vacuous. Integrability gives well-defined absolutely convergent full-space Fourier integrals and all the required weighted integrals. The positive constant function on $\mathbb R$ has divergent full-space integral already at frequency zero.

## The lattice pairing in Chapter 9

**The direct consumer [Lean, read].** In A2, `PairingTriangular.lean:245–349` proves `latticeHerglotzBound_statement` for a full lattice $\Lambda$ in the real vector space `V f`. The coordinate isomorphism $T$ sends the integer coordinate lattice to $\Lambda$. The dual indexing $\psi_d$ satisfies $\operatorname{pair}(\psi_d(m),Ty)=m\cdot y$. The source obtains $\mathrm{vol}=c\,T_*\mathrm{vol}$ for $c>0$ and identifies $c$ with $\operatorname{covol}(\Lambda)$. It pulls back $N'=N\circ T$ and sets $A'(m)=A(\psi_d(m))/c$. The same change of measure makes the combined coefficient equal to $(\operatorname{fourier}N(\psi_d(m))+A(\psi_d(m)))/c$. Additivity of $\psi_d$, injectivity on finite tests and the positive division preserve the finite-matrix condition. Reindexing by the dual lattice equivalence preserves summability.

The coordinates of $z-z_0$ are integers for the original sample. The floor map $\kappa$ in the proof recovers those integers and is injective on the sample. At line 326 the consumer applies the theorem to $T^{-1}z_0$ and the image of that sample under $\kappa$. Reindexing recovers the original point values. Multiplication by $c$ yields the bound for $\operatorname{covol}(\Lambda)\sum_{z\in S}N(z)$. The separate declaration `herglotzLSC` in `HeisenbergConjugationMeasurePreserving.lean:493` exposes the coordinate theorem. The direct call at line 326 uses its producer.

In `PBC.herglotz_germ` at `PBCStep.lean:157–161`, the curvature application takes $N$ to be the density `Nz Y κ D`. Its correction is the invariant-mean term `A0` at the scaled frequency, multiplied by the product of the positive local factors. The finite test comes from `limit_average_positive_definite`, and a summable majorant bounds the moduli of the **combined** coefficients. The `herglotz_plain` branch at lines 191–195 sets the correction to zero. These are uses of the lattice bound in the curvature proof files. [Chapter 9](09-heights-slopes-and-near-orthogonality.md#lattice-samples-in-the-curvature-pairing)

**Sources and review.** The coordinate proof is due to Levent Alpöge with Claude in A2, archive SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Local author-level R3 covers the named coordinate proof bodies. The lattice and curvature handoffs are read at the cited calls. The peak limit is Sébastien Gouëzel's Mathlib theorem at the archive pin `0df444a360eaa60ab8c11dca51a86af692955474`. Its existing same-source preliminary review covers the general limit and the Herglotz invocation at the interface. The hand examples and the explicit periodization identity are textbook additions. Compiled declaration reachability from `Main`, a new kernel replay and independent review of this page remain open. [Source ledger](../sources/SOURCES.md#chapter-9-herglotz-lower-semicontinuous-lattice-samples)
