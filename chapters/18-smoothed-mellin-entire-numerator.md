# The entire Mellin numerator of a smoothed sum

> Living draft. The proof is classical exposition with named inputs. The [declaration table](#lean-declarations-and-reading-boundary) records author-level source reading.

## Motivation

Smoothing a Dirichlet series gives a function of a positive scale $t$. If the sum grows like $R/t$ as $t$ tends to zero, its Mellin transform has an endpoint contribution at $s=1$. Subtract that term before integrating, then put its transform back explicitly. When the remaining error decays faster than every power at zero and vanishes for large $t$, this constructs an entire numerator whose value at $1$ is $R$. The numerator still contains the Mellin transform of the smoothing weight.

The [ray-class chapter](18-ray-class-l-nonvanishing.md#from-the-smoothed-lattice-estimate-to-the-entire-continuation) uses this step once for each weight. Here we fix one weight and follow the construction through the archive, from absolute convergence to the endpoint value.

## Two hand calculations

Use the same weight in both examples. Set
$$
\eta(y)=
\begin{cases}
\exp\!\bigl(-1/(1-(y-2)^2)\bigr), & 1<y<3,\\
0, & \text{otherwise},
\end{cases}
\qquad c=\int_1^3\eta(y)\,dy,\qquad wt(y)=\eta(y)/c .
$$
This is a smooth bump since the exponential tends to zero faster than every power of the distance to either support endpoint, including after differentiation. Its integral is one. Symmetry about $2$ gives $\int_1^3 (y-2)wt(y)\,dy=0$. Thus for the Mellin convention $M(s)=\int_0^\infty wt(y)y^{s-1}\,dy$ we have $M(1)=1$ and $M(2)=2$.

**Two coefficients, with zero main term.** Take $N_1=1$, $N_2=2$, $a_1=1$, $a_2=-3$. Then $F(t)=wt(t)-3wt(2t)$. Both terms vanish on $0<t\le1/2$. On $[1/2,1]$, $|F(t)|\le4\|wt\|_\infty\le4\|wt\|_\infty 2^A t^A$. This proves every required error bound with $R=0$. The support of $F$ is contained in $[1/2,3]$. In the second integral $y=2t$ gives $t^{s-1}dt=2^{-s}y^{s-1}dy$. We get, for every $s$,
$$
Z(s)=(s-1)M(s)(1-3\cdot2^{-s}).
$$
In particular $Z(1)=0$, $Z'(1)=1-3/2=-1/2$ and $Z(2)=2(1-3/4)=1/2$. Even with a nonzero weight, the numerator can vanish at the distinguished point.

**The positive half of the lattice $2\mathbb Z$.** Take $N_n=2n$, $a_n=1$ for $n\ge1$. Extending the weight by zero on the negative half-line means $\sum_{n\in\mathbb Z}wt(2tn)$ equals $F(t)$, with zero contribution from the origin and negative points. In the convention $\widehat{wt}(\xi)=\int_{\mathbb R}wt(y)e^{-2\pi i y\xi}\,dy$, the [shifted lattice Poisson formula](17-shifted-lattice-poisson.md#definitions-and-theorem) gives
$$
F(t)=\frac{1}{2t}\sum_{k\in\mathbb Z}\widehat{wt}\bigl(k/(2t)\bigr).
$$
The covolume of $2t\mathbb Z$ is $2t$, and its dual is $(2t)^{-1}\mathbb Z$. The zero mode is $1/(2t)$ since $\widehat{wt}(0)=1$. By the inherited rapid Fourier decay, for any integer $B>1$ the sum of the nonzero modes divided by $2t$ is bounded by
$$
C_B(2t)^{B-1}\sum_{k\ne0}|k|^{-B}.
$$
Taking $B\ge\max(2,A+1)$ yields the bound of order $A$ on $0<t\le1$. On the initial half-plane $L(s)=2^{-s}\zeta(s)$ by the definition of the series. The construction below gives $Z(1)=1/2$, with the same normalization seen in $\lim_{t\downarrow0}tF(t)=1/2$. At $s=2$ the formula gives $Z(2)=2\cdot2^{-2}\zeta(2)=\pi^2/12$. [Classical value of $\zeta(2)$](https://dlmf.nist.gov/25.6.E1)

The cutoff is visible in the lattice example. At $t=1$ only $n=1$ contributes to $F$, so $F(1)=wt(2)=e^{-1}/c$. For $H(t)=F(t)-\mathbf{1}_{(0,1]}(t)/(2t)$ this gives $H(1)=e^{-1}/c-1/2$, whereas $H(1+)=e^{-1}/c$. The jump has size $1/2$ and both one-sided values are finite.

## Definitions and hypotheses for one fixed weight

Let $I$ be countable, with complex coefficients $a_i$ and real scales $N_i$. Require $N_i\ge1$ whenever $a_i\ne0$. Throughout, terms with $a_i=0$ are zero. This convention lets the zero ideal occur in the archive's index type even though it has norm zero. For positive $y$, write $y^s=\exp(s\log y)$ using the real logarithm. Use Lebesgue measure $dt$ on $(0,\infty)$, so the Mellin kernel is $t^{s-1}$ with respect to $dt$. [DLMF §1.14(iv), equation 1.14.32](https://dlmf.nist.gov/1.14.E32)

Fix a smooth complex weight $wt$ on $\mathbb R$ supported in $[\alpha,\beta]$ with $\alpha>0$. For $t>0$ and $\Re s>1$, respectively, put
$$
F(t)=\sum_{i\in I}a_iwt(tN_i),
\qquad L(s)=\sum_{i\in I}a_iN_i^{-s}.
$$
Assume $\sum_{i:a_i\ne0}|a_i|N_i^{-\sigma}<\infty$ for every real $\sigma>1$. In addition suppose there is a single $R\in\mathbb C$ such that for every integer $A\ge0$ there is a constant $C_A\ge0$ with
$$
|F(t)-R/t|\le C_A t^A\qquad(0<t\le1).
$$
The weight and $R$ are fixed as $A$ varies. Already $A=0$ implies $tF(t)\to R$. For ideals, absolute convergence and the estimate with this order of quantifiers are supplied by the published [ideal-norm chapter](18-ideal-norm-absolute-convergence.md), [coprime representative chapter](17-coprime-class-representatives.md#using-the-choice-in-the-continuation) and [periodic ideal-lattice chapter](17-periodic-ideal-lattice-sums.md). The integration argument uses continuity of $wt$. Smoothness belongs to the archive interface and to the upstream production of the small-scale estimate.

## Lemma 1. Continuity and the Mellin exchange

The sum $F$ converges absolutely and locally uniformly for positive $t$. It is continuous there and vanishes when $t>B=\max(1,\beta)$. The weight transform $M$ is entire. For $\Re s>1$,
$$
\mathcal M F(s)=M(s)L(s).
$$

**Proof.** If $U=\sup_y|wt(y)|$ and $y>0$, then $|wt(y)|\le U B^2y^{-2}$. For a nonzero value this uses $y\le\beta\le B$. Near any $t_0>0$, use $t\ge t_0/2$ to bound each nonzero-coefficient term by $U B^2(t_0/2)^{-2}|a_i|N_i^{-2}$. The majorant is summable by the hypothesis at $\sigma=2$. This proves absolute convergence, local uniform convergence and continuity even for scales that cluster. For $t>B$, the scale bound gives $tN_i\ge t>\beta$ whenever $a_i\ne0$. Every summand vanishes. The positive lower support bound $\alpha$ keeps $\log y$ bounded on the support of $wt$. Both $y^{s-1}wt(y)$ and its $s$-derivative are then dominated by constants on that support, uniformly on each compact $s$-set. Differentiation under the integral gives the assertion about $M$.

For the sum, write $\sigma=\Re s>1$. On the active indices $N_i>0$, and $y=tN_i$ gives the exact norm integral
$$
\int_0^\infty |t^{s-1}a_iwt(tN_i)|\,dt
=|a_i|N_i^{-\sigma}\int_0^\infty |wt(y)|y^{\sigma-1}\,dy .
$$
The same equality with zero on both sides holds for a zero coefficient, with no change of variable needed. The sum of these integrals is finite. More explicitly, on a compact $K$ in $\Re s>1$ let $m=\min_K\Re s$, $M_K=\max_K\Re s$. A common majorant for each summand is $|a_i||wt(tN_i)|$ times $t^{m-1}$ for $t\le1$ and $t^{M_K-1}$ for $t>1$. Integrating these over both regions is bounded by adding the full norm integrals at $s=m$ and $s=M_K$, and their sums are finite. Thus absolute integration justifies the countable exchange. The same substitution in the complex integral gives $a_iN_i^{-s}M(s)$, since the Jacobian is $N_i^{-1}$ and the kernel gives $N_i^{1-s}$. Summation proves the identity. $\square$

## Lemma 2. The regularized integral is entire

Define $G(t)=\mathbf{1}_{(0,1]}(t)/t$ on $(0,\infty)$ and $H(t)=F(t)-RG(t)$. For every compact $K\subset\mathbb C$ the kernels $H(t)t^{s-1}$ for $s\in K$ have a common integrable majorant. Their integral
$$
J(s)=\int_0^\infty H(t)t^{s-1}\,dt
$$
is entire.

**Proof.** On any compact subinterval of $(0,\infty)$ the function $F$ is bounded and continuous, and $G$ is bounded and measurable there. Thus $H$ is locally integrable even at $1$. Including or excluding the singleton $\{1\}$ changes only the value at that point. The two integrals agree because the singleton has measure zero. The stated choice also gives $H(t)=F(t)-R/t$ throughout $0<t\le1$. Both $F$ and $G$ vanish for $t>B$.

For nonempty compact $K$, put $m=\min_K\Re s$ and $M_K=\max_K\Re s$. Choose an integer $A\ge0$ with $A+m>0$. For each integer $j\ge0$ the $j$-th kernel derivative in $s$ is dominated on $0<t\le1$ by
$$
C_A t^{A+m-1}|\log t|^j .
$$
Indeed $t^{\Re s-1}\le t^{m-1}$ on this interval. The integral of $t^{A+m-1}|\log t|^j$ there is $j!/(A+m)^{j+1}$ by $t=e^{-u}$ and integration by parts. On $1<t\le B$ a majorant is $|H(t)|t^{M_K-1}|\log t|^j$, integrable by local integrability and boundedness of the other factors there. For $t>B$ the integrand is zero.

For complex differentiation, take $K$ to be a closed disk about any $s_0$. For a small increment $h$, the difference quotient of $t^{s-1}$ from $s_0$ to $s_0+h$ is the average of $t^{s_0+\theta h-1}\log t$ for $0\le\theta\le1$. The derivative bound on the disk applies to this entire segment. Dominated convergence gives $J'(s_0)=\int_0^\infty H(t)t^{s_0-1}\log t\,dt$. This works at every $s_0$. The archive uses Mathlib's strip criterion at each point with lower strip endpoint $-A$ and upper endpoint strictly greater than $\Re s_0$. The proof above makes the uniform bound on compact sets explicit. $\square$

## Theorem. Restore the endpoint term

Under the stated hypotheses there is an entire $Z$ with
$$
Z(1)=R,\qquad Z(s)=M(s)(s-1)L(s)\quad(\Re s>1).
$$

**Proof.** Define $Z(s)=R+(s-1)J(s)$. This is entire by Lemma 2 and evaluates to $R$ at $1$. On $\Re s>1$, the ordinary integrals for $F$, $H$ and $G$ converge absolutely. At the cutoff,
$$
\mathcal M G(s)=\int_0^1 t^{s-2}\,dt
=\lim_{\varepsilon\downarrow0}\frac{1-\varepsilon^{s-1}}{s-1}
=\frac{1}{s-1}.
$$
The limit uses $|\varepsilon^{s-1}|=\varepsilon^{\Re s-1}\to0$. Hence $M(s)L(s)=\mathcal M F(s)=J(s)+R/(s-1)$ there. Multiplication by $s-1$ gives the claimed equality. The upper endpoint $1$ gives the numerator $1$ in the cutoff transform. The constant $R$ in the entire formula comes from this term. [DLMF §2.5(ii), endpoint splitting](https://dlmf.nist.gov/2.5#ii) $\square$

## What a finite-order bound gives

If the small-scale estimate is available for just one $A=m\ge0$, the same integral defines a holomorphic numerator on the half-plane $\Re s>-m$, a vertical strip with no finite right boundary. On the boundary the majorant can become $t^{-1}$. The following change to the lattice example makes the boundary a genuine obstruction.

Keep $N_n=2n$ and the same nonnegative $wt$, and replace the coefficients by $a_n=1+(2n)^{-m-1}$. Absolute convergence on $\Re s>1$ is preserved. The additional sum is $t^{m+1}\sum_{n\ge1}g(2nt)$ with $g(y)=y^{-m-1}wt(y)$ on the positive half-line and zero elsewhere. This is again smooth and compactly supported away from zero. Applying the same published Poisson formula to $g$ gives
$$
F(t)=\frac{1}{2t}+Dt^m+O(t^{m+1}),
\qquad D=\tfrac12\int_1^3 y^{-m-1}wt(y)\,dy=\tfrac12M(-m)>0 .
$$
Here the remainder for the original lattice sum can be taken of order $m+1$, and the remainder in the $g$-sum can be taken bounded before multiplication by $t^{m+1}$. The coefficient $R=1/2$ is still fixed by $\lim_{t\downarrow0}tF(t)$. This sum satisfies the estimate of order $m$ and fails the one of order $m+1$. Subtract $Dt^m\mathbf{1}_{(0,1]}(t)$ from $H$. Its remaining Mellin integral $J_0$ is holomorphic on $\Re s>-(m+1)$ by the same estimates. On $\Re s>-m$,
$$
J(s)=\frac{D}{s+m}+J_0(s).
$$
Consequently $R+(s-1)J(s)$ has a simple pole at $s=-m$ in this meromorphic extension, with residue $(-m-1)D\ne0$. The identity theorem on the punctured half-plane $\Re s>-(m+1)$ then rules out any entire numerator agreeing with the original product. This example deletes only the demand for all orders from the analytic input. It retains a genuine smoothed Dirichlet sum with positive scales and the same weight and leading coefficient as the lattice example.

## Notes on the weight and the downstream conclusion

When $wt=0$, the estimate with $A=0$ forces $R=0$, and the construction gives $Z=0$ even if $L$ is nonzero. When $R=0$ and the weight is nonzero, $H=F$ and $Z=(s-1)\mathcal M F$, as in the two-term example. In general the smooth weight can have Mellin zeros. For example, $v(y)=wt(y)-2^{-1}wt(y/2)$ is nonzero and smooth with positive lower support bound, but $\mathcal M v(s)=(1-2^{s-1})M(s)$ vanishes at $s=1$. A quotient by one fixed weight transform is defined where that transform is nonzero. The continuation of the original ray-class series and its nonvanishing at one use the weight family and the separate Euler argument in the [ray-class chapter](18-ray-class-l-nonvanishing.md). The prime selector and its density applications are in the [cyclotomic crossing chapter](18-chebotarev-cyclotomic-crossing.md).

## Lean declarations and reading boundary

The fixed A2 archive by Levent Alpöge with Claude has joined SHA-256`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The table uses`E` for`AdelicLatticeProofs/ExistsEntireMellinSmoothedDirichletSum.lean` and`I` for the adjacent`IdealCharacterLSeriesContinuation.lean`. File digests and Mathlib locators are in the [source register](../sources/SOURCES.md#ch18-smoothed-mellin-entire-sources). All six declarations in the target file were read. The names in the first column are in`GlobalTheory.SmoothedSumMellin`.

| Declaration and lines | Mathematical role and direct consumer |
|---|---|
|`weight_bound`, file`E:9–26` | Bounds the weight by an inverse square from the supremum on its support.`continuousOn_sum` calls it at 49. |
|`weight_mellinConvergent`,`E:28–43` | Eventual vanishing at both ends supplies the two strict exponents for Mathlib's convergence criterion.`exists_entire_mellin` passes the result to`mellin_sum` at 239. |
|`continuousOn_sum`,`E:45–74` | Sums the inverse-square majorant locally on $t>t_0/2$, with a separate zero-coefficient branch. The main theorem calls it at 174 to obtain local integrability. |
|`integral_norm_comp`,`E:76–100` | Uses $\lvert t^{s-1}\rvert=t^{\Re s-1}$ and positive dilation. The real Jacobian combines with the kernel power to give $n^{-\Re s}$.`mellin_sum` calls it at 126. |
|`mellin_sum`,`E:102–151` | Checks integrability termwise, sums the norm integrals at 118–131, then exchanges sum and integral and computes the complex dilation at 138–151. The main theorem calls it at 238–239. |
|`exists_entire_mellin`,`E:153–245` | Constructs the cutoff and regularized sum at 157–159, proves local integrability and the endpoint estimates at 160–210, calls the convergence and differentiation suppliers at 211–219, then constructs $Z$ and recovers the endpoint integral at 220–245. The direct external call is`GlobalTheory.idealCharacter_LSeries_continuation` at`I:186–192`. |

**The actual specialization.** At`I:152–178`, the ideal-count supplier gives countability and $\sigma>1$ summability. The consumer obtains $N_i\ge1$ on active indices from $X(0)=0$ and the norm-zero characterization. At`I:179–192`, the weight is the same $w$ throughout and the main coefficient is $\kappa\sum_c X(b_c)^{-1}$. The consumer passes`hκ b hbij hbm` as the estimate for every order. This is the named`smoothedSum_main_term_representatives` input at`I:150–151`. Its production and the coprime choice at`I:154–159` are inherited from Chapter 17. The representative comparison and quotient cover at`I:193–238` retain the earlier ray-class chapter's reading and proof.

**Mathlib suppliers.** David Loeffler's Mellin module supplies the convergence and differentiation criteria, the scale change and the explicit cutoff transform. Its differentiation proof uses a neighborhood with strict exponent margins and a logarithmic derivative majorant. The uniformly dominated series, absolute-integral exchange and positive-real change of variables are library inputs. The source register locates their use and records the reading scope. The conditional theorem and examples are the book's exposition. Independent mathematical review and Lean kernel replay of this companion are pending.
