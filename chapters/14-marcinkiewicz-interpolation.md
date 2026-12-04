# Marcinkiewicz weak-type interpolation

## Motivation

A maximal average records the largest average of $|f|$ over a family of sets through each point. Taking the modulus of the input gives absolute homogeneity, and the triangle inequality for each average passes to the supremum. An endpoint estimate may tell us only how much of the output exceeds a given height. Marcinkiewicz interpolation turns two such estimates into an integral norm bound at every intermediate exponent in the diagonal case. Its proof uses a different decomposition of the same input at each output height. This companion follows the [strong-type Riesz–Thorin theorem](14-lp-interpolation.md). [Expository]

## Two calculations with maximal averages

**Example 1 (two atoms with different masses).** Give $a$ mass $1$ and $b$ mass $3$. Use the averaging sets $\{a\}$, $\{b\}$ and $\{a,b\}$. At each point take the maximum of the averages of $|f|$ over the sets containing that point. For $f=(u,v)$ the common average is $m=(|u|+3|v|)/4$, and the output is $Af=(\max(|u|,m),\max(|v|,m))$. The triangle inequality applies to each average before taking the maximum, and $A(cf)=|c|Af$. For $f=(4,-1)$ the output is $(4,7/4)$. At heights $0<\lambda<7/4$ the strict superlevel set has mass $4$. At $7/4\le\lambda<4$ it has mass $1$, and it is empty for $\lambda\ge4$. Thus $\sup_{\lambda>0}\lambda\,\mu\{Af>\lambda\}^{1/r}=\max(4,(7/4)4^{1/r})$ for $1\le r<\infty$. The supremum can come from heights approaching a jump from below. The squared $L^2$ output norm is $403/16$, whereas the squared input norm is $19$.

At height $2$ the input splits into $(4,0)$ and $(0,-1)$. Their outputs are $(4,1)$ and $(3/4,1)$. Their sum $(19/4,2)$ strictly dominates $Af$ at both points. For arbitrary $f$, if the common average exceeds $\lambda$, Hölder on the two weighted atoms gives $4\lambda^r\le |u|^r+3|v|^r$. If $m\le\lambda$, each point in the strict output superlevel set must itself have input modulus greater than $\lambda$. Summing the input powers over those points gives $\lambda^r\mu\{Af>\lambda\}\le |u|^r+3|v|^r$ in that case as well. In particular the weak endpoints $r=1,3$ both have constant $1$, attained in the supremum for constant inputs. The finite-endpoint theorem below then bounds the strong $L^2$ operator by $4$.

**Example 2 (an interval on the real line).** Use Lebesgue measure and take $M f(x)$ to be the supremum of $|I|^{-1}\int_I |f|$ over bounded open intervals $I$ containing $x$. The interval can place $x$ anywhere in its interior, so this is the noncentered Hardy–Littlewood maximal operator. For $f=\mathbf 1_{[0,1]}$, the output is $1$ on $[0,1]$. At the endpoints use intervals extending just beyond the endpoint to approach average $1$.

For $x>1$, an interval $(a,b)$ containing $x$ has $b>x$. If $a\le0$, its average is at most $1/x$. If $0<a<1$, the average is at most $(1-a)/(x-a)\le1/x$, by $x\ge1$. If $a\ge1$, the average is zero. Intervals $(0,x+\epsilon)$ show that the supremum is $1/x$. Reflection about $1/2$ gives $1/(1-x)$ for $x<0$. For $0<\lambda<1$ the output superlevel set is $(1-1/\lambda,1/\lambda)$, of length $2/\lambda-1$. For $\lambda\ge1$ it is empty. The supremum of height times length is $2$. For $1<p<\infty$ the two tails and the unit interval give
$$
 \|M\mathbf 1_{[0,1]}\|_p^p=1+2\int_1^\infty x^{-p}\,dx
 =1+\frac{2}{p-1}.
$$
At $p=1$ the same integral diverges, even though the input has $L^1$ norm $1$. This rules out a strong $(1,1)$ bound. We prove the weak $(1,1)$ bound for general input below.

## Definitions

Let $(X,\mathcal A,\mu)$ and $(Y,\mathcal B,\nu)$ be σ-finite measure spaces. We use complex scalar measurable representatives, with equality almost everywhere, and the ordinary integral norm $\|f\|_r=(\int |f|^r)^{1/r}$ for $1\le r<\infty$. At $r=\infty$ we use the essential supremum. Write $L^0$ for the space of classes of measurable functions finite almost everywhere. All indicator cuts of an input class by its own modulus are independent of the representative as classes.

For an output $h$ let $d_h(\lambda)=\nu\{y:|h(y)|>\lambda\}$ for $\lambda>0$. This nonincreasing function allows infinite values. The weak $L^r$ size is $\|h\|_{r,\infty}=\sup_{\lambda>0}\lambda\,d_h(\lambda)^{1/r}$ for $1\le r<\infty$. A weak-type $(r,r)$ estimate with constant $A$ is $\|Tf\|_{r,\infty}\le A\|f\|_r$ on the specified endpoint. Equivalently,
$$
 d_{Tf}(\lambda)\le A^r\lambda^{-r}\|f\|_r^r \qquad(\lambda>0).
$$
Strong $(r,r)$ means $\|Tf\|_r\le A\|f\|_r$. It implies the weak estimate by integrating $|Tf|^r\ge\lambda^r$ on the strict superlevel set. Both estimates are invariant under changing representatives.

The sum $L^{p_0}(X)+L^{p_1}(X)$ consists of the classes in $L^0(X)$ which can be written as the sum of one class from each endpoint. On a vector space of such classes, a map $T$ into $L^0(Y)$ is sublinear here if $|T(f+g)|\le |Tf|+|Tg|$ and $|T(cf)|=|c|\,|Tf|$ almost everywhere for each pair $f,g$ and scalar $c$. All hypotheses will refer to a single map on the sum, so its endpoint restrictions agree as classes on the intersection. This includes the usual nonnegative sublinear maps, such as the maximal operators above.

## Lemmas

**Lemma 1 (layer-cake formula for powers).** For a measurable $h$ and $0<r<\infty$, the following equality holds in the extended nonnegative reals.
$$
 \int_Y |h(y)|^r\,d\nu(y)
 =r\int_0^\infty \lambda^{r-1}d_h(\lambda)\,d\lambda .
$$

**Proof.** Use the strict superlevel indicator from the [layer-set lemma](12-compact-metric-portmanteau.md#distance-and-layer-set-lemmas), now weighted by $r\lambda^{r-1}$. The set $\{(y,\lambda):0<\lambda<|h(y)|\}$ is product measurable by comparison of the two measurable coordinates. At fixed $y$ the integral of the weighted indicator is $\int_0^{|h(y)|}r\lambda^{r-1}\,d\lambda=|h(y)|^r$, also for zero and with the extended value at infinity. At fixed $\lambda$ it is $r\lambda^{r-1}d_h(\lambda)$. Tonelli gives the equality before any finiteness conclusion. $\square$

**Lemma 2 (one split, two endpoint spaces).** For $1\le p_0<p<p_1<\infty$, $f\in L^p(X)$ and $s>0$, put
$$
 f_{>s}=f\mathbf 1_{\{|f|>s\}},\qquad f_{\le s}=f\mathbf 1_{\{|f|\le s\}}.
$$
Then $f=f_{>s}+f_{\le s}$ in $L^0(X)$ and
$$
 \|f_{>s}\|_{p_0}^{p_0}\le s^{p_0-p}\|f\|_p^p,\qquad
 \|f_{\le s}\|_{p_1}^{p_1}\le s^{p_1-p}\|f\|_p^p.
$$
For $p_1=\infty$, the second bound becomes $\|f_{\le s}\|_\infty\le s$.

**Proof.** On the high block, $|f|^{p_0-p}\le s^{p_0-p}$. On the low block, $|f|^{p_1-p}\le s^{p_1-p}$. Multiply by $|f|^p$ and integrate on the respective blocks. The infinite endpoint bound is pointwise on the low block. The decomposition uses complementary measurable sets, with the equality level assigned to the low block. Hence every intermediate $f$ already belongs to the sum on which $T$ acts. $\square$

**Lemma 3 (output distributions and differences).** For $f,g$ in the common domain and $u,v>0$,
$$
 d_{T(f+g)}(u+v)\le d_{Tf}(u)+d_{Tg}(v),\qquad
 \bigl||Tf|-|Tg|\bigr|\le |T(f-g)| \quad\text{a.e.}
$$

**Proof.** Outside the null set for subadditivity, if $|Tf|\le u$ and $|Tg|\le v$, then $|T(f+g)|\le u+v$. Taking measures of the resulting superlevel inclusion proves the first inequality. For the second, use $f=g+(f-g)$, then $g=f+(g-f)$ and $|T(g-f)|=|T(f-g)|$. Each inequality is a statement about fixed inputs and hence about classes. In particular the argument for a varying threshold needs no common pointwise exceptional set over uncountably many thresholds. $\square$

## Proof of the finite-endpoint theorem

**Theorem (diagonal Marcinkiewicz interpolation).** Let $1\le p_0<p<p_1<\infty$, and let $T:L^{p_0}(X)+L^{p_1}(X)\to L^0(Y)$ be sublinear on the σ-finite spaces above. Suppose its endpoint restrictions have weak types $(p_0,p_0)$ and $(p_1,p_1)$ with finite nonnegative constants $A_0,A_1$. Define $\theta$ by $1/p=(1-\theta)/p_0+\theta/p_1$. Then $T$ has strong type $(p,p)$ with
$$
 \|Tf\|_p \le
 2\left(\frac{p}{p-p_0}+\frac{p}{p_1-p}\right)^{1/p}
 A_0^{1-\theta}A_1^\theta\|f\|_p .
$$
For an endpoint constant of zero the bound is zero.

**Proof.** Take any $f\in L^p(X)$. Lemma 2 places it in the domain of the given $T$. Choose $a>0$ and, for each $\lambda>0$, use the same split $f=f_{>a\lambda}+f_{\le a\lambda}$ for the two endpoint estimates. Lemma 3 with $u=v=\lambda$ gives
$$
 d_{Tf}(2\lambda)
 \le A_0^{p_0}\lambda^{-p_0}\int_{\{|f|>a\lambda\}}|f|^{p_0}\,d\mu
  +A_1^{p_1}\lambda^{-p_1}\int_{\{|f|\le a\lambda\}}|f|^{p_1}\,d\mu .
$$
Layer cake, with output threshold $2\lambda$, gives $\|Tf\|_p^p=2^p p\int_0^\infty\lambda^{p-1}d_{Tf}(2\lambda)\,d\lambda$. Multiply the last bound by $\lambda^{p-1}$ and integrate. Each nonnegative input integrand is jointly measurable since the cuts compare the measurable functions $|f(x)|$ and $a\lambda$. By Tonelli the two integrals, before the factors $2^p p A_j^{p_j}$, are
$$
 \begin{aligned}
 \int_{\{|f|>0\}} |f|^{p_0}\int_0^{|f|/a}\lambda^{p-p_0-1}\,d\lambda\,d\mu
   &=\frac{a^{p_0-p}}{p-p_0}\|f\|_p^p,\\
 \int_{\{|f|>0\}} |f|^{p_1}\int_{|f|/a}^\infty\lambda^{p-p_1-1}\,d\lambda\,d\mu
   &=\frac{a^{p_1-p}}{p_1-p}\|f\|_p^p .
 \end{aligned}
$$
At an input zero the original integrands are zero at every positive height. The first primitive converges at zero because $p-p_0>0$. The second converges at infinity because $p-p_1<0$. Including or excluding the single threshold $|f|/a$ leaves the one-variable integral unchanged. Thus for every $a>0$ we have
$$
 \|Tf\|_p^p\le 2^p p\left(
  \frac{A_0^{p_0}a^{p_0-p}}{p-p_0}
 +\frac{A_1^{p_1}a^{p_1-p}}{p_1-p}\right)\|f\|_p^p .
$$
This already proves finiteness on the original class. If both constants are positive, choose $a=(A_0^{p_0}/A_1^{p_1})^{1/(p_1-p_0)}$. The two numerators then both equal $A_0^{p(1-\theta)}A_1^{p\theta}$, since $p\theta=p_1(p-p_0)/(p_1-p_0)$ and $p(1-\theta)=p_0(p_1-p)/(p_1-p_0)$. Take the $p$-th root. If $A_0=0$ take $a\downarrow0$, and if $A_1=0$ take $a\uparrow\infty$. The remaining term tends to zero in each case, including when both constants vanish. $\square$

**Identification with the original operator.** The proof acts on $Tf$ itself, using endpoint restrictions of the same map. There is also a norm extension description. Let $\mathcal S$ consist of simple classes with finite-measure nonzero sets. These lie in both endpoints and are dense in $L^p$ by [Chapter 14 simple-class density](14-masullos-trace-formula-route.md#144231-finite-measure-simple-functions-in-lp). If $C$ is the theorem's bound, Lemma 3 gives $\||Tf|-|Tg|\|_p\le C\|f-g\|_p$ for all $f,g\in L^p$. For $s_n\in\mathcal S$ with $s_n\to f$ in $L^p$, this proves $|Ts_n|\to |Tf|$ in $L^p(Y)$. On the core the same bound and completeness would already give a unique continuous extension of the modulus map. The displayed convergence identifies that extension with the modulus of the originally given output. For nonnegative $T$ this is the extension of $T$ itself. For a signed or complex output these hypotheses control the modulus, and the assertion about $Tf$ is the strong bound on the original map. Sublinearity in modulus does not in general make $Tf_n$ converge to $Tf$ with its phase.

## Proof with a bounded upper endpoint

**Proposition.** Let $1\le r<p<\infty$. On the same σ-finite spaces let $T:L^r(X)+L^\infty(X)\to L^0(Y)$ be sublinear with weak type $(r,r)$ of constant $A$ and $\|Tg\|_\infty\le B\|g\|_\infty$. Then
$$
 \|Tf\|_p^p\le\frac{p\,2^p}{p-r} A^r B^{p-r}\|f\|_p^p .
$$

**Proof.** By Lemma 2, every $f\in L^p$ belongs to the given sum. If $B>0$, put $a=1/B$. For $\lambda>0$ the low part in the split at $a\lambda$ has output modulus at most $Ba\lambda=\lambda$ almost everywhere. Thus Lemma 3 gives
$$
 d_{Tf}(2\lambda)\le A^r\lambda^{-r}\int_{\{|f|>a\lambda\}}|f|^r\,d\mu .
$$
With Lemma 1 at threshold $2\lambda$, interchange the nonnegative integrals by Tonelli on the measurable set $\{(x,\lambda):0<\lambda<|f(x)|/a\}$. For each $x$ with $|f(x)|>0$ the inner integral is $\int_0^{|f(x)|/a}\lambda^{p-r-1}\,d\lambda=(|f(x)|/a)^{p-r}/(p-r)$. At input zeros the integrand contributes zero. The resulting bound is $2^p p A^r a^{r-p}\|f\|_p^p/(p-r)$, which is the claim. If $B=0$ the low part has zero output and the same computation applies for every $a>0$. Letting $a\to\infty$ gives zero. The case $A=0$ is included. As above, the bound applies to $Tf$ on the original domain, and Lemma 3 gives convergence of the simple-core images in modulus to $|Tf|$. $\square$

## Proof of the maximal estimates on the line

Every class in $L^1(\mathbb R)+L^\infty(\mathbb R)$ is locally integrable, since both summands are integrable on each bounded interval. For each such interval the average of $|f|$ depends only on the input class. For a locally integrable representative the strict superlevel set $\{Mf>\lambda\}$ is the union of the bounded open intervals whose averages exceed $\lambda$. Hence it is open, and $Mf$ is measurable, provisionally with values in $[0,\infty]$. Taking the supremum of the triangle inequalities for the averages gives subadditivity, and each average scales with the modulus of the scalar. If $g\in L^\infty$, every average is at most $\|g\|_\infty$, giving the strong $(\infty,\infty)$ bound of constant $1$.

**Weak $(1,1)$.** Let $f\in L^1(\mathbb R)$ and $\lambda>0$. Take any compact $K$ in the open superlevel set. At each of its points choose an interval containing the point with average strictly greater than $\lambda$. Compactness gives a finite subcover. From this finite family select an interval of largest length, discard the rest that intersect it, and repeat on the remaining family. The selected intervals $J$ are pairwise disjoint. Any discarded interval $I$ intersects the corresponding selected $J$ and has $|I|\le |J|$. If $c_J$ is the center of $J$, a point $z\in I\cap J$ satisfies $|z-c_J|<|J|/2$. Every $x\in I$ then has $|x-c_J|\le |x-z|+|z-c_J|<3|J|/2$. So $I$ is contained in the interval with the same center as $J$ and triple its length, which also covers $J$. Consequently,
$$
 |K|\le 3\sum_J |J|
 \le \frac{3}{\lambda}\sum_J\int_J|f|
 \le \frac{3}{\lambda}\|f\|_1 .
$$
Lebesgue inner regularity on open sets gives the same estimate for $|\{Mf>\lambda\}|$, also if the superlevel set was initially allowed to have infinite measure. The estimate as $\lambda$ grows gives $Mf<\infty$ almost everywhere for $f\in L^1$. For a sum $f_0+f_1$ with $f_0\in L^1$ and $f_1\in L^\infty$, the original maximal function is bounded by $Mf_0+\|f_1\|_\infty$, hence again finite almost everywhere. This supplies the stated sublinear class map on the whole sum.

**Strong $(p,p)$.** Apply the bounded-upper-endpoint proposition with $r=1$, $A=3$ and $B=1$. For every $1<p<\infty$,
$$
 \|Mf\|_p\le 2\left(\frac{3p}{p-1}\right)^{1/p}\|f\|_p .
$$
This is the bound for the interval supremum on every $L^p$ class. In particular $Ms_n\to Mf$ in $L^p$ for simple approximants, by the identification above. The explicit interval calculation shows both the finite weak $L^1$ size and the divergent strong $L^1$ norm at the lower endpoint.

## Notes

The [Hilbert transform companion](14-hilbert-transform.md#strong-bounds) applies the finite-endpoint theorem to the common linear map on $L^1+L^2$. The [maximal truncation companion](14-maximal-hilbert-transform.md) uses the noncentered interval bounds above to control the singular cutoff family.

**Classical sources.** Marcinkiewicz announced the interpolation theorem on the unit interval in *Sur l’interpolation d’opérations* (1939), pp. 1272–1273. Zygmund’s 1956 paper gives a proof. Hardy and Littlewood’s original maximal theorem uses the one-sided average in §8, p. 92 of their 1930 paper. Grafakos presents the modern diagonal theorem and the noncentered maximal estimates on pp. 33–35 and 88–89 of *Classical Fourier Analysis*, third edition. [Source ledger](../sources/SOURCES.md#ch14-marcinkiewicz-sources)

**Why the same operator matters.** The superlevel inclusion compares the output of the sum to the two outputs of its parts. This requires one sublinearity inequality across the two endpoint domains. Two unrelated weak estimates give no such inequality. Even if two sublinear maps agree on the intersection, the formula $Tf=T_0 f_0+T_1 f_1$ requires justification. For example the two restrictions of $T(f)=|f|$ agree on the intersection, but a nonzero $h$ in that intersection gives the decomposition $0=h+(-h)$ with sum of outputs $2|h|$. The sum-space hypothesis gives the common map directly.

**The integrability gain.** A single weak $(p,p)$ estimate inserted in the $p$-layer integral leaves a factor $d\lambda/\lambda$. The two complementary input cuts replace that divergent integral by two convergent power integrals at each nonzero input value. The lower and upper gaps in the exponent determine the two denominators.

**Young's inequality and the scope of this companion.** For a fixed scalar kernel $k\in L^1$, the [Young bound](14-young-convolution.md#youngs-inequality) already gives $\|k*f\|_r\le\|k\|_1\|f\|_r$ for every $1\le r\le\infty$, on the convolution classes defined there. It implies weak endpoint bounds by the distribution estimate above. The maximal operator instead takes a supremum over interval averages, so its weak $(1,1)$ estimate here comes from the interval selection. A2's operators use the existing [Bochner $L^2$ construction and representative identities](14-masullos-trace-formula-route.md#bochner-production-of-convolution-and-its-representatives). This classical [Expository] lesson supplies no new arithmetic input to the original convolution chain. [Source map](../sources/SOURCES.md#ch14-marcinkiewicz-sources)
