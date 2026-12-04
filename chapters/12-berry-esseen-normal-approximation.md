# The Berry–Esseen bound for independent sums

**Chapter 12 · P12 probability companion · [Expository]**

## Motivation

How large can the error in a normal approximation be at a given sample size? The answer depends on the probability of crossing a threshold, so we measure the largest error over all thresholds, including jumps of a lattice distribution. The [iid lesson](12-iid-central-limit-theorem.md) and the [independent-array lesson](12-lindeberg-central-limit-theorem.md) compare characteristic functions at each fixed frequency. Here the frequency window grows as the total normalized third absolute moment decreases. We derive an error bound that holds for a single finite sum.

The characteristic-function convention is $\phi_U(t)=\mathbb E e^{itU}$. Write $\Phi$ for the standard normal distribution function and $Z$ for a standard normal variable. The [Gaussian kernel lemma](12-characteristic-functions-and-levy-continuity.md#lemma-the-gaussian-kernel) gives $\phi_Z(t)=e^{-t^2/2}$.

## Two worked examples

### 1. Symmetric signs and a lattice jump

Let $X_1,\ldots,X_n$ be independent signs, each taking $-1,1$ with probability $1/2$. The total variance is $s^2=n$. The largest share of that variance is $1/n$, while the normalized sum of absolute third moments is $\rho=n/n^{3/2}=1/\sqrt n$. For even $n$, symmetry gives the exact threshold error
$$
\mathbb P\left(\frac{\sum_j X_j}{\sqrt n}\le0\right)-\Phi(0)
=\frac12\,2^{-n}\binom{n}{n/2}.
$$
Indeed, the central atom consists of sign assignments with exactly $n/2$ plus signs. For a lower bound without asymptotics, Chebyshev puts at least $3/4$ of the mass of the unscaled sum in $[-2\sqrt n,2\sqrt n]$. The lattice spacing is $2$, so this interval contains at most $2\sqrt n+1\le3\sqrt n$ possible values. The middle binomial coefficient is maximal, by the ratio $(n-k)/(k+1)$ of consecutive coefficients. The central mass is thus at least $1/(4\sqrt n)$ and the error at zero is at least $\rho/8$. The order of the bound proved below is attained on this family.

With unequal weights $X_j=w_j\varepsilon_j$, where $\varepsilon_j$ are independent symmetric signs, the two quantities are
$$
\rho=\frac{\sum_j |w_j|^3}{(\sum_j w_j^2)^{3/2}},
\qquad
\max_j\frac{\operatorname{Var}X_j}{s^2}=\frac{\max_j w_j^2}{\sum_j w_j^2}.
$$
For weights $1,2,0$ they are $9/(5\sqrt5)$ and $4/5$. A zero weight can be deleted. Each signed third moment is zero even when the lattice error is positive.

### 2. Sparse Bernoulli trials with the same variance shares

Take $n\ge2$ independent Bernoulli variables $B_j$ with success probability $p$, put $q=1-p$, and let $X_j=B_j-p$. These variables take $q$ with probability $p$ and $-p$ with probability $q$. Thus
$$
\mathbb E X_j^2=pq,\qquad
\mathbb E|X_j|^3=pq(p^2+q^2),\qquad
\rho=\frac{p^2+q^2}{\sqrt{npq}}.
$$
Every variance share is again $1/n$. At $p=1/n$ we get $\rho=(p^2+q^2)/\sqrt q\to 1$. The standardized sum has an atom of mass $q^n$ at $-np/\sqrt{npq}$, because a row with zero successes lands there. For any distribution function $F$ with a jump of size $m$ and any continuous $G$, the two differences $F(x)-G(x)$ and $F(x-)-G(x)$ at that jump differ by $m$. Since the second difference is a left limit, $\sup_y|F(y)-G(y)|\ge m/2$. Here the error is at least $q^n/2\ge e^{-2}/2$: integrate $1/(1-u)\le1/(1-p)$ over $0\le u\le p$ to get $\log(1-p)\ge-p/(1-p)$ and use $np=1$, $q\ge1/2$.

The common variance share $1/n$ gives no bound tending to zero for both examples. In the sparse case the two outcomes have very different magnitudes and probabilities. Their absolute third moments charge the rare positive spike, and the bound need not be small.

## Definitions and statement

For distribution functions $F$ and $G$, the **Kolmogorov distance** is $d_K(F,G)=\sup_{x\in\mathbb R}|F(x)-G(x)|$. We use $F_U(x)=\mathbb P(U\le x)$ and also write $d_K(U,Z)=d_K(F_U,\Phi)$. This definition tests closed left half-lines and includes their endpoints even for discrete laws.

Let $X_1,\ldots,X_n$ be independent real variables with $\mathbb E X_j=0$ and $\mathbb E|X_j|^3<\infty$. Put
$$
s^2=\sum_{j=1}^n\mathbb E X_j^2>0,\qquad
Y_j=X_j/s,\qquad W=\sum_{j=1}^n Y_j,\qquad
a_j=\mathbb E Y_j^2,\quad b_j=\mathbb E|Y_j|^3.
$$
Independence and centering eliminate the mixed second moments. Consequently $\operatorname{Var}W=\sum_j a_j=1$. The factor
$$
\rho=\sum_j b_j=\frac{\sum_j\mathbb E|X_j|^3}{s^3}
$$
is unchanged by a common positive scaling of the summands. Hölder gives $a_j^{3/2}\le b_j$, so $\rho>0$.

**Berry–Esseen theorem [Expository].** Under these hypotheses,
$$
d_K(W,Z)\le \min(1,100\rho).
$$
The constant is universal and the factors and cutoff yielding it are given below. For iid summands with variance $\sigma^2>0$, the factor is $\mathbb E|X_1|^3/(\sigma^3\sqrt n)$.

## Lemma 1. Esseen smoothing with a compact frequency window

**[Expository]** Suppose $U,V$ have finite first absolute moments and $G=F_V$ is Lipschitz with constant $M$. For every $T>0$,
$$
d_K(F_U,G)
\le \frac{1}{\pi}\int_{-T}^T
      \frac{|\phi_U(t)-\phi_V(t)|}{|t|}\,dt+\frac{32M}{T}.
$$

**Proof.** We construct the smoothing density and prove both estimates needed for the inequality.

**The kernel.** Put $K(u)=(1-\cos u)/(\pi u^2)$ for $u\ne0$ and $K(0)=1/(2\pi)$. Direct integration of $(1-t)\cos(tu)$ over $[0,1]$ gives
$$
K(u)=\frac{1}{2\pi}\int_{-1}^1(1-|t|)e^{-itu}\,dt
$$
at nonzero $u$ and at zero by direct evaluation. The kernel is nonnegative, bounded at zero, and $K(u)\le2/(\pi u^2)$ away from zero, so it is integrable. To check its mass, multiply the identity by $e^{-\epsilon u^2/2}$ for $\epsilon>0$ and integrate in $u$. Fubini applies to the finite triangular weight times the integrable Gaussian. The Gaussian transform gives
$$
\int_{\mathbb R}e^{-\epsilon u^2/2}K(u)\,du
=\frac{1}{\sqrt{2\pi\epsilon}}\int_{-1}^1(1-|t|)e^{-t^2/(2\epsilon)}\,dt.
$$
With $t=\sqrt{\epsilon}\,v$, the right side tends to one by dominated convergence against the standard normal density. The left side tends to $\int K$. Thus $K_T(u)=T K(Tu)$ is a probability density with the representation
$$
K_T(u)=\frac{1}{2\pi}\int_{-T}^T(1-|t|/T)e^{-itu}\,dt .
$$
The tail bound is
$$
p_T=\int_{|u|>8/T}K_T(u)\,du
=\int_{|v|>8}K(v)\,dv\le\frac{1}{2\pi}<\frac14.
$$

**The smoothed difference.** Let $H=F_U-G$ and $D=\sup|H|$. For any integrable real $U$,
$$
\int_{\mathbb R}\left|\mathbf 1_{\{U\le y\}}-\mathbf 1_{\{0\le y\}}\right|dy=|U|.
$$
Taking expectations and applying this identity to both variables gives $\|H\|_1\le\mathbb E|U|+\mathbb E|V|$. Our Fourier integral has the positive phase. For $t\ne0$, integration of the indicator difference for $U=u$ equals $(1-e^{itu})/(it)$, whether $u$ is positive or negative. Fubini is justified by the same first-moment bound and yields
$$
\int_{\mathbb R} e^{ity}H(y)\,dy
=\frac{\phi_V(t)-\phi_U(t)}{it}.
$$
The quotient in modulus is bounded near zero by $\mathbb E|U|+\mathbb E|V|$, using $|e^{itv}-1|\le |tv|$. Convolving $H$ with $K_T$ and substituting the kernel representation gives, with absolute Fubini justified by $\|H\|_1<\infty$ and the finite frequency interval,
$$
(H*K_T)(x)
=\frac1{2\pi}\int_{-T}^T(1-|t|/T)e^{-itx}
              \frac{\phi_V(t)-\phi_U(t)}{it}\,dt .
$$
The value at $t=0$ may be filled in arbitrarily. If $D_T=\sup_x|(H*K_T)(x)|$, then
$$
D_T\le\frac1{2\pi}\int_{-T}^T
\frac{|\phi_U(t)-\phi_V(t)|}{|t|}\,dt .
$$
This computation uses the first moments of the original laws. It does not require a first moment of $K_T$.

**Recovering the extremes.** Set $h=8/T$. If $|u|\le h$, then $x+h-u$ lies in $[x,x+2h]$. Monotonicity of $F_U$ and the Lipschitz estimate for $G$ give $H(x+h-u)\ge H(x)-2Mh$. On the complementary kernel tail, $H\ge-D$. Integrating gives
$$
(H*K_T)(x+h)\ge (1-p_T)(H(x)-2Mh)-p_T D.
$$
For the negative side use $x-h-u\in[x-2h,x]$ on the same central interval. Then $H(x-h-u)\le H(x)+2Mh$, and the tail obeys $H\le D$. In particular,
$$
-(H*K_T)(x-h)\ge (1-p_T)(-H(x)-2Mh)-p_T D.
$$
For every $x$, both right sides are bounded above by $D_T$. Taking the supremum over the two signs gives $(1-2p_T)D\le D_T+2(1-p_T)Mh$. This argument includes jumps and does not require a maximizer. Since $p_T<1/4$, we obtain $D\le2D_T+4Mh$. Substitution proves the lemma. $\square$

## Lemma 2. Third-order control of one factor

**[Expository]** For real $u$, the integral remainder after the quadratic terms is
$$
r(u)=e^{iu}-1-iu+\frac{u^2}{2}
=\frac{(iu)^3}{2}\int_0^1(1-v)^2 e^{ivu}\,dv ,
\qquad |r(u)|\le\frac{|u|^3}{6}.
$$
Indeed, for $f(v)=e^{iuv}$, integrate $f'''$ successively over $0\le v\le w\le z\le1$ after taking out $f(0)$, $f'(0)$ and $f''(0)/2$ by the fundamental theorem of calculus. At fixed $v$ the remaining two-dimensional volume is $(1-v)^2/2$. Integrating this weight gives $1/6$. This works for negative and positive $u$ with the same bound.

Let $Y$ be centered with $a=\mathbb E Y^2$ and $b=\mathbb E|Y|^3<\infty$. Denote $f(t)=\phi_Y(t)$ and $g(t)=e^{-at^2/2}$. We show
$$
|f(t)-g(t)|\le \tfrac12 b|t|^3,\qquad
|f(t)|,\ |g(t)|\le \exp\bigl(-at^2/2+(2/3)b|t|^3\bigr).
$$

**Local comparison.** Substituting $u=tY$ and taking expectations yields $|f(t)-(1-at^2/2)|\le b|t|^3/6$. To compare $g$, apply the same bound to $\sqrt a\,Z$, whose third absolute moment is $a^{3/2}\mathbb E|Z|^3$. Direct integration gives $\mathbb E|Z|^3=4/\sqrt{2\pi}<2$, by substituting $w=x^2/2$ in the integral over $x>0$ and using $\int_0^\infty w e^{-w}dw=1$. Hölder gives $a^{3/2}\le b$, so the two remainders sum to at most $b|t|^3/2$.

**Modulus bound.** Take an independent copy $Y'$ of $Y$. Since the characteristic function of $Y-Y'$ is $|f(t)|^2$, it equals $\mathbb E\cos(t(Y-Y'))$. The real part of the remainder estimate yields
$$
|f(t)|^2\le 1-at^2+\tfrac16\mathbb E|Y-Y'|^3\,|t|^3
          \le 1-at^2+\tfrac43 b|t|^3.
$$
Here $\mathbb E(Y-Y')^2=2a$, and convexity gives $(|Y|+|Y'|)^3\le4(|Y|^3+|Y'|^3)$. Apply $1+x\le e^x$ and take square roots to get the asserted exponent. The estimate for $g$ follows from $b\ge0$. Symmetrization here bounds the modulus of an individual factor. The complex comparison of $f$ and $g$ retained the phase of the original, possibly asymmetric law. $\square$

## Lemma 3. Product comparison on the cutoff interval

**[Expository]** Assume $\rho\le1/4$ and take $T=3/(16\rho)$. For $|t|\le T$,
$$
|\phi_W(t)-e^{-t^2/2}|\le \frac{\rho}{2}|t|^3 e^{-t^2/8}.
$$

**Proof.** The [finite independent-sum identity](12-iid-central-limit-theorem.md#lemma-independence-and-the-product-of-transforms) gives $\phi_W=\prod_j f_j$ with $f_j=\phi_{Y_j}$. Put $g_j(t)=e^{-a_jt^2/2}$, so $\prod_j g_j=e^{-t^2/2}$. Replacing factors in order gives the exact identity
$$
\prod_{k=1}^n f_k-\prod_{k=1}^n g_k
=\sum_{j=1}^n(f_j-g_j)
              \left(\prod_{k<j}f_k\right)\left(\prod_{k>j}g_k\right),
$$
because the $j$th term is the difference between the products with the first $j$ and first $j-1$ factors chosen from $f$. Empty products are one.

Hölder gives $a_j\le b_j^{2/3}\le\rho^{2/3}\le1/2$. In each summand the product excluding $j$ has modulus at most
$$
\exp\left(-\tfrac{t^2}{2}(1-a_j)+\tfrac23|t|^3\sum_{k<j}b_k\right)
\le \exp\left(-t^2/4+\tfrac23 |t|^3\rho\right).
$$
Thus losing one variance still leaves at least half the variance in the other factors. The cutoff gives $(2/3)|t|\rho\le1/8$, so this bound is at most $e^{-t^2/8}$. Multiply by the local bound $b_j|t|^3/2$ and sum over $j$. At $t=0$, both products equal one. $\square$

## Proof of the Berry–Esseen theorem

**[Expository]** When $\rho>1/4$, the distance is at most one and hence at most $100\rho$. Otherwise apply Lemma 1 to $U=W$ and $V=Z$, both integrable, with $M=(2\pi)^{-1/2}$ by the Gaussian density. Use Lemma 3 throughout $[-T,T]$. The frequency contribution is bounded by
$$
\frac{1}{\pi}\int_{-T}^T \frac{\rho}{2}t^2 e^{-t^2/8}\,dt
\le \frac{\rho}{\pi}\int_0^\infty t^2 e^{-t^2/8}\,dt
=8M\rho .
$$
The integral equals $4\sqrt{2\pi}$ by $t=2v$ and integration by parts (or the unit second moment of the standard Gaussian). Extending this nonnegative majorant to infinity bounds its integral. The estimate on characteristic functions was used only up to $T$. The smoothing density has no frequencies beyond $T$ in its integral representation, and the entire cost of removing the smoothing is at most
$$
\frac{32M}{T}=\frac{512}{3}M\rho .
$$
The sum $(8+512/3)M\rho$ is less than $100\rho$ since $M<1/2$. The trivial bound of one is always available. $\square$

## Notes and hypothesis boundaries

**Centering, zero variance and unequal laws.** If the original variables have means $\mu_j$, subtract them before computing the moments in the theorem. When $a_j=0$, the nonnegative random variable $Y_j^2$ has zero expectation, so $Y_j=0$ almost surely, $b_j=0$, and both factors equal one. If every variance is zero the standardization by $s$ is undefined. The proof uses separate moments and separate Gaussian factors for each summand. It requires independence and allows different laws and positive or negative skew. The two inequalities in the smoothing proof control both signs of the distribution-function error.

**What the third moment pays for.** With a finite second moment the iid chapter gives the quadratic expansion with $o(t^2)$. The quantitative proof instead bounds $\mathbb E|r(tY)|$ by a finite constant times $|t|^3$. The pointwise limit $r(tY)/t^3\to-iY^3/6$ and Fatou's lemma show that if $\mathbb E|Y|^3=\infty$, then $\liminf_{t\to0,\ t\ne0}\mathbb E|r(tY)|/|t|^3=\infty$. The expectation of the absolute remainder is still finite for each fixed $t$ if the second moment is finite, by the bound $|r(tY)|\le 2+|tY|+t^2Y^2/2$. Cancellation in $\mathbb E r(tY)$ is a separate issue. The bound in terms of $\rho$ is vacuous when a third absolute moment is infinite. A Kolmogorov rate of order $n^{-1/2}$ does not follow from finite variance alone, even with a constant allowed to depend on the fixed iid law.

**A fixed-law boundary [Expository].** Let $R\ge1$ have density $\alpha r^{-\alpha-1}$ for $r\ge1$, with $\alpha=5/2$, and let $X=\varepsilon R$ with an independent symmetric sign. Direct integration gives $\mathbb E R^v=\alpha/(\alpha-v)$ for $0\le v<\alpha$, and divergence for $v\ge\alpha$. Thus $X$ is centered, has variance $\sigma^2=5$, and has infinite absolute third moment. For independent copies, the published iid theorem applies at scale $s_n=\sigma\sqrt n$.

To bound the Kolmogorov error from below, put $x_n=\sqrt{2\log n}$ for $n\ge2$, $S_n=\sum_{j=1}^n X_j$ and $p_n=\mathbb P(X>2s_nx_n)=\tfrac12(2s_nx_n)^{-5/2}$. The event
$$
A_j=\{X_j>2s_nx_n,\ S_n-X_j\ge -s_n x_n\}
$$
forces $S_n>s_n x_n$. Independence of $X_j$ and the other sum and Chebyshev give $\mathbb P(A_j)\ge p_n(1-x_n^{-2})$, since the variance of the other sum is at most $s_n^2$. For $j\ne k$, $\mathbb P(A_j\cap A_k)\le p_n^2$ by independence of the two large jumps. Inclusion–exclusion through the pair terms gives
$$
\mathbb P(S_n>s_nx_n)\ge np_n(1-x_n^{-2})-\tfrac12(np_n)^2.
$$
Explicitly, the pointwise inequality is $\mathbf 1_{\{m\ge1\}}\ge m-\binom m2$ for an event count $m$. Here $np_n=c_0 n^{-1/4}(\log n)^{-5/4}$ with $c_0=\tfrac12(2\sigma\sqrt2)^{-5/2}>0$. Since $x_n\to\infty$ and $np_n\to0$, the lower bound is at least $np_n/2$ for all sufficiently large $n$. The Gaussian tail is at most $e^{-x_n^2/2}=1/n$ by Markov applied to $e^{x_n Z}$, using $\mathbb E e^{x_n Z}=e^{x_n^2/2}$ by completing the square. This Gaussian tail is at most $np_n/4$ eventually. Evaluating at $x_n$ shows $d_K(S_n/s_n,Z)\ge np_n/4$ for all sufficiently large $n$, so $\sqrt n\,d_K(S_n/s_n,Z)\to\infty$. The limit is Gaussian and the error decays more slowly than $n^{-1/2}$.

**Exercises.** (1) For independent $X_1=\varepsilon$ and $X_2=2(B-1/4)$ with $B$ Bernoulli of parameter $1/4$, compute $s^2$ and $\rho$. The answers are $7/4$ and $31/(14\sqrt7)$, using the two-point calculation above. (2) Verify the constant budget with a general kernel radius $A>0$ such that $4/(\pi A)<1/2$. In the recovery step the factor of $D_T$ becomes $1/(1-2p_T)$, and the Lipschitz term is at most $2(1-p_T)MA/[T(1-2p_T)]$. This exhibits the competing effects of enlarging the spatial interval.

## Source and proof scope

**[Lean, read]** The pinned Mathlib definition of the characteristic function uses this positive phase. Its Taylor file obtains the moment polynomial by differentiating the Fourier integral and specializes to the second-order little-$o$ comparison used by the iid producer. The finite independent-sum product is proved by insertion and consumed by the iid rescaling lemma. The fixed A2 spectral construction produces one regular measure on a compact character space for a chosen vector and uses it in its isometry, almost-everywhere estimate and subsequent data. These are the source-level statements and calls linked below.

**[Expository]** The finite third-moment bound and the smoothing and cutoff proof above are classical mathematics. The pinned-source search did not locate a corresponding Berry–Esseen theorem. The A2 source reading concerns the fixed-vector measure. [Declaration links and classical references](../sources/SOURCES.md#ch12-berry-esseen-sources)

[Return to Chapter 12](12-galois-representations-and-local-langlands.md#124-lemmas-and-proofs).
