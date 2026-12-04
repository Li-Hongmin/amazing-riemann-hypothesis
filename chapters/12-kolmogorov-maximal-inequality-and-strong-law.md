# Kolmogorov’s maximal inequality and the strong law

**Chapter 12 · Probability companion · [Expository]**

## Motivation

Suppose the same experiment is repeated independently and the outcome costs $X_j$ on trial $j$. The sample average after $n$ trials is $\overline X_n=(X_1+\cdots+X_n)/n$. A small probability of error at each prescribed large $n$ tells us about that particular average. The strong law asks about a whole sequence of averages recorded in one run. It says that with probability one, each positive error tolerance is exceeded only finitely many times.

Chebyshev’s inequality gives $\mathbb P(|\overline X_n-b|\ge t)\le \sigma^2/(nt^2)$ when the common mean is $b$ and the common variance is $\sigma^2$. The harmonic series prevents us from summing this bound over all $n$. At the times $n=2^m$ it is summable. To recover the intervening times we need a single bound for the largest centered fluctuation anywhere in a block. Kolmogorov’s inequality provides that bound at the same variance cost as the bound at the end of the block.

## Two worked examples

In both examples let $T_n=\sum_{j=1}^n(X_j-b)$ and put $N=2^m$ for $m\ge0$. The estimates use Chebyshev at $N$ and the maximal inequality proved below for the next $N$ centered trials. Define $D_m(t)=\{|T_N|\ge tN\}$ and $H_m(t)=\{\max_{1\le r\le N}|T_{N+r}-T_N|\ge tN\}$. Outside their union, $|T_n|/n<2t$ throughout $N\le n<2N$, by adding the two bounds and using $n\ge N$.

### Bernoulli trials with success probability one quarter

Let $X_j=1$ with probability $1/4$ and $X_j=0$ with probability $3/4$. Then $b=1/4$, $\mathbb E X_j^2=1/4$, and $\sigma^2=3/16$. In particular the sample average is the observed success frequency. For every $n\ge1$ and $t>0$,
$$
\mathbb P(|\overline X_n-1/4|\ge t)\le \frac{3}{16nt^2}.
$$
The variance of either centered sum of $N$ trials is $3N/16$. With $t=1/8$ each of $D_m(t)$ and $H_m(t)$ has probability at most $12\cdot2^{-m}$. Since $\sum_{m\ge M}2^{-m}=2^{1-M}$, the sum of the bounds for the two families together is $48\cdot2^{-M}$. Thus
$$
\mathbb P\bigl(\exists n\ge 2^M:\ |\overline X_n-1/4|\ge 1/4\bigr)
\le \min\{1,48\cdot2^{-M}\}.
$$
For general $t>0$ the same two geometric series have combined tail at most $3\cdot2^{-M}/(4t^2)$, at error tolerance $2t$.

### An asymmetric three-point law

Take independent trials with the following common law.

| Outcome $x$ | $-1$ | $2$ | $5$ |
|---|---:|---:|---:|
| $\mathbb P(X_j=x)$ | $1/2$ | $1/3$ | $1/6$ |
| Centered outcome $x-b$ | $-2$ | $1$ | $4$ |

Here $b=-1/2+2/3+5/6=1$. The centered second moment is $4/2+1/3+16/6=5$, so $\sigma^2=5$. Chebyshev gives $\mathbb P(|\overline X_n-1|\ge t)\le 5/(nt^2)$. At $t=1/2$, each of $D_m(t)$ and $H_m(t)$ has probability at most $20\cdot2^{-m}$, because the block variance is $5\cdot2^m$ and the squared threshold is $2^{2m}/4$. The combined sum from $M$ onward is $80\cdot2^{-M}$. It follows that
$$
\mathbb P\bigl(\exists n\ge 2^M:\ |\overline X_n-1|\ge 1\bigr)
\le \min\{1,80\cdot2^{-M}\}.
$$
For general $t>0$ the combined tail bound is $20\cdot2^{-M}/t^2$ at tolerance $2t$. Centering was essential to the calculation. The centered values are still asymmetric. The path with first three observations $(5,-1,-1)$ has centered sums $(4,2,0)$ and probability $(1/6)(1/2)^2=1/24$. At threshold $3$ it contributes to the maximum event even though its terminal sum is zero.

## Definitions

Fix a probability space $(\Omega,\mathcal F,\mathbb P)$, so that $\mathbb P(\Omega)=1$. A real random variable is a measurable map to $\mathbb R$ with its Borel sigma algebra. Its law is the pushforward $\mathcal L(X)=X_{\#}\mathbb P$. Expectation is integration against $\mathbb P$. Square integrability means $\mathbb E|X|^2<\infty$ and implies integrability by Cauchy–Schwarz applied with the constant $1$. For such $X$,
$$
\operatorname{Var}(X)=\mathbb E[(X-\mathbb E X)^2]
=\mathbb E X^2-(\mathbb E X)^2.
$$
The second equality follows by expanding the square and using $\mathbb E1=1$.

Independence of a family means that for every finite collection of distinct indices, probabilities of simultaneous Borel coordinate tests are products of the individual probabilities. Equivalently, every such finite joint law is the product of the coordinate laws. The two probability measures agree on Borel rectangles, which form an intersection-stable generating family. The abbreviation *iid* means independent with identical one-variable laws. Measurable transformations of disjoint finite groups of independent coordinates are independent, since their joint law is the pushforward of the corresponding product law. In particular, centering each coordinate by its mean preserves independence.

Almost sure convergence $Z_n\to Z$ means that outside one measurable null set, $Z_n(\omega)\to Z(\omega)$. The countable expression for the event of convergence records the order of the quantifiers.
$$
\mathbb P\biggl(\bigcap_{q=1}^{\infty}\ \bigcup_{N=1}^{\infty}\
\bigcap_{n\ge N}\{|Z_n-Z|<1/q\}\biggr)=1.
$$
Convergence in probability means $\mathbb P(|Z_n-Z|\ge t)\to0$ for every $t>0$. Convergence in distribution means $\mathcal L(Z_n)\Rightarrow\mathcal L(Z)$, where weak convergence is defined by integration against every bounded continuous real test. Only the laws enter this third definition. The first two compare variables defined on a common probability space. [Real-line weak convergence](12-real-line-tightness.md#definitions)

## Lemmas

### Variance and a bound at a single time

For independent centered square-integrable real variables $Y_1,\ldots,Y_N$, write $S_k=\sum_{j=1}^kY_j$ and $S_0=0$. Then
$$
\mathbb E S_N^2=\operatorname{Var}(S_N)=\sum_{j=1}^N\mathbb E Y_j^2,
\qquad
\mathbb P(|S_N|\ge a)\le \frac{\mathbb E S_N^2}{a^2}\quad(a>0).
$$
Indeed, the products in the square expansion are integrable by Cauchy–Schwarz. Independence and integration under the product law give $\mathbb E(Y_iY_j)=\mathbb EY_i\,\mathbb EY_j=0$ when $i\ne j$. For the inequality, integrate $a^2\mathbf 1_{\{|S_N|\ge a\}}\le S_N^2$. Pairwise independence suffices for this variance calculation.

### Kolmogorov’s maximal inequality

Under the same hypotheses, for every $a>0$,
$$
\mathbb P\!\left(\max_{1\le k\le N}|S_k|\ge a\right)
\le \frac{1}{a^2}\sum_{j=1}^N\mathbb E Y_j^2.
$$
**Proof.** For each $1\le k\le N$ let
$$
A_k=\{|S_k|\ge a\}\cap\bigcap_{1\le j<k}\{|S_j|<a\}.
$$
These events are measurable in $\sigma(Y_1,\ldots,Y_k)$, since each $S_j$ for $j\le k$ is a Borel function of those coordinates. They are pairwise disjoint. A path in the maximum event has a least crossing index, so the union of the $A_k$ is exactly that event, including paths that first reach equality.

Put $R_k=S_N-S_k$. For $k<N$, $R_k$ is a function of the future coordinates $Y_{k+1},\ldots,Y_N$, whereas $\mathbf 1_{A_k}S_k$ is a Borel function of the first $k$. The product joint law gives independence of these two functions. Both are square integrable. Thus their product is integrable and Fubini with their product law gives
$$
\mathbb E[\mathbf 1_{A_k}S_kR_k]
=\mathbb E[\mathbf 1_{A_k}S_k]\,\mathbb E R_k=0,
$$
because $R_k$ is a sum of centered variables. At $k=N$ the remainder is zero and the same identity holds. This step uses independence of the two blocks, including the past event inside the product.

Now expand $S_N^2=(S_k+R_k)^2$ on $A_k$. The mixed term integrates to zero and the remaining future square is nonnegative. Hence $\mathbb E[\mathbf 1_{A_k}S_N^2]\ge\mathbb E[\mathbf 1_{A_k}S_k^2]\ge a^2\mathbb P(A_k)$. Since the events are disjoint, the sum of the left sides is at most $\mathbb E S_N^2$. Substitute the variance identity and divide by $a^2$. [Kolmogoroff, §2, Satz I](https://gdz.sub.uni-goettingen.de/id/PPN235181684_0099?tify=%7B%22pages%22%3A%5B314%2C315%5D%7D) · [Durrett, Theorem 2.5.5](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=92)

### Borel–Cantelli

Let $(E_m)_{m\ge0}$ be measurable events. If $\sum_m\mathbb P(E_m)<\infty$, then $\mathbb P(E_m\text{ infinitely often})=0$. Indeed the event of infinitely many occurrences is $\bigcap_M\bigcup_{m\ge M}E_m$. Its probability is at most $\sum_{m\ge M}\mathbb P(E_m)$ for each $M$, which tends to zero. The first lemma requires summability alone.

For independent events with $\sum_m\mathbb P(E_m)=\infty$, infinitely many occur with probability one. For fixed $M\le L$, independence gives
$$
\mathbb P\!\left(\bigcap_{m=M}^L E_m^c\right)
=\prod_{m=M}^L(1-\mathbb P(E_m))
\le \exp\!\left(-\sum_{m=M}^L\mathbb P(E_m)\right).
$$
Continuity from above as $L\to\infty$ gives probability zero for no occurrence at or after $M$. A countable union over $M$ proves the claim. [Durrett, §2.3](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=76)

## Proof of the finite-variance iid strong law

**Theorem.** If $X_1,X_2,\ldots$ are iid real random variables with $\mathbb E|X_1|^2<\infty$, then $\overline X_n\to \mathbb E X_1$ almost surely.

Write $b=\mathbb E X_1$, $\sigma^2=\operatorname{Var}(X_1)$ and $T_n=\sum_{j=1}^n(X_j-b)$. The centered variables have common second moment $\sigma^2$. For $m\ge0$ put $N_m=2^m$, and let $D_m(t)$ and $H_m(t)$ be the endpoint and block events of the examples, now with $N=N_m$. The one-time and maximal bounds respectively give
$$
\mathbb P(D_m(t))\le\frac{\sigma^2}{t^2\,2^m},
\qquad
\mathbb P(H_m(t))\le\frac{\sigma^2}{t^2\,2^m}.
$$
In the second bound apply Kolmogorov’s inequality to the $N_m$ centered variables numbered $N_m+1$ through $2N_m$, with threshold $tN_m$. Their terminal variance is $N_m\sigma^2$. The union events have total probability sum at most $4\sigma^2/t^2$. For fixed $t>0$, Borel–Cantelli gives a full-measure set on which both estimates $|T_{N_m}|<tN_m$ and $\max_{1\le r\le N_m}|T_{N_m+r}-T_{N_m}|<tN_m$ hold for all sufficiently large $m$.

Intersect these full-measure sets for $t=1/q$, $q\ge1$. Fix $\omega$ in the resulting full-measure set and choose $q$ so that $2/q$ is smaller than the desired error. For every sufficiently large integer $n$, take the unique $m$ with $N_m\le n<2N_m$. This $m$ tends to infinity with $n$. The bound for the block includes $r=n-N_m$ when $r>0$, and the increment is zero at $r=0$. Therefore
$$
|\overline X_n(\omega)-b|
=\frac{|T_n(\omega)|}{n}
\le \frac{|T_{N_m}(\omega)|+|T_n(\omega)-T_{N_m}(\omega)|}{N_m}
<\frac{2}{q}.
$$
This proves convergence over all positive integers, including the case $\sigma^2=0$. Summing the same bounds from $m=M$ gives the quantitative statement
$$
\mathbb P\bigl(\exists n\ge 2^M:\ |\overline X_n-b|\ge 2t\bigr)
\le \min\!\left\{1,\frac{4\sigma^2}{t^2\,2^M}\right\}.
$$

## Notes

**Cauchy samples.** Give each $X_j$ the standard Cauchy density $1/(\pi(1+x^2))$, with the trials independent. The integral of $|x|$ diverges, since $\int_1^R x/(1+x^2)\,dx=\tfrac12\log((1+R^2)/2)$. By symmetry both one-sided contributions to the mean diverge.

The standard Cauchy transform in the positive-phase convention is $e^{-|t|}$, as computed in Durrett’s Example 3.3.16. Independence and Fubini now give $\mathbb E e^{it\overline X_n}=(e^{-|t|/n})^n=e^{-|t|}$. Published characteristic-function uniqueness identifies the law of every $\overline X_n$ as standard Cauchy. In particular $\mathbb P(|\overline X_n|\ge1)=1/2$ by integrating the density. The sample means converge in distribution to the Cauchy law and cannot converge in probability to any constant. Indeed such convergence would force convergence in distribution to a point mass. [Durrett, Example 3.3.16 and Exercise 3.3.6](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=139) · [Published uniqueness theorem](12-characteristic-functions-and-levy-continuity.md#theorem-the-characteristic-function-determines-the-probability)

In fact the Cauchy averages almost surely have no finite limit, even a random one. For $n\ge1$,
$$
\mathbb P(|X_n|>n)
=\frac2\pi\int_n^\infty\frac{dx}{1+x^2}
\ge\frac2\pi\,\frac{n}{1+4n^2}\ge\frac{2}{5\pi n}.
$$
These events are independent, so the second Borel–Cantelli lemma gives $|X_n|/n>1$ infinitely often almost surely. On any path on which the averages had a finite limit, the identity $X_n/n=\overline X_n-(n-1)\overline X_{n-1}/n$ would imply $X_n/n\to0$. The two path properties are incompatible.

**Three kinds of convergence.** Almost sure convergence implies convergence in probability by dominated convergence applied to $\mathbf 1_{\{|Z_n-Z|\ge t\}}$. Convergence in probability implies convergence in distribution. To see this, every subsequence has a further subsequence $(Z_{n_j})$ with $\mathbb P(|Z_{n_j}-Z|\ge 1/j)\le2^{-j}$. The first Borel–Cantelli lemma gives almost sure convergence on that subsequence. Bounded convergence for each bounded continuous test gives convergence of its expectations there. If any test failed to converge on the original sequence, a subsequence whose test expectations stay a positive distance from the limit would contradict this further-subsequence property. The reverse implications fail in general. Independent Bernoulli variables of success probabilities $1/n$ converge to zero in probability and take the value $1$ infinitely often almost surely by the second Borel–Cantelli lemma. If $Z$ takes $-1$ and $1$ with equal probabilities, the constant sequence $Z_n=-Z$ converges to $Z$ in distribution while $|Z_n-Z|=2$ everywhere.

**Moment hypothesis.** A finite second moment suffices for the variance and maximal-inequality proof given here. The real iid strong law holds already under $\mathbb E|X_1|<\infty$. The community Mathlib development, following Etemadi, uses pairwise independence, truncation, geometric subsequences and a monotonicity argument for nonnegative sums. It also treats integrable Banach-valued variables. In this lesson the maximal inequality supplies the block control for centered real sums of either sign. [Durrett, Theorem 2.4.1](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=84) · [Pinned Mathlib proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/StrongLaw.lean#L572-L631)

**One measure for the path assertions. [Lean, read]** In the A2 spectral construction, Gelfand representation gives a compact Hausdorff character space. The vector functional yields a finite regular Borel measure $\nu$ there. Testing the constant $1$ gives $\nu(S)=\|v\|^2$ for the chosen vector $v$, so a unit vector gives a probability. The spectral isometry and the cutoff argument use the same $\nu$. The cutoff argument turns a vanishing nonnegative integral into an assertion almost everywhere for that measure. In this lesson $\mathbb P$ is fixed from the outset, the coordinate maps are real-valued, and countable null unions put the full sequence on a common set of paths. The real-line tightness and compact-probability companions concern pushforward laws or other probability measures viewed through their integrals. Their weak limits describe distributions. The strong law above uses independence and summability on the underlying space to control paths. [Declaration and literature sources](../sources/SOURCES.md#ch12-strong-law-sources) · [Real-line tightness](12-real-line-tightness.md) · [Compact probability](12-weak-sequential-compactness-of-probabilities.md)
