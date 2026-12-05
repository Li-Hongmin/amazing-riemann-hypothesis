# Hoeffding, Bernstein and Chernoff bounds for independent sums

**Chapter 12 · P14 probability companion · [Expository] except where a passage is marked [Lean, read] or [Cited]**

## Motivation

The strong law says that the average of a thousand fair coin flips is close to $1/2$. A sampling plan or a uniform law of large numbers needs a number instead: how small is the probability that a thousand flips deviate from $500$ heads by fifty or more? Chebyshev's inequality gives $250/2500=0.1$. The exact binomial tail is less than $0.002$. The gap is explained by exponential moments. If every summand is bounded, its moment-generating function is controlled by a Gaussian one, and independence multiplies these controls. Exponential Markov then gives a bound that decays like $e^{-ct^2/n}$. [The strong law](12-kolmogorov-maximal-inequality-and-strong-law.md#proof-of-the-finite-variance-iid-strong-law)

This page proves the three classical forms of that idea for independent sums. Hoeffding's bound uses only the ranges of the summands. Bernstein's bound uses their variances and a moment growth condition, and it is far stronger when the variance is small compared with the squared range. Chernoff's bound keeps the exact Bernoulli moment-generating function and has the relative entropy as its exponent. That exponent is the Cramér rate, so it cannot be improved. [Cramér's theorem for bounded iid means](12-cramer-large-deviations-for-bounded-iid-means.md)

The martingale versions are already in the book. The bounded-differences companion proves Hoeffding's lemma conditionally by an exponential chord and applies it to martingales (Azuma–Hoeffding and McDiarmid). Freedman's companion controls martingales by predictable variance. Here we use independence, which gives a different proof of the lemma, the moment form of Bernstein's inequality, the relative-entropy form, and sampling without replacement. The last section states exactly which version the symmetrization proof of a uniform law of large numbers uses. [Bounded martingale differences](12-exponential-tails-for-bounded-martingale-differences.md) · [Freedman's inequality](12-freedman-predictable-variance.md)

## Worked examples

The three examples use the theorems proved below. The numbers are reproduced by the check script in the run record. Exact binomial tails are computed in rational arithmetic and then rounded.

### Example 1. A thousand fair coin flips

Let $S$ count heads in $n=1000$ independent fair flips and consider the event $S-500\ge 50$, that is, at least $550$ heads.

- **Exact.** $\mathbb P(S\ge550)=2^{-1000}\sum_{k=550}^{1000}\binom{1000}{k}\approx 8.653\times10^{-4}$.
- **Hoeffding (Theorem 2).** Each flip lies in $[0,1]$, so $\sum(b_i-a_i)^2=1000$ and the bound is $\exp(-2\cdot50^2/1000)=e^{-5}\approx 6.738\times10^{-3}$.
- **Bernstein (Corollary 3.1).** The centered flips satisfy $X_i-1/2\le 1/2$ and have variance $1/4$. With $v=250$ and $b=1/2$ the bound is $\exp\bigl(-2500/(2(250+25/3))\bigr)\approx 7.917\times10^{-3}$.
- **Chernoff, relative-entropy form (Theorem 4).** With $a=0.55$ and $p=1/2$, $D(a\Vert p)=0.55\log1.1+0.45\log0.9\approx0.0050084$, and the bound is $e^{-1000D(a\Vert p)}\approx 6.682\times10^{-3}$.
- **Chernoff, multiplicative form (Theorem 4(c)).** With $\mu=500$ and $\delta=0.1$ the bound is $\exp(-500[(1.1)\log1.1-0.1])\approx 8.887\times10^{-2}$.

So $\text{exact}<\text{relative entropy}<\text{Hoeffding}<\text{Bernstein}<\text{multiplicative}$. The relative-entropy bound is at most the Hoeffding bound because $D(a\Vert p)\ge2(a-p)^2$ (Theorem 4(b)). For fair coins the variance $1/4$ already equals the largest variance possible on $[0,1]$, so Bernstein gains nothing and loses the term $bt/3$. The multiplicative form replaces $1-p+pe^\lambda$ by $e^{p(e^\lambda-1)}$, which is a poor approximation when $p=1/2$. The two-sided event $|S-500|\ge50$ has probability about $1.731\times10^{-3}$, and twice each one-sided bound applies to it.

### Example 2. Cauchy summands: the hypotheses cannot be dropped

Let $X_1,X_2,\dots$ be independent standard Cauchy variables, with density $1/(\pi(1+x^2))$ and characteristic function $e^{-\lvert u\rvert}$. The characteristic function of $\bar X_n=(X_1+\dots+X_n)/n$ is $(e^{-\lvert u\rvert/n})^n=e^{-\lvert u\rvert}$, so $\bar X_n$ is again standard Cauchy for every $n$. This stability is the boundary example of the iid CLT companion. Hence [Cauchy stability](12-iid-central-limit-theorem.md)
$$
\mathbb P(\lvert\bar X_n\rvert\ge1)=1-\tfrac{2}{\pi}\arctan 1=\tfrac12\qquad\text{for every }n .
$$
No bound of the form $C e^{-\kappa n}$ with fixed $C,\kappa>0$ can hold. For $n=1000$ and $\kappa=0.01$, already $2e^{-10}\approx9\times10^{-5}<1/2$. Every hypothesis used below fails. The variables are unbounded (Theorem 2). $\mathbb E X_1^2=\infty$, and $\mathbb E(X_1)_+^q=\infty$ for every $q\ge1$ (Theorem 3). $\mathbb E e^{\lambda X_1}=\infty$ for every $\lambda\ne0$, so Chernoff's method has nothing to optimize. The mean does not exist, so there is no centering at all.

Truncation shows that the range enters quantitatively, not only qualitatively. The truncated variables $X_i\mathbf 1_{\{\lvert X_i\rvert\le M\}}$ are symmetric with range length $2M$. Theorem 2 gives $\mathbb P(\lvert\text{truncated mean}\rvert\ge1)\le2\exp(-n/(2M^2))$. This is valid for each $M$ but useless as $M\to\infty$, and there is no single $M$ that captures all the Cauchy mass. Hoeffding records a one-sided version of the same phenomenon. If the summands are only nonnegative with finite means, Markov's bound $\mu/(\mu+t)$ for the mean exceeding $\mu+t$ cannot be improved: put all the mass of one summand on $0$ and $n(\mu+t)$, and set the others to $0$. [Hoeffding 1963, footnote 4, p. 15](../sources/SOURCES.md#ch12-hoeffding-bernstein-sources)

### Example 3. Rare successes: Bernstein beats Hoeffding by five orders of magnitude

Let $X_1,\dots,X_{10000}$ be independent Bernoulli variables with success probability $p=10^{-3}$, so $S=\sum X_i$ has mean $\mu=10$. Consider $S\ge30$, a deviation $t=20$.

- **Exact.** $\mathbb P(S\ge30)\approx2.462\times10^{-7}$.
- **Hoeffding.** The ranges are $[0,1]$ and $\sum(b_i-a_i)^2=10^4$, so the bound is $\exp(-2\cdot400/10^4)=e^{-0.08}\approx0.923$. It is nearly trivial.
- **Bernstein.** The centered variables satisfy $X_i-p\le b=1-p=0.999$, and $v=np(1-p)=9.99$. The bound is $\exp\bigl(-400/(2(9.99+0.999\cdot20/3))\bigr)\approx6.071\times10^{-6}$.
- **Chernoff.** The multiplicative form with $\delta=2$ gives $(e^2/27)^{10}\approx2.356\times10^{-6}$. The relative-entropy form with $a=0.003$ gives $e^{-10^4D(0.003\Vert0.001)}\approx2.310\times10^{-6}$.

Hoeffding only sees the range length $1$, so its exponent is $2t^2/n$ whatever the variance. Bernstein sees $v\approx10$ in place of the range bound $n/4=2500$. Its exponent $t^2/(2(v+bt/3))\approx12.0$ is $150$ times Hoeffding's $0.08$, and the ratio of the two bounds exceeds $1.5\times10^{5}$. Bernstein is better precisely when $v+bt/3<\sum_i(b_i-a_i)^2/4$. Here $16.65<2500$. In this Poisson regime the two Chernoff forms nearly agree, because $1-p+pe^\lambda$ and $e^{p(e^\lambda-1)}$ differ only at second order in $p$.

## Definitions and conventions

All random variables are real and live on a probability space $(\Omega,\mathcal F,\mathbb P)$. For an integrable $X$ and real $\lambda$ with $\mathbb E e^{\lambda X}<\infty$, write
$$
\psi_X(\lambda)=\log\mathbb E e^{\lambda(X-\mathbb EX)}
$$
for the centered log-moment-generating function. Independence of $X_1,\dots,X_n$ means that the joint law is the product of the marginal laws. For measurable $g_i$ with $g_i(X_i)$ integrable, independence gives $\mathbb E\prod g_i(X_i)=\prod\mathbb E g_i(X_i)$. In particular,
$$
\mathbb E e^{\lambda\sum_i(X_i-\mathbb EX_i)}=\prod_{i=1}^n\mathbb E e^{\lambda(X_i-\mathbb EX_i)}
$$
whenever each factor is finite. We use the **exponential Markov inequality** (Chernoff's bound): for $\lambda\ge0$ and real $t$,
$$
\mathbb P(Z\ge t)\le e^{-\lambda t}\,\mathbb E e^{\lambda Z}.
$$
It follows from Markov's inequality applied to $e^{\lambda Z}\ge e^{\lambda t}\mathbf 1_{\{Z\ge t\}}$.

For $0\le a\le1$ and $0<p<1$ the **Bernoulli relative entropy** is
$$
D(a\Vert p)=a\log\frac ap+(1-a)\log\frac{1-a}{1-p},
$$
with $0\log0=0$. Write $h(u)=(1+u)\log(1+u)-u$ for $u>-1$, extended by $h(-1)=1$.

## Lemma 1. Hoeffding's lemma, by the tilted variance

Let $a\le X\le b$ almost surely. Then for every real $\lambda$,
$$
\mathbb E e^{\lambda(X-\mathbb EX)}\le\exp\!\left(\frac{\lambda^2(b-a)^2}{8}\right).
$$
More precisely, $\psi_X$ is twice continuously differentiable with $\psi_X(0)=\psi_X'(0)=0$ and $0\le\psi_X''\le(b-a)^2/4$ everywhere. If $b>a$ and $\lambda\ne0$, the inequality is strict. The constant $1/8$ is optimal: for a fair sign on $\{-1,1\}$, $\psi''(0)=1=(b-a)^2/4$, so $\psi(\lambda)/\lambda^2\to1/2=(b-a)^2/8$ as $\lambda\to0$.

**Proof.** Put $m=\mathbb EX$ and $Y=X-m$, so that $Y\in[a',b']=[a-m,b-m]$ almost surely, with $b'-a'=b-a$ and $\mathbb EY=0$. The function $M(\lambda)=\mathbb E e^{\lambda Y}$ lies between $e^{-\lvert\lambda\rvert K}$ and $e^{\lvert\lambda\rvert K}$, where $K=\max(\lvert a'\rvert,\lvert b'\rvert)$, so $\psi=\log M$ is finite. For each $\lambda$ the tilted law
$$
\mathbb P_\lambda(A)=\mathbb E\bigl[e^{\lambda Y-\psi(\lambda)}\mathbf 1_A\bigr]
$$
is a probability measure equivalent to $\mathbb P$. The dominated-convergence argument of Lemma 1 in the Cramér companion applies verbatim to the bounded variable $Y$. It gives $\psi\in C^2$ with [Cramér, Lemma 1](12-cramer-large-deviations-for-bounded-iid-means.md#lemma-1-tilting-the-law-and-differentiating-the-log-moment)
$$
\psi'(\lambda)=\mathbb E_\lambda Y,\qquad \psi''(\lambda)=\operatorname{Var}_\lambda(Y)=\mathbb E_\lambda\bigl(Y-\mathbb E_\lambda Y\bigr)^2 .
$$
That lemma's nondegeneracy assumption is used there only for the strict positivity of $\psi''$, which we do not need. At $\lambda=0$ we get $\psi(0)=0$ and $\psi'(0)=\mathbb EY=0$.

*Variance on an interval (Popoviciu).* Let $Q$ be a probability measure under which $a'\le Y\le b'$ almost surely, and let $c=(a'+b')/2$. The mean minimizes the expected squared distance, and $\lvert Y-c\rvert\le(b'-a')/2$. Hence
$$
\operatorname{Var}_Q(Y)\le\mathbb E_Q(Y-c)^2\le\frac{(b'-a')^2}{4}.
$$
Equality throughout forces $\lvert Y-c\rvert=(b'-a')/2$ almost surely and $\mathbb E_QY=c$, that is, $Q$ gives mass $1/2$ to each endpoint. Since $\mathbb P_\lambda$ is equivalent to $\mathbb P$, the bound applies to $Q=\mathbb P_\lambda$ and gives $\psi''(\lambda)\le(b-a)^2/4$ for every $\lambda$.

*Taylor's formula.* With the integral remainder,
$$
\psi(\lambda)=\psi(0)+\lambda\psi'(0)+\lambda^2\int_0^1(1-s)\,\psi''(s\lambda)\,ds
\le\lambda^2\cdot\frac{(b-a)^2}{4}\cdot\frac12 .
$$
Exponentiating gives the lemma.

*Strictness.* Let $b>a$ and $\lambda\ne0$. If $Y=0$ almost surely, then $\psi(\lambda)=0<\lambda^2(b-a)^2/8$. Otherwise suppose $\psi''(s\lambda)=(b-a)^2/4$ for two parameters $u=s\lambda\ne u'=s'\lambda$. By the equality case both $\mathbb P_u$ and $\mathbb P_{u'}$ are the law giving mass $1/2$ to each of $a'$ and $b'$. But $d\mathbb P_u/d\mathbb P_{u'}$ is proportional to $e^{(u-u')Y}$, which takes different values at $a'$ and $b'$. So equality holds for at most one $s\in[0,1]$. The continuous function $\psi''(s\lambda)$ is therefore strictly below $(b-a)^2/4$ on a nonempty open subset of $[0,1]$, and the integral above is strictly smaller. $\square$

**Remarks.** (i) The pinned Mathlib proof of `ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero` is exactly this argument. It uses the Lagrange form of Taylor's theorem on the cumulant-generating function, the identification of its second derivative with the tilted variance, and Popoviciu's bound applied under the tilted measure. It then extends to $t<0$ by passing to $-X$. [Lean, read] [Fixed declarations](../sources/SOURCES.md#ch12-hoeffding-bernstein-sources)

(ii) The bounded-differences companion proves the same inequality conditionally on a sub-$\sigma$-algebra, with a different argument. There, the exponential chord through the two endpoints reduces the lemma to the two-point function $\log(1-p+pe^u)-pu$, whose second derivative is a Bernoulli variance $q(1-q)\le1/4$. That is Hoeffding's original route, (4.12)–(4.16) on p. 22. The tilted proof here needs no chord, and it identifies the extremal law. Taking the trivial $\sigma$-algebra in that companion's range-length lemma gives Lemma 1 again. [Conditional range-length lemma](12-exponential-tails-for-bounded-martingale-differences.md#lemma-the-bound-from-a-conditional-range-length)

## Theorem 2. Hoeffding's inequality

Let $X_1,\dots,X_n$ be independent with $a_i\le X_i\le b_i$ almost surely. Put
$$
S=\sum_{i=1}^n(X_i-\mathbb EX_i),\qquad L=\sum_{i=1}^n(b_i-a_i)^2 .
$$
If $L>0$, then for every $t\ge0$,
$$
\mathbb P(S\ge t)\le e^{-2t^2/L},\qquad \mathbb P(S\le -t)\le e^{-2t^2/L},\qquad \mathbb P(\lvert S\rvert\ge t)\le 2e^{-2t^2/L}.
$$
If $L=0$, then $S=0$ almost surely. With a common range $[a,b]$ and $\bar X=\frac1n\sum X_i$, the first bound reads $\mathbb P(\bar X-\mathbb E\bar X\ge s)\le\exp(-2ns^2/(b-a)^2)$ for $s\ge0$.

**Proof.** If $L=0$, each $X_i$ is almost surely constant. Let $L>0$ and $\lambda\ge0$. Each $e^{\lambda(X_i-\mathbb EX_i)}$ is bounded. By independence and Lemma 1,
$$
\mathbb E e^{\lambda S}=\prod_{i=1}^n\mathbb E e^{\lambda(X_i-\mathbb EX_i)}\le\exp\!\left(\frac{\lambda^2L}{8}\right).
$$
Exponential Markov gives $\mathbb P(S\ge t)\le\exp(-\lambda t+\lambda^2L/8)$. The exponent is minimized at $\lambda=4t/L$, where it equals $-4t^2/L+2t^2/L=-2t^2/L$. The variables $-X_i\in[-b_i,-a_i]$ have the same range lengths, which gives the lower tail. The two-sided bound is the union of the two events. $\square$

The constant $2$ cannot be raised for all laws. For fair signs $\pm1$ the CLT gives $\mathbb P(S\ge x\sqrt n)\to1-\Phi(x)$, while the bound is $e^{-x^2/2}$. Since $\log(1-\Phi(x))\sim-x^2/2$ as $x\to\infty$, a bound $e^{-2c\,t^2/L}$ with a fixed $c>1$ fails for a large fixed $x$ once $n$ is large. Hoeffding's Theorem 2 and (2.6) on p. 16 state the theorem, and BLM state it as Theorem 2.8 on p. 34. [Sources](../sources/SOURCES.md#ch12-hoeffding-bernstein-sources)

**Corollary 2.1 (sampling without replacement) [Cited].** Let $c_1,\dots,c_N$ be real numbers in $[a,b]$ and let $1\le n\le N$. Let $Y_1,\dots,Y_n$ be a uniform random sample *with* replacement from the list, so the $Y_j$ are iid uniform on the $N$ positions. Let $X_1,\dots,X_n$ be a uniform random sample *without* replacement. Hoeffding's Theorem 4 (§6, (6.2), p. 28) states that for every continuous convex $f$,
$$
\mathbb E f\Bigl(\sum_{j=1}^nX_j\Bigr)\le\mathbb E f\Bigl(\sum_{j=1}^nY_j\Bigr).
$$
Applying it to $f(x)=e^{\lambda x}$ inserts the without-replacement sum into the proof of Theorem 2 at the moment-generating-function step. Both sums have mean $n\bar c$, where $\bar c=\frac1N\sum c_k$. Hence
$$
\mathbb P\Bigl(\sum_{j=1}^n X_j-n\bar c\ge t\Bigr)\le e^{-2t^2/(n(b-a)^2)}\qquad(t\ge0),
$$
and similarly for the lower tail. Hoeffding proves Theorem 4 on pp. 28–29. Using his §5c, he writes the with-replacement expectation as a without-replacement expectation of an average $g^\ast$ of values of $f$. The coefficients in (6.6) are positive and do not depend on $f$. Taking $f\equiv1$ shows that they sum to one (6.8), and taking $f(x)=x$ shows that they reproduce the linear sum (6.9). Jensen's inequality then gives (6.2). We do not reproduce that combinatorial representation. The corollary is used here only as stated. [Sources](../sources/SOURCES.md#ch12-hoeffding-bernstein-sources)

*Hand check.* Take the population $\{0,0,1,1\}$ and $n=2$. Of the $12$ ordered pairs of distinct positions, $2$ give sum $0$, $8$ give sum $1$, and $2$ give sum $2$. Among the $16$ ordered pairs with repetition the counts are $4,8,4$. Hence
$$
\mathbb E e^{\lambda(Y_1+Y_2)}-\mathbb E e^{\lambda(X_1+X_2)}
=\frac{1+2e^\lambda+e^{2\lambda}}{4}-\frac{1+4e^\lambda+e^{2\lambda}}{6}
=\frac{(e^\lambda-1)^2}{12}\ge0,
$$
in agreement with Theorem 4 for every real $\lambda$. The tail $\mathbb P(\text{sum}=2)$ is $1/6$ without replacement and $1/4$ with replacement. Both lie below the common bound $e^{-2\cdot1^2/(2\cdot1)}=e^{-1}$ for the deviation $t=1$ above the mean $1$.

## Theorem 3. Bernstein's inequality under a moment condition

Let $X_1,\dots,X_n$ be independent with $\mathbb E X_i^2<\infty$. Suppose there are $v>0$ and $c>0$ such that
$$
\sum_{i=1}^n\mathbb E X_i^2\le v,\qquad
\sum_{i=1}^n\mathbb E\bigl[(X_i)_+^{\,q}\bigr]\le\frac{q!}{2}\,v\,c^{q-2}\quad\text{for all integers }q\ge3,
$$
where $x_+=\max(x,0)$. Let $S=\sum_i(X_i-\mathbb EX_i)$. Then for $0\le\lambda<1/c$,
$$
\log\mathbb E e^{\lambda S}\le\frac{v\lambda^2}{2(1-c\lambda)},
$$
and for every $t\ge0$,
$$
\mathbb P(S\ge t)\le\exp\!\left(-\frac{t^2}{2(v+ct)}\right).
$$
The variables need not be centered. The hypotheses concern the raw $X_i$, and only $S$ is centered. Applying the theorem to $-X_i$, with $(X_i)_-$ in place of $(X_i)_+$, bounds $\mathbb P(S\le-t)$.

**Proof.** Let $\varphi(u)=e^u-1-u\ge0$. *Step 1: a pointwise bound.* For $u\ge0$ the exponential series gives $\varphi(u)=u^2/2+\sum_{q\ge3}u^q/q!$. For $u\le0$ put $g(u)=u^2/2-\varphi(u)$. Then $g(0)=0$ and $g'(u)=1+u-e^u\le0$, so $g(u)\ge0$ for $u\le0$. Together, for every real $u$,
$$
\varphi(u)\le\frac{u^2}{2}+\sum_{q\ge3}\frac{(u_+)^q}{q!}.
$$

*Step 2: one summand.* Fix $0\le\lambda<1/c$ and apply Step 1 with $u=\lambda X_i$. All terms on the right are nonnegative, so monotone convergence allows term-by-term expectation:
$$
\mathbb E\varphi(\lambda X_i)\le\frac{\lambda^2\mathbb EX_i^2}{2}+\sum_{q\ge3}\frac{\lambda^q\,\mathbb E(X_i)_+^{q}}{q!}.
$$
Summing over $i$ and using the hypotheses,
$$
\sum_{i=1}^n\mathbb E\varphi(\lambda X_i)\le\frac v2\sum_{q\ge2}\lambda^qc^{q-2}=\frac{v\lambda^2}{2(1-c\lambda)}<\infty .
$$
In particular, $e^{\lambda X_i}=1+\lambda X_i+\varphi(\lambda X_i)$ is integrable, since $X_i\in L^2\subseteq L^1$. Using $1+y\le e^y$,
$$
\mathbb E e^{\lambda(X_i-\mathbb EX_i)}=e^{-\lambda\mathbb EX_i}\bigl(1+\lambda\mathbb EX_i+\mathbb E\varphi(\lambda X_i)\bigr)\le e^{\mathbb E\varphi(\lambda X_i)}.
$$

*Step 3: independence and Chernoff.* Multiply over $i$ to get the bound on $\log\mathbb Ee^{\lambda S}$. For $t>0$ take $\lambda=t/(v+ct)$, which lies in $(0,1/c)$. Then $1-c\lambda=v/(v+ct)$ and
$$
-\lambda t+\frac{v\lambda^2}{2(1-c\lambda)}=-\frac{t^2}{v+ct}+\frac{t^2}{2(v+ct)}=-\frac{t^2}{2(v+ct)} .
$$
For $t=0$ the bound is $1$. $\square$

This is Theorem 2.10 and Corollary 2.11 of Boucheron–Lugosi–Massart, pp. 36–37. They prove the sharper $\psi_S^\ast(t)\ge(v/c^2)h_1(ct/v)$ with $h_1(u)=1+u-\sqrt{1+2u}$, and the displayed form follows from $h_1(u)\ge u^2/(2(1+u))$. Our direct choice of $\lambda$ gives the same corollary with no further inequality. [Sources](../sources/SOURCES.md#ch12-hoeffding-bernstein-sources)

**Corollary 3.1 (classical Bernstein, bounded above).** If the $X_i$ are independent, $X_i\le b$ almost surely with $b>0$, and $v\ge\sum_i\mathbb EX_i^2>0$, then
$$
\mathbb P\Bigl(\sum_{i=1}^n(X_i-\mathbb EX_i)\ge t\Bigr)\le\exp\!\left(-\frac{t^2}{2(v+bt/3)}\right)\qquad(t\ge0).
$$
For centered $X_i$, $v$ is the sum of the variances.

**Proof.** For $q\ge3$ we have $0\le(X_i)_+\le b$, so $(X_i)_+^q\le b^{q-2}(X_i)_+^2\le b^{q-2}X_i^2$. Hence $\sum_i\mathbb E(X_i)_+^q\le b^{q-2}v$. The ratio $q!/(2\cdot3^{q-2})$ equals $1$ at $q=3$ and is multiplied by $(q+1)/3\ge1$ at each step, so $b^{q-2}\le\frac{q!}{2}(b/3)^{q-2}$. Theorem 3 applies with $c=b/3$. $\square$

This is the inequality that Hoeffding quotes as Bernstein's in (2.13), p. 17. He shows there that Bennett's bound $\exp(-(v/b^2)h(bt/v))$ is better. Freedman's companion proves Bennett's form, and through $h(u)\ge u^2/(2(1+u/3))$ also this one, for martingales with predictable variance bounded by $v$. For centered independent summands and deterministic $v$, that maximal statement contains Corollary 3.1. [Freedman's maximal tail bound](12-freedman-predictable-variance.md#theorem-freedmans-maximal-tail-bound)

**Corollary 3.2 (sub-exponential summands).** Suppose $\mathbb E e^{\lvert X_i\rvert/K}\le2$ for each $i$, with $K>0$. Then
$$
\mathbb P\Bigl(\sum_{i=1}^n(X_i-\mathbb EX_i)\ge t\Bigr)\le\exp\!\left(-\frac{t^2}{2(4nK^2+Kt)}\right)\qquad(t\ge0).
$$

**Proof.** From $x^q/(q!K^q)\le e^{x/K}$ for $x\ge0$ we get $\mathbb E\lvert X_i\rvert^q\le2\,q!\,K^q$ for every $q\ge1$. Take $v=4nK^2$ and $c=K$. Then $\sum\mathbb EX_i^2\le4nK^2=v$, and $\sum\mathbb E(X_i)_+^q\le2n\,q!\,K^q=\frac{q!}{2}vK^{q-2}$. $\square$

For small $t$ the exponent is of Gaussian type $t^2/(8nK^2)$. For large $t$ it is of exponential type $t/(2K)$. The Hanson–Wright companion proves the same local estimate $\log\mathbb Ee^{uZ}\le4u^2L^2$ on the window $\lvert u\rvert L\le1/2$ for centered summands with exponential Orlicz norm at most $L$, and uses it for the diagonal of a quadratic form. [Centered squares and Bernstein's MGF bound](12-hanson-wright.md#lemma-2-centered-squares-and-bernsteins-mgf-bound)

## Theorem 4. Chernoff bounds for sums in $[0,1]$

Let $X_1,\dots,X_n$ be independent with values in $[0,1]$. Let $p_i=\mathbb EX_i$, $\bar p=\frac1n\sum p_i$, $\mu=n\bar p$ and $S=\sum X_i$.

**(a) Relative-entropy form.** If $0<\bar p\le a<1$, then $\mathbb P(S\ge na)\le e^{-nD(a\Vert\bar p)}$. If $0<a\le\bar p<1$, then $\mathbb P(S\le na)\le e^{-nD(a\Vert\bar p)}$. At the endpoint, $\mathbb P(S\ge n)\le\bar p^{\,n}$.

**(b) Hoeffding from relative entropy.** $D(a\Vert p)\ge2(a-p)^2$, so (a) implies Theorem 2 for ranges $[0,1]$.

**(c) Multiplicative form.** If $\mu>0$, then for $\delta>0$ and for $0<\delta<1$ respectively,
$$
\mathbb P\bigl(S\ge(1+\delta)\mu\bigr)\le e^{-\mu h(\delta)}\le\exp\!\left(-\frac{\delta^2\mu}{2+2\delta/3}\right),
\qquad
\mathbb P\bigl(S\le(1-\delta)\mu\bigr)\le e^{-\mu h(-\delta)}\le e^{-\delta^2\mu/2}.
$$
In particular, $\mathbb P(S\ge(1+\delta)\mu)\le e^{-\delta^2\mu/3}$ for $0<\delta\le1$.

**Proof.** *Chord.* For $x\in[0,1]$ convexity gives $e^{\lambda x}\le(1-x)+xe^\lambda$. Taking expectations,
$$
\mathbb Ee^{\lambda X_i}\le1-p_i+p_ie^\lambda\qquad(\lambda\in\mathbb R),
$$
with equality for Bernoulli variables.

(a) Let $\lambda\ge0$. The arithmetic–geometric mean inequality gives $\prod_i(1-p_i+p_ie^\lambda)\le(1-\bar p+\bar pe^\lambda)^n$. By exponential Markov,
$$
\mathbb P(S\ge na)\le\bigl[e^{-\lambda a}(1-\bar p+\bar pe^\lambda)\bigr]^n .
$$
If $a=\bar p$ the claim is trivial. For $\bar p<a<1$ choose $e^\lambda=a(1-\bar p)/(\bar p(1-a))>1$. Then $1-\bar p+\bar pe^\lambda=(1-\bar p)/(1-a)$ and $e^{-\lambda a}=\bigl(\bar p(1-a)/(a(1-\bar p))\bigr)^a$. The bracket equals $(\bar p/a)^a\bigl((1-\bar p)/(1-a)\bigr)^{1-a}=e^{-D(a\Vert\bar p)}$. For the endpoint, $X_i\ge\mathbf 1_{\{X_i=1\}}$ gives $\mathbb P(X_i=1)\le p_i$, so $\mathbb P(S\ge n)=\prod_i\mathbb P(X_i=1)\le\prod_ip_i\le\bar p^{\,n}$. For the lower tail, apply the upper tail to $1-X_i$ at level $1-a$ and use $D(1-a\Vert1-\bar p)=D(a\Vert\bar p)$.

(b) Fix $p\in(0,1)$ and put $g(a)=D(a\Vert p)-2(a-p)^2$ on $(0,1)$. Then $g(p)=0$, $g'(a)=\log\frac ap-\log\frac{1-a}{1-p}-4(a-p)$, $g'(p)=0$, and $g''(a)=\frac1{a(1-a)}-4\ge0$. So $g\ge0$, and continuity extends this to $a\in\{0,1\}$. Then $e^{-nD(a\Vert\bar p)}\le e^{-2n(a-\bar p)^2}=e^{-2t^2/n}$ with $t=n(a-\bar p)$.

(c) From the chord and $1+y\le e^y$, $\mathbb Ee^{\lambda X_i}\le\exp(p_i(e^\lambda-1))$ for every real $\lambda$, so $\mathbb Ee^{\lambda S}\le\exp(\mu(e^\lambda-1))$. For the upper tail take $\lambda=\log(1+\delta)>0$. The exponent becomes $-\lambda(1+\delta)\mu+\mu\delta=-\mu h(\delta)$. For the lower tail apply exponential Markov to $-S$ with $\lambda'=-\log(1-\delta)>0$:
$$
\mathbb P(S\le(1-\delta)\mu)\le e^{\lambda'(1-\delta)\mu}\,\mathbb Ee^{-\lambda'S}\le\exp\bigl(-(1-\delta)\log(1-\delta)\mu-\delta\mu\bigr)=e^{-\mu h(-\delta)} .
$$
Two elementary inequalities remain. First, $r(u)=u^2/(2+2u/3)=3u^2/(2(3+u))$ satisfies $r(0)=r'(0)=0$ and $r''(u)=27/(3+u)^3$, while $h(0)=h'(0)=0$ and $h''(u)=1/(1+u)$. Since $(3+u)^3=27+27u+9u^2+u^3\ge27(1+u)$ for $u\ge0$, we get $h''\ge r''$ and hence $h\ge r$. Second, $k(\delta)=h(-\delta)=(1-\delta)\log(1-\delta)+\delta$ satisfies $k(0)=0$ and $k'(\delta)=-\log(1-\delta)\ge\delta$, so $k(\delta)\ge\delta^2/2$. Finally, $2+2\delta/3\le8/3<3$ for $\delta\le1$. $\square$

**Sharpness of (a).** For iid Bernoulli$(p)$ summands, $D(a\Vert p)$ is the Cramér rate $I(a)$ computed in the Cramér companion's first example. The large-deviation lower bound gives $\frac1n\log\mathbb P(S\ge na)\to-D(a\Vert p)$ for $p<a<1$. No bound $e^{-n\kappa}$ with $\kappa>D(a\Vert p)$ can hold for all $n$, so (a) has the optimal exponent. The chord inequality is an equality exactly for laws on $\{0,1\}$, so among $[0,1]$-valued summands with given means the Bernoulli laws have the largest exponential moments, and (a) is the bound they force. [Bernoulli trials with a bias](12-cramer-large-deviations-for-bounded-iid-means.md#bernoulli-trials-with-a-bias)

Hoeffding's Theorem 1, (2.1)–(2.3) on p. 15, gives (a) together with (b). He notes that (2.1) is the best bound obtainable from exponential Markov under these assumptions and that for the binomial case it is implicit in Chernoff (1952). BLM compute the Bernoulli Cramér transform on pp. 23–24 and list the multiplicative and Karp forms as Exercises 2.10–2.11 on pp. 47–48. [Sources](../sources/SOURCES.md#ch12-hoeffding-bernstein-sources)

## The exact relation with Azuma–Hoeffding

**Independent sums are martingales with deterministic conditional ranges.** Let $X_i$ be as in Theorem 2, $\mathcal F_k=\sigma(X_1,\dots,X_k)$ and $d_k=X_k-\mathbb EX_k$. Independence makes the conditional law of $d_k$ given $\mathcal F_{k-1}$ equal to its unconditional law. So $\mathbb E[d_k\mid\mathcal F_{k-1}]=0$, and $d_k$ lies in the deterministic interval $[a_k-\mathbb EX_k,\,b_k-\mathbb EX_k]$ of length $b_k-a_k$. The range-length lemma of the bounded-differences companion gives the factor $e^{\lambda^2(b_k-a_k)^2/8}$ at each step. Its compensated exponential then gives exactly $e^{-2t^2/L}$ at the terminal time, and the same bound for the running maximum. Thus Theorem 2 is the independent specialization of the range-length form of Azuma–Hoeffding, with the same constant. Hoeffding notes the extension by successive conditioning after (2.17), p. 18. [Azuma–Hoeffding](12-exponential-tails-for-bounded-martingale-differences.md#theorem-azumahoeffding-at-a-fixed-time-and-up-to-that-time)

**The absolute-value form loses a factor up to four.** Azuma's form uses $\lvert d_k\rvert\le c_k$ and gives $\exp(-t^2/(2\sum c_k^2))$. For symmetric ranges $[-c_k,c_k]$ the length is $2c_k$, and the two forms coincide. For a range such as $[0,1]$ centered at $p$, only $\lvert d_k\rvert\le\max(p,1-p)$ is available, and the exponent can be smaller than Hoeffding's by a factor between $1$ and $4$. The factor approaches $4$ as $p\to0$ or $p\to1$.

**What independence adds.** The martingale theorem allows each increment law to depend on the past, but it uses only the conditional range. With independence, the whole product of moment-generating functions is available. That is why Bernstein's variance form (Theorem 3) and the relative-entropy form (Theorem 4) are stated for independent sums. Their martingale counterpart needs the predictable variance, which is Freedman's inequality. In the pinned Mathlib the same split appears. `measure_sum_ge_le_of_iIndepFun` sums unconditional sub-Gaussian parameters via `IndepFun.mgf_add`. `measure_sum_ge_le_of_hasCondSubgaussianMGF` sums conditional ones through the conditional-expectation kernel. Both end in the same sub-Gaussian Chernoff step `measure_ge_le`. [Lean, read]

**The version consumed by the symmetrization proof of the uniform law.** In the book's [VC probability bound](12-vc-uniform-law.md#theorem-a-vc-probability-bound-expository) for classes of finite VC dimension, the probabilistic estimate is applied after the original and ghost samples are fixed. For a fixed membership vector the coefficients $c_i=\mathbf 1_A(x_i)-\mathbf 1_A(x_i')$ lie in $\{-1,0,1\}$. The only randomness left is a vector of independent fair signs $\sigma_i$. The needed bound is
$$
\mathbb E_\sigma e^{\lambda\sum_i\sigma_ic_i}=\prod_i\cosh(\lambda c_i)\le e^{\lambda^2\sum_ic_i^2/2}\le e^{n\lambda^2/2},
$$
followed by exponential Markov. This is Theorem 2 for independent summands $\sigma_ic_i$ with *symmetric* ranges $[-\lvert c_i\rvert,\lvert c_i\rvert]$. The chord bound reduces to $\cosh$ there, and the range-length and absolute-value constants coincide. It is applied conditionally, on the section of the product space where both samples are fixed. No martingale structure, no variance information and no relative entropy is consumed. Replacing $n$ by $\sum_ic_i^2$, the number of indices where the two samples disagree on $A$, would be the only refinement available from Theorem 2 itself. The published bound $4\Pi_{\mathcal A}(2n)e^{-n\varepsilon^2/8}$ does not use it, and its proof writes out the $\cosh$ comparison directly rather than citing this page.

## Notes

### Which bound to use

Hoeffding needs only ranges, and it is tight up to the constant when the summands have the largest variance their range permits (Example 1). Bernstein interpolates between a Gaussian tail with variance $v$ for $t\ll v/c$ and an exponential tail for $t\gg v/c$. It wins whenever the variance is small compared with the squared range (Example 3), and it extends to unbounded summands with factorially growing moments. The relative-entropy bound is the best exponential-Markov bound for $[0,1]$-valued sums and has the Cramér exponent. The multiplicative form is the convenient Poisson-regime simplification. None survives the loss of exponential moments (Example 2). Without such moments one is back to polynomial bounds such as Chebyshev's.

### Formal reading [Lean, read]

The external archive's `lean/lake-manifest.json` fixes Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. In `Mathlib/Probability/Moments/SubGaussian.lean` the following were read. Hoeffding's lemma, lines 822–866, consumes the Taylor step `exists_cgf_eq_iteratedDeriv_two_cgf_mul` (`MGFAnalytic.lean:278–292`), the tilted variance identity `variance_tilted_mul` (`Tilted.lean:157–167`) and Popoviciu's bound `variance_le_sq_of_bounded` (`Variance.lean:495–505`). The independent-sum parameter additivity is at lines 726–778, through `IndepFun.mgf_add` (`Basic.lean:291–297`). Hoeffding's inequality `measure_sum_ge_le_of_iIndepFun` is at lines 779–792, Azuma–Hoeffding at lines 931–938, and the Chernoff steps `measure_ge_le` at lines 321–349 and 701–709 call `measure_ge_le_exp_mul_mgf` (`Basic.lean:428–448`). The search of the pinned Mathlib, Archive and Counterexamples trees found no consumer of the bounded-variable Hoeffding wrappers or of `measure_sum_ge_le_of_iIndepFun` outside `SubGaussian.lean`. The search of the archive's Lean sources found no call to any of these declarations. The pinned `Mathlib/Probability` tree has no Bernstein moment inequality, no relative-entropy or multiplicative Chernoff bound for Bernoulli sums, and no without-replacement comparison. Theorems 3–4 and Corollary 2.1 therefore have no formal counterpart at the pin. No edge to the Riemann hypothesis is claimed. [Fixed declarations and reading boundary](../sources/SOURCES.md#ch12-hoeffding-bernstein-sources)

### Sources

Hoeffding (1963), *J. Amer. Statist. Assoc.* 58, 13–30: Theorems 1–3 on pp. 15–17, the proof of the lemma on p. 22, and §6 with Theorem 4 on pp. 28–29. Boucheron, Lugosi and Massart, *Concentration Inequalities* (Oxford, 2013): Lemma 2.2 on pp. 26–27, Theorem 2.8 on p. 34, Bennett's Theorem 2.9 and (2.10) on p. 35, and Theorem 2.10 with Corollary 2.11 on pp. 36–37. Bernstein's own work is cited through these, because no original was read for this page. The full record is in the [source register](../sources/SOURCES.md#ch12-hoeffding-bernstein-sources). This page belongs to the P14 probability background of [Chapter 12](12-galois-representations-and-local-langlands.md#124-lemmas-and-proofs).
