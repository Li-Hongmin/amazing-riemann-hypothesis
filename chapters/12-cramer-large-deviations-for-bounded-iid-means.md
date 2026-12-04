# Cramér’s large-deviation principle for bounded iid means

**Chapter 12 · P12 probability companion · [Expository]**

## Motivation

If a coin lands heads with probability $1/4$, how rare is it to see heads on at least half the trials? The strong law says the empirical fraction eventually stays near $1/4$ almost surely. Here we compute the constant in the exponent of the probability of seeing at least half heads. More generally, we bound the exponent for a whole set of possible sample means. [The strong law](12-kolmogorov-maximal-inequality-and-strong-law.md#proof-of-the-finite-variance-iid-strong-law)

An exponential moment gives an upper bound on the probability of a deviation. We retain the exact moment-generating function. For a lower bound, we change the one-trial law so that a prescribed sample mean becomes typical. The cost of changing back gives the same exponent. [Exponential tails](12-exponential-tails-for-bounded-martingale-differences.md)

A fixed deviation stays a positive distance from the mean as $n$ increases. The iid CLT concerns fluctuations of order $n^{-1/2}$. Lindeberg treats independent arrays, and Berry–Esseen bounds the error of normal approximation. [iid CLT](12-iid-central-limit-theorem.md) · [Lindeberg](12-lindeberg-central-limit-theorem.md) · [Berry–Esseen](12-berry-esseen-normal-approximation.md)

## Two worked examples

The computations identify the rate functions and the tilted laws. The theorem below explains how to read the exponents of the event probabilities from these rates.

### Bernoulli trials with a bias

Let $X$ be Bernoulli with $\mathbb P(X=1)=p$ and $\mathbb P(X=0)=1-p=q$, where $0<p<1$. The log moment-generating function and its derivative are
$$
\Lambda(t)=\log(q+pe^t),\qquad \Lambda'(t)=\frac{pe^t}{q+pe^t}.
$$
For a desired mean $0<x<1$, solve $\Lambda'(t)=x$. This gives $e^t=xq/[p(1-x)]$ and $q+pe^t=q/(1-x)$. The law with weights proportional to $e^{tX}$ therefore assigns probability $x$ to $1$. Substitution in $tx-\Lambda(t)$ at this maximum gives
$$
I(x)=x\log\frac{x}{p}+(1-x)\log\frac{1-x}{q}.
$$
This is the relative entropy of $\operatorname{Bernoulli}(x)$ with respect to $\operatorname{Bernoulli}(p)$. At $x=0$ and $x=1$ the formula with $0\log 0=0$ gives $-\log q$ and $-\log p$. All-zero and all-one samples have probabilities $q^n$ and $p^n$. Outside $[0,1]$ the rate is infinite.

Take $p=1/4$ and $x=1/2$. The maximizing parameter is $\log 3$ and $I(1/2)=\tfrac12\log(4/3)$. If $K_n$ counts successes, then $\bar X_n=K_n/n$. At $n=4$ the probability of at least half successes is
$$
\sum_{k=2}^4\binom{4}{k}(1/4)^k(3/4)^{4-k}=\frac{54+12+1}{256}.
$$
For arbitrary $n$, $K_n\ge\lceil n/2\rceil$ is exactly the closed tail. The rate increases to the right of $p$, and the open tail approaches the same infimum at $1/2$. Hence
$$
\lim_{n\to\infty}\frac1n\log\mathbb P(K_n\ge\lceil n/2\rceil)
=-\tfrac12\log(4/3).
$$
On the CLT scale, for fixed real $z$, the event $\bar X_n\ge 1/4+z\sqrt{3}/(4\sqrt n)$ has probability tending to $1-\Phi(z)$, with $\Phi$ the standard normal distribution function. The normalization uses variance $pq=3/16$.

### Symmetric signs

Let $X$ take values $-1$ and $1$ with probability $1/2$ each. Then $M(t)=\cosh t$, $\Lambda(t)=\log\cosh t$, and $\Lambda'(t)=\tanh t$. For $-1<x<1$,
$$
t_x=\frac12\log\frac{1+x}{1-x},\qquad
\cosh(t_x)=\frac1{\sqrt{1-x^2}}.
$$
The tilted probability of a plus sign is $e^{t_x}/(2\cosh t_x)=(1+x)/2$. Substituting $t_x$ gives
$$
I(x)=\frac{1+x}{2}\log(1+x)+\frac{1-x}{2}\log(1-x).
$$
At either endpoint the rate is $\log 2$, as the event requires an entire sample of the same sign and has probability $2^{-n}$. The rate is even and infinite outside $[-1,1]$.

The event $\bar X_n\ge1/2$ requires at least $\lceil 3n/4\rceil$ plus signs. For $n=8$ its exact probability is $(28+8+1)/256=37/256$. For arbitrary $n$ its logarithmic rate is
$$
\lim_{n\to\infty}\frac1n\log\mathbb P(\bar X_n\ge1/2)
=-\frac34\log(3/2)-\frac14\log(1/2).
$$
The open and closed tails again have the same infimum. The mean is zero and the variance is one, so $\mathbb P(\bar X_n\ge z/\sqrt n)\to 1-\Phi(z)$ for fixed $z$. Also, $I''(x)=1/(1-x^2)$, so $I(x)=x^2/2+O(x^4)$ near zero. The singleton $\{1/2\}$ has probability zero whenever $4$ fails to divide $n$, even though $I(1/2)$ is finite. Its interior is empty.

## Definitions and statement

Let $X_1,X_2,\ldots$ be independent real random variables on $(\Omega,\mathcal F,\mathbb P)$ with the common law $\mu$ of an almost surely bounded real variable $X$. Write
$$
S_n=\sum_{j=1}^n X_j,\qquad \bar X_n=S_n/n,\qquad
a=\operatorname{ess\,inf}X,\qquad b=\operatorname{ess\,sup}X .
$$
Take $n\ge1$. The interval $[a,b]$ is the closed convex hull of the support, and $\mu([a,b])=1$. For every $\eta>0$, $\mu([a,a+\eta))>0$ and $\mu((b-\eta,b])>0$. The support itself can have gaps. Assume first that the law is nondegenerate, so $a<b$. Let $m=\mathbb E X$ and set
$$
M(t)=\int_{\mathbb R}e^{ty}\,d\mu(y),\qquad
\Lambda(t)=\log M(t),\qquad
I(x)=\sup_{t\in\mathbb R}\{tx-\Lambda(t)\}.
$$
All logarithms are natural. We adopt $\log 0=-\infty$ for probabilities and $\inf\varnothing=+\infty$. A good rate function is a lower semicontinuous function to $[0,+\infty]$ with compact sublevel sets of finite height.

**Theorem (bounded iid Cramér).** The laws of $\bar X_n$ satisfy a large-deviation principle on $\mathbb R$ with speed $n$ and good rate function $I$. For closed $F\subseteq\mathbb R$ and open $G\subseteq\mathbb R$,
$$
\limsup_{n\to\infty}\frac1n\log\mathbb P(\bar X_n\in F)\le-\inf_{x\in F}I(x),
\qquad
\liminf_{n\to\infty}\frac1n\log\mathbb P(\bar X_n\in G)\ge-\inf_{x\in G}I(x).
$$
Consequently, for any Borel set $A$,
$$
-\inf_{x\in A^\circ}I(x)
\le\liminf_{n\to\infty}\frac1n\log\mathbb P(\bar X_n\in A)
\le\limsup_{n\to\infty}\frac1n\log\mathbb P(\bar X_n\in A)
\le-\inf_{x\in\overline A}I(x).
$$
The interior and closure are taken in $\mathbb R$.

## Lemma 1. Tilting the law and differentiating the log moment

For every real $t$, the strictly positive Borel function $\rho_t(y)=e^{ty-\Lambda(t)}$ defines a probability measure
$$
\mu_t(B)=\int_B \rho_t(y)\,d\mu(y)\qquad(B\text{ Borel}).
$$
Then $\Lambda$ is twice continuously differentiable and strictly convex, with
$$
\Lambda'(t)=\int y\,d\mu_t(y),\qquad
\Lambda''(t)=\int (y-\Lambda'(t))^2\,d\mu_t(y)>0 .
$$
The map $\Lambda'$ is a bijection from $\mathbb R$ onto $(a,b)$.

**Proof.** Choose $K$ with $|X|\le K$ almost surely. The integral $M(t)$ lies between $e^{-|t|K}$ and $e^{|t|K}$. The density has integral one. Countable additivity follows by monotone convergence applied to indicators of disjoint Borel sets. Integration against $\mu_t$ is integration against $\mu$ with the factor $\rho_t$, first for indicators, then for nonnegative functions by simple-function approximation and for integrable signed functions by splitting into positive and negative parts. Integrating with the reciprocal factor recovers $\mu$. Thus the measures have the same null sets.

For $k=0,1$ and $0<|h|\le1$, the mean-value theorem gives the bound
$$
\left|y^k\,\frac{e^{(t+h)y}-e^{ty}}{h}\right|
\le K^{k+1} e^{(|t|+1)K}
$$
on $[-K,K]$. Dominated convergence gives $M'(t)=\int y e^{ty}\,d\mu$ and $M''(t)=\int y^2 e^{ty}\,d\mu$. Domination on bounded parameter intervals gives continuity of these derivatives. The chain and quotient rules give $M'(t)/M(t)$ for the first log derivative, and $M''(t)/M(t)-(M'(t)/M(t))^2$ for the second. This is the displayed variance. A variance of zero would make $y$ constant $\mu_t$-almost everywhere, hence also $\mu$-almost everywhere. Thus $\Lambda'$ is continuous and strictly increasing, and $\Lambda$ is strictly convex. Because $\mu_t$ is equivalent to $\mu$, both $b-y$ and $y-a$ are nonnegative and strictly positive on sets of positive $\mu_t$ measure. Their expectations show $a<\Lambda'(t)<b$.

For $0<\varepsilon<b-a$ and $t>0$, positive mass near $b$ gives
$$
\mu_t((-\infty,b-\varepsilon])\le
\frac{e^{t(b-\varepsilon)}}{e^{t(b-\varepsilon/2)}\mu((b-\varepsilon/2,b])}
=\frac{e^{-t\varepsilon/2}}{\mu((b-\varepsilon/2,b])}.
$$
Thus $0\le b-\Lambda'(t)\le\varepsilon+(b-a)\mu_t((-\infty,b-\varepsilon])$. First let $t\to+\infty$, then let $\varepsilon\downarrow0$. Applying the same argument to $-X$ gives $\Lambda'(t)\to a$ as $t\to-\infty$, because a positive parameter for $-X$ gives a negative parameter for $X$. Continuity and strict increase finish the proof. $\square$

## Lemma 2. The rate on the interval and at its endpoints

For $a<x<b$, let $t_x=(\Lambda')^{-1}(x)$. Then
$$
I(x)=t_xx-\Lambda(t_x),\qquad I'(x)=t_x,\qquad
I''(x)=1/\Lambda''(t_x).
$$
The rate vanishes precisely at $m$. Outside $[a,b]$ it is infinite, and
$$
I(a)=-\log\mu(\{a\}),\qquad I(b)=-\log\mu(\{b\}).
$$

**Proof.** The function of $t$ being maximized has derivative $x-\Lambda'(t)$, positive before $t_x$ and negative after it. The inverse function theorem applies since $\Lambda''(t_x)>0$. Differentiating the value at the maximum gives the two formulas for $I'$ and $I''$. The choice $t=0$ gives $I(x)\ge0$, and $t_m=0$ gives $I(m)=0$. For any $x\ne m$, the derivative of $tx-\Lambda(t)$ at zero equals $x-m$, so a sufficiently small nonzero $t$ of that sign gives a positive value.

For $x>b$, use $\Lambda(t)\le tb$ for $t>0$ and let $t\to+\infty$. For $x<a$, use $\Lambda(t)\le ta$ for $t<0$ and let $t\to-\infty$. At $b$, the function $tb-\Lambda(t)$ is increasing and equals $-\log\int e^{-t(b-y)}\,d\mu(y)$. As $t\to+\infty$ the integral tends to $\mu(\{b\})$ by dominated convergence on $[a,b]$. This computes the supremum even when the atom is absent. Apply this argument to $-X$ for $a$.

The supremum of the affine continuous functions $x\mapsto tx-\Lambda(t)$ is convex and lower semicontinuous. Each finite sublevel is closed and contained in $[a,b]$, so $I$ is good. Its limit from inside the interval at either endpoint equals its endpoint value. For an infinite endpoint value this follows by lower semicontinuity. If $I(b)<\infty$, fix $c\in(a,b)$ and write $x=(1-s)c+sb$. Convexity gives $I(x)\le(1-s)I(c)+s I(b)$ and hence $\limsup_{x\uparrow b}I(x)\le I(b)$. Lower semicontinuity gives the reverse $\liminf$ inequality. The segment from $c$ to $a$ gives the other limit. $\square$

## Lemma 3. Independent products and the tilted law of large numbers

On $\mathbb R^n$, put $T_n(y_1,\ldots,y_n)=(y_1+\cdots+y_n)/n$, $P_n=\mu^{\otimes n}$, and $Q_{t,n}=\mu_t^{\otimes n}$. The original sample law equals $P_n$ on Borel rectangles by independence and identical distribution, hence everywhere by uniqueness of finite measures on this generating family. With these conventions,
$$
\frac{dQ_{t,n}}{dP_n}=\prod_{j=1}^n\rho_t(y_j)=e^{n(tT_n-\Lambda(t))},
\qquad
\frac{dP_n}{dQ_{t,n}}=e^{n(\Lambda(t)-tT_n)}.
$$
For every $\delta>0$ and fixed $t$,
$$
Q_{t,n}(|T_n-\Lambda'(t)|<\delta)\longrightarrow 1.
$$

**Proof.** The measure defined by integrating the product of the densities against $P_n$ has mass one by Tonelli. On a rectangle $\prod_j B_j$ its integral is $\prod_j\int_{B_j}\rho_t\,d\mu=\prod_j\mu_t(B_j)$. By uniqueness on rectangles it equals $Q_{t,n}$. The exponential of the sum gives the product formula. Integrating against $Q_{t,n}$ with the reciprocal density cancels the original factor and gives the second formula. For every Borel $B\subseteq\mathbb R$ we obtain
$$
\mathbb P(\bar X_n\in B)
=\int_{\{T_n\in B\}}e^{n(\Lambda(t)-tT_n)}\,dQ_{t,n}.
$$
The mass-one identity also gives $\mathbb E e^{tS_n}=M(t)^n$.

On the countable product $(\mathbb R^{\mathbb N},\mu_t^{\otimes\mathbb N})$ the coordinates are iid with mean $\Lambda'(t)$ and finite variance by bounded support. The published finite-variance iid strong law gives almost sure convergence of their averages. The indicators of the fixed $\delta$-neighborhood converge almost surely to one, so bounded convergence sends their probabilities to one. These probabilities equal the corresponding finite-product probabilities by the first $n$ coordinate marginal. Independence and Chebyshev also give the complementary probability bound $\Lambda''(t)/(n\delta^2)$. $\square$

## Proof of the large-deviation bounds

**Closed-set upper bound.** The sample mean belongs to $[a,b]$ almost surely. For closed $F$ put $C=F\cap[a,b]$. If $C$ is empty the event has probability zero and $\inf_F I=+\infty$. Otherwise $C$ is nonempty compact and $\inf_C I=\inf_F I$. Choose any real $\alpha<\inf_C I$. For each $x\in C$ choose a real parameter $s_x$ such that $s_xx-\Lambda(s_x)>\alpha$. This choice is available also when $I(x)=+\infty$. The open sets
$$
U_x=\{y:s_xy-\Lambda(s_x)>\alpha\}
$$
cover $C$. Compactness gives a fixed finite subcover of size $N$, independent of $n$. Since $\mathbb E e^{n(t\bar X_n-\Lambda(t))}=1$ for each real $t$, exponential Markov gives $\mathbb P(\bar X_n\in U_x)\le e^{-n\alpha}$. The union bound gives $\mathbb P(\bar X_n\in F)\le N e^{-n\alpha}$. After dividing the logarithm by $n$ the $\log N$ term tends to zero. Let $\alpha$ increase to $\inf_C I$ if finite, or take it arbitrarily large if $\inf_C I=+\infty$. The compact intersection includes both endpoints whenever they belong to $F$.

**Open-set lower bound.** Fix $x\in G\cap(a,b)$ and use $t=t_x$. For all sufficiently small $\delta>0$, the interval $(x-\delta,x+\delta)$ is inside $G$. On this event $\Lambda(t)-tT_n\ge-I(x)-|t|\delta$. The density formula therefore gives
$$
\mathbb P(\bar X_n\in G)\ge
e^{-n(I(x)+|t|\delta)}\,
Q_{t,n}(|T_n-x|<\delta).
$$
The probability factor tends to one, so its log divided by $n$ tends to zero. For each fixed $\delta$ take the lower limit in $n$, then send $\delta\downarrow0$. This gives the pointwise lower bound $-I(x)$.

If $b\in G$ and $\mu(\{b\})>0$, the endpoint event has probability $\mu(\{b\})^n$. On the full-probability support event, an average of numbers at most $b$ equals $b$ exactly when each number equals $b$. The same reasoning applies to $a$. These exact probabilities give the lower bounds at the finite-rate endpoints. If an endpoint lacks an atom, its singleton has probability zero and its rate is infinite, so its pointwise lower bound is vacuous. Open neighborhoods of such an endpoint still receive the previously proved bounds from every interior point they contain. Points outside $[a,b]$ have infinite rate as well. Taking the supremum of the pointwise lower bounds gives $-\inf_G I$, including the empty or all-infinite-rate case.

For the Borel claim, use $A^\circ\subseteq A\subseteq\overline A$ and monotonicity of the probabilities and the extended logarithm. $\square$

## Notes

### Half-lines, singletons, and deterministic samples

For $m<u<b$, $I$ increases from $m$ to $b$ because $t_x>0$ for $x>m$, with the endpoint limit given in Lemma 2. Hence the closed and open upper half-lines at $u$ both have infimum $I(u)$. This gives the limit $-I(u)$ for either strict or non-strict upper tails. For $a<u<m$, $I'(x)<0$ to the left of $m$ and the argument gives $-I(u)$ for either lower tail. At the outer endpoints the closed tail is the all-endpoint event, and the strict tail is impossible. Arbitrary Borel sets can have unequal interior and closure infima. Also, $I(0)=0$ in the symmetric sign example even though the one-coordinate support is $\{-1,1\}$.

If $X=c$ almost surely, then $\Lambda(t)=tc$ and $I(c)=0$ while $I(x)=+\infty$ for $x\ne c$. The sample mean equals $c$ almost surely for each $n$. Its law assigns mass one to each Borel set containing $c$ and zero otherwise. This proves the same bounds in the degenerate case, with good rate and affine $\Lambda$.

### Quadratic behavior and the CLT scale

Write $\sigma^2=\operatorname{Var}(X)>0$. Lemmas 1 and 2 give $I(m)=I'(m)=0$ and $I''(m)=1/\sigma^2$. Taylor's theorem gives
$$
I(m+h)=\frac{h^2}{2\sigma^2}+o(h^2).
$$
For a fixed $u\in(m,b)$, the upper-tail probability is $\exp(-n I(u)+o(n))$. For a moving threshold $m+z\sigma/\sqrt n$ the published iid CLT gives the limit $1-\Phi(z)$, since the standard normal distribution is continuous at each fixed $z$. Substituting the moving threshold into the Taylor formula gives $nI(m+z\sigma/\sqrt n)\to z^2/2$. This last calculation describes the curvature of $I$. The normal tail limit on the moving scale uses the CLT.

### When a positive exponential moment is missing

Let $Y$ have density $3y^{-4}$ on $[1,\infty)$. Direct integration gives $\mathbb E Y=3/2$, $\mathbb E Y^2=3$, and $\mathbb P(Y\ge v)=v^{-3}$ for $v\ge1$. For every $t>0$ and $v\ge1$,
$$
\mathbb E e^{tY}\ge e^{tv}v^{-3},
$$
which is unbounded as $v\to\infty$. The positive tilt cannot be normalized. For iid copies and fixed $u>3/2$, the event $Y_1\ge nu$ forces $\bar Y_n\ge u$ since all other coordinates are positive. Therefore $(nu)^{-3}\le\mathbb P(\bar Y_n\ge u)\le 1$, and its logarithm divided by $n$ tends to zero. This argument concerns the hypotheses of the bounded proof and the speed-$n$ exponent for this one tail.

### Reading route and sources

Allow 75–105 minutes including the worked examples and the endpoint exercise. For a first pass, compute the two tilts by hand, then follow the density on a rectangle through the change of measure in the open-set proof. For a second pass, check the argument at $a$ and $b$ both with and without an atom, and explain why the cover is taken before the limit in $n$. As an exercise, take the uniform law on $[0,1]$ and verify that the endpoint rates are infinite even though every open neighborhood of either endpoint has a finite rate infimum. Lemma 2 gives these facts from the absence of atoms and the presence of interior points.

The large-deviation proof is classical [Expository]. Cramér’s 1938 work gives the historical fixed-deviation precedent. Durrett’s §2.7 develops the exponential upper bound, tilted mean and variance, and the change-of-measure lower bound for a half-line. Gamarnik’s Lecture 3 states the modern open-set and closed-set bounds. Here the proof uses the tilted finite product for every Borel test event, the published strong law, and compactness for closed sets. The fixed Mathlib sources include exponential tilting, log-moment derivatives, independent products and convergence in measure. The fixed-source search located no statement of the Cramér large-deviation principle. [Sources and declarations](../sources/SOURCES.md#ch12-cramer-sources) · [Chapter 12](12-galois-representations-and-local-langlands.md#124-lemmas-and-proofs)

For a finite alphabet, the empirical histogram gives a joint rate for all frequencies. Mapping the histogram to the mean score gives the rate above. [Sanov’s theorem for finite alphabets](12-sanov-finite-alphabet-method-of-types.md#reading-the-rate-for-a-sample-mean)
