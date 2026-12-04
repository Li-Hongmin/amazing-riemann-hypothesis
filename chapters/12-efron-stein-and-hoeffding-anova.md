# Efron–Stein variance and the Hoeffding–ANOVA decomposition

**Chapter 12 · P14 probability companion · [Expository]**

## Motivation

If a statistic is a sum of functions of independent inputs, its variance is the sum of their variances. For a general statistic, hold all inputs but one fixed and ask how much variation is left in the forgotten input. Efron–Stein bounds the total variance by the sum of these expected conditional variances. The Hoeffding–ANOVA decomposition explains the gap. An interaction involving $k$ coordinates contributes once to the variance and $k$ times to this sum. [Conditional expectation](02-functional-equations-and-primitive-characters.md#l1-conditional-expectation)

## Examples. The sum and the product of two fair bits

Let $X_1,X_2$ be independent and fair on $\{0,1\}$, and put $Z_i=X_i-1/2$. Then $\mathbb E Z_i=0$ and $\mathbb E Z_i^2=1/4$. Expanding the sum and the product in $Z_1,Z_2$ gives every component explicitly.

| Coordinates of the term | $X_1+X_2$ | Squared norm | $X_1X_2$ | Squared norm |
| --- | --- | --- | --- | --- |
| Constant | $1$ | $1$ | $1/4$ | $1/16$ |
| First coordinate | $Z_1$ | $1/4$ | $Z_1/2$ | $1/16$ |
| Second coordinate | $Z_2$ | $1/4$ | $Z_2/2$ | $1/16$ |
| Interaction | $0$ | $0$ | $Z_1Z_2$ | $1/16$ |

For the sum, subtract the mean $1$. Independence kills the cross term, so the variance is $1/2$. Given $X_2$, the remaining variance is $1/4$, and given $X_1$ it is also $1/4$. For the product, the chance of a $1$ is $1/4$, so the variance is $(1/4)(3/4)=3/16$. Given $X_2$, the variance is $X_2^2/4$, whose mean is $1/8$. Given $X_1$, it is $X_1^2/4$, again of mean $1/8$. The resulting sum $1/4$ exceeds the variance by the squared norm $1/16$ of the interaction.

The same numbers can be checked by replacement. For the sum, replacing $X_i$ by a fresh independent fair bit changes the sum by one in absolute value with probability $1/2$, giving $1/4$ after the factor $1/2$. For the product, the unchanged bit must also be $1$. The squared difference has mean $1/4$ and contributes $1/8$ after the factor $1/2$, in either coordinate.

## Definitions. Product law and coordinate averages

Let $X_1,\ldots,X_n$ be jointly independent, with $X_i$ valued in a measurable space $E_i$ and with law $\mu_i$. Write $[n]=\{1,\ldots,n\}$, $E=\prod_{i=1}^n E_i$, $\mu=\bigotimes_{i=1}^n\mu_i$, and $X=(X_1,\ldots,X_n)$. Independence gives the law $\mu$ by checking rectangles and using uniqueness of finite measures on a generating intersection-stable class. Let $f:E\to\mathbb R$ be measurable with $\mathbb E[f(X)^2]<\infty$. Thus $f\in L^2(\mu)$, with norm $\|\cdot\|_2$ and real inner product $\langle g,h\rangle=\int gh\,d\mu$.

On a product extension take fresh copies $X_i'$ with laws $\mu_i$, mutually independent and independent of $X$. Define $X^{(i)}$ by replacing $X_i$ by $X_i'$ and keeping every other coordinate. Write $X_{-i}$ for the complementary tuple, $\mu_{-i}$ for its product law, and $x_{-i}\oplus_i t$ for the full tuple with complement $x_{-i}$ and coordinate $i$ equal to $t$. Conditioning on $X_{-i}$ means conditioning on $\sigma(X_{-i})$. We use
$$
\operatorname{Var}(Y\mid\mathcal G)
=\mathbb E[(Y-\mathbb E[Y\mid\mathcal G])^2\mid\mathcal G]
\qquad(Y\in L^2).
$$

For $g\in L^2(\mu)$ define the coordinate average $P_i g$ by
$$
(P_i g)(x)=\int_{E_i}g(x_{-i}\oplus_i t)\,d\mu_i(t).
$$
It is lifted from the complementary tuple to $E$. Section formulas use measurable versions and hold almost everywhere for the indicated measures. Operator identities and sums of functions are in $L^2(\mu)$.

## Lemma 1. The coordinate averages are commuting orthogonal projections

Each $P_i$ is the self-adjoint orthogonal projection onto the classes that depend only on the complementary tuple. Also, $(P_i g)(X)=\mathbb E[g(X)\mid X_{-i}]$ almost surely.

**Proof.** Tonelli gives square-integrable sections for $\mu_{-i}$-almost every complementary tuple. Fubini gives a measurable section average, with any exceptional nonintegrable sections assigned zero. For almost every section, Cauchy–Schwarz against the constant $1$ gives
$$
|(P_i g)(x)|^2\le\int_{E_i}|g(x_{-i}\oplus_i t)|^2\,d\mu_i(t).
$$
Integrating gives $\|P_i g\|_2\le\|g\|_2$. Fubini on the null set where two representatives differ shows that their section averages agree almost everywhere. Linearity holds on the intersection of the full-measure sets where the respective integrals exist. Since $\mu_i$ has mass one, $P_i$ fixes the functions of $x_{-i}$, so $P_i^2=P_i$. For $g,h\in L^2(\mu)$, the products below are integrable by the norm bound and Cauchy–Schwarz. Fubini, pulling out the complementary factors, gives
$$
\langle P_i g,h\rangle=\langle P_i g,P_i h\rangle=\langle g,P_i h\rangle .
$$
The range is closed as the kernel of $I-P_i$, and $g-P_i g$ is orthogonal to it by this identity. Taking $h$ to be an indicator of an event in the complementary coordinates gives the observed-set test on the original probability space, using the law of $X$. This identifies the displayed conditional expectation.

For $i\ne j$, $g\in L^1(\mu)$ because $\mu$ is a probability. Fubini on the $i,j$ sections gives integrable sections for almost every tuple of the remaining coordinates and identifies both orders of averaging with the integral against $\mu_i\otimes\mu_j$. Thus $P_iP_j=P_jP_i$. More generally, for any $T\subseteq[n]$, $\prod_{i\in T}P_i g$ is integration over the coordinates in $T$, by repeated Fubini. In particular, $\prod_{i\in[n]}P_i g=\int g\,d\mu$. $\square$

## Lemma 2. Conditional variance and a fresh replacement

For every $i$,
$$
\mathbb E\operatorname{Var}(f(X)\mid X_{-i})
=\|(I-P_i)f\|_2^2
=\tfrac12\mathbb E[(f(X)-f(X^{(i)}))^2].
$$

**Proof.** The first equality follows from Lemma 1 and the defining integral identity for conditional expectation. In fact the section integral of the squared residual is a version of the conditional variance, by testing on complementary events using Fubini. For the second equality, the triple $(X_{-i},X_i,X_i')$ has law $\mu_{-i}\otimes\mu_i\otimes\mu_i$. For almost every complement let $u(t)=f(x_{-i}\oplus_i t)$, $m=\int u\,d\mu_i$. Expanding the square on the two independent copies in this section gives
$$
\begin{aligned}
\tfrac12\int_{E_i}\int_{E_i}(u(s)-u(t))^2\,d\mu_i(s)\,d\mu_i(t)
&=\int_{E_i}u^2\,d\mu_i-m^2\\
&=\int_{E_i}(u-m)^2\,d\mu_i .
\end{aligned}
$$
Square integrability allows the expansion and the cross product is integrable since $u\in L^1(\mu_i)$. Integrating over the complement gives the result. Both $X$ and $X^{(i)}$ have law $\mu$, so changing $f$ on a $\mu$-null set leaves the formula unchanged. $\square$

## Theorem. Hoeffding–ANOVA and Efron–Stein

Put $Q_i=I-P_i$ and, for every $S\subseteq[n]$, define
$$
f_S=\left(\prod_{i\in S}Q_i\right)
     \left(\prod_{i\in[n]\setminus S}P_i\right) f .
$$
An empty product is the identity. The terms are pairwise orthogonal, and $f=\sum_{S\subseteq[n]} f_S$. The term $f_{\varnothing}$ is $\mathbb Ef(X)$. Each $f_S$ has a version depending only on $x_S$ with zero coordinate average for every $i\in S$. The two variance identities are
$$
\begin{aligned}
\operatorname{Var}(f(X))&=\sum_{\varnothing\ne S\subseteq[n]}\|f_S\|_2^2,\\
\sum_{i=1}^n\mathbb E\operatorname{Var}(f(X)\mid X_{-i})
&=\sum_{S\subseteq[n]} |S|\,\|f_S\|_2^2 .
\end{aligned}
$$
Consequently
$$
\operatorname{Var}(f(X))
\le\sum_{i=1}^n\mathbb E\operatorname{Var}(f(X)\mid X_{-i})
=\tfrac12\sum_{i=1}^n\mathbb E[(f(X)-f(X^{(i)}))^2].
$$
Equality in the inequality holds exactly when $f(x)=a+\sum_{i=1}^n h_i(x_i)$ for $\mu$-almost every $x$, with $a$ constant and $h_i\in L^2(\mu_i)$.

**Proof.** The $Q_i$ are self-adjoint projections, with $P_iQ_i=Q_iP_i=0$. All factors for distinct coordinates commute by Lemma 1. Expand $\prod_{i\in[n]}(P_i+Q_i)=I$ to obtain the decomposition. Averaging the complement of $S$ gives a function of $x_S$, and the remaining $Q_i$ preserve this dependence. Each component is fixed by $P_i$ for $i\notin S$ and annihilated by $P_i$ for $i\in S$. These properties also characterize the summands uniquely in a decomposition of $f$. Applying the product of projections defining $f_S$ to any such decomposition preserves the $S$ term and kills every other term. For $S\ne T$ choose, after interchanging $S,T$ if necessary, $i\in S\setminus T$. Then
$$
\langle f_S,f_T\rangle=\langle f_S,P_i f_T\rangle
=\langle P_i f_S,f_T\rangle=0.
$$

The all-average term is the mean, so Pythagoras on the centered function gives the first variance identity. Also $Q_i f=\sum_{S\ni i} f_S$. Pythagoras on each such sum, followed by summing in $i$ and using Lemma 2, gives the second identity. Subtracting the first from the second gives the nonnegative gap
$$
\sum_{\substack{S\subseteq[n]\\ |S|\ge 2}} (|S|-1)\|f_S\|_2^2 .
$$
Its vanishing is equivalent to zero higher-order components in $L^2$, leaving the constant and singleton terms. Conversely, for an additive function each single-coordinate term is killed by $Q_j$ for every other coordinate $j$, and constants are killed by every $Q_j$. Hence every term of order at least two vanishes. In the canonical additive representation, $a=\mathbb Ef(X)$ and each $h_i$ is centered. Even if one starts with merely measurable finite real summands in an almost everywhere additive representation, Fubini allows one to fix a complementary tuple where the equality holds almost everywhere in $x_i$ and $f$ has a square-integrable section. The other summands become a finite constant there, yielding $h_i\in L^2(\mu_i)$. The empty product case $n=0$ is constant, with zero variance and empty variance sums. $\square$

## Corollary. Bounded coordinate oscillations

Suppose each coordinate has a finite bound $c_i\ge0$ on the range length of its section, for $\mu_{-i}$-almost every complementary tuple. Essential range length under $\mu_i$ suffices. In particular the condition holds if changing only coordinate $i$ always changes $f$ by at most $c_i$. Then
$$
\operatorname{Var}(f(X))\le\frac14\sum_{i=1}^n c_i^2 .
$$

**Proof.** On each good section use the published range–variance bound $\operatorname{Var}(U)\le(b-a)^2/4$ for $a\le U\le b$ almost surely. Take the section's essential endpoints as $a,b$. Finite range length for a finite real section gives finite endpoints, and the estimate is applied one section at a time. The conditional variance already has a measurable version by Lemma 2, so no choice of endpoint functions is needed. Average the bound $c_i^2/4$ and use the theorem. The constant is attained by $f(X)=\sum_i c_i X_i$ on independent fair bits. [Published range–variance lemma](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Moments/Variance.lean#L495-L505)

## Remarks. Independence, attribution and scope

**Dependent inputs.** Let $X_1=X_2=B$ for a fair bit $B$ and take $f(x_1,x_2)=x_1$. Either complementary coordinate already determines $f(X)$, so both conditional variances vanish, whereas $\operatorname{Var}(f(X))=1/4$. For the replacement identity even on a product law, the coupling matters. With one fair bit and $f(x)=x$, reusing $X_1$ as its own copy gives zero squared difference and coupling it to $1-X_1$ gives a half squared difference of $1/2$. The independent copy gives $1/4$.

**Classical attribution.** Hoeffding's $U$-statistic analysis is a precursor to the subset decomposition. Efron and Stein use the symmetric iid ANOVA decomposition to analyze the jackknife. Steele gives the nonsymmetric independent-replacement bound in the iid setting. The source register also records a published statement for arbitrary finite products. The source register locates these results and records the fixed Lean components and the external finite-alphabet iid proof. [Classical sources and declaration map](../sources/SOURCES.md#ch12-efron-stein-sources)

**Placement.** This classical proof is probability background alongside P14. The arithmetic row in the mother chapter has its own producer and consumer. The coordinate range corollary gives a second-moment bound. The exponential-tail proof for McDiarmid is in its own companion. [Chapter 12](12-galois-representations-and-local-langlands.md) · [McDiarmid](12-exponential-tails-for-bounded-martingale-differences.md)
