# The uniform law of large numbers for finite VC dimension

[Chapter 12, §12.4](12-galois-representations-and-local-langlands.md#124-lemmas-and-proofs) · [Declaration and source map](../sources/SOURCES.md#ch12-vc-uniform-law-sources)

## Motivation

For a fixed measurable set $A$, its observed frequency is an average of indicators. The strong law makes that frequency converge to the probability of $A$. A set chosen after seeing the observations poses a different question. How large can the error be among *all* the available sets at once?

The [Glivenko–Cantelli theorem](12-glivenko-cantelli.md) answers this for real half-lines. To handle a more general class, count how many distinct patterns of membership it can produce on a finite list of points. Half-lines give prefixes of an ordered list, and intervals give consecutive blocks. The same counting principle works on spaces with no order.

## Three examples

### Half-lines and the empirical CDF

Take $\mathcal H=\{(-\infty,q]:q\in\mathbb Q\}$. This is a countable family of Borel sets. On distinct points $x_1<\cdots<x_m$, its traces are precisely the $m+1$ prefixes, including the empty prefix. Each nontrivial prefix ending at $x_i$ is realized by a rational threshold strictly between $x_i$ and $x_{i+1}$. A rational below $x_1$ gives the empty prefix, and a rational above $x_m$ gives the full prefix. One point admits both membership patterns. Two ordered points lack the pattern that includes only the larger point. Thus the VC dimension is $1$ and the growth function is $m+1$.

For a Bernoulli law with mass $1/4$ at $1$, the sample $(0,0,1)$ has empirical CDF $2/3$ on $[0,1)$, where the law has CDF $3/4$. Outside this interval the two CDFs agree, giving uniform error $1/12$. For any real iid sample, the difference at a real threshold is the limit of differences at rational thresholds decreasing to it, by right continuity of both CDFs. The supremum over $\mathcal H$ therefore equals the full CDF supremum on every path. The theorem below bounds its tail by $4(2n+1)e^{-n\varepsilon^2/8}$ when $n\varepsilon^2\ge 2$.

### Intervals

Take $\mathcal I=\{(a,b):a,b\in\mathbb Q,\ a<b\}$. These intervals form a countable Borel class. On $x_1<\cdots<x_m$, every nonempty trace is a consecutive block from $x_i$ to $x_j$ for some $1\le i\le j\le m$. Rational endpoints in the gaps bordering that block, or beyond the extreme points, realize it. An interval lying entirely to the left realizes the empty trace. There are exactly $1+m(m+1)/2$ traces. Two points have all four subsets as traces. For three ordered points no interval contains just the two extreme points. The VC dimension is $2$. The count is exactly $1+\binom{m}{1}+\binom{m}{2}$, so this class attains the growth bound.

For the uniform law on $\{0,1,2,3\}$ and the sample $(1,1,2,2)$, the empirical minus true masses at the four points are $-1/4,1/4,1/4,-1/4$. An interval adds the masses over one consecutive block. The total of all positive terms is $1/2$ and the total of all negative terms is $-1/2$, so every absolute block sum is at most $1/2$. The interval $(1/2,5/2)$ realizes $1/2$. The theorem gives the bound $4(1+n(2n+1))e^{-n\varepsilon^2/8}$ for the uniform interval error under any real iid law when $n\varepsilon^2\ge 2$.

### Finite unions of rational intervals

Let $\mathcal U$ be all finite unions of open intervals with rational endpoints, including the empty union, and take the uniform probability law $P$ on $[0,1]$. Each member is Borel, and the class is countable because it is the image of the countable set of finite lists of rational endpoint pairs. On any finite set of distinct points, put a rational interval around each point of a prescribed subset small enough to avoid the remaining points. The union realizes that subset. Thus the VC dimension is infinite and the growth function is $2^m$.

For any sample $x_1,\ldots,x_n$ and any $\eta>0$, put a rational open interval of length less than $\eta/n$ around each $x_i$. Their union $U$ lies in the class, has $P(U)<\eta$ by subadditivity and has empirical mass $1$. Hence the supremum of the absolute error is $1$ for every $n$ and every sample. Meanwhile the indicator strong law holds for each fixed member of $\mathcal U$. Their countability lets us intersect these events, so even simultaneous convergence for every fixed set on one event of probability one can coexist with uniform error $1$.

## Traces, shattering and the growth function

Let $S$ be a nonempty set and $\mathcal A$ a family of its subsets. For finite $B\subseteq S$, write
$$
\mathcal A\!\restriction_B=\{A\cap B:A\in\mathcal A\}.
$$
We call this family the **trace** on $B$. The class **shatters** $B$ if $\mathcal A\!\restriction_B$ contains every subset of $B$. Shattering passes to subsets. Indeed, for $C\subseteq B$ and $D\subseteq C$, a set whose trace on $B$ is $D$ also has trace $D$ on $C$. A nonempty class shatters the empty set, and its **VC dimension** is the largest cardinality of a shattered finite set, or infinity if those cardinalities are unbounded. We take the dimension of the empty class to be zero.

For a nonnegative integer $m$, define the **growth function** by
$$
\Pi_{\mathcal A}(m)=\max_{B\subseteq S,\ |B|\le m}\bigl|\mathcal A\!\restriction_B\bigr|.
$$
Here $\bigl|\mathcal A\!\restriction_B\bigr|$ denotes the number of members of the trace family $\mathcal A\!\restriction_B$. The maximum exists because the possible counts are integers between $0$ and $2^m$. This convention covers spaces of fewer than $m$ points. When $S$ has at least $m$ points, extending $B$ to $m$ points gives at least as many traces, by restriction onto the old trace family. Thus the same maximum is then obtained using sets of exactly $m$ points.

An ordered list $(z_1,\ldots,z_m)$ can have repeated entries. Its membership vectors $(\mathbf 1_A(z_1),\ldots,\mathbf 1_A(z_m))$ are in bijection with traces on the set of its distinct entries. Reading a trace gives a vector, and every distinct point appears at some coordinate, so the vector recovers the trace. The list yields at most $\Pi_{\mathcal A}(m)$ vectors.

## Lemma. Counting a finite family by its shattered sets [Expository]

Let $\mathcal F$ be a family of subsets of a finite set $B$. Denote by $\operatorname{Sh}(\mathcal F)$ the family of subsets of $B$ that $\mathcal F$ shatters. Then $|\mathcal F|\le|\operatorname{Sh}(\mathcal F)|$.

**Proof.** Induct on $|B|$. For $B=\varnothing$, an empty family shatters nothing, and the family $\{\varnothing\}$ shatters exactly $\varnothing$. Choose $b\in B$ and let $C=B\setminus\{b\}$. The two families on $C$ are
$$
\mathcal F_0=\{T\subseteq C:T\in\mathcal F\},
\qquad
\mathcal F_1=\{T\subseteq C:T\cup\{b\}\in\mathcal F\}.
$$
Deleting $b$ gives a bijection from the members containing $b$ to $\mathcal F_1$. The other members make up $\mathcal F_0$, so $|\mathcal F|=|\mathcal F_0|+|\mathcal F_1|$. Let $Q_0=\operatorname{Sh}(\mathcal F_0)$ and $Q_1=\operatorname{Sh}(\mathcal F_1)$, with shattering tested on $C$.

Each set in $Q_0\cup Q_1$ is shattered by $\mathcal F$. For a witness from $\mathcal F_1$, put $b$ back. This leaves its trace on $C$ unchanged. If $D\in Q_0\cap Q_1$, then $\mathcal F$ also shatters $D\cup\{b\}$. To realize a subset of $D\cup\{b\}$, take its restriction to $D$ using the branch indexed by whether the subset contains $b$, and restore $b$ in branch $1$. The sets $D\cup\{b\}$ are distinct as $D$ varies and disjoint as a family from $Q_0\cup Q_1$, whose members all omit $b$. Therefore
$$
|\mathcal F|\le |Q_0|+|Q_1|
=|Q_0\cup Q_1|+|Q_0\cap Q_1|
\le |\operatorname{Sh}(\mathcal F)|.
$$
The first inequality is the induction hypothesis. $\square$

## Theorem. The Sauer–Shelah growth bound [Expository]

If the VC dimension of $\mathcal A$ is at most $d<\infty$, then for every $m\ge0$,
$$
\Pi_{\mathcal A}(m)\le \sum_{j=0}^{d}\binom{m}{j},
$$
where $\binom{m}{j}=0$ for $j>m$.

**Proof.** Apply the lemma to $\mathcal F=\mathcal A\!\restriction_B$ for $|B|\le m$. For $C\subseteq B$, taking traces on $C$ after taking traces on $B$ gives exactly $\mathcal A\!\restriction_C$, since $(A\cap B)\cap C=A\cap C$. Thus each shattered subset of $B$ has at most $d$ points. There are $\binom{|B|}{j}$ subsets of size $j$: for $j\le |B|$, there are $|B|(|B|-1)\cdots(|B|-j+1)$ ordered selections and each subset has $j!$ orders. This includes the one empty selection at $j=0$. Inject $B$ into an $m$-element set to bound each count by $\binom{m}{j}$. Taking the maximum gives the result. $\square$

The finite shattering induction follows the pinned Mathlib proof of Pajor’s inequality. The growth function for arbitrary classes here comes from applying that finite argument separately on each trace. [Shalev-Shwartz and Ben-David, Lemma 6.10, pp. 74–75, and the pinned declarations](../sources/SOURCES.md#ch12-vc-uniform-law-sources)

## Theorem. A VC probability bound [Expository]

Let $(S,\Sigma)$ be a measurable space, let $\mathcal A\subseteq\Sigma$ be countable, and let $X_1,X_2,\ldots$ be independent with common law $P$ on $(S,\Sigma)$. For $n\ge1$ set
$$
P_n(A)=\frac1n\sum_{i=1}^n\mathbf 1_A(X_i),
\qquad
D_n=\sup_{A\in\mathcal A}|P_n(A)-P(A)|.
$$
For $\varepsilon>0$ with $n\varepsilon^2\ge2$,
$$
\mathbb P(D_n>\varepsilon)
\le 4\Pi_{\mathcal A}(2n)\exp(-n\varepsilon^2/8).
$$

**Measurability.** Use $D_n=0$ for the empty class, for which the result is immediate. Each fixed empirical frequency is measurable since its summands are measurable indicators. The event of a strict exceedance of a supremum is the union of the strict exceedance events of its terms. Thus $D_n$ is a measurable $[0,1]$-valued random variable. The same argument applies to suprema of differences between two samples and to their signed versions below.

**Ghost sample.** Extend the probability space by an independent copy of the original space with its probability measure, and take the copy $X'_1,\ldots,X'_n$ there. The product measure gives independence from the original coordinates, and $P'_n$ denotes the copy's empirical frequency. Enumerate the nonempty countable class in a fixed order (a finite list suffices for a finite class). On $\{D_n>\varepsilon\}$ choose the first set $A$ with $|P_n(A)-P(A)|>\varepsilon$. The event of first choosing the member at index $j$ is its strict exceedance event intersected with the complements of the earlier ones. This makes the choice measurable as an index.

For each fixed original outcome on that event, the chosen $A$ is fixed while the copy varies. Under the copy's law, the mean of $P'_n(A)$ is $p=P(A)$ and its variance is $p(1-p)/n$, since the $n$ Bernoulli indicators are independent. Markov's inequality applied to the squared centered average gives
$$
\mathbb P\bigl(|P'_n(A)-p|>\varepsilon/2
       \mid \text{original sample}\bigr)
\le \frac{4p(1-p)}{n\varepsilon^2}
\le \frac{1}{n\varepsilon^2}
\le \frac12
$$
on the event of selection. Here the conditional probability is the probability in the product fiber over the observed sample. The first-index partition and integration against the independent copy give this version of the conditional probability, even on a general measurable space. With conditional probability at least $1/2$, the copy's error at the chosen set is at most $\varepsilon/2$, which forces $|P_n(A)-P'_n(A)|>\varepsilon/2$ by the triangle inequality. Integrating the conditional lower bound gives
$$
\mathbb P(D_n>\varepsilon)
\le 2\mathbb P\left(\sup_{A\in\mathcal A}|P_n(A)-P'_n(A)|>\varepsilon/2\right).
$$

**Random exchanges.** Let $\sigma_1,\ldots,\sigma_n$ be independent uniform signs in $\{-1,1\}$, on a further independent finite product space. For each deterministic sign vector, exchange $X_i$ and $X'_i$ when $\sigma_i=-1$. This preserves the joint product law: on a measurable rectangle the same $2n$ factors of $P$ are multiplied in permuted order, and rectangles determine the product law. The difference of empirical frequencies on the exchanged samples is
$$
\frac1n\sum_{i=1}^n \sigma_i\bigl(\mathbf 1_A(X_i)-\mathbf 1_A(X'_i)\bigr)
$$
for every $A$ at once. Thus the probability on the right of the symmetrization bound equals the probability that the supremum of the absolute signed averages exceeds $\varepsilon/2$, after averaging over signs as well as samples.

**Fix both samples.** For values $(x_1,\ldots,x_n,x'_1,\ldots,x'_n)$ of the two samples, each signed average depends on $A$ only through its membership vector on this list. There are at most $\Pi_{\mathcal A}(2n)$ such vectors, including when observations coincide. For a fixed vector write $c_i=\mathbf 1_A(x_i)-\mathbf 1_A(x'_i)$, so $|c_i|\le1$. With respect to the signs alone,
$$
\mathbb E_\sigma e^{t\sum_i\sigma_i c_i}
=\prod_{i=1}^n \cosh(tc_i)
\le \exp(nt^2/2).
$$
Indeed, $(2k)!\ge 2^k k!$ by keeping the even factors, so the series for $\cosh u$ is bounded term by term by that for $\exp(u^2/2)$. The expectation factors by sign independence. For $u>0$, exponential Markov at $t=u$ yields
$$
\mathbb P_\sigma\left(\sum_i\sigma_i c_i>nu\right)
\le \exp(-nu^2/2).
$$
Replacing $c_i$ by $-c_i$ gives the same lower-tail bound. Hence, at $u=\varepsilon/2$, a single membership vector contributes at most $2\exp(-n\varepsilon^2/8)$. Take the finite union over the vectors for the fixed sample. The conditional bound is $2\Pi_{\mathcal A}(2n)\exp(-n\varepsilon^2/8)$, uniformly in the sampled values. The sign event before conditioning is measurable by the countable supremum argument. Its conditional probability is a finite average of measurable indicators, so this proof does not require a measurable enumeration of the sample-dependent vectors. Average over both samples and multiply by the factor $2$ from the ghost sample. This proves the stated bound. The constants agree with the original VC inequality. The pairwise exchanges give a direct sign calculation for the fixed-trace probability. $\square$ [Vapnik and Chervonenkis, Lemma 2 and Theorem 2, pp. 268–271](../sources/SOURCES.md#ch12-vc-uniform-law-sources)

## Corollary. Almost sure uniform convergence [Expository]

Under the probability theorem's assumptions, if the VC dimension is finite, then
$$
\mathbb P\left(\lim_{n\to\infty}D_n=0\right)=1.
$$

**Proof.** Fix $\varepsilon>0$. For all sufficiently large $n$ the probability theorem applies. The growth bound gives $\Pi_{\mathcal A}(2n)\le (d+1)(2n)^d$ for $n\ge1$, using $\binom{2n}{j}\le(2n)^j$ for $j\le d$. The sum of the upper bounds converges: the ratio of successive terms of $n^d e^{-n\varepsilon^2/8}$ tends to $e^{-\varepsilon^2/8}<1$. Finitely many initial indices do not affect convergence.

For each $k\ge1$, first Borel–Cantelli applied to $E_{n,k}=\{D_n>1/k\}$ gives a null event $\bigcap_{N\ge1}\bigcup_{n\ge N} E_{n,k}$. Indeed, its probability is at most $\sum_{n\ge N}\mathbb P(E_{n,k})$ for every $N$, which tends to zero. The union of these null events over $k$ is still null. On its measurable complement, for each $k$ eventually $D_n\le1/k$. Since $D_n\ge0$, this is exactly convergence to zero. This argument takes place on the original sample space. $\square$

## Remarks

The probability bound above uses only the growth function at $2n$. Finite VC dimension enters when we turn that count into a polynomial for summation. For real half-lines, the count and rational reduction recover the qualitative CDF conclusion of Glivenko–Cantelli. The sharp Dvoretzky–Kiefer–Wolfowitz bound with Massart’s constant is a separate result. [Glivenko–Cantelli source register](../sources/SOURCES.md#ch12-glivenko-cantelli-sources)

The two samples play different roles in the proof. The independent copy first checks the error at a set chosen from the original sample. After the exchanges, the finite union is taken with both samples fixed, over the patterns actually realized on them. Applying a union bound directly to sets chosen after seeing the original sample would lose the fixed-set probability calculation.

The probability theorem is classical background for Chapter 12. The pinned Lean sources supply the finite shattering theorem and individual probability components. The product-fiber symmetrization, sign argument and almost sure VC law are given here as classical proofs. [Declaration and source map](../sources/SOURCES.md#ch12-vc-uniform-law-sources)
