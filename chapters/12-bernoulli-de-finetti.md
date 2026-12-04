# De Finetti’s representation for exchangeable Bernoulli sequences

**Chapter 12 · P14 probability companion · [Expository] · 60–120 minutes**

## Motivation

Suppose a record of zeros and ones has a law that is unchanged when any finite set of trial labels is permuted. A model with one randomly chosen coin bias has this symmetry. Conditional on the bias, the trials have independent Bernoulli laws. Averaging over the bias creates dependence, since the early observations give information about the bias shared by later trials. De Finetti’s theorem shows that every infinite binary sequence with the stated symmetry has such a representation in law, with a unique distribution of the bias.

The proof uses the law of the observed fraction of ones in a long prefix. Sampling trial labels without replacement recovers the original law of a short word. Sampling with replacement gives independent draws when the long prefix is fixed. The chance of drawing a label twice bounds the difference. Compactness then gives a limit distribution for the fraction. The reverse construction uses the existence interface for compatible finite path laws. [Finite probability models](07-finite-markov-chains.md) · [Weak sequential compactness](12-weak-sequential-compactness-of-probabilities.md) · [Kolmogorov extension for finite-state paths](12-finite-state-kolmogorov-extension.md)

## Example of one random bias shared by all trials

Choose a parameter $\theta$ with density $2\theta$ on $[0,1]$, the $\operatorname{Beta}(2,1)$ law, and use independent trials with success probability $\theta$ at any fixed parameter. The probability of the ordered word $1010$ after averaging is
$$
2\int_0^1 \theta^3(1-\theta)^2\,d\theta
=2\left(\frac14-\frac25+\frac16\right)=\frac1{30}.
$$
The word $1100$ has the same probability. The event of exactly two ones in four trials is the disjoint union of six such words and has probability $1/5$. The distinction between a word and a count will matter in the proof.

## Definitions and theorem

Let $X_1,X_2,\ldots$ be measurable $\{0,1\}$-valued random variables on one probability space with law $P$ on its events. A finite block $(X_1,\ldots,X_N)$ is **exchangeable** if permuting its $N$ coordinates preserves its joint distribution. An infinite sequence is **exchangeable** if this holds for every $N$. Equivalently, its law on $\{0,1\}^{\mathbb N}$ is invariant under every permutation of the positive integers that moves only finitely many indices. Indeed, any permutation of a prefix extends by the identity. In the other direction, a finite permutation and any tested cylinder both fit inside some prefix. Cylinders determine the path law.

For a word $a=(a_1,\ldots,a_n)$, let $[a]$ denote the event $X_1=a_1,\ldots,X_n=a_n$. Put $s=\sum_{j=1}^n a_j$ and
$$
f_a(t)=\prod_{j=1}^n b_t(a_j)=t^s(1-t)^{n-s},
\qquad b_t(1)=t,\quad b_t(0)=1-t.
$$
A factor raised to exponent zero is $1$, including at the endpoints. Thus $f_a$ is continuous on the closed interval and is the probability of the word under the independent product of $n$ Bernoulli laws with parameter $t$. The empty word has probability $1$.

**Theorem (Bernoulli de Finetti representation).** If $(X_j)_{j\ge1}$ is exchangeable, there is a unique Borel probability $\mu$ on $[0,1]$ such that for every $n$ and every word $a$ of length $n$,
$$
P([a])=\int_{[0,1]} t^s(1-t)^{n-s}\,d\mu(t).
$$
The same formula holds with $X_1,\ldots,X_n$ replaced by $X_{i_1},\ldots,X_{i_n}$ for any ordered list of distinct indices. Conversely, each Borel probability $\mu$ on $[0,1]$ gives an exchangeable path law by this formula.

## The collision bound for a finite prefix

Suppose $(X_1,\ldots,X_N)$ is exchangeable and $1\le n\le N$. Define the empirical fraction and its pushforward law by
$$
T_N=\frac{X_1+\cdots+X_N}{N},\qquad \mu_N=(T_N)_{\#}P.
$$
Here $(T_N)_{\#}P(B)=P(T_N\in B)$ for each Borel set $B$. **Lemma.** With $(N)_n=N(N-1)\cdots(N-n+1)$, each word $a$ satisfies
$$
\left|P([a])-\int_{[0,1]} f_a(t)\,d\mu_N(t)\right|
\le 1-\frac{(N)_n}{N^n}
\le \frac{n(n-1)}{2N}.
$$

**Proof.** On an auxiliary finite product, choose $J_1,\ldots,J_n$ independently and uniformly in $\{1,\ldots,N\}$, independently of the block. Fix a realization $x=(x_1,\ldots,x_N)$ of the block with $k$ ones. Over the random indices, the sampled entries $x_{J_1},\ldots,x_{J_n}$ have the independent Bernoulli product law with parameter $k/N$. Thus for the event $A=\{X_{J_1}=a_1,\ldots,X_{J_n}=a_n\}$,
$$
P(A)=\mathbb E[f_a(T_N)]=\int_{[0,1]}f_a(t)\,d\mu_N(t),
$$
where we also use $P$ for the probability on the enlarged space.

Let $D$ be the event that all the indices $J_j$ are distinct. Its probability is $(N)_n/N^n>0$. Given $D$, the tuple of indices is uniform over ordered injective tuples. Each such tuple extends to a permutation of the $N$ labels, so exchangeability gives $P(A\mid D)=P([a])$ by averaging over these tuples. Equivalently, in a fixed block with $k$ ones the sampling probability given $D$ is
$$
\frac{(k)_s(N-k)_{n-s}}{(N)_n},
$$
with a falling factorial zero if there are too few labels and with $(k)_0=1$. The numerator fills the prescribed one-slots and zero-slots in order. Averaging this fraction over the block also gives $P([a])$.

Now $P(A)-P(A\mid D)=P(A\cap D^c)-P(D^c)P(A\mid D)$. Both terms on the right lie in $[0,P(D^c)]$, so their difference has absolute value at most $P(D^c)$. This argument includes $n=1$, when there is no collision. A union bound over the $n(n-1)/2$ unordered pairs of positions gives $P(D^c)\le n(n-1)/(2N)$ because any pair ties with probability $1/N$. □

## Proof of the representation

**Existence.** Start with the entire infinite exchangeable sequence. Every $\mu_N$ is a Borel probability on the same compact interval. By weak sequential compactness, there are strictly increasing indices $N_j$ and a probability $\mu$ on $[0,1]$ with $\mu_{N_j}\Rightarrow\mu$. That convergence means convergence of the integrals of every continuous real test on the interval. Choose this subsequence once. For any $n$ and any word $a$, all sufficiently large $N_j$ are at least $n$, so the collision bound and weak convergence give
$$
P([a])=\lim_{j\to\infty}\int_{[0,1]} f_a(t)\,d\mu_{N_j}(t)
=\int_{[0,1]} f_a(t)\,d\mu(t).
$$
The test $f_a$ can be a mixed word polynomial, with both ones and zeros. The same subsequence and the same $\mu$ work for every length and word. For an ordered tuple of distinct indices, take a prefix containing them and extend the tuple to a permutation of that prefix. This reduces the probability to $P([a])$.

**Uniqueness.** If probabilities $\mu$ and $\nu$ both represent the sequence, the all-one word of length $r$ gives equality of their integrals of $t^r$ for every $r\ge1$. Their masses give the equality for $r=0$. By linearity the integrals agree for polynomials. By the Weierstrass approximation theorem, for each $g\in C([0,1],\mathbb R)$ there are polynomials $p$ with arbitrarily small $\|g-p\|_\infty$. The error in comparing the two integrals of $g$ is at most $2\|g-p\|_\infty$, so they agree on all continuous tests. For each $0\le x\le1$, the continuous functions
$$
g_m(t)=\max\{0,1-m\max\{t-x,0\}\}
$$
converge pointwise to the indicator of $[0,x]$ and are bounded by one. Bounded convergence gives $\mu([0,x])=\nu([0,x])$. These intervals are closed under finite intersections and generate the Borel sets of $[0,1]$. The finite-measure uniqueness theorem on a generating intersection-stable family gives $\mu=\nu$. □

## Constructing the exchangeable path law

Fix a Borel probability $\mu$ on $[0,1]$. For each $n$ set $q_n(a)=\int f_a\,d\mu$ on the finite set of binary words of length $n$. These are nonnegative weights, with $q_0(\varnothing)=1$ where $\varnothing$ is the empty word. For each word $a$,
$$
q_{n+1}(a0)+q_{n+1}(a1)
=\int_{[0,1]} f_a(t)((1-t)+t)\,d\mu(t)=q_n(a).
$$
Summing over the words proves normalization at each level by induction. The same equality proves compatibility of the finite probability measures under forgetting the last coordinate. The finite-state Kolmogorov extension theorem now gives the unique probability on the binary path space with those marginals. Its coordinate process is exchangeable because each $q_n(a)$ depends only on the number of ones. [Finite-state path measure existence and uniqueness](12-finite-state-kolmogorov-extension.md#definitions-and-theorem)

For the conditional interpretation, at a fixed $t$ let $Q_t$ be the path law from the same extension interface with $\mu=\delta_t$. On word cylinders, $t\mapsto Q_t([a])=f_a(t)$ is continuous. The events $B$ for which $t\mapsto Q_t(B)$ is Borel form a Dynkin system, by the probability identities for complementation and disjoint countable unions. Word cylinders together with the empty set form an intersection-stable generating family, so measurability holds for every path event. Thus $Q_t$ is a probability kernel. The standard measure–kernel product with first marginal $\mu$ has
$$
P(\theta\in H,\ (X_j)_{j\ge1}\in B)=\int_H Q_t(B)\,d\mu(t)
$$
for Borel $H\subseteq[0,1]$ and path events $B$. Each conditional finite law under this kernel is an independent Bernoulli product. The resulting path marginal has cylinders $q_n$. This realizes the representation on a space with a bias coordinate.

## Hand calculations and remarks

**Four trials under the $\operatorname{Beta}(2,1)$ mixture.** For nonnegative integers $u,v$, integration by parts in $\int_0^1 t^u(1-t)^v\,dt$ reduces $v>0$ by one and multiplies the resulting integral with exponent $u+1$ by $v/(u+1)$. Starting from $v=0$ gives $u!v!/(u+v+1)!$. Therefore a particular length-$n$ word with $s$ ones has probability $2(s+1)!(n-s)!/(n+2)!$. In particular:

| Ones $s$ | Example of an ordered word | Probability of each such word | Number of words |
|---:|:---:|---:|---:|
| 0 | $0000$ | $1/15$ | 1 |
| 1 | $1000$ | $1/30$ | 4 |
| 2 | $1010$ | $1/30$ | 6 |
| 3 | $1101$ | $1/15$ | 4 |
| 4 | $1111$ | $1/3$ | 1 |

Multiplying the probabilities by their respective multiplicities and summing gives $1$. Given any word $a$ of positive probability, predicting the next one means dividing the probability of $a1$ by the probability of $a$. For this mixture the ratio of the two factorial expressions is
$$
P(X_{n+1}=1\mid[a])=\frac{s+2}{n+3}.
$$
After $1010$, for instance, the probability of the continuation $10101$ is $2/105$, and the predicted probability is $(2/105)/(1/30)=4/7$. The unconditional success probability is $\int_0^1 2t^2\,dt=2/3$. The joint probability of two ones is $\int_0^1 2t^3\,dt=1/2$, and therefore
$$
\operatorname{Cov}(X_1,X_2)=\frac12-\left(\frac23\right)^2=\frac1{18}>0.
$$

**What the one-dimensional marginal tells us.** In any infinite exchangeable binary model, the marginal success probability is $p=\int t\,d\mu(t)$ and the two-ones probability is $\int t^2\,d\mu(t)$. Their covariance is the variance of the bias under $\mu$. The iid law with bias $2/3$ has mixing law $\delta_{2/3}$ and the same marginal as the beta mixture, with covariance zero. Within the infinite exchangeable class, a zero covariance forces the bias to be constant $\mu$-almost surely, which makes all the finite laws independent products. Exchangeability alone allows the positive covariance calculated above.

**Two exchangeable trials that cannot be extended.** Put mass $1/2$ on each of $10$ and $01$. Swapping the labels preserves the law, and each coordinate has variance $1/4$. The joint success probability is zero, so the covariance is $-1/4$. The representation would give a nonnegative covariance if there were an infinite exchangeable extension. There is also a direct obstruction. In an exchangeable extension of length $m\ge2$, put $v=\operatorname{Var}(X_1)$ and $c=\operatorname{Cov}(X_1,X_2)$. Every pair of distinct coordinates has covariance $c$, so
$$
0\le\operatorname{Var}\left(\sum_{i=1}^{m} X_i\right)
=mv+m(m-1)c,
\qquad c\ge -\frac{v}{m-1}.
$$
For $v=1/4$ and $c=-1/4$, the variance at $m=3$ would be $-3/4$. Thus even a three-coordinate extension is impossible. Letting $m$ grow in the general bound also explains directly why infinite exchangeability forces nonnegative covariance.

**Classical sources and formal reading.** The representation is due to Bruno de Finetti. Chapter III of his 1937 exposition develops the binary case through equivalent events and prediction. Werner Kirsch’s modern proof identifies the law through moments of empirical frequencies. Persi Diaconis and David Freedman develop the comparison of sampling with and without replacement for finite exchangeable laws. The estimate here compares the two ways of sampling trial labels by conditioning on the collision-free event. The pinned Lean reading supplies component interfaces for finite product reindexing, pushforward, weak compactness and kernel integration. The proof above is a classical [Expository] supplement. [Classical references and pinned declarations](../sources/SOURCES.md#ch12-bernoulli-de-finetti-sources)
