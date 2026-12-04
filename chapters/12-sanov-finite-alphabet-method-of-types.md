# Sanov’s theorem for finite alphabets

**Chapter 12 · Probability companion · [Expository] · 75–105 minutes**

## Motivation

A sample mean records one number. A histogram records how often every letter occurs, so it can answer a question about the relative frequency of two letters while leaving the rest free. What sets the exponential cost of such a constraint? Sanov’s theorem says to minimize the relative entropy over the allowed histograms. The method of types explains that cost by counting words with identical histograms.

We use independent finite-product probabilities and the Shannon entropy convention from Chapter 5. Cramér’s theorem gives the corresponding large-deviation bounds for a scalar mean. Here we keep the entire probability vector. [Shannon entropy](FINITE_FOURIER_SHANNON_ENTROPY_TEXTBOOK_EN.md#definitions-and-normalization-expository) · [Cramér’s theorem](12-cramer-large-deviations-for-bounded-iid-means.md)

## A three-letter calculation

Let the law on $(a,b,c)$ be $p=(1/2,1/3,1/6)$. In three trials, the histogram $q=(1/3,2/3,0)$ occurs for $abb$, $bab$ and $bba$. Each word has probability $(1/2)(1/3)^2=1/18$, so the type has probability $1/6$. Equivalently, the multinomial coefficient is $3!/(1!\,2!\,0!)=3$.

With natural logarithms, its relative entropy and corresponding exponential factor are
$$
D(q\|p)=\tfrac13\log(2/3)+\tfrac23\log 2
       =\tfrac13\log(8/3),\qquad e^{-3D(q\|p)}=\tfrac38.
$$
The zero $c$ coordinate contributes zero. The uniform bounds proved below give
$$
\tfrac{3}{512}=\tfrac1{4^3}\tfrac38
\ \le\ \mathbb P_p(L_3=q)=\tfrac16\ \le\ \tfrac38 .
$$
Under the sampling law $q$, those same three words have total probability $3(1/3)(2/3)^2=4/9$. Multiplying $4/9$ by $3/8$ gives $1/6$. This separates the finite counting factor from the cost of changing the sampling law.

## Definitions and statement

Let $A$ be a nonempty finite alphabet of size $m$. Let $X_1,X_2,\ldots$ be independent with common law $p$ on $A$, initially with $p_a>0$ for every $a\in A$. For $n\ge1$ put
$$
N_a(x)=\#\{j\in\{1,\ldots,n\}:x_j=a\},\qquad
L_n(a)=\frac{N_a(X_1,\ldots,X_n)}n
      =\frac1n\sum_{j=1}^n\mathbf 1_{\{X_j=a\}} .
$$
Every sample index contributes to exactly one count. Thus $L_n$ belongs to the simplex
$$
\Delta(A)=\{q\in\mathbb R^A:q_a\ge0,\ \textstyle\sum_{a\in A}q_a=1\}.
$$
Use its relative Euclidean topology, or equivalently the topology from $\|q-r\|_1=\sum_a|q_a-r_a|$. An **$n$-type** is a vector in $\Delta(A)$ whose coordinates are integer multiples of $1/n$. Write $\mathcal T_n$ for their set and $T_n(q)$ for the words of type $q$.

For $p$ of full support, define
$$
H(q)=-\sum_{a:q_a>0}q_a\log q_a,\qquad
D(q\|p)=\sum_{a:q_a>0}q_a\log\frac{q_a}{p_a}
       =-H(q)-\sum_{a\in A}q_a\log p_a .
$$
The convention $0\log 0=0$ denotes the continuous extension of $u\log u$ from $u>0$. Indeed, for $u=e^{-v}\downarrow0$ the product is $-ve^{-v}\to0$. Since the other terms are linear in $q$, $D(\cdot\|p)$ is continuous on the entire simplex. Gibbs’ inequality gives $D(q\|p)\ge0$, with equality exactly at $p$. In the finite setting, $\log v\le v-1$ for $v>0$, strictly unless $v=1$, gives
$$
D(q\|p)\ \ge\ \sum_{a:q_a>0}(q_a-p_a)
           = 1-\sum_{a:q_a>0}p_a\ \ge\ 0 .
$$
Equality requires $p_a/q_a=1$ at every positive coordinate of $q$ and no $p$ mass on the remaining coordinates. This argument also gives Gibbs’ inequality whenever the first law is supported on the support of the second.

### Zero probabilities and empty sets

For event probabilities, $\log 0=-\infty$ in the extended real line. For sets, $\inf\varnothing=+\infty$ and $e^{-n(+\infty)}=0$ for $n>0$. A non-type has probability zero at size $n$, even under full support. A type can have probability zero under a law with missing letters. The factorial convention $0!=1$ and the product convention $0^0=1$ in a count formula both express that a letter used zero times makes no contribution to that product.

**Theorem (finite-alphabet Sanov).** The laws of $L_n$ satisfy an LDP on $\Delta(A)$ with speed $n$ and good rate function $D(\cdot\|p)$. For every relatively closed $F$ and relatively open $O$,
$$
\limsup_{n\to\infty}\frac1n\log\mathbb P_p(L_n\in F)
   \le -\inf_{q\in F}D(q\|p),
\qquad
\liminf_{n\to\infty}\frac1n\log\mathbb P_p(L_n\in O)
   \ge -\inf_{q\in O}D(q\|p).
$$
A good rate function is lower semicontinuous with compact finite sublevel sets. Here the simplex is closed and bounded in a finite-dimensional space, so it is compact. Continuity of $D$ therefore makes each sublevel compact.

## Lemma 1. The probability of a type

For $q\in\mathcal T_n$ write $k_a=nq_a$. The type count is bounded by $|\mathcal T_n|\le(n+1)^m$, since a vector of counts has $m$ coordinates, each in $\{0,\ldots,n\}$. For any sampling law $r$,
$$
\mathbb P_r(L_n=q)=\frac{n!}{\prod_{a\in A}k_a!}\prod_{a\in A}r_a^{k_a}.
$$
Indeed, choose the positions for the first letter, then the positions for the second among those still free, and continue through the alphabet. The product of successive binomial coefficients telescopes to the factorial quotient. Independence gives each word mass $\prod_{j=1}^n r_{x_j}=\prod_a r_a^{k_a}$, and the word events are disjoint.

Under the sampling law $q$, the type $q$ has positive probability since each letter used in it has positive $q$-mass. For full-support $p$, the ratio of the two word probabilities on $T_n(q)$ is constant. The same ratio holds for the entire type:
$$
\mathbb P_p(L_n=q)
   =e^{-nD(q\|p)}\mathbb P_q(L_n=q).
$$
Only the coordinates with $k_a>0$ enter the ratio, which is $\prod_{a:k_a>0}(p_a/q_a)^{k_a}$. The factor $\mathbb P_q(L_n=q)\le1$ gives the upper bound.

For the lower bound, let $\ell$ be any count vector of total $n$. Under the law $q=k/n$, its mass is
$$
\frac{n!}{n^n}\prod_{a\in A}\frac{k_a^{\ell_a}}{\ell_a!}.
$$
For a fixed integer $k>0$, the ratio of consecutive values of $k^j/j!$ at $j+1$ and $j$ is $k/(j+1)$. The values increase up to $j=k-1$, tie at $j=k$, and decrease thereafter. Thus $j=k$ attains the maximum. For $k=0$ the value at $j=0$ is $1$ and every later value is $0$. Each coordinate factor is therefore maximized by $\ell_a=k_a$, and those choices together sum to $n$. The type $q$ attains the largest mass under its own law. The type masses sum to one, so this maximum is at least $1/|\mathcal T_n|\ge(n+1)^{-m}$. We conclude
$$
(n+1)^{-m}e^{-nD(q\|p)}
\ \le\ \mathbb P_p(L_n=q)\ \le\ e^{-nD(q\|p)} .
$$
Taking the sampling law to be $q$ also shows $(n+1)^{-m}e^{nH(q)}\le |T_n(q)|\le e^{nH(q)}$, since each word under $q$ has mass $e^{-nH(q)}$. The bounds are uniform even on the boundary of the simplex. $\square$

## Lemma 2. Approximation by types at every sample size

Fix $q\in\Delta(A)$. Start with $k_a=\lfloor nq_a\rfloor$. The integer $R=n-\sum_a k_a$ is the sum of the fractional parts of $nq_a$, so $0\le R<m$. If $R>0$, at least $R$ coordinates have a strictly positive fractional part because each such part is less than $1$. Add one to $k_a$ at $R$ distinct such coordinates. The resulting counts sum to $n$, are nonnegative, and each differs from $nq_a$ by less than $1$. Their type $q^{(n)}$ satisfies
$$
\|q^{(n)}-q\|_1\le m/n .
$$
A zero coordinate stays zero because its fractional part is zero. This construction works for each $n$, including near the boundary. For example, for $q=(1/3,2/3,0)$ and $n=4$, the initial counts $(1,2,0)$ leave one remaining position. Giving it to $b$ produces $(1,3,0)$ and $q^{(4)}=(1/4,3/4,0)$. $\square$

## Proof of Sanov’s theorem

**Closed-set upper bound.** If $F$ is empty the conventions give the claim. Otherwise $F$ is compact and continuity gives a minimizer $q_F$ of $D(\cdot\|p)$ in $F$. For each $n$, add the masses of the types in $F$ and apply Lemma 1:
$$
\mathbb P_p(L_n\in F)
=\sum_{q\in F\cap\mathcal T_n}\mathbb P_p(L_n=q)
\le (n+1)^m e^{-n D(q_F\|p)} .
$$
This holds also when the sum is empty. Divide the logarithm by $n$ and use $m\log(n+1)/n\to0$. The counting argument in fact works with the infimum over any fixed subset of the simplex.

**Open-set lower bound.** If $O$ is empty the claim holds. Otherwise fix any $q\in O$. By Lemma 2 the types $q^{(n)}$ converge to $q$, so they belong to $O$ for all sufficiently large $n$. The individual lower bound gives
$$
\frac1n\log\mathbb P_p(L_n\in O)
\ge -D(q^{(n)}\|p)-\frac{m\log(n+1)}n .
$$
The right-hand side tends to $-D(q\|p)$ by continuity, including when some $q_a=0$. Take the supremum of these lower bounds over $q\in O$. This proves the full lower bound. $\square$

For a Borel set $B$, apply monotonicity to $B^\circ\subseteq B\subseteq\overline B$ for the usual interior and closure bounds. If the infima on the interior and the closure agree, both bounds give a logarithmic limit.

## Notes

### A constraint on the ratio of two letters

Return to $p=(1/2,1/3,1/6)$. Consider the event that $b$ occurs at least as often as $a$. This constrains the ratio $N_a:N_b$ alone, with ties and the case $N_a=N_b=0$ included through the inequality. In histogram space it is $F=\{r:r_a\le r_b\}$, a closed set. Use the reweighted distribution
$$
t=\tfrac12\log(3/2),\qquad
Z=p_a e^{-t}+p_b e^t+p_c
  =2\sqrt{p_a p_b}+p_c=\tfrac{1+2\sqrt6}{6},
\qquad
r^*=\frac{(\sqrt6,\sqrt6,1)}{1+2\sqrt6}.
$$
The coordinates of $r^*$ are $(p_a e^{-t},p_b e^t,p_c)/Z$. Expanding the logarithms gives, for every $r\in\Delta(A)$,
$$
D(r\|p)=D(r\|r^*)+t(r_b-r_a)-\log Z .
$$
On $F$ the Gibbs term and the difference term are nonnegative. At $r^*$ both vanish, and the equality case of Gibbs makes $r^*$ the unique minimizer. The infimum on $O=\{r:r_b>r_a\}$ is also $-\log Z$. For $0<\varepsilon<1$, the vector $(1-\varepsilon)r^*+\varepsilon\delta_b$ belongs to $O$ and its KL tends to $D(r^*\|p)$. The two LDP bounds, using $O\subset F$, give
$$
\lim_{n\to\infty}\frac1n\log\mathbb P_p(N_a\le N_b)
=\log Z,\qquad
\mathbb P_p(N_a\le N_b)=\exp\{-n\log(6/(1+2\sqrt6))+o(n)\}.
$$

### A thin closed event can miss the type grid

Take $B=\{(1/3,2/3,0)\}$ from the first example. It is closed with empty relative interior. For $3\mid n$ the point is a type, so the two type bounds squeeze its normalized log probability to $-D(q\|p)=-\tfrac13\log(8/3)$ along that subsequence. For $3\nmid n$ the probability is zero. The full limsup is $-\tfrac13\log(8/3)$ and the full liminf is $-\infty$. The closed-set upper bound holds, and there is no logarithmic limit for this event.

### A law with missing letters

Let $S=\{a:p_a>0\}$. With probability one each sample word belongs to $S^n$, since the finite union of the events that one coordinate lies outside $S$ has probability zero. The law restricted to $S$ still sums to one. Identify $\Delta(S)$ with the closed face of $\Delta(A)$ obtained by inserting zeros outside $S$. Extend the rate by
$$
D(q\|p)=
\begin{cases}
\displaystyle\sum_{a\in S:\,q_a>0}q_a\log(q_a/p_a),& q\in\Delta(S),\\
+\infty,& q\notin\Delta(S).
\end{cases}
$$
Thus a coordinate with $q_a=p_a=0$ contributes zero, and $q_a>0=p_a$ gives infinite cost. Intersect a closed or open test set with $\Delta(S)$. Its intersection has the corresponding relative topology on the face, its probability is unchanged, and its rate infimum is the same as in the original test set. Apply the full-support proof on $S$, including empty intersections. The finite sublevel sets are closed in the compact face and hence compact in $\Delta(A)$. For a supported type the finite-$n$ bound holds with $|S|$ in place of $m$. An unsupported type has zero mass, so both bounds with the infinite rate are zero. The face can be a single point, in which case the histogram is deterministic.

### Reading the rate for a sample mean

For a score $g:A\to\mathbb R$, the continuous map $T(q)=\sum_a q_a g(a)$ sends $L_n$ to the mean of the scores. The preimages of closed and open sets give the contraction rate
$$
J(x)=\inf_{q:T(q)=x}D(q\|p).
$$
For comparison with Cramér’s rate, put $M(t)=\sum_a p_a e^{tg(a)}$ and $p_t(a)=p_a e^{tg(a)}/M(t)$ on the support of $p$. On a fiber $T(q)=x$, the entropy identity is $D(q\|p)=D(q\|p_t)+tx-\log M(t)$. In the interior of the score range the tilted mean from Cramér’s Lemma 1 attains $x$, making the Gibbs term zero for that tilt. At either extreme, a finite-cost fiber requires all mass on the letters with that extreme score. Conditioning $p$ on those letters minimizes KL by the same Gibbs inequality, giving minus the log of their total $p$-mass, the endpoint value in Cramér’s Lemma 2. Outside the supported score interval the rate is infinite. For a constant score on the support the only finite rate is zero at that score. [Cramér’s tilted mean](12-cramer-large-deviations-for-bounded-iid-means.md#lemma-1-tilting-the-law-and-differentiating-the-log-moment) · [Cramér’s endpoint rates](12-cramer-large-deviations-for-bounded-iid-means.md#lemma-2-the-rate-on-the-interval-and-at-its-endpoints)

The iid assumption pays for the word probabilities. For instance, taking all $X_j$ equal to a single draw of law $p$ leaves the one-coordinate law fixed but gives only constant-letter histograms at every size. With $m>1$ and $p$ of full support, a small open ball around $p$ misses those vertices, has probability zero, and has rate infimum zero under the iid formula. The proof also uses a fixed finite $m$ for the polynomial bound and a fixed relatively open set for eventual inclusion of the approximating types.

### Reading route and sources

Allow 15 minutes for the first example and conventions, 30 for the modal bound and type approximation, and 30–60 for the LDP, support extension and notes. As a check, derive the conditional minimizer for the reverse ratio event $r_a\ge r_b$ without tilting. Its set contains $p$, and $p$ belongs to its strict interior, so Gibbs and the two LDP bounds give exponent zero. Then prove the same exponent for the strict event $r_a>r_b$.

The complete textbook proof is a classical supplement [Expository]. The fixed declarations supply finite mass functions, product rectangles, finite counts, multinomial identities and entropy ingredients. The source register marks the named bodies that were read [Lean, read] and records the actual uses of those ingredients in the archive. The fixed-source search located no complete finite-alphabet Sanov declaration or A2 empirical-type call. [Source register](../sources/SOURCES.md#ch12-sanov-sources) · [Chapter 12](12-galois-representations-and-local-langlands.md#124-lemmas-and-proofs)
