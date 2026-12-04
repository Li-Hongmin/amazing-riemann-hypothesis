# Kolmogorov’s three-series theorem

**Chapter 12 · Probability companion · [Expository]**

## Motivation

A sequence of independent measurements can have small increments on most trials and still accumulate erratically. For the series $\sum_n X_n$, three questions matter. Do jumps past a fixed threshold occur only finitely often? Do the means of the remaining increments have a finite cumulative sum? Do the centered increments have enough total variance to keep making appreciable excursions? The [strong-law companion](12-kolmogorov-maximal-inequality-and-strong-law.md) gives a bound for the largest excursion in a finite block. Here we apply it to tails of the unnormalized series and prove the converse for bounded increments.

## Worked examples

The theorem below explains the following calculations. All sequences start at $n=1$ unless otherwise indicated.

### Two series of independent signs

Let $\varepsilon_n$ be independent with $\mathbb P(\varepsilon_n=1)=\mathbb P(\varepsilon_n=-1)=1/2$. For either $X_n=\varepsilon_n/n$ or $X_n=\varepsilon_n/\sqrt n$, take $A=1$. All values are retained, including the two possibilities $\pm1$ at $n=1$. The probability and mean columns are identically zero. The variance columns are $1/n^2$ and $1/n$ respectively, since the signs have mean zero and square one.

For the first series,
$$
\sum_{n=m+1}^{\infty}\frac1{n^2}
\le \sum_{n=m+1}^{\infty}\left(\frac1{n-1}-\frac1n\right)=\frac1m
\quad(m\ge 1).
$$
The centered-series estimate below gives almost sure convergence and the tail bound $1/(m a^2)$ for the probability of an excursion strictly larger than $a>0$ from the partial sum at $m$. On every path the sum of absolute values is $\sum_n 1/n=\infty$. In fact, the block $2^j\le n<2^{j+1}$ contributes at least $1/2$ to the harmonic series. The same harmonic sum is the variance column of the second series. The bounded-increment lemma below gives probability zero for convergence to a finite limit.

### Sparse large jumps

For $n\ge2$, take independent variables with $X_n=n$ with probability $p_n$ and $X_n=0$ otherwise. Take $A=1$. Every truncated term is zero, so the mean and variance columns vanish. The probability column consists of the $p_n$.

If $p_n=1/n$, the column diverges. For $N\ge m\ge2$ the probability of no jump between $m$ and $N$, inclusive, is
$$
\prod_{n=m}^{N}\left(1-\frac1n\right)=\frac{m-1}{N}.
$$
It tends to zero for each $m$, so there are infinitely many jumps almost surely. In particular the terms fail to tend to zero.

If $p_n=1/n^2$, the column is finite. In this case the probability of no jump between $m$ and $N$ is
$$
\prod_{n=m}^{N}\left(1-\frac1{n^2}\right)
=\prod_{n=m}^{N}\frac{n-1}{n}\frac{n+1}{n}
=\frac{(m-1)(N+1)}{mN}.
$$
Thus the probability of at least one jump at or after $m$ is exactly $1/m$. Almost surely the original series is a finite sum of jumps. Its expectation is infinite by monotone convergence, since $\sum_{n\ge2}\mathbb E X_n=\sum_{n\ge2}1/n$. This calculation concerns the original variables. The theorem uses the means of the truncated variables.

## Definitions

Fix a probability space $(\Omega,\mathcal F,\mathbb P)$. All random variables are real and Borel measurable. A family is independent when simultaneous Borel tests on any finite set of distinct coordinates have probability equal to the product of their separate probabilities. This makes the finite joint law the product of the marginal laws, by uniqueness on rectangles. Taking inverse images of coordinate tests shows that measurable coordinatewise functions preserve independence. Disjoint finite coordinate blocks have product joint law as blocks, so measurable functions of separate blocks are also independent.

The series $\sum_{n\ge1}X_n$ converges almost surely if $S_N=\sum_{n=1}^N X_n$ converges to a finite real limit outside a measurable null set. Completeness of $\mathbb R$ makes this the pathwise Cauchy condition. Its quantifiers over times and positive rational tolerances give a measurable convergence event.

For $A>0$ define
$$
Y_n(A)=X_n\mathbf 1_{\{|X_n|\le A\}},\qquad
b_n(A)=\mathbb E Y_n(A),\qquad
v_n(A)=\mathbb E[(Y_n(A)-b_n(A))^2].
$$
The truncation is a Borel function of $X_n$ and retains both endpoints of $[-A,A]$. Each $Y_n(A)$ is bounded by $A$ in absolute value, so both moments exist even when the corresponding moments of $X_n$ are infinite. Each centered truncation $Y_n(A)-b_n(A)$ is again a measurable function of its own coordinate. The mean series $\sum_n b_n(A)$ is an ordinary real series in the given order.

## Lemmas

### Independent events and eventual agreement

For events $E_n$, write $\limsup_n E_n=\bigcap_m\bigcup_{n\ge m} E_n$. If $\sum_n\mathbb P(E_n)<\infty$, the probability of this event is bounded by each tail of the sum and is zero. This is the first Borel–Cantelli lemma.

For the second lemma, let the events be independent and let $\sum_n\mathbb P(E_n)=\infty$. Since the complements are coordinate tests as well, for $N\ge m$ we have
$$
\mathbb P\left(\bigcap_{n=m}^{N} E_n^c\right)
=\prod_{n=m}^{N}(1-\mathbb P(E_n))
\le \exp\left(-\sum_{n=m}^{N}\mathbb P(E_n)\right).
$$
Here $1-p\le e^{-p}$ for $0\le p\le1$, including $p=1$. Each tail sum tends to infinity as $N$ increases, and the events in the intersection decrease in $N$. Continuity from above gives probability zero for no occurrence at or after $m$. The countable union of those null events is the event of only finitely many occurrences. Consequently $\mathbb P(\limsup_n E_n)=1$. [Borel–Cantelli in the strong-law companion](12-kolmogorov-maximal-inequality-and-strong-law.md#borelcantelli)

Apply the first lemma to $E_n=\{|X_n|>A\}$ when its probability sum is finite. Almost surely $X_n=Y_n(A)$ for all sufficiently large $n$. The difference of the two partial sums is then a fixed finite real number on each such path, so the two series converge on exactly the same paths within that probability-one set.

### Summable variances give a centered random series

Let $Z_n$ be independent centered real variables with finite second moments and $\sum_n\mathbb E Z_n^2<\infty$. Put $T_0=0$, $T_n=\sum_{j=1}^n Z_j$ and $r_m=\sum_{j>m}\mathbb E Z_j^2$. For $N>m$ and $a>0$, apply the [finite Kolmogorov maximal inequality](12-kolmogorov-maximal-inequality-and-strong-law.md#kolmogorovs-maximal-inequality) to the reindexed block $Z_{m+1},\ldots,Z_N$. Its partial sums are $T_k-T_m$ for $m<k\le N$, so
$$
\mathbb P\!\left(\max_{m<k\le N}|T_k-T_m|>a\right)
\le \frac1{a^2}\sum_{j=m+1}^N\mathbb E Z_j^2
\le \frac{r_m}{a^2}.
$$
The finite maximum events increase with $N$. Their union is exactly $\{\sup_{k\ge m}|T_k-T_m|>a\}$, with a strict threshold so an excursion has a finite witness. By continuity from below this event has probability at most $r_m/a^2$.

Let $D_m=\sup_{j,k\ge m}|T_k-T_j|$. This is a measurable extended nonnegative variable and decreases as $m$ increases. By the triangle inequality,
$$
\mathbb P(D_m>2a)\le
\mathbb P\!\left(\sup_{k\ge m}|T_k-T_m|>a\right)\le \frac{r_m}{a^2}.
$$
For every positive integer $q$, the event that $D_m>2/q$ for every $m$ has probability zero, since it is contained in every event bounded by $q^2r_m\to0$. Outside the union of these null events, for every $q$ some $m$ has $D_m\le 2/q$. This gives the Cauchy condition at every positive tolerance and hence convergence of $\sum_n Z_n$ almost surely. [Durrett, Theorems 2.5.5–2.5.6](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=92)

### Bounded independent increments with divergent total variance

**Lemma.** Let $U_n$ be independent real random variables with $|U_n|\le B$ almost surely for a common finite $B$. If $\sum_n\operatorname{Var}(U_n)=\infty$, the probability that $\sum_n U_n$ has a finite limit is zero. In particular, almost sure convergence forces summable variances.

**Proof.** The case $B=0$ has all variances zero. For $B>0$, fix $t=1/(2B)$. First consider one bounded variable $U$ and write $\phi_U(t)=\mathbb E e^{itU}$. Use independent copies $U,U'$ on the twofold product of its probability space. Fubini applies to the bounded exponentials and gives
$$
|\phi_U(t)|^2=\mathbb E e^{it(U-U')}=\mathbb E\cos(t(U-U')).
$$
The second equality takes real parts of the first. Expanding the square and factoring $\mathbb E(UU')=(\mathbb E U)^2$ gives $\mathbb E(U-U')^2=2\operatorname{Var}(U)$. For $|u|\le1$, Taylor’s formula through degree three with fourth derivative bounded by $1$ gives $\cos u\le 1-u^2/2+u^4/24\le 1-u^2/4$. Because $|t(U-U')|\le1$ almost surely, we obtain
$$
1-|\phi_U(t)|^2\ge \frac{t^2}{2}\operatorname{Var}(U),
\qquad
|\phi_U(t)|^2\le
\exp\left(-\frac{t^2}{2}\operatorname{Var}(U)\right).
$$
The exponential bound uses $1-x\le e^{-x}$. The product of characteristic functions for any finite block sum $W=\sum_{j=m+1}^N U_j$ follows by integrating $\prod_{j=m+1}^N e^{itU_j}$ under the finite product law. Each factor is bounded by $1$ in modulus, so Fubini yields
$$
|\phi_W(t)|\le
\exp\left(-\frac{t^2}{4}\sum_{j=m+1}^N\operatorname{Var}(U_j)\right).
$$

Divergence of the variance sum lets us choose $m_0=0$ and then a finite $m_\ell>m_{\ell-1}$ with variance sum at least $4/t^2$ in that block. For the block sum $W_\ell$ we have $|\phi_{W_\ell}(t)|\le e^{-1}<1/2$. In particular $|1-\phi_{W_\ell}(t)|>1/2$. For any real $u$, $|1-e^{iu}|\le |u|$ by integrating the derivative of $e^{iu}$ along the real interval, and $|1-e^{iu}|\le 2$ by the triangle inequality. With $\delta=1/(4t)>0$, splitting at $|W_\ell|=\delta$ gives
$$
\frac12< |1-\phi_{W_\ell}(t)|
\le \mathbb E|1-e^{itW_\ell}|
\le \frac14+2\,\mathbb P(|W_\ell|>\delta).
$$
Therefore every block has probability at least $1/8$ of an excursion larger than $\delta$. The events $\{|W_\ell|>\delta\}$ are independent because their blocks are disjoint. Their probability sum diverges, so the second Borel–Cantelli lemma gives infinitely many such blocks on a probability-one event. On a path of convergence the two partial sums at $m_\ell$ and $m_{\ell-1}$ tend to the same finite limit, since both indices tend to infinity. Their difference $W_\ell$ would tend to zero, contradicting the fixed positive excursion. This proves the lemma.

## Proof of the three-series theorem

**Theorem (Kolmogorov).** Let $X_1,X_2,\ldots$ be independent real random variables and fix any $A>0$. With $Y_n=Y_n(A)$, the series $\sum_{n\ge1}X_n$ converges almost surely precisely when all three conditions hold.
$$
\sum_{n\ge1}\mathbb P(|X_n|>A)<\infty,\qquad
\sum_{n\ge1}\mathbb E Y_n\text{ converges in }\mathbb R,\qquad
\sum_{n\ge1}\operatorname{Var}(Y_n)<\infty.
$$
In particular the three conditions for some $A>0$ are equivalent to the three conditions for every $A>0$. [Durrett, Theorem 2.5.8](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=93)

**Sufficiency.** Put $Z_n=Y_n-\mathbb E Y_n$. These variables are independent and centered, and $\mathbb E Z_n^2=\operatorname{Var}(Y_n)$. The third condition makes their total variance finite. The centered-series lemma gives a finite almost sure limit for $\sum_n Z_n$. Adding the convergent deterministic series in the second condition gives convergence of $\sum_n Y_n$ on the same full-measure set. Intersect that set with the full-measure set of eventual agreement from the first condition. On the intersection, $\sum_n X_n$ converges.

**Necessity.** On any path where the partial sums of $\sum_n X_n$ have a finite limit, the differences $X_n=S_n-S_{n-1}$ tend to zero. Thus the events $\{|X_n|>A\}$ occur only finitely often almost surely. They are independent as tests of independent variables. If their probabilities had divergent sum, the second Borel–Cantelli lemma would give infinitely many occurrences almost surely. This proves the first condition. It also gives eventual agreement of $X_n$ and $Y_n$ outside a null set, so $\sum_n Y_n$ converges almost surely. The bounded-increment lemma with $U_n=Y_n$ and $B=A$ proves the third condition. Apply the centered-series lemma to $Y_n-\mathbb E Y_n$ using that third condition. On the intersection of the two probability-one convergence sets, the difference of the truncated and centered partial sums converges. That difference is the deterministic sequence $\sum_{n=1}^N\mathbb E Y_n$. The intersection has probability one and is nonempty, so the deterministic sequence has a finite real limit. This proves the second condition.

## Notes

### Changing the cutoff and treating atoms

The proof applies to each fixed $A>0$. The three conditions at one cutoff imply almost sure convergence of the original series. On its convergence event $X_n\to0$, which gives eventual agreement with every positive cutoff on each such path. Applying necessity at any other fixed cutoff proves all three conditions there.

The effect of moving a cutoff can also be seen directly. For $0<a<b$, write $H_n=\{a<|X_n|\le b\}$ and $p_n=\mathbb P(H_n)$. Then
$$
\mathbb P(|X_n|>a)-\mathbb P(|X_n|>b)=p_n,\qquad
Y_n(b)-Y_n(a)=X_n\mathbf 1_{H_n}.
$$
If the probability column at $a$ is summable, then so is $\sum_n p_n$. The difference between the two truncations appears only finitely often almost surely by the first Borel–Cantelli lemma. Moreover $|b_n(b)-b_n(a)|\le b p_n$ and $|\mathbb E Y_n(b)^2-\mathbb E Y_n(a)^2|\le b^2 p_n$. The difference of the squared means is bounded in absolute value by $2b\,|b_n(b)-b_n(a)|$. Subtracting the squared means from the second moments gives $|v_n(b)-v_n(a)|\le3b^2p_n$. Thus the means and variances at the two cutoffs differ by absolutely summable series. To go from $b$ to $a$ when the three conditions are known at $b$, first use sufficiency at $b$ and the independent-event argument at $a$ to obtain the probability column at $a$. Summability at $b$ by itself would give no bound on the shell probabilities.

The shell includes the boundary $|X_n|=b$ and excludes $|X_n|=a$. If one uses $|X_n|<A$ to retain terms, the exact pathwise difference from the convention used here is $X_n\mathbf 1_{\{|X_n|=A\}}$. Once convergence is known, the probability column at $A/2$ dominates the sum of the boundary probabilities, so the same finite-occurrence and moment estimates apply to that change. At a fixed cutoff, $X_n=-A$ deterministically gives $Y_n(A)=-A$, so the variance and strict-exceedance columns vanish and the mean series diverges. This also shows why the mean column is needed.

For a single-variable calculation, let $X$ take $-3,-1,1,3,5$ with respective probabilities $1/8,1/4,1/4,1/4,1/8$. Moving the cutoff from $1$ to $3$ adds exactly the two atoms at $\pm3$, of total probability $3/8$. The mean moves from $0$ to $-3/8+3/4=3/8$. The second moment moves from $1/2$ to $1/2+9\cdot(3/8)=31/8$, so the variance moves from $1/2$ to $31/8-(3/8)^2=239/64$.

### Pinned Lean correspondence

**[Lean, read]** The fixed Mathlib revision supplies independence under measurable coordinate changes and independence of disjoint finite coordinate groups. Its second Borel–Cantelli declaration has the conclusion used here and proves it through the conditional theorem for indicator sums. Its strong-law truncation uses $(-A,A]$ and a growing cutoff in the strong-law proof. The definition in this chapter uses the closed interval and a fixed cutoff. The source register gives declaration locations and actual consumers, including the use of truncation and eventual agreement in the existing strong law. [Pinned declarations and consumers](../sources/SOURCES.md#ch12-three-series-sources)

**[Expository]** The pinned-source search located no declaration of the complete three-series equivalence, the bounded-increment converse or the centered-series theorem in the form used here. The finite maximal inequality comes from the existing classical companion. The Lean characteristic-function product law corresponds to the finite product step in the converse. The quantitative block bound and its application to almost sure convergence are proved above. [Chapter 12](12-galois-representations-and-local-langlands.md#124-lemmas-and-proofs) · [Source register](../sources/SOURCES.md#ch12-three-series-sources)
