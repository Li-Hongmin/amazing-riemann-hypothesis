# Lévy’s conditional Borel–Cantelli counting law

## Motivation

At each stage we can count an occurrence after we see it and assign it a probability just before we see it. Adding the first numbers gives the observed count. Adding the second gives its *compensator*, the cumulative forecast based on what was known at each stage. An early observation can change every later forecast, so the compensator may be finite on some paths and grow without bound on others. Lévy’s law compares the two sums on the same path. It also gives the asymptotic size of the count when the compensator diverges.

**[Expository]** We use the observed-set test for conditional expectation from Chapter 2 and the almost sure limit of a second-moment-bounded martingale from the preceding Doob companions. The normalization uses the same deterministic summation-by-parts principle as the Kronecker proof of a strong law. Here the denominator is chosen from the observations. [Chapter 2 conditional expectation](02-functional-equations-and-primitive-characters.md#l1-conditional-expectation) · [Doob upcrossings](12-doob-upcrossings-and-martingale-convergence.md#theorem-almost-sure-convergence-under-a-uniform-first-moment-bound) · [Closed martingales](12-doob-maximal-and-lp-convergence.md#theorem-closure-and-convergence-in-lp) · [Chapter 12 strong law](12-kolmogorov-maximal-inequality-and-strong-law.md) · [Williams, Chapter 12](https://www.cambridge.org/highereducation/books/probability-with-martingales/B4CFCE0D08930FB46C6E93E775503926/martingales-bounded-in-span-classsup2-span/44BC2CE0284C801B65141DBA6D5BF5B9)

## Two examples

### Repeating a single event

Let $B$ have probability $q\in(0,1)$, let $\mathcal F_0$ be trivial, and let $\mathcal F_n=\sigma(B)$ for every $n\ge1$. Take $A_n=B$ at every stage. Before stage $1$ the probability is $q$. At every later stage the event is already known, so $p_n=\mathbf 1_B$ for $n\ge2$. Thus for $n\ge1$,
$$
N_n=n\mathbf 1_B,\qquad S_n=q+(n-1)\mathbf 1_B.
$$
On $B$ the ratio is $n/(n-1+q)\to1$. On $B^c$ the compensator has limit $q$ and the count is identically zero. In particular the divergence event has probability $q$. The accumulated unconditional forecast equals $nq$ and tends to infinity even though the count is zero on $B^c$.

### Choosing a threshold from the past

On the countable uniform product space let $U_1,U_2,\ldots$ be the coordinate variables, independent and uniform on $[0,1]$. Take $\mathcal F_n=\sigma(U_1,\ldots,U_n)$ with trivial $\mathcal F_0$. At stage $1$ take $A_1=B=\{U_1\le1/2\}$. At stage $n\ge2$, use the past to choose a threshold $t_n$ and take $A_n=\{U_n\le t_n\}$, where
$$
t_n=\frac{\mathbf 1_B}{n}+\frac{\mathbf 1_{B^c}}{n(n-1)}.
$$
We have $p_1=1/2$. For every $C\in\mathcal F_{n-1}$, both $C\cap B$ and $C\cap B^c$ are independent of $U_n$. Integrating on these two pieces gives
$$
\mathbb P(C\cap A_n)=\frac{\mathbb P(C\cap B)}{n}
+\frac{\mathbb P(C\cap B^c)}{n(n-1)}
=\int_C t_n\,d\mathbb P.
$$
This proves $p_n=t_n$. Fresh independent coordinates can produce dependent events. For example, $\mathbb P(A_3\mid A_1)=1/3$, while $\mathbb P(A_3)=1/4$.

Write $H_n=\sum_{k=1}^n 1/k$. The two elementary sums give
$$
S_n=
\begin{cases}
H_n-\tfrac12 &\text{on } B,\\[2pt]
\tfrac32-\tfrac1n &\text{on } B^c,
\end{cases}
$$
using $1/[k(k-1)]=1/(k-1)-1/k$. The counting theorem below gives $N_n/(H_n-1/2)\to1$ almost surely on $B$. Since $\log(n+1)\le H_n\le1+\log n$ by integration, $N_n/\log n\to1$ there as well. On $B^c$ the count is eventually a finite integer almost surely. Its conditional mean there is $1$, since $A_1$ contributes zero on $B^c$ and the later conditional probabilities $1/[k(k-1)]$ sum to $1$. Monotone convergence justifies taking this sum inside the conditional mean on $B^c$.

## Definitions

Fix a probability space $(\Omega,\mathcal A,\mathbb P)$ and an increasing sequence $(\mathcal F_n)_{n\ge0}$ of sub-$\sigma$-algebras. Let $A_n\in\mathcal F_n$ for each $n\ge1$, and set
$$
X_n=\mathbf 1_{A_n},\qquad
p_n=\mathbb E[X_n\mid\mathcal F_{n-1}],\qquad
N_n=\sum_{k=1}^n X_k,\qquad S_n=\sum_{k=1}^n p_k,
\qquad N_0=S_0=0.
$$
The occurrence is observed at stage $n$. Its forecast is *predictable*, meaning here $\mathcal F_{n-1}$-measurable. Use measurable versions of $p_n$. Since $0\le X_n\le1$, order preservation and the fixed-constant property give $0\le p_n\le1$ almost surely. Clipping the version into $[0,1]$ preserves its $\mathcal F_{n-1}$-measurability and makes this bound hold everywhere. In particular $N_n$ and $S_n$ are nondecreasing, with extended limits $N_\infty$ and $S_\infty$.

The observed-set test says $\mathbb E[\mathbf 1_C X_n]=\mathbb E[\mathbf 1_C p_n]$ for every $C\in\mathcal F_{n-1}$. By linearity and bounded approximation by simple functions, the test extends to every bounded $\mathcal F_{n-1}$-measurable multiplier. Applying it with the multiplier times a further observed-set indicator gives the conditional pull-out rule for these bounded random variables. [Chapter 2, the observed-set test](02-functional-equations-and-primitive-characters.md#l1-conditional-expectation)

## Lemma. The prediction error and its second moment

Put $D_n=X_n-p_n$. This is $\mathcal F_n$-measurable and $|D_n|\le1$. Conditional on $\mathcal F_{n-1}$ it has mean zero, and
$$
\mathbb E[D_n^2\mid\mathcal F_{n-1}]
=\mathbb E[X_n^2\mid\mathcal F_{n-1}]
-2p_n\mathbb E[X_n\mid\mathcal F_{n-1}]+p_n^2
=p_n(1-p_n).
$$
Here $X_n^2=X_n$ and every occurrence of $p_n$ can be pulled out because it is bounded and known at stage $n-1$.

For any sequence of bounded predictable real weights $w_k$, the process $W_n=\sum_{k=1}^n w_kD_k$ starts at $W_0=0$ and is a square-integrable martingale. Each summand is adapted and bounded at its own stage, and its conditional expectation at the previous stage is zero. The tower law gives the martingale identity at all earlier stages. For $i<k$, the variable $w_iD_iw_k$ is bounded and $\mathcal F_{k-1}$-measurable, so the test for $D_k$ gives $\mathbb E[w_iD_iw_kD_k]=0$. Expansion of the square and the conditional second moment then give
$$
\mathbb E W_n^2=\sum_{k=1}^n\mathbb E[w_k^2 p_k(1-p_k)].
$$
This orthogonality uses the order of information. In particular, $w_k=1$ gives the error martingale $M_n=N_n-S_n$.

## Lemma. Kronecker’s argument on a path

Let $b_k>0$ be nondecreasing with $b_k\to\infty$. If $\sum_{k\ge1}d_k/b_k$ converges in $\mathbb R$, then $\sum_{k=1}^n d_k/b_n\to0$.

**Proof.** Write $u_k=\sum_{j=1}^k d_j/b_j$ with $u_0=0$ and $u_k\to u$. Summation by parts gives
$$
\frac{\sum_{k=1}^n d_k}{b_n}
=u_n-\frac1{b_n}\sum_{k=1}^{n-1}(b_{k+1}-b_k)u_k.
$$
Replace $u_k$ in the sum by $u+(u_k-u)$. The constant term has coefficient $(b_n-b_1)/b_n\to1$. For any $\epsilon>0$, choose $K$ with $|u_k-u|\le\epsilon$ for $k\ge K$. The finitely many terms with $k<K$ have a fixed total numerator and vanish after division by $b_n$. The remaining absolute contribution is at most $\epsilon$, since the weights are nonnegative and sum to at most $b_n$. The weighted sum therefore tends to $u$, which proves the lemma. Zero increments of $b_k$ cause no difficulty. [Williams, §12.7, p. 117](https://www.cambridge.org/highereducation/books/probability-with-martingales/B4CFCE0D08930FB46C6E93E775503926/martingales-bounded-in-span-classsup2-span/44BC2CE0284C801B65141DBA6D5BF5B9)

## Theorem. Conditional occurrence counts

**[Expository]** There is a measurable set of probability one on which
$$
S_\infty<\infty \quad\Longleftrightarrow\quad N_\infty<\infty,
$$
and, on the part of this set where $S_n\to\infty$,
$$
\frac{N_n}{S_n}\longrightarrow1.
$$
The ratio is taken from the first positive denominator onward on a divergent path. Equivalently, it can be defined arbitrarily at times with $S_n=0$. The hypotheses are the filtration and the adaptedness of the events stated above.

### Proof on the divergent paths

Take $w_k=(1+S_k)^{-1}$. The index $k$ is permitted because *all* terms of $S_k$, including $p_k$, are $\mathcal F_{k-1}$-measurable. Thus $w_k$ is predictable, positive and bounded by $1$. Using $S_k-S_{k-1}=p_k$, path by path we have
$$
\frac{p_k(1-p_k)}{(1+S_k)^2}
\le \frac{p_k}{(1+S_k)^2}
\le \frac1{1+S_{k-1}}-\frac1{1+S_k}.
$$
The last difference equals $p_k/[(1+S_{k-1})(1+S_k)]$, so its denominator is at most $(1+S_k)^2$. The difference telescopes even at stages with $p_k=0$. Summing through $n$ and integrating the bound gives
$$
\mathbb E W_n^2\le \mathbb E\!\left[1-\frac1{1+S_n}\right]\le1.
$$
Cauchy–Schwarz yields $\sup_n\mathbb E|W_n|\le1$. The Doob almost sure convergence theorem for a real submartingale with bounded first absolute moments now gives a measurable probability-one event $G_0$ on which the weighted series has a finite limit. This is the only convergence assertion for martingales needed here. [Doob almost sure convergence](12-doob-upcrossings-and-martingale-convergence.md#theorem-almost-sure-convergence-under-a-uniform-first-moment-bound) · [Pinned convergence declaration and proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Martingale/Convergence.lean#L184-L195)

Fix a path in $G_0$ with $S_\infty=\infty$. Apply the deterministic lemma to $d_k=D_k(\omega)$ and $b_k=1+S_k(\omega)$. The hypotheses are properties of this path, so no interchange of a random denominator and expectation occurs. We get $(N_n-S_n)/(1+S_n)\to0$. For all sufficiently large $n$, $S_n>0$ and
$$
\frac{N_n}{S_n}-1
=\frac{N_n-S_n}{1+S_n}\frac{1+S_n}{S_n}\longrightarrow0.
$$
This also gives $N_n\ge S_n/2$ eventually and hence $N_\infty=\infty$. Its contrapositive gives $N_\infty<\infty\Rightarrow S_\infty<\infty$ on $G_0$.

### Proof on the finite-compensator paths

For each positive integer $m$ define
$$
\tau_m=\inf\{k\ge1:S_k>m\},\qquad \inf\varnothing=\infty .
$$
For each $k\ge1$ we have $\{\tau_m\le k\}=\{S_k>m\}\in\mathcal F_{k-1}$. In particular $\tau_m$ is a stopping time. The gate $I_k^{(m)}=\mathbf 1_{\{k<\tau_m\}}=\mathbf 1_{\{S_k\le m\}}$ is predictable. It excludes the crossing increment itself. In this discrete setting $\tau_m-1$ (taken as $\infty$ when $\tau_m=\infty$) is also a stopping time, since $\{\tau_m-1\le n\}=\{S_{n+1}>m\}\in\mathcal F_n$.

Let $N_n^{(m)}=\sum_{k=1}^n I_k^{(m)}X_k$ and $S_n^{(m)}=\sum_{k=1}^n I_k^{(m)}p_k$. The retained indices form an initial segment. If it is nonempty its last index $j$ satisfies $S_j\le m$, so the retained forecast is $S_j\le m$. The empty segment contributes zero. If the threshold is never exceeded, every increment is retained. Equality with the threshold is allowed. Testing each predictable gate against the conditional expectation gives
$$
\mathbb E N_n^{(m)}=\mathbb E S_n^{(m)}\le m .
$$
As $n$ increases, $N_n^{(m)}$ increases to $N_\infty^{(m)}$. Monotone convergence gives $\mathbb E N_\infty^{(m)}\le m$, so $G_m=\{N_\infty^{(m)}<\infty\}$ has probability one.

On $G_0\cap\bigcap_{m\ge1}G_m$, if $S_\infty<\infty$, choose an integer $m>S_\infty$ on that path. All gates equal one there, so $N_\infty=N_\infty^{(m)}<\infty$. The countable intersection is what permits the path-dependent choice of $m$. The argument uses bounded-time indicator tests and monotone convergence, with no passage of a martingale expectation through an unbounded stopping time.

Finally, to use any other measurable versions of the $p_k$, remove the union of the countably many measurable null sets on which they differ from the chosen clipped versions. On the resulting common probability-one set every finite sum, the two extended limits and the ratio conclusion agree with the ones just proved. The conditional identities used in the moment calculation were identities under integration. There is no remaining family of exceptional sets indexed by all the events used as tests. $\square$

## Notes

### Three assertions with different quantifiers

1. **Marginal divergence** is the deterministic statement $\sum_n\mathbb P(A_n)=\infty$. By monotone convergence it is equivalent to $\mathbb E S_\infty=\infty$ (and to $\mathbb E N_\infty=\infty$).
2. **Almost sure compensator divergence** means $\mathbb P(\{\omega:\forall K\ge1\ \exists n,\ S_n(\omega)>K\})=1$, with $K$ ranging over the positive integers. The threshold index can depend on $\omega$ and $K$.
3. **Almost sure infinite occurrence** means $\mathbb P(\{\omega:\forall j\ge1\ \exists n\ge j,\ \omega\in A_n\})=1$. Because each indicator adds exactly one, this is $\mathbb P(N_\infty=\infty)=1$.

The theorem equates the underlying events in assertions 2 and 3 modulo null sets. In fact on one common set it also treats paths where both limits are finite. Either probability-one assertion implies assertion 1. The converse fails even if infinite occurrence has probability zero.

For an explicit example let $U$ be uniform on $(0,1)$ and $A_n=\{U\le1/n\}$. Use trivial $\mathcal F_0$ and $\mathcal F_n=\sigma(U)$ for $n\ge1$. Then $\mathbb P(A_n)=1/n$, but on each path $U=u>0$ only the integers $n\le 1/u$ occur. In detail $p_1=1$ and $p_n=\mathbf 1_{A_n}$ for $n\ge2$, so
$$
S_n(u)=N_n(u)=\min\{n,\lfloor 1/u\rfloor\},
\qquad \mathbb P(N_\infty\ge k)=1/k .
$$
The finite random limit has infinite mean. This example and the repeated-event example give respective probabilities $0$ and $q$ for the divergence event despite the same marginal-divergence assertion. For the usual independent case with the natural event filtration, each forecast equals its deterministic marginal probability. This recovers the familiar hypotheses and conclusion of the independent lemma already treated in the strong-law companion. [Independent Borel–Cantelli and the strong law](12-kolmogorov-maximal-inequality-and-strong-law.md#borelcantelli)

### Classical sources and the scope of the formal correspondence

In §7 of his 1936 paper, Lévy introduces the conditional probabilities and centered indicators on pp. 21–22. The final statement on p. 24 gives both the finite alternative and the divergent asymptotic equivalence. Williams gives the modern martingale formulation as §12.15, p. 124, of *Probability with Martingales* (1991). His route uses the accumulated conditional variance and bounds it by the compensator. Here the compensator itself supplies the weights, with the same reciprocal telescoping idea. The deterministic step is Kronecker’s lemma. [Lévy, §7 and p. 24](https://www.numdam.org/item/JMPA_1936_9_15__11_0.pdf#page=15) · [Williams, Chapter 12](https://www.cambridge.org/highereducation/books/probability-with-martingales/B4CFCE0D08930FB46C6E93E775503926/martingales-bounded-in-span-classsup2-span/44BC2CE0284C801B65141DBA6D5BF5B9) · [Source record](../sources/SOURCES.md#ch12-conditional-bc-sources)

At the Mathlib pin, the statement of <code>MeasureTheory.ae_mem_limsup_atTop_iff</code> uses the event at time $k+1$ with information at time $k$. The finite-measure proof centers the counts, applies a one-sided stopping argument to the error and its negative, and compares divergence of the two monotone sums. Its conclusion is the almost everywhere agreement of the divergence events. The weighted normalization and ratio proof above are classical exposition. [Pinned conditional Borel–Cantelli proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Martingale/BorelCantelli.lean#L279-L337)

In the A2 spectral construction, the vector functional produces a finite regular Borel measure on the character space. The spectral isometry uses that measure, and the vanishing integral of a nonnegative cutoff test gives almost everywhere character bounds for the same measure. Those data feed the one-step estimate and the E2 assembly. The source record gives the actual calls. This probability companion supplies a separate classical pathwise counting theorem for increasing information on a fixed probability space. [Archive paths and uses](../sources/SOURCES.md#ch12-conditional-bc-sources) · [Chapter 12](12-galois-representations-and-local-langlands.md#124-lemmas-and-proofs)
