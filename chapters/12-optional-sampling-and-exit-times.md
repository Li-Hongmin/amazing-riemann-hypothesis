# Optional sampling and exit times

## Motivation

At a deterministic time $n$, the martingale law tests the future against every event known at time $n$. When the observation ends at a random time, the test must still be possible using only what has been seen. A second question arises if the observation has no deterministic deadline. Even if it ends almost surely, the terminal value may have an expectation different from the expectations at every truncated deadline.

This classical probability companion [Expository] continues the [Doob convergence chapter](12-doob-upcrossings-and-martingale-convergence.md). It uses the [observed-set characterization of conditional expectation](02-functional-equations-and-primitive-characters.md#l1-conditional-expectation) and the closure theorem for real uniformly integrable (UI) martingales.

## A two-toss example

Toss a fair coin twice independently, recording heads as $+1$ and tails as $-1$. Let $M_n$ be the sum through time $n$ for $n=0,1,2$. Stop at $\sigma=1$ after an initial head and at $\sigma=2$ after an initial tail. Compare with the fixed terminal time $\tau=2$.

The observer at $\sigma$ can distinguish three cells: $\{HH,HT\}$, $\{TH\}$ and $\{TT\}$. On the first cell the time-two values are $2$ and $0$, each with conditional probability $1/2$, so their conditional mean is $1$. On the singleton cells the values are $0$ and $-2$. These three means are precisely $M_\sigma$. The event that the second toss is a head cannot be decided at $\sigma$: its intersection with $\{\sigma=1\}$ is $\{HH\}$, which is invisible after only one toss. Conversely, the stop time alone has the same value on $TH$ and $TT$, although the observer at the stop distinguishes them.

## Definitions and stopping-event tests

Fix a probability space $(\Omega,\mathcal F,\mathbb P)$ and an increasing filtration $(\mathcal F_n)_{n\ge 0}$ of sub-$\sigma$-algebras of $\mathcal F$. A real process is adapted if each $M_n$ is $\mathcal F_n$-measurable. It is a martingale if also $M_n\in L^1$ and $\mathbb E[M_j\mid\mathcal F_i]=M_i$ almost surely for every $0\le i\le j$. Write $\int_A Y$ for $\int_A Y\,d\mathbb P$. For integrable $Y$, the conditional expectation given $\mathcal G$ is characterized by $\mathcal G$-measurability, integrability and equality of $\int_A$ with that of $Y$ on all $A\in\mathcal G$. In this probability space each such event has finite measure.

A **stopping time** $\rho$ takes values in $\{0,1,\ldots\}\cup\{\infty\}$ and satisfies $\{\rho\le n\}\in\mathcal F_n$ for every finite $n$. Equivalently, $\{\rho=n\}\in\mathcal F_n$ for every finite $n$. For $n>0$ use $\{\rho=n\}=\{\rho\le n\}\setminus\{\rho\le n-1\}$, and for $n=0$ the two tests coincide. The converse follows by taking the finite union over $k\le n$. In what follows, order between stopping times and deterministic bounds are pointwise unless qualified.

The information at $\rho$ is the **stopping $\sigma$-algebra**

$\displaystyle
\mathcal F_\rho
=\{A\in\mathcal F:\ A\cap\{\rho\le n\}\in\mathcal F_n
                     \text{ for every finite }n\}.
$

The requirement $A\in\mathcal F$ also applies to the part on $\{\rho=\infty\}$. Each finite-time test can equivalently be written $A\cap\{\rho=n\}\in\mathcal F_n$, by differences and finite unions as above. The set $\Omega$ passes the test. For a complement use
$A^c\cap\{\rho\le n\}=\{\rho\le n\}\setminus(A\cap\{\rho\le n\})$.
For a countable union, intersect each term with $\{\rho\le n\}$ and take their union in $\mathcal F_n$. This proves the $\sigma$-algebra assertion. For a constant time $k$, the test at $k$ gives just $\mathcal F_k$, and every $A\in\mathcal F_k$ passes the tests at all other times by emptiness for $n<k$ and nesting for $n\ge k$.

Several useful tests follow directly.

- If $\sigma\le\tau$ and $A\in\mathcal F_\sigma$, then $A\cap\{\tau\le n\}=(A\cap\{\sigma\le n\})\cap\{\tau\le n\}$ belongs to $\mathcal F_n$. Thus $\mathcal F_\sigma\subseteq\mathcal F_\tau$.
- If $A\in\mathcal F_\sigma$ and $A_N=A\cap\{\sigma\le N\}$, then $A_N\in\mathcal F_{\sigma\wedge N}$. For $n<N$, its time-$n$ test gives $A\cap\{\sigma\le n\}$. For $n\ge N$, its test gives $A_N$, an event already in $\mathcal F_N$. Here $\rho\wedge N=\min(\rho,N)$ is a stopping time since its by-time event is $\{\rho\le n\}$ for $n<N$ and $\Omega$ for $n\ge N$.
- If $X$ is adapted and $B\subseteq\mathbb R$ is Borel, the first entrance $\inf\{j\ge0:X_j\in B\}$, with $\inf\varnothing=\infty$, is a stopping time. Its by-time event is $\bigcup_{j=0}^n\{X_j\in B\}$.

## Lemma. Stopped values and the stopped process

For an adapted real process $M$, define $M_\rho=M_k$ on $\{\rho=k\}$ and set $M_\rho=0$ on $\{\rho=\infty\}$. The stopped process at $\rho$ is the sequence $(M_{\rho\wedge n})_{n\ge0}$. The stopped value $M_\rho$ is $\mathcal F_\rho$-measurable. If the $M_k$ are integrable and $\rho\le N$ for some deterministic $N$, then $M_\rho\in L^1$.

**Proof.** On the layer $\{\rho=k\}$ the preimage of a Borel set $B$ under $M_\rho$ is $\{M_k\in B\}\cap\{\rho=k\}$, an event in $\mathcal F_k$. The full preimage is the countable union of these layers, with $\{\rho=\infty\}$ added if $0\in B$. That extra event is measurable as the complement of the union of the finite layers. The characterization of $\mathcal F_\rho$ now applies. The absolute integral, possibly infinite, is

$\displaystyle
\mathbb E|M_\rho|=\sum_{k\ge0}\mathbb E[|M_k|\mathbf 1_{\{\rho=k\}}],
$

by monotone convergence on the disjoint layers. When $\rho\le N$ the right side is bounded by $\sum_{k=0}^N\mathbb E|M_k|<\infty$. The stopped process is adapted because $\mathcal F_{\rho\wedge n}\subseteq\mathcal F_n$, and each of its stages is integrable when the $M_k$ are. $\square$

## Theorem. Bounded optional sampling

Let $M$ be a martingale and let $\sigma\le\tau\le N$ be stopping times with $N$ deterministic. Then

$\displaystyle
\mathbb E[M_\tau\mid\mathcal F_\sigma]=M_\sigma
\quad\text{almost surely}.
$


**Proof.** For any stopping time $\rho\le N$ and $A\in\mathcal F_\rho$, $A\cap\{\rho=k\}\in\mathcal F_k$. Test the deterministic-time martingale identity $\mathbb E[M_N\mid\mathcal F_k]=M_k$ on that event. Summing from $k=0$ to $N$ gives

$\displaystyle
\int_A M_\rho
=\sum_{k=0}^N\int_{A\cap\{\rho=k\}}M_k
=\sum_{k=0}^N\int_{A\cap\{\rho=k\}}M_N
=\int_A M_N.
$

The lemma and the observed-set characterization therefore give $M_\rho=\mathbb E[M_N\mid\mathcal F_\rho]$ almost surely. Now each $A\in\mathcal F_\sigma$ also belongs to $\mathcal F_\tau$. Apply the identity twice to get $\int_A M_\tau=\int_A M_N=\int_A M_\sigma$, and apply the characterization at $\sigma$. Taking $A=\Omega$ gives $\mathbb E M_\tau=\mathbb E M_\sigma$. $\square$

**Increment test.** The same event identity has a direct proof that displays which increments are chosen. Write $\Delta M_{k+1}=M_{k+1}-M_k$. On each path the difference of the stopped values telescopes as

$\displaystyle
M_\tau-M_\sigma
=\sum_{k=0}^{N-1}\mathbf 1_{\{\sigma\le k<\tau\}}\Delta M_{k+1}.
$

For $A\in\mathcal F_\sigma$, the event $A\cap\{\sigma\le k\}\cap\{\tau>k\}$ is in $\mathcal F_k$. The integral of $\Delta M_{k+1}$ on that event is zero by the deterministic martingale identity. Integrating the finite sum proves the conditional test for every $A$. In particular the stopped process at an arbitrary $\rho$ is a martingale: the adjacent difference is $\mathbf 1_{\{\rho>k\}}\Delta M_{k+1}$, whose integral on any $A\in\mathcal F_k$ vanishes. The lemma provides adaptation and integrability, and summing adjacent tests gives the martingale identity at all deterministic pairs.

## Theorem. Sampling a uniformly integrable martingale

Let $M$ be a uniformly integrable martingale and $\sigma\le\tau$ stopping times that are finite almost surely. Then $M_\sigma$ and $M_\tau$ are integrable and

$\displaystyle
\mathbb E[M_\tau\mid\mathcal F_\sigma]=M_\sigma
\quad\text{almost surely}.
$

In fact the family of $M_\rho$ over all almost surely finite stopping times is uniformly integrable, and for each such $\rho$, $M_{\rho\wedge N}\to M_\rho$ almost surely and in $L^1$.

**Proof.** By the published [UI and closure theorem](12-doob-upcrossings-and-martingale-convergence.md#theorem-uniform-integrability-and-closure), there is a single $Z\in L^1$ with $M_n=\mathbb E[Z\mid\mathcal F_n]$ almost surely for every $n$. For a bounded stopping time $\eta\le N$, bounded sampling gives $M_\eta=\mathbb E[M_N\mid\mathcal F_\eta]$. Since $\mathcal F_\eta\subseteq\mathcal F_N$, the tower law gives $M_\eta=\mathbb E[Z\mid\mathcal F_\eta]$ almost surely.

For $K>0$, apply conditional Jensen to the convex function $\phi_K(x)=(|x|-K)^+=\max(|x|-K,0)$. The costs of both $M_\eta$ and $Z$ are integrable, since $\phi_K(x)\le |x|$. Taking expectations and using the pointwise bound $|x|\mathbf 1_{\{|x|>2K\}}\le 2\phi_K(x)$ gives

$\displaystyle
\mathbb E[|M_\eta|\mathbf 1_{\{|M_\eta|>2K\}}]
\le 2\mathbb E\phi_K(M_\eta)\le 2\mathbb E\phi_K(Z).
$

The last term tends to zero by dominated convergence. Jensen for $|x|$ also gives $\mathbb E|M_\eta|\le\mathbb E|Z|$. Both bounds hold uniformly over bounded stops $\eta$, including every $\rho\wedge N$.

Fix any almost surely finite stop $\rho$. On the event $\{\rho<\infty\}$ the truncated value equals $M_\rho$ for every $N\ge\rho$. Fatou applied first to absolute values and then to $\phi_K$ gives $\mathbb E|M_\rho|\le\mathbb E|Z|$ and $\mathbb E\phi_K(M_\rho)\le\mathbb E\phi_K(Z)$. In particular the same tail estimate holds over all such $\rho$. For $R>0$ let $c_R(x)=\max(-R,\min(R,x))$. The clipped difference $|c_R(M_{\rho\wedge N})-c_R(M_\rho)|$ converges almost surely to zero and is bounded by $2R$. Removing both clippings costs at most $2\mathbb E\phi_R(Z)$ in $L^1$, because $|x-c_R(x)|=\phi_R(x)$. First let $N\to\infty$ and then $R\to\infty$. This proves the asserted $L^1$ limit.

Finally take $A\in\mathcal F_\sigma$ and $A_N=A\cap\{\sigma\le N\}$. The stopping-event test gives $A_N\in\mathcal F_{\sigma\wedge N}$. The bounded theorem yields

$\displaystyle
\int_{A_N}M_{\tau\wedge N}=\int_{A_N}M_{\sigma\wedge N}.
$

For $\rho=\sigma,\tau$, the error in replacing $\int_{A_N}M_{\rho\wedge N}$ by $\int_A M_\rho$ is bounded by $\|M_{\rho\wedge N}-M_\rho\|_1+\int_{A\setminus A_N}|M_\rho|$. The first term tends to zero by the limit just proved. The second tends to zero by dominated convergence since $\sigma<\infty$ almost surely and $M_\rho\in L^1$. Thus $\int_A M_\tau=\int_A M_\sigma$ for every $A\in\mathcal F_\sigma$. The lemma gives $\mathcal F_\sigma$-measurability, so the observed-set characterization gives the claim. $\square$

## Theorem. Bounded increments and a finite mean time

Suppose $M$ is a martingale, $|\Delta M_{k+1}|\le C$ almost surely for all $k$ with one deterministic finite $C$, and $\tau$ is a stopping time with $\mathbb E\tau<\infty$. Then $M_\tau\in L^1$ and $\mathbb E M_\tau=\mathbb E M_0$.

**Proof.** Finite mean implies $\tau<\infty$ almost surely. Countability gives a single set of probability one on which all increment bounds hold and $\tau$ is finite. There

$\displaystyle
|M_{\tau\wedge N}|\le |M_0|+C(\tau\wedge N)\le |M_0|+C\tau.
$

The same integrable random variable dominates the eventual value $M_\tau$. With $\sigma=0$, bounded sampling gives $\mathbb E M_{\tau\wedge N}=\mathbb E M_0$ for each $N$. The stopped values eventually agree with $M_\tau$ on the set of probability one. Dominated convergence yields the assertion. $\square$

The finite-mean criterion controls one stopped sequence by its duration. The UI criterion controls stopped values through a single closing variable and also works at almost surely finite times of infinite mean. For example a constant martingale admits the UI theorem even at the one-sided hitting time below. The finite-interval calculation uses an instance of bounded increments and finite mean even though the original walk fails UI.

## Example. Fair gambler's ruin on a finite interval

Let $(\xi_j)_{j\ge1}$ be independent with $\mathbb P(\xi_j=1)=\mathbb P(\xi_j=-1)=1/2$. Use $\mathcal F_0$ trivial and $\mathcal F_n=\sigma(\xi_1,\ldots,\xi_n)$. For integers $a<x<b$, set $M_n=x+\sum_{j=1}^n\xi_j$ and $T=\inf\{n\ge0:M_n\in\{a,b\}\}$. By the entrance test $T$ is a stopping time. Unit steps imply that the first exit from $(a,b)$ lands at $a$ or $b$. Independence gives the martingale law for $M$, since every next increment has conditional mean zero. The process $Q_n=M_n^2-n$ is also a martingale. Its stages are integrable by $|M_n|\le |x|+n$, and

$\displaystyle
Q_{n+1}-Q_n=2M_n\xi_{n+1}+\xi_{n+1}^2-1=2M_n\xi_{n+1}.
$

Testing against events in $\mathcal F_n$ gives zero conditional mean by independence. These adjacent identities give the full laws by summation.

**Exit and its tail.** Put $L=b-a$ and $q=2^{-L}$. On $\{T>kL\}$ the position is strictly between the endpoints. If all of the next $L$ steps are $+1$, the position must hit $b$ by $(k+1)L$. The block event has probability $q$ and is independent of $\mathcal F_{kL}$, which contains $\{T>kL\}$. Consequently

$\displaystyle
\mathbb P(T>(k+1)L)\le (1-q)\mathbb P(T>kL),
\qquad
\mathbb P(T>kL)\le (1-q)^k
\quad(k\ge0).
$

This gives $\mathbb P(T=\infty)=0$. Also $T=\sum_{j\ge0}\mathbf 1_{\{T>j\}}$ as a nonnegative extended variable. By monotone convergence and the block estimate,

$\displaystyle
\mathbb E T=\sum_{j\ge0}\mathbb P(T>j)
\le L\sum_{k\ge0}(1-q)^k=L/q<\infty.
$


**Which endpoint?** The bounded-increment theorem now applies to $M$ at $T$ with $C=1$. Thus $\mathbb E M_T=x$. If $p=\mathbb P(M_T=b)$, then $x=a(1-p)+bp$, so

$\displaystyle
p=\frac{x-a}{b-a},
\qquad \mathbb P(M_T=a)=\frac{b-x}{b-a}.
$


**How long?** Apply bounded sampling to $Q$ at $T\wedge N$, where it gives $\mathbb E[M_{T\wedge N}^2]-\mathbb E(T\wedge N)=x^2$. The squared positions are bounded by $\max(|a|,|b|)^2$ for all $N$ and converge almost surely to $M_T^2$. Pass to their expectations by dominated convergence and to $\mathbb E T$ by monotone convergence. Inserting the endpoint probabilities yields

$\displaystyle
\begin{aligned}
\mathbb E T
&=a^2(1-p)+b^2p-x^2\\
&=a^2+(a+b)(x-a)-x^2\\
&=(x-a)(b-x).
\end{aligned}
$

In particular on $[0,b]$ the probability of reaching $b$ is $x/b$ and the mean duration is $x(b-x)$. At an endpoint $T=0$ and the endpoint formulas give the deterministic outcome. The geometric tail argument preceded both expectation calculations.

## Example. First hitting $+1$ from zero

Use the same independent steps and the walk $S_n=\sum_{j=1}^n\xi_j$ with $S_0=0$. Let $\tau=\inf\{n\ge0:S_n=1\}$. For each integer $m\ge1$, put $T_m=\inf\{n\ge0:S_n\in\{-m,1\}\}$. The finite interval formulas give

$\displaystyle
\mathbb P(S_{T_m}=1)=\frac{m}{m+1},\qquad \mathbb E T_m=m .
$

Since $\{S_{T_m}=1\}$ implies $\tau<\infty$, the lower bounds tending to one give $\mathbb P(\tau<\infty)=1$. Pathwise $T_m\le\tau$ and $T_m\le T_{m+1}$, because a path that hits $-(m+1)$ first must previously have reached $-m$. On a path with finite $\tau$, the minimum of the finitely many positions through $\tau$ is finite. For $m$ beyond the magnitude of that minimum, the stop at the lower endpoint cannot occur before $\tau$. Thus $T_m\uparrow\tau$ almost surely, and monotone convergence gives $\mathbb E\tau=\lim_m m=\infty$.

The value $S_\tau=1$ almost surely is integrable. Nevertheless $\mathbb E S_\tau=1$ and $\mathbb E S_0=0$. Bounded increments hold, but the finite-mean hypothesis fails. Each $S_{\tau\wedge N}$ has mean zero by bounded sampling and converges almost surely to $1$. If that stopped family were UI, clipping at height $R>1$ would change it by an amount tending uniformly to zero in $L^1$ as $R\to\infty$, while the clipped values converge in $L^1$ to $1$ by bounded convergence. This would preserve the means. It therefore fails UI, and the UI sampling theorem shows that the original walk also fails UI. Every shifted walk $x+S_n$ has the same failure: if it were UI, closure by $Z$ would close $S_n$ by $Z-x$ and imply UI for $S_n$. The [doubling game](12-doob-upcrossings-and-martingale-convergence.md#double-the-capital-or-lose-it) illustrates the different setting of a deterministic-time limit.

## Source notes

The first threshold hit also gives the level estimate for a finite submartingale maximum. Integrating that estimate controls the maximum in $L^p$. [Doob's maximal inequality and closed martingales](12-doob-maximal-and-lp-convergence.md)

**Pinned Mathlib.** In this revision, <code>Stopping.lean</code> contains <code>IsStoppingTime</code>, its <code>measurableSpace</code> and both <code>stoppedValue</code> and <code>stoppedProcess</code>. It uses the supremum of the filtration as the ambient algebra for stopped events, and <code>untopA</code> chooses a time index on paths with infinite stopping time. Here the definition uses $\mathcal F$, and the choice of zero there serves the explicit layer proof. At a pointwise bounded stop the two event algebras agree, since the test at the bound already puts every tested event in a finite stage. At an almost surely finite stop, every event in the textbook algebra agrees almost surely with its intersection with $\{\rho<\infty\}$, which belongs to the supremum by the countable layer union.

The bounded conditional identity in <code>OptionalSampling.lean</code> first compares restrictions to the time layers, joins the countable restrictions, and then applies the tower law. The expected-value comparison for submartingales in <code>OptionalStopping.lean</code> uses the finite increment sum and the by-time event for its coefficients. The textbook proofs above are classical [Expository]. [Pinned declarations and production bodies](../sources/SOURCES.md#ch12-optional-sampling-sources)

**A2 measure.** The E2 construction uses a compact Hausdorff character space $S$ and a finite regular Borel measure $\nu_w$ from the vector functional $f\mapsto\langle w,\pi(f)w\rangle$. The constant-one test gives mass $\|w\|^2$, and the cutoff with zero integral gives a vanishing statement almost everywhere for that same $\nu_w$. The E2 consumers use the spectral measure and its $L^2$ realization. This companion starts with a fixed filtered probability space and adds no arithmetic input to P14. [Chapter 12](12-galois-representations-and-local-langlands.md) · [A2 source record](../sources/SOURCES.md#ch12-optional-sampling-sources)

**Classical references.** Bingham treats the stopping-event algebra and bounded optional sampling in Lecture 17, pp. 4–7, and explains the one-sided expectation failure on pp. 7–8. Lecture 19, p. 1, states the UI closure equivalences used here. Grinstead and Snell give the finite fair exit probabilities in §12.2 and the mean duration in §11.2, Exercise 26, using difference equations. The calculation above uses an independent block tail and the two sampled martingales. [Literature record and editions](../sources/SOURCES.md#ch12-optional-sampling-sources)
