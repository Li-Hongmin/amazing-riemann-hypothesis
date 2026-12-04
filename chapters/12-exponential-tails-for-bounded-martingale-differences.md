# Exponential tails for bounded martingale differences

**[Expository]**

## Motivation

Suppose you track the difference between a running total and the forecasts made just before each observation. Even when past outcomes change the law of the next increment, a conditionally centered increment of bounded size can increase an exponential moment by only a controlled factor. Compensating for those factors gives a nonnegative supermartingale. Its terminal value controls the deviation at a prescribed time, and its value at a capped first crossing controls the chance of a deviation anywhere before that time.

We will use the observed-set test, the tower property and the pull-out rule from Chapter 2. To pass from a prescribed time to the maximum, we use the finite increment argument from optional sampling with the supermartingale inequality. This is the first-crossing idea from the Doob companion, applied to a process whose expected value decreases. When the process comes from revealing independent coordinates of a function, we can bound the *length* of each conditional range and improve the exponent. [Conditional expectation](02-functional-equations-and-primitive-characters.md#l1-conditional-expectation) · [Optional sampling](12-optional-sampling-and-exit-times.md#theorem-bounded-optional-sampling) · [Doob's first-crossing lemma](12-doob-maximal-and-lp-convergence.md#lemma-the-first-crossing-controls-the-terminal-tail)

## Worked examples

### Eight steps of a simple random walk

Let $\xi_1,\ldots,\xi_n$ be independent fair signs, and let $S_j=\sum_{k=1}^j\xi_k$ with $S_0=0$. Given the first $k-1$ signs, the next sign has mean zero and magnitude $1$. If $H$ counts the plus signs among the first $n$ steps, then $S_n=2H-n$. There are $\binom{n}{h}$ sign strings with $H=h$, each of probability $2^{-n}$. Hence
$$
\mathbb P(S_n\ge t)=2^{-n}\sum_{h=\lceil(n+t)/2\rceil}^{n}\binom{n}{h}
\qquad(t\ge0),
$$
with an empty sum for $t>n$. For $t>0$, symmetry and disjointness give twice this probability for $|S_n|\ge t$.

At $n=8$ and $t=6$, the terminal upper tail has $\binom 87+\binom 88=9$ strings, so the terminal two-sided probability is $18/256$. The first crossing of level $6$ by time $8$ can occur at time $6$ or $8$. There are four strings whose first six signs are all plus. Of the strings with seven plus signs and one minus sign, the six with the minus sign in positions $1$ through $6$ first cross at time $8$. The remaining two already crossed at $6$. Thus the maximum event has probability $10/256$. With $\sum_{k=1}^8 c_k^2=8$, the bounds below give $2e^{-9/4}\approx0.2108$ for the terminal two-sided event and $e^{-9/4}\approx0.1054$ for the upper crossing event.

### A dependent pair of differences

Let $\xi,\eta$ be independent fair signs. Set $d_1=\xi$ and $d_2=(1+\xi)\eta$, using trivial information at time $0$, $\sigma(\xi)$ at time $1$, and $\sigma(\xi,\eta)$ at time $2$. The conditional mean of $d_2$ is $(1+\xi)\mathbb E\eta=0$. The differences are dependent because $\{|d_2|=2\}=\{d_1=1\}$. Their deterministic absolute bounds are $1$ and $2$.

With probability $1/2$ the path after time $0$ is $(-1,-1)$. With probability $1/4$ each it is $(1,3)$ or $(1,-1)$. The upper terminal tail and the upper crossing probability at level $3$ both equal $1/4$, and the upper bound for each is $e^{-9/10}$. The second conditional exponential moment is $1$ when $\xi=-1$ and $\cosh(2\lambda)$ when $\xi=1$. It changes with the observed past, while the deterministic upper bound $e^{2\lambda^2}$ works on both branches.

### Counting pairs of successes in independent Bernoulli trials

Let $X_1,\ldots,X_8$ be independent Bernoulli variables with success probability $p=1/4$. Define
$$
f(X)=\sum_{i=1}^4 X_{2i-1}X_{2i}.
$$
Each pair contributes $1$ with probability $1/16$, independently of the other pairs. Thus $f$ has the binomial law with four trials and success probability $1/16$, and $\mathbb E f=4/16=1/4$. Changing one input changes at most one pair's contribution by at most $1$, and the change can attain $1$ when its partner is $1$. All eight constants $b_k$ are therefore $1$.

In the revelation martingale, the forecast for one pair starts at $p^2$, becomes $pX_{2i-1}$ when its first input is read, and ends at $X_{2i-1}X_{2i}$. All other pair forecasts are unchanged at these two steps. The first increment is $-1/16$ or $3/16$, of range length $1/4$. The second increment is zero if the first input is zero. If the first input is one, the second increment is $-1/4$ or $3/4$, of range length $1$. In that branch the centered absolute bound must be at least $3/4$, even though half of the range length is $1/2$.

At $t=15/4$ the upper event $f-\mathbb E f\ge t$ requires all four pairs to succeed, hence all eight inputs to equal one. Its probability is $4^{-8}=1/65536$. Using just the eight coordinate bounds, the bounded differences estimate below is $\exp(-225/64)\approx0.0297$.

## Definitions and conditional expectation

Fix a probability space $(\Omega,\mathcal A,\mathbb P)$, a nonnegative integer $n$, and an increasing filtration $\mathcal F_0\subseteq\cdots\subseteq\mathcal F_n\subseteq\mathcal A$. A real martingale $(M_j)$ is adapted, each $M_j$ is integrable, and $\mathbb E[M_j\mid\mathcal F_i]=M_i$ almost surely for $i\le j$. A supermartingale has the same adaptation and integrability with $\le$ in place of equality. The respective adjacent-time relations imply the relations for all pairs by the tower property and order preservation.

The differences $d_k=M_k-M_{k-1}$ are $\mathcal F_k$-measurable and satisfy $\mathbb E[d_k\mid\mathcal F_{k-1}]=0$. Conversely, adapted integrable differences with these conditional means yield a martingale by summation from any integrable $\mathcal F_0$-measurable $M_0$. Write
$$
S_j=M_j-M_0=\sum_{k=1}^j d_k,\qquad C_j=\sum_{k=1}^j c_k^2,
$$
where $c_k\ge0$ are deterministic finite numbers and $|d_k|\le c_k$ almost surely. Empty sums give $S_0=C_0=0$. We use measurable versions throughout. Because the horizon is finite, all the increment bounds hold simultaneously outside a single null set.

For a sub-$\sigma$-algebra $\mathcal G$, conditional expectation is characterized by equality of the integrals on every event in $\mathcal G$. Thus its expectation is the expectation of its input. We use linearity, monotonicity, and the fact that it fixes integrable $\mathcal G$-measurable variables. For bounded $\mathcal G$-measurable $B$ and integrable $Y$, the pull-out identity is $\mathbb E[BY\mid\mathcal G]=B\mathbb E[Y\mid\mathcal G]$. Indeed, the observed-set test extends by linearity and bounded approximation to bounded observed test functions. Test the two sides on an event $A\in\mathcal G$ using $\mathbf 1_A B$ as the multiplier. [Chapter 2 conditional-expectation laws](02-functional-equations-and-primitive-characters.md#l1-conditional-expectation)

## Lemma. The conditional Hoeffding bound

If $D$ is real with $\mathbb E[D\mid\mathcal G]=0$ and $|D|\le c$ almost surely for a deterministic $c\ge0$, then for every fixed $\lambda\in\mathbb R$,
$$
\mathbb E[e^{\lambda D}\mid\mathcal G]\le e^{\lambda^2 c^2/2}\quad\text{almost surely}.
$$

**Proof.** If $c=0$, then $D=0$ almost surely and equality holds. For $c>0$, write any $x\in[-c,c]$ as the convex combination of $-c$ and $c$ with weights $(c-x)/(2c)$ and $(c+x)/(2c)$. Convexity of $x\mapsto e^{\lambda x}$ gives the upper chord bound
$$
e^{\lambda x}\le\frac{c-x}{2c}e^{-\lambda c}+\frac{c+x}{2c}e^{\lambda c}.
$$
Every term is bounded when $x=D$. Taking conditional expectations replaces both weights by $1/2$, so the right side becomes $\cosh(\lambda c)$. For each real $u$ we have
$$
\cosh u=\sum_{m=0}^{\infty}\frac{u^{2m}}{(2m)!}
\le\sum_{m=0}^{\infty}\frac{(u^2/2)^m}{m!}=e^{u^2/2}.
$$
In fact $(2m)!=2^m m!\prod_{r=1}^m(2r-1)\ge2^m m!$, including $m=0$. The estimate follows for either sign of $\lambda$. $\square$

## Lemma. The bound from a conditional range length

Suppose $D$ is bounded and $\mathbb E[D\mid\mathcal G]=0$. Let $A,B$ be bounded $\mathcal G$-measurable endpoints with $A\le D\le B$ almost surely and $B-A\le b$ for a deterministic $b\ge0$. For every fixed real $\lambda$,
$$
\mathbb E[e^{\lambda D}\mid\mathcal G]\le e^{\lambda^2 b^2/8}\quad\text{almost surely}.
$$

**Proof.** By order preservation, $A\le0\le B$ almost surely. Write $w=B-A$. On the observed set $\{w=0\}$ we have $D=A=B=0$ almost surely there, so the conditional exponential moment equals $1$ there by the pull-out rule with the indicator. Where $w>0$ put $p=-A/w\in[0,1]$, so $A=-pw$ and $B=(1-p)w$. The chord through these endpoints has weights $1-Q$ and $Q$, where $Q=(D-A)/w\in[0,1]$. To justify conditioning even if $1/w$ is unbounded, test on each observed set $\{w\ge 1/m\}$, $m=1,2,\ldots$. The multiplier $\mathbf 1_{\{w\ge1/m\}}/w$, taken as zero off that set, is bounded. The conditional average of $Q$ on this set is $p$ by the pull-out rule and centering. The union of these sets is $\{w>0\}$. Since $e^{\lambda A}$ and $e^{\lambda B}$ are bounded and observed, the conditional exponential moment on $\{w>0\}$ is bounded by
$$
(1-p)e^{-p\lambda w}+p e^{(1-p)\lambda w}.
$$

For a number $p\in[0,1]$, let $h_p(u)=\log(1-p+p e^u)-pu$. This is the logarithm of the last expression with $u=\lambda w$. We have $h_p(0)=h_p'(0)=0$, and
$$
h_p''(u)=q(u)(1-q(u))\le\tfrac14,
\qquad q(u)=\frac{p e^u}{1-p+p e^u}\in[0,1].
$$
The identity also covers $p=0$ and $p=1$. Taylor's integral formula along the segment from $0$ to $u$ gives $h_p(u)=u^2\int_0^1(1-v)h_p''(vu)\,dv\le u^2/8$ for positive and negative $u$. Apply this pointwise to the observed $p,w$. Exponentiating gives $e^{\lambda^2 w^2/8}\le e^{\lambda^2 b^2/8}$. $\square$

For $[-c,c]$ the length is $2c$, so the second lemma gives the first constant as well. An interval of length $b$ containing zero can give $|D|\le b$. Substituting this absolute bound into the first lemma gives $e^{\lambda^2 b^2/2}$, whose exponent is four times as large. Centering by the conditional mean preserves the interval length, and the new interval can be asymmetric about zero.

## Theorem. Azuma–Hoeffding at a fixed time and up to that time

If $C_n>0$, then for $t\ge0$,
$$
\begin{aligned}
\mathbb P(|M_n-M_0|\ge t)&\le 2\exp\!\left(-\frac{t^2}{2C_n}\right),\\
\mathbb P\!\left(\max_{0\le j\le n}(M_j-M_0)\ge t\right)
&\le\exp\!\left(-\frac{t^2}{2C_n}\right).
\end{aligned}
$$
If $C_n=0$, both probabilities are zero for $t>0$ and one for $t=0$. This includes the empty horizon $n=0$.

**Proof.** For a fixed real $\lambda$ use the process
$$
Z_j(\lambda)=\exp(\lambda S_j-\lambda^2 C_j/2),\qquad Z_0(\lambda)=1.
$$
It is adapted and positive. At any $j\le n$ it is essentially bounded by $\exp(|\lambda|\sum_{k=1}^j c_k)$, so it is integrable even if $M_0$ is unbounded. The factor $Z_{j-1}(\lambda)$ is bounded almost surely and $\mathcal F_{j-1}$-measurable. Pull it and the deterministic compensation out and use the first lemma:
$$
\mathbb E[Z_j(\lambda)\mid\mathcal F_{j-1}]
=Z_{j-1}(\lambda)e^{-\lambda^2 c_j^2/2}\mathbb E[e^{\lambda d_j}\mid\mathcal F_{j-1}]
\le Z_{j-1}(\lambda).
$$
This proves the supermartingale law. Taking expectations step by step gives $\mathbb E Z_n(\lambda)\le1$. For $\lambda>0$, the event $S_n\ge t$ implies $Z_n(\lambda)\ge e^{\lambda t-\lambda^2 C_n/2}$, so
$$
\mathbb P(S_n\ge t)\le e^{-\lambda t+\lambda^2 C_n/2}.
$$
If $t>0$ and $C_n>0$, the exponent is minimized at $\lambda=t/C_n$, as seen by completing the square. Applying the same calculation to $Z_n(-\lambda)$ bounds the lower tail. The union bound gives the two-sided inequality.

For the maximum, let $\tau$ be the first $j\in\{0,\ldots,n\}$ with $S_j\ge t$, using $\tau=\infty$ if no such $j$ exists. Stop at $T=\min(\tau,n)$. For $i<n$, $\{T\le i\}=\bigcup_{0\le j\le i}\{S_j\ge t\}\in\mathcal F_i$, and at $i=n$ the event is all of $\Omega$. In particular, $\{T\ge k\}\in\mathcal F_{k-1}$ for $1\le k\le n$. The finite stopped sum is
$$
Z_T(\lambda)-1=\sum_{k=1}^n\mathbf 1_{\{T\ge k\}}\bigl(Z_k(\lambda)-Z_{k-1}(\lambda)\bigr).
$$
Each summand is integrable and has nonpositive expectation by the conditional supermartingale law and the observed indicator. Thus $\mathbb E Z_T(\lambda)\le1$. On the crossing event $\{\tau\le n\}$ we have $S_T\ge t$ and $C_T\le C_n$, so $Z_T(\lambda)\ge e^{\lambda t-\lambda^2 C_n/2}$ there. The event can include a first hit exactly at $n$. On the no-hit event $T=n$ as well, and we use only nonnegativity there. Consequently the crossing probability is bounded by the same $e^{-\lambda t+\lambda^2 C_n/2}$, which gives the second claim after optimization.

At $t=0$ both events have probability $1$ and $Z_j(0)=1$. At $C_n=0$ every $d_k=0$ almost surely, so every $S_j=0$ almost surely on a common event. This treats both boundaries without division. The only stopped expectation in the proof is at the bounded time $T$. $\square$

## Theorem. McDiarmid's bounded differences inequality

Let $X_k$ for $1\le k\le n$ be independent random elements of measurable spaces $E_k$, with laws $\mu_k$. Let $f:\prod_{k=1}^n E_k\to\mathbb R$ be measurable for the product $\sigma$-algebra. Assume that replacing the $k$th coordinate while fixing all the others changes $f$ by at most $b_k$, with $0\le b_k<\infty$. If $B_n=\sum_{k=1}^n b_k^2>0$, then for $t\ge0$,
$$
\mathbb P(f(X)-\mathbb E f(X)\ge t)\le \exp\!\left(-\frac{2t^2}{B_n}\right).
$$
The lower tail has the same bound and the two-sided bound has an additional factor of two. If $B_n=0$, $f(X)$ is constant almost surely and the closed tail events have probability zero for $t>0$ and one for $t=0$.

**Proof.** The coordinate spaces are nonempty since the $X_k$ are random elements in them. Holding a reference point of the product fixed, change the coordinates one at a time. The net change has absolute value at most $\sum_k b_k$. This proves boundedness of $f$ and constancy if $B_n=0$, including for the empty product.

Let $\mathcal F_k=\sigma(X_1,\ldots,X_k)$ with $\mathcal F_0$ trivial. Define $g_k(x_1,\ldots,x_k)$ by integrating $f$ over the remaining coordinates, with their product law $\mu_{k+1}\otimes\cdots\otimes\mu_n$. Thus $g_0=\mathbb E f(X)$ and $g_n=f$. Product integration gives bounded measurable $g_k$. For any event in $\mathcal F_k$ we can write its indicator as the indicator of a measurable set of the first $k$ coordinates evaluated at $(X_1,\ldots,X_k)$. Independence identifies the joint law as the product law. Fubini's theorem therefore gives the same integral of $f(X)$ and $g_k(X_1,\ldots,X_k)$ on that event. This proves that
$$
M_k=g_k(X_1,\ldots,X_k)=\mathbb E[f(X)\mid\mathcal F_k]
$$
is the revelation martingale by the tower property.

Fix the prefix $u=(x_1,\ldots,x_{k-1})$. For any $x,x'\in E_k$, compare $g_k(u,x)$ and $g_k(u,x')$ by integrating against the **same** law of the remaining variables. The pointwise coordinate hypothesis gives $|g_k(u,x)-g_k(u,x')|\le b_k$. We need observed endpoints for this range bound. Let $a_k(u)$ be the essential infimum of $g_k(u,\cdot)$ under $\mu_k$. It is bounded and measurable in $u$. Indeed,
$$
\{u:a_k(u)<r\}=\{u:\mu_k\{x:g_k(u,x)<r\}>0\}
$$
for rational $r$, and the right side is measurable by product integration. For each prefix $u$, almost every $x$ satisfies $a_k(u)\le g_k(u,x)\le a_k(u)+b_k$. The upper bound follows because the essential supremum minus the essential infimum is at most the oscillation $b_k$. Equivalently, for any $x$, the inequality $g_k(u,x)-b_k\le g_k(u,x')$ holds for every $x'$, so $g_k(u,x)-b_k\le a_k(u)$. Independence and Fubini make the interval bound hold almost surely at the random prefix and coordinate.

Subtract $g_{k-1}(u)=\int g_k(u,x)\,d\mu_k(x)$ from both endpoints. The increment $d_k=M_k-M_{k-1}$ then lies almost surely in an interval of length $b_k$ with bounded $\mathcal F_{k-1}$-measurable endpoints. Its conditional mean is zero. The interval lemma gives
$$
\mathbb E[e^{\lambda d_k}\mid\mathcal F_{k-1}]\le e^{\lambda^2 b_k^2/8}.
$$
Use the same exponential construction as above with $c_k^2$ replaced by $b_k^2/4$. That construction needs the conditional moment inequality, which has just been proved for the revelation increments. It gives $\mathbb E e^{\lambda(f(X)-\mathbb E f(X))}\le e^{\lambda^2 B_n/8}$. For $t>0$ and $B_n>0$, exponential Markov gives the exponent $-\lambda t+\lambda^2 B_n/8$, minimized at $\lambda=4t/B_n$. At $t=0$ the one-sided bound is one. Applying the upper bound to $-f$ and taking the union gives the lower and two-sided versions. $\square$

## Notes

### Marginal centering alone can fail

Let $\xi$ be one fair sign and reuse it in every increment, $d_k=\xi$ for $1\le k\le4$. Use the trivial algebra at time $0$ and $\sigma(\xi)$ at every later time. We still have $|d_k|\le1$ and $\mathbb E d_k=0$, but for $k\ge2$ the past already determines $d_k$. Its conditional mean is $\xi$. With $S_j=j\xi$, the upper crossing probability at level $4$ is $1/2$, exceeding $e^{-2}$. The terminal two-sided probability at that level is $1$, exceeding $2e^{-2}$. The failed step is the conditional average of the chord weights.

The cap in the maximum proof matters for the expectation calculation. The optional-sampling companion computes a fair walk's first hit of $+1$ from zero. The hit occurs almost surely and its stopped position has expectation $1$, whereas the initial expectation is $0$. In the finite proof above the increment sum has exactly $n$ terms and accounts for paths that have yet to hit. [The first hit of $+1$](12-optional-sampling-and-exit-times.md#example-first-hitting-1-from-zero)

### Relation to the other probability companions

For a fixed integrable terminal variable, the Doob companion identifies its predictions as a closed martingale and studies their convergence. Here the terminal variable is the bounded function of finitely many coordinates, and the additional information is the interval length of each change in its prediction. In the conditional Borel–Cantelli companion, the cumulative forecast and the occurrence count are almost surely either both finite or both infinite. On the divergent paths their ratio tends to one. Here the conclusion is a probability bound for a finite-horizon error. [Doob convergence and closure](12-doob-upcrossings-and-martingale-convergence.md#theorem-uniform-integrability-and-closure) · [Doob's closed martingales](12-doob-maximal-and-lp-convergence.md#theorem-closure-and-convergence-in-lp) · [Lévy's conditional counting law](12-levy-conditional-borel-cantelli.md)

### Classical sources and scope

Azuma's Lemma 1 and Remark 1 give the convex exponential comparison for bounded martingale differences. Hoeffding's Theorem 2 gives the range-length bound for independent sums. His discussion after (2.17) explains the martingale extension by successive conditioning. McDiarmid's bounded differences method uses independent inputs with coordinate oscillation bounds. The source register gives the versions and page locations, and records the pinned Mathlib theorem for conditionally sub-Gaussian increments. The bounded-difference arguments here are classical exposition. A textual scan located no direct Azuma call in A2. [Sources and declaration record](../sources/SOURCES.md#ch12-azuma-sources) · [Chapter 12](12-galois-representations-and-local-langlands.md#124-lemmas-and-proofs)
