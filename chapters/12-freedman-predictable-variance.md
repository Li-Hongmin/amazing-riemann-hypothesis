# Freedman's maximal inequality from predictable variance

## Motivation

A large gain can be surprising even when one large gain is possible. A rare success pays almost a unit, for instance, but its predicted squared gain can be a hundred times smaller than a unit. Azuma's inequality uses a bound on the size of each step. Here we keep track of the conditional second moment of each step, which can also vary with the history. We ask for the probability of reaching a gain threshold while the accumulated predicted variance stays within a specified budget. The exponential process will charge each step for its own conditional variance before that step is revealed. The arguments in this chapter are classical probability [Expository]. [Azuma–Hoeffding](12-exponential-tails-for-bounded-martingale-differences.md#theorem-azumahoeffding-at-a-fixed-time-and-up-to-that-time) · [Predictable quadratic variation](12-predictable-quadratic-variation.md#definitions)

## Worked examples

### A hundred rare trials

Let $B_j$ be independent Bernoulli variables with success probability $p=1/100$, revealed in order, and take $X_j=B_j-p$ for $1\le j\le100$. Set later differences to zero. Given the past, $X_j$ equals $99/100$ with probability $1/100$ and $-1/100$ with probability $99/100$. Its conditional mean is $p(1-p)-(1-p)p=0$, and its conditional variance is
$$
p(1-p)^2+(1-p)p^2=p(1-p)=\frac{99}{10000}.
$$
Thus for $n\le100$, $S_n=\sum_{j=1}^n B_j-n/100$ and $V_n=99n/10000$. Choose $b=99/100$, $t=9$, and $v=V_{100}=99/100$. Every path satisfies the budget through time $100$. A hit by time $100$ requires ten successes by time $100$: with nine successes the sum is strictly below $9$, and at the tenth success the sum is at least $10-1=9$. Consequently the event is exactly the binomial tail $\sum_{k=10}^{100}\binom{100}{k}p^k(1-p)^{100-k}$.

For the Bennett form below, $bt/v=9$ and $v/b^2=100/99$. In the simpler Freedman form the denominator is $2(0.99+0.99\cdot9/3)=7.92$. The published maximal Azuma estimate uses $100$ deterministic symmetric caps of size $0.99$. The three upper bounds for the same crossing event are
$$
\begin{aligned}
\text{Bennett form} &:\quad \exp\!\left[-\frac{100}{99}(10\log 10-9)\right]\approx 7.03\times10^{-7},\\
\text{Freedman form} &:\quad \exp[-81/7.92]\approx 3.62\times10^{-5},\\
\text{Azuma maximum} &:\quad \exp[-81/(2\cdot100\cdot0.99^2)]\approx 0.662 .
\end{aligned}
$$
The published terminal Hoeffding estimate with interval width $1$ gives $\exp(-2\cdot81/100)\approx0.198$ for $\{S_{100}\ge9\}$. That terminal event is contained in the crossing event. The variance estimate makes use of the small success probability through $p(1-p)$. [Conditional range length and the published Azuma bounds](12-exponential-tails-for-bounded-martingale-differences.md#lemma-the-bound-from-a-conditional-range-length)

### A second bet activated by a loss

Reveal independent fair signs $\xi_1,\xi_2$ in order. Put $X_1=\xi_1/2$, $X_2=1_{\{\xi_1=-1\}}\xi_2$ and $X_j=0$ for $j\ge3$. The second bet is active only after a first-stage loss. Both differences have conditional mean zero. The conditional squares are $q_1=1/4$ and $q_2=1_{\{\xi_1=-1\}}$ because the activation is known at time $1$ and the next sign has square $1$. Thus $V_1=1/4$ and $V_2=1/4+1_{\{\xi_1=-1\}}$. The common upper cap is $b=1$.

Use threshold $t=1/2$. Write $\tau_v$ for the first time with $S_n\ge t$ and $V_n\le v$, and $T_v=\min(\tau_v,2)$. The four leaves each have probability $1/4$. Here “hit” means that the stopped path has a genuine witness by time $2$, including a hit exactly at time $2$.

| $(\xi_1,\xi_2)$ | $(X_1,X_2)$ | $(S_1,S_2)$ | $(V_1,V_2)$ | $v=1/4$: $\tau_v,T_v$, hit | $v=5/4$: $\tau_v,T_v$, hit |
| --- | --- | --- | --- | --- | --- |
| $(+,+)$ | $(1/2,0)$ | $(1/2,1/2)$ | $(1/4,1/4)$ | $1,1$, yes | $1,1$, yes |
| $(+,-)$ | $(1/2,0)$ | $(1/2,1/2)$ | $(1/4,1/4)$ | $1,1$, yes | $1,1$, yes |
| $(-,+)$ | $(-1/2,1)$ | $(-1/2,1/2)$ | $(1/4,5/4)$ | $\infty,2$, no | $2,2$, yes |
| $(-,-)$ | $(-1/2,-1)$ | $(-1/2,-3/2)$ | $(1/4,5/4)$ | $\infty,2$, no | $\infty,2$, no |

The exact probabilities are $1/2$ and $3/4$. For $v=1/4$ the Bennett bound is $\exp[-(3\log3-2)/4]\approx0.7233$ and the simpler bound is $\exp(-3/10)\approx0.7408$. For $v=5/4$ the Bennett bound is $\exp[-(7/4)\log(7/5)+1/2]\approx0.9150$ and the simpler bound is $\exp(-3/34)\approx0.9155$. The smaller budget excludes the second-step crossing on $(-,+)$ even though the first step leaves the budget exactly satisfied. Before revealing the second sign on either negative-first leaf, we already know that taking the step would cost another unit. The capped search time $T_v$ falls back to $2$ on a miss, so its numerical value alone cannot distinguish a hit from a miss.

The same table shows what goes wrong if one treats the terminal variance as a conditioning variable in a moment bound. On $\{V_2=1/4\}$ we have $S_2=1/2$ surely. At $\lambda=1$ the conditional exponential moment there is $e^{1/2}$, which exceeds $\exp((e-2)/4)=\exp(\psi_1(1)V_2)$ on that event. Knowing the terminal variance has revealed the first sign.

## Definitions

Fix a probability space $(\Omega,\mathcal A,\mathbb P)$ and an increasing filtration $(\mathcal F_n)_{n\ge0}$. Take real $\mathcal F_n$-measurable $X_n\in L^2$ for $n\ge1$ with $\mathbb E[X_n\mid\mathcal F_{n-1}]=0$ and $X_n\le b$ almost surely for one deterministic $b>0$. Define
$$
S_0=V_0=0,\qquad
S_n=\sum_{j=1}^n X_j,\qquad
q_j=\mathbb E[X_j^2\mid\mathcal F_{j-1}],\qquad V_n=\sum_{j=1}^n q_j.
$$
The integrable conditional expectation defines $q_j$ because $X_j^2\in L^1$. Each $q_j$ is the conditional variance by centering. Choose finite nonnegative representatives in their respective $\mathcal F_{j-1}$. Then $V_n$ is nondecreasing and is already measurable for $\mathcal F_{n-1}$ when $n\ge1$. Changing the versions affects the countable sequence only on a null set. In the notation of the quadratic variation companion, $V_n=\langle S\rangle_n$. The realized sum $\sum_{j=1}^n X_j^2$ uses the outcomes through time $n$. [Conditional expectation in Chapter 2](02-functional-equations-and-primitive-characters.md#l1-conditional-expectation) · [Predictable and realized variation](12-predictable-quadratic-variation.md#definitions)

## Lemma. One-sided exponential control

For $\lambda\ge0$ put
$$
\psi_b(\lambda)=\frac{e^{\lambda b}-1-\lambda b}{b^2}.
$$
For every real $x\le b$,
$$
e^{\lambda x}\le 1+\lambda x+\psi_b(\lambda)x^2.
$$
In particular, for every $j$,
$$
\mathbb E[e^{\lambda X_j}\mid\mathcal F_{j-1}]
\le 1+\psi_b(\lambda)q_j
\le \exp(\psi_b(\lambda)q_j).
$$

**Proof.** Twice integrating the second derivative of $s\mapsto e^{sz}$ on $[0,1]$ gives, for every real $z$,
$$
e^z=1+z+z^2\int_0^1(1-s)e^{sz}\,ds .
$$
The integral increases with $z$. Set $z=\lambda x$ and bound the integral by its value at $\lambda b$. Applying the identity also at $\lambda b$ yields the coefficient $\psi_b(\lambda)$, with $\lambda=0$ giving equality directly. The integral representation covers the whole negative half-line. Also $\psi_b(\lambda)\ge0$. The two sides of the pointwise bound are integrable at $x=X_j$, since $e^{\lambda X_j}\le e^{\lambda b}$ and $X_j\in L^2$. Conditional monotonicity and linearity give the first conditional bound by centering. For the second, use $1+y\le e^y$ at $y=\psi_b(\lambda)q_j$. $\square$

## Lemma. The variance-compensated exponential

For each fixed $\lambda\ge0$ the adapted process
$$
Z_n=\exp\bigl(\lambda S_n-\psi_b(\lambda)V_n\bigr)
$$
is a nonnegative supermartingale with $Z_0=1$.

**Proof.** Each finite $n$ has $0<Z_n\le e^{\lambda nb}$ almost surely, since $S_n\le nb$ and the subtracted term is nonnegative. The factor $Z_{n-1}e^{-\psi_b(\lambda)q_n}$ is $\mathcal F_{n-1}$-measurable and bounded almost surely. Pull it out of the conditional expectation to obtain
$$
\mathbb E[Z_n\mid\mathcal F_{n-1}]
=Z_{n-1}e^{-\psi_b(\lambda)q_n}
  \mathbb E[e^{\lambda X_n}\mid\mathcal F_{n-1}]
\le Z_{n-1}.
$$
Iteration by the tower property gives the supermartingale inequality for any two times. The quantity $q_n$ cancels inside the conditional calculation at its own step. In particular the expectation controlled by iteration is $\mathbb E e^{\lambda S_n-\psi_b(\lambda)V_n}$. If $V_n\le v$ almost surely for deterministic $v$, this also gives $\mathbb E e^{\lambda S_n}\le e^{\psi_b(\lambda)v}$. For a random $V_n$, its future terms can depend on earlier outcomes. Conditioning on its terminal value would change the information used for the increment law. $\square$

## Theorem. Freedman's maximal tail bound

Let $h(u)=(1+u)\log(1+u)-u$ for $u\ge0$. For every $t,v>0$,
$$
\mathbb P\{\exists n\ge1:\ S_n\ge t,\ V_n\le v\}
\le \exp\!\left[-\frac{v}{b^2}h\!\left(\frac{bt}{v}\right)\right]
\le \exp\!\left[-\frac{t^2}{2(v+bt/3)}\right].
$$
For $t>0$ and $v=0$, the event has probability zero.

**Proof of the stopping bound.** Define $\tau=\inf\{n\ge1:S_n\ge t,\ V_n\le v\}$, with $\inf\varnothing=\infty$. The event $\{\tau\le k\}$ is the union of the stage events for $1\le n\le k$, and so belongs to $\mathcal F_k$. For $N\ge1$, $T=\min(\tau,N)$ is a stopping time bounded by $N$. With the preceding $Z$ and for all paths,
$$
Z_T=Z_0+\sum_{j=1}^N 1_{\{T\ge j\}}(Z_j-Z_{j-1}).
$$
The event $\{T\ge j\}$ is the complement of $\{T\le j-1\}$ in $\mathcal F_{j-1}$. All terms are integrable by the finite-stage bounds. In expectation each summand is nonpositive, since the observed indicator multiplies the conditional mean of the increment of $Z$, which is nonpositive. Hence $\mathbb E Z_T\le1$.

On $\{\tau\le N\}$, the stopped value obeys $Z_T\ge\exp(\lambda t-\psi_b(\lambda)v)$. On the complement it is nonnegative. The expectation comparison therefore gives
$$
\mathbb P(\tau\le N)\le\exp[-\lambda t+\psi_b(\lambda)v].
$$
As $N$ increases, the events $\{\tau\le N\}$ increase to $\{\tau<\infty\}$. Continuity from below gives the same bound for the unrestricted crossing event for each fixed $\lambda$. Only event probabilities pass to the limit. The finite stopped expectation comparison applies also when a path has no hit or when its first hit is at the cap. [Published optional sampling interface](12-optional-sampling-and-exit-times.md)

**Optimization.** For $v>0$, the exponent $f(\lambda)=-\lambda t+v\psi_b(\lambda)$ has $f'(\lambda)=-t+(v/b)(e^{\lambda b}-1)$ and $f''(\lambda)=v e^{\lambda b}>0$. The derivative vanishes at $\lambda_{\mathrm{opt}}=\log(1+bt/v)/b$, which is positive. Write $u=bt/v$. Using $e^{b\lambda_{\mathrm{opt}}}=1+u$, we get
$$
f(\lambda_{\mathrm{opt}})=\frac{v}{b^2}\bigl(u-(1+u)\log(1+u)\bigr)
=-\frac{v}{b^2}h(u).
$$

**The constant $1/3$.** Let $g(u)=3u^2/[2(3+u)]$. Both $h$ and $g$ vanish at zero with first derivative zero. For $u\ge0$,
$$
h''(u)-g''(u)=\frac{1}{1+u}-\frac{27}{(3+u)^3}
=\frac{u^2(u+9)}{(1+u)(3+u)^3}\ge0.
$$
Integrating twice gives $h(u)\ge u^2/[2(1+u/3)]$. Inserting $u=bt/v$ gives the second exponential. Within comparisons of this form the cubic term enforces the constant. As $u\downarrow0$, $h(u)=u^2/2-u^3/6+O(u^4)$, whereas $u^2/[2(1+cu)]=u^2/2-cu^3/2+O(u^4)$. A constant $c<1/3$ would make that comparison fail for sufficiently small positive $u$.

**Zero budget.** The stopping bound before optimization still holds at $v=0$. Letting $\lambda\to\infty$ gives probability zero for $t>0$. In fact, on $\{q_j=0\}\in\mathcal F_{j-1}$ one has $\mathbb E[1_{\{q_j=0\}}X_j^2]=\mathbb E[1_{\{q_j=0\}}q_j]=0$, so $X_j=0$ there almost surely. On a common conull set, $V_n=0$ forces every $X_j$ through $n$ to be zero. The optimized bound tends to zero as $v\downarrow0$ with $t$ fixed, since $(v/b^2)h(bt/v)=(t/b+v/b^2)\log(1+bt/v)-t/b$ tends to infinity. At $t=0$ the variance-zero and sum-zero case can have probability one, for example for identically zero increments. $\square$

## Notes

### How to stop before a variance overshoot

Let $\rho_v=\inf\{k\ge0: V_{k+1}>v\}$, with value $\infty$ on an empty set. Then $\{\rho_v\le k\}=\{V_{k+1}>v\}\in\mathcal F_k$, by monotonicity and predictability. For finite $n$, $n\le\rho_v$ is equivalent to $V_n\le v$ when $v\ge0$. In particular the crossing event can also be written as $\{\sigma<\infty,\ \sigma\le\rho_v\}$ for $\sigma=\inf\{n\ge1:S_n\ge t\}$. Indeed the first threshold hit is no later than any witness and has no greater variance. In the two-stage example $\rho_{1/4}=1$ on both negative-first leaves and $\infty$ on both positive-first leaves. Comparing $V_{n-1}$ with $v$ before counting the $n$th step would allow that step's predicted variance to push the total over budget.

The event in the theorem has a finite witness. If $V_N\le v$ almost surely, it bounds $\mathbb P(\max_{1\le n\le N}S_n\ge t)$ on the entire horizon. With a random variance, the finite-horizon estimate without a variance restriction follows by adding $\mathbb P(V_N>v)$ to the displayed bound. Indeed any crossing excluded by the variance test implies $V_N>v$.

### The other tail needs its own cap

Take $\mathcal F_0$ trivial and one increment $X_1=1$ with probability $10/11$ or $X_1=-10$ with probability $1/11$. Take all later increments zero. Its mean is $10/11-10/11=0$ and $V_1=(10+100)/11=10$. The upper cap is $b=1$. At $t=v=10$ the lower crossing probability is $1/11$, while applying the same cap to the lower tail would give $\exp(-15/4)\approx0.02352$. Even doubling this value gives about $0.04704$, below the actual absolute crossing probability $1/11$. For a lower-tail theorem, apply the upper-tail theorem to $-X_j$ with an upper cap on $-X_j$. If both caps are $b$, the two bounds can be added. Conditional centering also matters: for example, $X_j=1$ for $1\le j\le8$ makes the crossing at $t=v=8$ certain, despite the upper cap $1$ and a cumulative conditional second moment of $8$.

### Classical source and formal interfaces

David A. Freedman's 1975 paper, Theorem (1.6) on p. 102 and Theorem (4.1) on pp. 107–108 under the one-sided condition (3.4), uses increments normalized to upper cap $1$. Its $V_j$ is one conditional variance and its $T_n$ is the accumulated variance. With increments $X_j/b$ the paper's threshold $a$ becomes $t/b$ and its variance budget becomes $v/b^2$. Its first bound becomes the Bennett form proved here. Its simpler printed bound scales to $\exp[-t^2/(2(v+bt))]$. The $1/3$ form here follows by the separate comparison of $h$ and $g$. [Freedman, original publication](https://doi.org/10.1214/aop/1176996452) · [Printed theorem and proof](https://gwern.net/doc/statistics/probability/1975-freedman.pdf#page=8)

The source register records the pinned Mathlib conditional expectation, stopping and conditional sub-Gaussian production bodies [Lean, read]. Azuma's pinned declaration supplies a terminal bound with deterministic sub-Gaussian parameters. The fixed-source search found no direct declaration for the scalar budgeted Freedman bound. The one-step compensation and its maximal consequence above are [Expository]. [Declaration and literature record](../sources/SOURCES.md#ch12-freedman-predictable-variance-sources) · [Chapter 12](12-galois-representations-and-local-langlands.md#124-lemmas-and-proofs)
