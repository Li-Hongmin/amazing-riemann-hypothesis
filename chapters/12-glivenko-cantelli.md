# Glivenko–Cantelli and the empirical distribution

[Chapter 12, §12.4](12-galois-representations-and-local-langlands.md#124-lemmas-and-proofs) · [Declaration and source map](../sources/SOURCES.md#ch12-glivenko-cantelli-sources)

## Motivation

A sample gives a frequency for every threshold on the real line. For a fixed threshold, the strong law controls this frequency because it is an average of zeroes and ones. The Glivenko–Cantelli theorem gives one almost sure conclusion for the largest error over all thresholds, including thresholds selected after seeing the sample. The proof uses a finite grid in **probability mass** at each precision. At a jump of the distribution, the two sides of the jump require separate counts. [Durrett, Example 2.4.8 and Theorem 2.4.9, pp. 79–80](../sources/SOURCES.md#ch12-glivenko-cantelli-sources)

## Three samples by hand

### Bernoulli trials

For a Bernoulli law with success probability $1/4$, the CDF is $0$ on $x<0$, $3/4$ on $0\le x<1$, and $1$ on $x\ge1$. For the sample $(0,0,1,1)$ the empirical CDF on the same intervals is $0,1/2,1$. The largest absolute error is $1/4$. For an arbitrary sample of $n$ such trials, if $S_n$ counts successes, the supremum is exactly $|S_n/n-1/4|$.

### A point mass mixed with a uniform law

Give mass $1/2$ to $0$ and mass $1/2$ to the uniform law on $(0,2)$. Then
$$
F(x)=\begin{cases}
0 & x<0,\\
1/2+x/4 & 0\le x<2,\\
1 & x\ge2.
\end{cases}
$$
For the sample $(0,1/2,1,3/2)$, the successive levels of $F_4$ are $0,1/4,1/2,3/4,1$ with jumps at the four listed sample values. At $0$ the strict counts give $F_4(0-)=F(0-)=0$, while the closed counts give $F_4(0)-F(0)=-1/4$. On each interval between jumps, $F_4-F$ decreases linearly up to $2$. At $1/2,1,3/2$ the pairs of left-limit and actual errors are respectively $(-3/8,-1/8)$, $(-1/4,0)$ and $(-1/8,1/8)$. The error tends to zero at $2$ and vanishes outside $[0,2]$. Thus the supremum is $3/8$, approached just below $1/2$.

### Unbounded support on both sides

Take the Laplace law with density $e^{-|x|}/2$. Its CDF is $e^x/2$ for $x\le0$ and $1-e^{-x}/2$ for $x\ge0$. In the sample $(-\log 2,0,\log 2)$ the empirical levels are $0,1/3,2/3,1$. The true CDF at the three jumps is $1/4,1/2,3/4$. The pairs of left-limit and actual errors are $(-1/4,1/12)$, $(-1/6,1/6)$ and $(-1/12,1/4)$. Between jumps the error is decreasing. The left tail has error $-e^x/2$ and the right tail has error $e^{-x}/2$. Hence the supremum is $1/4$.

## Definitions and measurability

Let $X_1,X_2,\ldots$ be independent, identically distributed measurable real random variables on $(\Omega,\mathcal A,\mathbb P)$. Denote their common Borel law by $\mu$, and let $F(x)=\mu(({-\infty},x])$. For $n\ge1$, the **empirical measure** and its CDF are
$$
\mu_n^\omega=\frac1n\sum_{i=1}^n\delta_{X_i(\omega)},\qquad
F_n(\omega,x)=\mu_n^\omega(({-\infty},x])
=\frac1n\sum_{i=1}^n\mathbf 1_{\{X_i(\omega)\le x\}}.
$$
Each Dirac mass evaluates on a Borel set $A$ as $\mathbf 1_A(X_i(\omega))$. Thus $\mu_n^\omega$ is a probability for every $\omega$, and $\omega\mapsto\mu_n^\omega(A)$ is measurable for every fixed Borel $A$.

For any probability $\nu$ on $\mathbb R$, continuity of measure on half-lines gives right continuity of its CDF $G$, the limits $G(-\infty)=0$ and $G(+\infty)=1$, and
$$
G(x-)=\lim_{t\uparrow x}G(t)=\nu(({-\infty},x)),\qquad
G(x)-G(x-)=\nu(\{x\}).
$$
Indeed, endpoints decreasing to $x$ give decreasing closed half-lines with intersection $(-\infty,x]$, and endpoints increasing strictly to $x$ give a union equal to $(-\infty,x)$. The limits at infinity follow from exhaustion of $\mathbb R$ or decrease to the empty set. These facts apply to $F$ and to each $F_n(\omega,\cdot)$.

**Lemma (measurable uniform error).** For each $n$, the function $D_n(\omega)=\sup_{x\in\mathbb R}|F_n(\omega,x)-F(x)|$ is measurable.

**Proof.** For any $x$ take rationals decreasing to $x$ from above. Right continuity gives convergence of the absolute differences to the absolute difference at $x$, for every $\omega$. Thus
$$
D_n(\omega)=\sup_{q\in\mathbb Q}|F_n(\omega,q)-F(q)|.
$$
Both sides are in $[0,1]$. For each real $t$, the event $\{D_n>t\}$ is the countable union over $q$ of the corresponding measurable strict superlevel events. Consequently $\{D_n\to0\}$ is measurable as well, since it equals $\bigcap_{m\ge1}\bigcup_{N\ge1}\bigcap_{n\ge N}\{D_n<1/m\}$. $\square$

## Lemma. Finite bracketing by probability mass

Fix an integer $m\ge2$. For $j=1,\dots,m-1$ put
$$
t_j=\inf\{y\in\mathbb R:F(y)\ge j/m\}.
$$
The two tail limits give a nonempty set bounded below, so $t_j$ is real. The cutpoints are nondecreasing. If $y<t_j$, then $F(y)<j/m$. For every $h>0$ the defining set has a point below $t_j+h$, hence $F(t_j+h)\ge j/m$. It follows from right continuity and the left limit that
$$
F(t_j-)\le j/m\le F(t_j).
$$
Several levels may have the same cutpoint when a jump crosses them.

List the distinct real cutpoints in increasing order and adjoin $-\infty$ and $+\infty$. For adjacent endpoints $a<b$, define
$$
L_a=\begin{cases}\varnothing & a=-\infty,\\(-\infty,a] & a\in\mathbb R,\end{cases}
\qquad
U_b=\begin{cases}\mathbb R & b=+\infty,\\(-\infty,b) & b\in\mathbb R.\end{cases}
$$
If $b$ is finite, take the first index $j$ for which $b=t_j$. For $j>1$, the predecessor $t_{j-1}$ equals $a$, giving $F(a)\ge(j-1)/m$ and $F(b-)\le j/m$. For $j=1$, the lower mass is $0$ and the upper mass is at most $1/m$. If $b=+\infty$, its upper mass is $1$ and $a=t_{m-1}$ has mass $F(a)\ge(m-1)/m$. In every case
$$
\mu(U_b)-\mu(L_a)\le 1/m.
$$
For $a<x<b$ we have $L_a\subseteq(-\infty,x]\subseteq U_b$. At a finite grid point $x=c$, use the exact bracket with both ends $(-\infty,c]$. This brackets every closed half-line by members of a finite family of Borel sets.

The difference $U_b\setminus L_a$ is $(a,b)$ with the corresponding tail convention. Every atom of mass greater than $1/m$ is therefore a cutpoint. For thresholds just below a cutpoint $c$ the upper mass is $F(c-)$, and for thresholds just above $c$ the lower mass is $F(c)$. The mass of an open cell excludes both endpoint atoms. $\square$

## Theorem. Glivenko–Cantelli [Expository]

For any real iid sequence as above,
$$
\mathbb P\left(\lim_{n\to\infty}\sup_{x\in\mathbb R}
|F_n(\cdot,x)-F(x)|=0\right)=1.
$$

**Proof.** For any deterministic Borel set $A$, the variables $\mathbf 1_A(X_i)$ are iid and have mean $\mu(A)$ and variance $\mu(A)(1-\mu(A))$. Measurability follows by preimage, and independence follows by applying independence of the $X_i$ to the preimages of sets under the indicator. The [finite-variance iid strong law](12-kolmogorov-maximal-inequality-and-strong-law.md#proof-of-the-finite-variance-iid-strong-law) gives $\mu_n^\omega(A)\to\mu(A)$ on a measurable event of probability one. In particular both strict and non-strict counts converge at each fixed grid point.

At level $m$, let $\mathcal B_m$ consist of the open and closed left half-lines at every real cutpoint, together with $\varnothing$ and $\mathbb R$. Intersect the strong-law events for the finitely many members to get $E_m$ of probability one. Then $E=\bigcap_{m\ge2}E_m$ is one measurable event of probability one, since its complement is a countable union of null events. Fix $\omega\in E$ and put
$$
e_{n,m}(\omega)=\max_{A\in\mathcal B_m}|\mu_n^\omega(A)-\mu(A)|.
$$
For each $m$ the maximum tends to zero since the family is finite. Given any real $x$, take a bracket $L\subseteq H\subseteq U$ for $H=(-\infty,x]$ from the lemma. Monotonicity of both measures gives
$$
\begin{aligned}
\mu_n^\omega(H)-\mu(H)&\le \mu_n^\omega(U)-\mu(L)
 \le e_{n,m}(\omega)+1/m,\\
\mu(H)-\mu_n^\omega(H)&\le \mu(U)-\mu_n^\omega(L)
 \le e_{n,m}(\omega)+1/m .
\end{aligned}
$$
Hence $D_n(\omega)\le e_{n,m}(\omega)+1/m$ for all $n$ and every $m\ge2$. For any $\varepsilon>0$ choose $m$ with $1/m<\varepsilon/2$, then take $n$ large enough that $e_{n,m}(\omega)<\varepsilon/2$. The same bound holds for all $x$. $\square$

## Remarks

**Rational evaluation and atoms.** The rational supremum identity is a statement for each fixed pair of right-continuous CDFs. For an irrational $a$, the CDFs of $\delta_{a+1/n}$ converge at each rational to the CDF of $\delta_a$. The uniform error is $1$ at $x=a$ for every $n$. The endpoint strong laws for the actual empirical sample supply the control missing in this deterministic example.

**Dependence.** Let $Y$ be a fair Bernoulli variable and set $X_i=Y$ for every $i$. The sequence has a common marginal law and is exchangeable. For $0\le x<1$, its empirical CDF is $\mathbf 1_{\{Y=0\}}$ and $F(x)=1/2$. The absolute error is $1/2$ on this interval and zero elsewhere for every sample and every $n$. The failure is already at a fixed threshold.

**Weak convergence on the original space.** On $E$ the CDFs converge at all thresholds. In particular they converge at the continuity points of $F$, which gives $\mu_n^\omega\Rightarrow\mu$ by the [real-line CDF criterion](12-real-line-tightness.md#lemma-from-cdf-continuity-points-to-bounded-continuous-tests). The empirical measures are formed from the original sample throughout.

**Scope.** The proof works with arbitrary jumps and tails because it applies the strong law to bounded indicators. The Dvoretzky–Kiefer–Wolfowitz inequality with Massart’s optimal constant is a separate finite-sample result. This page gives the classical [Expository] proof. The fixed archive pin supplies component declarations. The Atlas roadmap records the statement, and a separate Atlas Lean module proves the uniform almost sure bound under its own pin. The connection to Chapter 12, P14 is as a probability companion. The arithmetic row used in the mother chapter has its own producer and consumer, identified in the source map, and this theorem adds no RH input. [Sources and scope](../sources/SOURCES.md#ch12-glivenko-cantelli-sources)
