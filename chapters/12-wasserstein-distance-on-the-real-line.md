# First Wasserstein distance on the real line

**Chapter 12 · P14 probability companion · [Expository]**

## Motivation

Samples can have similar cumulative distribution functions while a small amount of mass has moved a long way. A uniform bound on CDF error, such as the one in the Glivenko–Cantelli theorem, controls discrepancies at each threshold. To account for how far they extend, integrate those discrepancies over the location of the threshold. The result is the least mean distance between two random variables with the prescribed laws. The same uniform draw that realizes both laws by their quantiles achieves that cost. [Glivenko–Cantelli](12-glivenko-cantelli.md) · [Real-line Skorokhod representation](12-real-line-skorokhod-representation.md)

## Worked examples

### Two atomic laws whose CDFs cross

Let $\delta_a$ be unit mass at $a$. Take $\mu=\frac12\delta_{-1}+\frac12\delta_2$ and $\nu=\frac34\delta_0+\frac14\delta_3$. With the convention that a CDF includes the mass at the threshold, the calculation is

| Threshold $t$ | $F_\mu(t)$ | $F_\nu(t)$ | Contribution to $\int_{\mathbb R}\lvert F_\mu-F_\nu\rvert\,dt$ |
| --- | --- | --- | --- |
| $t<-1$ | $0$ | $0$ | $0$ |
| $-1\le t<0$ | $1/2$ | $0$ | $1\cdot(1/2)=1/2$ |
| $0\le t<2$ | $1/2$ | $3/4$ | $2\cdot(1/4)=1/2$ |
| $2\le t<3$ | $1$ | $3/4$ | $1\cdot(1/4)=1/4$ |
| $3\le t$ | $1$ | $1$ | $0$ |

The quantile takes the first location at which the CDF reaches the chosen level. In particular $Q_\mu(1/2)=-1$ and $Q_\nu(3/4)=0$, the left endpoints of the corresponding CDF plateaus. Read both quantiles at the same level $u$.

| Level $u$ | $Q_\mu(u)$ | $Q_\nu(u)$ | Slice length | Distance times length |
| --- | --- | --- | --- | --- |
| $0<u\le1/2$ | $-1$ | $0$ | $1/2$ | $1/2$ |
| $1/2<u\le3/4$ | $2$ | $0$ | $1/4$ | $1/2$ |
| $3/4<u<1$ | $2$ | $3$ | $1/4$ | $1/4$ |

The resulting joint law is $\frac12\delta_{(-1,0)}+\frac14\delta_{(2,0)}+\frac14\delta_{(2,3)}$. The first coordinate has masses $1/2$ and $1/4+1/4=1/2$. The second has masses $1/2+1/4=3/4$ and $1/4$. Both integrals and the cost of the displayed coupling equal $5/4$. The lower bound below shows that every other coupling costs at least this much.

### A rare atom moving to infinity

For integers $n\ge2$ compare the laws
$$
\mu_n=(1-1/n)\delta_0+(1/n)\delta_n,\qquad
\rho_n=(1-1/n^2)\delta_0+(1/n^2)\delta_n
$$
with $\delta_0$. For either sequence the bounded continuous test integral differs from $f(0)$ by the mass at $n$ times $f(n)-f(0)$. Both sequences converge weakly to $\delta_0$. Their first absolute moments are $1$ and $1/n$, respectively, whereas that of $\delta_0$ is zero. Every coupling with $\delta_0$ has second coordinate zero almost surely. The costs are therefore exactly $W_1(\mu_n,\delta_0)=1$ and $W_1(\rho_n,\delta_0)=1/n$. The CDF discrepancy for $\mu_n$ has height $1/n$ on $[0,n)$ and vanishes elsewhere. Its supremum goes to zero while its area stays at one. For $\rho_n$ the same interval has discrepancy $1/n^2$ and area $1/n$.

## Definitions

Write $\mathcal P_1(\mathbb R)$ for the Borel probability measures $\eta$ with $m_1(\eta)=\int_{\mathbb R}|x|\,d\eta(x)<\infty$. Write $\eta_n\Rightarrow\eta$ if $\int f\,d\eta_n\to\int f\,d\eta$ for every bounded continuous real $f$.

Use $F_\eta(t)=\eta((-\infty,t])$ and
$$
Q_\eta(u)=\inf\{t\in\mathbb R:F_\eta(t)\ge u\},\qquad 0<u<1.
$$
On the open unit interval let $\lambda$ be Lebesgue probability and $U(u)=u$. We use the previously proved facts that $Q_\eta$ is finite, nondecreasing and Borel measurable, that $Q_\eta(u)\le t$ exactly when $u\le F_\eta(t)$, and that $(Q_\eta)_\#\lambda=\eta$. Here $T_\#\lambda(B)=\lambda(T^{-1}(B))$ is the pushforward. The threshold identity includes equality at jumps and plateaus. When $F_\eta(t)$ is $0$ or $1$, the event in the probability interval is empty or full, respectively. Only interior levels of $Q_\eta$ are used. [Threshold identity and marginal law](12-real-line-skorokhod-representation.md#lemma-1-the-threshold-identity-and-the-law)

A **coupling** of $\mu,\nu$ is a Borel probability $\pi$ on $\mathbb R^2$ with $\mu,\nu$ as its first and second coordinate pushforwards. Denote all such couplings by $\Pi(\mu,\nu)$. This set contains the product law $\mu\otimes\nu$. On the probability space with law $\pi$, use $X(x,y)=x$, $Y(x,y)=y$. For $\mu,\nu\in\mathcal P_1(\mathbb R)$ define
$$
W_1(\mu,\nu)=\inf_{\pi\in\Pi(\mu,\nu)}
  \int_{\mathbb R^2}|x-y|\,d\pi(x,y).
$$
Every cost is finite since $|X-Y|\le |X|+|Y|$ and integrating the two summands against $\pi$ gives $m_1(\mu)+m_1(\nu)$ by the marginal laws. The same pushforward rule gives $\int_0^1 |Q_\eta(u)|\,du=m_1(\eta)$.

## Lemma. Distance and half-line indicators

For any real $x,y$,
$$
|x-y|=\int_{\mathbb R}
 \big|\mathbf 1_{\{x\le t\}}-\mathbf 1_{\{y\le t\}}\big|\,dt .
$$

**Proof.** When $x<y$ the absolute difference is the indicator of $[x,y)$. When $y<x$ it is the indicator of $[y,x)$, and it vanishes when $x=y$. Lebesgue measure of either half-open interval is its length. The inclusion of the smaller endpoint and exclusion of the larger endpoint follow from using closed left half-lines in the CDF. Using strict left half-lines instead would flip the endpoints of the interval of disagreement. With atoms, the two kinds of left half-lines can have different probabilities at a fixed threshold. We keep the closed convention throughout. $\square$

## Theorem. The CDF and quantile formulas

For all $\mu,\nu\in\mathcal P_1(\mathbb R)$,
$$
\begin{aligned}
W_1(\mu,\nu)
 &= \inf_{\pi\in\Pi(\mu,\nu)}\int_{\mathbb R^2}|x-y|\,d\pi(x,y)\\
 &= \int_{\mathbb R}|F_\mu(t)-F_\nu(t)|\,dt\\
 &= \int_0^1|Q_\mu(u)-Q_\nu(u)|\,du .
\end{aligned}
$$
The infimum is achieved by the joint law of $(Q_\mu(U),Q_\nu(U))$.

**Proof.** For an arbitrary coupling $\pi$, put $A_t=\{X\le t\}$ and $B_t=\{Y\le t\}$. The integrand in the lemma is jointly Borel in $(x,y,t)$ since the order relations define closed sets. It is nonnegative, and both $\pi$ and Lebesgue measure are $\sigma$-finite. Tonelli gives
$$
\int_{\mathbb R^2}|x-y|\,d\pi(x,y)
 =\int_{\mathbb R}
 \left(\pi(A_t\setminus B_t)+\pi(B_t\setminus A_t)\right)\,dt .
$$
At each $t$, $\pi(A_t)-\pi(B_t)=F_\mu(t)-F_\nu(t)$ is the difference of the two nonnegative terms inside the integral. Their sum is at least the absolute value of that difference. This proves the CDF lower bound for every coupling and shows that the CDF integral is finite.

For the proposed attaining law, the pair of quantiles is Borel by coordinate measurability and its pushforward has the prescribed marginals by the earlier lemma. At every threshold the two events are $\{U\le F_\mu(t)\}$ and $\{U\le F_\nu(t)\}$. These are nested initial intervals, also when a threshold lies at an atom or on a plateau, when the two levels agree, or when one is $0$ or $1$. Their disagreement has probability exactly $|F_\mu(t)-F_\nu(t)|$. The Tonelli computation is therefore an equality with the CDF lower bound. The cost of this law is the displayed quantile integral by pushforward. $\square$

The quantile formula gives symmetry and the triangle inequality directly by the corresponding facts for absolute values. If its value is zero then the two quantiles agree almost everywhere and their pushforwards agree. Conversely identical laws have identical quantiles. Thus $W_1$ is a metric on $\mathcal P_1(\mathbb R)$.

## Corollary. An attaining Lipschitz test

With $\operatorname{Lip}(f)\le1$ meaning $|f(x)-f(y)|\le|x-y|$ for all $x,y$, one has
$$
W_1(\mu,\nu)=\max_{\operatorname{Lip}(f)\le1,\ f(0)=0}
  \left(\int f\,d\mu-\int f\,d\nu\right).
$$

**Proof.** Each such $f$ satisfies $|f(x)|\le |x|$, so both integrals are finite. Under any coupling the displayed difference is the integral of $f(X)-f(Y)$, bounded above by the cost. The same argument with $-f$ bounds the absolute difference by $W_1$.

Put $s(t)=\operatorname{sgn}(F_\nu(t)-F_\mu(t))$, with $\operatorname{sgn}(0)=0$, and set $f(x)=\int_0^x s(t)\,dt$ using the oriented integral. This Borel sign is bounded by one in absolute value, so $f(0)=0$ and $\operatorname{Lip}(f)\le1$. For all $x,y$,
$$
f(x)-f(y)=\int_{\mathbb R} s(t)
          \left(\mathbf 1_{\{y\le t\}}-\mathbf 1_{\{x\le t\}}\right)\,dt .
$$
For $x>y$ this is the integral over $[y,x)$, and for $x<y$ it is minus the integral over $[x,y)$. The absolute integrand has integral at most $|x-y|$ in $t$. Integrating this bound under any coupling gives a finite bound on the full absolute integral by Tonelli. Hence signed Fubini applies and gives
$$
\int f\,d\mu-\int f\,d\nu
 =\int_{\mathbb R}s(t)(F_\nu(t)-F_\mu(t))\,dt
 =\int_{\mathbb R}|F_\nu(t)-F_\mu(t)|\,dt .
$$
The CDF formula identifies this value with $W_1$. $\square$

## Lemma. Weak convergence and uniform first-moment tails

Assume $\mu_n,\mu\in\mathcal P_1(\mathbb R)$ and $\mu_n\Rightarrow\mu$. Then $m_1(\mu_n)\to m_1(\mu)$ if and only if
$$
\lim_{R\to\infty}\sup_{n\ge1}
       \int_{\{|x|>R\}}|x|\,d\mu_n(x)=0 .
$$

**Proof.** For $R>0$ put $b_R(x)=\min(|x|,R)$ and $e_R(x)=(|x|-R)_+=|x|-b_R(x)$. If the moments converge, testing weak convergence with the bounded continuous $b_R$ gives $\int e_R\,d\mu_n\to\int e_R\,d\mu$ for each fixed $R$. The right-hand integral goes to zero as $R\to\infty$ by domination by $|x|$. Given $\varepsilon>0$, choose $R_0$ with $\int e_{R_0}\,d\mu<\varepsilon/2$. For all sufficiently large $n$, $\int e_{R_0}\,d\mu_n<\varepsilon$. For the remaining finitely many indices choose $R\ge R_0$ so that each $\int e_R\,d\mu_n<\varepsilon$, by their individual first-moment bounds and dominated convergence. Monotonicity in $R$ gives the same estimate for the large indices. Finally $|x|\mathbf 1_{\{|x|>2R\}}\le 2 e_R(x)$, which gives the uniform tail limit.

Conversely, $0\le e_R(x)\le |x|\mathbf 1_{\{|x|>R\}}$. The uniform tail condition makes $\sup_n\int e_R\,d\mu_n$ small, and $\int e_R\,d\mu$ tends to zero by dominated convergence. At fixed $R$, the integrals of $b_R$ converge by weak convergence. Using $|x|=b_R(x)+e_R(x)$, first bound the two tails at large $R$ and then take $n\to\infty$ for this $R$. This gives convergence of the moments. $\square$

## Theorem. Convergence in first Wasserstein distance

For $\mu_n,\mu\in\mathcal P_1(\mathbb R)$, $W_1(\mu_n,\mu)\to0$ if and only if $\mu_n\Rightarrow\mu$ and $m_1(\mu_n)\to m_1(\mu)$.

**Proof of sufficiency.** The real-line Skorokhod theorem gives $Q_{\mu_n}(U)\to Q_\mu(U)$ almost surely on the common interval. Write $X_n=Q_{\mu_n}(U)$ and $X=Q_\mu(U)$. With $T_R(x)=\max(-R,\min(x,R))$, one has $|x-T_R(x)|=e_R(x)$, and the clipped difference is bounded by $2R$. For each fixed $R$, continuity of $T_R$ and dominated convergence show that $\int |T_R(X_n)-T_R(X)|\,d\lambda\to0$. By the triangle inequality and the marginal laws,
$$
\begin{aligned}
W_1(\mu_n,\mu)
 &=\int |X_n-X|\,d\lambda\\
 &\le \int e_R\,d\mu_n+\int e_R\,d\mu
       +\int |T_R(X_n)-T_R(X)|\,d\lambda .
\end{aligned}
$$
The uniform first-moment tail lemma makes the first term uniformly small and integrability of $\mu$ makes the second small. Choose $R$ for these two estimates, then take the limit in $n$ for that $R$. [Almost sure quantile convergence](12-real-line-skorokhod-representation.md#theorem-real-line-skorokhod-representation)

**Proof of necessity.** For every Lipschitz $g$ with finite Lipschitz constant $L$, the estimate $|g(x)|\le |g(0)|+L|x|$ gives integrability. Integrating $|g(X)-g(Y)|\le L|X-Y|$ in any coupling and taking the infimum gives
$$
\left|\int g\,d\mu_n-\int g\,d\mu\right|\le L W_1(\mu_n,\mu).
$$
For $g(x)=|x|$ this gives moment convergence. In particular some finite $C$ bounds all the first moments, including that of $\mu$. Each of these laws $\eta$ then satisfies $\eta(\{|x|>R\})\le C/R$. This is uniform tightness on the compact intervals $[-R,R]$.

To verify weak convergence, take a bounded continuous $h$ and $M=\sup_x|h(x)|$. For fixed $R>0$ and $\varepsilon>0$, uniform continuity on $[-R,R]$ gives a finite mesh fine enough that linear interpolation of $h$ at the mesh points differs from $h$ there by at most $\varepsilon$. Extend the interpolant $g$ constantly from the endpoints to the respective tails. Its finitely many slopes give a finite global Lipschitz constant $L$, and $|g|\le M$ by convexity of the interpolation. Therefore
$$
\left|\int h\,d\mu_n-\int h\,d\mu\right|
 \le 2\varepsilon+4MC/R+L W_1(\mu_n,\mu).
$$
Choose $R$ large to make $4MC/R$ small, then fix the interpolant on that interval and take $n\to\infty$. Since the approximation error and tail bound can be made arbitrarily small, the weak tests converge. $\square$

## Notes

**Joint laws and transport cost.** The Skorokhod representation chooses a joint law with the specified one-time marginals and almost sure convergence. An existing joint law can change in this construction. For example, two fair Bernoulli variables coupled to be complementary always have distance one. The common quantile draw gives two equal coordinates with those marginals and cost zero. The transport theorem proves a minimum over couplings with specified marginals.

**Empirical laws.** For an iid sample, Glivenko–Cantelli gives a full-probability event of uniform CDF convergence. On each path in that event, the real-line CDF criterion gives weak convergence. When $\mu\in\mathcal P_1(\mathbb R)$, the additional test for $W_1$ convergence is convergence of the empirical average of $|X_i|$ to $m_1(\mu)$. The rare-atom example shows why uniform CDF control on its own need not control the integral over the whole line. [Empirical CDFs and weak convergence](12-glivenko-cantelli.md#remarks)

**Source scope.** The fixed archive pin supplies the measure, integral and CDF components. Its generalized inverse gives a single output law for each kernel parameter. The threshold lower bound, optimal joint law, attaining test and moment convergence proofs here are classical [Expository] supplements. [Declaration and classical source register](../sources/SOURCES.md#ch12-wasserstein-sources) · [P14 mother chapter](12-galois-representations-and-local-langlands.md)
