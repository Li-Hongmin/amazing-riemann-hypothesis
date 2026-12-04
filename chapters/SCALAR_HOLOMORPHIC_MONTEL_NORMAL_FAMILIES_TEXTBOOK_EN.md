# Montel’s theorem for scalar holomorphic functions

## Motivation

The local uniform limit theorem in Chapter 4 begins with a function and a sequence already converging to it. Suppose we know only a common bound on every compact subset of the domain. Cauchy’s estimate controls the oscillation of every member of the sequence using a bound slightly farther out. Arzelà–Ascoli then supplies a limit on one compact set. To get a limit on the whole open set, we must keep the choices of indices compatible as the compact sets grow. [Chapter 4, §4.10.33](04-auxiliary-prime-pairs-and-host-fields.md#p13-derivative-limit)

## Two worked examples

### Powers on the unit disk

Let $f_n(z)=z^n$ on $\mathbb D=\{z:|z|<1\}$. On $|z|\le\rho$, where $0<\rho<1$, the error from zero is exactly $\rho^n$, attained on the boundary. For an integer $m\ge0$, the $m$th derivative is zero if $n<m$. If $n\ge m$, then
$$
f_n^{(m)}(z)=\frac{n!}{(n-m)!}z^{n-m},\qquad
\sup_{|z|\le\rho}|f_n^{(m)}(z)|=\frac{n!}{(n-m)!}\rho^{n-m}.
$$
The formula includes $m=0$ and the constant derivative $m=n$. On $\{0\}$ the error is $m!$ when $n=m$ and zero otherwise. For fixed $m$, the ratio of successive positive disk errors is $\rho(n+1)/(n+1-m)$. For any $\rho<q<1$ it is at most $q$ once $n+1\ge qm/(q-\rho)$. This gives geometric decay for each fixed order along the full sequence. At $n=8$ on $|z|\le1/2$, the errors for orders $0,1,2$ are $1/256$, $1/16$, and $7/8$. Every compact subset of $\mathbb D$ lies in some such disk. Over the entire open unit disk the order-zero error has supremum $1$ for every $n$.

### Rational functions with moving parameters

Fix $0\le r<1$. For $|a_n|\le r$, put $F_{a_n}(z)=1/(1-a_nz)$ on $\mathbb D$. On $|z|\le\rho<1$ the bound is $1/(1-r\rho)$ since $|1-a_nz|\ge1-r\rho$. The parameter disk is compact, so one strictly increasing sequence of indices $n_j$ gives $a_{n_j}\to a$ with $|a|\le r$. For every $|z|\le\rho$,
$$
F_{a_{n_j}}(z)-F_a(z)
=\frac{(a_{n_j}-a)z}{(1-a_{n_j}z)(1-az)},\qquad
|F_{a_{n_j}}(z)-F_a(z)|\le
\frac{\rho|a_{n_j}-a|}{(1-r\rho)^2}.
$$
The parameter subsequence was chosen before $\rho$. For the same indices and each $m\ge1$, direct differentiation gives $F_a^{(m)}(z)=m!a^m/(1-az)^{m+1}$. Set $R=(1+\rho)/2$. Each radius-$R-\rho$ circle about a point of $|z|\le\rho$ lies in $|w|\le R$. Applying the Cauchy estimate to the difference gives
$$
\sup_{|z|\le\rho}|F_{a_{n_j}}^{(m)}(z)-F_a^{(m)}(z)|
\le \frac{m! R}{(R-\rho)^m(1-rR)^2}|a_{n_j}-a|.
$$
For $r=1/2$, take $a_{2j}=1/2-1/(4j)$ and $a_{2j-1}=-1/2$ for $j\ge1$. The even subsequence has limit parameter $1/2$. On $|z|\le1/2$ its function error is at most $2/(9j)$, and $R=3/4$ gives a first derivative error at most $48/(25j)$. The odd subsequence is constant with parameter $-1/2$. Evaluation at $z=1/2$ gives distinct limits $4/3$ and $4/5$.

## Definitions

Write $\mathcal H(U)$ for the scalar holomorphic functions on an open $U\subseteq\mathbb C$. For compact $K\subset U$ write $\|g\|_K=\sup_{z\in K}|g(z)|$ for continuous $g$, with value zero on empty $K$. A family $\mathcal F\subseteq\mathcal H(U)$ is **locally bounded** if for each compact $K\subset U$ some finite $M_K$ satisfies $\|h\|_K\le M_K$ for all $h\in\mathcal F$. Equivalently, each point has an open neighborhood on which the family has one bound. A small closed disk gives such a neighborhood from the compact-set condition. Conversely, finitely many neighborhoods cover a given compact set, and the maximum of their bounds works on it.

Here **locally uniform convergence** means uniform convergence on every compact subset of $U$. It agrees with the neighborhood formulation for sequences. For each positive tolerance and each point, some neighborhood and some cutoff work for all later terms there. Compact neighborhoods give this from compact convergence. Conversely, choose finitely many neighborhoods for a given compact and tolerance, then take the largest cutoff. A family is **normal** in the scalar sense used here if every sequence in it has a subsequence converging locally uniformly to a member of $\mathcal H(U)$.

## Two preparations

### An exhaustion that eventually contains every compact set

**Lemma.** There are compact $K_j\subset U$ for $j\ge1$ with $K_j\subseteq\operatorname{int} K_{j+1}$ and $U=\bigcup_{j\ge1}\operatorname{int} K_j$. Each compact $K\subset U$ lies in one $K_j$.

*Proof.* For proper $U$, let $d(z)=\operatorname{dist}(z,\mathbb C\setminus U)$ and set
$$
K_j=\{z:|z|\le j,\ d(z)\ge 1/j\}.
$$
The distance to the nonempty closed complement is continuous by the triangle inequality. The inequalities define a closed bounded set, hence a compact set, and positive distance forces membership in $U$. Both inequalities for $K_{j+1}$ hold strictly on $K_j$. At each point of $U$ the distance to the complement is positive, so both inequalities are eventually strict there. For $U=\mathbb C$ use $K_j=\{z:|z|\le j\}$. For $U=\varnothing$ the displayed construction gives empty layers. The increasing interiors cover each compact $K$. A finite subcover gives the claim by taking its largest index. $\square$

### A common Cauchy modulus from a thicker compact set

**Lemma.** Given a nonempty compact $K\subset U$, there is $\delta>0$ such that $K_{2\delta}=\{w:\operatorname{dist}(w,K)\le2\delta\}$ is compact and contained in $U$. If $\|h\|_{K_{2\delta}}\le M$ for every $h\in\mathcal F\subseteq\mathcal H(U)$, then
$$
|h(y)-h(x)|\le\frac M\delta|y-x|
\qquad(x,y\in K,\ |y-x|\le\delta,\ h\in\mathcal F).
$$

*Proof.* If $U$ has nonempty complement, its distance function has a positive minimum on $K$. Choose $2\delta$ smaller than that minimum. For $U=\mathbb C$ any $\delta>0$ works. The thickening is closed and bounded, and the distance condition ensures containment in $U$. For any $w$ at distance at most $\delta$ from $K$, the closed radius-$\delta$ disk about $w$ lies in $K_{2\delta}$ by the triangle inequality. The Cauchy first-derivative formula on its boundary has denominator of modulus $\delta^2$, circle length $2\pi\delta$, and prefactor of modulus $1/(2\pi)$. Thus $|h'(w)|\le M/\delta$. For $x,y$ as in the lemma, the real segment $w(t)=x+t(y-x)$ stays within $\delta$ of $K$ because $x\in K$. Integrate $(h\circ w)'(t)=h'(w(t))(y-x)$ over $0\le t\le1$ to get the inequality. Holomorphy gives continuity of the derivative there. The segment can leave $K$ itself. $\square$ [Cauchy estimates and convergence](17-behrends-sphere-lemma-and-host-geometry.md#174141-why-dirichlet-series-can-be-differentiated-term-by-term)

## Montel’s theorem and the common subsequence

**Theorem. [Paper]** Let $U\subseteq\mathbb C$ be open, and let $(f_n)$ be a sequence in $\mathcal H(U)$ with one bound on each compact subset, uniform in $n$. There exist strictly increasing indices $n_j$ and $f\in\mathcal H(U)$ such that
$$
\forall m\ge0\ \forall K\subset U\text{ compact}\ \forall\varepsilon>0\
\exists J\ \forall j\ge J,\qquad
\|f_{n_j}^{(m)}-f^{(m)}\|_K<\varepsilon .
$$
Here $m$ is an integer and order zero denotes the function. In particular, every locally bounded family is normal in the stated scalar sense. [Classical references](../sources/SOURCES.md#ch04-scalar-montel-sources)

*Proof. [Expository]* The empty domain is immediate. Start with all positive integers as $I_0$ and use the compact exhaustion above. At stage $k$, restrict to $K_k$ the terms indexed increasingly by $I_{k-1}$. These restrictions are equicontinuous by the second lemma and take values in a common compact scalar disk by local boundedness. The compact metric Arzelà–Ascoli theorem yields an infinite $I_k\subseteq I_{k-1}$ along which the restrictions converge uniformly to $g_k\in C(K_k,\mathbb C)$. For an empty layer take $I_k=I_{k-1}$ and the unique empty function. [Chapter 2, compact Arzelà–Ascoli](ARZELA_ASCOLI_AND_INDEFINITE_INTEGRAL_COMPACTNESS_TEXTBOOK_EN.md#the-arzelàascoli-equivalence)

For $\ell\ge k$, the $I_\ell$ terms converge on $K_k$ to $g_\ell|_{K_k}$ by restriction, and also to $g_k$ since the indices belong to $I_k$ and tend to infinity. Uniqueness of pointwise limits gives $g_\ell|_{K_k}=g_k$. Define $f(z)=g_k(z)$ using any layer containing $z$.

Choose successively $n_j\in I_j$ with $n_j>n_{j-1}$, starting with $n_0=0$. Given compact $K\subset U$ and $\varepsilon>0$, choose $k$ with $K\subseteq K_k$. Uniform convergence along $I_k$ gives an integer $A$ such that $\|f_n-g_k\|_{K_k}<\varepsilon$ whenever $n\in I_k$ and $n\ge A$. For every $j\ge\max(k,A)$,
$$
n_j\in I_j\subseteq I_k,\qquad n_j\ge j\ge A.
$$
The entire tail of the diagonal subsequence therefore lies in the good tail on $K_k$. Restriction gives $\|f_{n_j}-f\|_K<\varepsilon$.

The local uniform limit theorem gives $f\in\mathcal H(U)$, and its derivative convergence theorem gives local uniform convergence of $f_{n_j}'$ to $f'$. Every derivative of a holomorphic function is holomorphic on the same open set. Induction applies the same theorem to the $(m-1)$st derivatives with the original indices $n_j$. For a quantitative cutoff, given a nonempty compact $K$, choose $\delta>0$ as in the second lemma. The higher Cauchy formula applied to $f_{n_j}-f$ gives

To pass from this subsequence to the whole sequence, the [Vitali companion](HOLOMORPHIC_VITALI_CONVERGENCE_TEXTBOOK_EN.md) uses pointwise convergence on a set with an interior accumulation point.
$$
\|f_{n_j}^{(m)}-f^{(m)}\|_K
\le m!\,\delta^{-m}\|f_{n_j}-f\|_{K_{2\delta}}.
$$
For fixed $m,K,\varepsilon$, use the order-zero cutoff on $K_{2\delta}$ with tolerance $\varepsilon\delta^m/m!$. Finitely many derivative orders can share the maximum of the corresponding cutoffs. $\square$ [Chapter 4, holomorphic limits](04-auxiliary-prime-pairs-and-host-fields.md#p13-derivative-limit) · [Cauchy formula and derivative convergence](../sources/SOURCES.md#ch04-scalar-montel-sources)

## Hurwitz’s zero-free limit theorem

**Corollary. [Paper]** Let $U$ be a nonempty connected open set. If $h_j\in\mathcal H(U)$ are zero-free on $U$ and converge locally uniformly there to $h$, then $h$ is either identically zero or zero-free on $U$. This applies to any Montel limit of zero-free functions. [Classical references](../sources/SOURCES.md#ch04-scalar-montel-sources)

*Proof. [Expository]* The local uniform limit theorem gives holomorphy. Suppose $h$ is not identically zero and $h(z_0)=0$. Connectedness and analytic uniqueness make $z_0$ an isolated zero of positive finite order. Choose a closed disk about $z_0$ inside $U$ with $z_0$ its only zero and with boundary $C$. Then $\eta=\min_C|h|>0$. Local uniform convergence gives $\sup_C|h_j-h|<\eta$ for all sufficiently large $j$. The disk Rouché theorem gives $h_j$ the same positive zero count as $h$, with multiplicities. This contradicts zero-freeness. $\square$ [Analytic uniqueness](04-auxiliary-prime-pairs-and-host-fields.md#p13-analytic-identity) · [Strict disk Rouché comparison](04-rouche-boundary-perturbation.md#rouchés-theorem)

## Remarks on the hypotheses

- **The common bound supplies compactness.** The holomorphic sequence $h_n(z)=nz$ on $\mathbb D$ is bounded at zero, but on $|z|\le\rho$ its supremum is $n\rho$ for every $\rho>0$. At any fixed nonzero point its modulus tends to infinity along every strictly increasing subsequence.
- **Holomorphy supplies oscillation control and the limit class.** The continuous functions $h_n(z)=\min(n|z|,1)$ on $\mathbb D$ have common bound $1$. Every subsequence has a pointwise limit discontinuous at zero, ruling out uniform convergence on any closed disk of positive radius about zero. The constant sequence $h_n(z)=\overline z$ converges locally uniformly with a nonholomorphic limit.
- **Connectedness enters at Hurwitz.** On two disjoint open disks take $h_j=1/j$ on the first and $h_j=1$ on the second. The limit is zero on one component and one on the other. The identically zero alternative on a connected open set occurs for the constant functions $1/j$. Montel itself applies to the disconnected open set.

The [Riemann mapping companion](RIEMANN_MAPPING_AND_NORMALIZED_UNIQUENESS_TEXTBOOK_EN.md) uses a Montel subsequence and Hurwitz’s dichotomy to obtain a univalent extremizer. A square root of a shifted map then forces its image to fill the disk.

## The actual analytic limit in Chapter 4

**[Lean, read]** The two A2 Abel constructions start from a fixed coefficient sequence $c_n$. Write $A_c(n)=\sum_{k=1}^n c_k$ and $d_n(s)=A_c(n)(n^{-s}-(n+1)^{-s})$ for $n\ge1$, with $d_0=0$. The candidate is already specified as $G(s)=\sum_{n\ge0}d_n(s)$. With $|A_c(n)|\le B$ and $\Re s_0>0$, both `G_differentiableOn` proofs use the summable bound $B(|s_0|+1)n^{-1-\Re s_0/2}$ for $n\ge1$ on their respective neighborhoods of $s_0$. The alternating proof intersects $\{\Re s>\Re s_0/2\}$ with $B(s_0,1)$. The character proof intersects it with $B(0,|s_0|+1)$. Mathlib’s `Complex.differentiableOn_tsum_of_summable_norm` passes from the uniform convergence of finite-subset sums to holomorphy of this very $G$. The majorant gives that convergence directly.

In the alternating branch $c_n=(-1)^{n-1}$ for $n\ge1$. Its `LFunction_eq_G` identifies $G$ with the periodic $L$-function of the weight on $\mathbb Z/2\mathbb Z$ taking values $-1,1$ at $0,1$. The character branch uses $c_n=\chi(n\bmod q)$ and identifies its own $G$ with $L(s,\chi)$ for nonprincipal $\chi$. Each identification uses agreement near $s=2$ followed by analytic uniqueness on $\Re s>0$. The alternating equality is used by the eta tail estimate. The character equality is used by the partial-sum estimate and the near-one bound. Montel and Hurwitz are classical companions to these analytic-limit and contour tools. The named A2 calls use the summable-majorant and identity-theorem route. [Declaration map and reading scope](../sources/SOURCES.md#ch04-scalar-montel-sources)
