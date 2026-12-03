<a id="riesz-compactness-boundary"></a>

# §6.4.15.2 Riesz's lemma and the finite-dimensional compactness boundary

## Motivation

The closed-disk proof in [§6.4.15.1](06-stepanovs-method-and-multiplicity.md#complex-polynomial-roots) uses growth to confine the search for a minimum of $|p|$ to a bounded disk. Compactness of the closed disk then gives a minimizer. Similarly, in [§19.3.6.1](19-published-layer-case-studies-ii.md#19361-quantitative-inverse-bounds-for-real-adelic-charts), compactness of the unit sphere of a finite-dimensional real parameter space gives a positive lower bound for the norm of an injective coordinate map. How far does this use of compactness extend? In a real or complex normed space, even one compact closed ball of positive radius forces finite dimension.

## Two examples [Expository]

**The standard basis in $\ell^2$.** Over $\mathbb R$ or $\mathbb C$, let $e_n$ have a $1$ in coordinate $n$ and zeros elsewhere. Then $\|e_n\|_2=1$ and, for $m\ne n$,
$$
\|e_m-e_n\|_2^2=|1|^2+|-1|^2=2.
$$
Every open ball of radius $1/2$ contains at most one basis vector by the triangle inequality. The cover of the closed unit ball by all open balls of radius $1/2$ has no finite subcover. This obstruction occurs in the complete space $\ell^2$.

**The finitely supported sequences.** In $c_{00}$, the space of finite-support real or complex sequences with the supremum norm, $\|e_n\|_\infty=1$ and $\|e_m-e_n\|_\infty=1$ for $m\ne n$. Balls of radius $1/3$ exclude a finite subcover in the same way. The $e_n$ are linearly independent, so the space is infinite-dimensional. To check incompleteness, take $s_N=\sum_{j=1}^N 2^{-j}e_j$. For $M>N$ the difference has supremum norm $2^{-(N+1)}$. Each coordinate map is continuous, so a limit in $c_{00}$ would have coordinate $2^{-j}$ for every $j\ge1$. That sequence has infinite support.

## Definitions

For a linear subspace $M$ of a normed space $E$, set
$$
d(x,M)=\inf_{y\in M}\|x-y\|.
$$
The infimum is finite because $0\in M$. A sequence is $\delta$-separated if every two distinct terms by index have distance at least $\delta>0$. A set is totally bounded if for every $\varepsilon>0$ it is covered by finitely many balls of radius $\varepsilon$. Compact sets are totally bounded, by taking a finite subcover of the cover by all such balls. A ball of radius less than $\delta/2$ contains at most one term of a $\delta$-separated sequence.

## Riesz's lemma [Lean, read]

Let $E$ be a normed space over a normed field $K$, let $M\subsetneq E$ be a closed linear subspace, and let $\alpha<1$ be real. There exists $v\notin M$ such that
$$
\alpha\|v\|\le\|v-y\|\qquad(y\in M).
$$
Over $\mathbb R$ or $\mathbb C$ there exists such a vector of norm $1$. In both assertions the proof gives a strict bound on the infimum distance relative to the chosen $\alpha$.

**Proof.** Choose $x\notin M$. The complement of $M$ is open, so some open ball about $x$ of radius $\eta>0$ misses $M$. Thus $d=d(x,M)\ge\eta>0$. Let $\beta=\max(\alpha,1/2)$, so $0<\beta<1$ and $d<d/\beta$. Choose one $y_0\in M$ with $\|x-y_0\|<d/\beta$ and put $v=x-y_0$. If $v\in M$, then $x=v+y_0\in M$, a contradiction. Translation by $y_0$ permutes $M$, so the same $v$ works for every $y\in M$:
$$
\alpha\|v\|\le\beta\|v\|<d
   \le\|x-(y_0+y)\|=\|v-y\|.
$$
In fact $d(v,M)=d$. The infimum enters only through the lower bound and the choice of the single approximate minimizer $y_0$.

For the real or complex case let $b=\|v\|>0$ and $u=b^{-1}v$, with the positive real scalar embedded in $\mathbb C$ in the complex case. Then $\|u\|=1$, $u\notin M$, and for every $y\in M$,
$$
\|u-y\|=b^{-1}\|v-by\|\ge d/b>\alpha.
$$
This is the normalization in `riesz_lemma_of_lt_one`, stated for `RCLike`. The Lean declarations record the weak inequalities. [Pinned Riesz declarations](../sources/SOURCES.md#riesz-compactness-boundary-source)

### Why the endpoint can fail [Expository]

Take $E=c_0$, the space of sequences tending to zero with the supremum norm, over either $\mathbb R$ or $\mathbb C$. Define $f(x)=\sum_{j=1}^{\infty}2^{-j}x_j$ and let $M=\ker f$. Absolute convergence gives a continuous linear functional with $\|f\|\le1$. For $u_N=\sum_{j=1}^N e_j$, one has $\|u_N\|_\infty=1$ and $f(u_N)=1-2^{-N}$. Thus $\|f\|=1$, and $M$ is closed and proper since $f(e_1)=1/2$. For each $x$ of norm $1$, choose $j$ with $|x_j|\le1/2$, using $x_j\to0$. In the triangle estimate this coordinate gives
$$
|f(x)|\le\sum_{k\ge1}2^{-k}|x_k|\le 1-2^{-j-1}<1.
$$
For any $x$, the inequality $|f(x)|\le\|x-y\|_\infty$ holds for every $y\in M$. Conversely $y_N=x-\frac{f(x)}{1-2^{-N}}u_N$ lies in $M$ and $\|x-y_N\|_\infty=|f(x)|/(1-2^{-N})$. Taking the infimum and letting $N\to\infty$ gives $d(x,M)=|f(x)|$. Consequently the distance is strictly below $1$ at every unit vector, while $d(u_N,M)\to1$. If $x\notin M$, then $|f(x)|>0$ and no $y\in M$ attains the infimum: attainment would give a unit vector $(x-y)/\|x-y\|_\infty$ where $|f|=1$. This shows exactly what can fail at $\alpha=1$, even for a closed hyperplane.

## From separation to the compact-ball criterion [Expository]

**Theorem.** For a real or complex normed space $E$, the following are equivalent.

1. $E$ has finite dimension over its scalar field.
2. Some closed ball of positive radius in $E$ is compact.
3. $E$ is locally compact.

**Proof.** Suppose $E$ has infinite dimension. Fix $0<\alpha<1$, for example $\alpha=1/2$. Start with $M_0=\{0\}$. Having chosen $u_0,\ldots,u_{n-1}$, let $M_n$ be their linear span. This span is finite-dimensional and proper. It is closed by the established finite-coordinate theorem: the induced norm on a finite span gives completeness because the scalar field is complete, and a complete subspace of a metric space is closed. Indeed any sequence in the subspace converging in the ambient space is Cauchy, so it also converges in the subspace and the two limits agree. Completeness of $E$ is unnecessary. [Finite coordinates and completeness](../sources/SOURCES.md#riesz-compactness-boundary-source)

Apply Riesz's lemma to $M_n$ to choose $u_n$ with $\|u_n\|=1$ and $d(u_n,M_n)>\alpha$. For $m<n$, $u_m\in M_n$, hence $\|u_n-u_m\|>\alpha$. For any center $a$ and radius $r>0$, the points $a+ru_n$ lie in the closed ball $\overline B(a,r)$ and have pairwise distance greater than $r\alpha$. They preclude total boundedness, hence also compactness. This proves (2) implies (1). The positive radius matters because $\overline B(a,0)=\{a\}$.

Local compactness gives a compact neighborhood $C$ of $0$. Choose $r>0$ so that $B(0,2r)\subset C$. Then $\overline B(0,r)$ is closed in $C$ and compact, giving (3) implies (2). In the other direction, the established finite-dimensional compact-ball theorem gives compact closed balls for (1), and each positive-radius closed ball is a neighborhood of its center. This uses the finite-coordinate compactness already available over the locally compact fields $\mathbb R$ and $\mathbb C$. The statements include the zero space. [Finite-dimensional compact balls](11-the-window-bound-vwin.md#114321-why-finite-extensions-are-local-fields-in-the-same-valuation-topology)

## The routes in the pinned source [Lean, read]

**Rescaling over a general normed field.** The first version of Riesz's lemma uses no unit-vector normalization. For the bounded separation variant `riesz_lemma_of_norm_lt`, assume a scalar $c$ with $q=\|c\|>1$ and a radius $R>q$. Use $\alpha=q/R$. For the resulting $v\ne0$, some integer power $a=c^n$ gives
$$
R/q\le\|av\|<R.
$$
The geometric progression $q^n\|v\|$ crosses $R$, and the last term strictly below $R$ lies in this half-open shell. Equivalently, choose $j\in\mathbb Z$ with $q^j\le\|v\|/R<q^{j+1}$ and put $n=-(j+1)$. This is the construction behind `rescale_to_shell`. For $y\in M$, $a^{-1}y\in M$, and
$$
\|av-y\|=\|a\|\|v-a^{-1}y\|
    \ge(q/R)\|av\|\ge1.
$$
Thus the theorem gives norm at most $R$ and distance at least $1$ from $M$. This statement applies to non-Archimedean fields with the displayed scalar and radius conditions. The available scalar norms can be discrete, and scaling a given vector to norm $1$ may be impossible. For example, in $\mathbb Q_p$ with vector norm $p^{1/2}|x|_p$ the nonzero norms lie in $p^{1/2+\mathbb Z}$.

**Production of separated sequences.** The pinned `exists_norm_le_le_norm_sub_of_finset` uses the span of an arbitrary finite set over a complete nontrivially normed field. It proves that the span is finite-dimensional, closed, and proper in an infinite-dimensional space, and applies the shell bound. The symmetric finite-set recursion gives the sequence in the ball of radius $R$. The next wrapper chooses some $\|c\|>1$ and takes $R=\|c\|+1$. The real and complex unit-sphere proof above uses the normalized lemma instead. [Finite-set and sequence declarations](../sources/SOURCES.md#riesz-compactness-boundary-source)

**Production of the compactness implications.** The fixed closed-ball theorem takes a normed additive group with a compatible topological module structure over a complete nontrivially normed field. The local compactness theorem works on Hausdorff topological modules over such a field and assumes weak local compactness, which supplies a compact neighborhood of zero. Both call `FiniteDimensional.of_totallyBounded_nhds_zero`. Here is its argument.

Let $U$ be a totally bounded neighborhood of zero and choose $c$ with $0<\|c\|<1$. Since multiplication by $c$ is a homeomorphism, $cU$ is a neighborhood of zero. Total boundedness gives a finite set $F$ with $U\subset F+cU$, using the finite cover by translates of a neighborhood. Put $M=\operatorname{span}_K F$. Iterating $U\subset M+cU$ gives $U\subset M+c^nU$ for every $n\ge0$, since $c^nM=M$ and $M+M=M$. A totally bounded set is bounded in the sense that its scalar multiples tend uniformly into every zero neighborhood as the scalar tends to zero. Concretely, for a zero neighborhood $W$ choose $W_0$ with $W_0+W_0\subset W$. Joint continuity of scalar multiplication at $(0,0)$ gives a scalar neighborhood $D$ and a zero neighborhood $V$ with $DV\subset W_0$. Cover $U$ by finitely many translates of $V$ and shrink $D$ so that each of their finitely many centers is also carried into $W_0$. Now $DU\subset W$. Thus for any $x\in U$, choosing $x=m_n+w_n$ with $m_n\in M$ and $w_n\in c^nU$ gives $w_n\to0$ and $m_n\to x$. The finite span $M$ is closed, so $U\subset M$. Finally $c^nx\to0$ for every $x$ in the ambient space. Some $c^nx$ belongs to $U\subset M$, and multiplication by $c^{-n}$ puts $x$ in $M$. The finite set $F$ therefore spans the whole space.

The zero-centered closed-ball declaration uses that positive radius makes the ball a neighborhood and compactness makes it totally bounded. Its arbitrary-center wrapper translates by the negative of the center. The local compactness wrapper uses the uniform structure of the additive group and the compact neighborhood itself. These production proofs require completeness of the field and apply without assuming completeness of the ambient module. [Pinned compactness declarations](../sources/SOURCES.md#riesz-compactness-boundary-source)

## Return to the polynomial and the host coordinates [Expository]

Use the growth estimate of [§6.4.15.1](06-stepanovs-method-and-multiplicity.md#complex-polynomial-roots) with threshold $|p(0)|$. Outside the chosen disk, $|p(z)|>|p(0)|$; inside, a minimizer exists because the disk is a compact ball in the one-dimensional complex space $\mathbb C$. Since the disk contains $0$, its minimizer is global. The phase argument at that same point can then use a perturbation anywhere in the plane. In an infinite-dimensional space some functions still attain minima, but the closed-ball compactness argument is unavailable. For instance, the continuous affine polynomial $x\mapsto 1-f(x)$ from the $c_0$ example has modulus strictly positive on the closed unit ball and modulus $2^{-N}$ at $u_N$. Its infimum there is zero and is unattained.

In the Chapter 6 host, the algebraic finiteness used by `gram0Def` comes from the stored degree two. The prior splitting argument supplies the complex embedding in `exists_ext` and the restriction used by `isDef_of_sig`. In the Chapter 19 chart, the original parameter space is $\mathbb R^k$ and `realParam_size_bounds` applies `LinearMap.exists_antilipschitzWith` to the coordinate map on that space. Its textbook compact-sphere proof uses those finite coordinates. For a nonzero real or complex normed space a compact unit sphere would imply a compact closed unit ball, by the continuous surjection $(t,u)\mapsto tu$ from $[0,1]\times\{u:\|u\|=1\}$. The theorem therefore locates the same finite-dimensional boundary for that proof. In the non-Archimedean finite extensions of Chapter 11, completeness and compact balls use the finite-basis theorem over the original locally compact base field. [Complex embedding and Gram consumer](06-stepanovs-method-and-multiplicity.md#complex-polynomial-roots) · [Real parameter estimate](19-published-layer-case-studies-ii.md#19361-quantitative-inverse-bounds-for-real-adelic-charts) · [Finite extensions in the same topology](11-the-window-bound-vwin.md#114321-why-finite-extensions-are-local-fields-in-the-same-valuation-topology)

**Reading scope.** [Lean, read] marks local author-level R3 readings of the cited Mathlib proofs, with interface-only entries marked [Lean] in the source ledger. [Expository] marks the book's classical proofs, calculations and links to the existing consumers. The earlier readings retain their own scope. [Open] Independent review of this section, kernel replay and Main reachability are separate verification items. This section supplies classical background. [Source ledger and classical reference](../sources/SOURCES.md#riesz-compactness-boundary-source)
