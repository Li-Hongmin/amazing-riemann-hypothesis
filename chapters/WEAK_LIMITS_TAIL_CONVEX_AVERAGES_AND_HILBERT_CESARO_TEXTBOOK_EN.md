# Weak limits, tail convex combinations, and Hilbert-space Cesàro averages

<a id="weak-limits-tail-convex-averages"></a>

*Chapter 2, §2.3.2.14 · Classical companion to [Riesz–Fischer completeness](02-functional-equations-and-primitive-characters.md#lp-riesz-fischer-completeness).*

## Motivation

In Riesz’s 1910 proof on a bounded interval, a weakly convergent subsequence gives a candidate for the norm limit of an $L^p$-Cauchy sequence. The two-index Cauchy bound and weak lower semicontinuity give the norm conclusion. If all we have is a weak limit, the terms can stay a fixed distance from it. We can still use terms from arbitrarily far out in the sequence to make a single vector close in norm. In a Hilbert space, one subsequence suffices and its successive initial averages use equal weights. [Riesz, 1910, §7, pp. 466–468](https://doi.org/10.1007/BF01457637) · [The historical compactness step](ARZELA_ASCOLI_AND_INDEFINITE_INTEGRAL_COMPACTNESS_TEXTBOOK_EN.md)

## Two hand calculations

**Example 1 (standard vectors in $\ell^2$).** Let $e_n$ be the sequence supported at coordinate $n$ with value one there. We take inner products linear in the second slot. For any $h\in\ell^2$, $\langle h,e_n\rangle=\overline{h_n}\to0$. The Hilbert-space dual representation below therefore gives $e_n\rightharpoonup0$, while $\|e_n\|=1$. For distinct indices $n_1,\ldots,n_N$ and real weights $a_j\ge0$ with $\sum_j a_j=1$,
$$
\left\|\sum_{j=1}^N a_j e_{n_j}\right\|^2=\sum_{j=1}^N a_j^2,\qquad
1=\left(\sum_{j=1}^N a_j\right)^2\le N\sum_{j=1}^N a_j^2.
$$
Equal weights attain the minimum norm $1/\sqrt N$. Thus $m^2$ consecutive terms starting at $m$, with weights $1/m^2$, meet the error tolerance $1/m$ exactly. A combination supported on fewer than $m^2$ terms cannot meet that tolerance.

**Example 2 (oscillating functions).** Use complex $L^2([0,1],dt)$ and let $f_n(t)=e^{2\pi i nt}$ for $n\ge1$. Direct integration gives
$$
\langle f_j,f_k\rangle=\int_0^1 e^{2\pi i(k-j)t}\,dt
=\begin{cases}1,&j=k,\\0,&j\ne k.\end{cases}
$$
For each $g\in L^2$, subtracting $\sum_{n=1}^N\langle f_n,g\rangle f_n$ from $g$ and expanding the squared norm gives $\sum_{n=1}^N|\langle f_n,g\rangle|^2\le\|g\|_2^2$. So each $\langle g,f_n\rangle$ tends to zero, which gives weak convergence to zero. Each $\|f_n\|_2=1$, and $\|f_j-f_k\|_2=\sqrt{2}$ for $j\ne k$. From the same integral, the average of $N$ terms beginning at $m$ has squared norm $1/N$. For the displayed representatives and $0<t<1$, consecutive values differ by the constant modulus $|e^{2\pi i t}-1|>0$, so the original functions also fail to converge pointwise there. In the real space one can instead use $\sqrt{2}\cos(2\pi nt)$ for the weak and norm calculations, since the cosine product formula gives the same orthonormality.

## Definitions

Let $X$ be a normed space over $\mathbb K=\mathbb R$ or $\mathbb C$. Write $X^*$ for its continuous $\mathbb K$-linear dual. The weak topology $\sigma(X,X^*)$ is the coarsest topology making every $f\in X^*$ continuous. A basic neighborhood of $x$ specifies finitely many inequalities $|f_j(z-x)|<\varepsilon_j$, with $\varepsilon_j>0$. Consequently $x_n\rightharpoonup x$ if and only if $f(x_n)\to f(x)$ for every $f\in X^*$. For the reverse implication, take the maximum of the finitely many eventual indices for the tests in a given neighborhood. Norm convergence implies weak convergence by continuity of every test.

Convexity uses real coefficients in either scalar field. For $S\subset X$, its convex hull consists of the sums $\sum_{j=1}^r a_j z_j$ with $r\ge1$, $z_j\in S$, $a_j\in\mathbb R$, $a_j\ge0$, and $\sum_j a_j=1$. We write $\overline{S}^{\,w}$ for topological weak closure, and $\overline{S}^{\,\|\cdot\|}$ for norm closure.

Mathlib implements the weak topology on a type synonym, using the product topology induced by $x\mapsto(f(x))_{f\in X^*}$. The map from the original space is the linear identity with this weaker target topology. In the general bilinear construction, the theorem for convergence under all evaluations is expressed using injectivity of the pairing. The continuous dual separates points of a normed space by [Hahn–Banach](12-real-complex-hahn-banach.md). [WeakBilin.lean:93–117](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Algebra/Module/Spaces/WeakBilin.lean#L93-L117) · [WeakDual.lean:199–204, 250–262](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Algebra/Module/Spaces/WeakDual.lean#L199-L262)

## From convex separation to a norm approximation

**Separation lemma. [Lean, read]** Let $D$ be a norm-closed convex set and $x\notin D$. There exist $f\in X^*$ and $u\in\mathbb R$ satisfying $\operatorname{Re}f(d)<u<\operatorname{Re}f(x)$ for every $d\in D$, where $\operatorname{Re}$ is the identity over $\mathbb R$.

*Proof.* For $D=\varnothing$ take $f=0$, $u=-1$. Otherwise let $\delta=\inf_{d\in D}\|x-d\|>0$. Work in the underlying real normed space. The sets $D+B(0,\delta/3)$ and $B(x,\delta/3)$ are disjoint open convex sets, since a point in both would give some $d\in D$ with $\|x-d\|<2\delta/3$. Real open-set Hahn–Banach separation gives a continuous real-linear $g$ and a threshold $u$ with $g(a)<u<g(b)$ on the respective open sets. In particular $g(d)<u<g(x)$. Over $\mathbb C$ use the [complex recovery](12-real-complex-hahn-banach.md) $f(z)=g(z)-i g(iz)$, which is continuous and complex-linear with $\operatorname{Re}f=g$. Over $\mathbb R$ take $f=g$.

The pinned general locally convex proof thickens the closed convex set and the singleton using disjoint open convex neighborhoods. It separates these neighborhoods by the gauge-based open-set theorem and takes a midpoint between the maximum on the compact side and the separating level to obtain a strict gap. It reverses the order by negating the functional and then applies real-to-complex recovery. [Separation.lean:55–85, 95–123, 136–149, 198–236, 339–365](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/LocallyConvex/Separation.lean#L194-L236)

**Theorem (closure of a convex set). [Lean, read]** For every convex $C\subset X$,
$$
\overline C^{\,w}=\overline C^{\,\|\cdot\|}.
$$

*Proof.* The identity from the norm topology to the weak topology is continuous, so $\overline C^{\,\|\cdot\|}\subseteq\overline C^{\,w}$. The norm closure $D$ of $C$ is convex, since for fixed $t\in[0,1]$ the map $(a,b)\mapsto ta+(1-t)b$ is norm-continuous. If $x\notin D$, apply the separation lemma. The single weakly open half-space $\{z:\operatorname{Re} f(z)>u\}$ contains $x$ and is disjoint from $D$, hence from $C$. Thus $x\notin\overline C^{\,w}$.

In Mathlib, `Convex.toWeakSpace_closure` takes the image of the original closure under `toWeakSpace`. Its reverse inclusion places the weak closure of the image inside the closed half-space $\operatorname{Re} f\le u$. Evaluation stays continuous by construction of the weak topology. The corollary `toWeakSpace_closedConvexHull_eq` applies the same result to the convex hull and uses linearity to transport the hull. [WeakSpace.lean:33–67](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/LocallyConvex/WeakSpace.lean#L33-L67)

**Theorem (Mazur’s lemma, in tail form). [Paper]** If $x_n\rightharpoonup x$ in $X$, then for each integer $m\ge1$ we can choose a nonempty finite set $F_m\subseteq\{m,m+1,\ldots\}$ and coefficients $a_{m,n}\in[0,\infty)\subset\mathbb R$ such that
$$
\sum_{n\in F_m}a_{m,n}=1,\qquad
y_m=\sum_{n\in F_m}a_{m,n}x_n,\qquad
\|y_m-x\|\le \frac1m .
$$

*Proof.* Fix $m$. Every weak neighborhood of $x$ meets $\{x_n:n\ge m\}$, because the weak convergence holds on this tail. Hence $x$ is in the weak closure of $C_m=\operatorname{conv}\{x_n:n\ge m\}$. By the closure theorem, the norm ball $B(x,1/m)$ meets $C_m$. Choose a point $y_m$ in that intersection and one finite convex representation for it. For each distinct vector in the representation select an index at least $m$ where it occurs, combine repeated indices by adding their weights, and discard any zero weights. This gives the stated $F_m$ and $a_{m,n}$ and even gives strict error $<1/m$. Select these witnesses for $m=1,2,\ldots$ to obtain one sequence. If disjoint supports are useful, at step $m>1$ start the tail at $\max(m,1+\max F_{m-1})$ and use the same radius $1/m$.

The selected $y_m$ is a single vector for the entire tail approximation at tolerance $1/m$. In particular each test satisfies $|f(y_m)-f(x)|\le\|f\|/m$ with the same weights for all $f$. Mazur’s original §2 states weak sequential closedness in Satz 3 and gives finite convex norm approximation in item 11. The argument here spells out the topological closure and the selection on each specified tail. [Mazur, 1933, pp. 80–81](https://doi.org/10.4064/sm-4-1-70-84)

## One Hilbert subsequence and its equal-weight averages

**Inner-product tests and boundedness.** For an inner-product space the fixed-left-slot map $v\mapsto\langle h,v\rangle$ is continuous and linear by Cauchy–Schwarz. For Hilbert spaces the Fréchet–Riesz representation says these are all the continuous linear functionals, so inner-product tests characterize weak convergence. One way to see the representation is to take a nonzero vector $z$ perpendicular to the closed kernel of a nonzero functional $\ell$. The vector $\ell(z)v-\ell(v)z$ lies in the kernel, which gives $\ell(z)\langle z,v\rangle=\ell(v)\|z\|^2$. Hence $h=\overline{\ell(z)}z/\|z\|^2$ represents $\ell$. For $\ell=0$ use $h=0$. This is the construction in `InnerProductSpace.toDual`. [LinearMap.lean:164–176, 225–237](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/LinearMap.lean#L164-L237) · [Dual.lean:129–174](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/Dual.lean#L129-L174)

Write $z_n=x_n-x$. If $x_n\rightharpoonup x$, then for every $h\in H$ the scalar sequence of values $\langle z_n,h\rangle=\overline{\langle h,z_n\rangle}$ tends to zero. Apply [uniform boundedness](07-uniform-boundedness-and-strongly-continuous-representations.md) on $H$ to the linear functionals $h\mapsto\langle z_n,h\rangle$. Their operator norms equal $\|z_n\|$, by Cauchy–Schwarz and evaluation at $z_n/\|z_n\|$ when $z_n\ne0$. Thus $M=\sup_n\|z_n\|<\infty$.

**Theorem (Hilbert-space Banach–Saks subsequence).** Given $x_n\rightharpoonup x$ in a real or complex Hilbert space, there are indices $n_1<n_2<\cdots$ such that the Cesàro averages $A_N=N^{-1}\sum_{j=1}^N x_{n_j}$ satisfy
$$
\|A_N-x\|^2\le
\frac{M^2}{N}+\frac{2}{N^2}\left(1-\frac{N+1}{2^N}\right)
\le \frac{M^2}{N}+\frac{2}{N^2}
\qquad (N\ge1).
$$

*Proof.* Choose $n_1=1$. At step $j\ge2$ the vectors $z_{n_i}$ for $1\le i<j$ are fixed. For each $i<j$, weak convergence gives a finite threshold $b_i$ such that $|\langle z_{n_i},z_n\rangle|\le2^{-j}$ for all $n\ge b_i$. Choose $n_j=\max(n_{j-1}+1,b_1,\ldots,b_{j-1})$. This controls every pair at its later index, with a strictly increasing sequence of choices. Expanding the square and pairing each mixed term with its conjugate gives
$$
\begin{aligned}
N^2\|A_N-x\|^2
&=\sum_{j=1}^N \|z_{n_j}\|^2
  +2\operatorname{Re}\sum_{j=2}^N\sum_{i=1}^{j-1}\langle z_{n_i},z_{n_j}\rangle\\
&\le NM^2+2\sum_{j=2}^N (j-1)2^{-j}.
\end{aligned}
$$
The finite geometric sum is $1-(N+1)2^{-N}$, including the empty sum for $N=1$. Division by $N^2$ gives the estimate and $A_N\to x$ in norm. The classical comparison is Banach and Saks’s Theorem I for norm-bounded sequences in $L^p$, $p>1$, which gives a norm-convergent sequence of subsequence averages. The weak-limit formulation and the explicit estimate above use the Hilbert inner product. [Banach and Saks, 1930, p. 52](https://doi.org/10.4064/sm-2-1-51-57)

## Remarks on hypotheses and the Chapter 2 reading path

**Convexity is essential.** For $S=\{e_n:n\ge1\}$, any two distinct points have norm distance $\sqrt2$, so every norm-convergent sequence from $S$ is eventually constant and $\overline S^{\,\|\cdot\|}=S$. In the weak topology $S\cup\{0\}$ is compact. In any weak open cover, the set containing zero contains all but finitely many $e_n$. The weak topology is Hausdorff since continuous linear functionals separate points. Thus $S\cup\{0\}$ is weakly closed and $\overline S^{\,w}=S\cup\{0\}$. By contrast, norm closure after taking the convex hull contains zero, by Example 1.

**The subsequence matters.** In $\ell^2$ repeat $e_j$ in a block of length $2^{j-1}$ for each $j\ge1$. The resulting sequence is weakly null. At the end of block $j$ the average has $j$-th coefficient $2^{j-1}/(2^j-1)>1/2$, so the full sequence of averages fails to tend to zero in norm. Choosing one vector from each block recovers Example 1.

**The equal-weight conclusion can fail in a Banach space.** For a compact-space example let $K$ consist of the zero sequence and the binary sequences in $\{0,1\}^{\mathbb N_{\ge1}}$ with nonempty finite support $F$ satisfying $|F|\le\min F$. This is a closed subset of the compact product. For a sequence outside $K$, specifying the first $r=\min F$ coordinates and $r+1$ coordinates with value one gives a product neighborhood disjoint from $K$, also when $F$ is infinite. The coordinate functions $u_n(t)=t_n$ in real $C(K)$ are bounded by one and tend pointwise to zero. The Riesz–Markov representation for $C(K)^*$ and dominated convergence with the total variation measure give $u_n\rightharpoonup0$. For any strictly increasing $(n_j)$ and any $N\ge1$, the support $\{n_{\lfloor N/2\rfloor+1},\ldots,n_N\}$ has size $\lceil N/2\rceil\le n_{\lfloor N/2\rfloor+1}$ and so defines a point of $K$. Evaluation there gives $\|N^{-1}\sum_{j=1}^N u_{n_j}\|_\infty\ge\lceil N/2\rceil/N\ge1/2$. Mazur’s conclusion still holds in $C(K)$. Its coefficients can vary with the requested error and tail.

**Completeness and the convergence tests.** The closure and tail arguments need no completeness or separability of $X$. In the Hilbert calculation completeness supplies uniform boundedness on $H$ and the dual representation. For a weakly convergent sequence in an incomplete inner-product space, one can pass to its Hilbert completion. Every functional on the completion restricts to a continuous functional on the original space, and the selected averages and their limit have the same norms in both spaces. If one assumes convergence only against fixed vectors of an incomplete space, boundedness must be supplied separately for the same calculation. In the finite-support subspace of $\ell^2$, $n e_n$ eventually pairs to zero against each fixed vector, but the squared norm of any $N$-term subsequence average is at least $N^{-2}\sum_{j=1}^N j^2$, which grows without bound. In a function space, pointwise convergence tests representatives at points, weak convergence tests continuous linear functionals of classes, and norm convergence controls $\|f_n-f\|_p$. For example, in $L^2(0,1)$, $n1_{(0,1/n)}$ tends pointwise to zero but its integral stays one, so it fails even the weak test given by integration, a bounded functional on this finite interval. The functions in Example 2 show weak convergence without pointwise or norm convergence. Norm convergence implies weak convergence, and the dyadic sweep in the [completeness section](02-functional-equations-and-primitive-characters.md#lp-riesz-fischer-completeness) shows why full-sequence pointwise convergence need not follow.

**What A2 actually uses. [Lean, read]** In `BridgeCSchur.Tlin_cont`, the two graph hypotheses give norm convergence in the Hilbert domain and in the $L^2$ codomain. The proof turns the second into an $L^2$ error tending to zero, then convergence in measure, then a subsequence converging almost everywhere. For each fixed group element, continuity of the inner product identifies the subsequential pointwise limit with the matrix coefficient at the original domain limit. Completeness of the codomain comes from `Lp.instCompleteSpace`. In JetHarmonics, `memLp_two_and_tendsto_of_cauchy_of_ae_tendsto` already has an a.e. candidate and an explicit two-index integral bound. It passes that bound to the candidate by an $L^2$ liminf inequality. Then `tendsto_integral_inner_of_tendsto_eLpNorm_two` sends two norm limits through the $L^2$ inner product. The original callers are `TvApproxTendstoL2Cutoff.lean:36` and `LevelZeroPairingEqIntegralInnerTopVectors.lean:30`. These are the convergence contracts of the original proof. The same completeness instance also makes the Bochner integral in the codomain of `convSpec` an integral valued in a complete $L^2$ space. The average theorems above are a classical companion to Chapter 2. [Source ledger](../sources/SOURCES.md#ch02-weak-averages-sources)

**Reading status.** Local R3 covers the pinned weak-closure, separation and inner-product bodies and the specified A2 bodies in the source ledger. [Open] A dedicated declaration for the tail-selection statement and one for the Hilbert subsequence estimate were not located at the pin. The two sequence proofs and the examples are classical exposition in the book. Kernel replay, compiled `Main` reachability and independent review are separate checks. [Source ledger](../sources/SOURCES.md#ch02-weak-averages-sources)
