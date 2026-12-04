# Cesàro averages of a unitary operator and projection onto fixed vectors

**Motivation.** Fix one element $g$ in a unitary representation $\pi$ and write $U=\pi(g)$. A vector fixed by $U$ is unchanged by every power of $U$, so averaging the first $N$ iterates preserves that vector. A difference $y-Uy$ behaves differently. Almost every term cancels against its neighbor, leaving just the two ends of the orbit segment. The Hilbert projection theorem tells us what these two types of vectors account for. The [Chapter 7 operator-topology entry](07-uniform-boundedness-and-strongly-continuous-representations.md#definitions) supplies the strong operator topology used here.

The [finite Markov chain companion](07-finite-markov-chains.md) computes the Cesàro projector of a stochastic matrix entry by entry. A stationary inner product on a closed irreducible class gives a concrete Hilbert contraction, including a nonreversible example.

## Examples to compute by hand

**A cycle of length $m$.** On $\mathbb C^m$ let $Ue_j=e_{j+1\bmod m}$ for $0\le j<m$, where $e_j$ are the standard orthonormal vectors. The fixed vectors have all coordinates equal. The projection of $x$ is $Px=\bar x\mathbf 1$ with $\bar x=m^{-1}\sum_{k=0}^{m-1}x_k$, since the coordinate sum of $x-Px$ is zero. Each complete period of the orbit visits every coordinate once in each position, so $\sum_{j=0}^{m-1}U^j=mP$. Write $N=qm+r$ with $0\le r<m$. The exact remainder, with an empty sum for $r=0$, is
$$
A_N-P=\frac1N\left(\sum_{j=0}^{r-1}U^j-rP\right)
      =\frac1N\sum_{j=0}^{r-1}U^j(I-P).
$$
For the input $e_0$, the numerator is $1-r/m$ in each of the first $r$ coordinates and $-r/m$ in each remaining coordinate. Hence
$$
\|(A_N-P)e_0\|=\frac{\sqrt{r(1-r/m)}}{N}.
$$
For example, with $m=3$ and $N=8$ the average of $e_0$ is $(3,3,2)/8$. Its error vector is $(1,1,-2)/24$, with norm $\sqrt{6}/24$. The formula gives $\|A_N-P\|\le r/N\le(m-1)/N$ for **all** inputs in the unit ball, since $I-P$ is an orthogonal projection. For multiples of $m$ the error is zero.

**The bilateral shift.** On $H=\ell^2(\mathbb Z)$ let $(Ux)(k)=x(k-1)$, so $U\delta_k=\delta_{k+1}$ for the unit coordinate vectors $\delta_k$. Reindexing preserves the square sum and the inverse shifts in the other direction. A fixed vector must have constant coordinates. A constant square-summable sequence is zero, so $P=0$. Directly,
$$
A_N\delta_0=\frac1N\sum_{j=0}^{N-1}\delta_j,
\qquad \|A_N\delta_0-P\delta_0\|=\frac1{\sqrt N}.
$$
To test operator norm for a **fixed** $N$, choose an integer $L\ge N$ and the unit vector $b_L=L^{-1/2}\sum_{k=0}^{L-1}\delta_k$. At each of the $L-N+1$ coordinates $N-1\le k\le L-1$, every $U^j b_L$ for $0\le j<N$ has coordinate $L^{-1/2}$. Hence
$$
\|A_N b_L\|^2\ge\frac{L-N+1}{L}.
$$
The orbit vectors have norm one, so the triangle inequality gives $\|A_N b_L\|\le 1$ and, by the same argument for any input, $\|A_N\|\le1$. Given $0<\epsilon<1$, choose $L\ge N$ with $(N-1)/L<\epsilon$. Then $\|A_N b_L\|\ge\sqrt{1-(N-1)/L}>1-\epsilon$. Thus $\|A_N-P\|=\|A_N\|=1$ for every $N\ge1$. The averages of each given input still converge in norm to zero by the theorem below.

## Definitions

Let $H$ be a complex Hilbert space and let $U:H\to H$ be one unitary operator, meaning a surjective complex-linear isometry. Its adjoint $U^\dagger$ is $U^{-1}$. Write $I$ for the identity and put
$$
F=\operatorname{Fix}(U)=\ker(I-U),\qquad D=\operatorname{range}(I-U),\qquad
A_N=\frac1N\sum_{j=0}^{N-1}U^j\quad(N\ge1),\qquad U^0=I.
$$
The symbol $\overline D$ denotes norm closure. The kernel $F$ is closed because $I-U$ is continuous. Write $P$ for the ambient orthogonal projection onto $F$, so $Px\in F$ and $x-Px\in F^\perp$. We use the convention that the inner product is linear in its second argument.

Strong operator convergence $A_N\to P$ means that for each $x\in H$ and each $\epsilon>0$ there is a threshold $N_0(x,\epsilon)$ with $\|A_Nx-Px\|<\epsilon$ whenever $N\ge N_0(x,\epsilon)$. Operator norm convergence asks for
$$
\|A_N-P\|=\sup_{\|x\|\le1}\|(A_N-P)x\|\longrightarrow0.
$$
Here the threshold must work for every $x$ in the unit ball. Strong convergence tests the norm in $H$ after evaluating the operator at a vector.

## Lemmas

**Lemma 1 (orthogonal decomposition).** For the same $U$,
$$
D^\perp=\operatorname{Fix}(U),\qquad
\overline D=\operatorname{Fix}(U)^\perp,\qquad
H=\operatorname{Fix}(U)\oplus\overline{\operatorname{range}(I-U)}.
$$

**Proof.** A vector $z$ belongs to $D^\perp$ precisely when $\langle (I-U)y,z\rangle=0$ for all $y\in H$. The left side is $\langle y,(I-U^{-1})z\rangle$. It vanishes for all $y$ exactly when $(I-U^{-1})z=0$, by taking $y=(I-U^{-1})z$. Multiplication by $U$ makes this equivalent to $Uz=z$. The double orthogonal complement of the linear subspace $D$ is $\overline D$. The closed-subspace projection theorem applied to $F$ now gives the stated orthogonal direct sum and its unique $F$-coordinate $P$. [Chapter 1, double orthogonal complement](01-statement-and-fidelity.md#1228-hilbert-expansion-and-the-norm-behind-poisson-summation) · [Chapter 2, the closed-subspace projection](02-functional-equations-and-primitive-characters.md#23277-orthogonal-projection-and-conditional-expectation-in-l2)

**Lemma 2 (two endpoints).** If $z=(I-U)y$, then $Pz=0$ and
$$
A_Nz=\frac{y-U^Ny}{N},\qquad \|(A_N-P)z\|\le\frac{2\|y\|}{N}.
$$
Moreover $A_N f=f$ for $f\in F$, and $\|A_N\|\le1$.

**Proof.** Lemma 1 gives $z\in F^\perp$. Each summand $U^jz$ is $U^jy-U^{j+1}y$, so the positive term at index $j$ cancels the negative term at index $j-1$ for $1\le j<N$. The first positive and the last negative terms remain. Since $\|U^Ny\|=\|y\|$, their difference has norm at most $2\|y\|$. If $f\in F$, all $N$ summands for $f$ equal $f$. Finally $\|A_Nx\|\le N^{-1}\sum_{j=0}^{N-1}\|U^jx\|=\|x\|$ for each $x$.

## Proof of the mean ergodic theorem

**Theorem (von Neumann). [Paper]** For every $x\in H$, $A_Nx\to Px$ in the Hilbert norm as $N\to\infty$. Here $P$ is the orthogonal projection onto the fixed space of the very operator defining $A_N$. [von Neumann, 1932, §3, pp. 72–74, continuous-time original](https://doi.org/10.1073/pnas.18.1.70) · [Tao, Lecture 8, Theorem 2 and Riesz's proof](https://terrytao.wordpress.com/2008/01/30/254a-lecture-8-the-mean-ergodic-theorem/)

**Proof.** Fix $x$ and $\epsilon>0$. By Lemma 1, $w=x-Px\in\overline D$. Choose one $y\in H$ with $\|w-(I-U)y\|<\epsilon/2$. For every $N\ge1$, using both parts of Lemma 2 gives
$$
\begin{aligned}
\|A_N x-Px\| &= \|A_N w\|\\
&\le \|A_N(w-(I-U)y)\|+\|A_N(I-U)y\|\\
&\le \|w-(I-U)y\|+2\|y\|/N.
\end{aligned}
$$
For all $N>4\|y\|/\epsilon$ with $N\ge1$, the right side is less than $\epsilon$. The same approximation $y$ works for the entire tail. The choice depends on $x$ and $\epsilon$, which is where the order of quantifiers enters. The proof works over real Hilbert spaces with orthogonal $U$ as well.

## Notes on hypotheses and rates

- **Why the closure appears.** For the bilateral shift, $\delta_0$ does not belong to $D$. If $(I-U)y=\delta_0$, then $y_k-y_{k-1}=0$ for $k\ne0$. Square summability forces the constants on the negative and nonnegative half-lines to be zero, contradicting the jump at $k=0$. Lemma 1 gives $\overline D=H$. The rate $2\|y\|/N$ uses an actual difference preimage; this example has a vector outside $D$ with error $N^{-1/2}$.
- **When a uniform bound follows.** If $D$ is closed, $(I-U)|_{F^\perp}$ is a bounded bijection from $F^\perp$ onto itself: it is injective there and its range is $D$ since $I-U$ kills $F$. Let $B$ be its bounded inverse by the existing Banach inverse theorem. Take $y=B(x-Px)$ in Lemma 2. Then $\|A_N-P\|\le2\|B\|/N$. With only the theorem's hypotheses, the shift shows that even a bound tending to zero on the unit ball can fail. [Bounded inverse theorem](09-banach-open-mapping-and-closed-graph.md#the-continuous-inverse-and-the-closed-graph)
- **The norm hypothesis.** Surjectivity is dispensable for the limit: the pinned Mathlib theorem handles all linear $T$ with $\|T\|\le1$. To see why the orthogonal-complement computation still works, if $z\perp\operatorname{range}(I-T)$ then $\langle Tz,z\rangle=\|z\|^2$. Expanding $\|Tz-z\|^2$ and using $\|Tz\|\le\|z\|$ gives $Tz=z$. Conversely, if $Tz=z$ then $\langle z,T^\dagger z\rangle=\|z\|^2$ and $\|T^\dagger z\|\le\|z\|$. The same expansion gives $T^\dagger z=z$, hence $z\perp\operatorname{range}(I-T)$. The remaining bounds use $\|T^j\|\le1$. An arbitrary bounded operator can fail, as $T=2I$ on a nonzero space gives $A_N=(2^N-1)I/N$ and fixed space zero.
- **Completeness.** In $\mathbb C\oplus\ell^2(\mathbb Z)$ use $1\oplus U$, where $U$ is the bilateral shift. Restrict it to the inner-product subspace of pairs $(\sum_k a_k,a)$ with $a$ finitely supported. The restriction is a surjective linear isometry of this subspace because shifting keeps the finite sum. The averages of $(1,\delta_0)$ tend in the ambient norm to $(1,0)$ by the bilateral-shift calculation. That pair does not satisfy the defining equation of the subspace, so the averages have no norm limit in the subspace.
- **A rotation and its angle.** Regard $\mathbb R^2$ as $\mathbb C$, and let $U$ be multiplication by $\lambda=e^{i\theta}$. For $\lambda\ne1$ the fixed space is zero and $A_N$ is multiplication by $(1-\lambda^N)/(N(1-\lambda))$. Its exact operator norm is $|\sin(N\theta/2)|/(N|\sin(\theta/2)|)$. For $\lambda=1$, $A_N=P=I$. At any fixed nontrivial angle the norm tends to zero, but for each fixed $N$ the norm tends to one as nonzero angles tend to zero.

On a probability space, the [pointwise ergodic companion](07-birkhoff-pointwise-ergodic.md) uses the Hilbert contraction theorem to obtain a dense class and the maximal ergodic inequality to control the full sequence along almost every orbit.

## Reading the representation and averaging in Chapter 7

**The topology on the operators.** The archive's `GroundTheory.Automorphic.UnitaryRep` has a monoid homomorphism into unitary bounded operators and continuity of each orbit $g\mapsto\pi(g)x$. For a chosen $g$, `norm_map_le` bounds $\pi(g)$ directly and `adjoint_map` identifies its adjoint with $\pi(g^{-1})$. The fixed space above is the space fixed by the cyclic subgroup generated by this $g$, since $Ux=x$ implies $U^{-1}x=x$ as well. No continuity of the parameter or averaging over the whole representation group is needed for this calculation with one operator. For the actual archimedean Schwartz action and its moving-vector limit, use the [P17 reading entry](07-chains-of-theta-lifts.md#732-formal-p17-and-p7-structures-weiltensormodels-unitarygroupthirdplacehypotheses-hypsalt-topg) and the [operator-topology supplement](07-uniform-boundedness-and-strongly-continuous-representations.md#the-pinned-proof-and-the-representation-consumers).

**The original cell calculation. [Lean, read]** The [open-orbit-map](07-sigma-compact-orbit-open-mapping.md) and [local Baire](07-local-compactness-baire.md) sections use the action $(p,q)\cdot y=pyq^{-1}$ on the original double coset. Openness in that relative topology supplies small factors and then a compact right-factor lift for the support calculation. The resulting support bounds enter the choice of common finite levels for the [cell averages](07-chains-of-theta-lifts.md#74328-why-compact-subgroup-averaging-needs-no-topology-on-the-representation-space). On the same coefficient module and compact open subgroup $B$, the resulting fixed vector $u$ represents the same coinvariant class as the input $v$. The original `fixedProj_eq_iff` identifies $u$ with the algebraic projection of $v$, then `fixedProj_apply_of_mem_coinvariantsKer` kills it. That projector comes from the [finite quotient construction](07-chains-of-theta-lifts.md#74329-why-fixed-vectors-complement-the-coinvariant-relations). Here the Hilbert theorem is classical companion reading. The original coefficient calculation uses finite sums and an algebraic relation span. P17's [opposite vacuum orbit statement](07-chains-of-theta-lifts.md#fixed-vectors-opposite-vacuum-orbit) also uses an algebraic span for the same local pair. These applications retain their existing theta and local matching inputs.

**Pinned formal correspondence. [Lean, read]** In Mathlib, `ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection` takes one contraction `f` and an input `x`. With the observable equal to the identity, its `birkhoffAverage` is $A_Nx$ for positive $N$, and its limit is taken in the ambient Hilbert space. Lean coerces the value of the subtype-valued projection onto `f.eqLocus 1` into that space, giving the ambient projection written above. The printed proof spells out the unitary specialization, the endpoint estimate and the two different convergence tests. Mathlib uses its general closure lemma for averages and the sign $f-I$ for the range. The ranges of $f-I$ and $I-f$ are equal by negating the preimage. The formal theorem supplies the strong limit; the examples and rate discussion are author calculations [Expository]. The fixed source and direct premises are in the [declaration map](../sources/SOURCES.md#ch07-unitary-cesaro-sources). Kernel replay, compiled reachability from `Main`, independent mathematical review of this text and peer review are separate checks [Open].
