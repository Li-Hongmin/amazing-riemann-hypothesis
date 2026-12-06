# Integral frames and arithmetic degree

## Motivation

A Hermitian bundle over the integers of a number field can be locally free without admitting a global basis. To compute its arithmetic degree, we choose integral vectors that become a basis over the field. These vectors span a free submodule of finite index. The degree measures the volume of the frame at infinity and corrects for its index in the original module. The Harder–Narasimhan companion already gives the classical proof of frame independence by comparison inside the intersection of two frame spans. Here we follow the archive's choice of a specific frame in that intersection and work out the algebra that supplies the three degree evaluations in the exact-sequence companion. [Harder–Narasimhan companion, Definitions and conventions](09-harder-narasimhan-slope-filtration.md#definitions-and-conventions) · [Arithmetic degree products](09-arithmetic-degree-product-identities.md)

## Two frames in a nonprincipal ideal

[Expository] Let $K=\mathbb Q(w)$ with $w^2=-5$. The ring of integers is $R=\mathbb Z[w]$. Indeed, for an algebraic integer $x=a+bw$ with $a,b\in\mathbb Q$, the trace gives $m=2a\in\mathbb Z$. The norm gives $m^2+5(2b)^2\in4\mathbb Z$, hence $5(2b)^2\in\mathbb Z$. The denominator squared of $2b$ in lowest terms divides $5$, so $n=2b$ is integral. Reducing $m^2+5n^2$ modulo $4$ shows that $m,n$ are both even. Set $P=(2,1+w)\subset R$. The map $a+bw\mapsto a+b\bmod 2$ has kernel $P$. Indeed the generators map to zero, and $a+bw=(a-b)+b(1+w)$ belongs to $P$ when $a+b$ is even. Thus $P$ has index $2$ in $R$. It is projective of rank one because a nonzero ideal in the Dedekind domain $R$ is invertible. If $P$ had an $R$-basis $(a+bw)$, multiplication by $a+bw$ on the additive basis $(1,w)$ of $R$ would have determinant $a^2+5b^2=2$. There are no such integers $a,b$. So $P$ has no global $R$-basis. [Chapter 9, Dedekind modules](09-heights-slopes-and-near-orthogonality.md#9445-saturation-and-integral-projection-over-a-dedekind-domain)

Give each fibre of $P$ the usual metric on $\mathbb C$ through $z\otimes x\mapsto z\sigma(x)$. This identification is available because $K\otimes_R P\simeq K$ under multiplication. Take the singleton frames $s=(2)$ and $t=(1+w)$. Their spans are incomparable. In fact $1+w$ is outside $2R$, and $2/(1+w)=(1-w)/3$ is outside $R$. The additive index of $xR$ in $R$ is $a^2+5b^2$ for $x=a+bw\ne0$, by the determinant on $(1,w)$. Dividing by $[R:P]=2$ gives $[P:2R]=2$ and $[P:(1+w)R]=3$.

The common frame used below is $u=2t=(2(1+w))$. Its coefficient relative to $s$ is $1+w$, and relative to $t$ it is $2$. Multiplication by these coefficients has absolute integer determinant $6$ and $4$, respectively, so the two comparisons give the same index $[P:Ru]=2\cdot6=3\cdot4=12$. At the two embeddings $w\mapsto \pm i\sqrt5$, the Gram determinants are squared moduli.

| Frame | Index in $P$ | Gram determinant at $\sigma_+$ | Gram determinant at $\sigma_-$ |
|---|---:|---:|---:|
| $s=(2)$ | $2$ | $4$ | $4$ |
| $t=(1+w)$ | $3$ | $6$ | $6$ |
| $u=(2(1+w))$ | $12$ | $24$ | $24$ |

On the $s$ side the index increases by $6$ and each Gram determinant increases by a factor of $6$. The half-log of the two Gram factors is $\tfrac12(\log 6+\log 6)=\log 6$. On the $t$ side the same computation gives $\log 4$. The unnormalized degree is $\log 2-\log 4=\log 3-\log 6=\log 12-\log 24=-\log 2$. The field degree is $2$, so the normalized degree is $-\tfrac12\log 2$.

## Definitions and conventions

Let $K$ be any number field, $R=\mathcal O_K$, and $d=[K:\mathbb Q]$. Let $E$ be a finite projective $R$-module of rank $r=\dim_K(K\otimes_R E)$. Since $E$ is a summand of a finite free module over a domain, it is torsion-free. Write $E_\sigma=\mathbb C\otimes_{R,\sigma}E$ for the fibre at a ring embedding $\sigma:K\hookrightarrow\mathbb C$. Equip each fibre with a positive-definite Hermitian form, conjugate-linear in the first variable, and require conjugate forms at conjugate embeddings. Conjugation takes $1\otimes x$ in $E_\sigma$ to $1\otimes x$ in $E_{\bar\sigma}$. A **full integral frame** $s=(s_i)_{i\in J}$ has a finite index set $J$ of size $r$, takes values in $E$, and is $R$-linearly independent. Write $E_s=\sum_{i\in J}R s_i$. The independent columns give an isomorphism $R^J\to E_s$ and a basis after extending to $K$.

Write $I_E(s)=|E/E_s|$. Put $v_i=1\otimes s_i$ and let $g_\sigma(s)$ be the real part of the determinant of $G_\sigma(s)=(\langle v_i,v_j\rangle_\sigma)_{i,j\in J}$. We will show that $I_E(s)$ is finite and positive and that the determinant itself is positive real. With these conventions define
$$
B_E(s)=\log I_E(s)-\tfrac12\sum_{\sigma:K\hookrightarrow\mathbb C}\log g_\sigma(s).
$$
This is the unnormalized expression. Its quotient by $d$ is the normalized one. The norm of the exterior product of the frame is $\sqrt{g_\sigma(s)}$. Each real embedding contributes once. The Gram matrices at $\sigma$ and $\bar\sigma$ are entrywise conjugate, so the positive real determinants coincide. If the sum is taken using one embedding $\sigma_v$ at each infinite place $v$, its Gram term is $\sum_v (n_v/2)\log g_{\sigma_v}(s)$, with $n_v=1$ at a real place and $n_v=2$ at a complex place. The normalized slope divides the normalized degree by $r$ when $r>0$. [Bost, Appendix A.1–A.2, printed pp. 146–147](https://www.numdam.org/item/SB_1994-1995__37__115_0/)

## Lemma 1. Integral frames exist and have finite index

For every finite projective $E$ as above there is a full integral frame. More generally, for a finitely generated $R$-module $M$, any independent family of length $\dim_K(K\otimes_R M)$ has finite positive quotient order.

*Proof.* Choose a $K$-basis of $K\otimes_R E$. Each of its vectors can be represented as $e_i/a_i$ with $e_i\in E$ and $a_i\in R\setminus\{0\}$, by putting a finite sum of localized expressions over a common denominator. The images of the $e_i$ still form a basis over $K$. Any $R$-linear relation among the $e_i$ localizes to a relation among these basis vectors, so every coefficient is zero. The same construction of an independent family works for a finitely generated module with torsion.

For the quotient assertion put $Q=M/M_s$. The span $M_s$ is free on the family, and localization preserves the injection $M_s\hookrightarrow M$. The rank of $Q$ is the rank of $M$ minus the length of the frame, hence zero. For each $x\in Q$, the image $x/1$ in the localization is zero. The defining equality of fractions therefore gives a nonzero $a\in R$ with $ax=0$. This shows $R$-torsion element by element. To pass to the underlying abelian group, use the positive absolute ideal norm $m_a=|R/aR|$. It is finite because multiplication by $a$ on the free abelian group $R$ has nonzero determinant. The order of the additive group $R/aR$ kills $1\bmod aR$, so $m_a\in aR$. Writing $m_a=ba$ gives $m_a x=0$ also as an integer multiple.

Finally $Q$ is finitely generated over $\mathbb Z$ because it is finitely generated over $R$ and $R$ is finite free over $\mathbb Z$. Pick finitely many additive generators, choose a nonzero integer annihilator of each, and multiply their absolute values to obtain a positive integer $m$ annihilating all of $Q$. Thus $Q$ is an image of a finite power of $\mathbb Z/m\mathbb Z$ and is finite as a set. It contains the zero class, so its cardinality is at least $1$. $\square$

[Lean, read] The archive proves the existence statement by lifting a generic independent set of cardinality `Module.rank` and using `Module.finrank_eq_rank` to identify its index type with `Fin r`. For finiteness, it proves the rank identity for the quotient, bounds the quotient's cardinal rank by a finite cardinal, then cancels the common finite rank in natural numbers. `rank_eq_zero_iff` yields an $R$-annihilator for each element. `Ideal.absNorm_mem` and `Ideal.absNorm_eq_zero_iff` give a nonzero integer in the annihilating principal ideal. Restriction of finite generation and `Module.finite_of_fg_torsion` finish. The latter uses the finite cyclic decomposition of a finitely generated torsion group, where the proof above uses a common annihilator. Projectivity is omitted in `finite_quotient_span`. The declaration `exists_linearIndependent_fin` also omits the number field instance. [Declaration dictionary](#lean-declaration-dictionary)

## Lemma 2. Gram determinants and integral column changes

Fix any embedding $\sigma$ and any finite independent family $s$ in $E$. Its fibre vectors remain independent and $g_\sigma(s)>0$. For an arbitrary family $s$ and any square matrix $A=(A_{ij})$ over $R$ on the same finite index set, put $(sA)_j=\sum_i A_{ij}s_i$. Then
$$
G_\sigma(sA)=\sigma(A)^\dagger G_\sigma(s)\sigma(A),
\qquad
g_\sigma(sA)=|\sigma(\det A)|^2 g_\sigma(s),
$$
where $\dagger$ denotes conjugate transpose.

*Proof.* Independence persists over $K$ by localizing the injection $R^J\to E$, and persists under the field extension $K\to\mathbb C$. For any nonzero column $z$ of complex coefficients,
$$
z^\dagger G_\sigma(s)z=\left\|\sum_i z_i v_i\right\|_\sigma^2>0.
$$
The eigenvalues are real and positive, so their product, the determinant, is positive. For the column change, tensor balancing gives $1\otimes(A_{ij}s_i)=\sigma(A_{ij})v_i$. Expanding an inner product of two changed columns gives the coefficient $\overline{\sigma(A_{ij})}\sigma(A_{k\ell})$ on the entry $\langle v_i,v_k\rangle_\sigma$ in row $j$, column $\ell$. Taking determinants gives the factor $\overline{\sigma(\det A)}\sigma(\det A)=|\sigma(\det A)|^2$, which is real. Taking real parts therefore yields the second identity, including when $A$ is singular. $\square$

[Lean, read] In `linearIndependent_fibreVec` the archive takes the basis of the span, tensors it with `ComplexAt σ`, and uses `Module.Flat.lTensor_preserves_injective_linearMap` on the span inclusion. The proof then identifies the resulting vectors with $1\otimes s_i$, restricts along the complex scalar action and transports to `FibreSpace`. The local instance checks torsion-freeness of `ComplexAt σ` by cancellation of the nonzero $\sigma(a)$. The tensor step uses the inferred flatness instance. The deeper flatness proof is an inherited input. `gramDet_pos` uses positive definiteness of the Gram matrix and takes the real component of determinant positivity. [Declaration dictionary](#lean-declaration-dictionary)

## Lemma 3. The same norm in the index and the metric

Let $s$ be a full integral frame and let $A$ be a square integral change of columns with $\delta=\det A\ne0$. Then $sA$ is a full frame. Set $q=|N_{K/\mathbb Q}(\delta)|$. The finite index and all Gram factors satisfy
$$
I_E(sA)=q I_E(s),\qquad
\prod_\sigma \frac{g_\sigma(sA)}{g_\sigma(s)}=q^2.
$$

*Proof.* The matrix $A$ is invertible over $K$, so the columns of $sA$ are independent and full. The coordinate isomorphism $\Phi_s:R^J\to E_s$ takes the image of $A$ to $E_{sA}$. Thus $E_s/E_{sA}\simeq R^J/A R^J$ and $I_E(sA)=|R^J/A R^J|I_E(s)$ by counting cosets of $E_s/E_{sA}$ in $E/E_{sA}$.

Choose an integral basis of $R$. The restriction of $A$ to the resulting free abelian group has an integer matrix of size $dr$. It is injective and its cokernel order is the absolute value of its integer determinant. The integral row and column operations in Smith normal form preserve both the index and the absolute determinant, and the diagonal case gives the product of absolute diagonal entries. To identify this determinant, extend the integer matrix to $\mathbb Q$ and then to $\mathbb C$. The isomorphism
$$
K\otimes_{\mathbb Q}\mathbb C\simeq\prod_{\sigma:K\hookrightarrow\mathbb C}\mathbb C
$$
comes from factoring the minimal polynomial of a primitive element into distinct linear factors and applying the Chinese remainder theorem. The resulting complex matrix is the direct sum of the $\sigma(A)$, so the integer determinant is $\prod_\sigma\sigma(\delta)$. Applying the same argument to multiplication by $\delta$ on $K$ identifies this product with $N_{K/\mathbb Q}(\delta)$. Equivalently, over $\mathbb Z$ the signed determinant is the integer norm of $\det A$, the determinant of multiplication by $\det A$ on $R$. The two ways to compute it give the finite factor $q$.

Taking absolute values of the norm identity gives the archimedean product formula in the form used here.
$$
q=\prod_{\sigma\ {\rm real}}|\sigma(\delta)|
    \prod_{v\ {\rm complex}}|\sigma_v(\delta)|^2
  =\prod_{\sigma:K\hookrightarrow\mathbb C}|\sigma(\delta)|.
$$
Each real embedding contributes the Gram ratio $|\sigma(\delta)|^2$, and each complex place contributes two such ratios, with product $|\sigma_v(\delta)|^4$. Multiplying these factors gives $q^2$. The positivity of $q$, of $I_E(s)$ and of each Gram determinant permits ordinary logarithm rules. Consequently
$$
\begin{aligned}
B_E(sA)-B_E(s)
 &=\log q-\tfrac12\sum_\sigma 2\log|\sigma(\delta)|\\
 &=\log q-\tfrac12\left(
       2\sum_{\sigma\ {\rm real}}\log|\sigma(\delta)|
        +4\sum_{v\ {\rm complex}}\log|\sigma_v(\delta)|
     \right)=0.
\end{aligned}
$$
This comparison uses an inclusion of two free spans inside the same $E$. The index correction cancels their metric change even if the ambient module is nonfree. $\square$

[Lean, read] `card_quotient_mulVecLin` identifies the coefficient space with the image of $A$ and restricts scalars to $\mathbb Z$. Mathlib's integer determinant-index lemma uses Smith normal form, and its `LinearMap.det_restrictScalars` uses the determinant identity for commuting blocks. `sum_log_norm_embedding` starts with the rational norm product, uses the equality with the integer norm after casting, then takes norms and logarithms. `degreeWith_comb` puts these facts together with `gramDet_comb`. Its finite term and its half-log Gram change use the same absolute integer norm. [Declaration dictionary](#lean-declaration-dictionary)

## Theorem. The degree is independent of the frame

For every Hermitian bundle $E$ as above, $B_E(s)$ is defined for every full integral frame and is the same for all such frames, including frames indexed by different finite sets of cardinality $r$. It defines $\widehat{\deg}(E)=B_E(s)$, and $D(E)=\widehat{\deg}(E)/d$. For rank zero both degrees are zero.

*Proof.* A bijection of the index sets preserves the span. It permutes the rows and columns of each Gram matrix by the same permutation, leaving its determinant unchanged. We can therefore compare frames $s,t$ with the same index set $J$.

Let $n=I_E(s)$. The finite additive group $E/E_s$ is killed by its order $n$, so every column of $u=nt$ belongs to $E_s$ as well as to $E_t$. Express $u_j=\sum_i A_{ij}s_i$ in the basis of $E_s$. In the basis of $E_t$ the same columns are $tC$ with $C=n\,1_J$. The integer $n$ is positive and maps to a nonzero element of $R$. Therefore $\det C=n^r\ne0$. If $\det A=0$, then there is a nonzero vector in its kernel over $K$. Clearing denominators gives a nonzero integral coefficient column $x$ in the kernel. It gives the relation $\sum_i x_i u_i=0$, that is, $n\sum_i x_i t_i=0$. Torsion-freeness and independence of $t$ imply $x=0$, a contradiction. Thus $u=sA=tC$ is a common full frame whose span has finite index in both spans and in $E$.

More explicitly, set $q_A=|N_{K/\mathbb Q}(\det A)|$. Since $\det C=n^r$, the corresponding absolute norm is $q_C=n^{rd}$. The two quotients by $E_u$ inside the free spans have orders $q_A$ and $q_C$, and the two ambient index calculations give $I_E(u)=q_A I_E(s)=q_C I_E(t)$. At every embedding the common determinant is
$$
g_\sigma(u)=|\sigma(\det A)|^2g_\sigma(s)
           =n^{2r} g_\sigma(t).
$$
Lemma 3 cancels $\log q_A$ against the summed half-log increase on the $s$ side and $\log q_C=rd\log n$ against $\tfrac12 d(2r\log n)$ on the $t$ side. Hence $B_E(s)=B_E(u)=B_E(t)$.

If $r=0$, torsion-freeness and zero localization imply $E=0$. The frame is empty, the quotient $0/0$ is the one-element group, and the empty Gram matrix has determinant $1$ at every embedding. The empty change-of-columns determinant is also $1$. These conventions give $\log 1-\tfrac12\sum_\sigma\log 1=0$. Slope uses only positive ranks. A finite torsion module such as $R/(2)$ has generic rank zero as well, but it can have quotient order greater than $1$ for the empty family. It lies outside the projective Hermitian bundle statement. $\square$

## Two normalization checks

**Counting one complex embedding with weight one.** In the ideal example, summing only at $\sigma_+$ in the half-log formula gives $\log 2-\tfrac12\log 4=0$ for $s$ and $\log 3-\tfrac12\log 6=\tfrac12\log(3/2)$ for $t$, before normalization. It leaves out half of the complex-pair contribution. Using one representative with weight two recovers the common answer.

**Treating an independent full family as a basis of the ambient module.** Omitting $\log I_E(s)$ gives $-\log 4$ for $s$ and $-\log 6$ for $t$ in the same example. These are the unnormalized degrees of the two principal spans with the restricted metrics. Their indices in $P$ are exactly the missing terms. This issue also occurs over $\mathbb Z$ in the free module $\mathbb Z$ with its unit metric. The full frame $(2)$ gives index $2$ and Gram determinant $4$, hence degree $0$, whereas treating it as a basis of $\mathbb Z$ gives $-\log 2$.

## Using the theorem in degree additivity

[Lean, read] In `ArithDegree.lean`, `arithDegree` chooses an independent family indexed by `Fin r`. In `arithDegree_eq` the given family can have any finite decidable index set of cardinality $r$. The proof reindexes it to `Fin r`, applies `degreeWith_eq_of_linearIndependent` with the chosen family, and reverses that equality to rewrite `arithDegree` as the desired `degreeWith`. This is the theorem used three times by `HermitianExtension.arithDegree_eq_add` in the previously published companion.

At `ArithDegreeExact.lean:291–297`, `exists_linearIndependent_fin` gives a frame in $F$ and a frame in $Q$ independently. Surjectivity gives lifts of the latter to $E$. The combined frame on the sum of the two finite index types is independent by `linearIndependent_sumElim`, and its size is the rank of $E$ by `finrank_eq`. Lines 299–300 apply `arithDegree_eq` first to this combined frame and then to the two original end frames. Lines 301–302 use `finite_quotient_span` on the end frames to justify positive quotient orders for the finite logarithm at lines 310–311. Lines 306–308 use `gramDet_pos` on those same end frames at each embedding. At this point the established finite and Gram products apply to the chosen columns. `LatticeLemmas/PExactSequence.lean:64–67` consumes the resulting identity and divides the entire degree by $d$. [Arithmetic degree products, Additivity and its consumers](09-arithmetic-degree-product-identities.md#theorem-additivity-and-its-consumers)

## Lean declaration dictionary

The A2 paths are relative to `lean/src/GroundTheory/HeightsAndTheta/Heights/` in Levent Alpöge and Claude's archive. The joined `lean.tar.gz` has SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The toolchain is Lean `v4.33.1` and Mathlib is pinned at `0df444a360eaa60ab8c11dca51a86af692955474`. [A2 publication note, p. 1 n. 1](https://alpo.ge/remark.pdf) · [Source register and Mathlib nodes](../sources/SOURCES.md#ch09-integral-frames-sources)

| Scope | Production bodies and quantifiers |
|---|---|
| Bundles and fibres | [Lean, read] `HermitianLattice.lean:9–29,61–99` defines the embedding scalar action, fibres and conjugation-compatible metric on a finite projective module. `HermitianTensor.lean:41–60` furnishes the metric fibre and its complex-linear identification. |
| Existence and finite order | [Lean, read] `ArithDegree.lean:29–58,299–304`. `finite_quotient_span` needs a finite family of size `Module.finrank`, independence and finite generation over $\mathcal O_K$. `exists_linearIndependent_fin` constructs the independent family without a metric. |
| Positivity and column changes | [Lean, read] `ArithDegree.lean:12–20,60–102,108–149`. `linearIndependent_fibreVec` requires independence without fullness. `gramDet_pos` uses it for every embedding and a finite decidable index type. `gram_comb` and `gramDet_comb` allow arbitrary families and matrices. `gramDet_reindex` allows a bijection. |
| Quotient index | [Lean, read] `ArithDegree.lean:161–196,220–227`. `linearCombination_comb` identifies composition with $A$ and the changed family. `card_quotient_range_comp` requires an injective coordinate map and permits any endomorphism. `card_quotient_mulVecLin` requires $\det A\ne0$ and computes the quotient of the free coordinate module. |
| Embeddings and cancellation | [Lean, read] `ArithDegree.lean:199–212,229–258`. `sum_log_norm_embedding` takes any nonzero algebraic integer and sums over all embeddings. `degreeWith_comb` needs independence, the rank-sized index set and an integral matrix with nonzero determinant. `degreeWith_reindex` needs only a bijection. |
| Independence and degree | [Lean, read] `ArithDegree.lean:260–295,308–318`. `degreeWith_eq_of_linearIndependent` compares two independent families on the same rank-sized index type through $nt$. `arithDegree_eq` handles different types by reindexing. `degreeWith` at `:153–155` is unnormalized, with half the sum of logs of squared Gram determinants. `HermitianBundle.deg` at `LatticeLemmas/StatementsBundles.lean:16` divides the whole expression by $d$. |
| Direct consumer | [Lean, read] `ArithDegreeExact.lean:290–313` uses the two existence calls, the three evaluation rewrites and positivity of the end quantities. The two products and the quotient and chain consumers are inherited from the [arithmetic degree products companion](09-arithmetic-degree-product-identities.md#notes-and-lean-declaration-map). |

**Classical antecedent.** Bost's appendix gives the index-minus-log-norm formula in rank one, invokes the product formula for independence, passes to the determinant line in higher rank and divides by the field degree for normalization. The HN companion gives the book's earlier arbitrary-frame proof. The finite-index comparison here expands the particular integral matrices and norm identities in the archived formalization. [Bost, Appendix A.1–A.2, pp. 146–147](https://www.numdam.org/item/SB_1994-1995__37__115_0/) · [Harder–Narasimhan companion](09-harder-narasimhan-slope-filtration.md#definitions-and-conventions)

**Reading boundary.** This is a living draft with local author-level source reading. [Lean] The deeper torsion-free-to-flat instance, tensor exactness and the other imported suppliers retain their existing scope. [Open] Independent review of this companion, kernel replay and reachability from `Main`. The arithmetic HN finiteness and sum/intersection interface statuses are recorded in their own section. [HN reading notes](09-harder-narasimhan-slope-filtration.md#remarks-and-reading-notes)

**Masullo's counterpart.** This construction belongs to the Hermitian-lattice route of Chapter 9. [Chapter 9 comparison](09-heights-slopes-and-near-orthogonality.md#952-masullos-counterpart)
