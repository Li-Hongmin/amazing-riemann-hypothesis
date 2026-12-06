# Finite spans and diagonal tensors

> [Expository] Classical representation theory for Chapter 12 and P14. The hand proof starts with two given harmonic models. The archive's model-existence theorem is a separate input. [Chapter 12](12-galois-representations-and-local-langlands.md#finite-spans-and-diagonal-tensors) · [Sources](../sources/SOURCES.md#ch12-diagonal-tensor-sources)

## Motivation

The full span of each finite-dimensional irreducible complex factor follows from simultaneous interpolation. [Chapter 13 matrix density](13-irreducibility-and-matrix-density.md)

Given two representations of one group $G$, the diagonal tensor sends $g$ to $\rho(g)\otimes\eta(g)$. In the exterior tensor for $G\times G$ the two variables vary independently. Restriction along $g\mapsto(g,g)$ can turn an irreducible representation into several summands. The block-Levi classification uses exterior tensors, while the question here is whether the diagonal action admits invariant complements. [Chapter 7](07-chains-of-theta-lifts.md#7437-exterior-tensor-classification-on-a-block-levi)

The matrices carrying the diagonal action lie in a finite-dimensional vector space, even for an infinite group. A finite sample can therefore remember every invariant subspace of the full action. The sample must remember the **diagonal matrix span itself**. The two factor spans describe the span of independent tensors and can lose the relation between the two occurrences of $g$.

## Two matrix examples

### The standard plane of the symmetric group

Take $r=(123)$, $s=(12)$ and let $V=\mathbb C^2$ carry the triangle action. In orthonormal coordinates, write $c=-1/2$, $d=\sqrt{3}/2$ and set

$$
R=\begin{pmatrix}c&-d\\d&c\end{pmatrix},\qquad
F=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$

These give $R^3=F^2=I$ and $FRF=R^{-1}$. The six group elements $1,r,r^{-1},s,rs,r^{-1}s$ are inverse-paired by swapping $r,r^{-1}$ and fixing the other four. The four matrices $I$, $J=(R-R^{-1})/(2d)$, $F$, and $JF=(RF-R^{-1}F)/(2d)$ form a basis of $M_2(\mathbb C)$. In fact $I,F$ split the diagonal entries and $J,JF$ split the off-diagonal entries. This verifies the factor span for both copies of $V$.

Write $xy$ for $x\otimes y$ in the following basis. The line on $t=e_1e_1+e_2e_2$ is trivial and the line on $w=e_1e_2-e_2e_1$ carries the determinant, hence the sign. The remaining basis vectors are $q=e_1e_1-e_2e_2$ and $z=e_1e_2+e_2e_1$. If $\theta=2\pi/3$, expansion of $Re_i\otimes Re_j$ gives on $(q,z)$ the rotation through $2\theta$, with first column $(c^2-d^2,2cd)^{\mathsf T}$ and second column $(-2cd,c^2-d^2)^{\mathsf T}$. The reflection acts as $\operatorname{diag}(1,-1)$. Conjugating this block by $F$ reverses the angle and identifies it with $V$. It is irreducible since $F$ has only the two coordinate eigenlines and $R$ preserves neither. Thus $V\otimes V=\mathbf 1\oplus\operatorname{sgn}\oplus V$.

In this block basis let $D(h)=\rho(h)\otimes\rho(h)$, and let $R_2$ be the rotation on $(q,z)$. In the block coordinates $(a,b,B)$ the rotation sum $(D(1)+D(r)+D(r^{-1}))/3$ is $(1,1,0)$, and the reflection sum $(D(s)+D(rs)+D(r^{-1}s))/3$ is $(1,-1,0)$. The sums vanish on the last block by $I+R_2+R_2^{-1}=0$. Adding and subtracting the two averages isolates the two scalar blocks. Subtracting the scalar blocks from the six matrices leaves last blocks spanning $M_2(\mathbb C)$, by the same diagonal and off-diagonal basis computation with angle $2\theta$. The actual diagonal span has dimension $1+1+4=6$. The sixteen independent Kronecker products of the two factor bases span all of $M_4(\mathbb C)$, since the matrix-unit tensors belong to their span.

The six matrices in the factor model are unitary. Both families thus have zero Gram logarithms, giving a harmonic positive control for the theorem below.

### Symmetric and alternating squares of the standard action of $\mathrm{SL}_2$

Let $V=\mathbb C^2$, and keep the notation $xy=x\otimes y$. Use $D=\operatorname{diag}(2,1/2)$, $U(t)=I+tE_{12}$ and $L(t)=I+tE_{21}$. Write $U=U(1)$ and $L=L(1)$. Let $S$ consist of $I$ and the following matrices together with their inverses.

$$
D,\quad U,\quad L,\quad DU,\quad DU^{-1},\quad DL,\quad DL^{-1},\quad UL.
$$

Inversion swaps $D,U,L$ with $D^{-1},U^{-1},L^{-1}$. The element $DU^{\pm1}$ pairs with $U^{\mp1}D^{-1}$, $DL^{\pm1}$ with $L^{\mp1}D^{-1}$, and $UL$ with $L^{-1}U^{-1}$. The identity is fixed. These are eight distinct pairs, so $S$ has seventeen elements. The factor span is $M_2(\mathbb C)$ because $I,D$ span the diagonals and $(U-U^{-1})/2$, $(L-L^{-1})/2$ give the two off-diagonal units.

The flip of tensor factors commutes with the diagonal action. Its $+1$ block has the basis $x=e_1e_1$, $y=e_1e_2+e_2e_1$, $z=e_2e_2$. Its $-1$ block is the line on $w=e_1e_2-e_2e_1$, on which $g$ acts by $\det g=1$. On the first block the action $B(g)$ of $g=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ is

$$
B(g)=\begin{pmatrix}
a^2&2ab&b^2\\
ac&ad+bc&bd\\
c^2&2cd&d^2
\end{pmatrix}.
$$

To recover the full matrix span from $S$, write a block operator as $(B,\lambda)$ and denote the diagonal tensor by $K(g)=(B(g),1)$. In the next calculation $E_{ij}$ are $3$-by-$3$ matrix units.

1. The diagonal entries of $B(D)$ are $4,1,1/4$. Interpolating the three distinct eigenvalues by linear combinations of $K(I),K(D),K(D^{-1})$ gives $(E_{11},0)$, $(E_{33},0)$ and $(E_{22},1)$. For these three diagonal-action matrices, the scalar block has the same coefficient as the middle weight. Independence follows because $u+v\lambda+w/\lambda$ vanishing at all three distinct nonzero weights implies a quadratic with three roots is zero.
2. The second differences $[K(U)+K(U^{-1})-2K(I)]/2$ and $[K(L)+K(L^{-1})-2K(I)]/2$ give $(E_{13},0)$ and $(E_{31},0)$. Their first differences, divided by two, give $(2E_{12}+E_{23},0)$ and $(E_{21}+2E_{32},0)$, respectively. The first differences of the $DU^{\pm1}$ and $DL^{\pm1}$ pairs multiply these matrices on the left by $\operatorname{diag}(4,1,1/4)$. In each combination the two affected rows have distinct weights, so the original and weighted combinations isolate the two units individually.
3. For $UL=\begin{pmatrix}2&1\\1&1\end{pmatrix}$ the middle coefficient is $ad+bc=3$. Subtract the off-diagonal entries and the two outer diagonal entries using the units already found. This leaves $(3E_{22},1)$. Subtracting $(E_{22},1)$ gives $(2E_{22},0)$, which separates the last two coordinates.

The span is exactly $M_3(\mathbb C)\oplus\mathbb C$, of dimension ten, since every group element acts in these two blocks. The first block is irreducible because every subspace stable under this full matrix algebra is zero or the whole block. The two independent central block projections also belong to the span, so each invariant subspace splits along these blocks. In particular $V\otimes V=\operatorname{Sym}^2 V\oplus\bigwedge^2 V$, with the alternating square trivial. This example verifies the finite-span and decomposition conclusions by matrix algebra. No harmonic witness is used for this choice of $S$. The displayed unipotents are nonidentity and cannot be made unitary, since a unitary matrix is diagonalizable. That observation by itself says nothing against a zero **sum** of Gram logarithms.

## Definitions and the conditional theorem

For a family of endomorphisms, **complete reducibility** means that every common invariant subspace has a common invariant direct complement. For finite-dimensional group representations this is equivalent to semisimplicity. Successively splitting off a minimal nonzero invariant subspace gives a direct sum of simple modules. Conversely, given such a direct sum and an invariant subspace $W$, build a complement by adding simple summands disjoint from the current sum with $W$. If the current sum is proper, at least one simple summand is outside it and intersects it in zero.

Write $A^\dagger$ for the adjoint in an orthonormal basis. The positive definite matrix $A^\dagger A$ of an invertible $A$ has a Hermitian logarithm. If $A^\dagger A=U\operatorname{diag}(e^{d_i})U^\dagger$ with real $d_i$ and unitary $U$, this logarithm is $U\operatorname{diag}(d_i)U^\dagger$. It is well-defined because the scalar logarithm is constant on each eigenspace. The archive expresses this simultaneous spectral description by $\operatorname{IsLog}(H,A^\dagger A)$.

A family $(A_s)_{s\in S}$ is **harmonic**, in the sense of the archive's `Harm`, if $S$ is finite, the Gram logarithms $H_s=\log(A_s^\dagger A_s)$ exist, and $\sum_{s\in S} H_s=0$. An inverse pairing is a permutation $\tau$ of $S$ such that $A_{\tau(s)}A_s=I$ for each $s$. The same permutation must work for both families in the following theorem. For an inverse-closed subset of a group we take $\tau(s)=s^{-1}$. A harmonic model of a family uses one fixed invertible change of coordinates for the entire family. For example, on a two-element inverse pair the scalars $2$ and $1/2$ are harmonic since their Gram logarithms are $\log 4$ and $-\log 4$. Each scalar has modulus different from one.

**Conditional theorem.** Two harmonic complex matrix families $(A_s)$ and $(B_s)$ on the same finite index set with a common inverse pairing have a completely reducible diagonal Kronecker family $(A_s\otimes B_s)$. For two finite-dimensional complex representations $\rho,\eta$ of any one group $G$, there is a common finite inverse-closed set $S\subseteq G$ spanning each of the two factor images and the diagonal image in their own matrix spaces. If the two restricted families on this $S$ have harmonic models, then the entire diagonal representation is semisimple.

## Lemmas and proof

### Logarithms of the diagonal Kronecker family

Fix $s$. Let $H_s$ and $J_s$ be the two Gram logarithms, and diagonalize them by unitary matrices with real eigenvalues $d_i$ and $e_j$, respectively. The Kronecker product of the unitary eigenbases is unitary. In this basis $(A_s\otimes B_s)^\dagger(A_s\otimes B_s)$ has eigenvalues $\exp(d_i)\exp(e_j)=\exp(d_i+e_j)$, because the Kronecker product preserves multiplication and adjoints. The resulting logarithm is

$$
H_s\otimes I+I\otimes J_s.
$$

Summing over the same $s$ gives zero. Also $(A_{\tau(s)}\otimes B_{\tau(s)})(A_s\otimes B_s)=I$. Harmonicity uses the synchronized sum, and inverse pairing is a separate identity.

### Compression of a positive Gram matrix

Let $X>0$ be Hermitian and let $Q$ have orthonormal columns spanning a subspace $W$. Then

$$
\operatorname{tr}(Q^\dagger(\log X)Q)\le \log\det(Q^\dagger XQ),
$$

with equality only if $XW\subseteq W$. To see this, choose an orthonormal basis $w_k$ of $W$ diagonalizing the compression of $X$ and an orthonormal eigenbasis $u_j$ of $X$ with eigenvalues $\lambda_j>0$. The weights $p_{jk}=|\langle u_j,w_k\rangle|^2$ sum to one for each $k$. The $k$-th eigenvalue of the compression is $\sum_j p_{jk}\lambda_j$. Strict concavity of the scalar logarithm, whose second derivative is $-1/x^2$, gives

$$
\sum_j p_{jk}\log\lambda_j\le \log\left(\sum_j p_{jk}\lambda_j\right).
$$

Summing counts the compressed trace on the left and the log determinant on the right. Equality of the sums forces equality for each $k$. All eigenvalues in the support of $w_k$ then coincide, making $w_k$ an eigenvector of $X$. This proves the equality implication. The zero subspace uses empty trace zero and determinant one.

### Harmonicity and inverse pairing give orthogonal complements

Let $(C_s)$ be harmonic with inverse pairing $\tau$. Suppose $W$ is a common invariant subspace and choose $Q$ as above. Write $C_s Q=Q N_s$. The inverse pairing gives $N_{\tau(s)}N_s=I$, so $N_s$ is invertible even as a map on $W$. For $X_s=C_s^\dagger C_s$,

$$
Q^\dagger X_s Q=N_s^\dagger N_s,\qquad
a_s=\log\det(Q^\dagger X_s Q)=\log|\det N_s|^2.
$$

Thus $a_{\tau(s)}=-a_s$, and $\sum_s a_s=0$ since $\tau$ permutes $S$. Harmonicity gives $\sum_s\operatorname{tr}(Q^\dagger(\log X_s)Q)=0$. Each compression inequality has a nonnegative gap, so every gap is zero. The equality implication gives $X_sW\subseteq W$. Since $C_sW=W$, this implies $C_s^\dagger W=C_s^\dagger C_sW\subseteq W$. For $v\in W^\perp$ and $w\in W$ we have $\langle C_s v,w\rangle=\langle v,C_s^\dagger w\rangle=0$, in the convention linear in the first argument. Hence $W^\perp$ is invariant, yielding the required complement. Applying this argument to the Kronecker family proves the first assertion.

### Finite witnesses and recovery of the whole group action

If $f:G\to E$ takes values in a finite-dimensional vector space $E$, extract a basis of $\operatorname{span} f(G)$ from its image. One can do so by repeatedly adding an image outside the span of those already chosen, at most $\dim E$ times. Taking a preimage of each basis element gives a finite witness $T_f\subseteq G$. For every $S\supseteq T_f$ the span of $f(S)$ contains that basis and lies in $\operatorname{span} f(G)$, hence is equal to it.

Apply this to $\rho,\eta$, and $K(g)=\rho(g)\otimes\eta(g)$ separately, with witnesses $T_\rho,T_\eta,T_K$. Put $T=T_\rho\cup T_\eta\cup T_K$ and $S=T\cup T^{-1}$. The resulting equalities all use the same set.

$$
\begin{aligned}
\operatorname{span}\rho(S)&=\operatorname{span}\rho(G),\\
\operatorname{span}\eta(S)&=\operatorname{span}\eta(G),\\
\operatorname{span}K(S)&=\operatorname{span}K(G).
\end{aligned}
$$

The two factor representations respect inversion, so $\tau(s)=s^{-1}$ is a common inverse pairing. Assume the harmonic models on $S$ are $A_s=P\rho(s)P^{-1}$ and $B_s=Q\eta(s)Q^{-1}$ for invertible $P,Q$. The paired matrices remain inverses after these similarities. The first assertion now gives invariant complements for every $A_s\otimes B_s$. Since

$$
A_s\otimes B_s=(P\otimes Q)K(s)(P\otimes Q)^{-1},
$$

the isomorphism $P\otimes Q$ sends $K(S)$-invariant subspaces to invariant subspaces of the model and pulls their complements back. In particular every $K(G)$-invariant $W$ has a $K(S)$-invariant complement $W'$. The operators preserving $W'$ form a vector subspace of the endomorphism algebra. It contains $K(S)$ and hence its span, which contains $K(G)$ by the third equality. This is the span sandwich $K(S)\subseteq K(G)\subseteq\operatorname{span}K(S)$, and it proves invariance of the complement for every group element. If either representation space is zero the tensor space is zero and the conclusion holds as well.

## Notes on existence, hypotheses, and the archive

**Harmonic conjugation for a full matrix span.** For a finite complex matrix family $(g_s)$ with an inverse-pairing permutation, assume its **linear** span is the whole matrix algebra. Then there is an invertible $P$ such that $(Pg_sP^{-1})$ is harmonic. The archive proves this in `GlobalTheory.ClassFin.exists_conj_harm_of_span` and exposes it as `GlobalTheory.T.exists_conj_harm_of_span'`. It is a separate input to the preceding hand proof. The two factor span equalities allow this input to be applied twice if both full group images span their matrix algebras. The diagonal span may be proper, as both examples show.

In the archive this existence proof minimizes the sum of $\operatorname{tr}(H_s^2)$ on simultaneous conjugates. Scalar normalization gives a conjugator of determinant one. An energy bound controls the logarithms and conjugated matrices, and the full linear span bounds the conjugator by expressing matrix units in the original family. With the closed logarithm relation this gives compact sublevels in determinant-one coordinates. The minimum is varied by $I+tN$ for $N^2=0$. The first-order trace identity uses the inverse pairing and annihilates the pairing of $\sum_s H_s$ with all $N+N^\dagger$. Together with the zero trace supplied by inverse pairing, these tests force the Hermitian sum to vanish. The full textbook proof of this input is in [Harmonic conjugation and logarithmic energy](09-harmonic-conjugation-and-energy.md). The classical general statement is Chevalley's characteristic-zero tensor theorem, which applies to finite-dimensional semisimple representations of an abstract group. The chapter proves the conditional finite-span route and records the archive's stronger factor-span input to that route. [Archive reading and classical attribution](../sources/SOURCES.md#ch12-diagonal-tensor-sources)

**Removing complete reducibility or the harmonic model.** Over $\mathbb C$ let the generator of $\mathbb Z$ act by $I+N$ with $N=E_{12}$, and tensor this action with the trivial line. The whole image spans $\operatorname{span}\{I,N\}$, witnessed by $\{-1,0,1\}$ with the two nonzero indices paired. The fixed line $\mathbb C e_1$ has no invariant complementary line. A generator of any such line can be written $v=e_2+a e_1$, and $(I+N)v=v+e_1$ lies outside $\mathbb C v$. The same calculation over $\mathbb F_p$ gives a representation of the cyclic group $C_p$, since $(I+N)^j=I+jN$ and inversion sends $j$ to $-j$. This example shows failure with a nonsemisimple input in either characteristic. The inverse pairing and span recovery alone persist.

**Removing characteristic zero with simple inputs.** Over $\mathbb F_2$, let $\mathrm{SL}_2(\mathbb F_2)$ act on its standard plane $V$. The two transvections $U(1)$ and $L(1)$ have distinct unique invariant lines, so $V$ is simple. In $V\otimes V$ the vector $w=e_1e_2+e_2e_1$ is invariant, since it transforms by the determinant. A stable complement to $\mathbb F_2w$ would give an invariant linear functional with value one on $w$. For an invariant functional $\ell$ write its values on $(e_1e_1,e_1e_2,e_2e_1,e_2e_2)$ as $(a,b,c,d)$. Invariance under $U(1)$ on $e_1e_2$ gives $a=0$ and on $e_2e_2$ gives $a+b+c=0$. Hence $\ell(w)=b+c=0$. This contradicts the required projection. Inverse pairing still holds on the finite group, and both factor spans are full, since $I,U(1),L(1),U(1)L(1)$ supply $I,E_{12},E_{21},E_{11}$ by subtraction. The example concerns the characteristic-zero conclusion and lies outside the Hermitian-log setting.

**Reading status.** The conditional theorem and the examples above are hand proofs [Expository]. The corresponding local archive bodies and immediate suppliers were read [Lean, read]. The archive passes from full factor spans to irreducible factors in a separate consumer through the group-algebra density theorem and the tensor-product basis. The next consumer assembles the semisimple-factor case from the images of tensors of simple subrepresentations. The export dependency graph from `riemannHypothesis` reaches the harmonic and finite-span proof through the tensor-power branch. This chapter records the graph check alongside the source reading. Formal kernel replay for this companion remains [Open]. [Declarations and exact scope](../sources/SOURCES.md#ch12-diagonal-tensor-sources)
