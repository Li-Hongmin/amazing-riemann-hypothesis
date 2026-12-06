# Positive Hermitian similitudes and separable minimal polynomials

## Motivation

In the [marked fixed-line count](12-galois-representations-and-local-langlands.md#why-regular-fixed-line-counts-become-marked-pair-sums), we start with a form-group element and a positive line it fixes. That geometric information supplies a polynomial property of the element over the number field $F$. An indefinite Hermitian form allows nontrivial Jordan blocks, even for multiplier $1$. The extra information is that the positive line uses the entire positive index. Its orthogonal complement is negative definite, so reversing the sign on that complement gives a positive definite form with the same similitude multiplier. This page follows the argument from that sign change to separability. The companion on [commutative centralizers and full degree](12-regular-centralizer-minimal-polynomial.md#the-call-in-the-positive-fixed-line-count-lean-read) supplies the separate degree argument.

## A rational example in signature $(1,2)$

Write $A^\dagger$ for conjugate transpose. In coordinates $(x_1,x_2,x_3)$ set
$$
 J=\operatorname{diag}(1,-1,-1),\qquad
 Z=\begin{pmatrix}1&1&0\\0&1&0\\0&0&1\end{pmatrix},\qquad
 Q=Z^\dagger JZ=
 \begin{pmatrix}1&1&0\\1&0&0\\0&0&-1\end{pmatrix}.
$$
The quadratic form of $Q$ is $|x_1+x_2|^2-|x_2|^2-|x_3|^2$. Let
$$
 B=\frac{1}{5}\begin{pmatrix}6&-8\\8&6\end{pmatrix},\qquad
 D=\operatorname{diag}(2,B),\qquad
 M=Z^{-1}DZ=\begin{pmatrix}2&4/5&8/5\\0&6/5&-8/5\\0&8/5&6/5\end{pmatrix}.
$$
Since $B^\dagger B=4I_2$, one has $D^\dagger JD=4J$ and $M^\dagger QM=4Q$. The vector $z=e_1$ has $Mz=2z$ and $z^\dagger Qz=1$. Its $Q$-orthogonal complement is the plane $x_1+x_2=0$, where the form is $-|x_2|^2-|x_3|^2$. Reversing that sign yields
$$
 H=Z^\dagger Z=\begin{pmatrix}1&1&0\\1&2&0\\0&0&1\end{pmatrix},
 \qquad M^\dagger HM=Z^\dagger D^\dagger DZ=4H.
$$
In the original coordinates the same $H$ is $2uu^\dagger-Q$, with $u=Qz=(1,1,0)^{\mathsf T}$.

To compute the minimal polynomial over $\mathbb Q$, write $B=(6/5)I_2+(8/5)R$ with $R=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$. The identity $R^2=-I_2$ gives $b(B)=0$ for $b=X^2-(12/5)X+4$. Since $B$ is nonscalar, no monic linear polynomial annihilates it. The other block has minimal polynomial $X-2$, and $b(2)=16/5$. An annihilator of $M$ must annihilate both blocks of $D$, so its monic minimal polynomial is
$$
 m_{\mathbb Q,M}(X)=(X-2)\bigl(X^2-(12/5)X+4\bigr).
$$
Over $\mathbb C$ the quadratic has the distinct roots $(6+8i)/5$ and $(6-8i)/5$, both different from $2$. All three roots have modulus $2$.

## Definitions

Work on $V=\mathbb C^n$ with $n>0$. A Hermitian matrix $Q=Q^\dagger$ defines $q(x,y)=x^\dagger Qy$, conjugate linear in $x$ and linear in $y$. The signature counts positive and negative eigenvalues with multiplicity. For a nonsingular form, positive index one means signature $(1,n-1)$. A positive vector $z$ satisfies $q(z,z)>0$, and its orthogonal complement is $z^{\perp_q}=\{w:q(z,w)=0\}$. Hermitian symmetry also gives $q(w,z)=0$ on this complement.

A similitude $M$ of $Q$ with real multiplier $s>0$ satisfies $M^\dagger QM=sQ$. A positive definite Hermitian matrix $H$ has $x^\dagger Hx>0$ for every nonzero $x$. It defines an inner product with adjoint $A^\sharp=H^{-1}A^\dagger H$ for each operator $A$. An operator $U$ is unitary for this inner product if $U^\sharp U=UU^\sharp=I$.

For an element $a$ of a finite-dimensional unital $F$-algebra $C$, the minimal polynomial $m_{F,a}$ is the monic generator of the kernel of evaluation $F[X]\to C$, $P\mapsto P(a)$. Finiteness gives a dependence among powers of $a$ and hence a nonzero annihilator. A polynomial is separable if its roots in an algebraic closure are distinct. The distinction between a repeated irreducible factor over $F$ and a repeated root over the algebraic closure will use $F$'s characteristic zero.

## Lemmas

1. If $h$ is nonsingular Hermitian of positive index one and $Q=Z^\dagger hZ$ with $Z$ invertible, then $Q$ is Hermitian and the $Q$-orthogonal complement of any positive vector is negative definite.
2. Suppose also that $M^\dagger QM=sQ$, $s>0$, and $Mz=cz$ for a $Q$-positive vector $z$. Put $q_0=q(z,z)$ and $u=Qz$. Then $H=(2/q_0)uu^\dagger-Q$ is positive definite and $M^\dagger HM=sH$.
3. For $H$ positive definite and $M^\dagger HM=sH$ with $s>0$, each $P\in\mathbb C[X]$ satisfies $P(M)^2=0\Rightarrow P(M)=0$.
4. Let $F$ be a field with an embedding $\sigma:F\hookrightarrow\mathbb C$, let $C$ be a finite-dimensional simple unital $F$-algebra, and let $\psi:C\to M_n(\mathbb C)$ be a unital ring map sending $F$-scalars to $\sigma$-scalars. If every square-zero polynomial image of $\psi(a)$ over $\mathbb C$ vanishes, then $m_{F,a}$ is separable.

## Proofs

### The negative complement

First work with $h$. In an orthonormal eigenbasis of this ordinary Hermitian matrix, its quadratic form is $\sum_j\lambda_j|x_j|^2$, with exactly one positive eigenvalue at index $i_0$. Nonsingularity makes every other eigenvalue strictly negative. A nonzero vector whose $i_0$-coordinate vanishes therefore has strictly negative value.

Let $x$ be positive and $y\ne0$ be $h$-orthogonal to $x$. Write $a_0,b_0$ for their $i_0$-coordinates. Positivity forces $a_0\ne0$. The vector $w=b_0x-a_0y$ has $i_0$-coordinate zero. If $w=0$, pairing with $x$ gives $b_0(x^\dagger hx)=0$, hence $b_0=0$ and then $y=0$, a contradiction. Thus
$$
 0>w^\dagger hw=|b_0|^2 x^\dagger hx+|a_0|^2 y^\dagger hy.
$$
In particular $y^\dagger hy<0$. For $Q=Z^\dagger hZ$, we have $q(x,y)=(Zx)^\dagger h(Zy)$. Invertibility of $Z$ preserves the nonzero vector required for strict negativity. This proves Lemma 1 and recovers the orthogonal-complement input from the [positive fixed-line companion](12-positive-fixed-lines.md).

**A2 production [Lean, read].** In `HermitianFormNegOnOrthogonalOfPositiveIndexOne.lean:8–62`, `form_re_eq_sum` passes to unitary eigenbasis coordinates and `form_re_neg` finds one strictly negative summand by using the determinant and a nonzero coordinate. At lines 68–114, `re_form_neg_of_orth_of_sigPosH_eq_one` names the unique positive index using `sigPosH`, conjugates the orthogonality equation, and eliminates the positive coordinate with the combination above. [Source register](../sources/SOURCES.md#chapter-12-positive-similitudes-and-separability)

### A positive definite form with the same multiplier

Since $q_0>0$, every $x$ decomposes uniquely as $x=\alpha z+w$ for
$$
 \alpha=q(z,x)/q_0,\qquad w\in z^{\perp_q}.
$$
Indeed, subtracting $\alpha z$ makes the pairing with $z$ zero, and pairing with $z$ recovers $\alpha$ from any such decomposition. Because $u^\dagger x=q(z,x)$, the matrix $H=(2/q_0)uu^\dagger-Q$ is Hermitian and has quadratic form
$$
 x^\dagger Hx
 =\frac{2}{q_0}|q(z,x)|^2-q(x,x)
 =|\alpha|^2q_0-q(w,w).
$$
Both terms on the right are nonnegative. For $x\ne0$, at least one is strictly positive, using Lemma 1 when $w\ne0$. Thus $H$ preserves the form on the line and reverses its sign on the orthogonal complement.

To check the multiplier, apply the similitude relation to $z$. It gives $|c|^2 q_0=sq_0$, hence $|c|^2=s$ and $c\ne0$. For $w\in z^{\perp_q}$, the equation $\overline c\,q(z,Mw)=q(Mz,Mw)=s q(z,w)=0$ shows that the complement is stable. The rank-one formula gives the full matrix equality directly. Evaluating $M^\dagger QM=sQ$ on $z$ gives $cM^\dagger u=su$, so $M^\dagger u=\overline c\,u$. Taking conjugate transposes gives $u^\dagger M=c\,u^\dagger$. Consequently,
$$
 M^\dagger uu^\dagger M=|c|^2uu^\dagger=suu^\dagger,
 \qquad M^\dagger HM=sH.
$$
This proves Lemma 2. The factor $2$ in $H$ turns the coefficient $-1$ on the original positive line in $-Q$ into $+1$.

**A2 production [Lean, read].** `SimilitudeSignatureOnePreservesPosDefForm.lean:9–29` supplies pullback, Hermitian symmetry, orthogonal expansion, and reality of the diagonal values. `similitude_preserves_posDef` constructs the matrix as a rank-one correction at lines 37–68, proves strict positivity at lines 69–107 by transporting $z,w$ through $Z$, and computes the two transformations of $u$ and $u^\dagger$ at lines 108–134. [Source register](../sources/SOURCES.md#chapter-12-positive-similitudes-and-separability)

### Why a square-zero polynomial image vanishes

Put $U=s^{-1/2}M$. The positive real square root gives $U^\sharp U=I$. In finite dimension this implies that $U$ is invertible with $U^\sharp=U^{-1}$. Equivalently, $M^\sharp=sM^{-1}$. If $W=P(M)$, then $W$ commutes with $M^\sharp$ because it commutes with $M$ and thus with $M^{-1}$. Taking $H$-adjoints shows that $W^\sharp$ commutes with $M$, so it commutes with $W=P(M)$. Here scalar matrices commute with every matrix, and commuting with $M$ implies commuting with all its powers and their linear combinations. This proves $H$-normality of every polynomial image with complex coefficients.

For a direct comparison with the source, set $A=W^\sharp W$. Then $A^\sharp=A$ and $A^2=(W^\sharp)^2W^2=0$. For any matrix $T$, the relation $T^\dagger HT=0$ forces $T=0$: the $H$-length squared of each column is zero. Applying this fact to $A$, we have $A^\dagger HA=HA^\sharp A=HA^2=0$, so $A=0$. Then $W^\dagger HW=HA=0$, and the same fact gives $W=0$. This proves Lemma 3 without a diagonalization of $M$.

**A2 production [Lean, read].** `AevalEqZeroOfSqEqZeroOfPosDefSimilitude.lean:9–25` proves the polynomial commutation and column-positivity facts. At lines 33–62 the producer works with $D=M^\sharp$ directly: it shows $DM=MD=sI$ using a left inverse and finite square matrices. At lines 63–81 it transports commutation through conjugate transpose and $H$, which is the adjoint step above. At lines 82–93 the two Gram-matrix vanishing tests give $W=0$. Normalization describes the same argument without asking for $\sqrt{s}$ in the base field. [Source register](../sources/SOURCES.md#chapter-12-positive-similitudes-and-separability)

### Why the base-field polynomial is separable

Let $m=m_{F,a}$. The unital map $\psi$ is injective: its kernel is a two-sided ideal of the simple ring $C$, and the identity maps to the nonzero identity of $M_n(\mathbb C)$. Write $\sigma_*P$ for the polynomial obtained by applying $\sigma$ to the coefficients of $P\in F[X]$. From the scalar compatibility and multiplicativity, termwise evaluation gives
$$
 \psi(P(a))=(\sigma_*P)(\psi(a)).
$$
Explicitly, a term $b_j a^j$ maps to $\sigma(b_j)\psi(a)^j$. This is the transport used in both directions: the equality sends a relation to the complex matrix algebra, and injectivity sends a vanishing image back to $C$.

If $m$ has a repeated irreducible factor $g$, write $m=g^2h$ with $h\ne0$ and put $r=gh=m/g\in F[X]$. Since $r^2=mh$, one has $r(a)^2=0$. The transport identity and the hypothesis for the complex polynomial $\sigma_*r$ give $(\sigma_*r)(\psi(a))=0$. Injectivity now gives $r(a)=0$. This is impossible: $r$ is nonzero and has degree smaller than $\deg m$. Equivalently, $m\mid r$ gives $gr\mid r$, so cancellation in $F[X]$ would make $g$ a unit.

The embedding $\sigma$ forces characteristic zero. Therefore a nonconstant irreducible polynomial has nonzero derivative of smaller degree, coprime to it. It has only simple roots in an algebraic closure. Two distinct monic irreducibles are coprime and cannot share a root, by Bézout's identity. Since $m$ has no repeated irreducible factor, all its roots are distinct. This proves Lemma 4. The argument is over $F$ for divisibility and over $\mathbb C$ for the inner product. It uses $\sigma$ on coefficients and $\psi$ on evaluated elements. Equality between the complex matrix minimal polynomial and $\sigma_*m$ is unnecessary, and the normalization need not come from an element of $F$. [Stacks, Lemma 9.12.1](https://stacks.math.columbia.edu/tag/09H0)

**A2 production [Lean, read].** `MinpolySeparableOfNoSqZeroPolynomialImage.lean:7–26` obtains characteristic zero from $\sigma$, injectivity from simplicity, and the evaluation identity from compatibility with the two scalar maps. Lines 27–44 use `PerfectField.separable_iff_squarefree` and an arbitrary square divisor $g^2$ of $m$. After evaluation of $r=gh$ and descent, the proof cancels the nonzero $r$ and shows that $g$ divides $1$. [Source register](../sources/SOURCES.md#chapter-12-positive-similitudes-and-separability)

## Remarks

### What fails without a positive eigenvector

Keep the positive index, the congruence, and a positive multiplier. Over $\mathbb C$ take
$$
 Q=h=\begin{pmatrix}0&0&1\\0&-1&0\\1&0&0\end{pmatrix},\qquad
 Z=I_3,\qquad
 M=\begin{pmatrix}1&1&1/2\\0&1&1\\0&0&1\end{pmatrix},\qquad s=1.
$$
The vectors $e_1+e_3,e_1-e_3,e_2$ give eigenvalues $1,-1,-1$ of $Q$, so $Q$ is Hermitian, nonsingular, and has positive index one. Write $N=E_{12}+E_{23}$, with $E_{ij}$ the matrix units. Then $N^\dagger Q=-QN$, $N^2=E_{13}$, $N^3=0$, and $M=I+N+N^2/2$. Hence
$$
 M^\dagger QM=Q(I-N+N^2/2)(I+N+N^2/2)=Q.
$$
The positive cone is nonempty, for example at $e_1+e_3$. The only eigenvalue of the upper triangular $M$ is $1$. For $K=M-I$, the formula $Kx=(x_2+x_3/2,x_3,0)^{\mathsf T}$ gives $\ker K=\mathbb C e_1$, and $e_1^\dagger Qe_1=0$. Thus there is an eigenline, but it is isotropic. Every other matrix hypothesis of Lemma 2 holds. Also $K^2=E_{13}\ne0$ and $K^3=0$, so $m_M=(X-1)^3$. The polynomial $P=(X-1)^2$ has nonzero square-zero image, which rules out a positive definite $H$ with this multiplier by Lemma 3. The same calculation is valid over $F=\mathbb Q$ with $C=M_3(\mathbb Q)$, the usual scalar embedding and entrywise inclusion. This control concerns the Hermitian supply, with no adelic data required.

In rank three, Parker's complex hyperbolic notes use two positive directions and one negative direction. Negating that form interchanges the signature convention with ours. His Lemma 3.9(i) applies the isometry identity to an eigenvector to distinguish a unit-modulus eigenvalue from a null eigenvector. Here the same calculation before normalization gives $|c|^2=s$ on the specified positive line. [Parker, *Notes on Complex Hyperbolic Geometry*, §§2.1–2.2 and Lemma 3.9(i), printed pp. 3–5 and 16–17](https://www.maths.dur.ac.uk/users/j.r.parker/img/NCHG.pdf#page=16)

### The call at the infinite place [Lean, read]

At an infinite place $v$, take $F=G.F$, $C=G.C$, $\sigma=v.\mathrm{embedding}$, and $\psi=G.\mathrm{psi}(v)$. If $y$ has unit coordinate $a$ and rational multiplier $s$, the underlying matrix of `toV G v β y` is $M=\psi(a)$. The matrices $h=G.\mathrm{gram}(v)$ and $Q=\mathrm{herm}(G,v,\beta)$ belong to the complex representation. The center acts by $\sigma$-scalars through `G.psi_F`. In `MinpolyOfRegAfOfFixL.lean` the supplies enter as follows.

| Lines | Hypothesis or call | Mathematical role |
|---|---|---|
| 31 | `herm_laws` | The real trivialization is a unit in $\mathbb R\otimes_{\mathbb Q} C$ with multiplier $1$. Its complex matrix gives $Z$ and $Q=Z^\dagger hZ$. This is transport of the form, via the real tensor representation. |
| 32–34 | `grp_similitude_herm`, positivity in `grp`, `FixL` | The group identity gives $M^\dagger QM=sQ$. The rational multiplier is positive as a real number and enters the matrix identity through its complex scalar. `PosV` supplies $q(z,z)>0$, and `FixL` supplies $c$ with $Mz=cz$. |
| 35–36 | `similitude_signature_one_preserves_posDef_form` | Uses $h$'s Hermitian, determinant and positive-index hypotheses and produces $H$ with the same multiplier. |
| 37 | `aeval_eq_zero_of_sq_eq_zero_of_posDef_similitude` | The implication holds for all complex polynomials evaluated at $M$. |
| 38 | `minpoly_separable_of_no_sq_zero_polynomial_image` | The scalar compatibility `G.psi_F` transports polynomial evaluation, giving $\operatorname{minpoly}_F(a)$ separable. This uses the chosen embedding of $F$, distinct from the real trivialization of the form. |

The real extension in line 31 acts on pure tensors by $\psi_{\mathbb R}(r\otimes b)=r\psi(b)$. Let $t_{\mathbb R}$ denote the real trivializing unit and set $Z=\psi_{\mathbb R}(t_{\mathbb R})$. Under this map the extended involution becomes the $h$-adjoint. Thus the trivialization identity becomes $Z\psi(\beta)h^{-1}Z^\dagger h=I$. Multiplying by $Z^{-1}$ and the appropriate inverse factors gives $Z^\dagger hZ=h\psi(\beta^{-1})=Q$. This is the calculation in §12.4.4's inherited form-group transport. For the multiplier in line 36, the rational-to-complex map agrees with the rational-to-real-to-complex map. The coefficient map in line 38 instead starts from $F$, and can send its elements to nonreal complex numbers.

Each of the three final calls is a `GlobalTheory.T` forwarding declaration at lines 7–8 of its corresponding `Statement.lean` file. The preceding table identifies the two scalar transports and the proof bodies behind the forwarding declarations. [Pinned declarations](../sources/SOURCES.md#chapter-12-positive-similitudes-and-separability)

### Scope in the marked count

**Consumers [Lean, read].** In `MinpolyOfRegAfOfFixL.lean:15–30`, adelic regularity supplies commutativity of the base-algebra centralizer by the argument in the [full-degree companion](12-regular-centralizer-minimal-polynomial.md#the-call-in-the-positive-fixed-line-count-lean-read). Line 39 combines that input with the separability just proved to get full degree. In `CxReg.sep_of_regAf` a nonzero test value permits the regularity hypothesis to be applied, and an existing positive fixed vector supplies the archimedean hypothesis. The two polynomial properties then feed the [positive fixed-line theorem](12-positive-fixed-lines.md#remarks) in the callback at `ComplexCountRegularMarkedPoints.lean:569–571` to identify the line, and hence its eigenvalue, when computing the class weight. At lines 495–516 the regrouping proof gets a positive fixed vector from the nonzero class summand and a nonzero test factor from the point sum. The same full-degree and separability pair allows the construction of the regular pair via `ofGrp`. Each use takes place on the specified nonzero support with a positive fixed line already available. [Chapter 12 marked count](12-galois-representations-and-local-langlands.md#why-regular-fixed-line-counts-become-marked-pair-sums) · [Pinned declarations](../sources/SOURCES.md#chapter-12-positive-similitudes-and-separability)

**Reading status.** The classical proofs and exact examples are [Expository]. The cited A2 bodies and call slices have author-level local source reading at the archive pin recorded below. The centralizer, full-degree, and fixed-line uniqueness proofs enter from their companion chapters. The spectral theorem and algebra library facts enter as named supplies. Independent review of this chapter, Lean kernel replay, and compiled reachability from `Main` remain [Open]. [Sources and reading scope](../sources/SOURCES.md#chapter-12-positive-similitudes-and-separability)
