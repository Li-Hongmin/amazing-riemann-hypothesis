# 13.4.38 The Frobenius–Schur indicator and real forms

**[Expository]** Classical companion to Chapter 13. All representations are finite-dimensional and complex unless a different field is specified.

## Motivation

The character of a dual representation is obtained by inverting the group element in the original character. Over $\mathbb C$ this also conjugates the character value. Orthogonality thus answers whether a simple representation is isomorphic to its dual. A subtler question is whether one can choose a complex basis in which every representing matrix is real. The two-dimensional quaternion representation illustrates the difference. Its character is integer-valued, yet it has no real form.

The additional statistic is the average of $\chi(g^2)$. Its sign records how the two inputs of an invariant bilinear form may be interchanged. Our starting conventions are the ordinary character and normalized inverse-character pairing of the [central-idempotent section](13-greens-theorem-and-the-literature-layer.md#13415-central-idempotent-orthogonality-zidemorthogonal_holds-and-the-representation-level-bridge-to-pmgreencuspidal), also used by the [alternating-flag companion](13-steinberg-alternating-flags.md).

## Three calculations by hand

Throughout, $\chi(g)=\operatorname{Tr}(\rho(g))$. To compute a square average from a character table, weight each row by the size of the **source** class of $g$. Several classes may square into the same class.

### A non-real line for the cyclic group of order three

Write $C_3=\langle a\rangle$ and let $a$ act on $\mathbb C$ by $\zeta=e^{2\pi i/3}$. This line is irreducible.

| $g$ | Class size | $g^2$ | $\chi(g)$ | $\chi(g^2)$ |
|---|---:|---|---|---|
| $1$ | 1 | $1$ | $1$ | $1$ |
| $a$ | 1 | $a^2$ | $\zeta$ | $\zeta^2$ |
| $a^2$ | 1 | $a$ | $\zeta^2$ | $\zeta$ |

The indicator is $(1+\zeta^2+\zeta)/3=0$. The dual takes $a$ to $\zeta^2$, a different scalar. A bilinear form on the line is $B(x,y)=cxy$. Invariance under $a$ forces $c\zeta^2=c$, so the only invariant form is zero. The scalar $\zeta$ on a complex line is independent of the choice of basis, and its nonzero imaginary part rules out a real form.

### The standard plane for the symmetric group on three letters

Permute the coordinates of $\mathbb C^3$. The constant line is trivial, and its invariant complement is $V=\{x:x_1+x_2+x_3=0\}$. The permutation trace is the number of fixed coordinates, so subtracting one gives the trace on $V$.

| Class representative $g$ | Class size | Square class | $\chi(g)$ | $\chi(g^2)$ |
|---|---:|---|---:|---:|
| $1$ | 1 | identity | 2 | 2 |
| $(12)$ | 3 | identity | 0 | 2 |
| $(123)$ | 2 | three-cycles | $-1$ | $-1$ |

The indicator is $(2+3\cdot 2+2\cdot(-1))/6=1$. In the basis $u=(1,-1,0)$, $v=(0,1,-1)$, the matrices of $(12)$ and $(123)$ are respectively
$$
\begin{pmatrix}-1&1\\0&1\end{pmatrix},
\qquad
\begin{pmatrix}0&-1\\1&-1\end{pmatrix}.
$$
The second matrix has distinct eigenvalues $\zeta,\zeta^2$, where $\zeta=e^{2\pi i/3}$. The relation $(12)(123)(12)=(123)^{-1}$ makes the first matrix exchange their eigenspaces. A common invariant line would have to be one of these eigenspaces, which proves irreducibility. The real plane $V\cap\mathbb R^3$ is a real form. The complex bilinear dot product has Gram matrix with diagonal entries $2$ and off-diagonal entries $-1$ in $(u,v)$, hence determinant $3$. It is symmetric, invariant and nondegenerate.

### The quaternion plane

Let $Q_8=\{1,z,\pm a,\pm b,\pm c\}$ with $z=-1$, $a^2=b^2=c^2=z$, $ab=c$, and $ba=zc$. Here $-a=za$ and similarly for $b,c$. On $\mathbb C^2$ take
$$
A=\rho(a)=\begin{pmatrix}i&0\\0&-i\end{pmatrix},
\qquad
D=\rho(b)=\begin{pmatrix}0&1\\-1&0\end{pmatrix},
\qquad
\rho(z)=-I,\quad \rho(c)=AD .
$$
The identities $A^2=D^2=-I$ and $AD=-DA$ verify the defining relations. The two eigenlines of $A$ are exchanged by $D$, so this representation is irreducible. Each noncentral class is an opposite pair. Conjugation by a different generator exchanges the two elements, and conjugation acts trivially on the quotient by $\{1,z\}$.

| Class | Size | Square | $\chi(g)$ | $\chi(g^2)$ |
|---|---:|---|---:|---:|
| $\{1\}$ | 1 | $1$ | 2 | 2 |
| $\{z\}$ | 1 | $1$ | $-2$ | 2 |
| $\{a,-a\}$ | 2 | $z$ | 0 | $-2$ |
| $\{b,-b\}$ | 2 | $z$ | 0 | $-2$ |
| $\{c,-c\}$ | 2 | $z$ | 0 | $-2$ |

The indicator is $(2+2+6\cdot(-2))/8=-1$. Both generator matrices have determinant one, so the alternating determinant form $B(x,y)=x_1y_2-x_2y_1$ is invariant. Its matrix $D$ is invertible. The antilinear map $Jx=D\overline{x}$ commutes with $D$ because $D$ is real. It commutes with $A$ because $\overline A=-A$ and $AD=-DA$. Its square is $-I$.

There is a direct obstruction over $\mathbb R$. If a real plane carried this action, its real operators $A_0,D_0$ would satisfy $A_0^2=D_0^2=-I$ and $A_0D_0=-D_0A_0$. For a nonzero real vector $w$, $(w,A_0w)$ is a real basis since $A_0$ has no real eigenvalues. If $D_0w=pw+qA_0w$, anticommutation gives $D_0A_0w=qw-pA_0w$. Consequently $D_0^2w=(p^2+q^2)w$, incompatible with $D_0^2=-I$. This is the same complex representation used in the [coefficient-field example](13-greens-theorem-and-the-literature-layer.md#13497-realizing-a-character-over-its-coefficient-field-from-one-line), here tested by the square map and real descent.

## Definitions

Let $G$ be a finite group and $V$ a representation with action $\rho$. Its dual action on $V^\vee=\operatorname{Hom}_{\mathbb C}(V,\mathbb C)$ is $(g\lambda)(v)=\lambda(\rho(g^{-1})v)$. We call $V$ **self-dual** if it is $G$-isomorphic to $V^\vee$. A complex bilinear form $B$ is invariant if $B(\rho(g)v,\rho(g)w)=B(v,w)$. Its transpose is $B^{\mathsf T}(v,w)=B(w,v)$. In characteristic zero, symmetry means $B^{\mathsf T}=B$, and alternation is equivalent to $B^{\mathsf T}=-B$.

A **real form** of $V$ is a $G$-stable real subspace $V_0$ for which the canonical map $\mathbb C\otimes_{\mathbb R}V_0\to V$ is an isomorphism, or equivalently $V=V_0\oplus iV_0$ as real spaces. A real basis of $V_0$ is a complex basis of $V$ with real action matrices. Conversely, the real span of a complex basis with real action matrices is a real form.

The **Frobenius–Schur indicator** is
$$
\nu(\chi)=\frac{1}{|G|}\sum_{g\in G}\chi(g^2).
$$
This is a normalized square average. Frobenius reciprocity concerns induction and restriction, and arithmetic Frobenius on a residue field extension raises elements to the cardinality of the base residue field. Here the exponent is always $2$.

## Lemma 1. Dual characters and the space of forms

For irreducible $V$, the character is real-valued exactly when $V\simeq V^\vee$. The space of invariant bilinear forms is zero in the non-self-dual case. In the self-dual case it is a line, and its nonzero elements are nondegenerate and all have the same symmetry.

**Proof.** Average any positive definite Hermitian inner product over $G$ to obtain an invariant one. Each $\rho(g)$ is then unitary, and the trace of its inverse is the conjugate trace. Taking the trace of the transpose on the dual gives
$$
\chi_{V^\vee}(g)=\chi(g^{-1})=\overline{\chi(g)}.
$$
The dual of an irreducible is irreducible because a nonzero proper invariant subspace of the dual would have a nonzero proper invariant annihilator in $V$. If the two characters agree, their pairing $|G|^{-1}\sum_g\chi(g)\chi_{V^\vee}(g^{-1})$ is the self-pairing of $\chi$, equal to one by the published Schur orthogonality theorem. Orthogonality forces the isomorphism. Conversely isomorphic representations have identical characters.

The assignment $B\mapsto(v\mapsto B(v,-))$ is an isomorphism from invariant bilinear forms to $\operatorname{Hom}_G(V,V^\vee)$. Invariance gives $B(\rho(g)v,w)=B(v,\rho(g^{-1})w)$, which is precisely the intertwining equation. A nonzero map between the two irreducibles is injective and surjective by its kernel and image, so the corresponding form is nondegenerate. If one such map exists, composition with its inverse identifies the intertwiner space with $\operatorname{End}_G(V)$. For a commuting endomorphism $T$, take a complex eigenvalue $\lambda$. The nonzero kernel of $T-\lambda I$ is invariant and equals $V$, so $T=\lambda I$. This gives the asserted dimension. The transpose preserves invariant forms and squares to the identity. Its only possible scalars on the line are $1,-1$, giving the two symmetries. $\square$

## Lemma 2. Averaging with the tensor flip

Put $W=V\otimes_{\mathbb C}V$, with $g$ acting by $R(g)=\rho(g)\otimes\rho(g)$, and let $F(v\otimes w)=w\otimes v$. Write $U_+$ and $U_-$ for the $+1$ and $-1$ eigenspaces of $F$ on $W^G$. For any $V$,
$$
\nu(\chi)=\dim U_+-\dim U_-.
$$
The duals of these two spaces are the spaces of invariant symmetric and alternating bilinear forms, respectively.

**Proof.** The average $P=|G|^{-1}\sum_g R(g)$ maps into $W^G$ by left multiplication and reindexing. It fixes $W^G$ pointwise, hence $P^2=P$ and $W=W^G\oplus\ker P$. The flip commutes with each $R(g)$ on pure tensors and therefore commutes with $P$. It preserves both summands. The trace of $FP$ is the trace of $F$ on $W^G$ because $FP$ vanishes on $\ker P$. The involution $F$ splits $W^G$ into its two eigenspaces by $(I+F)/2$ and $(I-F)/2$, yielding the difference of dimensions.

For the trace of one summand take a basis $e_1,\ldots,e_d$ of $V$ and write $\rho(g)e_j=\sum_r a_{rj}e_r$. Then
$$
F R(g)(e_j\otimes e_k)
=\sum_{r,s} a_{rj}a_{sk}\,e_s\otimes e_r.
$$
The coefficient of $e_j\otimes e_k$ is $a_{kj}a_{jk}$. Summing these diagonal coefficients gives
$$
\operatorname{Tr}(F R(g))
=\sum_{j,k}a_{kj}a_{jk}
=\operatorname{Tr}(\rho(g)^2)
=\operatorname{Tr}(\rho(g^2))
=\chi(g^2).
$$
Trace linearity now identifies the trace of $FP$ with the square average.

For the duality claim, a form is a linear functional $\ell_B$ on $W$ given by $\ell_B(v\otimes w)=B(v,w)$. Invariance says $\ell_B R(g)=\ell_B$, hence $\ell_B P=\ell_B$. Conversely every functional $f$ on $W^G$ extends to an invariant functional $fP$, since right reindexing gives $P R(g)=P$. These operations of restriction and extension are inverse. The transpose corresponds to precomposition with $F$. Because $P$ commutes with $F$, a symmetric functional is exactly an extension from $U_+$ that vanishes on $U_-$, and an alternating functional is the corresponding extension from $U_-$. This proves the duality with the specified signs. $\square$

## The theorem and real descent

**Theorem.** If $V$ is irreducible, its indicator is one of $0,1,-1$. More precisely,

| Indicator | Invariant complex bilinear forms | Character and real structure |
|---:|---|---|
| $0$ | Zero space | $V$ is not self-dual and some character value is non-real |
| $1$ | A line of symmetric forms | The character is real-valued and $V$ has a $G$-stable real form |
| $-1$ | A line of alternating forms | The character is real-valued and $V$ has a commuting antilinear $J$ with $J^2=-I$. Its complex dimension is even and it has no real form |

In either line of forms, every nonzero element is nondegenerate.

**Proof.** Lemma 1 determines the form dimensions and Lemma 2 takes their difference. It remains to relate the symmetry to real and quaternionic structures.

First, a real form $V_0$ carries a positive definite $G$-invariant real symmetric form, obtained by averaging any positive definite real symmetric form on $V_0$. Its complex bilinear extension is invariant and symmetric, with the same invertible Gram matrix in a real basis of $V_0$ viewed as a complex basis of $V$. Thus the indicator is $1$ whenever the irreducible has a real form.

For the reverse construction take a nonzero invariant form $B$ with $B(y,x)=\epsilon B(x,y)$, where $\epsilon=1$ or $-1$. Choose an invariant positive definite Hermitian inner product $h$, linear in its first variable. There is a unique map $T$ such that
$$
B(x,y)=h(x,Ty).
$$
Indeed, for fixed $y$ the left side is a linear functional in $x$, and the map $u\mapsto h(-,u)$ is an antilinear bijection to the complex dual by nondegeneracy and finite dimension. Bilinearity makes $T$ antilinear and nondegeneracy makes it invertible. Since $B$ and $h$ are invariant, for all $x,y,g$ one has
$$
h(\rho(g)x,T\rho(g)y)=h(x,Ty)=h(\rho(g)x,\rho(g)Ty),
$$
so $T$ commutes with the action. Its square is complex linear and commutes with $G$, hence $T^2=\lambda I$ by the scalar assertion in Lemma 1. To determine the sign, use
$$
h(Tx,Ty)=B(Tx,y)=\epsilon B(y,Tx)
=\epsilon h(y,T^2x)=\epsilon\overline{\lambda}\,h(y,x).
$$
For $x=y\ne 0$ the two norms are positive, so $\epsilon\overline\lambda$ is a positive real number. Write $\lambda=\epsilon r$ with $r>0$. With $J=r^{-1/2}T$, one has $J^2=\epsilon I$ and $h(Jx,Jy)=h(y,x)$.

If $\epsilon=1$, let $V_0=\{x:Jx=x\}$. It is a $G$-stable real subspace and every $v$ has the decomposition
$$
v=\frac{v+Jv}{2}+i\frac{v-Jv}{2i}.
$$
Both displayed coefficients of $1$ and $i$ are fixed by $J$. Since $J(iw)=-iw$ for $w\in V_0$, their real subspaces intersect only at zero. Hence $V_0$ is a real form.

If $\epsilon=-1$, $J$ is a quaternionic structure. On the underlying real space the operators of multiplication by $i$ and application of $J$ square to $-I$ and anticommute, giving the two generators of the quaternion action commuting with $G$. To see the dimension restriction directly, in a complex basis write $Jv=M\overline v$. Then $M\overline M=-I_d$ for $d=\dim_{\mathbb C} V$, so $|\det M|^2=(-1)^d$. Positivity gives even $d$. A real form would have supplied a symmetric invariant nondegenerate form, which the one-dimensional alternating space excludes. $\square$

## Scope and conventions

**A reducible character.** The trace formula in Lemma 2 still applies. The square average is additive, so for a direct sum of irreducibles with multiplicities $m_j$ it equals $\sum_j m_j\nu(\chi_j)$, an integer. Two trivial lines give $2$. The non-real $C_3$ line and its dual together are the complexification of the real rotation plane of angle $2\pi/3$, and their indicators sum to $0$. Two trivial lines together with the single quaternion plane give $1$, although this sum has no real form. In fact, the $-1$ eigenspace of the central involution $z$ is precisely that quaternion plane. If a real form existed, its conjugation would commute with $z$ and restrict to a real structure on that eigenspace, contrary to the calculation above. A single integer for the character of a sum can thus lose both the size and the type information.

**Other characteristics and the group order.** Over an algebraically closed field of characteristic different from $2$ in which $|G|$ is invertible, the algebraic projection, flip and Schur arguments still give the zero, symmetric and alternating alternatives for irreducibles, with the trace values $0,1,-1$ interpreted in that field. Traces of the two eigenspaces for a general representation record the integer dimension difference through its image in the field. The real-descent proof specifically uses complex conjugation and positivity. In characteristic $2$ the two signs coincide and the flip projections using $1/2$ are unavailable even if $|G|$ is odd. If the characteristic divides $|G|$, the normalized average is undefined. The unnormalized sum $Q=\sum_g R(g)$ satisfies $Q^2=|G|Q$ by reindexing. On every fixed vector it acts by $|G|$, hence by zero in this case. On the trivial module for a cyclic group of order equal to the characteristic it is zero although every vector is fixed.

**Relation to the book's projectors.** The tensor average $P$ is the action of the trivial character's central idempotent on the tensor square. The extra flip makes the trace a difference of two fixed-space dimensions. Ordinary character orthogonality and the averaging projection have the previously established uses in Chapter 13. The square average and real-descent result are classical exposition, with their own proof above.

## Sources and formal reading

Georg Frobenius and Issai Schur, *Über die reellen Darstellungen der endlichen Gruppen* (1906), distinguish the three complex irreducible types in §3, pp. 193–195. The original square-sum identity is equation (4) of §4 on p. 196. [Berlin Academy volume](https://archive.org/details/sitzungsberichte1906deut/page/196/mode/1up)

Jean-Pierre Serre's *Linear Representations of Finite Groups*, English translation by Leonard L. Scott, Springer GTM 42 (1977), §2.1 Proposition 3, pp. 11–12, gives the symmetric- and alternating-square characters. Section 13.2 Theorem 31, pp. 106–108, gives the bilinear-form criteria, Proposition 38, pp. 108–109, gives the irreducible form alternatives, and Proposition 39, p. 109, gives the indicator test. [Serre, course-hosted scan](https://math.mcgill.ca/darmon/courses/23-24/algebra4/Serre.pdf)

**[Lean, read]** At the A2 Mathlib pin, `Representation.card_inv_mul_sum_char_eq_finrank` uses `Representation.isProj_averageMap` for ordinary fixed-space trace. `Representation.char_orthonormal` applies the Hom-pairing formula and the irreducible Schur statements. The tensor action is `Representation.tprod`, constructed by `TensorProduct.map`. The flip is `TensorProduct.comm` specialized to equal factors, and `TensorProduct.map_comp_comm_eq` supplies its map compatibility. A2's `GlobalTheory.charDec` norm-one clause has a direct consumer in the squarefree Harish–Chandra series argument. That use tests ordinary character norm. The proofs of the flip trace and real descent above carry the [Expository] status. [Source record and actual reading ranges](../sources/SOURCES.md#ch13-frobenius-schur-sources)
