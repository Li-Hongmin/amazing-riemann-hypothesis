# Hermitian congruence and singular Schur complements

**[Expository]** This companion to the [Chapter 9 Gram and positivity argument](09-heights-slopes-and-near-orthogonality.md#945-a-positive-semidefinite-bound-for-the-period-rows) proves Sylvester’s law of inertia and the finite-dimensional positive-semidefinite block criterion with a singular pivot. We take the Hermitian spectral theorem as input. The generalized criterion is classical, due to Arthur Albert in pseudoinverse form. [References and declaration map](../sources/SOURCES.md#ch09-singular-schur-sources)

## Motivation

Suppose two families have joint Gram matrix $M$ and the first family has Gram matrix $A$. A linear relation among the first family represents zero, so it must pair to zero with every vector in the second family. For a general Hermitian block matrix
$$
M=\begin{pmatrix}A&B\\B^*&C\end{pmatrix},
$$
the off-diagonal block $B$ can violate that orthogonality. When $A$ is invertible, completing the square absorbs the coupling by solving $AX=B$ with $X=A^{-1}B$. When $A$ is singular, the first question is whether $AX=B$ is solvable. If it is, the remaining energy is a quadratic form on the second block. The change of variables acts by congruence, so we first need to know which spectral information such a change preserves.

## Two blocks with the same pivot

Use column vectors and let $i^2=-1$. Put $v=(1,i)^T$ and $k=(i,1)^T$. They are orthogonal and each has squared norm $2$. The pivot
$$
A=vv^*=\begin{pmatrix}1&-i\\ i&1\end{pmatrix}
$$
sends $v$ to $2v$ and $k$ to zero. The nonzero eigenvalue is $2$ and the orthogonal projection onto its eigenspace is $A/2$. Thus the matrix that inverts $A$ on this eigenspace and vanishes on the other is $A^\dagger=A/4$.

### Coupling to the range

Take
$$
B=\begin{pmatrix}1&i\\i&-1\end{pmatrix}
 =v\begin{pmatrix}1&i\end{pmatrix},
\qquad C=\begin{pmatrix}2&i\\-i&1\end{pmatrix}.
$$
For $y=(y_1,y_2)^T$, put $z=y_1+i y_2$. Expanding the form $q_M(x,y)=(x,y)^*M(x,y)$ gives
$$
q_M(x,y)=|v^*x|^2+2\operatorname{Re}\bigl(\overline{v^*x}\,z\bigr)
 +|z|^2+|y_1|^2=|v^*x+z|^2+|y_1|^2.
$$
The sum of squares exhibits $M=F^*F$ for $F(x,y)=(v^*x+z,y_1)$ and rules out negative directions. Since $\ker(F^*F)=\ker F$, the null conditions are $y_1=0$ and $v^*x=-iy_2$. In the basis $(v,k)$ the latter fixes the coefficient of $v$ to $-iy_2/2$. With $(x,y_1,y_2)$ denoting the two entries of $x$ followed by $y_1,y_2$, we obtain
$$
\ker M=\operatorname{span}\{(k,0,0),\,(-iv/2,0,1)\},\qquad
\operatorname{rank}M=4-2=2.
$$
Each column of $B$ lies in $\mathbb Cv$. Direct multiplication gives
$$
A^\dagger B=B/2,\qquad
B^*A^\dagger B=\begin{pmatrix}1&i\\-i&1\end{pmatrix},\qquad
C-B^*A^\dagger B=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$
The pivot and the remainder each contribute one null direction.

### Coupling to the kernel

Keep $A$ and take $B=k$, $C=(1)$. Since $A^\dagger k=0$, the proposed remainder is the positive scalar $1$. The column $k$ lies in $\ker A$ and is perpendicular to $\operatorname{ran}A=\mathbb Cv$, so $AX=B$ is impossible. The vector $(-k,1)$ has
$$
q_M(-k,1)=0+2\operatorname{Re}(-k^*k)+1=-3.
$$
It is a $-1$ eigenvector since $M(-k,1)=(k,-1)$. In the orthonormal basis $(v/\sqrt{2},0),(k/\sqrt{2},0),(0,1)$ the matrix is
$$
\begin{pmatrix}2&0&0\\0&0&\sqrt{2}\\0&\sqrt{2}&1\end{pmatrix}.
$$
The lower block has characteristic polynomial $\lambda^2-\lambda-2=(\lambda-2)(\lambda+1)$. The full eigenvalues are $2,2,-1$, so the kernel is zero and the rank is $3$. The diagonal blocks $A$ and $C-B^*A^\dagger B$ would together have rank $2$ and no negative direction.

## Definitions

All matrices act on finite-dimensional complex coordinate spaces. Use the conjugate-linear first slot $\langle x,y\rangle=x^*y$, with $H^*$ the conjugate transpose. A matrix $H$ is Hermitian if $H^*=H$. Then $q_H(x)=x^*Hx$ is real. Write $H\succeq0$ if $H$ is Hermitian and $q_H(x)\ge0$ for every $x$. Write $H\succ0$ if the test is strict for every nonzero $x$.

The inertia $\operatorname{In}(H)=(n_+(H),n_-(H),n_0(H))$ counts the positive, negative and zero eigenvalues with multiplicity. Congruence by an invertible $S$ takes $H$ to $S^*HS$, since $q_{S^*HS}(x)=q_H(Sx)$. A similarity takes $H$ to $S^{-1}HS$, the matrix of the same operator in new coordinates. Similarity preserves the characteristic polynomial. Congruence by $S=[2]$ takes $[1]$ to $[4]$, so congruence can change the eigenvalues. A unitary transformation gives both formulas because $S^*=S^{-1}$.

## Sylvester’s law of inertia

**Lemma [Expository].** The maximum dimension of a subspace on which $q_H$ is positive definite is $n_+(H)$. The corresponding maximum for negative definiteness is $n_-(H)$.

**Proof.** The Hermitian spectral theorem gives an orthogonal sum $E_+\oplus E_-\oplus E_0$ of the three sign subspaces. The form is positive on the nonzero vectors of $E_+$ and nonpositive on $E_-\oplus E_0$, by summing eigenvalues times squared coordinate magnitudes. A subspace on which $q_H$ is positive definite therefore meets $E_-\oplus E_0$ only at zero. Orthogonal projection onto $E_+$ is injective on that subspace, so its dimension is at most $\dim E_+$. The subspace $E_+$ attains the bound. Apply the argument to $-H$ to obtain the negative count. $\square$

**Theorem [Expository].** Two Hermitian matrices of the same size are congruent exactly when their inertias agree.

**Proof.** The map $W\mapsto SW$ is a dimension-preserving bijection between positive subspaces for $q_{S^*HS}$ and those for $q_H$. The same map works for negative subspaces. The lemma identifies both sign counts, and subtracting their sum from the matrix size gives the zero count.

Conversely, order the eigenvalues by sign and write $H=U\operatorname{diag}(\lambda_j)U^*$ with $U$ unitary. Let $D$ have diagonal entries $|\lambda_j|^{-1/2}$ when $\lambda_j\ne0$ and $1$ when $\lambda_j=0$. Then $UD$ is invertible and
$$
(UD)^*H(UD)=\operatorname{diag}(I_{n_+},-I_{n_-},0_{n_0}).
$$
If $S^*HS=J=T^*KT$ is the common signed diagonal form, then $K=(ST^{-1})^*H(ST^{-1})$. This proves the classification, including the zero form. $\square$

## The spectral pseudoinverse and the range condition

**Definition [Expository].** For Hermitian $A$, let $A^\dagger$ act by $1/\lambda$ on the eigenspace of each nonzero eigenvalue $\lambda$ and by zero on $\ker A$. The prescription is scalar on each eigenspace, so it is independent of the orthonormal basis used. Both $AA^\dagger$ and $A^\dagger A$ act as identity on the nonzero spectral subspace and zero on its orthogonal complement. Thus
$$
P=AA^\dagger=A^\dagger A,\qquad P=P^*=P^2,\qquad
\operatorname{ran}P=\operatorname{ran}A=(\ker A)^\perp.
$$
The same eigenvalue calculation gives $(A^\dagger)^*=A^\dagger$, $AA^\dagger A=A$, and $A^\dagger AA^\dagger=A^\dagger$. In particular the two products are self-adjoint and the four Moore–Penrose equations hold. For $A\succeq0$ the reciprocals on its range are positive, giving $A^\dagger\succeq0$.

**Lemma [Expository].** The conditions $\operatorname{ran}B\subseteq\operatorname{ran}A$, $PB=B$, and $B^*u=0$ for every $u\in\ker A$ are equivalent. Each is equivalent to solvability of $AX=B$.

**Proof.** The first two conditions are equivalent because $P$ projects onto $\operatorname{ran}A$. The range is $(\ker A)^\perp$, so each column of $B$ is in the range precisely when every $u\in\ker A$ satisfies $u^*B=0$. Any solution of $AX=B$ puts all columns of $B$ in the range. Conversely, $X=A^\dagger B$ gives $AX=PB=B$ and has its columns in $\operatorname{ran}A$. $\square$

**Lemma [Expository].** If $M\succeq0$, then $A\succeq0$ and $B^*$ annihilates $\ker A$.

**Proof.** Testing $(x,0)$ gives $A\succeq0$. For $u\in\ker A$ and $y$ in the second space, write $\alpha=u^*By$. If $\alpha\ne0$, take $x=-t\alpha u$ with $t>0$ real. Then
$$
q_M(x,y)=x^*Ax+2\operatorname{Re}(x^*By)+y^*Cy
        =-2t|\alpha|^2+y^*Cy.
$$
For large $t$ this is negative because the zero-pivot direction has no quadratic cost. Hence $u^*By=0$ for every $y$, which is equivalent to $B^*u=0$. $\square$

## The generalized Schur criterion

**Theorem [Expository].** Let $A=A^*$ act on $\mathbb C^m$, let $C=C^*$ act on $\mathbb C^n$, and let $B:\mathbb C^n\to\mathbb C^m$. Put $R=C-B^*A^\dagger B$, which is Hermitian. Then
$$
M\succeq0\quad\Longleftrightarrow\quad
A\succeq0,\qquad\operatorname{ran}B\subseteq\operatorname{ran}A,\qquad R\succeq0.
$$
Under $A\succeq0$ and the range condition, put $X=A^\dagger B$. The congruence and its inverse change of variables are
$$
T=\begin{pmatrix}I_m&X\\0&I_n\end{pmatrix},\qquad
T^{-1}=\begin{pmatrix}I_m&-X\\0&I_n\end{pmatrix},\qquad
M=T^*\begin{pmatrix}A&0\\0&R\end{pmatrix}T.
$$
The rank and kernel are
$$
\operatorname{rank}M=\operatorname{rank}A+\operatorname{rank}R,\qquad
\ker M=\{(u-Xy,y):u\in\ker A,\ y\in\ker R\}.
$$

**Proof.** The range condition gives $AX=B$, hence $X^*A=B^*$, and $X^*AX=B^*X=B^*A^\dagger B$. Multiplication now yields
$$
T^*\begin{pmatrix}A&0\\0&R\end{pmatrix}T
=\begin{pmatrix}A&AX\\X^*A&R+X^*AX\end{pmatrix}=M.
$$
This says $q_M(x,y)=q_A(x+Xy)+q_R(y)$. If $M\succeq0$, the preceding lemmas first give $A\succeq0$ and the range condition. Test the identity at $x=-Xy$ for every $y$ to get $R\succeq0$. Conversely, under the three displayed conditions each summand is nonnegative.

Both multipliers $T^*$ and $T$ in the identity are invertible, so the rank is that of the block diagonal, the sum of its ranks. A vector is in $\ker M$ exactly when its image under $T$ lies in $\ker A\oplus\ker R$. The map $(u,y)\mapsto(u-Xy,y)$ implements the kernel isomorphism and has inverse $(x,y)\mapsto(x+Xy,y)$. The two nullities add. In the PSD branch the inertia is $(\operatorname{rank}A+\operatorname{rank}R,0,\dim\ker A+\dim\ker R)$. $\square$

## Remarks and boundary cases

- **Gram interpretation.** Write $M=F^*F$ with $F(x,y)=Vx+Wy$. Then $A=V^*V$, $B=V^*W$ and $C=W^*W$. For $u\in\ker A$, $\lVert Vu\rVert^2=0$, hence $u^*B=0$. Since $V^*(W-VX)=B-AX=0$, the vector $VXy$ is the orthogonal projection of $Wy$ onto $\operatorname{ran}V$. Expanding $(W-VX)^*(W-VX)$ and using $AX=B$ gives $R$. It is the Gram form of the residual vectors.
- **Partial minimization.** If $A\succeq0$ and the range condition holds, the minimum over $x$ at fixed $y$ is $y^*Ry$, and precisely $x=-Xy+u$, $u\in\ker A$, attain it. This uses the spectral expansion of $q_A$, whose nonnegative summands vanish together exactly on $\ker A$. If at some $y$ one has $By\notin\operatorname{ran}A$, choose $u\in\ker A$ with $u^*By\ne0$. The scaled test drives the form to $-\infty$ at that $y$.
- **Positive definite and invertible pivots.** For invertible $A$ the range condition is automatic and $A^\dagger=A^{-1}$. In a PSD block matrix an invertible pivot must be positive definite, by its spectrum. This recovers the ordinary PSD equivalence with $A\succ0$. Moreover $M\succ0$ exactly when $A\succ0$ and $R\succ0$, since $T$ is invertible and each diagonal block is tested on its own coordinate space. A negative eigenvalue of $A$ already gives a negative direction of $M$ on $(x,0)$.
- **Zero pivot.** If $A=0$, then $A^\dagger=0$ and the range condition forces $B=0$. The PSD test then reduces to $C\succeq0$, the rank is $\operatorname{rank}C$, and the kernel is $\mathbb C^m\oplus\ker C$.
- **Empty blocks.** When $m=0$, the range condition holds because $B$ maps to the zero space, $R=C$, and $M=C$. When $n=0$, the range condition and remainder test are automatic and $M=A$. When both are empty the rank and nullity are zero. The strict test is vacuous on the zero space.
- **Singular remainder.** A nonzero $y\in\ker R$ contributes the null vector $(-Xy,y)$, linearly independent of all the pivot null vectors $(u,0)$. In the first example $y=(0,1)^T$ gives the second kernel generator. This can occur even with a positive-definite pivot.
- **Scope.** The singular elimination uses $PB=B$. In its absence the upper-right block of $T^*\operatorname{diag}(A,R)T$ is $PB$, while the original upper-right block is $B$. The second example shows how this affects both positivity and rank. The only inertia conclusion from the pseudoinverse formula used here is in the PSD branch.

## Pinned Lean reading

**[Lean, read]** Mathlib defines <code>Matrix.IsHermitian</code> by equality with conjugate transpose. The PSD predicate adds nonnegative quadratic tests. The proof <code>Matrix.PosSemidef.conjTranspose_mul_mul_same</code> changes the tested vector by matrix multiplication. For a square unit, <code>Matrix.IsUnit.posSemidef_star_left_conjugate_iff</code> uses the inverse to recover the original positivity. The unitary diagonal form is supplied by <code>Matrix.IsHermitian.spectral_theorem</code>. [Fixed declarations](../sources/SOURCES.md#ch09-singular-schur-lean)

**[Lean, read]** The ordinary pivot identity <code>Matrix.schur_complement_eq₁₁</code> expands the form with the change $x+A^{-1}By$ under an invertibility instance. The proof <code>Matrix.PosDef.fromBlocks₁₁</code> uses a positive-definite pivot, testing $(-A^{-1}By,y)$ in one direction and adding two nonnegative terms in the other. Its conclusion is a PSD equivalence and permits a singular remainder. In A2, <code>LevelTowerAlt.MuBd.quotNormSq_le</code> uses it on the head block of a positive-definite Gram matrix. The block determinant identity and the positive head determinant then let the consumer bound the normalized determinant by the tail determinant. The published Pick companion uses the ordinary calculation with pivot $1$. [Declaration and consumer map](../sources/SOURCES.md#ch09-singular-schur-lean) · [Finite Nevanlinna–Pick interpolation](14-finite-nevanlinna-pick-interpolation.md)

**[Lean, read]** A2 also proves uniqueness of the positive count when two nondegenerate signed-diagonal presentations are supplied. Its comparison uses a dimension intersection and transports the form along the two given frame changes. [A2 signature comparison](../sources/SOURCES.md#ch09-singular-schur-lean)

The Sylvester proof, the singular PSD criterion with the full range condition, and the singular rank and kernel formulas are classical supplementation **[Expository]**. The fixed-source search did not locate a complete matching singular-pivot theorem. [Read limits and sources](../sources/SOURCES.md#ch09-singular-schur-sources)
