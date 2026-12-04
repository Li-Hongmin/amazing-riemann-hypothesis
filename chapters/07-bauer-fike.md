# Bauer–Fike and the sensitivity of a diagonalizable matrix

## Motivation

Two matrices can have the same eigenvalues and respond very differently to a perturbation. A diagonalization records the old eigenvalues on its diagonal, but the perturbation must also pass through the change of coordinates. If the eigenvectors are nearly parallel, a small perturbation in the original coordinates can be large in eigenvector coordinates.

This finite-spectrum companion to [Chapter 7](07-chains-of-theta-lifts.md#74329-why-fixed-vectors-complement-the-coinvariant-relations) follows the [normal spectral matching](07-hoffman-wielandt.md#the-spectral-perturbation-theorem) and [Jordan chain](07-jordan-chains-and-matrix-exponentials.md) companions. The arguments below are classical proofs supplied here [Expository]. Bauer and Fike's exclusion theorem is the source of the distance estimate. Embree and Trefethen give the pseudospectral formulation. [Sources and proof locations](../sources/SOURCES.md#ch07-bauer-fike-sources)

## An example to compute by hand

Let $0<t<1$ and $s\ge 0$. Set
$$
V_t=\begin{pmatrix}1&1\\t&-t\end{pmatrix},\qquad
V_t^{-1}=\tfrac12\begin{pmatrix}1&t^{-1}\\1&-t^{-1}\end{pmatrix},
\qquad \Lambda_t=\operatorname{diag}(t,-t).
$$
Multiplication gives $V_tV_t^{-1}=I$ and
$$
A_t=V_t\Lambda_t V_t^{-1}=\begin{pmatrix}0&1\\t^2&0\end{pmatrix},
\qquad E_s=\begin{pmatrix}0&0\\s&0\end{pmatrix},
\qquad A_t+E_s=\begin{pmatrix}0&1\\t^2+s&0\end{pmatrix}.
$$
The two columns of $V_t$ approach the same vector as $t$ tends to zero. Also $A_t^\dagger A_t=\operatorname{diag}(t^4,1)$ and $A_t A_t^\dagger=\operatorname{diag}(1,t^4)$, so $A_t$ is nonnormal. Here $\dagger$ denotes conjugate transpose.

The characteristic polynomials are $z^2-t^2$ and $z^2-(t^2+s)$. The old eigenvalues are $\pm t$ and the new eigenvalues are $\pm\sqrt{t^2+s}$. Each new eigenvalue is closest to the old eigenvalue of the same sign, at distance
$$
\Delta(t,s)=\sqrt{t^2+s}-t=\frac{s}{\sqrt{t^2+s}+t}.
$$
Applying $E_s$ to $(x_1,x_2)^{\mathsf T}$ gives $(0,sx_1)^{\mathsf T}$, so its Euclidean operator norm is $s$, attained on the first coordinate vector. Taking $s=3t^2$ gives new eigenvalues $\pm 2t$ and displacement $t$ from each of $\pm t$. Thus displacement divided by perturbation size equals $1/(3t)$ along this family. The theorem will account for the factor of order $t^{-1}$.

## Definitions and the diagonal norm

For $n\ge1$, the Euclidean operator norm is $\|M\|_2=\sup_{\|x\|_2=1}\|Mx\|_2$ on $\mathbb C^n$. Here the vector norm satisfies $\|x\|_2^2=\sum_j|x_j|^2$. Applying $\|Mx\|_2\le\|M\|_2\|x\|_2$ twice gives $\|MN\|_2\le\|M\|_2\|N\|_2$. For an invertible matrix $V$ define $\kappa_2(V)=\|V\|_2\|V^{-1}\|_2$, which is at least one since $I=VV^{-1}$. Unitaries preserve the vector norm, so they also preserve the operator norm when multiplied on either side.

The spectrum $\operatorname{spec}(M)$ consists of the $z\in \mathbb C$ for which $zI-M$ is singular. A square matrix is singular exactly when its kernel contains a nonzero vector. Thus spectral points are eigenvalues, equivalently roots of $det(zI-M)$. In positive dimension the characteristic polynomial is monic of degree $n$, so its set of roots is finite and nonempty. For a finite nonempty set $S\subset \mathbb C$ write $d(z,S)=\min_{\lambda \in S}|z-\lambda|$. For $z$ outside the spectrum, the resolvent is $R_M(z)=(zI-M)^{-1}$.

In the example, $V_t=\sqrt{2}\operatorname{diag}(1,t)Q$, where $Q=2^{-1/2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$ is unitary. Lemma 1 applied to the diagonal factors of $V_t$ and $V_t^{-1}$ gives $\|V_t\|_2=\sqrt2$ and $\|V_t^{-1}\|_2=1/(\sqrt{2}\,t)$.

**Lemma 1 (diagonal norm).** If $D=\operatorname{diag}(d_1,\ldots,d_n)$ and $n\ge1$, then $\|D\|_2=\max_j|d_j|$.

**Proof.** Writing $m=\max_j |d_j|$ gives $\|Dx\|_2^2=\sum_j|d_j|^2|x_j|^2\le m^2\|x\|_2^2$. Choose a coordinate unit vector at an index where the maximum is attained. On this vector the bound is an equality.

**Lemma 2 (resolvent of a diagonalizable matrix).** Let $A=V\Lambda V^{-1}$ with $\Lambda=\operatorname{diag}(\lambda_1,\ldots,\lambda_n)$. If $z\notin\operatorname{spec}(A)$, then
$$
R_A(z)=V\operatorname{diag}\big((z-\lambda_1)^{-1},\ldots,(z-\lambda_n)^{-1}\big)V^{-1},
\qquad
\|R_A(z)\|_2\le\frac{\kappa_2(V)}{d(z,\operatorname{spec}(A))}.
$$

**Proof.** The shift is $zI-A=V(zI-\Lambda)V^{-1}$. It is invertible exactly when every $z-\lambda_j$ is nonzero. On that set, multiplying the displayed inverse by the shift on either side gives $I$. Lemma 1 gives $1/\min_j|z-\lambda_j|$ for the diagonal factor's norm, and submultiplicativity gives the estimate. Repeated eigenvalues repeat coordinates without changing the minimum.

## The distance estimate

**Theorem 3 (Bauer–Fike).** Let $A=V\Lambda V^{-1}$ be a diagonalizable complex $n\times n$ matrix. For any complex $n\times n$ matrix $E$ and every $\mu \in \operatorname{spec}(A+E)$,
$$
\min_{\lambda \in \operatorname{spec}(A)}|\mu-\lambda|\le \kappa_2(V)\|E\|_2.
$$

**Proof.** In positive dimension, a point $\mu$ already in $\operatorname{spec}(A)$ has distance zero. Otherwise take a nonzero vector $x$ satisfying $(A+E)x=\mu x$. For this same vector,
$$
(\mu I-A)x=Ex,\qquad x=R_A(\mu)Ex.
$$
After taking norms and dividing by $\|x\|_2$, Lemma 2 yields
$$
1\le\|R_A(\mu)\|_2\|E\|_2
 \le \frac{\kappa_2(V)\|E\|_2}{d(\mu,\operatorname{spec}(A))}.
$$
The denominator is positive, so multiplication proves the bound. The argument requires neither simple eigenvalues nor a diagonalization of $A+E$. In dimension zero the unique endomorphism is the identity on the zero space, hence every scalar shift is invertible and both spectra are empty. The statement quantified over $\mu$ is vacuous there, with no minimum over an empty set evaluated. [Bauer and Fike](../sources/SOURCES.md#ch07-bauer-fike-sources)

In the example $\kappa_2(V_t)=1/t$. The Bauer–Fike radius is $s/t$, while $\Delta(t,s)\le s/(2t)$. For $s=3t^2$ the radius is $3t$ and the actual displacement is $t$. For fixed $t$ and $s\downarrow0$, $\Delta(t,s)/s$ tends to $1/(2t)$.

The constant belongs to the chosen eigenbasis. For example $V_t'=V_t\operatorname{diag}(c,1)$, $c>0$, diagonalizes the same matrix. Writing $v_1,v_2$ for the columns of $V_t$, one has $\|V_t'\|_2\ge c\|v_1\|_2$ and $\|(V_t')^{-1}\|_2\ge 1/\|v_2\|_2$ by applying the inverse to $v_2$. Since $\|v_1\|_2=\|v_2\|_2$, the condition number can be made at least $c$ by rescaling this one column.

## Spectral exclusion and closed pseudospectra

**Lemma 4 (Neumann sufficient condition).** For any square $A$, any $z$ outside $\operatorname{spec}(A)$, and any $E$ with $\|R_A(z)E\|_2<1$, the shift $zI-(A+E)$ is invertible. Its inverse is
$$
R_{A+E}(z)=\left(\sum_{k=0}^\infty (R_A(z)E)^k\right)R_A(z).
$$

**Proof.** Put $B=R_A(z)E$. For $k\ge1$, $\|B^k\|_2\le\|B\|_2^k$. The sums $S_N=\sum_{k=0}^N B^k$ are Cauchy by the scalar geometric tail and converge in the finite-dimensional matrix space. Multiplying the finite sum on either side by $I-B$ gives $I-B^{N+1}$. The last power tends to zero, and multiplication is continuous by submultiplicativity. The limit is therefore a two-sided inverse of $I-B$. Now
$$
zI-(A+E)=(zI-A)(I-R_A(z)E).
$$
Inverting reverses the order and gives the formula. In particular $\|R_A(z)\|_2\|E\|_2<1$ suffices. For diagonalizable $A$ it follows from $d(z,\operatorname{spec}(A))>\kappa_2(V)\|E\|_2$ in positive dimension. Equality at the boundary supplies no strict Neumann test.

**Definition.** For $\varepsilon \ge0$, use the closed convention
$$
\operatorname{spec}_{\varepsilon}(A)
 =\bigcup_{\|F\|_2\le \varepsilon}\operatorname{spec}(A+F).
$$
For $\varepsilon>0$, this equals $\operatorname{spec}(A)$ together with all exterior $z$ for which $\|R_A(z)\|_2\ge 1/\varepsilon$. Indeed the old spectrum is included by $F=0$, and Lemma 4 excludes every exterior point with $\|R_A(z)\|_2<1/\varepsilon$. For the converse in positive dimension, choose a unit vector $y$ that attains $\|R_A(z)\|_2$, using compactness of the unit sphere. Let $x=R_A(z)y/\|R_A(z)y\|_2$ and $r=(zI-A)x=y/\|R_A(z)\|_2$. The rank-one matrix $F=rx^\dagger$ satisfies $Fx=r$. Cauchy–Schwarz bounds $\|F\|_2$ by $\|r\|_2$, with equality on $x$. Hence $\|F\|_2=1/\|R_A(z)\|_2\le \varepsilon$ and $(A+F)x=zx$. [Embree and Trefethen, p. 583](../sources/SOURCES.md#ch07-bauer-fike-sources)

**Corollary 5 (closed disks).** For the diagonalization in Theorem 3,
$$
\operatorname{spec}_{\varepsilon}(A)\subseteq
\bigcup_{\lambda \in \operatorname{spec}(A)}
\{z\in \mathbb C: |z-\lambda|\le \kappa_2(V)\varepsilon\}.
$$
Indeed, apply Theorem 3 to any $F$ in the defining union. Equivalently, at an exterior point of the disk union in positive dimension Lemmas 2 and 4 exclude every such $F$. For $\varepsilon=0$ both sides reduce to $\operatorname{spec}(A)$. In dimension zero the unique matrix has norm zero, the pseudospectrum and disk union are empty, and the inverse in Lemma 4 is the unique endomorphism. [Embree and Trefethen, Theorem $4_\varepsilon$, p. 585](../sources/SOURCES.md#ch07-bauer-fike-sources)

## The normal comparison

When $A$ is normal, the [orthonormal spectral theorem](07-hoffman-wielandt.md#definitions-and-the-weighted-identity) gives a unitary $V$ and $\kappa_2(V)=1$ in positive dimension. The theorem gives $d(\mu,\operatorname{spec}(A))\le\|E\|_2$ for every $\mu \in \operatorname{spec}(A+E)$.

If $B=A+E$ is also normal, apply the theorem again with base $B$ and perturbation $-E$, since $B-E=A$. This gives $d(\lambda,\operatorname{spec}(B))\le\|E\|_2$ for every $\lambda \in \operatorname{spec}(A)$. The Hausdorff distance between nonempty finite sets $S,T$ is
$$
d_{\mathrm H}(S,T)=\max\big\{\max_{x\in S}d(x,T),\max_{y\in T}d(y,S)\big\}.
$$
The two applications therefore give $d_{\mathrm H}(\operatorname{spec}(A),\operatorname{spec}(B))\le\|E\|_2$. In dimension zero take $d_{\mathrm H}(\varnothing,\varnothing)=0$. When normality is known for $A$ alone, the unitary-basis argument applies in the forward direction. These distances concern sets of distinct eigenvalues. For a permutation of the eigenvalue lists counted with multiplicity, the already proved [Hoffman–Wielandt theorem](07-hoffman-wielandt.md#the-spectral-perturbation-theorem) uses normality of both matrices and bounds the **sum of squared distances** by $\|E\|_F^2$.

For a normal control with the same old spectrum as the example, take $D_t=\operatorname{diag}(t,-t)$ and $F_s=\operatorname{diag}(s,-s)$. The old eigenvalues are $\pm t$, the new ones are $\pm(t+s)$, and their closest distances in both directions are $s=\|F_s\|_2$. In particular with $s=3t^2$ the normal displacement is $3t^2$ and the displacement for $A_t+E_s$ is $t$.

## The defective limit

At $t=0$ the family $A_t$ gives $J=\begin{pmatrix}0&1\\0&0\end{pmatrix}$. Its two eigenvalue slots are both zero, and $\ker J=\mathbb C(1,0)^{\mathsf T}$ has dimension one. There is no invertible eigenbasis $V$, so Theorem 3 cannot be applied. The [published Jordan perturbation calculation](07-hoffman-wielandt.md#multiplicities-empty-matrices-and-other-bounds) gives the roots $\pm \sqrt{s}$ for $J+E_s$ from $z^2-s$. Both are at distance $\sqrt{s}$ from the old spectrum $\{0\}$, while $\|E_s\|_2=s$. The quotient $1/\sqrt{s}$ diverges as $s\downarrow0$. The chain $Je_2=e_1$, $Je_1=0$ explains the missing eigenvector in this limit. [Jordan chains](07-jordan-chains-and-matrix-exponentials.md)

## Reading the fixed formal sources

**[Lean, read]** The pinned Mathlib matrix unit criterion reduces invertibility to the determinant. The characteristic-polynomial spectrum lemma calls that criterion, and the archive's `mem_roots_iff_spec` calls that spectrum lemma to move roots through polynomial evaluation in `roots_aeval`. The Euclidean operator norm is transported from continuous linear maps. Its diagonal norm proof tests coordinate vectors for one inequality and compares sums of squares for the other. The archive's `norm_indefJ_le` calls it on a diagonal of signs. The abstract geometric series supplies `Units.oneSub`, used by `Units.add` and the large-parameter resolvent criterion. [Pinned declarations and calls](../sources/SOURCES.md#ch07-bauer-fike-sources)

**[Lean, read]** The archive's finite `gap` argument consumes the positive eigenvalues and trace sum of a single inverse Gram matrix. The trace gives an eigenvalue at least the average, and the argument then selects an interval avoiding a finite list of logarithms. This is a use of Hermitian spectral data for a fixed Gram matrix. [Archive calls](../sources/SOURCES.md#ch07-bauer-fike-sources)

**[Expository]** Theorem 3, the closed pseudospectral inclusion, and the two-normal set-distance argument are the classical finite-matrix derivations above. The fixed-source search located their components, including declarations naming local resolvent lower-bound interfaces, but no complete arbitrary-diagonalization theorem with $\kappa_2(V)$. The external Atlas comparison implements the one-sided normal-operator theorem with its attained form, and its two-direction corollary has self-adjoint endpoints. None of the Gram calls uses a perturbation theorem. [Scope of the formal sources](../sources/SOURCES.md#ch07-bauer-fike-sources)
