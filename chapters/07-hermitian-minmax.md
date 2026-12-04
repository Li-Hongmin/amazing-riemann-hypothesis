# Hermitian matrices: Courant–Fischer and interlacing

**[Expository]** A Hermitian matrix gives a real quadratic measurement in every complex direction. The smallest and largest measurements recover the bottom and top eigenvalues. To recover a middle eigenvalue, first choose a subspace of prescribed dimension, then let the measurement vary over its directions. The dimension determines which directions the subspace can avoid. This observation also explains why deleting one direction interlaces the spectrum and why adding energy in one direction shifts eigenvalues by at most one place in the ordered list.

This companion uses the Euclidean norm from the [finite-matrix companion](FINITE_MATRIX_RIESZ_THORIN_INTERPOLATION_TEXTBOOK_EN.md) and the orthogonal decomposition used in [the unitary Cesàro companion](UNITARY_CESARO_AVERAGES_AND_FIXED_VECTOR_PROJECTION_TEXTBOOK_EN.md). In applications, a [reversible finite Markov chain](07-reversible-markov-gap.md) provides a Hermitian operator after a change to coordinates weighted by the square root of the stationary law. For a first pass, allow 15 minutes for the examples, 35–45 minutes for the proofs and 20–40 minutes for the exercises and source notes.

## Two examples by hand

Write $x^\ast$ for conjugate transpose. The Rayleigh quotient of a matrix $A$ at $x\ne0$ is the quadratic measurement $x^\ast Ax$ divided by $x^\ast x$. To restrict the operator to a subspace, project each output orthogonally back onto the subspace. This defines the compression. In both examples the perturbation and the original matrix have identical measurements on the indicated subspace.

**Example 1 (a genuinely complex matrix).** Take
$$
A=\begin{pmatrix}2&i\\-i&2\end{pmatrix},
\qquad u=e_1,\qquad W=\mathbb C e_2,\qquad
B=A+uu^\ast=\begin{pmatrix}3&i\\-i&2\end{pmatrix}.
$$
For $x=(a,b)^{\mathsf T}\ne0$ put $s=|a|^2+|b|^2$. Then
$$
R_A(x)=2-\frac{2\operatorname{Im}(\bar a b)}s,\qquad
R_B(x)=2+\frac{|a|^2-2\operatorname{Im}(\bar a b)}s.
$$
The bound $2|\operatorname{Im}(\bar a b)|\le 2|a||b|\le s$ gives the endpoints $1$ and $3$, attained at $(1,i)^{\mathsf T}$ and $(1,-i)^{\mathsf T}$, respectively. Multiplication by $A$ gives these same vectors scaled by $1$ and $3$, and the vectors are orthogonal. On $W$ both quotients are exactly $2$. Although $Ae_2=ie_1+2e_2$, the first term is removed by projection. The compression is the scalar $2$ for both $A$ and $B$.

For the perturbed endpoints, the characteristic equation is $(3-t)(2-t)-1=0$, with roots $\beta_\pm=(5\pm\sqrt5)/2$. The columns $(1,i(3-\beta_\pm))^{\mathsf T}$ are eigenvectors by that equation. Here is a direct Rayleigh check. For $h=(|a|^2-|b|^2)/s$ and $j=-2\operatorname{Im}(\bar a b)/s$, we have $h^2+j^2\le1$. Thus $R_B(x)=5/2+h/2+j$ lies between $5/2-\sqrt5/2$ and $5/2+\sqrt5/2$ by Cauchy–Schwarz. The eigenvectors attain those bounds upon division by their squared norms. Since $2<\sqrt5<3$, the two comparisons are $1<2<3$ for compression of $A$ and $1<\beta_-<3<\beta_+$ for the update. The common scalar $2$ also lies between $\beta_-$ and $\beta_+$.

**Example 2 (a repeated eigenvalue).** Take $A=\operatorname{diag}(1,1,4)$ and $u=e_1+e_3$. For $x=(a,b,c)^{\mathsf T}\ne0$ put $s=|a|^2+|b|^2+|c|^2$. The original quotient is $1+3|c|^2/s$, with minimum $1$ on the plane spanned by $e_1,e_2$ and maximum $4$ on $\mathbb C e_3$. Any plane meets $\operatorname{span}(e_1,e_2)$ in at least a line, so the minimum on every plane is $1$. The maximum on every plane is at least $1$, and the plane $\operatorname{span}(e_1,e_2)$ makes it exactly $1$. These are the two variational descriptions of $\lambda_2=1$ in this example.

Use $W=u^\perp$ and its orthonormal basis $(e_2,w)$, where $w=(e_1-e_3)/\sqrt2$. Since $Aw=(e_1-4e_3)/\sqrt2$ and $e_2^\ast Aw=0$, the compression is diagonal with entries $1,5/2$. For $x=\alpha e_2+\gamma w$ the quotient is
$$
\frac{|\alpha|^2+(5/2)|\gamma|^2}{|\alpha|^2+|\gamma|^2}.
$$
Its endpoints occur on the two displayed basis lines. In particular, the first compressed eigenvalue is forced to equal the two adjacent eigenvalues $1,1$ of $A$. The plane is not invariant since $u^\ast Aw=-3/\sqrt2$.

The perturbed Rayleigh quotient is $1+(3|c|^2+|a+c|^2)/s$. The line $\mathbb C e_2$ still has value $1$. On the orthogonal plane $\operatorname{span}(e_1,e_3)$ the matrix of the quadratic measurement is $\begin{pmatrix}2&1\\1&5\end{pmatrix}$. There the quotient equals
$$
\frac72-\frac32\frac{|a|^2-|c|^2}{|a|^2+|c|^2}
       +\frac{2\operatorname{Re}(\bar a c)}{|a|^2+|c|^2}.
$$
The sum of the squares of the two fractions, before the coefficient $-3/2$, is at most one. Cauchy–Schwarz gives the two bounds $\eta_\pm=(7\pm\sqrt{13})/2$. To see attainment, set $(a,c)=(1,\eta_\pm-2)$ and multiply by the displayed block, using $(2-\eta_\pm)(5-\eta_\pm)=1$. The two directions are orthogonal because $(\eta_--2)(\eta_+-2)=-1$. Since $1<\eta_-<5/2<4<\eta_+$, the full minimum is $1$ and the full maximum is $\eta_+$ by taking weighted averages over the line and block. Every plane meets the block plane, on which the quotient is at least $\eta_-$. The span of $e_2$ and the block direction for $\eta_-$ attains maximum $\eta_-$, giving the middle perturbed min–max value. This span has dimension two, so every test plane for max–min intersects it. The intersecting direction has quotient at most $\eta_-$, and the block plane attains minimum $\eta_-$. Thus both tests give the same middle value. The two compressions coincide because the added form $|a+c|^2$ vanishes on $W$. The compression and update chains are
$$
1\le 1\le 1\le 5/2\le 4,\qquad
1\le 1\le 1\le\eta_-\le 4\le\eta_+ .
$$

## Definitions and two lemmas

Use the inner product $\langle x,y\rangle=x^\ast y$, conjugate linear in the first argument, and the Euclidean norm $\|x\|_2=(x^\ast x)^{1/2}$. An $n\times n$ matrix is **Hermitian** if $A^\ast=A$. Then $\overline{x^\ast Ax}=x^\ast A^\ast x=x^\ast Ax$. On $x\ne0$, $R_A(x)=x^\ast Ax/(x^\ast x)$ is unchanged by nonzero complex rescaling. The induced operator norm is $\|E\|_{\mathrm{op}}=\sup_{\|x\|_2\le1}\|Ex\|_2$. For Hermitian $A,B$ write $A\preceq B$ when $x^\ast(B-A)x\ge0$ for every $x$. In particular $0\preceq B-A$ means that the difference is positive semidefinite.

The finite-dimensional spectral theorem supplies an orthonormal eigenbasis $(v_1,\ldots,v_n)$ for $A$. Throughout we use **ascending order with algebraic multiplicity**
$$
\lambda_1(A)\le\cdots\le\lambda_n(A),\qquad Av_j=\lambda_j(A)v_j.
$$
Indeed, in the orthonormal basis the characteristic polynomial is $\prod_j(t-\lambda_j(A))$. A repeated value gets one slot per basis vector in its eigenspace. All dimensions below are complex dimensions.

**Lemma 1 (Rayleigh quotient in eigenvector coordinates).** For $x=\sum_j c_jv_j\ne0$,
$$
R_A(x)=\frac{\sum_j\lambda_j(A)|c_j|^2}{\sum_j|c_j|^2}.
$$
In the subspace $L_k=\operatorname{span}(v_1,\ldots,v_k)$ this quotient is at most $\lambda_k(A)$. In $U_k=\operatorname{span}(v_k,\ldots,v_n)$ it is at least $\lambda_k(A)$.

**Proof.** In both $x^\ast x$ and $x^\ast Ax$ all off-diagonal terms vanish by orthogonality. The remaining quotient is a weighted average with nonnegative weights of sum one. The support of the coefficients gives the two inequalities. The direction $v_k$ belongs to both spaces and gives equality. In either bound, the weighted-average identity gives equality precisely when every nonzero coefficient has eigenvalue $\lambda_k(A)$.

**Lemma 2 (dimension of an intersection).** If $S,T\subseteq\mathbb C^n$ are subspaces, $\dim(S\cap T)\ge\dim S+\dim T-n$.

**Proof.** The sum map $S\oplus T\to\mathbb C^n$, $(s,t)\mapsto s+t$, has image $S+T$ and kernel $\{(w,-w):w\in S\cap T\}$. Rank–nullity gives the formula with $\dim(S+T)$ in place of $n$ and equality. The inequality follows because $\dim(S+T)\le n$.

## The two Courant–Fischer formulas

**Theorem 3.** For each $1\le k\le n$,
$$
\lambda_k(A)=
\min_{\dim S=k}\ \max_{\substack{x\in S\\\|x\|_2=1}} R_A(x)
=
\max_{\dim T=n-k+1}\ \min_{\substack{x\in T\\\|x\|_2=1}} R_A(x).
$$

**Proof of the min–max formula.** Each inner maximum exists by continuity on the nonempty compact sphere of its finite-dimensional subspace. For every $k$-plane $S$, Lemma 2 gives $\dim(S\cap U_k)\ge k+(n-k+1)-n=1$. Normalize a nonzero vector in that intersection. Lemma 1 gives a value at least $\lambda_k(A)$, so the maximum on $S$ is at least $\lambda_k(A)$. The particular choice $S=L_k$ has maximum exactly $\lambda_k(A)$ by Lemma 1, with witness $v_k$. This also proves attainment of the outer minimum.

**Proof of the max–min formula.** Each inner minimum exists by the same sphere argument. For every $(n-k+1)$-plane $T$, the dimension sum with $L_k$ is $n+1$. A unit vector in $T\cap L_k$ has quotient at most $\lambda_k(A)$. Thus the minimum on $T$ is at most $\lambda_k(A)$. Taking $T=U_k$ gives minimum exactly $\lambda_k(A)$, again at $v_k$, proving attainment of the outer maximum.

**Remark.** For $k=1$, the min–max runs over lines and the max–min uses the whole space. For $k=n$, the roles are reversed. Repeated eigenvalues leave the dimension argument intact, even when $k$ splits a multiple eigenspace. One can choose any orthonormal basis inside that eigenspace and both proofs still work. The proof is the classical dimension-intersection argument. [Tao, §1.3.2, Theorem 1.3.2 and Remark 1.3.3, p. 42](../sources/SOURCES.md#ch07-hermitian-minmax-sources)

**Corollary 4 (monotonicity).** If $A\preceq B$, then $\lambda_k(A)\le\lambda_k(B)$ for all $1\le k\le n$.

**Proof.** The quotient inequality holds pointwise on every unit sphere. Inner maxima preserve it, and so do the outer minima over the same family of $k$-planes. The max–min formula gives the same comparison by taking inner minima and then outer maxima.

## Compression and Cauchy interlacing

For a subspace $W$ of dimension $m$, let $P_W$ be the orthogonal projection onto $W$ and let $A_W:W\to W$ be $A_W x=P_WAx$. If $(w_1,\ldots,w_m)$ is an orthonormal basis of $W$, then $P_W y=\sum_j w_j(w_j^\ast y)$. The residual is orthogonal to each $w_j$, giving the decomposition $\mathbb C^n=W\oplus W^\perp$. The matrix of $A_W$ in that basis is $Q^\ast A Q$, where $Q$ has columns $w_j$ and $Q^\ast Q=I_m$. For $x,y\in W$, $x^\ast P_WAy=x^\ast Ay=(Ax)^\ast y=(P_WAx)^\ast y$. This proves Hermiticity on $W$ and, with $y=x$, gives $R_{A_W}(x)=R_A(x)$ on $W\setminus\{0\}$. If $W$ is spanned by a subset of the standard coordinate vectors, $Q^\ast A Q$ keeps exactly the rows and columns with indices in that same subset. This is a principal submatrix. Any $W$ can be made a coordinate subspace by extending its orthonormal basis with a basis of $W^\perp$.

**Theorem 5.** Let $r=n-m$. For $1\le k\le m$ let $\mu_k=\lambda_k(A_W)$ in ascending order. Then
$$
\lambda_k(A)\le\mu_k\le\lambda_{k+r}(A).
$$
For $r=1$ this reads $\lambda_k(A)\le\mu_k\le\lambda_{k+1}(A)$ for every $1\le k<n$.

**Proof.** Apply min–max in $W$. On each test $k$-plane the Rayleigh quotient is the same as for $A$, and minimizing over $k$-planes contained in $W$ gives a value at least the minimum over all $k$-planes of $\mathbb C^n$. This is the lower bound. For the upper bound, apply max–min in $W$. Its test planes have dimension $m-k+1=n-(k+r)+1$. Maximizing their minima over planes contained in $W$ gives a value at most the maximum over all planes of that dimension in $\mathbb C^n$, namely $\lambda_{k+r}(A)$. This uses the dimension of the test planes in both ambient spaces and requires no invariance of $W$ under $A$. [Tao, §1.3.5, Exercise 1.3.14, p. 50, for the codimension-one principal case](../sources/SOURCES.md#ch07-hermitian-minmax-sources)

**Boundary and equality.** For $W=\mathbb C^n$ both bounds are equalities. For $W=\{0\}$ there are no compressed eigenvalues. In codimension one this occurs exactly when $n=1$. For $n=0$ there is no codimension-one subspace. Whenever the two endpoints of an interlacing interval coincide, its compressed eigenvalue is forced. If a hyperplane is the orthogonal complement of a unit eigenvector, it is invariant because $(Av)^\ast x=0$ there for the excluded vector $v$. Extend $v$ to an orthonormal eigenbasis by choosing bases inside the eigenspaces. The compressed list then removes one occurrence of the excluded eigenvalue.

## Positive rank-one updates and general low rank

**Theorem 6.** For $u\in\mathbb C^n$ put $B=A+uu^\ast$. For every $1\le k\le n$, $\lambda_k(A)\le\lambda_k(B)$. For every $1\le k<n$,
$$
\lambda_k(B)\le\lambda_{k+1}(A).
$$

**Proof.** Since $x^\ast uu^\ast x=|u^\ast x|^2$, we have $A\preceq B$ and the lower bounds follow from Corollary 4. If $u=0$, then $B=A$ and the upper bounds follow from the original ordering. If $u\ne0$, the range of $uu^\ast$ is exactly the line spanned by $u$, since $uu^\ast u=\|u\|_2^2u$. Its kernel is $W=u^\perp$, of dimension $n-1$ by the nonzero functional $u^\ast$. The compressions of $A$ and $B$ to $W$ agree, since the update vanishes on all of $W$. Let $\mu_k$ be the common compressed value. Applying Theorem 5 once to each ambient matrix yields $\lambda_k(B)\le\mu_k\le\lambda_{k+1}(A)$.

The same upper bound follows directly by intersecting $W$ with the span of the first $k+1$ eigenvectors of $A$. Lemma 2 gives dimension at least $(n-1)+(k+1)-n=k$. Choose any $k$-plane in the intersection by retaining $k$ vectors from a basis. On this plane the quotient of $B$ equals that of $A$ and is at most $\lambda_{k+1}(A)$. Min–max for $B$ concludes. [Higham, “Eigenvalue Inequalities for Hermitian Matrices,” rank-one discussion following (4)](../sources/SOURCES.md#ch07-hermitian-minmax-sources)

**Remark.** The theorem keeps $n$ eigenvalues on both sides and compares each to the original value with the same index, then to its successor when one exists. For $k=n$ there is no successor. For instance if $u=t v_n$, with $v_n$ a unit top eigenvector, $uu^\ast$ adds $|t|^2$ on that line and vanishes on its orthogonal complement, so $\lambda_n(B)=\lambda_n(A)+|t|^2$. Positivity determines the direction of all the shifts. Choosing $u$ in a repeated eigenspace leaves every vector in that eigenspace orthogonal to $u$ unchanged, and costs at most one dimension there.

**Proposition 7 (general Hermitian rank bound).** If $E=E^\ast$ has rank at most $r$, with $0\le r\le n$, then
$$
\lambda_k(A+E)\le\lambda_{k+r}(A)\quad(1\le k\le n-r),\qquad
\lambda_{k-r}(A)\le\lambda_k(A+E)\quad(r<k\le n).
$$
More precisely, if $E$ has $p$ positive and $q$ negative eigenvalues counted with multiplicity, the upper shift can be taken to be $p$ and the lower shift $q$, on their respective index ranges.

**Proof.** Rank–nullity gives $\dim\ker E\ge n-r$. Its intersection with the span of the first $k+r$ eigenvectors of $A$ has dimension at least $k$. On a $k$-plane there the quotient of $A+E$ equals that of $A$ and is at most $\lambda_{k+r}(A)$. This gives the upper bound by min–max. Interchanging $A+E$ and $A$ and using $-E$ gives the lower bound, with $k-r$ as the test index for that upper-bound application.

For the refined upper bound, take the orthogonal complement of the positive eigenspaces of $E$. This has dimension $n-p$, and Lemma 1 applied to $E$ gives $x^\ast Ex\le0$ on it by the signs of the remaining eigenvalues. Intersect this space with the first $k+p$ eigenvectors' span for $A$. Lemma 2 gives a $k$-plane as before, now with $R_{A+E}\le R_A\le\lambda_{k+p}(A)$. Swap the matrices and use the positive eigenvalue count $q$ for $-E$ to obtain the refined lower bound. The signs are necessary for any same-index direction: take $A=0$ in dimension two, and use $E=\operatorname{diag}(1,0)$ or $E=\operatorname{diag}(-1,0)$. The first increases the top eigenvalue and the second decreases the bottom one. Neither sign follows just from a rank budget. [Higham, discussion of inertia and low rank following (4)](../sources/SOURCES.md#ch07-hermitian-minmax-sources)

## Perturbation in operator norm

**Theorem 8.** For Hermitian $A,E$ and every $1\le k\le n$,
$$
|\lambda_k(A+E)-\lambda_k(A)|\le \|E\|_{\mathrm{op}}.
$$

**Proof.** Put $\delta=\|E\|_{\mathrm{op}}$. Cauchy–Schwarz and the defining operator norm bound give $|x^\ast Ex|\le\|x\|_2\|Ex\|_2\le\delta\|x\|_2^2$. Hermiticity makes $x^\ast Ex$ real. Hence for every nonzero $x$, $R_A(x)-\delta\le R_{A+E}(x)\le R_A(x)+\delta$. For each $k$-plane these inequalities hold for the inner maxima, with the constants unchanged, and taking outer minima over all $k$-planes proves the claim. In particular the matrix norm here is the one induced by the Euclidean norm, and the result matches ordered eigenvalues even across a collision. For $n\ge1$, $E=tI$ with real $t$ has $\|E\|_{\mathrm{op}}=|t|$ and shifts every eigenvalue by exactly $t$, so the constant one is sharp. For a rank-one update the bound is $\|u\|_2^2$, by Cauchy–Schwarz in $uu^\ast x=u(u^\ast x)$ and equality on the line of $u$ when $u\ne0$. [Tao, §1.3.3, equation (1.64), p. 45](../sources/SOURCES.md#ch07-hermitian-minmax-sources)

**Boundary dimensions.** For $n=0$, the eigenvalue list is empty, the update is zero, the operator norm is zero by the unit-ball definition and all indexed claims are vacuous. There is no Rayleigh quotient to evaluate. For $n=1$, $A=[a]$ and $E=[e]$ with $a,e\in\mathbb R$. Both formulas give $a$ on the only nonzero subspace, the compression to a hyperplane has an empty list, and the single updated eigenvalue is $a+|u|^2$. The general perturbation inequality is equality $|(a+e)-a|=|e|$.

**Why Hermiticity matters.** Take $N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$. Its two eigenvalues are real and both zero, yet $R_N(a,b)=\bar a b/(|a|^2+|b|^2)$ takes the value $i/2$ at $(1,i)^{\mathsf T}$. Even taking real parts gives extremes $-1/2,1/2$, by $2|a||b|\le |a|^2+|b|^2$ and equality at $(1,\pm1)^{\mathsf T}$. Compression to $\mathbb C(1,1)^{\mathsf T}$ has sole eigenvalue $1/2$, outside $[0,0]$. Adding $uu^\ast$ with $u=(1,i)^{\mathsf T}$ gives characteristic equation $(t-1)^2=1+i$, so a real ordered list is unavailable. Even an example with real spectra before and after perturbation violates the norm bound. Take $E=\begin{pmatrix}0&s\\s&0\end{pmatrix}$ with $s>0$. It has norm $s$ since $\|Ex\|_2=s\|x\|_2$. The characteristic polynomial of $N+E$ is $t^2-s(1+s)$, and the two displacements from zero have magnitude $\sqrt{s(1+s)}>s$.

## Exercises with answers

1. **The other sign.** For $C=A-uu^\ast$, derive the analogue of Theorem 6.

   **Answer.** Regard $A$ as the positive update of $C$. For $1\le k\le n$, $\lambda_k(C)\le\lambda_k(A)$, and for $2\le k\le n$, $\lambda_{k-1}(A)\le\lambda_k(C)$.
2. **Multiplicity under a hyperplane.** If $\lambda$ occurs in $A$ on the consecutive indices $j,\ldots,j+d-1$, how many copies must occur in an arbitrary hyperplane compression?

   **Answer.** At least $d-1$. For $k=j,\ldots,j+d-2$, the interval $[\lambda_k(A),\lambda_{k+1}(A)]$ is the singleton $\{\lambda\}$. Equivalently, the eigenspace meets the hyperplane in dimension at least $d-1$, and every vector in the intersection is still an eigenvector after projection.
3. **Reversible transition.** Let a row-stochastic matrix $P$ have a strictly positive stationary law $\pi$ satisfying $\pi_iP_{ij}=\pi_jP_{ji}$. For $n\ge2$ show how to find the second largest eigenvalue from the mean-zero subspace, when the chain is irreducible.

   **Answer.** Put $D=\operatorname{diag}(\sqrt{\pi_i})$. Detailed balance gives $DPD^{-1}$ real symmetric, and $D\mathbf 1$ is its unit eigenvector for $1$. The row-stochastic $\ell^\infty$ contraction bounds all eigenvalue moduli by one. Irreducibility makes the fixed space one-dimensional by the finite-chain maximum principle. Its orthogonal complement is invariant by Hermiticity and consists exactly of columns of the form $Df$ with $\sum_i\pi_i f_i=0$. Removing that top eigenvector and maximizing the quotient on the complement therefore gives $\lambda_{n-1}(DPD^{-1})$, equivalently the maximum of $\langle f,Pf\rangle_\pi/\langle f,f\rangle_\pi$ over nonzero mean-zero $f$. [Finite-chain maximum principle](07-finite-markov-chains.md#definitions-and-the-transition-graph) · [Reversible gap](07-reversible-markov-gap.md)

## Reading the fixed sources

**[Lean, read] The basis and its consumers.** The pinned Mathlib <code>Matrix.IsHermitian</code> is the equality with the conjugate transpose. <code>Matrix.isSymmetric_toEuclideanLin_iff</code> transports it to the symmetric Euclidean linear map. In the linear-map spectral proof the orthogonal complement of the sum of eigenspaces is invariant and has no eigenvalues. A nontrivial finite-dimensional symmetric restriction would have an eigenvalue from the global Rayleigh maximum on a compact sphere, so the complement is trivial. An orthonormal basis on each summand is collected into a subordinate basis. The sort permutation and index reversal give a decreasing <code>Fin</code> list and order the basis consistently. The matrix-level <code>eigenvalues₀</code> retains that order, and <code>eigenvalues</code> and <code>eigenvectorBasis</code> reindex to the matrix index type. The public <code>mulVec_eigenvectorBasis</code> consumes the same indexed basis and eigenvalues. The unitary diagonalization checks the two sides on coordinate basis vectors, and the characteristic polynomial recovers the multiset with multiplicity. For this chapter's ascending order reverse the canonical decreasing list, with $\lambda_k$ corresponding to zero-based index $n-k$. [Pinned declaration map](../sources/SOURCES.md#ch07-hermitian-minmax-sources)

**[Lean, read] Projection and the two local archive uses.** The fixed Mathlib <code>Submodule.orthogonalProjectionOnto</code> projects along the orthogonal complement and lands in the subspace subtype. Its ambient version is <code>starProjection</code>. The fixed-space theorem used in the Markov source graph consumes the subtype projection. In the [Chapter 7 parent section](07-chains-of-theta-lifts.md#74329-why-fixed-vectors-complement-the-coinvariant-relations), A2's <code>fixedProj</code> instead uses the algebraic complement by the relation span. The cell proof calls the projection characterization to identify a second average as the fixed representative of the first, then applies the kernel criterion to prove that representative is zero. A separate existing finite-matrix example in A2 constructs a Hermitian <code>pmat</code> by pairing entries with their conjugates, takes <code>pev</code> from the matrix eigenvalues and actually calls Mathlib's <code>spectral_theorem</code> in the elementary matrix factorization used by <code>pmat_mul_evU</code>. [Pinned declaration map](../sources/SOURCES.md#ch07-hermitian-minmax-sources)

**[Expository] Scope of the classical proofs.** The fixed-source reading supplies the orthonormal spectral coordinates, the global Rayleigh extremum machinery and the projection facts used for comparison. The full dimension-constrained Courant–Fischer formulas, compression and update interlacing, and ordered norm bound are classical proofs given above. The scoped search at the archive's pin located no dedicated declarations assembling those results. The chapter makes no formalization, kernel replay or A2/Main reachability claim for these proofs. [Literature and source locators](../sources/SOURCES.md#ch07-hermitian-minmax-sources)
