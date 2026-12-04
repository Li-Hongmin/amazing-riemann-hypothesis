# Eckart–Young and truncated singular value decomposition

A matrix $A$ sends different unit input vectors to outputs of different lengths. Suppose we can use only $r$ independent input directions to approximate it. The Euclidean operator norm measures the worst error on a unit input. The squared Frobenius norm measures the total squared error on an orthonormal input basis. The same truncation minimizes both errors.

This [Expository] companion uses the Gram eigenbasis behind the [rectangular SVD source reading](07-davis-kahan.md#the-fixed-sources-and-the-gram-application), the [Hermitian spectral and Courant–Fischer companion](07-hermitian-minmax.md), and the [Ky Fan trace principle in the Schur–Horn companion](07-schur-horn.md#majorization-and-the-projection-trace). Its two lower bounds explain what the rank constraint costs on the original matrix.

## A rational three-by-two example

Take
$$
A=\frac15\begin{pmatrix}9&12\\12&16\\-8&6\end{pmatrix},
\qquad
A^\ast A=\frac1{25}\begin{pmatrix}289&252\\252&436\end{pmatrix}.
$$
Multiplying the Gram matrix by $v_1=(3,4)^\mathsf{T}/5$ and $v_2=(-4,3)^\mathsf{T}/5$ gives $25v_1$ and $4v_2$. These vectors are orthonormal. Multiplying by $A$ gives $Av_1=(3,4,0)^\mathsf{T}$ and $Av_2=(0,0,2)^\mathsf{T}$. Normalize these images to make the first two columns of $U$ and complete them by $(4,-3,0)^\mathsf{T}/5$. The full SVD is $A=U\Sigma V^\ast$ with
$$
U=\frac15\begin{pmatrix}3&0&4\\4&0&-3\\0&5&0\end{pmatrix},
\qquad
\Sigma=\begin{pmatrix}5&0\\0&2\\0&0\end{pmatrix},
\qquad
V=\frac15\begin{pmatrix}3&-4\\4&3\end{pmatrix}.
$$
Keeping just the term from $v_1$ gives
$$
A_1=\frac15\begin{pmatrix}9&12\\12&16\\0&0\end{pmatrix},
\qquad
A-A_1=\frac15\begin{pmatrix}0&0\\0&0\\-8&6\end{pmatrix}.
$$
The last row has Euclidean length $2$. By Cauchy–Schwarz the residual has operator norm $2$, attained on $v_2$, and its squared Frobenius norm is $(64+36)/25=4$. The theorem below proves that every rank-at-most-one approximation has at least these errors.

## Definitions and spectral coordinates

Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, and write $A^\ast$ for the adjoint of $A\in\mathbb K^{m\times n}$. Set $p=\min(m,n)$. Write the singular values in decreasing order, $\sigma_1\ge\cdots\ge\sigma_p\ge0$, and set $\sigma_j=0$ for $j>p$. In full singular coordinates the right basis is $(v_j)_{j=1}^n$, the left basis is $(u_j)_{j=1}^m$, and
$$
A=\sum_{j=1}^p \sigma_j u_jv_j^\ast,\qquad
A^\ast A v_j=\sigma_j^2 v_j\quad(1\le j\le n).
$$
The rectangular SVD follows from the Hermitian spectral theorem as in the pinned source reading. Diagonalize the positive semidefinite Gram matrix $A^\ast A$. The images of the eigenvectors with positive eigenvalues are mutually orthogonal, since $(Av_i)^\ast(Av_j)=v_i^\ast A^\ast A v_j$. Dividing each such image by its positive length $\sigma_j$ gives the corresponding $u_j$. An eigenvector with eigenvalue zero maps to zero, and an orthonormal completion supplies the remaining left vectors. The number of positive singular values is $\operatorname{rank}A$, since the images of the right basis span the range. The real symmetric spectral theorem gives real bases when $A$ is real.

For $0\le r\le p$ define
$$
A_r=\sum_{j=1}^r\sigma_j u_jv_j^\ast=A P_r,
\qquad
P_r=\sum_{j=1}^r v_jv_j^\ast .
$$
Here $P_r$ is the orthogonal projection onto the span of the first $r$ right singular vectors, and $A_r$ has rank at most $r$. Empty sums have value zero. For a matrix $C$ of the same size let
$$
\|C\|_{\mathrm{op}}=\max_{\|x\|_2\le1}\|Cx\|_2,\qquad
\|C\|_F^2=\sum_{i=1}^m\sum_{j=1}^n|C_{ij}|^2
=\operatorname{tr}(C^\ast C).
$$
The trace identity follows by expanding the diagonal entries. For any orthonormal input basis $(w_j)_{j=1}^n$, trace invariance also gives $\|C\|_F^2=\sum_j\|C w_j\|_2^2$. The unit ball convention gives operator norm zero even for a zero-dimensional domain.

## Two lemmas for the Frobenius error

**Lemma 1 (projection onto the row space).** For $B\in\mathbb K^{m\times n}$ let $S=\operatorname{ran}B^\ast=(\ker B)^\perp$ and let $P$ be its orthogonal projection. In complex coordinates $S$ is spanned by the adjoints of the rows. Then
$$
\|A-B\|_F^2=\|AP-B\|_F^2+\|A(I-P)\|_F^2,\qquad
\|A(I-P)\|_F^2=\|A\|_F^2-\operatorname{tr}(P A^\ast A).
$$

**Proof.** A vector is orthogonal to $\operatorname{ran}B^\ast$ exactly when its image under $B$ vanishes, by the adjoint identity. Thus $B=BP$ and $\dim S=\operatorname{rank}B$ by rank–nullity. In an input basis formed from orthonormal bases of $S$ and $S^\perp$, $A-B$ agrees with $AP-B$ on $S$ and with $A(I-P)$ on $S^\perp$. Each of these two summands vanishes on the other subspace. Summing their squared output lengths gives the first identity. Applying the same orthogonal split to $A$ gives $\|A\|_F^2=\|AP\|_F^2+\|A(I-P)\|_F^2$. Cyclicity of trace and $P^2=P=P^\ast$ give $\|AP\|_F^2=\operatorname{tr}(P A^\ast A P)=\operatorname{tr}(P A^\ast A)$. In particular, any approximation whose adjoint range is contained in a given $S$ has squared error at least $\|A(I-P)\|_F^2$, with equality exactly for $AP$.

**Lemma 2 (Ky Fan's trace bound with an upper rank budget).** Let $H$ be positive semidefinite with eigenvalues $\lambda_1\ge\cdots\ge\lambda_n\ge0$ and orthonormal eigenvectors $v_j$. If $P$ is an orthogonal projection of rank $k\le r$ and $1\le r<n$, then
$$
\operatorname{tr}(PH)\le\sum_{j=1}^r\lambda_j.
$$
When $\lambda_r>\lambda_{r+1}$ equality forces $P$ to be the projection onto $\operatorname{span}(v_1,\ldots,v_r)$.

**Proof.** Use the diagonal weights from the fixed-rank Ky Fan argument. Here $w_j=\|Pv_j\|_2^2=v_j^\ast Pv_j$ lies in $[0,1]$ by orthogonal Pythagoras, $\sum_j w_j=\operatorname{tr}P=k$, and $\operatorname{tr}(PH)=\sum_j\lambda_j w_j$. With $b=\lambda_{r+1}$ the difference can be written as
$$
\sum_{j=1}^r\lambda_j-\operatorname{tr}(PH)
=\sum_{j=1}^r(\lambda_j-b)(1-w_j)
 +\sum_{j=r+1}^n(b-\lambda_j)w_j+b(r-k).
$$
The last term accounts for unused rank. Every term is nonnegative. Under a strict gap the first sum vanishes only if each of the first $r$ weights is $1$. Orthogonal Pythagoras then gives $Pv_j=v_j$ for those $j$. Since the range of $P$ has dimension at most $r$, it must equal their span. Conversely that projection reaches the bound. [Ky Fan's theorem and historical sources](../sources/SOURCES.md#ch07-eckart-young-sources)

## The best rank-r residual

**Theorem 3 (Eckart–Young in the Frobenius and Euclidean operator norms).** With $A$, $r$, and the zero extension above, the truncation $A_r$ attains both minima
$$
\min_{\operatorname{rank}B\le r}\|A-B\|_{\mathrm{op}}=\sigma_{r+1},
\qquad
\min_{\operatorname{rank}B\le r}\|A-B\|_F^2=\sum_{j=r+1}^p\sigma_j^2 .
$$

**Proof of attainment.** The residual sends $v_j$ to $\sigma_j u_j$ for $r<j\le p$ and vanishes on the other right basis vectors. The squared length of its output on $x=\sum_j c_jv_j$ is $\sum_{r<j\le p}\sigma_j^2|c_j|^2$. On the unit ball this is at most $\sigma_{r+1}^2$. If $r<p$, choose $x=v_{r+1}$ for equality. At $r=p$ the residual vanishes. Summing squared output lengths over the right basis gives the claimed squared Frobenius norm.

**Operator lower bound.** For $r<p$ let $E=\operatorname{span}(v_1,\ldots,v_{r+1})$. The restriction of $B$ to $E$ has rank at most $r$, while $E$ has dimension $r+1$. Hence $E\cap\ker B$ contains a unit vector $x=\sum_{j=1}^{r+1}c_jv_j$. Its coefficients satisfy $\sum_{j=1}^{r+1}|c_j|^2=1$, so
$$
\|(A-B)x\|_2^2=\|Ax\|_2^2
=\sum_{j=1}^{r+1}\sigma_j^2|c_j|^2\ge\sigma_{r+1}^2 .
$$
Taking the operator norm proves the lower bound. At full budget the lower bound is zero.

**Frobenius lower bound.** Let $P$ project onto $S=\operatorname{ran}B^\ast$. For $1\le r<p$ use Lemma 2 with $H=A^\ast A$, $k=\dim S\le r$, and $\lambda_j=\sigma_j^2$, including all the zero slots up to $n$. Lemma 1 gives
$$
\|A-B\|_F^2
=\|AP-B\|_F^2+\|A\|_F^2-\operatorname{tr}(P A^\ast A)
\ge \|A\|_F^2-\sum_{j=1}^r\sigma_j^2
=\sum_{j=r+1}^p\sigma_j^2.
$$
This argument bounds the total energy captured by one row space. If $r=0$, $B=0$ and the right-basis calculation gives the formula. At $r=p$ the lower bound is zero. No step for $r<p$ requires $A$ to have full rank.

## Equality, ties, and endpoints

**Corollary 4 (uniqueness for squared Frobenius error).** Suppose $1\le r<\operatorname{rank}A$. If $\sigma_r>\sigma_{r+1}$, then $A_r$ is the unique Frobenius minimizer. If $\sigma_r=\sigma_{r+1}>0$, there are at least two different Frobenius minimizers.

**Proof.** Equality in the Frobenius lower bound forces both $\|AP-B\|_F^2=0$ and $\operatorname{tr}(P A^\ast A)=\sum_{j=1}^r\sigma_j^2$, since the two deficits are nonnegative. A gap in $\sigma$ gives a gap in the squared eigenvalues, hence Lemma 2 forces $P=P_r$ and then $B=AP_r=A_r$. For a positive tie, exchange the entire $r$th and $(r+1)$st singular pairs in a chosen SVD. The truncations from the two orderings both attain the minimum. The original truncation sends $v_r$ to $\sigma_r u_r$. The second sends it to zero, so the two matrices differ.

**A tie by hand.** For $J=\begin{pmatrix}1&0\\0&1\\0&0\end{pmatrix}$ and $r=1$, either coordinate column can be kept and the other set to zero. Both resulting matrices have rank one, and either residual has operator norm and squared Frobenius norm $1$. The tied singular values are both $1$.

**The strict gap by hand.** The first example has singular values $5$ and $2$, so its Frobenius minimizer is unique. But $B=4u_1v_1^\ast$ also has rank one and $A-B=u_1v_1^\ast+2u_2v_2^\ast$. On $c_1v_1+c_2v_2$ the squared output length is $|c_1|^2+4|c_2|^2$. Hence $B$ also attains operator error $2$, while its squared Frobenius error is $1+4=5$. A strict singular gap alone therefore gives no operator-norm uniqueness guarantee.

- **Zero budget.** The only feasible matrix is zero. The two errors are $\sigma_1$ and $\sum_{j=1}^p\sigma_j^2$.
- **Full budget.** At $r=p$, $A$ is feasible and both errors vanish. The only minimizer is $A$ in either norm.
- **Zero matrix.** At every allowed budget the unique minimizer is zero. If either dimension is zero, the unique matrix is the empty zero map.
- **Zero tail.** If $\sigma_{r+1}=0$, then $\operatorname{rank}A\le r$ and $A_r=A$. This includes nonzero rank-deficient matrices with $r<p$. Zero distance forces $B=A$ in either norm, even if the singular bases at zero are freely chosen.

## What the Gram comparison uses

For every $x$, $x^\ast A^\ast A x=\|Ax\|_2^2$. Strict positivity of the input Gram spectrum requires injectivity of $A$. Even the positive definite Gram matrix from the first example becomes singular after the rank-one truncation, since $A_1^\ast A_1 v_2=0$. An optimum of value zero can also occur for a singular input Gram and a zero specified column. For instance $\operatorname{diag}(2,0)$ is its own best rank-one approximation and kills the second coordinate vector. Interchanging the coordinates gives the same singular values and errors but sends the second coordinate vector to twice itself. The rank-budget optimum alone gives no lower bound on a specified column in the chapter's RH constructions. Such nonvanishing requires information about that column or its projection. [Chapter 7 Gram-class construction](07-finite-character-projector.md) · [Reference-column estimate and its hypotheses](07-davis-kahan.md#the-fixed-sources-and-the-gram-application)

**[Lean, read] Rectangular SVD and its uses.** In A2 the proof takes ordered right eigenvectors of the adjoint product, normalizes their nonzero images, and completes the left basis. The rectangular diagonal formula then feeds a block-unitary conjugation for polar coordinates. A separate call retaining the actual singular values computes the polar Jacobian, and another uses the matched slots to construct a block conjugator. The positive inverse-Gram calculation instead proves injectivity from the inverse group matrix and computes the trace from the full Gram spectrum. It uses that sum to select an eigenvalue at least the average. A2 also proves a square-matrix Frobenius split across complementary projections and applies it to the three graded blocks in its line estimate. [Pinned proof bodies and actual calls](../sources/SOURCES.md#ch07-eckart-young-sources)

**External formal comparison.** Atlas Lean proves the operator-norm optimum for finite real or complex inner-product spaces using the same kernel intersection. It also formalizes the real rectangular Frobenius optimum by bounding the sum of squared output lengths on an orthonormal basis of the candidate kernel. The weights in that proof are the complementary projection weights $1-w_j$ from Lemma 2. [External proof bodies and revision](../sources/SOURCES.md#ch07-eckart-young-sources)

**[Expository] Reading boundary.** The fixed-source search found the spectral, norm, projection and trace ingredients and their local uses. Neither the A2 sources nor their Mathlib pin yielded a complete declaration of the two rank-budget minima or the Frobenius equality criterion in the scoped search. The proofs here are classical textbook arguments. The proof map records the scope of the source reading. [P17/P7 proof map](../notes/proof-map.md#ch07-eckart-young-proof-map)
