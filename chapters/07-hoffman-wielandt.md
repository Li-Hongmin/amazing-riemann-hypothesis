# The Hoffman–Wielandt inequality for normal matrices

**Chapter 7 companion [Expository].** Two nearby matrices can have different eigenvectors. Even if both have orthonormal eigenbases, there may be no common basis in which to subtract their diagonals. The entries of the change-of-basis matrix record which directions overlap. Their squared moduli give a weighted cost of pairing the eigenvalues, and a finite decomposition turns this weighted cost into a bound for one complete matching.

The [Courant–Fischer companion](07-hermitian-minmax.md) supplies the Hermitian spectral coordinates and the ordered perturbation bound for a single index. The [Perron companion](07-perron-frobenius.md) uses the Perron eigenvector to normalize a nonnegative matrix to a row-stochastic matrix. Here unitarity supplies both row and column sums. The two normalizations track different data. This finite-matrix companion sits alongside [Chapter 7’s discussion of spectral parameters and inner products](07-chains-of-theta-lifts.md#743-spectral-parameter-transfer-and-inductive-inner-product-preservation-along-an-m-step-chain). Allow about 15 minutes for the examples, 35–50 minutes for the proofs and 15–30 minutes for the exercises and source notes.

## Two examples by hand

A list of eigenvalues includes repetitions. A **matching** pairs every slot of the first list with a distinct slot of the second. Its cost is the sum of the squared distances of the pairs in the complex plane. Write $M^\ast$ for conjugate transpose and $\|M\|_F^2$ for the sum of the squared moduli of all entries of $M$.

**Example 1 (two Hermitian matrices).** Take
$$
A=\begin{pmatrix}0&0\\0&4\end{pmatrix},\qquad
B=\begin{pmatrix}3&2\\2&3\end{pmatrix}.
$$
The vectors $v_1=(1,-1)^{\mathsf T}/\sqrt2$ and $v_2=(1,1)^{\mathsf T}/\sqrt2$ have norm one and are orthogonal. Multiplication by $B$ gives $Bv_1=v_1$ and $Bv_2=5v_2$. Thus the lists in ascending order are $(0,4)$ and $(1,5)$. The $(1,2)$ entries of $AB$ and $BA$ are $0$ and $8$, so the pair does not commute. The two permutations give these costs.
$$
(0-1)^2+(4-5)^2=2,\qquad
(0-5)^2+(4-1)^2=34.
$$
The first is optimal. Direct subtraction gives
$$
A-B=\begin{pmatrix}-3&-2\\-2&1\end{pmatrix},\qquad
\|A-B\|_F^2=9+4+4+1=18.
$$
The ordinary coordinate basis diagonalizes $A$. Each of its squared overlaps with either $v_j$ is $1/2$, so the cost averaged over the two permutations with equal weights is $(2+34)/2=18$.

**Example 2 (a nonreal spectrum).** Let $i=\sqrt{-1}$ and set
$$
v=\frac15\begin{pmatrix}3\\4\end{pmatrix},\quad
z=\frac15\begin{pmatrix}-4\\3\end{pmatrix},\quad
A=\operatorname{diag}(0,2i),\quad
B=I+2i\,vv^\ast.
$$
The vectors $v,z$ are orthonormal. As $vv^\ast$ is the orthogonal projection onto $\mathbb C v$, multiplication gives $Bv=(1+2i)v$ and $Bz=z$. This orthonormal diagonalization makes $B$ normal, and $A$ is normal because it is diagonal. Since $B_{12}=24i/25$, $(AB)_{12}=0$ and $(BA)_{12}=-48/25$. With the displayed list orders $(0,2i)$ and $(1+2i,1)$, the two permutations give these costs.
$$
|0-(1+2i)|^2+|2i-1|^2=10,\qquad
|0-1|^2+|2i-(1+2i)|^2=2.
$$
The transposition is optimal. Entrywise subtraction gives
$$
A-B=\begin{pmatrix}
-1-18i/25&-24i/25\\
-24i/25&-1+18i/25
\end{pmatrix},
\qquad
\|A-B\|_F^2=2+2\frac{18^2+24^2}{25^2}=\frac{122}{25}.
$$
In particular $\|A-B\|_F=\sqrt{122}/5$. The overlap matrix of squared moduli has diagonal entries $9/25$ and off-diagonal entries $16/25$. The corresponding average of the two costs is $(9/25)10+(16/25)2=122/25$. Matching by the displayed labels costs $10$, which exceeds the matrix bound.

## Definitions and the weighted identity

Use the inner product $\langle x,y\rangle=x^\ast y$ on $\mathbb C^n$, conjugate linear in the first variable. A matrix $A$ is **normal** if $A^\ast A=AA^\ast$, and **Hermitian** if $A^\ast=A$. A square matrix $U$ is **unitary** if $U^\ast U=UU^\ast=I$. Its columns form an orthonormal basis.

**Lemma 1 (normal spectral coordinates).** Every complex normal matrix has an orthonormal eigenbasis. In that basis the diagonal lists the roots of the characteristic polynomial with algebraic multiplicity.

**Proof.** Write $A=H+iK$ with $H=(A+A^\ast)/2$ and $K=(A-A^\ast)/(2i)$ Hermitian. Expanding gives $A^\ast A-AA^\ast=2i(HK-KH)$, so $H$ and $K$ commute. The finite-dimensional Hermitian spectral theorem decomposes the space as the orthogonal sum of the eigenspaces of $H$. For $Hx=h x$ one has $H(Kx)=K(Hx)=hKx$, so $K$ preserves each summand. The restriction of $K$ to each is Hermitian for the inherited inner product, since $\langle Kx,y\rangle=\langle x,Ky\rangle$ there. Apply the same Hermitian theorem within each summand. The union of the resulting orthonormal bases diagonalizes both $H$ and $K$, so it diagonalizes $A$. In these coordinates $\det(tI-A)$ is the product of $t$ minus each diagonal entry. Conversely a unitary conjugate of a diagonal matrix is normal because a diagonal matrix commutes with its adjoint. [Hermitian spectral theorem and the indexed basis](07-hermitian-minmax.md#definitions-and-two-lemmas)

**Lemma 2 (a norm in two orthonormal bases).** For a complex square matrix $M$ and unitaries $U,V$,
$$
\|M\|_F^2=\operatorname{tr}(M^\ast M)=\operatorname{tr}(MM^\ast)
=\|U^\ast M V\|_F^2.
$$

**Proof.** The $j$th diagonal entry of $M^\ast M$ is $\sum_i |M_{ij}|^2$. Summing proves the trace formula. For square $X,Y$, $\operatorname{tr}(XY)=\sum_{i,j}X_{ij}Y_{ji}=\operatorname{tr}(YX)$. Thus
$$
\operatorname{tr}\big((U^\ast MV)^\ast(U^\ast MV)\big)
=\operatorname{tr}(V^\ast M^\ast M V)
=\operatorname{tr}(M^\ast M VV^\ast)
=\operatorname{tr}(M^\ast M).
$$
The cyclic identity also gives the equality with $\operatorname{tr}(MM^\ast)$.

A real matrix $W=(w_{ij})$ is **doubly stochastic** if its entries are nonnegative and each row and each column sums to one. A row-stochastic matrix can concentrate several rows on one column. For example $\begin{pmatrix}1&0\\1&0\end{pmatrix}$ has row sums one and column sums $2,0$. In the Perron normalization the stationary law need not be uniform. A doubly stochastic matrix preserves uniform mass on the columns under row-vector multiplication.

**Lemma 3 (overlap weights).** Let $A,B$ be normal with orthonormal eigenbases $(u_i)$, $(v_j)$ and corresponding eigenvalues $(\lambda_i)$, $(\mu_j)$. Then the matrix $W$ given by $w_{ij}=|\langle u_i,v_j\rangle|^2$ is doubly stochastic, and
$$
\|A-B\|_F^2=\sum_{i,j}w_{ij}|\lambda_i-\mu_j|^2.
$$

**Proof.** Put the basis vectors into the columns of $U,V$. The matrix $C=U^\ast V$ is unitary and $C_{ij}=\langle u_i,v_j\rangle$. The diagonal entries of $CC^\ast=I$ give $\sum_j |C_{ij}|^2=1$, and those of $C^\ast C=I$ give $\sum_i |C_{ij}|^2=1$. With $D_\lambda=\operatorname{diag}(\lambda_i)$ and $D_\mu=\operatorname{diag}(\mu_j)$, write $A=U D_\lambda U^\ast$ and $B=V D_\mu V^\ast$. Then
$$
U^\ast(A-B)V=D_\lambda C-CD_\mu,\qquad
(D_\lambda C-CD_\mu)_{ij}=(\lambda_i-\mu_j)C_{ij}.
$$
Sum squared moduli and use Lemma 2. The left basis supplies the eigenvalue in the row, and the right basis supplies the eigenvalue in the column.

## From fractional weights to a permutation

A permutation $\pi$ of $\{1,\ldots,n\}$ has matrix $P_\pi$ with a one in column $\pi(i)$ of row $i$ and zeros elsewhere. A convex combination has nonnegative coefficients whose sum is one.

**Lemma 4 (finite Hall matching).** For a bipartite graph with row set $R$ and column set $C$ of equal finite size, let $N(S)\subseteq C$ be the neighbors of a subset $S\subseteq R$. If $|N(S)|\ge |S|$ for every such subset, there is a bijection from $R$ to $C$ using only edges.

**Proof.** Induct on $|R|$. For zero rows take the empty matching. If a nonempty proper subset $S$ has $|N(S)|=|S|$, apply induction on $S$ and $N(S)$. Every subset of $S$ has all its neighbors there and retains its original cardinality bound. For any $T\subseteq R\setminus S$, the inequality for $S\cup T$ gives
$$
|N(T)\setminus N(S)|=|N(S\cup T)|-|N(S)|\ge |T|.
$$
The two complementary sets have equal size, so induction gives a second matching. Their union is a bijection with the required edges.

Otherwise all nonempty proper subsets have at least one extra neighbor. Choose a row $r$ and a neighbor $c$, which exists by the hypothesis for $\{r\}$. Remove this row and column. A nonempty subset of the remaining rows was a proper subset before removal and loses at most one neighbor, so it still satisfies the inequality. The empty subset satisfies it as well. Apply induction and adjoin the edge $(r,c)$. This includes the case of one row.

**Lemma 5 (Birkhoff–von Neumann decomposition).** A doubly stochastic matrix is a finite convex combination of permutation matrices.

**Proof.** For $n=0$ use the empty permutation with coefficient one. For $n>0$, start with $M=W$ and common row and column sum $s=1$. Whenever the nonnegative residual $M$ has common sum $s>0$, draw an edge where $M_{ij}>0$. Rows in $S$ send all their mass, $|S|s$, into $N(S)$, whose total column mass is $|N(S)|s$. Hence $|S|\le|N(S)|$. Lemma 4 produces a permutation $\pi$ supported on positive entries. Take
$$
a=\min_i M_{i,\pi(i)}>0,\qquad M'=M-aP_\pi .
$$
The new residual has nonnegative entries and each row and column has sum $s-a\ge0$. At least one positive entry becomes zero and no zero becomes positive. The number of positive entries therefore decreases strictly at every step. After finitely many steps the common sum is zero, and nonnegativity then forces the whole residual to vanish. Adding the subtracted terms gives $W=\sum_\ell a_\ell P_{\pi_\ell}$. The common sums start at one and end at zero, so $\sum_\ell a_\ell=1$. [Historical and formal sources](../sources/SOURCES.md#ch07-hoffman-wielandt-sources)

## The spectral perturbation theorem

**Theorem 6 (Hoffman–Wielandt).** Let $A,B$ be complex normal $n\times n$ matrices. Write $\lambda_1,\ldots,\lambda_n$ and $\mu_1,\ldots,\mu_n$ for their eigenvalues in any enumerations with algebraic multiplicity. There is a single permutation $\pi$ of the $n$ slots such that
$$
\sum_{i=1}^n|\lambda_i-\mu_{\pi(i)}|^2\le \|A-B\|_F^2.
$$

**Proof.** By Lemma 1, assign the chosen enumerations to orthonormal eigenbases. Lemmas 3 and 5 give
$$
\begin{aligned}
\|A-B\|_F^2
&=\sum_{i,j}w_{ij}|\lambda_i-\mu_j|^2\\
&=\sum_\ell a_\ell\sum_i|\lambda_i-\mu_{\pi_\ell(i)}|^2,
\qquad \sum_\ell a_\ell=1.
\end{aligned}
$$
Some matching in this weighted average has cost at most the average. It uses every slot exactly once. In particular the minimum over the finitely many permutations satisfies the same bound. [Hoffman and Wielandt, pp. 37–39](../sources/SOURCES.md#ch07-hoffman-wielandt-sources)

**Corollary 7 (Hermitian matrices).** If both matrices are Hermitian and both real lists are in ascending order, pairing equal indices minimizes the sum of squared distances and satisfies
$$
\sum_{i=1}^n(\lambda_i-\mu_i)^2\le \|A-B\|_F^2.
$$

**Proof.** For $a\le b$ and $c\le d$, the crossed cost minus the ordered cost is
$$
(a-d)^2+(b-c)^2-(a-c)^2-(b-d)^2=2(b-a)(d-c)\ge0.
$$
If the sequence of assigned indices has an adjacent inversion $\pi(k)>\pi(k+1)$, apply this formula to $a=\lambda_k$, $b=\lambda_{k+1}$, $c=\mu_{\pi(k+1)}$, and $d=\mu_{\pi(k)}$. Swapping the adjacent assignments does not increase the cost. It removes exactly one inversion, because each outside index has the same number of comparisons with the two entries after the swap. Continuing gives the identity permutation. Ties allow different optimal permutations. The optimum can be strictly below the Frobenius bound, as in Example 1. The constant one in the squared bound is sharp, for instance for $A=0$, $B=tI$ with real $t\ne0$ and $n\ge1$.

## Multiplicities, empty matrices, and other bounds

**Algebraic multiplicities.** By Lemma 1 an eigenvalue of algebraic multiplicity $d$ has $d$ slots, one for each member of any orthonormal basis in its eigenspace. Each occurrence participates in the matching.

**Degenerate eigenspaces.** The entries of $W$ and the permutation produced by decomposition may depend on those choices. The total weight joining the eigenspaces of values $\lambda$ and $\mu$ is intrinsic. If $P_\lambda$ and $Q_\mu$ are their orthogonal projections, then
$$
\sum_{i:\lambda_i=\lambda}\sum_{j:\mu_j=\mu}w_{ij}
=\sum_{j:\mu_j=\mu}\|P_\lambda v_j\|_2^2
=\operatorname{tr}(P_\lambda Q_\mu).
$$
Indeed $Q_\mu=\sum_{j:\mu_j=\mu} v_j v_j^\ast$, and $\operatorname{tr}(P_\lambda v_jv_j^\ast)=v_j^\ast P_\lambda v_j=\|P_\lambda v_j\|_2^2$. The first equality is orthogonal expansion inside the range of $P_\lambda$.

**Dimension zero.** The empty matrix has characteristic polynomial $1$ and an empty eigenvalue list. There is one empty permutation. Both sides of the theorem and its Hermitian corollary are zero. Every row and column condition is vacuous. For $n=1$ the sole matching gives equality.

**One permutation and two norms.** Theorem 6 controls a sum over one bijection. Choosing a nearest eigenvalue independently for each row can reuse columns. Prescribed indexing of arbitrary listings can also fail, as in Example 2. The theorem implies a pointwise bound by $\|A-B\|_F$ for each pair in its chosen matching, since each squared term is nonnegative. There is also an operator-norm estimate for an individual eigenvalue. For a unit eigenvector $u$ of $A$ with eigenvalue $\lambda$, expand $u$ in the orthonormal eigenbasis of $B$. Then
$$
\min_j|\lambda-\mu_j|^2
\le \sum_j |\lambda-\mu_j|^2 |\langle v_j,u\rangle|^2
=\|(B-\lambda I)u\|_2^2
=\|(B-A)u\|_2^2
\le \|B-A\|_{\mathrm{op}}^2.
$$
This argument gives a nearby value for each row and does not assign distinct slots.

For Hermitian matrices the [ordered operator norm bound](07-hermitian-minmax.md#perturbation-in-operator-norm) controls each ordered displacement by $\delta=\|A-B\|_{\mathrm{op}}$, the norm induced by the Euclidean norm. Indeed each unit-vector quadratic form changes by at most $\delta$ by Cauchy–Schwarz, and the extrema in the Courant–Fischer formula preserve these two inequalities. Summing the squared pointwise bounds gives $n\delta^2$. For $A=0$ and $B=tI$, $n\ge2$, every permutation costs $n|t|^2$ while the squared operator norm is $|t|^2$.

**Without normality.** Let $0<t<1$ and take the Jordan matrix and a rank-one perturbation
$$
J=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
J_t=\begin{pmatrix}0&1\\t&0\end{pmatrix}.
$$
Their characteristic polynomials are $x^2$ and $x^2-t$. The eigenvalue lists are $(0,0)$ and $(-\sqrt t,\sqrt t)$, so every matching costs $2t$. Since the only changed entry is the lower-left entry, $\|J-J_t\|_F^2=t^2$, and the ratio of the costs to the squared norm is $2/t$. In fact $J_t^\ast J_t=\operatorname{diag}(t^2,1)$ and $J_t J_t^\ast=\operatorname{diag}(1,t^2)$, with the same formulas at $t=0$ for $J$. The $t^{1/2}$ splitting of a double eigenvalue defeats a bound linear in the size of the matrix perturbation even in dimension two. [Jordan chains](07-jordan-chains-and-matrix-exponentials.md) · [Historical precedent](../sources/SOURCES.md#ch07-hoffman-wielandt-sources)

## Exercises with answers

1. **See the subtraction algorithm.** Decompose the overlap matrix of Example 2 by choosing the transposition first.

   **Answer.** Subtract $16/25$ times the transposition matrix. The residual is $(9/25)I$. Subtract the latter term and stop. In the same decomposition, the two costs have weights $16/25$ and $9/25$, respectively.

2. **Rotate the eigenspace.** Let $A=\operatorname{diag}(0,0,3)$ and $B=\operatorname{diag}(1,1,4)$. Keep the eigenbasis of $A$ fixed. Replace the first two eigenvectors of $B$ by $(e_1+e_2)/\sqrt2,(e_1-e_2)/\sqrt2$. Check the total weighted cost before and after the change.

   **Answer.** The upper $2\times2$ overlap block changes from the identity to the all-$1/2$ matrix, both of total mass two. Its cost per unit mass is $|0-1|^2=1$. The third slot carries one unit of cost $|3-4|^2=1$ and the other overlaps are zero. The cost is three in both cases, equal to $\|A-B\|_F^2$.

## Reading the fixed sources

**[Lean, read]** At the fixed Mathlib revision, the Hermitian matrix spectral theorem assembles the indexed orthonormal eigenbasis into a unitary matrix, and the characteristic polynomial identifies its eigenvalue slots. At the A2 pin, the inverse-Gram argument uses the Hermitian trace sum and the entrywise square trace identity to compute the sum of positive Gram eigenvalues. The next declaration uses that sum to find an eigenvalue at least the average. The same archive also uses unitary multiplication to preserve the Frobenius square in the local matrix argument. These are actual calls in the fixed sources. [Pinned declarations and uses](../sources/SOURCES.md#ch07-hoffman-wielandt-sources)

**[Lean, read]** Mathlib’s Birkhoff proof counts the positive support by rows and columns, calls finite Hall, and subtracts the smallest selected entry before recurring on the support size. Its convex-hull theorem consumes the resulting permutation coefficients. We give the finite Hall induction explicitly in Lemma 4. [Pinned declaration map](../sources/SOURCES.md#ch07-hoffman-wielandt-sources)

**[Expository]** The normal-matrix reduction, overlap identity, spectral matching by one permutation and Hermitian exchange proof above are classical arguments. The fixed-source search located formal ingredients but no full declaration of the Hoffman–Wielandt perturbation bound. Collatz–Wielandt estimates the Perron root from coordinate ratios of a positive test vector. Here Hoffman–Wielandt compares two full spectra using the Frobenius difference. [References and attribution](../sources/SOURCES.md#ch07-hoffman-wielandt-sources)
