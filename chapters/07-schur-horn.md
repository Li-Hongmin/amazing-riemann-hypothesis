# Schur–Horn: the diagonals of a Hermitian matrix with prescribed spectrum

**[Expository]** The [spectral theorem and Courant–Fischer companion](07-hermitian-minmax.md) recovers eigenvalues from quadratic measurements on subspaces. The [Hoffman–Wielandt companion](07-hoffman-wielandt.md) compares spectra using the squared overlaps of two orthonormal bases. Here we fix a spectrum and ask which lists of coordinate measurements a single orthonormal basis can produce. A diagonal entry of a Gram matrix $B^\ast B$ is the squared norm of a column of $B$. An orthogonal or unitary change of coordinates on the right redistributes these squared norms, with their total fixed.

The earlier equal-diagonal construction in Proposition 5.1 of the November 22 rotation notes already produces the mean on every coordinate. It freezes a coordinate by rotating two unfixed coordinates that straddle the mean, then uses trace conservation to continue. Its three-dimensional certificate takes spectrum $(25,4,1)$ to diagonal $(10,10,10)$. A prescribed nonconstant diagonal raises an additional question. After fixing the largest target entry, what guarantees that the remaining eigenvalues can supply the remaining targets? [Earlier construction and certificate](../sources/SOURCES.md#ch07-schur-horn-equal-diagonal)

## Three examples to keep in view

**Example 1.** Start with $\lambda=(10,0,-4)$ and aim for
$$
d=\left(\frac{32}{5},\frac{108}{125},-\frac{158}{125}\right).
$$
Both totals are $6$. The first target prefix is $32/5<10$, and the second is $908/125<10$. The construction below uses two rotations. Both their sine and cosine can be chosen rational in this example.

**Example 2.** For $\lambda=(5,3,1,-3)$ and $d=(5,4,0,-3)$ the totals are both $6$ and all target entries lie in $[-3,5]$. The first prefix ties at $5$ and the third ties at $9$. The second strictly violates the upper bound, since $5+4=9>8=5+3$. The dimension-two coordinate plane detects the obstruction. The projection argument below rules out even complex unitary realization.

**Example 3.** For $\lambda=(4,-1)$, the list $(5,-2)$ also has trace $3$. Every unit first coordinate in an eigenbasis has quadratic value $4|a|^2-|b|^2=5|a|^2-1$ with $|a|^2+|b|^2=1$. Its maximum is $4$, so the target $5$ is impossible. Trace equality imposes only the last prefix condition.

## Majorization and the projection trace

For a real list $x$, let $x^\downarrow$ be the same entries in decreasing order, with repeated entries counted in separate slots. Write $x\prec y$ for **majorization**, allowing equality, if
$$
\sum_{i=1}^k x_i^\downarrow\le\sum_{i=1}^k y_i^\downarrow
\quad(1\le k<n),\qquad
\sum_{i=1}^n x_i^\downarrow=\sum_{i=1}^n y_i^\downarrow .
$$
Here both lists have length $n$, and an empty sum is zero. Write $D_\lambda$ for the diagonal matrix with entries $\lambda_i$, and $\operatorname{diag} A$ for the list of entries on the diagonal of $A$. This companion uses descending eigenvalue order, reversing the ascending convention in the Courant–Fischer companion.

**Lemma 1 (Ky Fan's trace variational principle, finite-dimensional form).** Let $A$ be Hermitian with eigenvalues $\lambda_1\ge\cdots\ge\lambda_n$. For $0\le k\le n$,
$$
\max_{\substack{P=P^\ast=P^2\\ \operatorname{rank} P=k}}\operatorname{tr}(PA)
=\sum_{i=1}^k\lambda_i .
$$
The same assertion holds over the reals for a symmetric matrix and real orthogonal projections. [Classical references](../sources/SOURCES.md#ch07-schur-horn-sources)

**Proof.** For rectangular matrices $X,Y$ of complementary sizes, $\operatorname{tr}(XY)=\operatorname{tr}(YX)$ by exchanging the two indices in the finite sum. If $W$ has as columns an orthonormal basis of the range of $P$, then $P=WW^\ast$ and $\operatorname{tr}(PA)=\operatorname{tr}(W^\ast AW)$. Thus this quantity is the trace of the compression and equals the sum of the $k$ quadratic measurements on the columns of $W$.

Choose an orthonormal eigenbasis $v_1,\ldots,v_n$ of $A$. Trace invariance under change to that basis gives
$$
\operatorname{tr}(PA)=\sum_{j=1}^n\lambda_j w_j,\qquad
w_j=v_j^\ast P v_j=\|Pv_j\|_2^2.
$$
Each $w_j$ lies in $[0,1]$ since $v_j=Pv_j+(I-P)v_j$ is an orthogonal decomposition of a unit vector. Also $\sum_j w_j=\operatorname{tr} P=\operatorname{tr}(W^\ast W)=k$. For $1\le k<n$ set $b=\lambda_k$. Subtracting the weighted sum from the proposed maximum gives
$$
\sum_{j=1}^k(\lambda_j-b)(1-w_j)
+\sum_{j=k+1}^n(b-\lambda_j)w_j\ \ge\ 0.
$$
To obtain this expression, cancel the terms involving $b$ using $\sum_{j\le k}(1-w_j)=\sum_{j>k}w_j$. Both summands have the indicated sign even for negative eigenvalues. The projection onto $\operatorname{span}(v_1,\ldots,v_k)$ attains the bound. At $k=0$ the projection is zero, and at $k=n$ it is $I$ and the value is the full trace. This proves the formula in both fields. Applying it to $-A$ gives the minimum as the sum of the $k$ smallest eigenvalues.

## The Schur–Horn theorem

**Theorem 2 (Schur–Horn).** Let $d,\lambda\in\mathbb R^n$ be in decreasing order. There exists a real orthogonal $Q$ such that
$$
\operatorname{diag}(Q D_\lambda Q^{\mathsf T})=d
$$
if and only if $d\prec\lambda$. The same equivalence holds with a complex unitary $U$ and $U D_\lambda U^\ast$. Equivalently, it characterizes the diagonals of real symmetric matrices and of complex Hermitian matrices with spectrum $\lambda$, counted with multiplicity. [Schur and Horn](../sources/SOURCES.md#ch07-schur-horn-sources)

**Proof of necessity.** Let $A$ be the matrix produced by the orthogonal or unitary conjugation. For $P_k$ the coordinate projection onto the first $k$ axes, the entries of $P_k$ on the diagonal are $1$ on those axes and $0$ elsewhere. Therefore $\operatorname{tr}(P_k A)=\sum_{i=1}^k d_i$. Lemma 1 bounds this by $\sum_{i=1}^k\lambda_i$. At $P_n=I$, cyclicity gives the required equality with $\operatorname{tr}D_\lambda$. For a diagonal in arbitrary order, use the projection onto the coordinates of the $k$ largest diagonal entries, choosing any of the tied coordinates when necessary.

**Lemma 3 (freezing the first target).** Suppose $n\ge2$ and $d\prec\lambda$. There is an orthogonal $R$, a product of at most one plane rotation and a coordinate permutation, such that $R D_\lambda R^{\mathsf T}$ has first diagonal entry $d_1$ and trailing principal block $D_\mu$ for a decreasing list $\mu$ of length $n-1$. The tail satisfies $(d_2,\ldots,d_n)\prec\mu$.

**Proof.** The first prefix inequality gives $d_1\le\lambda_1$. The largest entry $d_1$ is at least the common average and therefore at least $\lambda_n$. If $d_1=\lambda_n$, both comparisons with the average are equalities. Every entry of $\lambda$ equals $\lambda_n$ because all its entries are at least its average. Every entry of $d$ equals $d_1$ because all its entries are at most its average. Take $R=I$ and remove the first common entry.

Otherwise take the last $j$ for which $\lambda_j\ge d_1$. Then $1\le j<n$ and $\lambda_j\ge d_1>\lambda_{j+1}$. In particular $\lambda_j-\lambda_{j+1}$ is strictly positive even when the spectrum has repeats. Set
$$
t=\frac{d_1-\lambda_{j+1}}{\lambda_j-\lambda_{j+1}},\qquad
c=\sqrt t,\qquad s=\sqrt{1-t}.
$$
Here $0<t\le 1$. The endpoint $t=1$ just selects an eigenvalue already equal to $d_1$. The matrix with rows $(c,s)$ and $(-s,c)$ has mutually orthogonal unit rows and determinant one. On coordinates $j,j+1$ its conjugation replaces the diagonal pair by
$$
c^2\lambda_j+s^2\lambda_{j+1}=d_1,\qquad
s^2\lambda_j+c^2\lambda_{j+1}=\rho=\lambda_j+\lambda_{j+1}-d_1.
$$
The only possible off-diagonal entries are between these two coordinates, with value $cs(\lambda_{j+1}-\lambda_j)$. Permute the new $d_1$ coordinate to the front while keeping the order of all the others. That off-diagonal pair is now outside the trailing principal block. The block is diagonal with list
$$
\mu=(\lambda_1,\ldots,\lambda_{j-1},\rho,\lambda_{j+2},\ldots,\lambda_n).
$$
Since $\lambda_{j+1}\le\rho\le\lambda_j$, this list is decreasing, including when either neighboring segment is empty. Its sum is $\sum_i\lambda_i-d_1=\sum_{i=2}^n d_i$.

For $1\le m<j$, each of the first $m$ entries of $\mu$ is at least $d_1$ and each of $d_2,\ldots,d_{m+1}$ is at most $d_1$. This bounds the first $m$ terms of the target tail by the first $m$ terms of $\mu$. For $j\le m\le n-1$, the first $m$ terms of $\mu$ sum to $\sum_{i=1}^{m+1}\lambda_i-d_1$. The original $(m+1)$-prefix inequality, or the total equality when $m=n-1$, gives
$$
\sum_{i=2}^{m+1}d_i
=\sum_{i=1}^{m+1}d_i-d_1
\le \sum_{i=1}^{m+1}\lambda_i-d_1
=\sum_{i=1}^m\mu_i.
$$
These are all the required tests on the new lists.

**Proof of sufficiency in Theorem 2.** Induct on $n$. For $n=0$ the unique empty orthogonal matrix gives the empty diagonal. For $n=1$, equality of totals gives $d_1=\lambda_1$, and $Q=[1]$ works. For $n\ge2$ use Lemma 3 and write
$$
R D_\lambda R^{\mathsf T}=
\begin{pmatrix}d_1&z^{\mathsf T}\\ z&D_\mu\end{pmatrix}.
$$
By induction there is an orthogonal $S$ on $n-1$ coordinates with diagonal $(d_2,\ldots,d_n)$ for $S D_\mu S^{\mathsf T}$. Take $Q=\operatorname{diag}(1,S)R$, where $\operatorname{diag}(1,S)$ denotes the block diagonal matrix. Its orthogonality follows by multiplying $Q Q^{\mathsf T}$, and conjugation gives
$$
Q D_\lambda Q^{\mathsf T}=
\begin{pmatrix}d_1&z^{\mathsf T}S^{\mathsf T}\\ Sz&S D_\mu S^{\mathsf T}\end{pmatrix}.
$$
The coupling vector $z$ can be nonzero. The trailing block is a compression and the block calculation is what permits the next rotation independently of that coupling. Each step removes one coordinate, so there are at most $n-1$ plane rotations for $n\ge1$, with permutations between them. Orthogonal similarity preserves the full spectrum with its multiplicities. A real orthogonal matrix is unitary over $\mathbb C$, which gives complex sufficiency with the same witness. For an already given Hermitian $A=V D_\lambda V^\ast$, conjugating by $Q V^\ast$ realizes $d$. The analogous real statement uses the real spectral theorem.

**Permutations and signs.** If $L$ is a permutation matrix with $L\lambda=\lambda^\downarrow$ and $M$ is one with $Md^\downarrow=d$, then $M Q L$ acts on the original $D_\lambda$ and produces the original target order. Indeed, $L D_\lambda L^{\mathsf T}=D_{\lambda^\downarrow}$, and conjugation by $M$ permutes the diagonal. Tied entries give interchangeable choices of ordering. No positivity hypothesis enters the rotation or prefix arguments.

## The two rotations in Example 1

The first target lies between $10$ and $0$. Rotate coordinates $1,2$ with $c=4/5$, $s=3/5$, and call this orthogonal factor $R_{12}$. The first two diagonal entries become $32/5$ and $18/5$, with off-diagonal entry $-24/5$. The trailing spectrum is $(18/5,-4)$. On coordinates $2,3$ use $R_{23}$ with the same $c,s$. Its parameter is legal because
$$
\frac{108/125-(-4)}{18/5-(-4)}=\frac{16}{25}.
$$
The new second measurement is $(16/25)(18/5)+(9/25)(-4)=108/125$. The new third is $(9/25)(18/5)+(16/25)(-4)=-158/125$. Multiplying the two original factors in conjugation order gives
$$
Q=R_{23}R_{12}=\frac1{25}
\begin{pmatrix}20&15&0\\-12&16&15\\9&-12&20\end{pmatrix}.
$$
For an independent check on this matrix, the squared lengths of the numerator rows are $400+225$, $144+256+225$, and $81+144+400$, all equal to $625$. Their pairwise dot products are $-240+240$, $180-180$, and $-108-192+300$, all zero. Thus $QQ^{\mathsf T}=I$. Using the entries of $Q$ itself, the new diagonal is
$$
\frac1{625}\big(10\cdot400,\ 10\cdot144-4\cdot225,\ 10\cdot81-4\cdot400\big)
=\left(\frac{32}{5},\frac{108}{125},-\frac{158}{125}\right).
$$

## Doubly stochastic matrices and the equal-diagonal case

A doubly stochastic matrix has nonnegative entries and all row and column sums equal to one. Given a unitary $U$, the matrix $B$ with entries $B_{ij}=|U_{ij}|^2$ is doubly stochastic by the row and column norm identities. The diagonal of $U D_\lambda U^\ast$ is $B\lambda$. For a real orthogonal $Q$, $B_{ij}=Q_{ij}^2$ and $B$ is called **orthostochastic**. In the necessity argument the projection weights are the sums of the corresponding rows of $B$ in each column.

The [Birkhoff–von Neumann theorem already proved in the Hoffman–Wielandt companion](07-hoffman-wielandt.md) says that a doubly stochastic matrix is a convex combination of permutation matrices. In particular $B\lambda$ is a convex combination of permutations of $\lambda$. Conversely, Theorem 2 gives a single orthogonal matrix for each vector majorized by $\lambda$. Together these facts show that the attainable diagonals are exactly the convex hull of the permutations of $\lambda$. To see directly that a vector in that hull is majorized, sum over any $k$ coordinates. On each permutation the sum is at most the sum of the top $k$ eigenvalues, and convex averaging preserves the bound and the full total.

The distinction appears already in dimension three. In a row permutation of A. J. Hoffman’s example,
$$
B_0=\tfrac12\begin{pmatrix}1&1&0\\0&1&1\\1&0&1\end{pmatrix}
$$
is the average of the identity and a three-cycle permutation matrix. In any putative unitary with entries of squared moduli $B_0$, the first two rows have exactly one coordinate in which both are nonzero. Their inner product then has modulus $1/2$. This rules out a unitary square-modulus realization of $B_0$, and hence a real orthogonal one. The rotation in Lemma 3 acts on the matrix itself and retains the compressed spectrum needed for the next step. [Horn, p. 622](../sources/SOURCES.md#ch07-schur-horn-sources)

**Corollary 4 (constant diagonal).** For $n\ge1$, set $\bar\lambda=n^{-1}\sum_i\lambda_i$. Then $(\bar\lambda,\ldots,\bar\lambda)\prec\lambda$. Indeed for $1\le k<n$ the mean of the top $k$ entries is at least the mean of the last $n-k$ entries because every entry of the first group is at least every entry of the second. The full mean is a convex average of the two group means, so $k\bar\lambda\le\sum_{i=1}^k\lambda_i$. Theorem 2 supplies a real orthogonal realization. For $(25,4,1)$ the mean is $10$. The earlier certificate fixes a $10$ by mixing $25$ with $1$ in proportions $3/8,5/8$, leaving $16$ in that plane. It then averages $4$ and $16$ in the remaining plane. This is the previously completed equal-diagonal case, reached here as a corollary for all real spectra. [Earlier construction and certificate](../sources/SOURCES.md#ch07-schur-horn-equal-diagonal)

## Two exercises with answers

1. **A rotation away from the first axis.** For $\lambda=(8,6,-2,-4)$ and $d=(5,4,1,-2)$, find the first pair of axes, the rotation parameter, and the remaining spectral list. Check the tail directly.

   **Answer.** The totals are $8$ and the proper prefixes of $d$ are $5,9,10$, bounded by $8,14,12$. The first target lies between $6$ and $-2$. Use axes $2,3$ and $t=7/8$, move the resulting $5$ to the first position, and keep the trailing list $(8,-1,-4)$. The remaining targets $(4,1,-2)$ have prefixes $4,5,3$, bounded by $8,7,3$. The first and second proper tests exercise the two different ranges of the prefix proof.
2. **Gram matrices with prescribed squared column norms.** For $\lambda_i\ge0$ and $d\prec\lambda$, construct a real matrix whose squared column norms are $d_i$ and whose Gram eigenvalues are $\lambda_i$.

   **Answer.** Use the orthogonal $Q$ of Theorem 2 and set $B=D_{\sqrt\lambda}Q^{\mathsf T}$, taking each square root separately and allowing zeros. Then $B^{\mathsf T}B=Q D_\lambda Q^{\mathsf T}$. Its diagonal entries are exactly the squared column norms.

## Where the Gram spectrum enters Chapter 7

For any complex matrix $B$, the Gram form is $x^\ast B^\ast Bx=\|Bx\|_2^2$, so it is positive definite when $B$ is injective. In the archived finite inverse-Gram calculation, take $B$ to be the matrix of $g^{-1}$ for $g$ in the indicated indefinite unitary group. The proof of <code>specpos_inv_eigenvalues</code> uses the matrix of $g$ as a left inverse to establish injectivity. It then invokes the pinned positive definite Gram lemma, eigenvalue positivity, and <code>trace_eq_sum_eigenvalues</code>. The sign matrix in the inverse formula and invariance under conjugate transpose make the squared Frobenius sum of $B$ equal to that of the matrix of $g$. Through the forwarding theorem, <code>gap</code> uses the resulting spectral sum to select an eigenvalue at least its average, then uses positivity for the logarithmic gap argument. <code>cover</code> calls <code>gap</code> for the same $g$. This chain uses the full trace and positivity. [Archive calls and scope](../sources/SOURCES.md#ch07-schur-horn-sources)

Another archive calculation orthonormalizes the columns of an injective matrix using its positive Gram spectrum. Its <code>KyFanDet</code> bounds a determinant of a compression by a product of the leading positive eigenvalues. That bound feeds the spectral partial sums of a polar product in <code>PI.ET.Horn</code> and is instantiated in <code>exp_triangle_inequality</code>. Lemma 1 in this chapter concerns the additive trace maximum, and Theorem 2 concerns realizing a prescribed diagonal. The fixed Mathlib pin supplies the Hermitian eigendata, trace and stochastic decomposition. The complete additive trace and diagonal-realization proofs here are classical textbook arguments [Expository]. [Pinned declarations, direct supplies and consumers](../sources/SOURCES.md#ch07-schur-horn-sources)
