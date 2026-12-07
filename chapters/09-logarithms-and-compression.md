# Logarithms and compression

## Motivation

A positive Hermitian matrix $A$ defines the metric $(x,y)\mapsto x^\dagger Ay$, where $\dagger$ denotes conjugate transpose. On a subspace $W$ with Euclidean orthonormal frame $Q$, the restricted metric has Gram matrix $Q^\dagger A Q$. Its determinant is the squared volume of the frame in the new metric. The logarithm of this volume is $\tfrac12\log\det(Q^\dagger A Q)$, the kind of archimedean term that enters a Hermitian lattice degree with a minus sign. [Chapter 9, §9.1](09-heights-slopes-and-near-orthogonality.md#finite-dimensional-logarithmic-compression)

There is another scalar to compute. Take the Hermitian logarithm $H$ of $A$, restrict its form to the same frame, and take the trace $\operatorname{tr}(Q^\dagger H Q)$. How do these two operations compare, and when do they give the same answer? The short argument in Chapter 12 uses scalar log concavity. Here we use its probability weights and work through the exponential tangent argument in the archived proof. [Chapter 12, compression of a positive Gram matrix](12-finite-spans-diagonal-tensors.md#compression-of-a-positive-gram-matrix)

The orthonormal eigenbasis, positive spectrum and unique Hermitian logarithm used here are proved in the [finite-dimensional spectral companion](09-hermitian-spectral-foundation.md).

## Worked examples

### A line that mixes two eigenvalues

Take $A=\operatorname{diag}(1,4)$, $H=\operatorname{diag}(0,\log 4)$ and $Q=q=(1,1)^{\mathsf T}/\sqrt2$. The line runs along the diagonal of the coordinate plane. Its frame satisfies $q^\dagger q=(1+1)/2=1$. Multiplying first by the two diagonal matrices gives
$$
Aq=\frac{1}{\sqrt2}\begin{pmatrix}1\\4\end{pmatrix},
\qquad
Hq=\frac{1}{\sqrt2}\begin{pmatrix}0\\\log 4\end{pmatrix}.
$$
Multiplying on the left by $(1,1)/\sqrt2$ gives $q^\dagger A q=[5/2]$ and $q^\dagger H q=[(\log 4)/2]=[\log 2]$. Thus $\log 2<\log(5/2)$. The weights $1/2,1/2$ average the eigenvalues $1,4$ before the logarithm on the right. On the left they average the logarithms of those eigenvalues. If $Aq=qN$, left multiplication by $q^\dagger$ would force $N=[5/2]$. In fact $Aq-q(5/2)=(-3,3)^{\mathsf T}/(2\sqrt2)$, so this line is moved out of itself by $A$.

### An invariant plane with a mixed frame

Take $A=\operatorname{diag}(4,4,9)$ and $H=\operatorname{diag}(a,a,b)$, where $a=\log 4$ and $b=\log 9$. Put $u=(3,4i,0)^{\mathsf T}/5$ and $v=(0,0,1)^{\mathsf T}$. They have norm one and disjoint support. The plane they span meets the first two coordinates in the line through $u$. Neither $e_1$ nor $e_2$ lies in the plane, so it is not a coordinate plane. We have $Au=4u$, $Av=9v$, $Hu=au$ and $Hv=bv$.

Use the columns $q_1=(u+v)/\sqrt2$ and $q_2=(u-v)/\sqrt2$. Both squared norms are $(1+1)/2=1$, and their inner product is $(1-1)/2=0$. In coordinates,
$$
Q=\frac1{\sqrt2}\begin{pmatrix}3/5&3/5\\4i/5&4i/5\\1&-1\end{pmatrix}.
$$
The columns of $AQ$ are $(4u+9v)/\sqrt2$ and $(4u-9v)/\sqrt2$. Taking inner products with $q_1,q_2$ gives the diagonal entries $(4+9)/2$ and the off-diagonal entries $(4-9)/2$. For $HQ$ the columns are $(au+bv)/\sqrt2$ and $(au-bv)/\sqrt2$, giving
$$
Q^\dagger A Q=\frac12\begin{pmatrix}13&-5\\-5&13\end{pmatrix},
\qquad
Q^\dagger H Q=\frac12\begin{pmatrix}a+b&a-b\\a-b&a+b\end{pmatrix}.
$$
The trace is $a+b=\log 36$, while the determinant of the first compression is $(169-25)/4=36$. The intertwining matrix is $N=Q^\dagger A Q$. Indeed the columns of $QN$ are $(13q_1-5q_2)/2=(4u+9v)/\sqrt2$ and $(-5q_1+13q_2)/2=(4u-9v)/\sqrt2$, the two columns of $AQ$.

The change of basis $V=\tfrac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$ takes $Q$ to $QV=[u\ v]$. It diagonalizes $N$ to $\operatorname{diag}(4,9)$. The new columns have weights $(9/25,16/25,0)$ and $(0,0,1)$ in the ambient eigenbasis. The first column occupies two coordinates, both with eigenvalue $4$. Equality depends on the eigenvalues on the support of a column in this new frame.

### Dropping the isometry condition

In dimension one take $A=[1]$, $H=[0]$ and $Q=[1/2]$. This column is injective and $Q^\dagger A Q=[1/4]$ still has positive determinant. But $Q^\dagger Q=[1/4]$, so the proposed inequality reads $0\le\log(1/4)<0$. The sole column weight is $1/4$. The normalization of the weights is essential even when every logarithm exists.

## Definitions and hypotheses

Let $\iota$ and $\kappa$ be finite index sets. The predicate `IsLog H A` of the archive gives a square matrix $U$ on $\mathbb C^\iota$ and a family $d_j\in\mathbb R$, with
$$
UU^\dagger=I_\iota,\qquad
H=U\operatorname{diag}(d_j)U^\dagger,\qquad
A=U\operatorname{diag}(e^{d_j})U^\dagger.
$$
Since $U$ is square, its right inverse $U^\dagger$ is also its left inverse. In these formulas real diagonal entries are viewed as complex numbers. In particular $A$ is positive definite and $H$ is Hermitian. These simultaneous spectral formulas furnish all the logarithm data needed here.

The matrix $Q$ has rows indexed by $\iota$ and columns indexed by $\kappa$ and satisfies $Q^\dagger Q=I_\kappa$. In particular $\|Qx\|=\|x\|$, so $Q$ is injective. A compression $Q^\dagger XQ$ expresses the restriction of the form of $X$ to $W=\operatorname{Ran}Q$ in the frame $Q$. For $X=A$ the compression represents the restriction of the operator itself when $AW\subseteq W$.

## Two lemmas

### The scalar exponential gap

Let $w_j\ge0$ with $\sum_j w_j=1$, and put $m=\sum_j w_je^{d_j}$. At least one $w_j$ is positive, hence $m>0$. Define $t_j=d_j-\log m$. The function $e^t-1-t$ vanishes at $0$, decreases for $t<0$ and increases for $t>0$, as its derivative is $e^t-1$. Therefore $e^t\ge 1+t$, with equality precisely at $t=0$. Using $e^{t_j}=e^{d_j}/m$, we get
$$
\sum_j w_j(e^{t_j}-1-t_j)
=\frac{1}{m}\sum_j w_je^{d_j}-1-\sum_j w_jd_j+\log m
=\log m-\sum_j w_jd_j.
$$
Each term on the left is nonnegative, so $\sum_j w_jd_j\le\log m$. Equality requires each positive-weight term to vanish. Equivalently, $d_j=\log m$, or $e^{d_j}=m$, for all $j$ with $w_j>0$. Those support equalities also make the gap vanish. Weights zero impose no restriction.

### Diagonal entries of a compressed diagonal matrix

For any complex matrix $C$ with these row and column indices and any real family $f_j$, entrywise multiplication gives
$$
(C^\dagger\operatorname{diag}(f_j)C)_{kk}
=\sum_j\overline{C_{jk}} f_j C_{jk}
=\sum_j |C_{jk}|^2 f_j.
$$
No condition on the column rank is needed for this identity. When $C^\dagger C=I_\kappa$, taking $f_j=1$ shows that each column's weights sum to one.

## Theorem and proof

**Logarithmic compression and equality rigidity.** Under the stated hypotheses, $\det(Q^\dagger A Q)$ is a strictly positive real number and
$$
\operatorname{Re}\operatorname{tr}(Q^\dagger H Q)
\le \log\operatorname{Re}\det(Q^\dagger A Q).
$$
If equality holds, there is a matrix $N$ on $\mathbb C^\kappa$ such that $AQ=QN$. It is uniquely $Q^\dagger A Q$, and $W$ is $A$-invariant.

**Choose the eigenbasis after compression.** Write $B=Q^\dagger A Q$ and $L=Q^\dagger H Q$. Then $B$ is Hermitian. For $x\ne0$,
$$
x^\dagger Bx
=\sum_j e^{d_j}|(U^\dagger Qx)_j|^2>0
$$
because $Q$ is injective and $U$ is unitary. By the finite-dimensional Hermitian spectral theorem choose unitary $V$ with $V^\dagger B V=\operatorname{diag}(m_k)$. In particular each $m_k>0$ by evaluating the positive form on the corresponding unit eigenvector. Set $C=U^\dagger QV$ and $w_{jk}=|C_{jk}|^2$. Then
$$
C^\dagger C=V^\dagger Q^\dagger UU^\dagger QV=I_\kappa.
$$
For each $k$, the weights $w_{jk}$ form a probability distribution. Applying the diagonal-entry lemma with $f_j=e^{d_j}$ and with $f_j=d_j$ gives
$$
m_k=\sum_j w_{jk}e^{d_j},
\qquad
(V^\dagger L V)_{kk}=\sum_j w_{jk}d_j.
$$
Only the diagonal entries of $V^\dagger L V$ are needed.

**Recover trace and determinant.** Trace is unchanged by this similarity by cyclicity. Determinants are unchanged because $\det V^\dagger\det V=1$. Thus
$$
\operatorname{Re}\operatorname{tr}(L)=\sum_k\sum_j w_{jk}d_j,
\qquad
\det B=\prod_k m_k>0,
\qquad
\log\operatorname{Re}\det B=\sum_k\log m_k.
$$
The trace is real because each of the displayed diagonal entries is real. The eigenvalues, their weighted-average expressions and their product all lie in the positive real domain of the scalar logarithm. Summing the scalar exponential inequalities now proves the desired bound.

**Recover the intertwining matrix.** Equality of the two sums makes each column gap vanish. If $C_{jk}\ne0$ the scalar lemma gives $e^{d_j}=m_k$. If $C_{jk}=0$ both sides of $e^{d_j}C_{jk}=C_{jk}m_k$ vanish anyway. All the entrywise identities assemble into
$$
\operatorname{diag}(e^{d_j})C=C\operatorname{diag}(m_k).
$$
Multiplying by $U$ on the left and $V^\dagger$ on the right gives $AQ=QN$ with $N=V\operatorname{diag}(m_k)V^\dagger=B$. Alternatively, left multiplication of any such identity by $Q^\dagger$ forces $N=B$. The identity sends every $Qx$ to $QNx\in W$. Conversely the *intertwining identity* follows from invariance alone, since $QQ^\dagger$ acts as the identity on $W$ and $AQ=QQ^\dagger AQ$ in that case.

**Dimensions.** If $\kappa$ is empty, the trace is the empty sum $0$ and the determinant is the empty product $1$. There are no column logarithms, and $AQ=QN$ holds with the unique empty square matrix $N$. An empty ambient space forces this case by injectivity. When $0<|\kappa|<|\iota|$, the proof uses $Q^\dagger Q=I_\kappa$ throughout and $QQ^\dagger$ is the projection onto the proper subspace $W$. When $|\kappa|=|\iota|$, $Q$ is unitary and the two original compressions are similarities, so both sides equal $\sum_j d_j$.

### Classical corollary: invariance implies equality

Suppose $AW\subseteq W$. Choose orthonormal eigenvectors $v_k$ of $B$ with $Bv_k=m_k v_k$. The identity $AQ=QB$ then gives $A(Qv_k)=m_k Qv_k$. Expanding $Qv_k$ in the columns of $U$ shows that any nonzero coordinate at $j$ has $e^{d_j}=m_k$. Since $m_k>0$ and the real exponential is injective, $d_j=\log m_k$ on that support. Therefore $H(Qv_k)=(\log m_k)Qv_k$. Multiplying by $Q^\dagger$ shows that $Lv_k=(\log m_k)v_k$. Taking the trace proves equality, including the empty case by the conventions above. This converse is a classical deduction from the spectral formulas. The archived theorem states the forward inequality and rigidity implication.

## Notes

### Where the archive uses equality

The immediate consumer is `GlobalTheory.ClassFin.ss_of_harm`. It starts from a finite family $g_s$ with inverse pairing $g_{\tau(s)}g_s=I$ for a permutation $\tau$, together with the given `Harm` witnesses $\operatorname{IsLog}(H_s,g_s^\dagger g_s)$ and $\sum_s H_s=0$. For a common invariant subspace with frame $Q$, it writes $g_sQ=QR_s$ and applies the theorem to $A_s=g_s^\dagger g_s$. The compressed Gram determinant is $|\det R_s|^2$. The relation $R_{\tau(s)}R_s=I$ cancels the sum of its logarithms, and $\sum_s H_s=0$ cancels the sum of the compressed traces. The termwise nonnegative gaps therefore all vanish. The theorem now makes $W$ invariant under $A_s$. Because $g_sW=W$, it follows that $g_s^\dagger W=A_sW\subseteq W$, so $W^\perp$ is invariant under each $g_s$. The harmonic witnesses and inverse pairing are premises at this call. The separate harmonic-model existence input used downstream, `exists_conj_harm_of_span`, is proved under its full-span hypotheses in the [harmonic conjugation companion](09-harmonic-conjugation-and-energy.md). [Chapter 12, harmonicity and inverse pairing](12-finite-spans-diagonal-tensors.md#harmonicity-and-inverse-pairing-give-orthogonal-complements)

The shared Gram-volume expression explains the link to the [integral frames companion](09-integral-frames-and-arithmetic-degree.md#definitions-and-conventions) and to the [Harder–Narasimhan degree convention](09-harder-narasimhan-slope-filtration.md#definitions-and-conventions). The actual call above gives invariant complements for a harmonic family. The lattice degrees also involve integral indices and the metric factors over all embeddings.

### Classical references and Lean correspondence

Davis's projection inequality is an operator-level antecedent. Hansen and Pedersen give operator and trace forms of Jensen's inequality. For the trace form, their proof takes an eigenbasis of a compressed sum and applies scalar Jensen to the spectral weights. The chapter's tangent-gap computation and support argument follow the archived finite-matrix proof. [Davis, 1957, pp. 42–43](https://doi.org/10.1090/S0002-9939-1957-0084120-4) · [Hansen–Pedersen, author preprint v1, Theorem 2.4 and its proof](https://arxiv.org/pdf/math/0204049v1)

- `AdelicPair.lean:50–55` defines `IsLog` and `Harm`.
- `TraceLogLeLogDet.lean:8–45` gives `jensen_exp`, including the positive average and the zero-gap support condition.
- `TraceLogLeLogDet.lean:47–54` gives `compress_diag` by expanding a matrix entry. Lines 56–62 give `exists_diag` via the Hermitian eigenvector unitary and real eigenvalues.
- `TraceLogLeLogDet.lean:64–119` gives `trace_log_le_log_det`. The proof identifies the determinant product and the trace sum before summing the scalar inequalities. Its final witness is $V\operatorname{diag}(m_k)V^\dagger$.
- `ExistsIsometryMatrixRange.lean:39–115` gives `ss_of_harm`, with the compression theorem called at line 85 and rigidity used at line 93.

The proof and examples are **[Expository]**. The listed archive bodies are **[Lean, read]**. The prior export traversal supplies **[Checked]** declaration reachability for the main compression theorem and its consumer. Independent review and kernel replay for this companion remain **[Open]**. [Source register](../sources/SOURCES.md#ch09-log-compression-sources)

[Back to Chapter 9](09-heights-slopes-and-near-orthogonality.md#finite-dimensional-logarithmic-compression)
