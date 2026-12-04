# Davis–Kahan and Hermitian spectral subspaces

**Motivation [Expository].** A Hermitian Gram matrix can have several large eigenvalues that are close together or equal. If the group of large eigenvalues is separated from the rest, its joint eigenspace is a natural object to compare after a perturbation. Its orthogonal projection measures how much of any vector lies in that space. The [published Weyl bound](07-hermitian-minmax.md#perturbation-in-operator-norm) controls the movement of the ordered eigenvalues. Here we use that bound to control the change in the projection and the largest angle between the two subspaces.

## Two rotations by hand

**Example 1 (a line in two dimensions).** Take $A=\operatorname{diag}(2,0)$, and rotate its top unit eigenvector $e_1$ to $v=(12,5)^{\mathsf T}/13$. Put $B=2vv^\ast$, so the eigenvalues of both matrices are $2,0$. With $P=e_1e_1^\ast$ and $Q=vv^\ast$,
$$
P-Q=\frac{1}{169}\begin{pmatrix}25&-60\\-60&-25\end{pmatrix},
\qquad
(P-Q)^2=\frac{25}{169}I_2.
$$
Hence $\|P-Q\|_2=5/13$. The angle between the two lines has cosine $12/13$ and sine $5/13$. Since $B-A=2(Q-P)$, the perturbation has norm $\varepsilon=10/13<1=\delta/2$. The bound we will prove reads $5/13\le (10/13)/(2-10/13)=5/8$.

**Example 2 (a plane with a repeated top eigenvalue).** Take $A=\operatorname{diag}(4,4,1)$ and keep $e_1$ fixed while rotating $e_2$ toward $e_3$. Use $v=(24e_2+7e_3)/25$ and $w=(-7e_2+24e_3)/25$. The orthonormal columns $e_1,v,w$ give $B=4e_1e_1^\ast+4vv^\ast+ww^\ast$. The old and new top planes have projections $P=e_1e_1^\ast+e_2e_2^\ast$ and $Q=e_1e_1^\ast+vv^\ast$. On $\operatorname{span}(e_2,e_3)$,
$$
(P-Q)|_{\operatorname{span}(e_2,e_3)}
=\frac{1}{625}\begin{pmatrix}49&-168\\-168&-49\end{pmatrix}.
$$
Its square is $(49/625)I_2$, and $P-Q$ annihilates $e_1$. The two bases overlap in a diagonal matrix with entries $1,24/25$, so the two angle sines are $0,7/25$. Here $A=I+3P$, $B=I+3Q$, $\delta=3$, and $\varepsilon=21/25<3/2$. The theorem gives $7/25\le (21/25)/(3-21/25)=7/18$. Any orthonormal basis of either top plane gives the same projection.

## Projections and principal angles

All spaces below use the standard Hermitian inner product $x^\ast y$ on complex column vectors. For a rectangular matrix $M$, $\|M\|_2=\sup_{\|x\|_2\le 1}\|Mx\|_2$ is the induced Euclidean operator norm. For Hermitian $H$, write its eigenvalues in decreasing order as $\lambda_1(H)\ge\cdots\ge\lambda_n(H)$, repeated with multiplicity. If $\lambda_r(H)>\lambda_{r+1}(H)$, the top-$r$ space is the direct sum of the full eigenspaces with eigenvalues at least $\lambda_r(H)$. With orthonormal columns $U$ spanning a subspace, $UU^\ast$ is its orthogonal projection. Indeed, it fixes $\operatorname{ran}U$ and kills its orthogonal complement.

For two $r$-dimensional subspaces with orthonormal column matrices $U,V$, let $C=U^\ast V$. If $\sigma_1\ge\cdots\ge\sigma_r$ are its singular values, define the principal angles by $\theta_i=\arccos\sigma_i$. Each $\sigma_i$ lies in $[0,1]$ because $U^\ast$ is a contraction and $V$ is an isometry. Under a change of the two bases by $r\times r$ unitaries $S,T$, the overlap matrix becomes $S^\ast CT$ and the squared singular values are unchanged by the unitary conjugation of $C^\ast C$. Write $\theta_{\max}=\theta_r$ for $r>0$.

**Lemma 1 (projection distance [Expository]).** For $P=UU^\ast$ and $Q=VV^\ast$ of the same positive rank,
$$
\|P-Q\|_2=\|(I-P)Q\|_2=\|(I-Q)P\|_2=\sin\theta_{\max}.
$$

*Proof.* The norm of $(I-P)Q=(I-P)VV^\ast$ equals that of $(I-P)V$. One inequality uses $\|V^\ast\|_2=1$, and the other follows by testing on $Vz$ for unit $z$. For every such $z$,
$$
\|(I-P)Vz\|_2^2=z^\ast(I-C^\ast C)z.
$$
Diagonalize $C^\ast C$ in an orthonormal basis. The maximum of this expression is $1-\sigma_r^2$. Exchanging the two spaces replaces $C$ by $C^\ast$. In a singular value decomposition $C=S\operatorname{diag}(\sigma_i)T^\ast$, $C$ and $C^\ast$ have the same singular values, including zero. To see the decomposition, diagonalize $C^\ast C$ with an orthonormal eigenbasis $t_i$. The vectors $Ct_i/\sigma_i$ for $\sigma_i>0$ are orthonormal, and $Ct_i=0$ for $\sigma_i=0$. Completing the former vectors to a basis gives $S$, while $T$ has columns $t_i$.

For any $x$,
$$
(P-Q)x=P(I-Q)x-(I-P)Qx.
$$
The two terms lie in orthogonal ranges. The norm of an adjoint equals the original norm by taking the supremum of the absolute inner product over pairs of unit vectors. Put $s=\sqrt{1-\sigma_r^2}$. By the two one-sided norms already computed and $\|P(I-Q)\|_2=\|(I-Q)P\|_2$,
$$
\|(P-Q)x\|_2^2\le s^2\big(\|(I-Q)x\|_2^2+\|Qx\|_2^2\big)=s^2\|x\|_2^2.
$$
The reverse bound follows from $(P-Q)Q=-(I-P)Q$ and $\|Q\|_2=1$. This also covers orthogonal directions and intersections, where singular values can be zero or one. $\square$

## An ordered Sylvester equation

**Lemma 2 (operator-norm inverse bound [Expository]).** Let $L$ and $H$ be Hermitian matrices of positive sizes $m$ and $r$, with $\lambda_{\max}(L)=a<b=\lambda_{\min}(H)$. Put $d=b-a$. For every $m\times r$ matrix $F$, the equation $LX-XH=-F$ has a unique solution and $\|X\|_2\le\|F\|_2/d$.

*Proof.* Let $L_0=L-aI_m$ and $H_0=H-aI_r$, so $L_0X-XH_0=LX-XH$. For $t\ge 0$ define $K(t)=e^{tL_0}F e^{-tH_0}$. In orthonormal spectral coordinates the two exponentials have positive diagonal entries, with maxima $1$ and $e^{-td}$ respectively. Unitary invariance and submultiplicativity give
$$
\|K(t)\|_2\le e^{-td}\|F\|_2.
$$
Consequently the integrals $X_T=\int_0^T K(t)\,dt$ converge in operator norm as $T\to\infty$. For $T'\ge T$ their difference has norm at most $\|F\|_2 e^{-Td}/d$. Finite-dimensional completeness gives the limit, and the same integral norm bound from $0$ gives
$$
X=\int_0^\infty e^{tL_0}F e^{-tH_0}\,dt,
\qquad
\|X\|_2\le \int_0^\infty e^{-td}\|F\|_2\,dt=\frac{\|F\|_2}{d}.
$$
Each exponential can be differentiated in its diagonal coordinates. The product rule gives $K'(t)=L_0K(t)-K(t)H_0$. Integration on $[0,T]$ yields $L_0X_T-X_TH_0=K(T)-F$. Since $K(T)\to0$ and fixed matrix multiplication is continuous, $LX-XH=-F$.

If $LY-YH=0$, then $e^{tL_0}Y e^{-tH_0}$ has derivative $e^{tL_0}(L_0Y-YH_0)e^{-tH_0}=0$. It equals $Y$ at every $t$, and its norm is at most $e^{-td}\|Y\|_2$. Letting $t\to\infty$ gives $Y=0$. The factor $1/d$ is attained when $L=[a]$, $H=[b]$, and $F=[1]$. $\square$

## The top-cluster bound

**Theorem (finite Hermitian Davis–Kahan bound [Expository]).** Let $A$ and $B=A+E$ be Hermitian $n\times n$ matrices. Suppose $1\le r<n$,
$$
\delta=\lambda_r(A)-\lambda_{r+1}(A)>0,\qquad
\varepsilon=\|E\|_2<\delta/2.
$$
Let $P$ and $Q$ be the orthogonal projections onto the top-$r$ spaces of $A$ and $B$, respectively. Then
$$
\|P-Q\|_2=\sin\theta_{\max}\le \frac{\varepsilon}{\delta-\varepsilon}.
$$

*Proof.* By the [published Weyl inequality](07-hermitian-minmax.md#perturbation-in-operator-norm), with its ascending list reversed, $\lambda_r(B)\ge\lambda_r(A)-\varepsilon$ and $\lambda_{r+1}(B)\le\lambda_{r+1}(A)+\varepsilon$. Subtraction gives $\lambda_r(B)-\lambda_{r+1}(B)\ge\delta-2\varepsilon>0$, so the second top-$r$ space is defined. Furthermore
$$
\lambda_r(B)-\lambda_{r+1}(A)\ge\delta-\varepsilon,\qquad
\lambda_r(A)-\lambda_{r+1}(B)\ge\delta-\varepsilon.
$$
For any $i\le r<j$, monotonicity gives $\lambda_i(B)-\lambda_j(A)\ge\lambda_r(B)-\lambda_{r+1}(A)$ and $\lambda_i(A)-\lambda_j(B)\ge\lambda_r(A)-\lambda_{r+1}(B)$. Thus the minimum distance for each cross pair of blocks is attained at their facing endpoints. The first of the two distances supplies the denominator below.

Choose orthonormal eigenvector columns $U_-$ for the bottom $n-r$ eigenvalues of $A$ and $V$ for the top $r$ eigenvalues of $B$. Put $L=U_-^\ast A U_-$ and $H=V^\ast B V$. Then $AU_-=U_-L$, so $U_-^\ast A=LU_-^\ast$ by Hermiticity, and $BV=VH$. Multiplying $(A+E)V=VH$ on the left by $U_-^\ast$ gives
$$
L(U_-^\ast V)+U_-^\ast EV=(U_-^\ast V)H.
$$
Thus $X=U_-^\ast V$ solves $LX-XH=-F$ with $F=U_-^\ast EV$. The columns are isometric, so $\|F\|_2\le\varepsilon$. The eigenvalues of $L$ and $H$ are precisely the two blocks used in the first cross distance, with $d=\lambda_r(B)-\lambda_{r+1}(A)\ge\delta-\varepsilon$. Lemma 2 gives $\|X\|_2\le\varepsilon/(\delta-\varepsilon)$.

Since $I-P=U_-U_-^\ast$ and $Q=VV^\ast$, $(I-P)Q=U_-X V^\ast$. Left multiplication by $U_-$ preserves vector norms, and $V^\ast$ maps the unit ball onto the unit ball by testing on $Vz$. Hence $\|(I-P)Q\|_2=\|X\|_2$. Lemma 1 now proves both claims. $\square$

## Boundaries and counterexamples

**Endpoint ranks and multiplicities.** At $r=0$ both projections are zero, and at $r=n$ both are $I_n$. Their difference is zero and these cases require no gap parameter. There is no largest principal angle for rank zero. Repeated eigenvalues within either block are allowed. The strict gaps place each full repeated eigenspace on one side of the cut, and any orthonormal eigenbasis within it is valid. Even with arbitrary orthonormal bases of the two invariant blocks, the proof works with their Hermitian compressions $L,H$.

**A collapsing gap.** For $t>0$, scale both matrices of Example 1 by $t$. The perturbation norm is $10t/13\to0$, the gap is $2t\to0$, and the strict half-gap hypothesis holds for every $t$. The projectors stay fixed and their distance stays $5/13$. Absolute smallness of a perturbation alone therefore gives no uniform modulus as the gap closes.

**A nonnormal example with fixed real spectra.** For $0<t\le 1/4$ put
$$
A_t=\begin{pmatrix}1&0&0\\0&0&2/t\\0&0&-1\end{pmatrix},
\qquad B_t=A_t+t e_3e_1^\ast.
$$
Both matrices are block lower triangular for the split after the first coordinate, with diagonal blocks $[1]$ and $\begin{pmatrix}0&2/t\\0&-1\end{pmatrix}$. They have simple eigenvalues $1,0,-1$, top gap $1$, and perturbation norm $t$. Both are nonnormal. For example, the squared Euclidean norms of row two and column two differ, giving distinct $(2,2)$ entries in the two adjoint products. The top right eigenspaces are the line of $e_1$ and the line of $(1,1,t/2)^{\mathsf T}$, as direct multiplication shows. Their orthogonal projections have distance
$$
\sqrt{\frac{1+t^2/4}{2+t^2/4}}\ge\frac1{\sqrt2}>\frac{t}{1-t}.
$$
This example compares orthogonal projections onto right eigenspaces. For a nonnormal operator these can differ from the algebraic spectral idempotents. Real ordered spectra and even an unchanged gap do not supply Hermitian control of the complementary block.

## The fixed sources and the Gram application

**[Lean, read] Spectral and projection ingredients.** The pinned Mathlib Hermitian spectral theorem assembles the ordered eigenvectors into a unitary diagonalization. In the linear-map proof, the orthogonal complement of the eigenspace sum is invariant; a Rayleigh-quotient extremum would produce an eigenvector if the complement were nontrivial. The direct-sum coordinates are orthogonal projections onto the eigenspaces. The pinned singular-value construction takes the ordered square roots of the eigenvalues of the adjoint times the original map. The matrix exponential has the diagonal and similarity rules used in Lemma 2. The source register gives the declarations and the distinction between these components and the classical min–max, principal-angle, and perturbation proofs. [Pinned sources and literature](../sources/SOURCES.md#ch07-davis-kahan-sources)

**[Lean, read] Rectangular SVD and an algebraic Sylvester equation.** A2 also produces a rectangular complex SVD by taking the Gram eigenbasis, normalizing the images at positive singular values, and completing the left basis. Its actual consumers include block-unitary conjugation and the polar Jacobian. A2's algebraic Sylvester argument uses coprime characteristic polynomials and Cayley–Hamilton to prove the homogeneous kernel is zero. A block conjugation proof uses the resulting injectivity to obtain a linear isomorphism. Lemma 2 adds the exponential integral and the operator-norm inverse estimate in the ordered Hermitian setting. [Declarations and direct calls](../sources/SOURCES.md#ch07-davis-kahan-sources)

**[Lean, read] The actual Gram consumer.** In the fixed archive, the inverse Gram of a single invertible group element has positive eigenvalues by injectivity and a trace sum equal to the squared Hilbert–Schmidt size. The theorem named <code>gap</code> takes that sum to find a slot at least the average, then finds an interval avoiding the logarithmic magnitudes of the slots. It calls the graded matrix producer on the same inverse Gram. There, a threshold function gives the labels $-1,0,1$ in one unitary eigenbasis. Its polynomial projections select the negative and zero label spaces, and the producer proves a quadratic norm bound on those spaces. The later <code>cover</code> proof passes the resulting grading and bounds to the finite-net comparison. A separate use of polynomial idempotents in the archive acts on a number-field representation and feeds a scalar-eigenspace decomposition after base change. [Producer and consumer declarations](../sources/SOURCES.md#ch07-davis-kahan-sources)

**[Expository] Scope for P17/P7.** The bound compares two already specified finite Hermitian spaces under a given gap and norm-smallness estimate. For a specific reference column $x$, a sufficient nonvanishing test is $\|Px\|_2>\|P-Q\|_2\|x\|_2$, which gives $\|Qx\|_2>0$ by the triangle inequality. The theorem supplies no such lower bound for a specific RH reference column. Gram positivity also requires its own input, such as injectivity of the map defining a Gram matrix, or a positive lower eigenvalue and a smaller norm perturbation. A gap between clusters can even occur in a negative definite matrix. The local Gram-class argument instead retains its marked term by character filtering and uses class independence for noncancellation. [Local Gram-class argument](07-finite-character-projector.md#gram-class-finite-character-projector) · [Reading boundary](../sources/SOURCES.md#ch07-davis-kahan-sources)
