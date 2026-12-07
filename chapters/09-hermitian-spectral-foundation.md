# The finite-dimensional Hermitian spectral theorem

## Motivation

**[Expository]** An invertible change of coordinates $G$ has Gram matrix $G^\dagger G$. Its quadratic form records the squared length $\|Gx\|^2$ of each transformed vector. An orthonormal eigenbasis identifies the principal directions of this form, and the logarithms of the positive eigenvalues measure the changes on those directions. Two questions lie behind the use of these coordinates in Chapter 9. Why is an orthonormal eigenbasis available, and why does taking the logarithms give the same matrix when a multiple eigenvalue allows different bases?

This companion to [Chapter 9](09-heights-slopes-and-near-orthogonality.md#hermitian-spectral-background) supplies the finite-dimensional argument used by the [logarithmic compression companion](09-logarithms-and-compression.md) and the [harmonic conjugation companion](09-harmonic-conjugation-and-energy.md). The same argument gives the eigenvector coordinates used in [Courant–Fischer](07-hermitian-minmax.md) and the positive spectrum used in the [continuity of the matrix logarithm](09-positive-invertible-matrix-logarithm.md).

## Two calculations

Here $\dagger$ denotes conjugate transpose and $i^2=-1$. We will use $\ell_a=\log a$ for $a>0$.

**A complex two-dimensional example.** Take
$$
A=\begin{pmatrix}3&2i\\-2i&3\end{pmatrix}.
$$
Its characteristic polynomial is $(t-3)^2-4=(t-1)(t-5)$. Multiplication gives $A(1,i)^{\mathsf T}=(1,i)^{\mathsf T}$ and $A(1,-i)^{\mathsf T}=5(1,-i)^{\mathsf T}$. The squared lengths are both $2$ and the inner product between the columns is $1+(-i)(-i)=0$. Set
$$
U=\frac1{\sqrt2}\begin{pmatrix}1&1\\i&-i\end{pmatrix},
\qquad
D=\operatorname{diag}(1,5).
$$
The column Gram matrix is $U^\dagger U=\tfrac12\operatorname{diag}(2,2)=I_2$. The row Gram is $UU^\dagger=\tfrac12\operatorname{diag}(2,2)=I_2$ as well, since the off-diagonal entry is $-i+i$. The two eigenvector equations give $AU=UD$, so $U^\dagger AU=D$. For $x=Uc$ the quadratic form is $|c_1|^2+5|c_2|^2$, strictly positive for $x\ne0$.

Let $v=(1,-i)^{\mathsf T}/\sqrt2$ and $P=vv^\dagger=\tfrac12\begin{pmatrix}1&i\\-i&1\end{pmatrix}$. The two eigenspaces have projections $I_2-P$ and $P$. We recover $A=I_2+4P$, and replacing $1,5$ by $0,\ell_5$ gives
$$
L=\log A=\frac{\ell_5}{2}\begin{pmatrix}1&i\\-i&1\end{pmatrix}.
$$
Since $P^2=P$, every positive power of $L$ equals the corresponding scalar power of $\ell_5$ times $P$. The exponential series gives $\exp L=I_2+(5-1)P=A$. The same coordinates give a Gram factor $S=I_2+(\sqrt5-1)P$. It is Hermitian and $S^\dagger S=I_2+(2(\sqrt5-1)+(\sqrt5-1)^2)P=A$.

**A three-dimensional example with a double eigenvalue.** Take
$$
B=\frac19\begin{pmatrix}20&4&4\\4&26&8\\4&8&26\end{pmatrix},
\qquad
a=\frac13\begin{pmatrix}2\\-2\\1\end{pmatrix},\quad
b=\frac13\begin{pmatrix}2\\1\\-2\end{pmatrix},\quad
v=\frac13\begin{pmatrix}1\\2\\2\end{pmatrix}.
$$
For $R=vv^\dagger$ we have $B=2I_3+2R$. The numerators of the three pairwise inner products $a^\dagger b,a^\dagger v,b^\dagger v$ are $4-2-2$, $2-4+2$ and $2+2-4$, all zero. Each squared length is $(4+4+1)/9=1$. Hence $Ra=Rb=0$ and $Rv=v$, yielding $Ba=2a$, $Bb=2b$ and $Bv=4v$. With
$$
U=\frac13\begin{pmatrix}2&2&1\\-2&1&2\\1&-2&2\end{pmatrix},
\qquad D=\operatorname{diag}(2,2,4),
$$
the checked products give $U^\dagger U=I_3$ and $BU=UD$. The rows also have squared length one, and their pairwise products have numerators $-4+2+2$, $2-4+2$ and $-2-2+4$, so $UU^\dagger=I_3$. Therefore $U^\dagger BU=D$. For $x=Uc$, $x^\dagger Bx=2|c_1|^2+2|c_2|^2+4|c_3|^2>0$ when $x\ne0$.

To see the freedom inside the repeated eigenspace, let
$$
W=\begin{pmatrix}1/\sqrt2&i/\sqrt2&0\\i/\sqrt2&1/\sqrt2&0\\0&0&1\end{pmatrix}.
$$
Its first two columns have squared length one and mutual inner product $(i-i)/2=0$. They are perpendicular to the third column, so $W^\dagger W=I_3$. Then $U'=UW$ has Gram matrix $W^\dagger U^\dagger UW=I_3$. Its first two columns are $(a+ib)/\sqrt2$ and $(ia+b)/\sqrt2$, both still eigenvectors for $2$. Thus $(U')^\dagger B U'=W^\dagger DW=D$. Both bases give the identical logarithm because the sum of the first two column projections is $I_3-R$ in either basis.
$$
\log B=\ell_2(I_3-R)+\ell_4 R=\ell_2 I_3+\frac{\ell_2}{9}\begin{pmatrix}1&2&2\\2&4&4\\2&4&4\end{pmatrix}.
$$
The projections $I_3-R$ and $R$ have product zero and square to themselves. Taking powers in the exponential series gives $2(I_3-R)+4R=B$. The Hermitian Gram factor $T=\sqrt2(I_3-R)+2R$ squares to the same matrix.

## Definitions and elementary lemmas

Use column coordinates on $\mathbb C^n$ and the inner product $\langle x,y\rangle=x^\dagger y$, conjugate linear in the first argument and linear in the second. The adjoint satisfies $\langle Ax,y\rangle=\langle x,A^\dagger y\rangle$. A matrix is **Hermitian** if $A=A^\dagger$. On a finite-dimensional inner product space, the corresponding condition is **self-adjointness**, $\langle Tx,y\rangle=\langle x,Ty\rangle$ for all $x,y$. Every orthonormal coordinate basis sends this identity to Hermiticity of the representing matrix. A **unitary** square matrix satisfies $U^\dagger U=UU^\dagger=I_n$. The $(j,k)$ entry of $U^\dagger U$ is the inner product of columns $j,k$. Orthonormal columns give $U^\dagger U=I_n$, making $U$ injective and hence invertible in the same dimension. Thus its inverse is $U^\dagger$ and the row identity follows too.

An **eigenvector** is a nonzero vector $v$ satisfying $Tv=\lambda v$. The **eigenspace** $E_\lambda=\ker(T-\lambda I)$ includes zero. In finite complex dimension the spectrum consists of the scalars for which $T-\lambda I$ is singular, equivalently the eigenvalues. We use $n=0$ as well. The unique empty square matrix equals the zero and identity matrices in that dimension, and its trace is the empty sum $0$ and its determinant the empty product $1$. Its only basis is the empty basis and its spectrum is empty.

**Lemma 1 (a first eigenvector and real eigenvalues).** Any linear map on a nonzero finite-dimensional complex vector space has an eigenvector. For a self-adjoint map on a finite-dimensional complex inner product space, every eigenvalue is real.

**Proof.** In any basis, the polynomial $\det(tI-T)$ is monic of degree $n$, with the leading term coming from $t$ in all $n$ diagonal slots. The fundamental theorem of algebra gives a complex root. The resulting singular matrix $\lambda I-T$ has a nonzero kernel vector. For a self-adjoint $T$ and any eigenvector $v$, the identity $\langle v,Tv\rangle=\langle Tv,v\rangle$ reads $\lambda\|v\|^2=\bar\lambda\|v\|^2$. Canceling the positive squared norm proves reality.

**Lemma 2 (removing one direction).** If $v$ is a unit eigenvector of a self-adjoint $T$ on $E$, then $V=v^\perp$ is invariant and the restriction $T|_V$ is self-adjoint for the inherited inner product. Also $E=\mathbb Cv\oplus V$ and $\dim V=\dim E-1$.

**Proof.** For $x\in V$ and $Tv=\lambda v$ we have
$$
\langle v,Tx\rangle=\langle Tv,x\rangle=\bar\lambda\langle v,x\rangle=0.
$$
Thus $Tx\in V$. The self-adjoint identity on pairs of vectors in $V$ now holds for the restriction. Every $x$ splits as $\langle v,x\rangle v+(x-\langle v,x\rangle v)$, with the second term in $V$. The intersection is zero because $v$ is a unit vector. This proves the dimension assertion.

## The spectral theorem and its consequences

**Theorem 3 (finite Hermitian spectral theorem).** A self-adjoint map on a finite-dimensional complex inner product space has an orthonormal basis of eigenvectors with real eigenvalues. For a Hermitian matrix $A$ in standard coordinates, there are a unitary matrix $U$ and a real diagonal matrix $D$ such that $U^\dagger AU=D$ and $A=UDU^\dagger$.

**Proof.** Induct on dimension. The empty basis works in dimension zero. Otherwise Lemma 1 gives a nonzero eigenvector with real eigenvalue. Divide by its norm and apply Lemma 2. By the induction hypothesis there is an orthonormal eigenbasis for the self-adjoint restriction to $v^\perp$. Those are still eigenvectors for $T$, and adjoining $v$ gives the required basis. In standard matrix coordinates let $U$ have these vectors as its columns, numbered in any order, and let $D_{jj}=\lambda_j$ be their eigenvalues in that order. The column Gram identity and the square dimension give both unitary identities. The eigenvector equations give $AU=UD$. Multiplying on the left by $U^\dagger$ gives $U^\dagger AU=D$, and multiplying $AU=UD$ on the right by $U^\dagger$ gives $A=UDU^\dagger$. Conversely $UDU^\dagger$ is Hermitian whenever $D$ is real diagonal. In these coordinates $\det(tI-A)=\prod_j(t-\lambda_j)$, giving the algebraic multiplicities. For each distinct value $\lambda$, the equation $(D-\lambda I)c=0$ specifies exactly the span of the basis columns with that value. Thus its dimension is the same multiplicity.

**Corollary 4 (positivity and spectral floors).** A Hermitian matrix is **positive definite**, meaning $x^\dagger Ax>0$ for every $x\ne0$, exactly when all its eigenvalues are positive. For real $m$, all its eigenvalues are at least $m$ exactly when $x^\dagger Ax\ge m\|x\|^2$ for every $x$.

**Proof.** Put $c=U^\dagger x$. Then $x^\dagger Ax=\sum_j\lambda_j|c_j|^2$ and $\|x\|^2=\sum_j|c_j|^2$. Positive eigenvalues make the first sum positive when at least one coefficient is nonzero. A floor $m$ gives the inequality term by term. Conversely a unit basis eigenvector tests each diagonal coefficient. In dimension zero both statements hold vacuously, and a minimum eigenvalue is used only in positive dimension. In particular $G^\dagger G$ is positive definite for invertible $G$ since $x^\dagger G^\dagger Gx=\|Gx\|^2$.

**Lemma 5 (applying a function on a finite spectrum).** For a function $f:\sigma(A)\to\mathbb C$, the operator
$$
f(A)=U\operatorname{diag}\big(f(\lambda_1),\ldots,f(\lambda_n)\big)U^\dagger
$$
depends only on $A$ and the values of $f$ on its spectrum. If $f$ is real-valued then $f(A)$ is Hermitian.

**Proof.** Each distinct eigenspace $E_\lambda$ is specified by $A$. Its orthogonal projection $P_\lambda$ is characterized by $P_\lambda x\in E_\lambda$ and $x-P_\lambda x\perp E_\lambda$. These conditions determine the projected vector uniquely because the difference of two candidates belongs to $E_\lambda\cap E_\lambda^\perp=\{0\}$. The spectral decomposition gives the projection by summing $v_j(v_j^\dagger x)$ over the basis vectors with eigenvalue $\lambda$. Consequently $f(A)=\sum_{\lambda\in\sigma(A)} f(\lambda)P_\lambda$, independent of all basis choices. Each projection is Hermitian, so the sum is Hermitian for real coefficients.

There is an equivalent polynomial formula. For a nonempty spectrum use
$$
p(t)=\sum_{\lambda\in\sigma(A)} f(\lambda)
\prod_{\substack{\mu\in\sigma(A)\\\mu\ne\lambda}}\frac{t-\mu}{\lambda-\mu}.
$$
Substitution at a spectral value gives $p(\lambda)=f(\lambda)$ because every other term contains a zero factor and the selected product is one. From $A^k=UD^kU^\dagger$ for $k\ge0$, including the identity at $k=0$, ordinary polynomial evaluation gives $p(A)=f(A)$. In dimension zero the empty projection sum is the unique matrix and the zero polynomial suffices. This formula requires only a function on a finite set.

**Theorem 6 (the unique Hermitian logarithm).** If $A$ is Hermitian positive definite, then $L=\log A$ from Lemma 5 with the ordinary real logarithm is the unique Hermitian matrix satisfying $\exp L=A$. Its diagonal in the spectral basis is real and lies in the principal strip $-\pi<\operatorname{Im}z<\pi$.

**Proof.** For any diagonal expression $H=V\operatorname{diag}(d_j)V^\dagger$, powers telescope by $V^\dagger V=I_n$. The absolutely convergent matrix exponential series, bounded in operator norm by the scalar series for $e^{\|H\|}$, gives $\exp H=V\operatorname{diag}(e^{d_j})V^\dagger$. Apply this to $L=U\operatorname{diag}(\log\lambda_j)U^\dagger$, where Corollary 4 gives $\lambda_j>0$. Then $\exp L=A$ and $L$ is Hermitian. If $H$ is any Hermitian logarithm of $A$, Theorem 3 gives a diagonal expression for $H$ with real $d_j$ and unitary $V$. The exponential formula makes the same columns a spectral basis of $A$, now with eigenvalues $e^{d_j}$. The real log sends these back to $d_j$. Lemma 5 therefore gives $H=\log A$. This also shows that an exponential of a Hermitian matrix is positive definite and that the finite spectral log inverts the exponential there. In dimension zero the same identities hold for the unique matrix. The principal-strip designation agrees with the usual matrix logarithm on positive definite input. [Classical references](../sources/SOURCES.md#ch09-hermitian-spectral-foundation-sources)

## What changes for a Jordan block?

Take $J=\begin{pmatrix}1&2\\0&1\end{pmatrix}$. The characteristic polynomial is $(t-1)^2$, while $J-I_2$ sends $(x,y)^{\mathsf T}$ to $(2y,0)^{\mathsf T}$. The sole eigenspace is $\mathbb Ce_1$ and its orthogonal complement $\mathbb Ce_2$ fails invariance because $Je_2=2e_1+e_2$. The adjoint products are
$$
J^\dagger J=\begin{pmatrix}1&2\\2&5\end{pmatrix},
\qquad JJ^\dagger=\begin{pmatrix}5&2\\2&1\end{pmatrix}.
$$
They differ, so $J$ is nonnormal. A unitary diagonalization would give commuting adjoint products, and even an arbitrary eigenbasis is impossible by the one-dimensional eigenspace. The strictly positive eigenvalue list alone gives no positive quadratic form. For $x=(1,-1)^{\mathsf T}$ we have $x^\dagger Jx=0$, and for $x=(1,i)^{\mathsf T}$ the form is $2+2i$. Also $N=J-I_2$ has $N^2=0$, so $\exp N=I_2+N=J$. The finite formula using just the eigenvalue $1$ and its scalar log would give zero and miss this logarithm. A Hermitian logarithm of $J$ is impossible by Theorem 6's exponential formula, which always yields a Hermitian matrix for real $d_j$.

## Notes on the pinned proof and its uses

**[Lean, read] The inner product and the two bases.** The pinned Euclidean inner product is the dot product with conjugation on its first input. The standard basis consists of the coordinate singletons. Mathlib's <code>isSymmetric_toEuclideanLin_iff</code> identifies Hermiticity of the matrix in that basis with symmetry of its Euclidean linear map. After constructing the eigenbasis, <code>eigenvectorUnitary</code> takes the matrix whose columns are those basis vectors in standard coordinates. The orthonormal-basis change theorem supplies unitary membership. The proof of <code>conjStarAlgAut_star_eigenvectorUnitary</code> tests on each standard coordinate vector. Acting first by $U$ selects the corresponding column, $A$ multiplies that vector by its eigenvalue, and $U^\dagger$ returns it to its coordinate line. The public <code>spectral_theorem</code> reverses that conjugation. Neither matrix identity requires a nonempty index type. [Pinned declaration map](../sources/SOURCES.md#ch09-hermitian-spectral-foundation-sources)

**[Lean, read] How Mathlib obtains the eigenbasis.** For a symmetric map in finite dimension, the Rayleigh quotient attains a maximum on the nonempty compact sphere of positive radius in the nontrivial case, and the stationary-point result makes a maximizer an eigenvector. The spectral proof restricts to the orthogonal complement of the sum of all eigenspaces. Invariance and disjointness make the restricted map symmetric with trivial eigenspaces. The Rayleigh existence theorem forces that complement to be zero. Pairwise orthogonality yields an internal direct sum. The basis construction collects orthonormal bases from the summands and applies the same sorting permutation and reversal to the real eigenvalues and their vectors. At matrix level a finite-cardinality equivalence transports the paired enumeration to the index type of the rows and columns. The hand proof above uses a characteristic root and removes one eigenline at a time. Both proofs use finite dimension, including the trivial-space branch. [Pinned declaration map](../sources/SOURCES.md#ch09-hermitian-spectral-foundation-sources)

**[Lean, read] Logarithmic compression and the shared witness.** In A2, <code>GlobalTheory.LogCompress.exists_diag</code> supplies both unitary identities and $V^\dagger B V$ diagonal directly from the Mathlib diagonalization. <code>trace_log_le_log_det</code> calls it on the Hermitian compression $B=Q^\dagger A Q$. The ambient hypothesis <code>GlobalTheory.ClassFin.IsLog H A</code> uses a single $U$ and real list $d_j$ for the two matrices $H=U\operatorname{diag}(d_j)U^\dagger$ and $A=U\operatorname{diag}(e^{d_j})U^\dagger$, with $UU^\dagger=I$. Theorem 6 explains exactly this witness. In the archive, <code>exists_isLog_gram</code> constructs it for the Gram matrix of an invertible matrix by taking scalar logs of the positive Hermitian eigenvalues and applying the scalar exponential to recover the original diagonal. [Logarithmic compression](09-logarithms-and-compression.md) · [Pinned declaration map](../sources/SOURCES.md#ch09-hermitian-spectral-foundation-sources)

**[Lean, read] The positive spectral floor.** In <code>LogSqVar.first_variation</code> the unperturbed witness gives $x_j=e^{d_j}$. The proof uses $m=\exp(-\sum_i|d_i|)>0$, since $-\sum_i|d_i|\le d_j$. This formula works with an empty list. For the perturbed Hermitian matrix $A+Y$, write $v_j$ for a unit column of its spectral basis and $y_j$ for the corresponding eigenvalue. The form identity gives $y_j=v_j^\dagger A v_j+v_j^\dagger Yv_j$. By Corollary 4 the first term is at least $m$. If each entry of $Y$ has modulus at most $\delta$, the second term has modulus at most $n^2\delta$ by expanding the double sum and using $|(v_j)_k|\le1$. This is the bound in <code>le_eigenvalue_of_add</code>, which uses the overlap column $U^\dagger v_j$ to evaluate the first term. With $\delta=(m/2)/(n^2+1)$ the perturbed spectrum is bounded below by $m/2$, as required by the scalar square-log estimate. [Harmonic conjugation and logarithmic energy](09-harmonic-conjugation-and-energy.md) · [Pinned declaration map](../sources/SOURCES.md#ch09-hermitian-spectral-foundation-sources)

The proof here is for finite complex matrices. The [compact self-adjoint discussion](14-masullos-trace-formula-route.md) uses its own operator hypotheses. The source register records the read boundary and verification status for the finite-dimensional chain.
