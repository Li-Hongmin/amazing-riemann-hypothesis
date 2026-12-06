# Cartan's trace criteria

[Chapter 12 · Galois representations and partial local Langlands](12-galois-representations-and-local-langlands.md#cartan-trace-representation-companion) · [Sources](../sources/SOURCES.md#ch12-cartan-trace-sources)

## Why multiply two adjoint operators?

The trace of a commutator is always zero. To learn more about a commutator, pair it with a second operator before taking the trace. Lie's theorem explains one direction of the test. In a triangular basis a commutator acts strictly above the diagonal, so multiplying it by an upper triangular operator still gives zero trace. Cartan's first criterion recovers solvability from this vanishing for the adjoint action. His second criterion uses the kernel of the same pairing to test for nonzero solvable ideals.

## Two calculations

Throughout the main argument the field $k$ has characteristic zero, and the Lie algebras and representation spaces are finite-dimensional. Write $E_{ij}$ for a matrix unit, take the bracket $[X,Y]=XY-YX$, and put images of basis vectors in the columns of operator matrices.

### Traceless two-by-two matrices

In $L=\mathfrak{sl}_2(k)$ set $h=E_{11}-E_{22}$, $e=E_{12}$ and $f=E_{21}$. The identity $E_{ij}E_{rs}=\delta_{jr}E_{is}$ gives $[h,e]=2e$, $[h,f]=-2f$ and $[e,f]=h$. Thus $[L,L]=L$. The operator $\operatorname{ad}_L(x)$ sends $y$ to $[x,y]$. On $(h,e,f)$ the image triples for $h,e,f$ are $(0,2e,-2f)$, $(-2e,0,h)$ and $(2f,-h,0)$, respectively. The matrices are

$$
A_h=\begin{pmatrix}0&0&0\\0&2&0\\0&0&-2\end{pmatrix},
\quad A_e=\begin{pmatrix}0&0&1\\-2&0&0\\0&0&0\end{pmatrix},
\quad A_f=\begin{pmatrix}0&-1&0\\0&0&0\\2&0&0\end{pmatrix}.
$$

The products $A_hA_e$ and $A_hA_f$ have zero diagonal because $A_h$ is diagonal and the other two have zero diagonal. Both $A_e^2$ and $A_f^2$ also have zero diagonal. The diagonal of $A_h^2$ is $(0,4,4)$, and $A_eA_f=\operatorname{diag}(2,2,0)$. Taking traces and using $\operatorname{tr}(AB)=\operatorname{tr}(BA)$ gives the Killing matrix

$$
\begin{pmatrix}8&0&0\\0&0&4\\0&4&0\end{pmatrix}.
$$

Its determinant is $-128$. The solvability test fails already at $(h,h)$. The semisimplicity test succeeds because the kernel is zero.

### A two-dimensional upper triangular algebra

Take $L=kh+ke$ with $h=E_{11}$ and $e=E_{12}$. Since $he=e$ and $eh=0$, every bracket lies in $ke$ and $e=[h,e]$. Hence $[L,L]=ke$ and $[ke,ke]=0$. The image pairs of $h,e$ under the two adjoint operators are $(0,e)$ and $(-e,0)$, giving

$$
A_h=\begin{pmatrix}0&0\\0&1\end{pmatrix},
\qquad A_e=\begin{pmatrix}0&0\\-1&0\end{pmatrix}.
$$

We have $A_h^2=A_h$, $A_hA_e=A_e$, $A_eA_h=0$ and $A_e^2=0$. The Killing matrix is $\operatorname{diag}(1,0)$, with kernel $ke$. The Killing form vanishes on $L\times[L,L]$. The solvable radical is all of $L$, since the derived series has reached zero. This example distinguishes the kernel of the pairing from the solvable radical.

## Definitions and scalar extension

For subspaces $U,W\subseteq L$, let $[U,W]$ be the linear span of their brackets. The derived series has $D^0L=L$ and $D^{j+1}L=[D^jL,D^jL]$. An algebra is **solvable** if a derived term is zero. The lower central series has $C^1L=L$ and $C^{j+1}L=[L,C^jL]$. An algebra is **nilpotent** if a lower central term is zero. Induction gives $D^jL\subseteq C^{j+1}L$, so nilpotence implies solvability.

The **solvable radical** $\operatorname{rad}(L)$ is the largest solvable ideal. For an ideal $I$, the quotient map sends $D^jL$ onto $D^j(L/I)$ by induction on brackets. When $L/I$ is solvable, some $D^jL$ lies in $I$, and subsequent derived terms lie in corresponding derived terms of $I$. This proves that extensions of solvable algebras are solvable. In particular, $I+J$ is solvable for solvable ideals $I,J$, since $(I+J)/I$ is a quotient of $J$. A solvable ideal of maximal dimension therefore contains every solvable ideal. We call $L$ **semisimple** if $\operatorname{rad}(L)=0$.

A representation is a Lie homomorphism $\rho:L\to\operatorname{End}_k(V)$, with commutator bracket in the target. Its trace form is $B_\rho(x,y)=\operatorname{tr}_V(\rho(x)\rho(y))$. The **Killing form** $\kappa_L$ is the trace form for $\rho=\operatorname{ad}_L$ on $V=L$. Both are symmetric. Expanding the commutator and cycling the factors gives

$$
\operatorname{tr}((AB-BA)C)=\operatorname{tr}(A(BC-CB)),
\qquad B_\rho([x,y],z)=B_\rho(x,[y,z]).
$$

In particular $B_\rho([a,x],y)=-B_\rho(x,[a,y])$, so $\ker\kappa_L=\{x:\kappa_L(x,L)=0\}$ is an ideal. Nondegeneracy means this kernel is zero.

For a field extension $K/k$, write $L_K=K\otimes_k L$ and $V_K=K\otimes_k V$. The bracket $[a\otimes x,b\otimes y]=ab\otimes[x,y]$ and action $(a\otimes x)(b\otimes v)=ab\otimes\rho(x)v$ extend the original structure constants and matrices. The bracket identity gives $D^j(L_K)=(D^jL)_K$ by induction. Taking traces and powers in the extended bases shows that the forms and operator powers extend entry by entry. The injection $k\to K$ reflects a zero matrix or scalar. A nonzero subspace stays nonzero because its basis extends. These are the descent facts used below.

## The trace lemma

**Lemma.** Suppose $B_\rho(L,[L,L])=0$. Then every element of $[L,L]$ acts nilpotently, and $[L,L]$ lowers a full flag on $V$. Its image $\rho([L,L])$ is a nilpotent Lie algebra. If $\rho$ is faithful, $[L,L]$ itself is nilpotent and $L$ is solvable.

**Proof.** For elementwise nilpotence, extend to an algebraic closure using the preceding identities. The case $V=0$ is immediate. Put $\mathfrak g=\rho(L)\subseteq\operatorname{End}_k(V)$ over the algebraically closed field, temporarily denoted again by $k$. Since brackets commute with $\rho$, $[\mathfrak g,\mathfrak g]=\rho([L,L])$. The hypothesis says $\operatorname{tr}(uz)=0$ for $u\in\mathfrak g$ and $z\in[\mathfrak g,\mathfrak g]$.

**Construct an auxiliary operator.** Fix $x\in[\mathfrak g,\mathfrak g]$. Write $V=\bigoplus_i V_i$ for its generalized eigenspaces, with distinct eigenvalues $\lambda_i$, dimensions $d_i>0$ and $x|_{V_i}=\lambda_i I+N_i$. Here $N_i$ is nilpotent. The decomposition comes from evaluating at $x$ the Chinese remainder projectors for the coprime powers of $t-\lambda_i$ in its minimal polynomial. Let $E\subseteq k$ be the $\mathbb Q$-span of the $\lambda_i$. For a $\mathbb Q$-linear functional $b:E\to\mathbb Q$, let $y|_{V_i}=b(\lambda_i)I$.

**Control commutation with $y$.** On $\operatorname{Hom}(V_j,V_i)$ the operator $T\mapsto[x,T]$ acts as $(\lambda_i-\lambda_j)I$ plus $T\mapsto N_iT-TN_j$. Left multiplication by $N_i$ and right multiplication by $N_j$ commute. If $N_i^r=N_j^s=0$, each term in the binomial expansion of their difference to the power $r+s-1$ vanishes. On this same block, $[y,T]=b(\lambda_i-\lambda_j)T$. Blocks with the same difference request the same scalar.

Take $m$ at least as large as all the block nilpotence bounds. For each distinct difference $\delta=\lambda_i-\lambda_j$, impose the congruence $p(t)\equiv b(\delta)\pmod{(t-\delta)^m}$. The Chinese remainder theorem solves these simultaneous congruences. Evaluation on the blocks gives $\operatorname{ad}(y)=p(\operatorname{ad}(x))$ on the entire endomorphism algebra, where $\operatorname{ad}(x)T=[x,T]$. Since $\delta=0$ occurs and $b(0)=0$, we have $p(0)=0$. The first application of $\operatorname{ad}(x)$ sends $\mathfrak g$ into $[\mathfrak g,\mathfrak g]$, and further applications preserve that ideal. Thus $[y,\mathfrak g]\subseteq[\mathfrak g,\mathfrak g]$.

**Use the trace pairing.** Write $x=\sum_a[u_a,v_a]$ with $u_a,v_a\in\mathfrak g$, absorbing coefficients into the first factors. Cyclicity and the mixed vanishing give

$$
\operatorname{tr}(yx)=\sum_a\operatorname{tr}([y,u_a]v_a)=0.
$$

On $V_i$ the product $yx$ has trace $d_i b(\lambda_i)\lambda_i$, since the nilpotent block $N_i$ has trace zero. Summing gives $\sum_i d_i b(\lambda_i)\lambda_i=0$ in $E$. Applying $b$ yields $\sum_i d_i b(\lambda_i)^2=0$ in $\mathbb Q$. Every $d_i$ is positive, so every $b(\lambda_i)=0$. The coordinate functionals on the finite-dimensional rational space $E$ separate points. Varying $b$ forces every $\lambda_i=0$, hence $x$ is nilpotent. The order used here is the order on $\mathbb Q$.

After descent, Engel's flag theorem gives a basis over the original $k$ in which $\rho([L,L])$ is strictly upper triangular. A commutator of maps lowering the flag by $a$ and $b$ steps lowers it by at least $a+b$ steps. Induction on the lower central series therefore gives nilpotence of the image. Faithfulness identifies $[L,L]$ with this image. [Engel's flag theorem](12-engel-nilpotent-lie-algebras.md#proof-of-engels-theorem)

## Proof of the two criteria

**Cartan's solvability criterion.** The algebra $L$ is solvable if and only if $\kappa_L(L,[L,L])=0$.

If $L$ is solvable, extend to an algebraic closure. Lie's theorem gives an upper triangular basis for the adjoint action of $L_K$ on itself. Commutators of upper triangular matrices are strictly upper triangular. A product of an upper triangular and a strictly upper triangular matrix has zero diagonal. This gives the vanishing over $K$ and hence over $k$. For $L=0$ the form is zero. [Lie's theorem and Corollary B](12-lie-theorem-solvable-lie-algebras.md#corollary-b-the-derived-algebra-acts-nilpotently)

Conversely apply the trace lemma to $\rho=\operatorname{ad}_L$. Each $x\in[L,L]$ acts nilpotently on $L$ and preserves $[L,L]$. Its restriction is the adjoint action of $x$ on the derived algebra itself. Engel's adjoint criterion makes $[L,L]$ nilpotent, so the derived series of $L$ terminates. This works even with a nonzero center. One can also lift solvability from the adjoint image $L/Z(L)$ through its abelian kernel $Z(L)$. [Engel's adjoint criterion](12-engel-nilpotent-lie-algebras.md#proof-of-engels-theorem)

**Cartan's semisimplicity criterion.** The form $\kappa_L$ is nondegenerate if and only if $\operatorname{rad}(L)=0$.

For an ideal $I$ and $x,y\in I$, the product $\operatorname{ad}_L(x)\operatorname{ad}_L(y)$ has image in $I$. In a basis starting with a basis of $I$, its lower diagonal block is zero and its upper diagonal block is $\operatorname{ad}_I(x)\operatorname{ad}_I(y)$. Therefore $\kappa_I$ is the restriction of $\kappa_L$ to $I\times I$. Taking $I=\ker\kappa_L$ gives $\kappa_I=0$. The solvability criterion gives $\ker\kappa_L\subseteq\operatorname{rad}(L)$.

If $R=\operatorname{rad}(L)\ne0$, its last nonzero derived term $A$ is abelian and is an ideal of $L$. Indeed, for an ideal $U$ of $L$ the Jacobi identity puts $[z,[u,v]]=[[z,u],v]+[u,[z,v]]$ in $[U,U]$ for $z\in L$ and $u,v\in U$. For $a\in A$ and $z\in L$, the product $\operatorname{ad}_L(a)\operatorname{ad}_L(z)$ maps $L$ into $A$ and kills $A$. Both diagonal blocks in an adapted basis vanish. Thus $\kappa_L(a,z)=0$, and the kernel contains $A\ne0$. The restriction identity concerns ideals. For the subalgebra $kh\subseteq\mathfrak{sl}_2(k)$ the intrinsic Killing form is zero, while $\kappa_L(h,h)=8$ in the ambient algebra.

## What the hypotheses distinguish

**Deleting characteristic zero.** Over $\mathbb F_3$ take $L=\mathfrak{gl}_3(\mathbb F_3)$. Write $L_X$ and $R_X$ for left and right matrix multiplication by $X$. In the matrix unit basis, $\operatorname{tr}(L_X)=\operatorname{tr}(R_X)=3\operatorname{tr}(X)$ and $\operatorname{tr}(L_XR_Y)=\operatorname{tr}(X)\operatorname{tr}(Y)$, since the coefficient of $E_{ij}$ in $XE_{ij}Y$ is $X_{ii}Y_{jj}$. Expanding $(L_X-R_X)(L_Y-R_Y)$ gives

$$
\kappa_L(X,Y)=6\operatorname{tr}(XY)-2\operatorname{tr}(X)\operatorname{tr}(Y).
$$

Every bracket has trace zero. The brackets $[E_{ij},E_{ji}]=E_{ii}-E_{jj}$ and $[E_{ii},E_{ij}]=E_{ij}$ span the traceless matrices, so $[L,L]=\mathfrak{sl}_3(\mathbb F_3)$. This derived algebra equals its own derived algebra. For distinct $i,j,r$, $E_{ij}=[E_{ir},E_{rj}]$ has traceless factors, and the diagonal differences are already brackets of traceless factors. Thus the derived series never reaches zero, while the displayed formula gives $\kappa_L(L,[L,L])=0$.

**Changing the representation.** Take the abelian algebra $L=kt$ and let $t$ act as $1$ on $k$. This faithful representation has $B_\rho(t,t)=1$, yet $\operatorname{rad}(L)=L$ and $\kappa_L=0$. Conversely the trivial representation of $\mathfrak{sl}_2(k)$ has zero trace form and zero image while $[L,L]=L$. Faithfulness or a separate argument controlling the kernel is needed to pass from a nilpotent derived image to the original algebra.

**Operator semisimplicity and signs.** Semisimplicity of an operator means diagonalizability over an algebraic closure. In the semisimple algebra $\mathfrak{sl}_2(k)$, the nonzero operator $A_e$ is nilpotent. Over $\mathbb R$ the Killing form takes the values $8$ at $(h,h)$ and $-8$ at $(e-f,e-f)$, so it is nondegenerate and indefinite. The rational sum of squares in the proof measures the auxiliary values $b(\lambda_i)$.

## Reading the sources

The chapter gives classical textbook proofs [Expository]. Etingof's Fall 2020 MIT notes give the criteria and the rational interpolation argument. The pinned Mathlib proof [Lean, read] uses the eigenspaces of the semisimple part and composes two polynomials in adjoint operators. Its representation lemma assumes the trace form vanishes on all pairs. Its ideal theorem applies that lemma to the action of $[I,I]$ on the ambient algebra and obtains nilpotence at the next derived term. The mixed hypothesis here uses $p(0)=0$ to stay inside the first derived image. Mathlib's generalized weight-space trace formula is a separate result for nilpotent acting algebras with linear weights and triangularizable operators. The proof here uses generalized eigenspaces of a single operator at a time. [Printed references and declarations](../sources/SOURCES.md#ch12-cartan-trace-sources)

The archive's real matrix trace form $\operatorname{Re}\operatorname{tr}(XY)$ supplies a signed basis whose skew-Hermitian directions exponentiate into the compact subgroup used there. That pairing uses the given matrix action. The Killing form uses the adjoint action on the Lie algebra itself. Formal kernel replay and reachability from an RH entry point are open for this companion. [Local archive calls](../sources/SOURCES.md#ch12-cartan-trace-sources)
