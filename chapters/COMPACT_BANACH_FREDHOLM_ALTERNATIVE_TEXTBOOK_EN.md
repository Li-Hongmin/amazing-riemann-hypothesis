# The Fredholm alternative for compact operators on Banach spaces

## Motivation

In Chapter 14's [positive compact spectral decomposition](14-masullos-trace-formula-route.md#the-spectral-decomposition-of-a-positive-compact-operator), a diagonal inverse solves the shifted equation away from the eigenvalues. At a resonance the right-hand side must have zero component in the corresponding eigenspace. For a general compact operator there may be no eigenbasis. We can still determine which right-hand sides occur and how many independent conditions they satisfy. The proof uses distances to closed subspaces and compactness of the images of bounded sequences. [Expository]

## Two worked equations

### Volterra integration on continuous functions

On $X=C([0,1],\mathbb F)$ with the supremum norm, where $\mathbb F=\mathbb R$ or $\mathbb C$, set
$$
 (Vf)(t)=\int_0^t f(s)\,ds .
$$
For $\|f\|_\infty\le1$, the functions $Vf$ are bounded by $1$ and Lipschitz with constant $1$. Interpolation at the grid $j/m$, $0\le j\le m$, gives a finite-rank operator applied to $Vf$. Each endpoint value differs from the value at an interior point by at most $1/m$, so the operator norm error is at most $1/m$. The interpolated unit-ball image admits finite nets at every positive radius, since it is bounded in a finite-dimensional space. Taking the interpolation error and net radius each less than half a prescribed radius gives a finite net for the original image. Hence that image is totally bounded and its closure is compact by completeness of $X$.

For $n\ge1$,
$$
 (V^n f)(t)=\int_0^t\frac{(t-s)^{n-1}}{(n-1)!}f(s)\,ds.
$$
The formula holds for $n=1$. One more integration over the triangle $0\le s\le u\le t$ replaces the kernel by $\int_s^t (u-s)^{n-1}/(n-1)!\,du=(t-s)^n/n!$. Thus $|(V^n f)(t)|\le t^n\|f\|_\infty/n!$, with equality at $t=1$ for $f=1$. In particular $\|V^n\|=1/n!$, including $n=0$ with $V^0=I$. For every scalar $\lambda$, the operator series $R_\lambda=\sum_{n=0}^{\infty}\lambda^n V^n$ converges in operator norm, uniformly on bounded parameter sets. Multiplication by $I-\lambda V$ on either side of the sum through $N$ gives $I-(\lambda V)^{N+1}$, with remainder tending to zero. Hence $R_\lambda=(I-\lambda V)^{-1}$ and $\|R_\lambda\|\le e^{|\lambda|}$.

Summing the uniformly convergent kernel series on $0\le s\le t\le1$ solves $(I-\lambda V)x=y$ for every continuous $y$:
$$
 x(t)=y(t)+\lambda\int_0^t e^{\lambda(t-s)}y(s)\,ds.
$$
The everywhere convergent power series makes the inverse entire in the complex parameter and real analytic for real scalars. The integral term is continuously differentiable in $t$. For $y=1$ the formula gives $x(t)=e^{\lambda t}$, including $\lambda=0$, and substitution gives $e^{\lambda t}-\lambda\int_0^t e^{\lambda s}\,ds=1$. The two-sided inverse makes both the primal and dual kernels zero for every parameter.

### A nonnormal Jordan block

On $\mathbb F^2$ with the Euclidean norm, take
$$
 J=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
 I-\lambda J=\begin{pmatrix}1-\lambda&-\lambda\\0&1-\lambda\end{pmatrix}.
$$
Finite rank gives compactness. The products $JJ^{\mathsf T}$ and $J^{\mathsf T}J$ have diagonals $(2,1)$ and $(1,2)$, so $J$ is nonnormal even over $\mathbb C$. For $y=(u,v)$ and $\lambda\ne1$ the unique solution is
$$
 x_2=\frac{v}{1-\lambda},\qquad x_1=\frac{u}{1-\lambda}+\frac{\lambda v}{(1-\lambda)^2}.
$$
The inverse matrix has diagonal entries $(1-\lambda)^{-1}$, upper-right entry $\lambda(1-\lambda)^{-2}$ and lower-left entry zero. Its product with $I-\lambda J$ in either order is the identity. At $\lambda=1$ the equation is $(-x_2,0)=(u,v)$. It is solvable exactly when $v=0$, and all solutions are $(a,-u)$ with $a\in\mathbb F$.

A linear functional is a row $(a,b)$ acting by $ax_1+bx_2$. Composition with $I-\lambda J$ gives the row $((1-\lambda)a,-\lambda a+(1-\lambda)b)$. The transpose kernel is zero off resonance and consists of the rows $(0,b)$ at resonance. The latter annihilate $y$ precisely when $v=0$. The primal kernel and the range are both $\mathbb F(1,0)$ at resonance, and the cokernel has dimension one. Testing $y$ for orthogonality to the primal kernel would give the wrong condition.

## Definitions and statement

Let $X$ be Banach over $\mathbb F=\mathbb R$ or $\mathbb C$. A bounded linear operator $K:X\to X$ is compact if the image of the closed unit ball has compact norm closure. Equivalently, the images of every bounded sequence have a norm-convergent subsequence. Write $T=I-K$, $N=\ker T$ and $R=T(X)$. For a closed subspace $M$, put $d(x,M)=\inf_{m\in M}\|x-m\|$, so $\|x+M\|_{X/M}=d(x,M)$. Write $X^{\ast}$ for the continuous linear dual and $S^{\ast}\phi=\phi\circ S$ for the Banach transpose of a bounded endomorphism $S$. The annihilator of $M$ is
$$
 M^\circ=\{\phi\in X^{\ast}: \phi(m)=0\text{ for every }m\in M\}.
$$
A bounded operator is Fredholm if it has finite-dimensional kernel, closed range and finite-dimensional cokernel. Its index is the kernel dimension minus the cokernel dimension.

**Theorem (Fredholm alternative).** For every compact $K$ as above, $I-K$ is Fredholm of index zero. In particular,
$$
 \ker(I-K^{\ast})=R^\circ,\qquad
 \dim N=\dim(X/R)=\dim\ker(I-K^{\ast}).
$$
For each $y\in X$, $(I-K)x=y$ has a solution if and only if $\phi(y)=0$ for every $\phi\in\ker(I-K^{\ast})$. If $x_0$ is one solution, all solutions are $x_0+N$.

1. If $N=\{0\}$, then $T$ is onto and has a bounded two-sided inverse.
2. If $\dim N=n>0$, exactly $n$ independent continuous linear conditions describe the admissible right-hand sides. Each admissible right-hand side has an affine $n$-dimensional solution set.

In particular $T$ is injective if and only if it is surjective. Since $\lambda K$ is compact for every scalar $\lambda$, the conclusions also apply to $I-\lambda K$. [Expository]

## Proof

### Finite kernel and the quotient lower bound

On the closed subspace $N$, the identity equals $K|_N$. In infinite dimension, the [Riesz unit-ball criterion](06-riesz-compactness-boundary.md#riesz-compactness-boundary) gives a bounded sequence with pairwise distances greater than $1/2$. For a sequence in $N$, its $K$-images are the very same sequence. Compactness therefore forces $\dim N<\infty$.

**Lemma.** There exists $c>0$ such that $\|Tx\|\ge c\,d(x,N)$ for every $x\in X$. Consequently $R$ is closed.

If $X/N=0$, the claim follows from $T=0$. Otherwise, failure of the bound would give, for each $j\ge1$, a nonzero coset with $\|Tx\|/d(x,N)<1/j$. Divide the representative by its distance to $N$ and subtract an element of $N$ to arrange
$$
 d(x_j,N)=1,\qquad \|x_j\|<2,\qquad \|Tx_j\|<1/j.
$$
The representative of norm less than $2$ exists by the infimum defining the quotient norm. On a subsequence $Kx_j$ converges by compactness. On the same subsequence $x_j=Tx_j+Kx_j$ converges to some $x$ with $Tx=0$. Distance to $N$ is $1$-Lipschitz by the triangle inequality, so $d(x,N)=1$, a contradiction.

Suppose now $Tx_j\to y$. The lower bound shows that $x_j+N$ is Cauchy in the [Banach quotient](12-closed-subspace-quotient-and-dual-distance.md#definitions-and-the-quotient-norm), so these cosets converge to some $x+N$. Taking the infimum in $\|Tx\|=\|T(x-n)\|\le\|T\|\|x-n\|$ over $n\in N$ shows that the induced map $X/N\to X$ is continuous. Therefore $Tx=y$. This gives closedness and a bounded inverse from $R$ onto $X/N$. [Expository]

### The descending range chain and the ascending kernel chain

For $j\ge0$ write $R_j=T^jX$ and $N_j=\ker T^j$, with $T^0=I$. The $N_j$ are closed by continuity. The $R_j$ are closed because $R_0=X$ and for $j\ge1$
$$
 T^j=I-K_j,\qquad K_j=\sum_{r=1}^j(-1)^{r+1}\binom{j}{r}K^r.
$$
Each $K_j$ is compact. Composing a compact operator on either side with a bounded operator preserves compactness by the bounded-sequence criterion, and a finite sum does by repeated subsequence extraction. The preceding lemma therefore applies to $T^j$. Both chains are invariant under $K=I-T$.

**Injective implies surjective.** Suppose $T$ is injective and $R_1\ne X$. If $R_{j+1}=R_j$, for each $x$ there is $z$ with $T^jx=T^{j+1}z$. Injectivity of $T^j$ gives $x=Tz$, a contradiction. Hence every inclusion is strict. Riesz separation in $R_j$ gives a unit $u_j\in R_j$ with $d(u_j,R_{j+1})\ge1/2$. For $i<j$, both $Tu_i$ and $Ku_j$ belong to $R_{i+1}$. Thus
$$
 \|Ku_i-Ku_j\|=\|u_i-(Tu_i+Ku_j)\|\ge1/2 .
$$
These images have no Cauchy subsequence, contradicting compactness.

**Surjective implies injective.** Suppose $T$ is surjective and $0\ne w\in N_1$. For each $j\ge0$ choose $z$ with $T^jz=w$. Then $z\in N_{j+1}\setminus N_j$, so every inclusion is strict. Choose a unit $u_j\in N_{j+1}$ with $d(u_j,N_j)\ge1/2$. For $i<j$, $Tu_j$ and $Ku_i$ belong to $N_j$, giving
$$
 \|Ku_j-Ku_i\|=\|u_j-(Tu_j+Ku_i)\|\ge1/2.
$$
This again contradicts compactness. When $T$ is bijective, boundedness of its inverse follows from the lower bound with $N=0$, or from the [Banach open mapping theorem](09-banach-open-mapping-and-closed-graph.md#the-continuous-inverse-and-the-closed-graph). [Expository]

### Finite codimension and one finite-rank correction

Let $q:X\to X/R$ be the quotient map. We have $qK=q$ since $x-Kx\in R$. A sequence in the quotient's closed unit ball admits representatives $x_j$ with $\|x_j\|<2$. Compactness gives a convergent subsequence of $Kx_j$, hence of $qKx_j=qx_j$. The unit ball is closed and is therefore compact by the metric sequential criterion. The finite-dimensional compact-ball criterion gives $m:=\dim(X/R)<\infty$.

Put $n=\dim N$ and $r=\min(n,m)$. Pick a basis $e_1,\ldots,e_n$ of $N$. For $1\le i\le r$, extend its $i$-th coordinate functional to a bounded linear functional $\ell_i$ on $X$ by [Hahn–Banach](12-real-complex-hahn-banach.md). The coordinates are continuous on the finite-dimensional normed space $N$. Pick representatives $f_1,\ldots,f_m$ of a basis of $X/R$. Use the single correction
$$
 Fx=\sum_{i=1}^r\ell_i(x)f_i,\qquad B=T+F=I-(K-F).
$$
Its range is exactly $\operatorname{span}(f_1,\ldots,f_r)$, since $Fe_i=f_i$ for $1\le i\le r$. The vectors are independent modulo $R$, hence $F$ is bounded of rank exactly $r$ and is compact. Empty bases and sums are allowed.

If $Bx=0$, then $qBx=\sum_{i=1}^r\ell_i(x)qf_i=0$ forces all the coefficients to vanish. Thus $Tx=0$. Conversely, $B$ kills every vector of $N$ with those coordinates zero. This gives
$$
 \ker B=\operatorname{span}(e_{r+1},\ldots,e_n).
$$
Since $Be_i=f_i$ for $1\le i\le r$, the image of $B$ contains the image of $F$. The identity $Tx=Bx-Fx$ puts $R$ in the image of $B$ as well. The definition gives the reverse inclusion, so
$$
 \operatorname{ran} B=R+\operatorname{span}(f_1,\ldots,f_r),\qquad
 \operatorname{codim}\operatorname{ran} B=m-r.
$$
The codimension follows by passing to $X/R$ and quotienting by the span of $qf_1,\ldots,qf_r$. Thus $B$ is injective if $n=r$ and surjective if $m=r$. At least one holds. Since $K-F$ is compact, the two chain arguments apply to this same $B$ and force both equalities. Therefore $n=m$. [Expository]

### The transpose gives all compatibility conditions

By linearity of the transpose, $(I-K)^{\ast}=I-K^{\ast}$. The equation $T^{\ast}\phi=0$ says $\phi(Tx)=0$ for every $x$, so $\ker T^{\ast}=R^\circ$. Every such functional vanishes on each admissible $y$. If $y\notin R$, then $\|qy\|>0$ by closedness of $R$. The linear functional $a\,qy\mapsto a\|qy\|$ on the span of $qy$ has norm one. Hahn–Banach extends it to $X/R$. Pulling it back along $q$ gives a member of $R^\circ$ that takes the nonzero value $\|qy\|$ on $y$. This proves sufficiency.

Pullback identifies $(X/R)^{\ast}$ with $R^\circ$. Indeed a functional vanishing on $R$ descends by $qx\mapsto\phi(x)$ and is continuous by $|\phi(x)|\le\|\phi\|d(x,R)$. The quotient map is onto, so pullback is injective. The dual of the finite-dimensional quotient has dimension $m$, and any basis gives $m$ independent conditions. Finally two solutions differ by an element of $N$, and adding any element of $N$ to a solution preserves it. [Expository]

## Remarks and hypothesis boundaries

**Banach transpose and Hilbert adjoint.** The transpose acts on linear functionals. In a complex Hilbert space with the inner product linear in the second argument, the Riesz map $h\mapsto\langle h,\cdot\rangle$ is conjugate-linear. It intertwines $S^\dagger$ on vectors with $S^{\ast}$ on functionals, since $\langle h,Sx\rangle=\langle S^\dagger h,x\rangle$. Thus the compatibility condition is $\langle h,y\rangle=0$ for all $h\in\ker(I-K^\dagger)$. The transpose of $I-\lambda K$ is $I-\lambda K^{\ast}$, while its Hilbert adjoint is $I-\overline{\lambda}K^\dagger$. For a self-adjoint $K$ at the real shift $1$, the Hilbert adjoint kernel equals the primal kernel.

**Removing compactness.** On $\ell^2(\mathbb N_0,\mathbb F)$ let $U(x_0,x_1,\ldots)=(0,x_0,x_1,\ldots)$ and $L(x_0,x_1,\ldots)=(x_1,x_2,\ldots)$. The right shift is injective with range $\{y:y_0=0\}$, and the left shift is surjective with kernel $\mathbb F e_0$. Their perturbations from the identity are noncompact. The unit basis vectors $e_{2j}$ for $j\ge1$ have images $e_{2j}-e_{2j+1}$ under $I-U$, all at pairwise distance $2$. Under $I-L$ their images $e_{2j}-e_{2j-1}$ have the same separation. The shifts have indices $-1$ and $1$, respectively.

**Completeness and scalar shifts.** Completeness enters the closed-range proof through $X/N$. For an incomplete space, total boundedness of an image only guarantees compact closure in the completion. For example, on the finite-support sequences with the supremum norm, the weighted shift $Ke_j=2^{-(j+1)}e_{j+1}$ admits uniform finite-coordinate approximations, but the images of the bounded partial sums $e_0+\cdots+e_j$ have their only limit outside the space. For $\mu I-K$ with $\mu\ne0$, divide by $\mu$ and apply the theorem to $\mu^{-1}K$. At $\mu=0$ the compact zero operator on an infinite-dimensional $X$ has infinite-dimensional kernel and cokernel.

## Back to Chapter 14

Bhavik Mehta's pinned Mathlib theorem gives the nonzero-eigenvalue or bounded-inverse alternative. Its descending closed-range chain starts with a lower bound in the injective case. Thomas Browning applies it to a closed invariant Hilbert complement in the compact self-adjoint spectral theorem. The quotient estimate, ascending kernel chain, finite-codimension proof, correction and transpose test above give the general solvability statement. [Lean, read] applies to the cited Mathlib productions within their stated scope. [Pinned declarations and antecedents](../sources/SOURCES.md#chapter-14-banach-fredholm-sources)

In the archive's trace calculation the cut operators have Hilbert adjoints. The proof of the mixed Hilbert–Schmidt trace identity in ContAdj takes a Bochner representation as input. KvSpec supplies the representation used by BandHS. This companion uses the same distinction between Hilbert adjoints and general duality to read equations with compact perturbations. Independent review of the new theorem exposition is [Open]. [Source ledger](../sources/SOURCES.md#chapter-14-banach-fredholm-sources)
