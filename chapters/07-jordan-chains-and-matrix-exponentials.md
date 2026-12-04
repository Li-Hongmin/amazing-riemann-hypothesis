# Jordan chains, sums of powers, and matrix exponentials

## Motivation

A diagonal matrix evolves one coordinate at a time. On an eigenvector of $T$ with eigenvalue $\lambda$, the power $T^m$ multiplies by $\lambda^m$, and the exponential $\exp(tT)$ multiplies by $e^{t\lambda}$. A general matrix can have too few eigenvectors for this description. If $(T-\lambda I)v=u$ and $(T-\lambda I)u=0$, then each application of $T$ feeds part of the $v$ coordinate into the $u$ coordinate. This feed produces a polynomial in $m$ or $t$ alongside the scalar evolution.

This companion to [Chapter 7](07-chains-of-theta-lifts.md#74329-why-fixed-vectors-complement-the-coinvariant-relations) explains that finite-dimensional mechanism. The [Hermitian companion](07-hermitian-minmax.md) uses orthonormal eigenvectors, the [Perron–Frobenius companion](07-perron-frobenius.md) proves simplicity at the positive spectral radius under its hypotheses, and the [finite Markov companion](07-finite-markov-chains.md) proves its own limit theorems. Here $T$ is arbitrary and the change of basis is allowed to be any invertible linear map. Sections below give the classical mathematics [Expository]. The final source-reading section identifies the individual fixed Lean proofs and calls [Lean, read].

## Examples to compute by hand

### A three-step chain at a nonreal eigenvalue

Let $e_1,e_2,e_3$ be the coordinate vectors and put $A=iI+B$, where
$$
A=\begin{pmatrix}i&2&1\\0&i&3\\0&0&i\end{pmatrix},
\qquad B(x,y,z)=(2y+z,3z,0),\qquad B^2(x,y,z)=(6z,0,0).
$$
Then $B^3=0$. The kernels for $r=0,1,2,3$ are $0$, $\langle e_1\rangle$, $\langle e_1,e_2\rangle$, and $\mathbb C^3$, with dimensions $0,1,2,3$, constant at $3$ thereafter. For $\lambda\ne i$ the matrix $A-\lambda I$ is triangular with nonzero diagonal, so every power has zero kernel. The characteristic and minimal polynomials are both $(X-i)^3$, since the diagonal counts three copies of $i$ and $B^2\ne0$.

The first differences are $(1,1,1,0,\ldots)$, whose successive drops give one block of length $3$. Take $u_3=e_3$, $u_2=Bu_3=e_1+3e_2$, and $u_1=Bu_2=6e_1$. In this order $Bu_1=0$, $Bu_2=u_1$, and $Bu_3=u_2$. With $S=[u_1,u_2,u_3]$ and $N=E_{12}+E_{23}$, where $E_{ab}$ is the matrix unit in row $a$, column $b$,
$$
S=\begin{pmatrix}6&1&0\\0&3&0\\0&0&1\end{pmatrix},
\quad S^{-1}=\begin{pmatrix}1/6&-1/18&0\\0&1/3&0\\0&0&1\end{pmatrix},
\quad S(iI+N)=\begin{pmatrix}6i&i+6&1\\0&3i&3\\0&0&i\end{pmatrix}=AS.
$$
Multiplying the displayed product by $S^{-1}$ gives $A$. The diagonal entries are all $i$, the upper middle entry is $-i/3+(i+6)/3=2$, and the last column is $(1,3,i)^{\mathsf T}$.

For the first two powers there is a linear contribution $B$ in $A$ and a quadratic-chain contribution $B^2$ in $A^2=-I+2iB+B^2$. The formulas proved below give
$$
\exp(tA)=e^{it}\begin{pmatrix}1&2t&t+3t^2\\0&1&3t\\0&0&1\end{pmatrix}.
$$
The corner entry has a $3t^2$ term because two applications of $B$ transport $e_3$ to $6e_1$. For integer $m\ge2$, the corner entry of $A^m$ is $mi^{m-1}+6\binom{m}{2}i^{m-2}$. The factors $e^{it}$ and $i^m$ have modulus one, while their polynomial factors can grow.

### The same two polynomials with different chain lengths

On $\mathbb C^4$ put
$$
D=2I+2E_{12}+3E_{34},\qquad F=2I+2E_{12}+E_{13}.
$$
Both shifted matrices are nonzero and square to zero. Both are upper triangular, with characteristic polynomial $(X-2)^4$ and minimal polynomial $(X-2)^2$. Directly, $(D-2I)x=(2x_2,0,3x_4,0)^{\mathsf T}$ and $(F-2I)x=(2x_2+x_3,0,0,0)^{\mathsf T}$. Thus, at $\lambda=2$,

| $r$ | $\ker(D-2I)^r$ | Dimension | $\ker(F-2I)^r$ | Dimension |
|---|---|---:|---|---:|
| $0$ | $0$ | 0 | $0$ | 0 |
| $1$ | $\langle e_1,e_3\rangle$ | 2 | $\langle e_1,2e_3-e_2,e_4\rangle$ | 3 |
| $2$ and higher | $\mathbb C^4$ | 4 | $\mathbb C^4$ | 4 |

At any $\lambda\ne2$ both shifted operators are invertible and the profiles are identically zero. For $D$ the ordered chains are $(2e_1,e_2)$ and $(3e_3,e_4)$. For $F$ they are $(2e_1,e_2)$, $(2e_3-e_2)$, and $(e_4)$. In each pair the shifted operator sends the second vector to the first and kills the first. It also kills each singleton. The basis matrices are
$$
S_D=\operatorname{diag}(2,1,3,1),\qquad
S_F=\begin{pmatrix}2&0&0&0\\0&1&-1&0\\0&0&2&0\\0&0&0&1\end{pmatrix},
\qquad S_F^{-1}=\begin{pmatrix}1/2&0&0&0\\0&1&1/2&0\\0&0&1/2&0\\0&0&0&1\end{pmatrix}.
$$
The inverse of $S_D$ has diagonal $(1/2,1,1/3,1)$. Back multiplication gives
$$
\begin{aligned}
S_D(2I+E_{12}+E_{34})S_D^{-1}&=2I+2E_{12}+3E_{34}=D,\\
S_F(2I+E_{12})S_F^{-1}
 &=2I+(2e_1)(e_2^{\mathsf T}+\tfrac12 e_3^{\mathsf T})=F .
\end{aligned}
$$
The first differences of the kernel dimensions are $(2,2,0,\ldots)$ and $(3,1,0,\ldots)$. Taking the successive drops gives two chains of length $2$ for $D$, and two of length $1$ and one of length $2$ for $F$. In particular, the two matrices are dissimilar. The two polynomials record the total size and the largest size at this root. The intervening sizes require more data.

## Definitions and conventions

Let $V$ be finite-dimensional over $\mathbb C$ with dimension $n$, and let $T\in\operatorname{End}(V)$. The characteristic polynomial is $\chi_T(X)=\det(XI-T)$. The minimal polynomial $\mu_T$ is the monic generator of the ideal of polynomials $p$ with $p(T)=0$. For $\lambda\in\mathbb C$ write $S_\lambda=T-\lambda I$, $K_r(\lambda)=\ker S_\lambda^r$ for $r\ge0$, and $V_\lambda=\bigcup_{r\ge0}K_r(\lambda)$. Here $S_\lambda^0=I$, so $K_0(\lambda)=0$. The union is a subspace because the kernels increase, and every kernel is $T$-invariant because $S_\lambda$ commutes with $T$. The ordinary eigenspace is $K_1(\lambda)$.

A Jordan chain of length $s$ at $\lambda$ is an ordered list $(u_1,\ldots,u_s)$ with $u_1\ne0$, $S_\lambda u_1=0$ and $S_\lambda u_j=u_{j-1}$ for $2\le j\le s$. The vectors are independent: if a linear relation has highest nonzero coefficient at $u_j$, applying $S_\lambda^{j-1}$ leaves that coefficient times $u_1$. In the indicated column order the block is $J_s(\lambda)=\lambda I_s+N_s$, where $N_s$ has ones on the first superdiagonal and $N_s^s=0$. For $s>1$, $N_s^{s-1}\ne0$, and for $s=1$, $N_s^0=I_1\ne0$. A chain basis is a basis obtained by concatenating such lists. The zero space has an empty chain basis and $\chi_T=\mu_T=1$.

## Primary decomposition

**Lemma 1 (separating the eigenvalues).** Suppose $\chi_T=\prod_\lambda (X-\lambda)^{a_\lambda}$ with the product over its distinct roots. Then
$$
V=\bigoplus_\lambda V_\lambda,\qquad
V_\lambda=\ker S_\lambda^{a_\lambda},\qquad
N_\lambda=S_\lambda|_{V_\lambda}\ \text{is nilpotent}.
$$
The coordinate projections are polynomials in $T$.

**Proof.** For $V=0$ use the empty decomposition. For $V\ne0$, put $p_\lambda=(X-\lambda)^{a_\lambda}$ and $Q=\chi_T$. The factors are pairwise coprime and [Cayley–Hamilton](09-heights-slopes-and-near-orthogonality.md#9413-primary-decomposition-for-a-split-characteristic-polynomial) gives $Q(T)=0$.

Here are the projection identities of the [product-kernel theorem of §9.4.11](09-heights-slopes-and-near-orthogonality.md#9411-independence-of-generalized-eigenspaces) for these factors. For $q_\lambda=Q/p_\lambda$, Bézout gives $e_\lambda=b_\lambda q_\lambda\equiv1\bmod p_\lambda$. Each $e_\lambda$ is divisible by every $p_\nu$ with $\nu\ne\lambda$. Thus $\sum_\lambda e_\lambda-1$ is divisible by every $p_\nu$, hence by their product $Q$. Evaluation at $T$ gives $\sum_\lambda e_\lambda(T)=I$. The image of $e_\lambda(T)$ lies in $\ker p_\lambda(T)$ because $p_\lambda e_\lambda=b_\lambda Q$. On that kernel $e_\lambda(T)$ is the identity, and on each other kernel it vanishes. The sum of the operators proves spanning. Applying $e_\lambda(T)$ to a relation among vectors from the kernels picks out its $\lambda$ term and proves directness.

On the summand $\ker p_\nu(T)$, the operator $S_\lambda$ is $(\nu-\lambda)I+S_\nu$ and $S_\nu^{a_\nu}=0$. When $\nu\ne\lambda$, its inverse on this summand is
$$
\frac{1}{\nu-\lambda}\sum_{j=0}^{a_\nu-1}
   \left(\frac{-S_\nu}{\nu-\lambda}\right)^j .
$$
Multiplying gives the identity because the last power vanishes. If any power of $S_\lambda$ kills a vector, its components on all $\nu\ne\lambda$ are therefore zero. Conversely $S_\lambda^{a_\lambda}$ kills the whole $\lambda$ summand. This identifies the full union and proves nilpotence of the restricted shift. The roots of $\chi_T$ are precisely the eigenvalues by the determinant test. For any scalar outside the list of roots, $S_\lambda$ is invertible, so $V_\lambda=0$. Over $\mathbb C$ splitting is automatic. $\square$

**Kernel stabilization.** For any endomorphism $S$, equality $\ker S^j=\ker S^{j+1}$ propagates by taking inverse images under $S$. In dimension $n$, either a consecutive equality occurs before stage $n$ or the chain has reached dimension $n$ at stage $n$. Thus $\ker S^n$ already equals the union of all kernels. This bound uses dimension alone. In Lemma 1 the exponent $a_\lambda$ also works, and the largest chain length below gives the least exponent on a nonzero $V_\lambda$.

## Constructing the nilpotent chains

**Lemma 2 (lifting compatible bases through the kernels).** Every nilpotent operator $N$ on a finite-dimensional space $W$ has a basis of chains.

**Proof.** For $W=0$ take the empty basis. Otherwise let $s$ be the least positive integer with $N^s=0$. Let $K_r=\ker N^r$ for $0\le r\le s+1$ and $G_r=K_r/K_{r-1}$ for $1\le r\le s+1$, with $G_{s+1}=0$. For each $1\le r\le s$ the map
$$
\iota_r:G_{r+1}\longrightarrow G_r,\qquad [x]\longmapsto [Nx]
$$
is well-defined because $NK_{r+1}\subset K_r$ and $NK_r\subset K_{r-1}$. It is injective: if $Nx\in K_{r-1}$ then $N^r x=0$, so $x\in K_r$ and its class in $G_{r+1}$ vanishes.

Work downward from $r=s$ to $1$. At stage $r$, take the representatives already chosen at stage $r+1$, and apply $N$ to each. Their classes are a basis of $\iota_r(G_{r+1})$ by injectivity. Extend these classes to a basis of $G_r$. For each added class, choose an actual representative $w\in K_r$. This vector starts a new chain of exact length $r$ because its class is nonzero in $K_r/K_{r-1}$. When moving downward, keep each prescribed descendant as the actual vector obtained by applying $N$. Only the additional classes need arbitrary lifts. At $r=1$ every representative is killed by $N$. This procedure constructs each chain from its top $w$ to its bottom $N^{r-1}w$.

For each $r$, the vectors assigned to level $r$ project to a basis of $G_r$. Induction upward now shows that the vectors at levels at most $r$ form a basis of $K_r$. Spanning follows by subtracting a linear combination of level-$r$ vectors to move any vector of $K_r$ into $K_{r-1}$. Independence follows by reducing a relation modulo $K_{r-1}$ and then using independence at the lower levels. At $r=s$ we obtain a basis of $W$. Reorder it into chains, placing each bottom before its successors. $\square$

**Why the image condition matters.** For $N=E_{12}$ on $\mathbb C^3$, one has $K_1=\langle e_1,e_3\rangle$ and $K_2=\mathbb C^3$. Choosing $e_2$ at level $2$ forces the level-$1$ descendant $e_1$. Independently choosing the basis $(e_1+e_3,e_3)$ of $K_1$ gives a basis adapted to the filtration, yet neither level-$1$ vector is the descendant $Ne_2$. In the construction, $\iota_1(G_2)=\langle[e_1]\rangle$ must be included first. In coordinates, one can compute the kernels by elimination and extend the descendant classes using row reduction modulo the preceding kernel.

## Reading the block sizes from kernel dimensions

**Theorem 3 (Jordan form and its invariants).** Every $T$ as above has a chain basis. For each $\lambda$, let $d_r(\lambda)=\dim K_r(\lambda)$. The number of chains of length at least $r$ is $d_r-d_{r-1}$, and the number of length exactly $r$ is
$$
2d_r(\lambda)-d_{r-1}(\lambda)-d_{r+1}(\lambda)\qquad(r\ge1).
$$
The multiset of blocks is unique. If the block lengths at $\lambda$ are $s_{\lambda,1},\ldots,s_{\lambda,b_\lambda}$, then the exponent of $X-\lambda$ in $\chi_T$ is their sum and its exponent in $\mu_T$ is their maximum.

**Proof.** Apply Lemma 2 to each $N_\lambda$ in Lemma 1. Their chain bases concatenate to a basis of $V$, so, writing $S$ for the matrix of those columns in the original basis, $TS=SJ$ and the original matrix is $SJS^{-1}$. For a fixed $\lambda$, the shift is invertible on every other primary summand. On a length-$s$ chain at $\lambda$, the kernel at stage $r$ is the span of the first $\min(r,s)$ vectors. Thus $d_r=\sum_j\min(r,s_{\lambda,j})$. Applying the counting identity already proved in [Chapter 13, Primary blocks and the kernel profile](13-greens-theorem-and-the-literature-layer.md#primary-blocks-and-the-kernel-profile), now with $\deg f=1$, the first difference counts all chains reaching level $r$. Subtracting the next count gives the displayed second difference. The construction in Lemma 2 also identifies this number as $\dim G_r-\dim\iota_r(G_{r+1})$, the number of new tops lifted at stage $r$. Similarity preserves each kernel dimension, and two forms with the same blocks differ by permuting the chains.

The determinant of $XI-J$ is the product of its diagonal entries, giving the characteristic exponents. For the minimal exponents, on a block at $\lambda$ factor a nonzero polynomial as $p(X)=(X-\lambda)^k q(X)$ with $q(\lambda)\ne0$. Then $q(J_s(\lambda))$ is $q(\lambda)I_s$ plus a nilpotent polynomial in $N_s$ with zero constant term. The finite geometric inverse again applies. Hence $p(J_s(\lambda))=0$ exactly when $k\ge s$. A polynomial kills all blocks exactly when it is divisible by the product of the indicated maximal powers. This proves the minimal-polynomial statement. $\square$

In particular $T$ is diagonalizable precisely when every block has length one, equivalently when $\mu_T$ is square-free. The geometric multiplicity at $\lambda$ is $d_1(\lambda)$, the algebraic multiplicity is the eventual value of $d_r(\lambda)$, and the first stabilization stage at that eigenvalue is the longest length. These statements use the full profile even when the two polynomials happen to determine that profile in small dimensions.

## Powers, sums, and exponentials

**Proposition 4 (finite formulas on one block).** Set $J=J_s(\lambda)$ and $N=N_s$.

1. For $m\ge0$ and $\lambda\ne0$,
   $$
   J^m=\sum_{k=0}^{\min(m,s-1)}\binom{m}{k}\lambda^{m-k}N^k .
   $$
   In particular if $m<s$, the last possible term is $N^m$, including $I$ at $m=0$. For $\lambda=0$, $J^0=I_s$, $J^m=N^m$ for $1\le m<s$, and $J^m=0$ for $m\ge s$.
2. For $\lambda\ne0$ and $p\ge1$,
   $$
   J^{-p}=\sum_{k=0}^{s-1}(-1)^k\binom{p+k-1}{k}\lambda^{-p-k}N^k .
   $$
   A zero-eigenvalue block has no inverse. Negative powers of the whole operator require every block to be invertible.
3. For all $t\in\mathbb C$,
   $$
   \exp(tJ)=e^{t\lambda}\sum_{k=0}^{s-1}\frac{t^k}{k!}N^k.
   $$
   At $\lambda=0$ this is the same finite polynomial with scalar factor $1$.

**Proof.** The binomial theorem applies to the commuting matrices $\lambda I$ and $N$. The binomial expansion gives the first formula and nilpotence removes the terms with $k\ge s$. If $\lambda=0$, only the pure shift is being powered. If $\lambda\ne0$, set $Z=N/\lambda$. The inverse of $I+Z$ is $\sum_{k=0}^{s-1}(-Z)^k$ by telescoping. Raise it to the $p$th power. For $k<s$, the coefficient of $Z^k$ is $(-1)^k$ times the number of $p$-tuples of nonnegative integers with sum $k$. Separating $k$ identical marks into $p$ ordered groups gives $\binom{p+k-1}{k}$ by choosing the positions of $p-1$ separators. Terms of degree $s$ and higher vanish. Multiplying by $\lambda^{-p}$ gives the stated inverse power.

Define the exponential by its series $\sum_{m\ge0}(tJ)^m/m!$. For any operator norm the series converges absolutely by comparison with $e^{|t|\|J\|}$. In the binomial expansion the contribution from $N^k$ begins at $m=k$. Its coefficient is
$$
\sum_{m=k}^\infty \frac{t^m}{m!}\binom{m}{k}\lambda^{m-k}
   =\frac{t^k}{k!}\sum_{\ell=0}^\infty\frac{(t\lambda)^\ell}{\ell!}
   =\frac{t^k}{k!}e^{t\lambda}.
$$
The scalar series includes its constant term also at $\lambda=0$. The sum over $k$ is finite. Similarity carries each block formula to the original coordinates by the same $S$ and $S^{-1}$, since multiplication, sums and norm limits commute with conjugation by a fixed invertible matrix. $\square$

**Corollary 5 (finite sums of powers).** For $M\ge0$ set $g_M(z)=\sum_{m=0}^{M-1}z^m$, with $g_0=0$. Then on each block
$$
\sum_{m=0}^{M-1}J^m
  =\sum_{k=0}^{s-1}\frac{g_M^{(k)}(\lambda)}{k!}N^k
  =\sum_{k=0}^{s-1}
     \left(\sum_{m=k}^{M-1}\binom{m}{k}\lambda^{m-k}\right)N^k .
$$
Indeed the finite binomial expansion and exchange of the two finite sums gives the coefficients, with $\lambda^0$ the constant monomial $1$. For $\lambda=1$ the inner coefficient is $\binom{M}{k+1}$, with zero when $k+1>M$. This follows by telescoping $\binom{m}{k}=\binom{m+1}{k+1}-\binom{m}{k+1}$. At $\lambda=0$ the sum is $\sum_{k=0}^{\min(M-1,s-1)}N^k$ for $M>0$ and zero for $M=0$. For $\lambda\ne1$ the finite geometric identity gives $(I-J)^{-1}(I-J^M)$, with $(I-J)^{-1}$ supplied by the finite inverse formula. On the block at $\lambda=1$, summing raises the polynomial degree of the highest superdiagonal from $s-1$ to $s$.

## Growth and oscillation

**Proposition 6 (sharp orders in a fixed norm).** Write a nonzero eigenvalue as $\lambda=\rho e^{i\theta}$ with $\rho>0$. Factoring $\lambda^m$ in Proposition 4 gives a matrix polynomial in $m$ times $\rho^m e^{im\theta}$ once $m\ge s-1$. Its highest coefficient is $\lambda^{-(s-1)}N^{s-1}/(s-1)!$. In particular the norm on a nonzero-eigenvalue block is $\Theta(m^{s-1}\rho^m)$ as $m\to+\infty$. Here $\Theta$ means upper and lower bounds by positive constant multiples for all sufficiently large arguments. For real $t\to+\infty$ and $\lambda=a+ib$, the exponential on the block has norm $\Theta(t^{s-1}e^{at})$, with phase $e^{ibt}$ and highest matrix coefficient $N^{s-1}/(s-1)!$. An individual vector near the bottom of a chain can have a smaller polynomial degree. On the vector $u_j$ the largest surviving power of $N$ is $j-1$.

For $V\ne0$ and spectral radius $\rho(T)>0$, the whole norm satisfies
$$
\|T^m\|=\Theta(m^{h-1}\rho(T)^m),
$$
where $h$ is the longest block among eigenvalues of maximum modulus. If $\rho(T)=0$, all blocks are nilpotent and $T^m$ is eventually zero. For the exponential let $a_*=\max_\lambda\operatorname{Re}\lambda$ and let $h_*$ be the longest block among eigenvalues attaining that real part. Then
$$
\|\exp(tT)\|=\Theta(t^{h_*-1}e^{a_*t})\qquad(t\to+\infty).
$$

**Proof.** Each coefficient of $N^k$ has degree at most $k$ after factoring out the scalar phase and exponential magnitude. In the coordinate basis of a block, entry $(1,s)$ sees only $N^{s-1}$, including the diagonal when $s=1$. Its absolute value gives the lower order, since the leading coefficient is nonzero, and the sum of norms of the finitely many terms gives the upper order. For a block diagonal matrix the upper estimate follows by summing the block bounds and the lower estimate by selecting an entry in a block attaining the dominant pair. A strict loss in the exponential rate dominates any fixed polynomial factor. Equivalence of norms in finite dimension and conjugation by the fixed $S$ change bounds only by constants. For negative integer powers on an invertible block the same coefficient argument yields $\Theta(p^{s-1}\rho^{-p})$ as $p\to+\infty$, with phase $e^{-ip\theta}$. $\square$

For power sums with $\lambda\ne1$, a block of modulus less than one tends to $(I-J)^{-1}$. At modulus at least one, the nonconstant contribution comes from $-(I-J)^{-1}J^M$. If $|\lambda|=1$, $\lambda\ne1$, and $s=1$, the sum is bounded and can vanish along a subsequence. If $|\lambda|=1$ and $s>1$, the growing term has order $M^{s-1}$. These conclusions follow by the geometric identity and the invertibility of its constant factor.

## Remarks on the hypotheses

**A nonnormal countercheck.** In the three-dimensional example $A=iI+B$, the scalar terms cancel from $AA^*-A^*A=BB^*-B^*B$, where $*$ denotes conjugate transpose in the standard Hermitian inner product. Its $(1,1)$ entry is $2^2+1^2-0=5$. If $A=U\Delta U^*$ for a unitary $U$ and diagonal $\Delta$, both products would equal $U\Delta\Delta^*U^*$ because diagonal matrices commute with their adjoints. Thus the chain coordinate change cannot be replaced by unitary diagonalization here. The same example lacks even an ordinary eigenbasis because $\dim\ker(A-iI)=1$.

**A finite-field comparison.** In [Chapter 13, §13.2.1](13-greens-theorem-and-the-literature-layer.md#gl2-class-types), the scalar matrix $aI$ and the shear type $aI+E_{12}$, with $a\in\mathbb F_q^\times$, illustrate kernel profiles $(0,2,2,\ldots)$ and $(0,1,2,\ldots)$ at the linear factor. This uses the two matrices supplied by that classification. Its elliptic case has an irreducible quadratic over $\mathbb F_q$ and uses a primary polynomial block over the original field. The algebraic argument extends to finite-dimensional spaces over a field where the annihilating polynomial splits. The complex exponential and its growth use complex scalars and the usual complex norm.

**Dimension and scope.** On $\mathbb C[X]$ the forward shift $Tp=Xp$ has $\ker(T-\lambda I)^r=0$ for every $\lambda$ and finite $r$, since multiplication by a nonzero polynomial is injective. Thus finite dimensionality is a real hypothesis for the arbitrary-operator spanning theorem. These results concern finite-dimensional endomorphisms and make no assertion about any infinite-dimensional operator or proposed RH spectral object.

## Reading the fixed sources

**[Lean, read] Generalized eigenspaces and the kernel bound.** Mathlib's `Module.End.genEigenspace` takes the supremum of kernels up to the given extended-natural bound. Directedness gives a finite membership witness, and monotonicity identifies the bounded space with one kernel at a finite index. `ker_pow_constant` propagates equality of adjacent kernels and `ker_pow_le_ker_pow_finrank` uses finite dimension to bound the sequence. `isNilpotent_restrict_maxGenEigenspace_sub_algebraMap` uses the Noetherian stabilization index and the finite-stage restriction proof. `iSup_maxGenEigenspace_eq_top` inducts on the dimension, applying the induction hypothesis to the range of a shifted power and adding the complementary kernel. `independent_maxGenEigenspace` comes from finite-support independence of the generalized eigenspaces. [Pinned source register](../sources/SOURCES.md#chapter-7-jordan-chains-sums-of-powers-and-matrix-exponentials)

**[Lean, read] Characteristic and minimal polynomials.** `Matrix.aeval_self_charpoly` uses the adjugate identity with the factor $XI-A$ on the right so right evaluation telescopes. `LinearMap.aeval_self_charpoly` transports it through the chosen matrix algebra equivalence. `LinearMap.minpoly_dvd_charpoly` then applies the minimal-polynomial divisibility property. A2 uses both spanning and nilpotence in `Formalism.SA.P.trace_pow_eq_sum`: the trace of the power on a primary summand is its dimension times $\lambda^j$ because the difference from the scalar power is nilpotent and has trace zero. `GelfAMemAdjoinLow.lean` uses this actual identity for matrix traces. Trace discards the nilpotent terms that appear in the entrywise evolution of Proposition 4. [Pinned source register](../sources/SOURCES.md#chapter-7-jordan-chains-sums-of-powers-and-matrix-exponentials)

**[Lean, read] Primary cyclic structure and its actual consumer.** The A2 proof `GlobalTheory.CuspGL.primary_structure` starts from the polynomial module and a single annihilating irreducible power. It applies the PID torsion decomposition, removes exponent-zero quotients, and proves the kernel dimension by transporting each kernel to multiplication on the cyclic quotients. This theorem supplies primary blocks: for $f=X-\lambda$, multiplication by $X-\lambda$ on $\mathbb C[X]/((X-\lambda)^e)$ acts as $N_e$ in the reversed power basis $((X-\lambda)^{e-1},\ldots,1)$. A2 separately proves the two counting identities for $\sum_i\min(j,e_i)$, matches the fibers of the length functions, and produces an intertwiner for two primary operators with the same kernel dimensions. At the call in `primitive_eq_zero_of_primary`, Cayley–Hamilton provides the common annihilating power. A nilradical translate that preserves the first kernel has the same higher kernel dimensions by the archive’s separate kernel comparison, so the conjugacy transports the class-function value. These archive results use a cyclic-module proof. The graded-kernel construction of Lemma 2 and the assembled power, sum, and exponential arguments above are classical exposition. [Pinned source register](../sources/SOURCES.md#chapter-7-jordan-chains-sums-of-powers-and-matrix-exponentials)

**Classical references.** Axler's fourth edition treats generalized eigenspaces and split decomposition in §8B, then proves nilpotent and general Jordan bases in Theorems 8.45–8.46, printed pp. 322–324. His existence proof chooses an invariant complement to a longest chain using a linear functional. Lemma 2 above extends quotient bases along the induced injections. Higham and Al-Mohy give the derivative formula for a function of a Jordan block in Definition 2.1, printed p. 161, and the matrix exponential series in §2.3, p. 163. [Source register](../sources/SOURCES.md#chapter-7-jordan-chains-sums-of-powers-and-matrix-exponentials)
