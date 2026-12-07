# Weyl integration on U(n): eigenangles, Haar measure and characters

This Chapter 13 companion computes the measure on conjugacy classes of the compact unitary group. The proof and calculations are classical [Expository] material. The identification of Schur polynomials with irreducible characters uses a named [Paper] input. [Source register](../sources/SOURCES.md#ch13-weyl-integration-sources)

## 1. Why eigenangles need a weight

A trace, a determinant and a character have the same value at $U$ and $gUg^{-1}$. Diagonalizing $U$ reduces their evaluation to its eigenvalues. Integration also requires the Haar volume of each region of eigenvalue space. Rotating the eigenvectors of $\operatorname{diag}(z_1,z_2)$ changes the matrix to first order by an amount proportional to $\lvert z_1-z_2\rvert$. When the eigenvalues coincide, the rotation fixes the matrix. Each pair of eigenlines contributes two real directions of this kind.

**Example.** Both $\operatorname{diag}(1,-1)$ and $\operatorname{diag}(i,-i)$ have trace zero. Their determinants are $-1$ and $1$, so their conjugacy classes differ. Both squared eigenvalue gaps are $4$. At the identity the gap is zero and every orthonormal basis is an eigenbasis.

## 2. Conjugacy classes and regular coordinates

**Definition.** Fix $n\ge1$, write $G=U(n)=\{U:U^\dagger U=I\}$, where $\dagger$ denotes conjugate transpose, and let $dU$ be regular Haar probability. A continuous class function is a continuous $f:G\to\mathbb C$ with $f(gUg^{-1})=f(U)$. Write
$$
T=\{D(z)=\operatorname{diag}(z_1,\ldots,z_n):z\in(S^1)^n\},
\qquad
\Delta(z)=\prod_{i<j}(z_i-z_j).
$$
The regular sets $T_{\mathrm{reg}}$ and $G_{\mathrm{reg}}$ consist of matrices with pairwise distinct eigenvalues. They are open since the discriminant of the characteristic polynomial is continuous and vanishes precisely at repeated roots.

**Lemma 1 (the class space).** Diagonal inclusion induces a homeomorphism from $(S^1)^n/S_n$ onto the space of unitary conjugacy classes, both with the quotient topology.

**Proof.** The spectral theorem gives a unitary eigenbasis. Two diagonal matrices are conjugate exactly when their eigenvalues agree with multiplicities, in which case a permutation matrix conjugates them. Diagonal inclusion therefore gives a continuous bijection on the quotient spaces. The target is Hausdorff since the orbit relation is the image of the compact space $G\times G$ under $(g,U)\mapsto(U,gUg^{-1})$, so it is a closed equivalence relation on the compact Hausdorff space $G$. The source is compact, hence the bijection is a homeomorphism.

Continuous class functions are therefore precisely the continuous symmetric functions of the eigenvalues. The coefficients of
$$
\det(xI-U)=x^n-e_1(z)x^{n-1}+e_2(z)x^{n-2}-\cdots+(-1)^ne_n(z)
$$
determine the unordered spectrum. Here $e_j$ is the $j$th elementary symmetric polynomial, $e_1=\operatorname{tr} U$ and $e_n=\det U$. Also $p_k=\operatorname{tr}(U^k)=\sum_j z_j^k$ for $k\ge 1$. Put $E(t)=\prod_j(1+z_jt)=\sum_{k=0}^ne_k t^k$. Expanding $E'(t)/E(t)=\sum_j z_j/(1+z_jt)$ as a formal series gives
$$
ke_k=\sum_{m=1}^k(-1)^{m-1}e_{k-m}p_m,\qquad e_0=1.
$$
Over $\mathbb C$ we can divide by $k$ at each step, so $p_1,\ldots,p_n$ recover every coefficient. The polynomial invariant algebra for conjugation on all complex matrices is treated in the [one-matrix companion](13-conjugation-invariants-of-one-matrix.md).

**Metric convention.** Give $\mathfrak u(n)=\{X:X^\dagger=-X\}$ the real inner product $\operatorname{Re}\operatorname{tr}(X^\dagger Y)$. The group is a compact smooth manifold of real dimension $n^2$. Indeed, the derivative of $U\mapsto U^\dagger U$ at a unitary $U$ sends $H$ to $U^\dagger H+H^\dagger U$ and maps $UB/2$ to $B$ for every Hermitian $B$. Closedness and bounded entries give compactness. The tangent space at the identity is $\mathfrak u(n)$. Conjugation by a unitary matrix preserves the inner product, so the left-translated metric is bi-invariant. Its Riemannian volume $dv_G$ is finite and invariant, and Haar uniqueness gives $dU=dv_G/\operatorname{vol}(G)$.

The Lie algebra $\mathfrak t$ of $T$ consists of the matrices $i\operatorname{diag}(a_1,\ldots,a_n)$ with real $a_j$. Its orthogonal complement $\mathfrak m$ consists of the skew-Hermitian matrices with zero diagonal. Use the smooth homogeneous space $G/T$ of cosets $gT$ with the metric obtained by transporting the inner product on $\mathfrak m$ at $T$ by left translation. The action of $T$ preserves $\mathfrak m$ and its inner product, so this convention is independent of the coset representative. The closed-subgroup quotient theorem identifies the tangent space at $T$ with $\mathfrak u(n)/\mathfrak t\simeq\mathfrak m$. Locally the identification comes from $(X,H)\mapsto e^Xe^H$ for $X\in\mathfrak m$ and $H\in\mathfrak t$, with derivative $(X,H)\mapsto X+H$ at zero. Use $dv_{G/T}$ for the quotient volume and $dv_T$ for the induced torus volume. The angular tangent matrices $iE_{jj}$, where $E_{jj}$ is a matrix unit, are orthonormal. Thus $dv_T=d\theta_1\cdots d\theta_n$ in angular coordinates modulo $2\pi$.

**Lemma 2 (the Jacobian).** The map $\Phi:G/T\times T\to G$ given by $\Phi(gT,D)=gDg^{-1}$ has absolute real Jacobian $\lvert\Delta(z)\rvert^2$ at $(gT,D(z))$.

**Proof.** Every element of $T$ commutes with $D$, so the map is well defined. Left translation on $G/T$ and conjugation in the target are isometries. At $(T,D)$ differentiate $e^{sX}D e^{sH}e^{-sX}$ at zero, then translate back to the identity by $D^{-1}$ on the left. The resulting map is
$$
(X,H)\longmapsto D^{-1}XD-X+H,\qquad X\in\mathfrak m,\ H\in\mathfrak t.
$$
The angular block is the identity. For $i<j$ the real two-plane with $X_{ij}=w$, $X_{ji}=-\overline w$ and all other entries zero has squared norm $2\lvert w\rvert^2$. The planes are mutually orthogonal. The map multiplies $w$ by $z_j/z_i-1$. Complex multiplication by $a+ib$ has real determinant $a^2+b^2$, so this block contributes $\lvert z_j/z_i-1\rvert^2=\lvert z_j-z_i\rvert^2$. Multiplying all the blocks gives the asserted Jacobian.

**Lemma 3 (the sheets and the exceptional sets).** The restriction $\Phi:G/T\times T_{\mathrm{reg}}\to G_{\mathrm{reg}}$ is an $n!$-sheeted covering. Both exceptional sets have volume zero.

**Proof.** Lemma 2 and the inverse function theorem give local diffeomorphisms on the regular domain. For a given regular $U$, each of the $n!$ orderings of the eigenvalues determines one $D$. For each ordering, the eigenbasis matrix is unique up to multiplying its columns by phases, giving exactly one coset $gT$. The restriction is proper because the inverse image of a compact subset of $G_{\mathrm{reg}}$ under the full map from $G/T\times T$ is compact and lies in the regular domain. Choose disjoint local inverse neighborhoods at the $n!$ preimages. If other inverse points occurred arbitrarily close to the given target point, a sequence of them over a compact neighborhood would have a convergent subsequence by properness. Its limit would be one of the preimages inside the chosen neighborhoods. Shrink the target neighborhood to exclude other inverse points and intersect it with the $n!$ local images. This gives an evenly covered neighborhood.

For $i<j$, the wall $T_{ij}=\{D(z):z_i=z_j\}$ is a smooth subtorus of dimension $n-1$. These finitely many walls cover $T\setminus T_{\mathrm{reg}}$. Diagonalization shows that $\Phi(G/T\times T_{ij})$ cover $G\setminus G_{\mathrm{reg}}$. Each source manifold has dimension $(n^2-n)+(n-1)=n^2-1$. To see why a lower-dimensional smooth image has volume zero, use countably many compact coordinate boxes in the source whose images lie in target charts. The map is Lipschitz on each such box. Subdividing into cubes of side $h$ covers the image by $O(h^{-d})$ balls of radius $O(h)$ for source dimension $d$. The total ambient $m$-dimensional volume tends to zero as $h^{m-d}$ for $m>d$. Smooth volume densities in the charts preserve nullity. Apply this argument to the maps $\Phi$ on the walls and to the wall inclusions into $T$. For $n=1$ there are no walls and there is one sheet.

## 3. The integral and its normalization

**Theorem (Weyl integration on $U(n)$).** For every continuous class function $f:U(n)\to\mathbb C$,
$$
\int_{U(n)} f(U)\,dU
=
\frac{1}{n!(2\pi)^n}
\int_{[0,2\pi)^n}
f\bigl(D(e^{i\theta_1},\ldots,e^{i\theta_n})\bigr)
\left\lvert\prod_{i<j}(e^{i\theta_i}-e^{i\theta_j})\right\rvert^2
\,d\theta_1\cdots d\theta_n .
$$

**Proof.** Change of variables on the inverse sheets counts the integral over $G_{\mathrm{reg}}$ exactly $n!$ times when integrated over $G/T\times T_{\mathrm{reg}}$ with the Jacobian from Lemma 2. One can take a countable evenly covered open cover of the target, split it into disjoint Borel pieces, and apply the chart formula on each sheet over each piece. The null sets permit integration over the full spaces. Since $f(\Phi(gT,D))=f(D)$, integration over the quotient and division by the group volume give
$$
\int_G f\,dU
=\frac{\operatorname{vol}(G/T)}{n!\operatorname{vol}(G)}
\int_T f(D)\lvert\Delta(z)\rvert^2\,dv_T.
$$
To determine the coefficient, apply this identity to $1$. The Vandermonde determinant satisfies $\Delta(z)=\det[z_i^{\,n-j}]_{i,j=1}^n$. Indeed, the determinant is alternating, so each $z_i-z_j$ divides it. The distinct linear factors are pairwise nonassociate primes in the polynomial ring. Their product has exactly the total degree of the determinant, and the coefficient of $z_1^{n-1}z_2^{n-2}\cdots z_n^0$ is $1$ in both.

Let $dm_n=\prod_j d\theta_j/(2\pi)$ be torus probability measure. The integral of $e^{ik\theta}$ against $d\theta/(2\pi)$ is $1$ for $k=0$ and $0$ for every other integer $k$, by evaluating the antiderivative in the latter case. Expanding $\Delta$ gives $n!$ signed monomials with distinct exponent vectors, the permutations of $(n-1,\ldots,0)$. In the squared modulus every unequal pair integrates to zero and every equal pair contributes $1$. Hence
$$
\int_T \lvert\Delta(z)\rvert^2\,dm_n=n!,
\qquad
\int_T \lvert\Delta(z)\rvert^2\,dv_T=n!(2\pi)^n.
$$
Using $\int_G1\,dU=1$ gives the claimed coefficient. This normalization uses only circle monomials. At $n=1$ the product is empty and the result is uniform angle measure.

**Remark.** The symmetric torus density gives the law of a uniformly randomized labeling of the unordered eigenvalues. Equivalently, one can integrate over the ordered chamber $0\le\theta_1<\cdots<\theta_n<2\pi$ with $n!$ times that density. Near a two-eigenvalue collision the corresponding squared gap tends to zero, as the eigenbasis directions for that pair shrink. [Meckes, Theorem 3.1 and its proof](https://case.edu/artsci/math/mwmeckes/elizabeth/Haar_book.pdf#page=70)

## 4. Two trace moments on U(2)

Write $a=\theta_1-\theta_2$ modulo $2\pi$ and $c=\cos a$. Then
$$
\lvert z_1+z_2\rvert^2=2+2c,\qquad
\lvert z_1-z_2\rvert^2=2-2c .
$$
Under $dm_2$, the angle $a$ has uniform circle measure by angular translation. Write $M$ for its average. Translation by $\pi$ gives $M(c)=M(c^3)=0$, and $2c^2=1+\cos(2a)$ gives $M(c^2)=1/2$. The theorem yields
$$
\begin{aligned}
\int_{U(2)}\lvert\operatorname{tr} U\rvert^2\,dU
&=\tfrac12 M\big((2+2c)(2-2c)\big)
=2(1-\tfrac12)=1,\\
\int_{U(2)}\lvert\operatorname{tr} U\rvert^4\,dU
&=\tfrac12 M\big((2+2c)^2(2-2c)\big)
=4M(1+c-c^2-c^3)=2.
\end{aligned}
$$
These are the two smallest positive balanced moments of the trace in the unitary moment formula. [Meckes, Proposition 3.11(1)](https://case.edu/artsci/math/mwmeckes/elizabeth/Haar_book.pdf#page=89)

## 5. The Schur pairing and a calculation on U(3)

For a partition $\lambda_1\ge\cdots\ge\lambda_n\ge0$, with zeros appended as needed, put $\delta=(n-1,\ldots,0)$ and define the alternant $A_\alpha(z)=\det[z_i^{\,\alpha_j}]_{i,j=1}^n$. The Schur polynomial is $s_\lambda=A_{\lambda+\delta}/A_\delta$. Divisibility by each $z_i-z_j$ makes it a polynomial, and the alternating signs in the numerator and denominator cancel, so it is symmetric. Write $\chi_\lambda(U)=s_\lambda(z)$ for the resulting class function. The assertion that these are irreducible characters is the polynomial part of the Weyl character formula [Paper]. [Meckes, Theorem 1.15](https://case.edu/artsci/math/mwmeckes/elizabeth/Haar_book.pdf#page=37)

**Lemma 4 (Schur orthogonality by alternants).** With the convention $\langle f,h\rangle=\int_G f(U)\overline{h(U)}\,dU$, one has $\langle\chi_\lambda,\chi_\mu\rangle=1$ for $\lambda=\mu$ and $0$ otherwise.

**Proof.** The Weyl weight cancels the two denominators on the regular torus. The weighted integrand equals $A_{\lambda+\delta}\overline{A_{\mu+\delta}}$ everywhere by the polynomial identities. The Haar pairing becomes $1/n!$ times the torus integral of that product. Each exponent list is strictly decreasing, so its permuted vectors are all distinct. Two such lists share a permuted vector only if they coincide. The circle integrals leave exactly the $n!$ equal pairs for equal lists, each with product of signs $1$, and zero pairs for distinct lists.

**Example (symmetric and exterior squares of $\mathbb C^3$).** On the diagonal, the action on $\operatorname{Sym}^2(\mathbb C^3)$ has eigenvalues $z_i^2$ and $z_i z_j$ for $i<j$. The action on $\bigwedge^2(\mathbb C^3)$ has eigenvalues $z_i z_j$ for $i<j$. Their characters are respectively $p_1^2-e_2=(p_1^2+p_2)/2$ and $e_2=(p_1^2-p_2)/2$.

Multiplication of an alternant by $p_1$ sums the alternants obtained by raising one exponent by one. In each determinant monomial, each variable appears once, so raising its exponent is the same as choosing the corresponding column. Likewise multiplication by $e_2$ raises two distinct exponents, summed over column pairs. Using $\delta=(2,1,0)$ gives
$$
\begin{aligned}
p_1 A_{(2,1,0)} &= A_{(3,1,0)},\\
p_1 A_{(3,1,0)} &= A_{(4,1,0)}+A_{(3,2,0)},\\
e_2 A_{(2,1,0)} &= A_{(3,2,0)}.
\end{aligned}
$$
Omitted terms have two equal exponents and thus two equal columns. The symmetric-square and exterior-square characters are $s_{(2,0,0)}$ and $s_{(1,1,0)}$. Their numerators have Fourier supports given by the six permutations of $(4,1,0)$ and the six permutations of $(3,2,0)$, respectively. No vectors coincide across the supports, giving cross inner product $0$. In each norm squared the six equal pairs contribute $1$ each, giving $6/3!=1$. Both characters transform by the same scalar weight, of degree two, so scalar rotation alone gives no vanishing of their cross pairing.

## 6. Two checks on the scope of the formula

**Omitting the Vandermonde.** Keeping $1/(n!(2\pi)^n)$ with the weight removed gives mass $1/n!$. Even after normalizing to the probability $dm_n$, the flat model on $U(2)$ gives $M(2+2c)=2$ and $M((2+2c)^2)=6$. The Haar values are $1$ and $2$.

**Using the full torus for $SU(n)$.** In $SU(n)$ the eigenangles satisfy $\theta_1+\cdots+\theta_n=0\bmod 2\pi$. Its diagonal torus is $T\cap SU(n)$, with its own Haar probability. For example, the function $\det U$ on $SU(n)$ is identically $1$. Its extension as the determinant on $U(n)$ gives zero in the full-torus formula, since simultaneous rotation $z_j\mapsto az_j$ leaves the squared Vandermonde and torus measure invariant and multiplies $\prod_jz_j$ by $a^n$. Choose $a\in S^1$ with $a^n\ne1$. The constant extension gives $1$ by the same formula. The copied rule would therefore depend on the extension of the same function on $SU(n)$.

## 7. How the archive uses the neighboring constructions

The compact Reynolds operator $v\mapsto\int_G\rho(g)v\,dg$ on a finite-dimensional continuous representation projects onto $V^G$. Taking the trace gives $\int_G\chi_\rho\,dg=\dim V^G$. For $G=U(n)$ the eigenangle formula computes this scalar, as well as pairings of class functions. The underlying operator average acts on individual vectors or polynomials. A2's ClassFin route constructs its polynomial projection from stable complements and uses it with the hypotheses of its own invariant-generation argument. [Compact Reynolds companion](13-compact-reynolds-model.md)

The finite-group character pairing in P16 uses a normalized sum and the dimension of equivariant Hom. That finite pairing gives the multiplicities in the finite character decomposition. The finite central-idempotent and Green calculations belong to that setting. [Chapter 13, §13.4.15](13-greens-theorem-and-the-literature-layer.md#13415-central-idempotent-orthogonality-zidemorthogonal_holds-and-the-representation-level-bridge-to-pmgreencuspidal)

**Nearby formal arguments [Lean, read].** A2 obtains probability Haar on the all-positive unitary model by normalizing on the full compact group. The two actual calls in the compact block density proof use those probability measures for local exponential-chart estimates. A2 also computes the Weyl discriminant of a diagonal matrix as the product of the ordered factors $1-z_j/z_i$ for $i\ne j$. On the unitary torus its modulus is exactly $\lvert\Delta(z)\rvert^2$. The archive proves a one-dimensional integration case by reducing the Cartan system to the whole group and using translation invariance. The trace-formula files define two general Weyl integration propositions for Cartan and orbital integrals on unitary groups of signature $\varepsilon$. Under the stronger of these hypotheses, the integral comparison for complex tests applies to a locally integrable function invariant under conjugation on the regular locus. Its zero-integral corollary is used in the pseudo-coefficient trace argument. [Declaration and consumer register](../sources/SOURCES.md#ch13-weyl-integration-sources)

**Reading boundary [Open].** A bounded search at the fixed A2 and Mathlib pins located no general production proof of the normalized $U(n)$ eigenangle formula. The local reading establishes the stated interfaces and the conditional arguments that consume them. [Source register](../sources/SOURCES.md#ch13-weyl-integration-sources)
