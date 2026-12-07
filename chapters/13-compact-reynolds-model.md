# Reynolds operators from compact matrix groups

## Motivation

A polynomial in the entries of two column vectors changes when both columns are rotated. The determinant of the two columns survives every determinant-one rotation. Averaging over all such rotations extracts an invariant part of any polynomial. For example, on a two-by-two matrix with entries $x,y,z,w$ in row order, the $\mathrm{SU}(2)$ average sends $xw$ to $(xw-yz)/2$. The coefficient $1/2$ comes from the probability normalization and the symmetry between the two entries of a unit vector.

This chapter constructs the average for continuous representations of compact groups and then applies it to polynomials. It supplies a classical model for the Reynolds hypothesis in [Hilbert finiteness for matrix invariants](13-hilbert-finiteness-of-invariants.md). The [stable-complement construction](09-reynolds-from-complements.md) supplies the corresponding algebraic projection. The [smooth compact-open average](07-chains-of-theta-lifts.md#smooth-vectors-in-the-hilbert-completion) and the [QR and Haar volume calculation](09-heights-slopes-and-near-orthogonality.md#9427-paying-the-shared-compact-dual-haar-normalization-from-coordinate-densities) give separate applications of Haar measure.

## Examples

**A circle with mixed weights [Expository].** On a column with three coordinates let $t\in U(1)$ act by $\operatorname{diag}(t,t^2,t^{-3})$. Write $L_t f(X)=f(t\cdot X)$. Then $L_t(x^a y^b z^c)=t^{a+2b-3c}x^a y^b z^c$. Inversion of $t$ gives the same average, so we may use these pullbacks directly. The pushforward of $d\theta/(2\pi)$ by $\theta\mapsto e^{i\theta}$ is probability Haar because angular translation preserves the integral of every periodic continuous function. For an integer $m\ne0$, the antiderivative $e^{im\theta}/(im)$ gives integral zero over $[0,2\pi]$. At $m=0$ the normalized integral equals one. Thus
$$
P(x^a y^b z^c)=
\begin{cases}
x^a y^b z^c,&a+2b=3c,\\
0,&a+2b\ne3c.
\end{cases}
$$
With $c=0$ only the constant survives. With $c=1$, the pairs $(a,b)=(3,0),(1,1)$ give $x^3z$ and $xyz$. With $c=2$, the four pairs $(6,0),(4,1),(2,2),(0,3)$ give $x^6z^2,x^4yz^2,x^2y^2z^2,y^3z^2$. These checks are by the exponent of $z$, and the surviving monomials can have different total degrees. For instance $P(2+x+xy+x^3z+4xyz+y^3z^2)=2+x^3z+4xyz+y^3z^2$. Multiplying by $xyz$ leaves each weight unchanged, so $P(xyz\,f)=xyz\,P(f)$. Also $P(x)=P(yz)=0$ while $P(x\cdot yz)=xyz$. The averaging map is linear over the invariant ring.

**Two columns for $\mathrm{SU}(2)$ [Expository].** Put $X=\begin{pmatrix}x&y\\z&w\end{pmatrix}$ and $\Delta=xw-yz$. Each element of $\mathrm{SU}(2)$ has the form $k=\begin{pmatrix}a&b\\-\overline b&\overline a\end{pmatrix}$ with $|a|^2+|b|^2=1$. Indeed the first row has unit norm, and the orthonormal second row and determinant one force the displayed second row. Under $X\mapsto kX$ the coordinates become
$$
x'=ax+bz,\qquad y'=ay+bw,\qquad
z'=-\overline b x+\overline a z,\qquad w'=-\overline b y+\overline a w.
$$
The central element $-I$ kills every odd-degree average, by left translation in the integral. For the diagonal subgroup $\operatorname{diag}(t,t^{-1})$, all degree-two monomials with both factors in the same row have nonzero weight and average to zero, by right translation in the integral. For the four remaining monomials expand the products. Right multiplication of $k$ by $\operatorname{diag}(t,t^{-1})$ sends $(a,b)$ to $(at,bt^{-1})$. Hence the means of $a\overline b$ and $b\overline a$ vanish, since they acquire the factors $t^2$ and $t^{-2}$. Right multiplication by $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$ exchanges $|a|^2$ and $|b|^2$. Their sum is one, so each has mean $1/2$.

In $x'z'$, the terms $|a|^2xz$ and $-|b|^2zx$ cancel on integration. The same cancellation occurs in $y'w'$. In $x'w'$ the two terms are $|a|^2xw$ and $-|b|^2zy$, whereas in $y'z'$ they are $|a|^2yz$ and $-|b|^2wx$. Therefore
$$
P(xz)=P(yw)=0,\qquad P(xw)=\Delta/2,\qquad P(yz)=-\Delta/2.
$$
The invariant homogeneous spaces in degrees $0,1,2,3$ are respectively $\mathbb C,0,\mathbb C\Delta,0$. One can see the degree-two assertion directly: the torus leaves only the four products just considered, and $\Delta(kX)=\det(k)\Delta(X)=\Delta(X)$. Multiplication by $\Delta$ gives, for example, $P(\Delta xw)=\Delta^2/2$. The classical group comparison below will determine all invariant degrees in this two-column example.

## Definitions

Let $K$ be a compact Hausdorff group. Use its regular Borel left Haar measure normalized by $\mu(K)=1$ and write $dk=d\mu(k)$. Existence and uniqueness up to scale are the Haar theorem. For $h\in K$, right translation $k\mapsto kh$ is a homeomorphism commuting with left translation. Its pushforward of $\mu$ is again regular left Haar with mass one, hence equals $\mu$. Inversion then pushes $\mu$ to a regular left Haar probability as well, because it exchanges right and left translations. These facts justify changes of variable on either side and $k\mapsto k^{-1}$.

A continuous complex representation here is a continuous homomorphism $\rho:K\to\mathrm{GL}(V)$ with $V$ finite-dimensional and with its usual vector-space topology. Give $V$ any Hermitian inner product $B_0$, linear in the first argument. Define
$$
B(v,w)=\int_K B_0(\rho(k)v,\rho(k)w)\,dk,\qquad
P_V(v)=\int_K \rho(k)v\,dk .
$$
The scalar integral uses real and imaginary parts. For a continuous $V$-valued function, integrate its components in any basis. Each coordinate is bounded on $K$ and Borel measurable, so it is integrable against the finite measure. For a linear map $T:V\to V'$ between finite-dimensional spaces, each coordinate of $TF$ is a finite linear combination of coordinates of $F$. Thus $\int_K TF\,dk=T\int_K F\,dk$. Applied to basis changes, this proves coordinate independence. This is the finite-dimensional Bochner integral.

Write $V^K=\{v:\rho(k)v=v\text{ for all }k\in K\}$ and
$$
D_K(V)=\operatorname{span}_{\mathbb C}\{\rho(k)v-v:k\in K,\ v\in V\}.
$$
The span is algebraic. An intertwiner $T:V\to V'$ is complex linear with $T\rho(k)=\rho'(k)T$ for all $k$.

## The compact-group theorem [Expository]

**Lemma (unitary structure and complements).** The averaged form $B$ is positive definite and $K$-invariant. With respect to $B$, the orthogonal complement of every $K$-stable subspace is $K$-stable.

**Proof.** The integral preserves sesquilinearity and Hermitian symmetry. If $v\ne0$, the integrand in $B(v,v)$ is continuous and strictly positive at every $k$, because each $\rho(k)$ is invertible. Compactness gives a strictly positive minimum, and $\mu(K)=1$ gives $B(v,v)>0$. Right invariance gives
$$
B(\rho(h)v,\rho(h)w)=\int_K B_0(\rho(kh)v,\rho(kh)w)\,dk=B(v,w).
$$
A $B$-orthonormal basis makes the matrices of $\rho$ unitary. For $w\in U^\perp$ and $u\in U$, the identity $B(\rho(h)w,u)=B(w,\rho(h^{-1})u)=0$ proves stability of $U^\perp$. Finite-dimensional orthogonal decomposition gives $V=U\oplus U^\perp$.

**Lemma (image, kernel and naturality).** The linear map $P_V$ is a projection with image $V^K$ and kernel $D_K(V)$. It preserves every stable subspace, is the $B$-orthogonal projection, and satisfies $P_{V'}T=TP_V$ for every intertwiner.

**Proof.** Linearity follows by integrating coordinates. Left translation gives $\rho(h) P_V(v)=\int_K\rho(hk)v\,dk=P_V(v)$. On $V^K$ the integrand is constant, so $P_V(v)=v$. This proves idempotence and identifies the image. Right translation gives $P_V(\rho(h)v)=P_V(v)$, so $D_K(V)\subseteq\ker P_V$. Conversely let $q:V\to V/D_K(V)$ be the linear quotient map. Since $q(\rho(k)v)=q(v)$, commuting $q$ with integration yields $q(P_V(v))=q(v)$. Thus $v-P_V(v)$ lies in the difference span and $\ker P_V\subseteq D_K(V)$. The entire argument takes place in finite-dimensional spaces, including the quotient.

For an intertwiner, moving $T$ under the integral gives $TP_V(v)=P_{V'}(Tv)$. In particular, inclusion of a stable subspace $U$ intertwines its restricted representation with the original one, so $P_V(U)\subseteq U$. Finally, for $u\in V^K$,
$$
B(\rho(k)v-v,u)=B(v,\rho(k^{-1})u)-B(v,u)=0 .
$$
Hence $D_K(V)\subseteq (V^K)^\perp$. Both subspaces have dimension $\dim V-\dim V^K$ by the projection identity and positive definiteness. This identifies the kernel with the orthogonal complement.

## Polynomial averaging and the algebraic projection [Expository]

**Lemma (compatible averages).** Let $K\subseteq\mathrm{GL}_d(\mathbb C)$ be a compact matrix group acting on $M_{d,r}(\mathbb C)$ by left multiplication. Its polynomial ring $A=\mathbb C[X_{ij}]$ has a degree-preserving complex-linear projection onto $A^K$. It is linear over $A^K$ and preserves every $K$-stable linear subspace of $A$.

**Proof.** Put $L_g f(X)=f(gX)$. Then $L_g L_h=L_{hg}$, so $\rho(g)=L_{g^{-1}}$ is a representation. Each substitution sends variables to homogeneous linear forms. It preserves the space $A_{\le n}$ of polynomials of degree at most $n$ and its individual homogeneous summands $A_j$ for $0\le j\le n$. The action on each of these finite-dimensional spaces is continuous. In a monomial basis the coefficients are polynomials in the entries of $g^{-1}$, which are continuous in $g$.

Let $P_{\le n}$ average the representation on $A_{\le n}$. The inclusion $A_{\le n}\to A_{\le m}$ for $m\ge n$ intertwines, so $P_{\le m}$ restricts to $P_{\le n}$. Inclusion of each homogeneous summand also intertwines, so the average acts degree by degree. The compatible maps define a linear map $P:A\to A$ with $P(A_j)\subseteq A_j$ for every $j$. For each input, the integral is taken inside one $A_{\le n}$ in its monomial basis. Evaluation at $X$ is a linear map on this space. Moving evaluation through the integral and using inversion gives
$$
(Pf)(X)=\int_K f(kX)\,dk.
$$
The image is the fixed polynomial space, equivalently the polynomials invariant at every complex matrix $X$. Equality of polynomial functions over $\mathbb C$ implies equality in $A$. The identity on this space also follows degree by degree. For an invariant $a\in A_{\le m}$, the map $A_{\le n}\to A_{\le n+m}$ given by $f\mapsto af$ intertwines. Hence $P(af)=aP(f)$. For a stable linear subspace $U\subseteq A$, the intersection $U\cap A_{\le n}$ is stable and finite-dimensional. Averaging there gives the same answer as in $A_{\le n}$ by inclusion. It follows that $P(U)\subseteq U$.

**Comparison with stable complements.** On each finite-dimensional piece the stable-complement theorem projects onto the same fixed space along the same algebraic difference span. The two projections coincide by uniqueness in the direct sum. One can also apply the algebraic theorem to the entire ring in this compact model. To produce its hypothesis, let $U$ be any stable linear subspace, put $U_n=U\cap A_{\le n}$, and choose a stable complement $C_0$ to $U_0$ in $A_{\le0}$. If $A_{\le n}=U_n\oplus C_n$, then $U_{n+1}\cap C_n=0$. Take a stable complement $E$ to $U_{n+1}\oplus C_n$ in $A_{\le n+1}$ by the finite-dimensional lemma and put $C_{n+1}=C_n\oplus E$. Their increasing union $C$ gives $A=U\oplus C$, since every polynomial has finite degree. Thus the algebraic construction applies. The kernel of the assembled average is the span of all polynomial differences: each difference is killed in a large enough finite-degree space, and each polynomial killed by $P$ lies in the difference span in its own degree-bounded space. Together with the image this identifies the two projections on $A$.

## The classical matrix comparisons [Expository]

**Lemma (Zariski density in the two classical models).** The inclusion $U(d)\subseteq\mathrm{GL}_d(\mathbb C)$ is Zariski dense, and $\mathrm{SU}(d)\subseteq\mathrm{SL}_d(\mathbb C)$ is Zariski dense.

**Proof.** Both compact groups are closed in the matrix space by their defining equations, and the unit row norms bound the entries. For $g\in\mathrm{GL}_d(\mathbb C)$ put $B_g=(g^\dagger g)^{1/2}$ and $u=gB_g^{-1}$. The spectral theorem defines the positive square root and shows that $u$ is unitary. Write $B_g=\exp H$ with $H$ Hermitian by taking real logarithms of the positive eigenvalues. For $g\in\mathrm{SL}_d(\mathbb C)$ the eigenvalue product of $B_g$ is $|\det g|=1$, so $\operatorname{tr}H=0$ and $\det u=1$. The curve $u\exp(zH)$, for $z\in\mathbb C$, has holomorphic matrix entries and holomorphic inverse. Its values at $z=it$ for real $t$ lie in the compact group, since $H$ is Hermitian and, in the special unitary case, traceless. A regular function on $\mathrm{GL}_d(\mathbb C)$ is a polynomial in the entries and the inverse determinant. On $\mathrm{SL}_d(\mathbb C)$ it is represented by a polynomial in the entries. Restrict any such function vanishing on the compact group to this curve. The resulting entire function vanishes on the imaginary axis, so it vanishes at $z=1$ by the identity theorem. Its value there is the original function at $g$. This proves both assertions.

In either pair $(K,G)$, on each $A_{\le n}$ the matrix coefficients of $\rho(g)=L_{g^{-1}}$ are regular functions on $G$. For a vector $v$ fixed by $K$, the coordinates of $\rho(g)v-v$ vanish on $K$, hence on $G$. The same argument, now composing with the quotient by a $K$-stable subspace, shows that each such subspace is $G$-stable. In finite dimension, the annihilator of the span of $K$-differences consists of the linear functionals $\ell$ with $\ell(\rho(k)v-v)=0$ for all $k,v$. For each $v$ this identity is regular in $g$, so the annihilator is also that of the $G$-difference span. The two spans coincide by the double-annihilator identity. Passing to the union of degree-bounded spaces gives equality of fixed spaces and of difference spans on $A$. A $K$-stable subspace of $A$ is $G$-stable by applying the finite-dimensional argument to its intersections with $A_{\le n}$. Thus the same complement construction supplies a stable complement for these $G$-actions, and uniqueness identifies the algebraic $G$-projection with the $K$-average. This comparison uses regular matrix coefficients in the specified models.

**Return to two columns.** The invariant ring for $\mathrm{SU}(2)$ on $M_2(\mathbb C)$ equals that for $\mathrm{SL}_2(\mathbb C)$ by the density lemma. For a polynomial invariant $f$, define $F(s)=f(\operatorname{diag}(s,1))$. If $\det X=s\ne0$, then $X\operatorname{diag}(s^{-1},1)$ has determinant one and $f(X)=F(s)$. Hence $f-F(\Delta)$ vanishes on the open set of invertible matrices and is identically zero. Conversely $\Delta$ is invariant, so the ring is $\mathbb C[\Delta]$. In total degree $2j$ the image is $\mathbb C\Delta^j$, and in odd degree it is zero. In the $U(2)$ action on the same holomorphic polynomial ring, the scalar circle already kills every positive total degree. These are distinct fixed rings for the two actions.

## Notes on the archive and on compactness

**The four fields of the archive interface [Lean, read].** For the square matrix ring, the archive's $\operatorname{ltr}(g)$ is $L_g$, and its $\operatorname{IsInv}$ quantifies over all complex test matrices. Although we used inverse pullbacks to get a representation, $K$ is closed under inversion, so the two conventions yield the same family of linear operators, the same stable spaces and the same fixed polynomials. With $\Gamma=K$, the averaged linear map satisfies each field of $\operatorname{IsReynolds}$.

| Field | Meaning for the compact construction |
| --- | --- |
| `inv` | The output polynomial is invariant at every test matrix. |
| `fix` | The integrand of a fixed polynomial is constant and Haar mass is one. |
| `mul` | Multiplication by an invariant is an intertwiner between degree-bounded spaces. |
| `stable` | Every stable complex linear subspace is preserved, by averaging on its finite-degree intersections. |

The general algebraic body `ExistsReynoldsOfCompletelyReducible.lean` starts with stable complements for an arbitrary set of linear operators. The polynomial body `ExistsLeftTranslationReynoldsOperator.lean` obtains the needed splitting through `leftTranslateMatrixPoly_completelyReducible` under `IsPre` and `SS`, and then fills the four fields. Its multiplication field is also an application of commutation with multiplication by a fixed polynomial. In the actual downstream calls, Hilbert finiteness uses `fix`, `mul` and `inv`, coset separation also uses `stable` on two vanishing ideals, and the closed-image argument uses `fix`, `mul` and `inv` in its fiber calculation. [Declaration and consumer register](../sources/SOURCES.md#ch13-compact-reynolds-sources)

The archival Haar normalization is a separate supply. `UnGrpHaarProbExists.lean` takes the whole compact unitary group as the positive compact set in Mathlib's $\operatorname{haarMeasure}$, and the normalization lemma gives total mass one. Its actual calls supply the two Haar probabilities in `KdMeasImageProd.lean`. The finite-dimensional integral above uses the same analytic operations as the pinned Mathlib interfaces for continuous integrability, translation and commutation with continuous linear maps. The hand theorem has the compactness and continuity hypotheses stated here. The archival arithmetic `AdelicPair` is a ring-and-subring interface. The archival `IsPre` includes determinant one and closure under every field automorphism of $\mathbb C$. The general algebraic and arithmetic arguments retain their original premises and verification status. [Pinned source register](../sources/SOURCES.md#ch13-compact-reynolds-sources)

**Removing compactness [Expository].** Let $J=\{\begin{pmatrix}1&t\\0&1\end{pmatrix}:t\in\mathbb C\}$ act on $\mathbb C^2$ by matrix multiplication. This group is noncompact because its upper-right coordinate is unbounded. The fixed line is $\mathbb C e_1$, which is also the span of orbit differences because $(g_t-I)e_2=t e_1$. Every complementary line is spanned by $e_2+a e_1$, and its difference under $g_1$ is $e_1$. A stable complementary line is therefore impossible. Equivalently, a projection fixing $e_1$ and satisfying $P\rho(g_1)=P$ would send $e_1$ both to itself and to zero.

The same obstruction reaches the polynomial record. In the first column let $x=X_{11}$ and $z=X_{21}$. The stable plane $\operatorname{span}\{x,z\}$ has fixed line $\mathbb C z$, since $L_{g_t}x=x+tz$ and $L_{g_t}z=z$. The fields `inv` and `stable` would force $P(x)=c z$ for some $c$. The subspace $\operatorname{span}\{z,x+z^2\}$ is also stable, since $L_{g_t}(x+z^2)=(x+z^2)+tz$. Its fixed part is $\mathbb C z$, so $P(x+z^2)\in\mathbb C z$. But $P(x+z^2)=cz+z^2$ by linearity and `fix`, a contradiction. This example uses a stable subspace that mixes degrees.

For a classical account of compact-group unitarization and the algebraic invariant-ring projection, see the sources and page references in the book's register. The proofs and computations in this chapter are elementary textbook derivations. [Literature and provenance](../sources/SOURCES.md#ch13-compact-reynolds-sources)
