# Rational canonical form over an arbitrary field

**[Expository] Classical supplement.** The classification below uses the ordered Smith theorem from Chapter 10. The source notes identify the particular cyclic and primary constructions used in the pinned finite-group proofs. Allow 60–90 minutes for the proof and the two changes of basis. [Smith normal form over a PID](10-smith-normal-form.md) · [Pinned source register](../sources/SOURCES.md#chapter-13-rational-canonical-form-sources)

## Motivation

The character table in Chapter 13 has separate columns for a scalar $aI$ and a shear $aI+E_{12}$, even though each has characteristic polynomial $(X-a)^2$. Subtracting $aI$ gives zero in the first case and a nonzero square-zero map in the second. The elliptic columns ask for a different test. Multiplication by a root of an irreducible quadratic has no eigenvector over the original field, but it has a power basis $(1,z)$ over that field. Both phenomena are recorded by treating the vector space as a module in which $X$ acts by the operator. [The four class types](13-greens-theorem-and-the-literature-layer.md#gl2-class-types)

## Two four-dimensional operators to keep in view

Work over $K=\mathbb F_2$ and put $p=X^2+X+1$. It is irreducible because $p(0)=p(1)=1$. Consider multiplication by $X$ on
$$
U=K[X]/(p)\oplus K[X]/(p),\qquad W=K[X]/(p^2).
$$
Both spaces have dimension four by polynomial division. In the first, $p$ acts by zero. In the second, $p$ sends the class of $1$ to the nonzero class of $p$, and its square acts by zero. The hand calculation below gives the two matrices, shows that both have characteristic polynomial $p^2$, and exhibits a conjugator between two coordinate descriptions of the second operator.

The second space also explains why the exponent in a primary block matters. In the field $K[X]/(p)$ the relation is $X^2=X+1$. In $K[X]/(p^2)$ it is $X^2=X+1+p$, where $p$ survives as a square-zero element.

## Definitions and conventions

Let $K$ be any field, $R=K[X]$, $V$ a finite-dimensional $K$-space and $T:V\to V$ linear. Write $V_T$ for $V$ with the action $h\cdot v=h(T)v$. Polynomial evaluation at $T$ is a $K$-algebra homomorphism to $\operatorname{End}_K(V)$, since coefficients act by scalars and commute with $T$. This gives the module axioms. In particular, the action of $X$ is $T$, and the underlying $K$-space stays the same.

In an ordered basis $(v_1,\dots,v_n)$, write $A=(a_{ij})$ with $Tv_j=\sum_i a_{ij}v_i$. Matrices act on columns. The characteristic matrix is $B_A=XI_n-A$ over $R$. Its determinant $\chi_T$ is monic of degree $n$ by the determinant expansion, since the product of the $n$ terms $X$ occurs just once. The minimal polynomial $\mu_T$ is the monic generator of the ideal $\{h\in R:h(T)=0\}$. The proof below shows this ideal is nonzero.

For a monic $f=X^d+a_{d-1}X^{d-1}+\cdots+a_0$ of positive degree, let $C(f)$ denote the matrix with $1$ on the subdiagonal, last column $(-a_0,\dots,-a_{d-1})^{\mathsf T}$, and zeros elsewhere. For $d=1$ this is the single entry $-a_0$. The invariant factors will be the ordered nonunit monic entries of a Smith diagonal for $B_A$.

## The characteristic matrix presents the polynomial module

**Lemma 1.** There is an exact sequence of $R$-modules
$$
0\longrightarrow R^n\xrightarrow{\,XI_n-A\,} R^n
\xrightarrow{\,\epsilon\,}V_T\longrightarrow 0,\qquad
\epsilon((h_j)_j)=\sum_j h_j(T)v_j.
$$

**Proof.** Write $e_j$ for the standard columns of $R^n$ and regard $K^n$ as the constant columns. The map $\epsilon$ is $R$-linear and surjective because its values on the $e_j$ are the original basis. Its value on column $j$ of $B_A$ is $Tv_j-\sum_i a_{ij}v_i=0$. Hence $\epsilon$ descends to a map $\bar\epsilon:Q=R^n/\operatorname{im}B_A\to V_T$.

For the reverse direction send $v=\sum_j c_jv_j$ to the class of the constant column $c=(c_j)_j$. Call this map $\eta$. It is $K$-linear and the relation $[Xc]=[Ac]$ in $Q$ gives $X\eta(v)=\eta(Tv)$. Commutation with $X$ and $K$ gives $R$-linearity. Then $\bar\epsilon\eta=\operatorname{id}_{V_T}$. In the other direction, $\eta\bar\epsilon$ fixes each $[e_j]$, hence fixes all of $Q$ by $R$-linearity. Thus $\ker\epsilon=\operatorname{im}B_A$. Concretely a polynomial column $\sum_{k=0}^m X^k c_k$ has the same class as the constant column $\sum_{k=0}^m A^kc_k$.

Finally, $B_A$ is injective. Its adjugate sends $B_A h$ to $\det(B_A)h$, and a nonzero polynomial cannot kill a nonzero coordinate in $R$. The same identity shows that $\det(B_A)$ kills $Q$, so $V_T$ is finitely generated and torsion. This produces an annihilating polynomial directly from the presentation. $\square$

## From Smith to one basis of the vector space

**Theorem 2 (Frobenius or rational canonical form).** There are unique monic polynomials of positive degree $f_1\mid\cdots\mid f_r$ such that in some $K$-basis the matrix of $T$ is
$$
\operatorname{diag}\bigl(C(f_1),\dots,C(f_r)\bigr).
$$
Two operators of the same finite dimension over $K$ are similar over $K$ exactly when these lists agree. For $r>0$,
$$
\chi_T=\prod_{i=1}^r f_i,\qquad \mu_T=f_r.
$$
In dimension zero the list, matrix of blocks and basis are empty, and $\chi_T=\mu_T=1$.

**Proof.** The polynomial ring over a field is Euclidean by division with remainder, hence a PID. Apply the ordered existence and uniqueness theorem of Chapter 10 to $B_A$. Write $L B_A H=D$ with $L,H$ invertible over $R$. The determinant is nonzero, so the $n$ diagonal entries are nonzero. Normalize each by its leading coefficient and absorb the unit into the changes of basis. The unit entries are then $1$ and precede the positive-degree entries $f_i$.

The map $[u]\mapsto[Lu]$ from $\operatorname{coker}B_A$ to $\operatorname{coker}D$ has inverse $[w]\mapsto[L^{-1}w]$, since $H$ is surjective and $L(\operatorname{im}B_A)=\operatorname{im}D$. Coordinate reduction now gives
$$
V_T\simeq \bigoplus_{i=1}^r R/(f_i).
$$
The coordinates with diagonal $1$ contribute zero. For $d_i=\deg f_i$, division by $f_i$ makes $1,X,\dots,X^{d_i-1}$ a basis of residue classes: every class has a unique remainder of degree less than $d_i$. If $z_i$ is the inverse image in $V$ of the class of $1$ in summand $i$, the single ordered $K$-basis obtained by concatenation is
$$
(z_1,Tz_1,\dots,T^{d_1-1}z_1,\ \dots,\ z_r,Tz_r,\dots,T^{d_r-1}z_r).
$$
For example $z_i$ can be found by applying $\epsilon$ to the column of $L^{-1}$ corresponding to the $f_i$ coordinate. Multiplication by $X$ shifts each basis list and its last value is reduced using $f_i(X)=0$. The resulting matrix in this same basis for the source and target is the claimed block diagonal. If $S$ is the matrix of these basis columns in the starting coordinates, then $AS=S\operatorname{diag}(C(f_i))$. The two polynomial changes in the Smith calculation supply the module coordinates. The intertwiner $S$ comes from the resulting power bases over $K$.

If $A'=PAP^{-1}$ for $P\in\mathrm{GL}_n(K)$, then $XI_n-A'=P B_A P^{-1}$, so Smith uniqueness gives the same monic list. Conversely the same list gives the same block diagonal in the two bases, and the isomorphism matching the corresponding basis vectors intertwines the operators. To see uniqueness among all ordered companion descriptions, take a block $C(g)$ of size $d$. The minor of $XI_d-C(g)$ on rows $2,\dots,d$ and columns $1,\dots,d-1$ is upper triangular with diagonal $-1$. For $d=1$, use the empty minor of determinant $1$. Its characteristic polynomial is $g$, by expanding along the last column. Deleting row $i$ and the last column leaves triangular pieces with determinant $X^{i-1}(-1)^{d-i}$. The cofactor sign cancels the latter sign, and the entries in that column are the coefficients $a_{i-1}$ with $X$ added at row $d$. By the Smith product formula for minors, the first $d-1$ monic entries are $1$ and the last is $g$. Applying this block by block and moving the unit entries to the front yields an ordered Smith diagonal for any proposed ordered companion description. Its positive-degree list must therefore be the one already obtained.

Taking determinants of $L B_A H=D$ shows $\chi_T$ is a unit times $\prod_i f_i$. Both are monic, so that unit is $1$. A polynomial kills $R/(f_i)$ exactly when it kills $[1]$, which occurs exactly when it is a multiple of $f_i$. For a nonempty divisibility chain the intersection of these annihilator ideals is $(f_r)$. On the zero space every polynomial acts by zero, so its annihilator is $(1)$ and the empty determinant and product are both $1$. This also shows $\sum_i\deg f_i=n$. $\square$

**Remark.** A $K$-linear map $P:V\to V'$ is a polynomial-module map $V_T\to V'_{T'}$ exactly when $PT=T'P$. One implication follows by taking the scalar $X$. For the other, induct on powers of $T$ and then take $K$-linear combinations. An invertible intertwiner is therefore an isomorphism in the category of $K[X]$-modules. In particular, an arbitrary cyclic-quotient decomposition with an ordered divisibility chain gives the unique list by using its power bases in Theorem 2.

## Elementary divisors and Jordan blocks

The [additive Jordan–Chevalley companion](13-additive-jordan-chevalley.md) uses the same irreducible powers to construct the two additive parts as polynomials over the ground field.

**Lemma 3.** For each monic irreducible $p$ dividing $\chi_T$, write $e_{i,p}=v_p(f_i)$, allowing zero. The elementary divisors of $T$ are the multiset of $p^{e_{i,p}}$ with $e_{i,p}>0$. They determine the same classification as the invariant factors.

**Proof.** Factor each $f_i$. For $e_{i,p}>0$, the polynomials $m_p=f_i/p^{e_{i,p}}$ and $p^{e_{i,p}}$ are coprime, so choose $u_p$ with $u_pm_p\equiv1\bmod p^{e_{i,p}}$. Sending a class modulo $f_i$ to its classes modulo all the $p^{e_{i,p}}$ has inverse sending $(h_p)_p$ to $\sum_p h_pu_pm_p\bmod f_i$. Changing a representative $h_p$ changes this sum by a multiple of $f_i$. Reduction gives back every entry, and divisibility by all the coprime powers implies divisibility by their product. This proves the direct sum decomposition into modules $R/(p^{e_{i,p}})$.

For the inverse rule, sort the positive exponents for each $p$ in increasing order. Pad each list on the left with zeros to the maximum of the list lengths, and multiply the powers down each column. Divisibility makes the original exponent rows nondecreasing. If $r>0$, some irreducible divides $f_1$, so its row has length $r$ even before padding. This proves the rule, including the empty input which returns the empty list. In particular the exponent of $p$ in $\chi_T$ is the sum of its block exponents, and its exponent in $\mu_T$ is their maximum. $\square$

**Passage to a splitting field.** Over an extension $E/K$ the invariant-factor block matrices retain their entries via $K\hookrightarrow E$. The images of the $f_i$ stay monic and ordered by divisibility, so they are also the invariant factors over $E$. Suppose $E$ splits $\chi_T$. For an irreducible $p$ over $K$, write $p=\prod_\lambda(X-\lambda)^{m_\lambda}$ in $E[X]$, using its distinct roots as indices. Each original block for $p^e$ gives one block for $(X-\lambda)^{em_\lambda}$ at each root. Indeed the power basis realizes the extended block as $E[X]/(p^e)$, and the preceding residue maps split it. For any length $s$, the ordered basis $((X-\lambda)^{s-1},\dots,X-\lambda,1)$ of $E[X]/((X-\lambda)^s)$ gives matrix $\lambda I+N_s$, with $1$ on the superdiagonal of $N_s$. This is the chain order of Chapter 7. For separable $p$ all lengths above are $e$. The root multiplicity $m_\lambda$ matters over imperfect fields. For example, over $K=\mathbb F_2(t)$ the polynomial $X^2-t$ is irreducible because the $t$-adic order of $t$ is odd and the order of every square is even. Over $E=K(\sqrt t)$ it is $(X-\sqrt t)^2$, so its degree-two companion gives one length-two Jordan block even though its elementary divisor over $K$ has exponent one. Conversely, given the Jordan blocks over a splitting extension of a specified $K$-operator, group eigenvalues by their minimal polynomials over $K$. For each $p$ read the block lengths at one root of $p$ and divide by $m_\lambda$. They recover the original exponents, and the same divided multiset occurs at every root of $p$. The Jordan construction and complex matrix dynamics have their own proofs in Chapter 7. [Jordan chains and block lengths](07-jordan-chains-and-matrix-exponentials.md#reading-the-block-sizes-from-kernel-dimensions)

## Hand calculation over $\mathbb F_2$

Return to the spaces $U,W$ above. In $U$, the ordered basis $((1,0),(X,0),(0,1),(0,X))$ gives the matrix $A$. In $W$ put $x=[X]$. In the basis $(1,x,x^2,x^3)$ multiplication by $x$ gives $B$. Since $p^2=X^4+X^2+1$, the last column of $B$ records $x^4=1+x^2$.
$$
A=\begin{pmatrix}0&1&0&0\\1&1&0&0\\0&0&0&1\\0&0&1&1\end{pmatrix},
\qquad
B=\begin{pmatrix}0&0&0&1\\1&0&0&0\\0&1&0&1\\0&0&1&0\end{pmatrix}.
$$
Here are all the monic Smith entries, including the unit entries, and the corresponding nonunit lists.

| Matrix | Smith diagonal of the characteristic matrix | Invariant factors | $\chi$ | $\mu$ |
| --- | --- | --- | --- | --- |
| $A$ | $(1,1,p,p)$ | $(p,p)$ | $p^2$ | $p$ |
| $B$ | $(1,1,1,p^2)$ | $(p^2)$ | $p^2$ | $p^2$ |

For a direct check on the diagonals, $XI_2-C(p)$ has a unit entry and determinant $p$, so its monic Smith diagonal is $(1,p)$. The two copies may be reduced independently and their unit entries moved to the front. The characteristic matrix of $B$ has determinant $X^4+X^2+1$ by last-column expansion and its lower-left $3$-minor has determinant $1$ in $\mathbb F_2$. The first three Smith entries are therefore $1$. Both matrices have determinant $1$ by evaluating their characteristic polynomial at zero. Their distinct annihilators give distinct conjugacy classes. Equivalently, $p(A)=0$ while $p(B)$ has image spanned by the classes of $p$ and $Xp$, so its rank is two.

**An explicit intertwiner.** On $W$, put $u=p(x)=1+x+x^2$. In the ordered basis $(1,x,u,xu)$ multiplication by $x$ has matrix $D$. The four images in that order are $x$, $1+x+u$, $xu$, and $u+xu$, the last equality using $u^2=0$. The coordinate map from this basis to the earlier power basis is $S$.
$$
D=\begin{pmatrix}0&1&0&0\\1&1&0&0\\0&1&0&1\\0&0&1&1\end{pmatrix},
\qquad
S=\begin{pmatrix}1&0&1&0\\0&1&1&1\\0&0&1&1\\0&0&0&1\end{pmatrix}.
$$
The columns of $S$ are the representatives $1$, $x$, $1+x+x^2$, and $x+x^2+x^3$. The diagonal entries show $\det S=1$. The displayed images express the same map on both sides of $BS=SD$, hence $D=S^{-1}BS$. Thus the case with two ordinary quadratic blocks has actual bases in the two field summands, and the single square block has both an ordinary power basis and a basis adapted to its nonzero square-zero ideal.

## What the finite general linear group remembers

The conjugacy classes of $\mathrm{GL}_n(\mathbb F_q)$ are labeled by a partition of the primary exponents for each monic irreducible $p\ne X$, with $\sum_p\deg(p)\sum_{e\text{ at }p}e=n$. Here a partition is the unordered list of positive exponents, usually written in decreasing order. The constant term test $\chi_T(0)=(-1)^n\det T$ excludes $X$, and every such label is realized by the sum of the indicated prime-power companion blocks. The centralizer is the automorphism group of $V_T$ as an $\mathbb F_q[X]$-module, since a linear isomorphism commutes with $T$ exactly when it commutes with the polynomial action. The degree-two field block has centralizer $(\mathbb F_q[X]/(p))^\times$, acting by multiplication because an endomorphism of a cyclic quotient is determined by the image of $1$. This recovers the nonsplit torus centralizer in the class table.

In dimension two the labels are $(X-a,X-a)$ as invariant factors for a scalar, $((X-a)^2)$ for a shear, $((X-a)(X-b))$ for two distinct eigenvalues, and $(p)$ for an irreducible quadratic. This gives the three labels over $\mathbb F_2$. Over $\mathbb F_3$ it gives two scalar labels, two shear labels, one split label and three elliptic labels. The existing tables use these classes separately when evaluating characters. In the four-dimensional example the polynomial $p^2$ records the same total exponent in both cases, while the partitions $(1,1)$ and $(2)$ give distinct classes. Even the pair $(\chi,\mu)$ can lose information. For the linear polynomial $X-1$ alone, partitions $(3,3)$ and $(3,2,1)$ both give $\chi=(X-1)^6$ and $\mu=(X-1)^3$ with different invariant-factor lists. [Class table and character values](13-greens-theorem-and-the-literature-layer.md#gl2-class-types)

## Reading the fixed sources

**[Lean, read] Polynomial action and a single cyclic block.** Mathlib constructs the action in `Module.AEval` by restriction along algebra evaluation. Its endomorphism specialization `Module.AEval'` computes the action of $X$ in both directions. Mathlib's `AdjoinRoot.powerBasis'` uses monic division and gives `charpoly_leftMulMatrix` the basis it needs. In A2, `CyclicMass.card_pairs` uses exactly this power basis and the reverse evaluation map $[h]\mapsto h(g)v$. Its count becomes the order of the general linear group in `mass_card_cyclic`, and the call in `mu_rec` cancels that order in each term of the recurrence. The archived Krylov companion proof independently computes the same columns when the Krylov matrix is invertible. In the finite elliptic test, `NameLaws` uses the left multiplication matrix of a field unit to evaluate the two proposed names on a common matrix. [Pinned declarations and consumers](../sources/SOURCES.md#chapter-13-rational-canonical-form-sources)

**[Lean, read] Primary conjugacy in the character calculation.** A2's `primary_structure` starts with an annihilating power of a single irreducible, applies Mathlib's prime-power PID decomposition, and discards trivial summands. It computes the dimensions of the kernels on the resulting cyclic factors. The hypothesized equality of all these dimensions lets `primary_conj_of_finrank_ker_eq` match the lengths and recover a conjugator. In `primitive_eq_zero_of_primary` this call transfers a class-function value across a nilradical translate that preserves the first kernel and, by a separate comparison, its higher kernels. [The Gram-matrix consumer](13-greens-theorem-and-the-literature-layer.md#13461-counting-invariant-subspaces-and-cyclic-vectors-for-the-gram-matrix) · [Pinned source register](../sources/SOURCES.md#chapter-13-rational-canonical-form-sources)

**[Lean, read] An arbitrary-field cyclic decomposition in A2.** The matrix similarity proof uses the polynomial action and Mathlib's torsion decomposition to obtain cyclic prime-power quotients. Applying the characteristic polynomial to the class of $1$ in a quotient shows that its modulus divides the characteristic polynomial. The archived proof uses the normalized cyclic quotients to index a countable covering of a fixed characteristic-polynomial fiber by conjugacy classes. The [pinned source register](../sources/SOURCES.md#chapter-13-rational-canonical-form-sources) records the exact Gelfand–Kazhdan call.

**[Expository] Scope of the supplement.** The full ordered Frobenius classification through the characteristic-matrix cokernel and a single $K$-basis was not located in the pinned declaration search. The proofs above assemble it classically from the already published Smith theorem. Green supplies the finite-group class labels in the literature. The characteristic-matrix presentation, the ordered-block calculation and the explicit examples above are this book's exposition. [Literature and reading levels](../sources/SOURCES.md#chapter-13-rational-canonical-form-sources)
