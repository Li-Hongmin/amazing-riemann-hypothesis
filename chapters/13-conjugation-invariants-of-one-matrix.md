# Conjugation invariants of one matrix

> **Status.** [Expository] marks the classical textbook proofs and calculations. [Paper] marks the printed precedents. [Lean, read] is reserved for the specified definitions and proof bodies in the source notes. [Open] marks the verification outside those readings. [Source register](../sources/SOURCES.md#ch13-one-matrix-invariants-sources)

## Motivation

Changing basis can change every entry of a matrix. Which polynomial expressions in the entries survive every change of basis? The trace and determinant are familiar examples. For a single matrix, the full answer is given by the characteristic coefficients. These coefficients also tell us exactly what information a polynomial invariant loses when two matrices with distinct Jordan types have the same eigenvalues with multiplicity.

The general finite-generation argument in this chapter's Hilbert companion starts with a Reynolds witness for a left translation action and produces a finite homogeneous generating family. Here the action is conjugation. The diagonal subspace lets us identify every generator and prove that the generators satisfy no polynomial relations. The rational canonical and additive Jordan–Chevalley companions will supply the linear algebra for the fibers. [Hilbert finiteness](13-hilbert-finiteness-of-invariants.md) · [Rational canonical form](13-rational-canonical-form.md) · [Additive Jordan–Chevalley](13-additive-jordan-chevalley.md)

## Two worked matrices

**Size two.** For $A=\begin{pmatrix}a&b\\d&e\end{pmatrix}$,
$$
\det(TI-A)=(T-a)(T-e)-bd=T^2-(a+e)T+(ae-bd).
$$
For $A=\begin{pmatrix}1&2\\3&4\end{pmatrix}$ this is $T^2-5T-2$. The diagonal entries of $A^2$ are $7,22$, so $\operatorname{tr}(A^2)=29$. Thus $(5^2-29)/2=-2$ recovers the determinant. In the basis $v,Av$ with $v=(1,0)^{\mathsf T}$, the relation $A^2v=2v+5Av$ gives the matrix $\begin{pmatrix}0&2\\1&5\end{pmatrix}$. Its last column exhibits the signs in the companion section below.

**Size three.** For $B=(b_{ij})$, the determinant expansion gives
$$
\det(TI-B)=T^3-\operatorname{tr}(B)T^2+
 \left(\sum_{i<j}(b_{ii}b_{jj}-b_{ij}b_{ji})\right)T-\det B.
$$
To pick out the coefficient of $T$, choose one diagonal $T$ in the determinant expansion. The complementary two rows and columns contribute their principal $2\times2$ minor of $-B$, whose sign is positive. The $T^2$ choices leave a single entry of $-B$, and the constant term is $\det(-B)$.

Take
$$
B=\begin{pmatrix}1&1&0\\1&2&0\\1&0&3\end{pmatrix}.
$$
The three principal minors of size two are $1,3,6$, and expansion in the last column gives $\det B=3$. The characteristic polynomial is $(T-3)(T^2-3T+1)=T^3-6T^2+10T-3$. The upper left block $H=\begin{pmatrix}1&1\\1&2\end{pmatrix}$ has
$$
H^2=\begin{pmatrix}2&3\\3&5\end{pmatrix},
\qquad H^3=\begin{pmatrix}5&8\\8&13\end{pmatrix}.
$$
Since $B$ is block lower triangular, its first three power traces are $6,\,7+9=16,\,18+27=45$. The Newton numerators are $6^2-16=20$ and $6^3-3\cdot6\cdot16+2\cdot45=18$. Dividing by $2$ and $6$ gives the same coefficients $10$ and $3$ in the alternating-sign convention.

## Definitions

Let $k$ be algebraically closed of characteristic zero and let $n\geq 1$. Write $M=\operatorname{Mat}_n(k)$, $G=\mathrm{GL}_n(k)$, and $k[M]=k[x_{ij}\mid 1\leq i,j\leq n]$. A polynomial $f$ is **invariant** if $f(gAg^{-1})=f(A)$ for all $A\in M$ and $g\in G$. We use the Zariski topology, whose closed sets are common zeros of polynomials in the matrix entries. Since $k$ is infinite, polynomial functions on $M$ determine their polynomials.

Define $c_j$ by the convention
$$
\chi_A(T)=\det(TI-A)=T^n+\sum_{j=1}^n(-1)^j c_j(A)T^{n-j}.
$$
Write $D(x)=\operatorname{diag}(x_1,\ldots,x_n)$, and write $e_j(x)=\sum_{i_1<\cdots<i_j} x_{i_1}\cdots x_{i_j}$ for $1\leq j\leq n$, with $e_0=1$. Semisimple means diagonalizable over $k$ in this chapter. In size zero the matrix space is a point and the invariant ring is $k$.

## Lemmas for restriction

**Lemma 1 (coefficients and symmetry).** The $c_j$ are homogeneous invariant polynomials of degree $j$, with $c_1=\operatorname{tr}$ and $c_n=\det$. On the diagonal, $c_j(D(x))=e_j(x)$, and the restriction of every invariant belongs to $k[x_1,\ldots,x_n]^{S_n}$.

**Proof.** Forming the determinant of $TI-(x_{ij})$ in the polynomial ring introduces one factor from each row. A term contributing to $T^{n-j}$ uses $j$ matrix entries. A choice leaving one entry gives $-\sum_i x_{ii}$, and at $T=0$ the determinant is $(-1)^n\det A$. Since $TI-gAg^{-1}=g(TI-A)g^{-1}$, multiplicativity fixes the characteristic polynomial and each $c_j$. For a diagonal matrix the determinant is $\prod_i(T-x_i)$, giving the elementary symmetric polynomials. A permutation matrix sends each coordinate vector to the permuted coordinate vector, so its conjugation permutes the diagonal entries. Invariance gives the required symmetry at every $x$, hence equality of the corresponding polynomials. $\square$

**Lemma 2 (the precise symmetric-polynomial input).** The map $k[u_1,\ldots,u_n]\to k[x_1,\ldots,x_n]^{S_n}$ sending $u_j$ to $e_j$ is an isomorphism. Every symmetric polynomial has a unique expression in the $e_j$.

**Proof.** Use lexicographic order with $x_1$ first. In a nonzero symmetric polynomial the leading exponent tuple satisfies $a_1\geq\cdots\geq a_n$. Indeed, exchanging any earlier smaller exponent with a later larger one would produce a larger monomial with the same nonzero coefficient. Set $a_{n+1}=0$. The product $\prod_{j=1}^n e_j^{a_j-a_{j+1}}$ has leading monomial $x_1^{a_1}\cdots x_n^{a_n}$ with coefficient $1$, since the leading monomial of $e_j$ is $x_1\cdots x_j$. Subtract a matching scalar multiple of this product. Symmetry is preserved and the leading monomial strictly decreases. The subtracted product has the total degree of the monomial removed, so throughout the reduction all monomials have degree at most the starting total degree. There are finitely many such monomials, giving termination and existence. Conversely the leading exponent tuple of $\prod_j e_j^{b_j}$ is $(\sum_{j\geq i}b_j)_{1\leq i\leq n}$. These tuples are distinct for distinct $(b_j)$ by successive differences. The largest among them in the image of a nonzero polynomial in the $u_j$ survives with its coefficient. This proves injectivity. [Kraft and Procesi, §1.2, pp. 4–5](https://dmi.unibas.ch/fileadmin/user_upload/dmi/Personen/Kraft_Hanspeter/Classical_Invariant_Theory.pdf) $\square$

**Lemma 3 (density of distinct eigenvalues).** Matrices with $n$ distinct eigenvalues form a nonempty Zariski-open dense subset of $M$. Each such matrix is conjugate to a diagonal matrix.

**Proof.** The product $\prod_{i<j}(x_i-x_j)^2$ is symmetric. By Lemma 2 it is $\Delta(e_1,\ldots,e_n)$ for some polynomial $\Delta$. At a matrix $A$, all roots of $\chi_A$ lie in $k$. If they are $\lambda_i$ with multiplicities, expansion of $\prod_i(T-\lambda_i)$ gives $c_j(A)=e_j(\lambda)$. Thus $h(A)=\Delta(c_1(A),\ldots,c_n(A))$ is nonzero exactly when all roots are distinct. On a diagonal matrix with entries $0,1,\ldots,n-1$ the value is nonzero. For $n=1$ the empty product is $1$. If a polynomial $q$ vanishes where $h\ne0$, the product $qh$ vanishes at every matrix, so $qh=0$ as a polynomial. A polynomial over an infinite field vanishing on all tuples is zero, by induction on the number of variables using the one-variable root bound. Since $k[M]$ is a domain and $h\ne0$, $q=0$. This proves density. Eigenvectors for the $n$ distinct eigenvalues are independent: applying $\prod_{i\ne j}(A-\lambda_i I)$ to a linear relation isolates its $j$th term. They therefore give a diagonalizing basis. $\square$

## The invariant ring

**Theorem.** Restriction induces an isomorphism
$$
k[M]^G \ \longrightarrow\ k[x_1,\ldots,x_n]^{S_n},\qquad f\longmapsto f(D(x)).
$$
In particular $k[M]^G=k[c_1,\ldots,c_n]$, a polynomial algebra on $n$ algebraically independent generators.

**Proof.** For an invariant $f$, Lemmas 1 and 2 give a unique $P\in k[u_1,\ldots,u_n]$ with $f(D(x))=P(e_1(x),\ldots,e_n(x))$. The difference $q=f-P(c_1,\ldots,c_n)$ is invariant and vanishes on $D$. It vanishes on each conjugate of a diagonal matrix and hence on the dense open of Lemma 3. Therefore $q=0$ in the whole coordinate ring. Every symmetric polynomial on $D$ lifts by the same substitution into the $c_j$. If $P(c_1,\ldots,c_n)=0$ in $k[M]$, restricting gives $P(e_1,\ldots,e_n)=0$, so Lemma 2 gives $P=0$. This proves the isomorphism and the independence. [Classical precedent, Kraft and Procesi, §2.3, pp. 18–20](https://dmi.unibas.ch/fileadmin/user_upload/dmi/Personen/Kraft_Hanspeter/Classical_Invariant_Theory.pdf#page=21) $\square$

## The coefficient map and its fibers

**Proposition (companion section).** For the coefficient map $\pi:M\to k^n$, $A\mapsto (c_1(A),\ldots,c_n(A))$, there is a polynomial section $s:k^n\to M$.

**Proof.** Given $u=(u_1,\ldots,u_n)$, put $p_u(T)=T^n+\sum_{j=1}^n(-1)^j u_jT^{n-j}$. On the basis $1,T,\ldots,T^{n-1}$ of $k[T]/(p_u)$, multiplication by $T$ has matrix $s(u)$ with ones immediately below the diagonal in the first $n-1$ columns and zeros elsewhere in those columns. The $i$th entry of the last column, for $1\le i\le n$, is $(-1)^{n-i+2}u_{n-i+1}$, by reducing $T^n$ using $p_u(T)=0$. In particular the last entry is $u_1$, and in size three the column is $(u_3,-u_2,u_1)^{\mathsf T}$. This also gives $s(u)=(u_1)$ for $n=1$. A polynomial annihilates multiplication by $T$ exactly when it lies in $(p_u)$, as is seen by applying the endomorphism to $1$. The minimal polynomial is therefore $p_u$. By Cayley–Hamilton it divides the monic characteristic polynomial of the same degree, which is then $p_u$. This proves $\pi\circ s=\mathrm{id}$. [Cyclic quotient model](13-rational-canonical-form.md) · [Classical companion convention, Kraft, §I.4.1, pp. 13–14](https://dmi.unibas.ch/fileadmin/user_upload/dmi/Personen/Kraft_Hanspeter/Algebraic_Transformation_Groups.pdf#page=26) $\square$

In particular $\pi$ gives independent coordinates on the affine quotient, meaning here the affine space whose pullback is exactly $k[M]^G$. The section selects a cyclic representative in each fiber. For instance, for $p_u(T)=T^n$ it selects the single nilpotent block with subdiagonal ones.

**Proposition (closed class in a fiber).** Each fiber of $\pi$ contains one semisimple conjugacy class. This class is closed in $M$ and lies in the Zariski closure of every orbit in that fiber. Every nonsemisimple orbit in the fiber has a strict degeneration to it.

**Proof.** Factor $p_u(T)=\prod_{r=1}^{l}(T-\lambda_r)^{m_r}$ with the $\lambda_r$ distinct. A semisimple representative is a diagonal matrix with $\lambda_r$ repeated $m_r$ times. Every semisimple matrix in the fiber has this list of diagonal entries up to permutation and hence is conjugate to it.

Write $q_u(T)=\prod_{r=1}^{l}(T-\lambda_r)$. The semisimple class is precisely the intersection of $\pi^{-1}(u)$ with $\{B:q_u(B)=0\}$. For the reverse inclusion, a matrix killed by $q_u$ splits into eigenspaces. In fact the interpolation polynomials $\ell_r(T)=\prod_{s\ne r}(T-\lambda_s)/\prod_{s\ne r}(\lambda_r-\lambda_s)$ sum to $1$, and $(B-\lambda_r I)\ell_r(B)=0$. Every vector is a sum of their images, with directness following by applying the same interpolation operators to the eigenspaces. The intersection is closed because both the fiber equations and entries of $q_u(B)$ are polynomial equations.

For any $A$ in the fiber, choose a Jordan basis so that $A=PJP^{-1}$. This is the split case of the standard form. In each block $J_{\lambda,m}=\lambda I_m+N_m$ take the nilpotent part $N_m$ with ones immediately above the diagonal. For $t\ne0$ put $d_m(t)=\operatorname{diag}(t^{m-1},t^{m-2},\ldots,1)$. Its $i$th and $(i+1)$st diagonal entries have ratio $t$, so
$$
d_m(t)J_{\lambda,m}d_m(t)^{-1}=\lambda I_m+tN_m.
$$
The block sum conjugated by $P$ gives a polynomial map $\phi:k\to M$, with $\phi(1)=A$, whose values for $t\ne0$ belong to the original orbit. Its value at $0$ is the semisimple part $A_s$ of the additive Jordan–Chevalley decomposition, by uniqueness of the commuting semisimple and nilpotent pair. Any polynomial vanishing on the orbit pulls back to a one-variable polynomial zero at all $t\ne0$ and hence at $0$. Thus $A_s$ is in the closure. Conjugating the map gives the same assertion for each representative of its class. For a nonsemisimple $A$, $A_s$ belongs to a different class, since diagonalizability is preserved by conjugation. The closure lies inside $\pi^{-1}(u)$, which is closed. [Standard form](13-rational-canonical-form.md) · [Additive decomposition](13-additive-jordan-chevalley.md) · [Kraft, §I.4.2, pp. 14–15](https://dmi.unibas.ch/fileadmin/user_upload/dmi/Personen/Kraft_Hanspeter/Algebraic_Transformation_Groups.pdf#page=27) $\square$

## Newton relations and boundary checks

Let $p_j(A)=\operatorname{tr}(A^j)$ for $j\geq1$, and $c_0=1$. In an upper triangular basis, the diagonal entries of $A^j$ are the $j$th powers of the eigenvalues $\lambda_i$. With a formal variable $z$, put $E(z)=\prod_i(1+\lambda_i z)=\sum_{j=0}^n c_j z^j$. The product rule in $k[[z]]$ gives
$$
E'(z)=E(z)\sum_i\frac{\lambda_i}{1+\lambda_i z}
     =E(z)\sum_{r\geq1}(-1)^{r-1}p_r z^{r-1}.
$$
Each inverse on the right is a geometric series over $k$. Comparing coefficients of $z^{j-1}$ gives, for $1\leq j\leq n$,
$$
j c_j = \sum_{r=1}^j (-1)^{r-1}c_{j-r}p_r.
$$
In degrees one through three these are $c_1=p_1$, $2c_2=c_1p_1-p_2$, and $3c_3=c_2p_1-c_1p_2+p_3$. In characteristic zero they give
$$
c_2=(p_1^2-p_2)/2,\qquad
c_3=(p_1^3-3p_1p_2+2p_3)/6.
$$
One can solve successively for $c_j$ by division by $j$, and for $p_j$ by its unit coefficient $(-1)^{j-1}$. This shows $k[c_1,\ldots,c_n]=k[p_1,\ldots,p_n]$ in characteristic zero. The same change of generators works whenever $1,\ldots,n$ are units in $k$. The determinant and diagonal restriction proof already gives the generators $c_j$ directly. [Newton recurrence, Kraft and Procesi, §2.4, pp. 20–21](https://dmi.unibas.ch/fileadmin/user_upload/dmi/Personen/Kraft_Hanspeter/Classical_Invariant_Theory.pdf#page=23)

**Equal coefficients and different classes.** The matrices $0_2$ and $N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$ both have characteristic polynomial $T^2$. They have ranks $0$ and $1$, and thus lie in different similarity classes. All polynomial invariants agree on them. For $t\ne0$, $\operatorname{diag}(t,1)N\operatorname{diag}(t^{-1},1)=tN$, and $t=0$ gives the closed orbit in their common fiber.

**Characteristic $p$.** Over $k=\overline{\mathbb F_p}$ in size $n=p$, the matrices $0_p$ and $I_p$ have the same power traces in every positive degree, because $p=0$ in $k$. Their characteristic polynomials are $T^p$ and $(T-1)^p=T^p-1$, and $c_p$ takes values $0$ and $1$. Thus $c_p$ cannot be a polynomial in the power traces, even if all positive powers are allowed. The recurrence still holds, with left-hand side $p c_p=0$ at the critical step. Lemmas 1–3 and the restriction proof use no integer division. For an algebraically closed field in characteristic $p$ the same argument chooses any $n$ distinct scalars for the density witness and still gives the coefficient generators.

## Source notes and scope

**From Hilbert finiteness to the ClassFin consumer.** [Lean, read] A2 defines $\mathrm{IsInv}$ by $f(gy)=f(y)$ and $\mathrm{IsReynolds}$ with invariant output, fixedness, invariant-linearity and stability. Given that witness, the Hilbert body extracts finitely many homogeneous left invariants. The local ClassFin chain passes the resulting evaluations into fixed tensor rows under its stated inputs. Its next step uses coset separation and a closed-image theorem to get a stabilizer and closed tensor orbit, then passes that orbit into an adelic argument. These uses concern left translation and tensor actions. The coefficient section and the closed similarity class above are statements about the conjugation action on one matrix. [Hilbert companion](13-hilbert-finiteness-of-invariants.md#how-classfin-uses-the-generators) · [Local calls](../sources/SOURCES.md#ch13-one-matrix-invariants-sources)

**Conjugation and symmetric polynomials at the pin.** [Lean, read] Mathlib supplies the characteristic determinant, invariance under conjugation by units and the diagonal product formula. Its symmetric algebra equivalence sends the variable indexed by $i\in\mathrm{Fin}(n)$ to the elementary polynomial in degree $i+1$. The proof provides both surjectivity and injectivity. The Newton body gives the recurrence before division. A2 uses the conjugation and diagonal formulas after a diagonal conjugator has been supplied in a local group calculation. A separate A2 result recovers a conjugator between invertible matrices when their characteristic polynomials agree and are separable. The companion's density and all-matrix invariant-ring argument are the classical proofs above. [Pinned declarations and actual consumers](../sources/SOURCES.md#ch13-one-matrix-invariants-sources)

**Jordan–Chevalley and Green.** The additive decomposition identifies the limit just constructed with $A_s$. The multiplicative decomposition concerns the invertible case and has its own chapter. Green's finite-group setting retains primary partitions in addition to the characteristic polynomial. Green's §1 gives the primary block data on the invertible locus [Paper, pp. 405–407]. In the archived primary character calculation the matching of kernel dimensions controls the block lengths, as explained in the rational canonical and Green companions. This use of standard form explains why knowing the characteristic coefficients is weaker than knowing a finite-group conjugacy class. [Multiplicative decomposition](13-multiplicative-jordan-chevalley.md) · [Green's primary kernel calculation](13-greens-theorem-and-the-literature-layer.md#13461-counting-invariant-subspaces-and-cyclic-vectors-for-the-gram-matrix) · [Green's original article](https://doi.org/10.1090/S0002-9947-1955-0072878-2)

The result is a P16/P18 background companion for a single matrix. The [source register](../sources/SOURCES.md#ch13-one-matrix-invariants-sources) records the local reading alongside the verification inherited from earlier chapters. [Open] Fresh Lean kernel replay and reachability from Main for the newly cited bodies are outside this source reading. This chapter supplies a classical hand proof. The RH verification status is recorded separately in the [proof map](../notes/proof-map.md).
