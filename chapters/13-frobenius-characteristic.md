# Frobenius characteristic and symmetric functions

**Chapter 13 companion for P16 and P18.** A permutation of tensor slots sees the lengths of its cycles. A diagonal change of coordinates sees the weights of its tensor factors. Taking the trace of the two operators together puts both descriptions into one polynomial. This yields a dictionary between complex symmetric-group characters and symmetric functions. On the group side, multiplication joins two sets of slots by induction. On the polynomial side, it is ordinary multiplication.

For example, take a transposition on three slots and a diagonal operator with eigenvalues $x_1,ldots,x_N$. A word contributes to the trace precisely when its first two letters agree. The third letter is free. Its total contribution, summed over words, is
$$
(x_1^2+cdots+x_N^2)(x_1+cdots+x_N).
$$
The two factors record the two cycles. The calculation works with repeated eigenvalues and even with zero eigenvalues, since it takes place in a polynomial ring.

The proofs below are classical textbook arguments [Expository]. We use the Specht classification, finite-group character orthogonality, and the same Schur–Weyl decomposition as in the preceding companion. The [source map](../sources/frobenius-characteristic-source-map.md) gives the published inputs and the precise scope of the archive reading. [Schur–Weyl duality](13-schur-weyl-duality.md)

## 1. Cycles, centralizers, and the scalar products

**Definitions.** A partition $\lambda$ of $d$, written $\lambda\vdash d$, is a decreasing list of positive integers with sum $d$. The empty list partitions zero. Write $m_i(\lambda)$ for the number of parts of size $i$, $\ell(\lambda)$ for the number of parts, and
$$
z_\lambda=\prod_{i\ge1}i^{m_i(\lambda)}m_i(\lambda)!.
$$
The disjoint cycles of $\sigma\in S_d$ give its cycle type. Relabelling the letters conjugates a cycle to the corresponding relabelled cycle. Thus types classify conjugacy classes, including the single type of $S_0$.

**Lemma 1 (centralizers and class sizes).** If $\sigma$ has type $\lambda$, its centralizer has order $z_\lambda$ and its conjugacy class has size $d!/z_\lambda$.

**Proof.** A commuting permutation sends each orbit of $\sigma$ to an orbit of the same length. For each $i$ one can permute the $m_i$ orbits of length $i$ in $m_i!$ ways. Choose one starting point on each source orbit. Each image starting point can be placed in any of the $i$ positions on the target orbit, after which commutation fixes every remaining image. These choices are independent and produce a bijection of the letters. The conjugation map to the class has fibers of size $z_\lambda$, proving the second claim. The empty products give $z_{\varnothing}=1$. $\square$

**Definition of the stable ring.** For $K=\mathbb Q$ or $\mathbb C$, let $\Lambda_K^d$ be the space of compatible homogeneous symmetric polynomials of degree $d$ in $N$ variables for all $N\ge0$. The transition from $N+1$ to $N$ sets the last variable to zero. Let $\Lambda_K=\bigoplus_{d\ge0}\Lambda_K^d$, with multiplication given by coordinatewise polynomial multiplication. Each element has finite degree support. Write $\operatorname{ev}_N$ for specialization to $N$ variables. Use $p_i(x)=\sum_j x_j^i$ for $i\ge1$ and $p_\lambda=\prod_j p_{\lambda_j}$.

**Lemma 2 (a stable basis).** In degree $d$ the families $p_\lambda$ with $\lambda\vdash d$ form a basis. Over both fields $\operatorname{ev}_N$ is an isomorphism onto the symmetric homogeneous polynomials of degree $d$ whenever $N\ge d$.

**Proof.** A monomial orbit under variable permutations is specified by its positive exponents in decreasing order. The sum of its distinct monomials gives $m_\lambda$ at rank $N$ if $\ell(\lambda)\le N$, and zero otherwise. Specialization preserves each surviving orbit sum. For $N\ge d$ every orbit label is present, so its coefficient stabilizes and gives the same finite list at all ranks. In the expansion of $p_\lambda$, assigning different variables to all its parts gives $\prod_i m_i(\lambda)!$ times $m_\lambda$. If two parts go to the same variable their exponents add, reducing the number of parts. In order of increasing length the change to orbit sums is triangular with nonzero diagonal. $\square$

**Definitions of the pairings.** Let $C_d$ be the complex vector space of complex-valued class functions on $S_d$, and let $C_{d,\mathbb Q}$ be its rational-valued subspace. Write $f(\lambda)$ for the value on type $\lambda$. With the first argument linear, the normalized group scalar product is
$$
\langle f,g\rangle_d=\frac1{d!}\sum_{\sigma\in S_d}f(\sigma)\overline{g(\sigma)}
=\sum_{\lambda\vdash d}\frac{f(\lambda)\overline{g(\lambda)}}{z_\lambda}.
$$
The Hall scalar product is specified by $\langle p_\lambda,p_\mu\rangle_{\mathrm H}=\delta_{\lambda\mu}z_\lambda$. It is rational bilinear on $\Lambda_{\mathbb Q}$ and extended Hermitian to $\Lambda_{\mathbb C}$. Different degrees are orthogonal. In these group pairings, inversion of the argument agrees with complex conjugation for characters, since finite-group eigenvalues are roots of unity. Every permutation is conjugate to its inverse, so these characters are real. Arbitrary class functions still require complex conjugation in the Hermitian pairing.

**Theorem 3 (linear Frobenius characteristic).** Define
$$
\operatorname{ch}(f)=\sum_{\lambda\vdash d}\frac{f(\lambda)}{z_\lambda}p_\lambda.
$$
On the rational-valued subspace this is a $\mathbb Q$-linear isometry onto $\Lambda_{\mathbb Q}^d$. On all of $C_d$ it is a $\mathbb C$-linear isometry onto $\mathbb C\otimes_{\mathbb Q}\Lambda_{\mathbb Q}^d$.

**Proof.** The indicator of a single conjugacy class of type $\lambda$ maps to $p_\lambda/z_\lambda$. These scaled basis vectors give invertibility over the indicated field. The Hall pairings of the images are $\delta_{\lambda\mu}/z_\lambda$, equal to the pairings of the class indicators by Lemma 1. In degree zero the map sends the constant $1$ on $S_0$ to $1$. $\square$

## 2. Induction becomes multiplication

Embed $H=S_a\times S_b$ in $G=S_{a+b}$ by preserving an ordered split of the letters into sets of sizes $a$ and $b$. For $f\in C_a$ and $g\in C_b$ put $(f\boxtimes g)(u,v)=f(u)g(v)$. For an arbitrary class function $F$ on $H$ define
$$
(\operatorname{Ind}_H^G F)(\sigma)=\frac1{|H|}
  \sum_{\substack{x\in G\\ x^{-1}\sigma x\in H}}F(x^{-1}\sigma x).
$$
When $F$ is a character this is the character of the induced module. Indeed, the usual space $\mathbb C[G]\otimes_{\mathbb C[H]}W$ is a sum of copies of $W$ indexed by the left cosets $xH$. A fixed coset contributes the trace of $x^{-1}\sigma x$ on $W$ and a moved coset contributes zero. Each fixed coset occurs $|H|$ times in the displayed sum. This also explains the formula for any complex class function by linear extension from the irreducible characters of $H$.

**Lemma 4 (conjugation count).** Let $\alpha\sqcup\beta$ denote union of the multisets of parts. For $\sigma$ of type $\lambda$,
$$
\frac{\operatorname{Ind}_H^G(f\boxtimes g)(\lambda)}{z_\lambda}
=\sum_{\substack{\alpha\vdash a,\,\beta\vdash b\\\alpha\sqcup\beta=\lambda}}
   \frac{f(\alpha)g(\beta)}{z_\alpha z_\beta}.
$$

**Proof.** For each target $h\in H$ conjugate to $\sigma$, one solution $x_0$ of $x_0^{-1}\sigma x_0=h$ gives all solutions as $C_G(\sigma)x_0$. The size is $z_\lambda$. Targets in $H$ of the indicated two types number $(a!/z_\alpha)(b!/z_\beta)$, all with the same function value. Divide by $a!b!$ and by $z_\lambda$. Equivalently, a fixed coset selects an invariant $a$-subset, a union of whole cycles. For fixed $\alpha,\beta$ the number of choices is $\prod_i\binom{m_i(\lambda)}{m_i(\alpha)}=z_\lambda/(z_\alpha z_\beta)$. This includes empty blocks. $\square$

**Theorem 5 (induction ring).** With $f\cdot g=\operatorname{Ind}_{S_a\times S_b}^{S_{a+b}}(f\boxtimes g)$ on homogeneous elements, Frobenius characteristic identifies the graded rational induction ring $\bigoplus_{d\ge0}C_{d,\mathbb Q}$ with $\Lambda_{\mathbb Q}$. Its complexification identifies $\bigoplus_{d\ge0}C_d$ with $\Lambda_{\mathbb C}$ as a graded ring and isometry.

**Proof.** Lemma 4 gives exactly the coefficient of $p_\lambda$ obtained by multiplying the two characteristic images and using $p_\alpha p_\beta=p_{\alpha\sqcup\beta}$. The rational values are preserved. Associativity, commutativity, and the degree-zero unit follow from the linear bijection and the corresponding properties of polynomial multiplication. The product within one group given by tensoring two representations corresponds to pointwise product of their characters. Here the external tensor product is followed by induction, and degrees add. $\square$

## 3. The Schur image on the same tensor power

For $N\ge1$ and $\ell(\nu)\le N$, let
$$
s_\nu(x_1,\ldots,x_N)=\frac{\det(x_i^{\nu_j+N-j})_{1\le i,j\le N}}
 {\det(x_i^{N-j})_{1\le i,j\le N}},
\qquad
\Delta(x)=\prod_{i<j}(x_i-x_j).
$$
Pad $\nu$ by zeros. The numerator is alternating, so every factor $x_i-x_j$ divides it. Distinct factors are nonassociate irreducibles, so their product, the denominator, divides it and the quotient is symmetric and homogeneous of degree $|\nu|$. Set $s_\nu(x_1,\ldots,x_N)=0$ for $\ell(\nu)>N$. For $N=0$ the empty shape gives $1$ and every positive degree gives zero. At $x_N=0$, if $\nu_N=0$, expand the determinants on the last row and cancel the common factor $\prod_{i<N}x_i$ to get rank $N-1$. If $\nu_N>0$, the numerator vanishes and the specialized denominator is a nonzero polynomial, so the specialization is zero. Thus these polynomials define $s_\nu\in\Lambda_{\mathbb Q}^{|\nu|}$.

**Lemma 6 (cycle trace).** Let $V=\mathbb C^N$, let $D=\mathrm{diag}(x_1,\ldots,x_N)$, and let $P(\sigma)$ be the same left slot action as in the Schur–Weyl companion, with output in slot $j$ coming from slot $\sigma^{-1}(j)$. For $\sigma$ of type $\lambda$,
$$
\operatorname{Tr}\bigl(D^{\otimes d}P(\sigma)\bigr)=p_\lambda(x_1,\ldots,x_N).
$$

**Proof.** The word basis diagonal entries vanish unless the word is fixed by $\sigma$. A fixed word assigns one common basis label to each cycle. A cycle of length $i$ with label $j$ contributes $x_j^i$. Choices of labels on the different cycles are independent. The product of their sums is the displayed trace. Degree zero uses the empty word. When $N=0$ the positive-degree tensor space is zero. $\square$

**Theorem 7 (Schur image and exact truncation).** If $\chi^\nu$ denotes the irreducible character of the Specht module $S^\nu$, then $\operatorname{ch}(\chi^\nu)=s_\nu$. For every $d$ and every $N\ge0$, the specialization of the degree-$d$ characteristic has kernel
$$
\ker(\operatorname{ev}_N\operatorname{ch}|_{C_d})
  =\operatorname{span}_{\mathbb C}\{\chi^\nu:\nu\vdash d,\ \ell(\nu)>N\}.
$$
The rational-valued version has the same formula with the rational span.

**Proof.** Use the Schur–Weyl evaluation isomorphism on $V^{\otimes d}$, whose pairs are $S^\nu\otimes L_\nu(V)$ with
$L_\nu(V)=\operatorname{Hom}_{S_d}(S^\nu,V^{\otimes d})$ and $\ell(\nu)\le N$. Here $P(\sigma)$ acts on the first factor and $D^{\otimes d}$ acts on the multiplicity space. The latter action is well defined for any diagonal $D$ by commutation. We identify its diagonal character using the classical Weyl character formula for $U(N)$ [Paper]. This use of the compact formula also makes the matching of the two partition labels explicit. [Meckes, Theorem 1.15 and the complete list on p. 37](https://case.edu/artsci/math/mwmeckes/elizabeth/Haar_book.pdf#page=37)

The Schur–Weyl decomposition makes $L_\nu(V)$ irreducible under $GL(V)$. Its restriction to $U(N)$ remains irreducible. A $U(N)$-stable subspace is preserved by all diagonal matrices: the matrix coefficients from that subspace to the quotient are polynomial in the diagonal entries and vanish on the unit torus. A polynomial vanishing there vanishes identically, by applying the one-variable statement successively. Unitary diagonalization of positive Hermitian factors and polar decomposition then give stability under every invertible matrix.

By the same Young projector in the Schur–Weyl companion, $L_\nu(V)$ is the image of column alternation followed by row symmetrization. In any word surviving column alternation, the labels in a column are distinct. For any set of $k$ labels, their total number of occurrences is at most $\sum_j\min(k,\nu'_j)=\sum_{i\le k}\nu_i$, where $\nu'_j$ is the height of column $j$. Row symmetrization preserves all these counts. Thus for every diagonal weight $\alpha$ in the image, $\sum_{i\le k}\alpha_i\le\sum_{i\le k}\nu_i$ for each $k$, so $\alpha$ is at most $\nu$ in lexicographic order. The word with label $i$ throughout row $i$ survives with weight $\nu$. Indeed, its own coefficient after applying the Young operator is the order of the row group. For a nonidentity column permutation, at least one row acquires a foreign label, and subsequent row permutations cannot restore the original word.

The Weyl formula lists every irreducible character as a Laurent alternant quotient with decreasing integer label $\tau_1\ge\cdots\ge\tau_N$ (equivalently a determinant power times an ordinary Schur polynomial). Its largest lexicographic exponent vector is $\tau$, since the numerator has largest exponent $\tau+(N-1,\ldots,0)$ and the denominator has largest exponent $(N-1,\ldots,0)$. Equality on the torus determines Laurent polynomial coefficients, so comparing largest weights gives $\tau=\nu$. This identifies the multiplicity-space trace as $s_\nu(x)$, also at noninvertible $D$ by polynomial equality.

Taking traces on the decomposition in Lemma 6 gives
$$
p_\lambda(x_1,\ldots,x_N)
 = \sum_{\nu\vdash d}\chi^\nu(\lambda)s_\nu(x_1,\ldots,x_N).
$$
For a fixed $\eta\vdash d$, multiply by $\chi^\eta(\lambda)/z_\lambda$ and sum over $\lambda\vdash d$. Realness and character orthogonality give precisely $s_\eta(x_1,\ldots,x_N)$. This holds for every $N\ge1$, with the trivial degree at $N=0$ and zero specialization in positive degree. In particular, for each $d$ it holds at every $N\ge d$, the rank where all degree-$d$ coefficients are determined by Lemma 2. This proves the stable identity and, because its target is rational, also proves that each $\chi^\eta(\lambda)$ is rational.

At rank $N\ge1$, the surviving Schur polynomials are linearly independent. Multiply a relation by $\Delta(x)$ and take the coefficient of the strictly decreasing exponent vector $\nu+(N-1,N-2,\ldots,0)$. It occurs only in the alternant for $\nu$ and there with coefficient $1$. This proves the kernel formula over both fields, using the Specht basis, and rank zero follows from degree. $\square$

**Remark (a concrete lost character).** For any fixed $N$, $\chi^{(1^{N+1})}$ is the nonzero sign character in degree $N+1$. Its image $s_{(1^{N+1})}$ is the elementary symmetric function $e_{N+1}$, which vanishes in $N$ variables because a squarefree monomial of degree $N+1$ needs $N+1$ letters. Thus no one finite rank tests injectivity on the whole stable ring. In particular $\chi^{(111)}$ already gives a kernel vector at rank two. The Schur basis is orthonormal for the Hall pairing by Theorems 3 and 7.

## 4. Cauchy's identity and the complete and elementary bases

**Theorem 8 (formal Cauchy identity).** In finite alphabets $x=(x_1,\ldots,x_N)$ and $y=(y_1,\ldots,y_M)$,
$$
\prod_{i=1}^N\prod_{j=1}^M(1-x_i y_j)^{-1}
 = \sum_\lambda \frac{p_\lambda(x)p_\lambda(y)}{z_\lambda}
 = \sum_\nu s_\nu(x)s_\nu(y).
$$
The stable statement is in $\prod_{d\ge0}(\Lambda_{\mathbb Q}^d\otimes_{\mathbb Q}\Lambda_{\mathbb Q}^d)$, with the two factors using different alphabets. Multiplication there adds bidegrees.

**Proof.** Insert a variable $t$ by replacing $1-x_i y_j$ with $1-tx_i y_j$. In formal series in $t$ over the polynomial ring the log of the product is $\sum_{k\ge1}t^k p_k(x)p_k(y)/k$. In its exponential a choice of $m_k$ terms of degree $k$ gives the denominator $k^{m_k}m_k!$. At $t^d$ only $1\le k\le d$ occur and only the finitely many tuples with $\sum_k k m_k=d$ contribute. Thus the first equality holds in each bidegree $(d,d)$ and the notation with $t$ omitted means the sum of these bidegrees in the completion.

For the second equality expand both $p_\lambda$ using the cycle trace expansion of Theorem 7. The coefficient for $s_\alpha(x)s_\beta(y)$ coming from degree $d$ is $\sum_{\lambda\vdash d}\chi^\alpha(\lambda)\chi^\beta(\lambda)/z_\lambda=\delta_{\alpha\beta}$. This proves the finite-variable formula, and each bidegree stabilizes in both alphabets for $N,M\ge d$. All preceding operations take place in a graded completion. For numerical values in finite alphabets, $\max_{i,j}|x_i y_j|<1$ suffices for the geometric product to expand absolutely, including its grouping by total degree. For example, with one letter in each alphabet and $x_1y_1=2$, the formal identity still holds in indeterminates but its geometric series at that point diverges. $\square$

Define $h_r$ as the sum of all monomials of degree $r$ in the variables, and $e_r$ as the sum of squarefree monomials of degree $r$. Put $h_0=e_0=1$, and $h_r=e_r=0$ for negative $r$. These specialize compatibly. For a partition $\lambda$ set $h_\lambda=\prod_j h_{\lambda_j}$ and $e_\lambda=\prod_j e_{\lambda_j}$. The formal identities
$$
\sum_{r\ge0}h_rt^r=\exp\left(\sum_{k\ge1}p_kt^k/k\right),
\qquad
\sum_{r\ge0}e_rt^r=\exp\left(\sum_{k\ge1}(-1)^{k-1}p_kt^k/k\right)
$$
follow by taking the logs of $\prod_i(1-x_i t)^{-1}$ and $\prod_i(1+x_i t)$, respectively. In each $h_r$ and $e_r$ the coefficient of $p_r$ is nonzero, and the remaining terms use only $p_i$ for $i<r$. Triangular inversion in the index $r$, together with Lemma 2, shows that the products in either family form a basis in each degree. It also gives the isometric algebra involution sending $p_k$ to $(-1)^{k-1}p_k$ and $h_r$ to $e_r$. On class functions that involution is multiplication by the sign character in each degree, since a $k$-cycle has sign $(-1)^{k-1}$.

**Lemma 9 (Jacobi–Trudi from Cauchy).** If $M\ge\ell(\nu)$, then
$$
s_\nu(x)=\det\bigl(h_{\nu_i-i+j}(x)\bigr)_{1\le i,j\le M}.
$$

**Proof.** Multiply the finite Cauchy identity by $\Delta(y)$ and take the coefficient of $\prod_{i=1}^M y_i^{\nu_i+M-i}$. On the Schur side the strict exponent vector singles out the identity term of the alternant for $\nu$. On the product side use $\prod_{i=1}^M \sum_{r\ge0}h_r(x)y_i^r$ and expand $\Delta(y)=\det(y_i^{M-j})$. The coefficient from a permutation $\pi$ of its columns is its sign times $\prod_i h_{\nu_i-i+\pi(i)}(x)$, giving the determinant. The statement holds at every rank of $x$ and hence in the stable ring. In particular $s_{(r)}=h_r$. The generating series for $e_r$ also gives $e_r=\sum_{\lambda\vdash r}(-1)^{r-\ell(\lambda)}p_\lambda/z_\lambda$, the characteristic of sign, yielding the column assertion in Theorem 7's remark. $\square$

## 5. Complete calculations for three and four letters

Write a short string such as $211$ for $(2,1,1)$ in these tables. The partition on a row labels the Specht representation. The partitions in the header label the conjugacy classes. By Theorem 7, the coefficient of $p_\lambda$ in the image on row $\nu$ is the table entry divided by $z_\lambda$.

**Degree three.** Lemma 1 gives class sizes $(1,3,2)$ in the order shown.

| Specht label | $111$ | $21$ | $3$ |
| --- | ---: | ---: | ---: |
| $z_\lambda$ | 6 | 2 | 3 |
| $3$ | 1 | 1 | 1 |
| $21$ | 2 | 0 | −1 |
| $111$ | 1 | −1 | 1 |

The middle row is the standard representation, obtained by subtracting the constant line from the permutation representation on the three letters. The other two rows are trivial and sign.

| Label | $p$ basis | $h$ basis | $e$ basis | $s$ basis |
| --- | --- | --- | --- | --- |
| $3$ | $(p_1^3+3p_2p_1+2p_3)/6$ | $h_3$ | $e_1^3-2e_2e_1+e_3$ | $s_3$ |
| $21$ | $(p_1^3-p_3)/3$ | $h_2h_1-h_3$ | $e_2e_1-e_3$ | $s_{21}$ |
| $111$ | $(p_1^3-3p_2p_1+2p_3)/6$ | $h_1^3-2h_2h_1+h_3$ | $e_3$ | $s_{111}$ |

**Degree four.** The class sizes are $(1,6,3,8,6)$ in the displayed order.

| Specht label | $1111$ | $211$ | $22$ | $31$ | $4$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $z_\lambda$ | 24 | 4 | 8 | 3 | 4 |
| $4$ | 1 | 1 | 1 | 1 | 1 |
| $31$ | 3 | 1 | −1 | 0 | −1 |
| $22$ | 2 | 0 | 2 | −1 | 0 |
| $211$ | 3 | −1 | −1 | 0 | 1 |
| $1111$ | 1 | −1 | 1 | 1 | −1 |

The second row of characters counts fixed letters minus one. The fourth twists that character by sign. For the third, let $S_4$ act on the three unordered pairings of the four letters into two pairs. The numbers fixed are $(3,1,3,0,1)$. Subtracting the constant line gives $(2,0,2,-1,0)$. The squared norms of the standard character and this pairing character are both $1$ by the displayed $z_\lambda$, and sign twisting preserves the norm. The following calculation identifies the labels directly through their characteristic images.

| Label | $p$ basis | $h$ basis | $e$ basis | $s$ basis |
| --- | --- | --- | --- | --- |
| $4$ | $(p_1^4+6p_2p_1^2+3p_2^2+8p_3p_1+6p_4)/24$ | $h_4$ | $e_1^4-3e_2e_1^2+e_2^2+2e_3e_1-e_4$ | $s_4$ |
| $31$ | $(p_1^4+2p_2p_1^2-p_2^2-2p_4)/8$ | $h_3h_1-h_4$ | $e_2e_1^2-e_2^2-e_3e_1+e_4$ | $s_{31}$ |
| $22$ | $(p_1^4+3p_2^2-4p_3p_1)/12$ | $h_2^2-h_3h_1$ | $e_2^2-e_3e_1$ | $s_{22}$ |
| $211$ | $(p_1^4-2p_2p_1^2-p_2^2+2p_4)/8$ | $h_2h_1^2-h_2^2-h_3h_1+h_4$ | $e_3e_1-e_4$ | $s_{211}$ |
| $1111$ | $(p_1^4-6p_2p_1^2+3p_2^2+8p_3p_1-6p_4)/24$ | $h_1^4-3h_2h_1^2+h_2^2+2h_3h_1-h_4$ | $e_4$ | $s_{1111}$ |

For the conversions, the generating series give $h_1=p_1$, $2h_2=p_1^2+p_2$, $6h_3=p_1^3+3p_2p_1+2p_3$, and $24h_4=p_1^4+6p_2p_1^2+3p_2^2+8p_3p_1+6p_4$. The Jacobi–Trudi determinant for $(2,1,1)$ is
$$
\det\begin{pmatrix}
 h_2&h_3&h_4\\ h_0&h_1&h_2\\ 0&h_0&h_1
\end{pmatrix}
=h_2(h_1^2-h_2)-h_3h_1+h_4.
$$
The determinants for $(2,1)$, $(3,1)$ and $(2,2)$ have two rows. For a column one can also solve $\bigl(\sum h_rt^r\bigr)\bigl(\sum e_r(-t)^r\bigr)=1$ for $e_r$ to get the displayed $h$ expansion. Applying the involution in Section 4 to the character rows switches trivial with sign, interchanges the two three-dimensional rows in $S_4$, and fixes the two-dimensional rows. This gives the $e$ columns from the corresponding $h$ columns. For example, $h_2^2-h_3h_1$ expands to $(p_1^4+3p_2^2-4p_3p_1)/12$. This matches the row from the action on pairings and identifies it with $S^{(22)}$. All displayed rows and conversions can be checked by recovering the original values via multiplication by the respective $z_\lambda$.

**An actual induction.** Induce the trivial representation from $S_2\times S_2$ on the first pair and second pair of letters to $S_4$. Its left cosets correspond to the six two-subsets. The fixed-subset counts on the five classes are $(6,2,2,0,0)$. Indeed a transposition fixes its two-element support and the two singleton fixed letters taken together. A double transposition fixes either of its two cycles as a subset. A three-cycle or a four-cycle provides no invariant two-subset. The representation has dimension $[S_4:S_2\times S_2]=6$. Its squared norm is $36/24+4/4+4/8=3$. Its scalar products with the five rows are
$$
\left(1,1,1,0,0\right),
\qquad
\langle\operatorname{Ind}1,\chi^\nu\rangle
=\frac{\chi^\nu(1111)}4+\frac{\chi^\nu(211)}2+\frac{\chi^\nu(22)}4 .
$$
The latter is also the average of the restricted character on the four elements of $S_2\times S_2$, hence agrees with Frobenius reciprocity. The dimensions of the three constituents add to $1+3+2=6$. The characteristic, in four bases, is
$$
\frac{p_1^4+2p_2p_1^2+p_2^2}{4}
=h_2^2=(e_1^2-e_2)^2=s_4+s_{31}+s_{22}.
$$
For the Hall norm, the three nonzero power-sum coefficients give $24/16+4/4+8/16=3$, the same as the group calculation.

## 6. Where characteristic zero enters

**Remark (modular failure).** If a field $k$ has characteristic $p$ dividing $d!$, the normalized scalar product and the averaging projector with denominator $d!$ are undefined over $k$. Induction as a module construction and the fixed-coset trace argument still make sense. The unnormalized sum of traces over conjugators remains a group-counting expression, but division by $|H|$ in that expression needs an invertible denominator. The coset formula needs no such division.

For an explicit failure of the representation-theoretic steps, take $d=p=2$ and $k=\mathbb F_2$. On the regular $k[S_2]$ module with basis $u,v$, the transposition swaps $u,v$. The line $k(u+v)$ is invariant. An invariant complementary line would have a fixed generator because $\mathbb F_2^\times=\{1\}$, while the fixed space is exactly the given line. Thus the module is a nonsplit extension of trivial by trivial. Its ordinary trace function is zero at both elements. The trivial and sign one-dimensional representations also coincide over $k$. The two ordinary complex Specht labels can no longer give distinct, orthonormal, trace-valued irreducible rows. In the same example $z_{11}=z_2=2$, and $p_1^2=p_2$ over $k$. Both the reciprocal weights and the power-sum basis step fail for this direct scalar change. This is a counterexample to transplanting the classical proof and its trace dictionary to modular representations.

## 7. The archive comparison

The symmetric-group calculation provides background for Chapter 13's finite-group characters and the literature layer. Its multiplication is induction from symmetric-group Young subgroups. Green's chapter uses Harish–Chandra induction from finite general-linear parabolics, with a different subgroup and a unipotent averaging operation.

[Lean, read] The archive does contain a close polynomial comparison. Its Heights code proves a Schur expansion of $p_qp_1^m$ via an alternating coefficient, and the result feeds the same-block, other-block and linear-term formulae in the remainder calculation. Its coefficient is defined directly in a rational polynomial ring. Another body computes the coefficient of the single power sum $p_k$ in a Schur preimage using a roots-of-unity specialization. The pinned Mathlib also supplies trace characters, orthogonality and the induction–restriction Hom adjunction. Exact statements, producers and actual consumers appear in the source map. [Declaration-level source map](../sources/frobenius-characteristic-source-map.md)

**Coefficient comparison [Expository].** Multiply the joint trace expansion of Theorem 7 by $\Delta(x)$ and extract the coefficient of $x^{\nu+(N-1,\ldots,0)}$, for $\ell(\nu)\le N$. The exponent comparison in that theorem shows that this coefficient is $\chi^\nu(\lambda)$. This is the classical identification with A2's polynomial definition on the same cycle list. In the formal remainder calculation the proof works directly with the coefficient definition and the restricted family of power-sum products recorded in the map.

[Open] The source reading has not located a single checked archive theorem assembling the stable symmetric-group induction-ring isomorphism, Hall isometry and the representation-theoretic Schur image. The declaration-level reachability of the compared inputs from the public `Main` targets is a separate question left open here.

The next companion uses this Schur image and Hall pairing to turn each power sum into signed border-strip additions. It reuses the Jacobi–Trudi determinant from Lemma 9 to check the character calculations. [Rim hooks and the Murnaghan–Nakayama rule](13-rim-hooks.md)
