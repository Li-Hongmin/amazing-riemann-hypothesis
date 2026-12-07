# Skew Schur functions and induction multiplicities

**Chapter 13 companion for P16 and P18.** An irreducible representation of $S_{a+b}$ can contain several copies of the same pair of representations when restricted to permutations of two blocks. The skew Schur function records all the multiplicities in the second block once the first block is fixed. The same integers occur in a product of two ordinary Schur functions. This chapter shows why the two readings agree and gives a determinant that computes them. [Chapter 13](13-greens-theorem-and-the-literature-layer.md) · [Source map](../sources/skew-schur-source-map.md) · [Outline](../notes/outline.md#skew-schur-companion)

Here is a shape in which the multiplicity can exceed one. Remove $(2,1)$ from the upper left of $(3,2,1)$. The three cells left over lie in distinct rows and columns, so each can independently carry any letter from the alphabet. Their generating function is $(x_1+x_2+\cdots)^3=h_1^3$. In degree three this is $s_{(3)}+2s_{(2,1)}+s_{(1,1,1)}$. The coefficient $2$ predicts two copies of the $(3,2,1)$ representation in the induction of the external product of two $(2,1)$ representations. We will verify this by a separate character calculation.

We use the stable ring, Hall pairing, and Frobenius characteristic already developed in the [Frobenius companion](13-frobenius-characteristic.md), including its Schur–Weyl identification of Specht traces with Schur functions. The [Schur–Weyl companion](13-schur-weyl-duality.md) gives the tensor-space meaning of the finite-variable cutoff. The [rim-hooks companion](13-rim-hooks.md) supplies the character recurrence used for the first example. The following classical proofs are [Expository].

## 1. Splitting the alphabet

Work over $\mathbb Q$ in the graded ring $\Lambda$ of stable symmetric functions. We use the bilinear Hall pairing $\langle p_\rho,p_\eta\rangle_{\mathrm H}=\delta_{\rho\eta}z_\rho$, where $z_\rho=\prod_{r\ge1}r^{m_r(\rho)}m_r(\rho)!$ and $m_r(\rho)$ counts parts of size $r$. The Schur functions are an orthonormal basis, and different degrees are orthogonal. We evaluate in finite alphabets by setting the remaining variables to zero. On a pair of alphabets the pairing on pure tensors is the product of the two pairings.

For disjoint alphabets $X,Y$, write $X+Y$ for their union and $\Delta f=f(X+Y)$. Each homogeneous component of $\Delta f$ is a finite sum in $\Lambda\otimes\Lambda$, since $\Delta p_r=p_r(X)+p_r(Y)$. Define $s_{\lambda/\mu}$ for two partitions by
$$
s_\lambda(X+Y)=\sum_\mu s_{\lambda/\mu}(X)s_\mu(Y).
$$
This uniquely defines the coefficients by the Schur basis in $Y$. They are homogeneous of degree $|\lambda|-|\mu|$, with zero understood when that degree is negative. The geometric skew diagram $\lambda/\mu$ consists of the cells $(i,j)$ with $\mu_i<j\le\lambda_i$ when $\mu_i\le\lambda_i$ for every $i$. We will show that the algebraic coefficient is zero for an uncontained partition and that it agrees with the filling generating function for a valid diagram.

**Lemma 1 (multiplication and splitting).** For $f,g,F\in\Lambda$,
$$
\langle fg,F\rangle_{\mathrm H}=\langle f\otimes g,\Delta F\rangle_{\mathrm H\otimes\mathrm H}.
$$

**Proof.** Test on $f=p_\alpha$, $g=p_\beta$, $F=p_\rho$. The two sides vanish unless $\rho$ is the union of the multisets $\alpha,\beta$. In that case $p_\alpha(X)p_\beta(Y)$ occurs in $\Delta p_\rho$ with coefficient $\prod_r\binom{m_r(\rho)}{m_r(\alpha)}$. The right side is that coefficient times $z_\alpha z_\beta$. The binomial factors cancel the two smaller factorials and give $z_\rho$, the left side. This includes the empty multiset, and bilinearity finishes the proof. $\square$

**Theorem 2 (Hall adjunction).** For every $f\in\Lambda$,
$$
\langle s_\mu f,s_\lambda\rangle_{\mathrm H}=\langle f,s_{\lambda/\mu}\rangle_{\mathrm H}.
$$
In particular, writing $c_{\mu\nu}^{\lambda}=[s_\lambda](s_\mu s_\nu)$, we have
$$
c_{\mu\nu}^{\lambda}=[s_\nu]s_{\lambda/\mu},\qquad
s_{\lambda/\mu}=\sum_\nu c_{\mu\nu}^{\lambda}s_\nu .
$$

**Proof.** Apply Lemma 1 to $f\otimes s_\mu$ and use Schur orthogonality in the $Y$ factor of $\Delta s_\lambda$. Commutativity gives the displayed order of factors. Taking $f=s_\nu$ proves the coefficient equality, and completeness gives the expansion. These identities say that the adjoint of multiplication by $s_\mu$ sends $s_\lambda$ to $s_{\lambda/\mu}$. They also hold with the first-argument-linear Hermitian convention over $\mathbb C$, by extension from the rational Schur basis and the reality of these coefficients. $\square$

## 2. The skew Jacobi–Trudi determinant

Let $h_k$ be the complete symmetric function of degree $k$, with $h_0=1$ and $h_k=0$ for $k<0$. The product of the two generating series for disjoint alphabets gives
$$
h_k(X+Y)=\sum_{u=0}^{k}h_{k-u}(X)h_u(Y)\qquad(k\ge0).
$$
For $k<0$ the sum is empty and both sides are zero. We use the ordinary Jacobi–Trudi formula from the Frobenius companion, Lemma 9.

**Theorem 3 (skew Jacobi–Trudi).** Pad $\lambda,\mu$ by zeros to any common length $L\ge\max(\ell(\lambda),\ell(\mu))$. Then
$$
s_{\lambda/\mu}=\det\bigl(h_{\lambda_i-\mu_j-i+j}\bigr)_{1\le i,j\le L}.
$$
If $\mu\not\subseteq\lambda$ the determinant is zero. For equal shapes the value is $1$.

**Proof.** The empty determinant has value $1$, so take $L\ge1$. Put $a_i=\lambda_i+L-i$ and $d_j=L-j$. They are nonnegative and strictly decreasing in their respective indices. Take the intermediate index set $I=\{a_1,a_1-1,\ldots,0\}$ in decreasing order. The matrices
$$
A_{i,k}=h_{a_i-k}(X),\qquad B_{k,j}=h_{k-d_j}(Y)\qquad(k\in I)
$$
multiply to the ordinary Jacobi–Trudi matrix for $s_\lambda(X+Y)$. Indeed, a nonzero summand requires $d_j\le k\le a_i$, so the finite interval includes every term of the convolution.

By Cauchy–Binet, the determinant of $AB$ sums the products of the two minors indexed by $k_1>\cdots>k_L$ in $I$. The same decreasing order is used in both minors. Since $k_i\ge L-i$, the integers $\eta_i=k_i-(L-i)$ give a partition padded to length $L$. Its largest part is at most $\lambda_1$. Conversely every partition with those two bounds gives one index set. The minor of $B$ is $\det(h_{\eta_i-i+j}(Y))=s_\eta(Y)$, while the minor of $A$ is $\det(h_{\lambda_i-\eta_j-i+j}(X))$. Comparing the coefficients in the Schur basis of $Y$ proves the formula for all $\mu$ with $\mu_1\le\lambda_1$ at the chosen padding.

For the vanishing statement set $b_j=\mu_j+L-j$. If $b_t>a_t$ for some $t$, rows $i\ge t$ and columns $j\le t$ have $a_i-b_j<0$, so those entries are zero. The first $t$ columns can then use only the first $t-1$ rows. Every determinant term vanishes. This covers all uncontained shapes, including indices outside $I$. If $\lambda=\mu$, strict decrease makes the matrix upper triangular with diagonal $1$. Appending a zero to both partitions adds a last row with zeros left of its final $1$, so the formula is independent of further padding. $\square$

**Remark (why this is the skew filling function).** Specialize $X$ to a single letter $x$. For a valid shape every potentially nonzero term in the determinant has degree $|\lambda|-|\mu|$, and its coefficient is the sign of the term for the matrix with entries $\mathbf 1_{a_i\ge b_j}$. Each row of this matrix is a suffix of ones. The starting positions of these suffixes are weakly increasing down the rows. A zero row or repeated starting position gives determinant zero. Otherwise the starting positions must be $1,\ldots,L$, giving an upper triangular matrix with diagonal $1$. This occurs exactly when $a_i\ge b_i$ for every $i$ and $a_i<b_{i-1}$ for $i>1$, or $\lambda_i\ge\mu_i$ and $\lambda_i\le\mu_{i-1}$ for $i>1$. These last inequalities say that no column of $\lambda/\mu$ has two cells. Such a diagram is a horizontal strip, and the one-letter function is $x^{|\lambda|-|\mu|}$ on it.

To use several letters, split an alphabet into $X+Y$ and a third alphabet $Z$. Expand $s_\lambda(X+Y+Z)$ using the definition, first grouping $(X+Y)+Z$, then $X+(Y+Z)$. Comparing the $s_\mu(Z)$ coefficients gives
$$
s_{\lambda/\mu}(X+Y)=\sum_\eta s_{\lambda/\eta}(X)s_{\eta/\mu}(Y).
$$
Thus in $x_1,\ldots,x_N$ the terms are precisely chains $\mu=\eta^{(0)}\subseteq\cdots\subseteq\eta^{(N)}=\lambda$ whose successive differences are horizontal strips, with weight $\prod_{i=1}^N x_i^{|\eta^{(i)}|-|\eta^{(i-1)}|}$. Fill each new strip with its letter $i$. Rows are weakly increasing because cells are added on the right. Columns are strictly increasing because a lower cell can only be added once the partition contains the cell above it, and a strip uses each column at most once. Conversely the cells carrying letters at most $i$, together with $\mu$, form a partition inside $\lambda$ by these row and column inequalities. Their successive differences recover the strips. This proves the filling interpretation in every finite alphabet.

## 3. The coefficient is an induction multiplicity

Write $S^\mu$ for the complex Specht module and $\chi^\mu$ for the trace of its action. For $\mu\vdash a$, $\nu\vdash b$ and $\lambda\vdash a+b$, let $H=S_a\times S_b$ be the subgroup acting on the first $a$ and last $b$ letters separately, and put $G=S_{a+b}$. The external tensor product $S^\mu\boxtimes S^\nu$ is an $H$-module with character $(u,v)\mapsto\chi^\mu(u)\chi^\nu(v)$.

**Theorem 4 (nonnegative integer multiplicities).** The integer $c_{\mu\nu}^{\lambda}$ is the multiplicity of $S^\lambda$ in $\operatorname{Ind}_H^G(S^\mu\boxtimes S^\nu)$ and also the multiplicity of $S^\mu\boxtimes S^\nu$ in $\operatorname{Res}_H^G S^\lambda$.

**Proof.** Theorems 5 and 7 of the Frobenius companion give
$$
\operatorname{ch}\bigl(\chi_{\operatorname{Ind}_H^G(S^\mu\boxtimes S^\nu)}\bigr)=s_\mu s_\nu
$$
for this block subgroup. The same dictionary sends each irreducible trace $\chi^\lambda$ to $s_\lambda$. Over $\mathbb C$ the induced module splits as a finite direct sum of irreducibles by Maschke's theorem, and the trace adds across that sum. The coefficient of $s_\lambda$ therefore counts the copies of $S^\lambda$. Equivalently, by the Hall isometry, it is the normalized character inner product with $\chi^\lambda$. By the same semisimple decomposition and Schur’s lemma it is also the dimension of $\operatorname{Hom}_G(\operatorname{Ind}_H^G(S^\mu\boxtimes S^\nu),S^\lambda)$. Frobenius reciprocity identifies this Hom space with $\operatorname{Hom}_H(S^\mu\boxtimes S^\nu,\operatorname{Res}_H^G S^\lambda)$. The external product is irreducible, since its normalized character norm factors into the two norms $1$. Complete reducibility and Schur's lemma now give the restriction multiplicity. The argument includes the trivial group $S_0$. $\square$ [Induced trace and Frobenius reciprocity, Etingof et al., pp. 109–110](https://math.mit.edu/~etingof/reprbook.pdf#page=117)

One may therefore read $s_{\lambda/\mu}=\operatorname{ch}(\chi_W)$ on $S_b$, where $W=\operatorname{Hom}_{S_a}(S^\mu,\operatorname{Res}_{H}^{G}S^\lambda)$ and the commuting $S_b$ action is on the target of each homomorphism. A direct sum decomposition of the restricted module gives one copy of $S^\nu$ in this multiplicity space for each copy of $S^\mu\boxtimes S^\nu$ in the restriction. This is the character associated to the skew function through the existing dictionary.

## 4. Two hand calculations

**Three separated cells, with multiplicity two.** Take $\lambda=(3,2,1)$, $\mu=(2,1)$, and pad $\mu$ to $(2,1,0)$. Theorem 3 gives
$$
s_{(3,2,1)/(2,1)}=
\det\begin{pmatrix}h_1&h_3&h_5\\0&h_1&h_3\\0&0&h_1\end{pmatrix}=h_1^3 .
$$
For the degree-three straight shapes the ordinary determinants give $s_{(3)}=h_3$, $s_{(2,1)}=h_2h_1-h_3$, and $s_{(1,1,1)}=h_1^3-2h_2h_1+h_3$. Adding the first, twice the second and the third gives $h_1^3$. Consequently the three coefficients in degree three, in this order, are $1,2,1$.

To check the middle multiplicity by a trace calculation, let $f=\chi^{(2,1)}$ on $S_3$. It is the trace of the three-letter permutation module minus the trivial character. On the cycle types $(1^3),(2,1),(3)$ its values are $(2,0,-1)$ and the class weights in the normalized pairing are $(1/6,1/2,1/3)$. By reciprocity only four pairs of types contribute to the multiplicity. The two mixed pairs give the same type $(3,1^3)$ in $S_6$. The result is
$$
\frac{\chi^{(3,2,1)}(1^6)}9
-\frac{2\chi^{(3,2,1)}(3,1^3)}9
+\frac{\chi^{(3,2,1)}(3,3)}9.
$$
The ordinary determinant of shape $(3,2,1)$ expands to $h_3h_2h_1-h_3^2-h_4h_1^2+h_5h_1$. In the complete symmetric generating series the coefficient of $p_1^r$ in $h_r$ is $1/r!$. The identity trace is therefore
$$
6!\left(\frac1{3!2!}-\frac1{(3!)^2}-\frac1{4!}+\frac1{5!}\right)=16 .
$$
There are three possible partitions of size three inside $(3,2,1)$. The complements of $(3)$ and $(1,1,1)$ are connected three-cell rim hooks occupying two rows, with sign $-1$. The complement of $(2,1)$ is the three separated cells and contributes nothing to the rim-hook recurrence. Both surviving shapes have dimension $1$ and value $1$ at a three-cycle. Thus $\chi^{(3,2,1)}(3,1^3)=\chi^{(3,2,1)}(3,3)=-2$. The sum is $(16+4-2)/9=2$. For either the trivial or the sign character in the second slot, the transposition terms vanish because the staircase $(3,2,1)$ has no removable two-cell rim hook. The other four terms give $16/18-2/9+2/18+2/9=1$. [Rim-hook recurrence](13-rim-hooks.md#3-from-multiplication-to-characters)

**A finite-variable cutoff.** Take $\lambda=(2,1,1)$ and $\mu=(1)$. The determinant and its stable expansion are
$$
s_{(2,1,1)/(1)}
=\det\begin{pmatrix}
h_1&h_3&h_4\\0&h_1&h_2\\0&1&h_1
\end{pmatrix}
=h_1^3-h_1h_2=s_{(2,1)}+s_{(1,1,1)} .
$$
The last equality uses the same straight formulas as above. The normalized group check comes from restricting $\chi^{(2,1,1)}$ to $S_1\times S_3$. The $S_4$ character is the sign times the standard character (the four-letter permutation character minus $1$). On the embedded three types it takes $3,-1,0$, since the numbers of fixed letters are $4,2,1$ and the signs are $+,-,+$. The pairings with the trivial, standard and sign characters of $S_3$ yield, respectively,
$$
\frac36-\frac12=0,\qquad
\frac{3\cdot2}6=1,\qquad
\frac36+\frac12=1 .
$$
These are the induction multiplicities in the three possible second slots. [The Frobenius companion's degree-four character computation](13-frobenius-characteristic.md#5-complete-calculations-for-three-and-four-letters)

In two variables $x,y$, the determinant simplifies further. Since $h_1=x+y$ and $h_2=x^2+xy+y^2$, it gives $(x+y)xy$. Also $h_3=x^3+x^2y+xy^2+y^3$, so $h_2h_1-h_3=xy(x+y)$, and $h_1^3-2h_2h_1+h_3=0$. Only the $(2,1)$ term survives. With one variable $x$, $h_1^3-h_1h_2=x^3-x^3=0$, so even the $(2,1)$ term disappears. The two-variable skew polynomial remains nonzero although the *outer* straight shape has three rows and its straight Schur polynomial vanishes in two variables. Specialization removes the **output Schur labels** of length greater than the alphabet size. It does not change the stable multiplicities. The surviving finite Schur polynomials are independent by the exact cutoff theorem in the Frobenius companion.

**Controls on the hypotheses and slots.** Take $\lambda=(2)$ and $\mu=(1,1)$. They have the same size, but containment fails. The correctly indexed two-row determinant has first row $(h_1,h_2)$ and second row $(0,0)$, hence value zero. Here $\langle s_{(1,1)},s_{(2)}\rangle_{\mathrm H}=0$ also gives the only possible coefficient, the one at the empty partition. Equality of sizes alone does not give the empty diagram value $1$. For an indexing check, omit the shift $-i+j$ in the valid three-cell example. The resulting matrix has rows $(h_1,h_2,h_3)$, $(1,h_1,h_2)$ and $(0,1,h_1)$. Its determinant is $s_{(1,1,1)}$, whose $(2,1)$ coefficient is zero where the correct value is two. The shifts are the offsets needed to match the two minors in Theorem 3.

## 5. Where the archive uses these ingredients

In the Heights remainder layer [Lean, read], `RestTerms.schur` is the finite **straight** complete-symmetric determinant. The Vandermonde coefficient named **symmetricGroupCharacter** is defined for a row vector and a list of power-sum indices. Its body takes an ordinary polynomial coefficient. To read it as a Specht trace in classical mathematics one uses an antitone shape, a genuine cycle list of the same total degree, and the Frobenius dictionary from the preceding chapter. In that setting its Vandermonde prescription picks out the matching Schur coefficient of the product of power sums. In the A2 proof the specialized product is $p_qp_1^m$, and that finite expansion is passed to the same-block, other-block and linear-term formulas. The separate $p_k$ coefficient in a power-sum preimage of a straight Schur polynomial is obtained by evaluation at roots of unity and used after sign scaling in the bounds. The factorial-weighted **flagIntegral** pairs coefficients against a block Vandermonde over a finite polynomial ring. The actual group pairing used for **CharDec.ip_char_nat** takes the normalized sum of a trace times the inverse-argument trace. The Hall adjunction above uses the stable symmetric-function pairing with the $z_\rho$ weights. [Heights and character declaration map](../sources/skew-schur-source-map.md)

A second finite determinant appears in **GlobalTheory.JSW.schur** over $\mathbb Z$. Its matrix has the same number of rows as variables. **esymm_mul_schur** proves the vertical-strip update in those variables [Lean, read]. After multiplying by the nonzero Vandermonde determinant, elementary symmetric multiplication raises selected column exponents by one. A row update that violates antitonicity must increment a later row of an equal-part block across an unincremented neighbor. The two shifted exponents then coincide and its alternant vanishes. **pieri_recursion_unique** is a uniqueness theorem for families on fixed-length natural-number vectors with this recurrence and prescribed value at zero. The proof subtracts two families, removes one cell from each positive row of a target, and uses induction first on total size and then on the number of zero rows. An alternative antitone update of the same size has more positive rows and hence fewer zero rows. **shintani_formula** actually calls both wrappers. It matches a normalized Whittaker value with a Schur evaluation by checking the common Hecke recursion, the vanishing off antitone vectors, and the value at the identity. This supplies a single-factor Pieri case and a recursion application. [Pieri and Shintani declaration map](../sources/skew-schur-source-map.md)

The P16 comparison is with character decomposition and induction in Green's finite general linear group setting. There the A2 consumer uses a list of irreducible trace characters of $\mathrm{GL}_n(\mathbb F_q)$ to pick a generic constituent. Its parabolic construction has its own groups and normalization. P18 provides the context for reading what a named interface actually supplies. The stable skew theorem and the symmetric-group block induction multiplicity in this chapter are classical hand proofs. A pinned formal assembly of these identities, or a general formal tableau count, remains [Open] in this reading.

**Further reading [Paper].** The general Littlewood–Richardson rule counts the coefficients just proved nonnegative by imposing a lattice-word condition on semistandard skew tableaux with content $\nu$. Read the rows top to bottom and each row right to left. Every prefix must have at least as many letters $i$ as letters $i+1$ for every $i$. This gives a direct combinatorial count for arbitrary factors. The theorem and the word convention used there are in van Leeuwen, §1.4, preprint p. 6. The proofs in this chapter use the Hall pairing, determinants and genuine traces. [Theorem 1.4.4 and its definitions](https://arxiv.org/pdf/math/9908099#page=6)
