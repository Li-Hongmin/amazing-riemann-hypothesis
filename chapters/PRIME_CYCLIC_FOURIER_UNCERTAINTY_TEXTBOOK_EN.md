# Additive Fourier uncertainty on a prime cyclic group

## Motivation

Suppose a function on a cyclic group has three nonzero values. How many Fourier coefficients can we make vanish by choosing those values and their locations? The [finite abelian support theorem](FINITE_ABELIAN_FOURIER_SUPPORT_AND_EQUALITY_TEXTBOOK_EN.md) bounds the product of the two support sizes. The [Hausdorff–Young companion](FINITE_ABELIAN_HAUSDORFF_YOUNG_TEXTBOOK_EN.md) compares norms of the two vectors, and the [Shannon entropy companion](FINITE_FOURIER_SHANNON_ENTROPY_TEXTBOOK_EN.md) measures how their squared moduli are distributed. To count exact zeros at prime order, we ask whether the equations at a chosen set of frequencies are independent on a chosen spatial support. Chebotarev's theorem on roots of unity answers this for every square submatrix of the Fourier matrix.

## Two hand calculations [Expository]

In both calculations write $\zeta_n=\exp(2\pi i/n)$ and use the averaged forward coefficient $n^{-1}\sum_{x=0}^{n-1}f(x)\zeta_n^{-kx}$ at frequency $k$.

### A function with two prescribed zero frequencies at order five

Put $\zeta=\zeta_5$ and $q=\zeta^{-1}$. The polynomial
$$
P(z)=(z-1)(z-q)=q-(1+q)z+z^2
$$
encodes $f=(q,-(1+q),1,0,0)$, with coordinates in order from $0$ to $4$. Its spatial support is $\{0,1,2\}$ because $q\ne0$ and $q\ne-1$. The frequency calculation is $5\widehat f(k)=P(q^k)$.

| $k$ | $5\widehat f(k)$ |
| --- | --- |
| $0$ | $0$ |
| $1$ | $0$ |
| $2$ | $(q^2-1)(q^2-q)$ |
| $3$ | $(q^3-1)(q^3-q)$ |
| $4$ | $(q^4-1)(q^4-q)$ |

In each of the last three rows both factors are nonzero because $q$ has order five. The support pair is exactly $(\{0,1,2\},\{2,3,4\})$, and the support sum is $3+3=6$. For spatial support of size three, the general product bound at order five would allow frequency support of size two, even after using the classification of product equality. The putative pair of sizes $(3,2)$ has product $6>5$.

### A subgroup counterexample at order nine

Take $H=\{0,3,6\}\le\mathbb Z/9\mathbb Z$ and $f=\mathbf 1_H$. For $\eta=\zeta_9^{-3}$, a primitive cube root, every coefficient is given by
$$
9\widehat f(k)=1+\eta^k+\eta^{2k}
=\begin{cases}
3 & k\in\{0,3,6\},\\
0 & k\in\{1,2,4,5,7,8\}.
\end{cases}
$$
For $k\equiv1,2\pmod 3$ the two nonconstant terms are $\eta$ and $\eta^2$ in some order, and their sum is $-1$. Thus both supports equal $\{0,3,6\}$, the product is $9$, and the sum is $6<10$. The same subgroup gives a singular submatrix. Rows $k=0,3$ and columns $x=0,3$ of the unscaled matrix are all ones because $\zeta_9^{-3\cdot3}=1$. Two distinct frequency equations give the same constraint on those columns.

## Definitions and normalization

Let $C_n=\mathbb Z/n\mathbb Z$ with $n\ge2$. All complex characters of $C_n$ are $\chi_k(x)=\zeta_n^{kx}$ for $k\in C_n$. A character is determined by its value at the generator $1$, which can be any $n$th root of unity. Set $\operatorname{supp}f=\{x\in C_n:f(x)\ne0\}$ and use row index $k$ and column index $x$ in the Fourier matrix $M=(\zeta_n^{-kx})_{k,x\in C_n}$. Our Fourier transform is $\widehat f=n^{-1}Mf$. A square minor is the determinant of a submatrix formed by selecting equally many distinct rows and columns. Reordering the chosen rows or columns changes at most the sign.

The geometric sum $\sum_{x\in C_n}\zeta_n^{(k-\ell)x}$ is $n$ for $k=\ell$ and zero otherwise. It gives the inverse formula and Parseval in the support companion's convention:
$$
f(x)=\sum_{k\in C_n}\widehat f(k)\zeta_n^{kx},
\qquad
\sum_{k\in C_n}|\widehat f(k)|^2=\frac1n\sum_{x\in C_n}|f(x)|^2 .
$$
The [counting transform](FINITE_ABELIAN_HAUSDORFF_YOUNG_TEXTBOOK_EN.md#definitions-expository) is $Mf=n\widehat f$, and the [unitary transform](FINITE_FOURIER_SHANNON_ENTROPY_TEXTBOOK_EN.md#definitions-and-normalization-expository) is $n^{-1/2}Mf=\sqrt n\,\widehat f$. These factors preserve the Fourier support and the nonvanishing of each minor. Tao uses the positive phase with the same averaging factor, so his coefficient at $k$ is our coefficient at $-k$. This relabels any prescribed frequency set. [Tao, arXiv v6, p. 1](https://arxiv.org/pdf/math/0308286v6#page=1)

## Lemmas

### Reduction of cyclotomic integers [Expository]

Let $p$ be prime and $\zeta=\zeta_p$. There is a ring homomorphism $\mathbb Z[\zeta]\to\mathbb F_p$ sending $\zeta$ to $1$ and each integer to its residue. In particular, for any integer polynomial $Q$ in several variables and any $p$th roots of unity $z_1,\ldots,z_m$,
$$
Q(z_1,\ldots,z_m)=0 \quad\Longrightarrow\quad p\mid Q(1,\ldots,1).
$$

**Proof.** The monic polynomial $\Phi_p(X)=1+X+\cdots+X^{p-1}$ vanishes at $\zeta$. Its shift is
$$
\Phi_p(1+Y)=\frac{(1+Y)^p-1}{Y}
=Y^{p-1}+\sum_{j=0}^{p-2}\binom p{j+1}Y^j.
$$
The quotient denotes the polynomial obtained after cancelling $Y$. Every coefficient below the leading term is divisible by $p$. For $1\le r<p$, use $r\binom pr=p\binom{p-1}{r-1}$ and $p\nmid r$. The constant term is $p$. To see irreducibility over $\mathbb Q$, a nontrivial factorization of this monic integer polynomial over $\mathbb Q$ would give monic integer factors. Indeed, clearing denominators gives primitive integer factors up to a rational scalar. Their product is primitive since its reduction modulo any prime is the product of two nonzero polynomials over a field. Comparison of contents leaves a scalar $\pm1$, and comparison of leading coefficients makes the factors monic after absorbing signs. Reducing the monic factors modulo $p$ now gives positive powers of $Y$, since their product is $Y^{p-1}$ and their degrees are preserved. Both constant terms would be divisible by $p$, so the original constant term would be divisible by $p^2$. This contradiction proves that $\Phi_p(1+Y)$, and hence $\Phi_p(X)$, is irreducible. This is the prime-order instance of the [Eisenstein argument](EISENSTEIN_IRREDUCIBILITY_AND_SHIFTED_POLYNOMIALS_TEXTBOOK_EN.md).

If $R\in\mathbb Z[X]$ and $R(\zeta)=0$, division by the monic $\Phi_p$ gives an integer remainder of degree less than $p-1$. The remainder also vanishes at $\zeta$. A nonzero remainder would be coprime to $\Phi_p$ over $\mathbb Q$, and evaluating a Bézout identity at $\zeta$ would give $1=0$. Thus $R$ is a multiple of $\Phi_p$ in $\mathbb Z[X]$, and $R(1)$ is a multiple of $\Phi_p(1)=p$. Evaluation at $1$ modulo $p$ therefore descends to $\mathbb Z[\zeta]$. Each $z_i$ is a power of $\zeta$ and maps to $1$, which proves the implication. $\square$

### The Vandermonde quotient at coincident points [Expository]

Fix distinct nonnegative integers $a_1<\cdots<a_m$, with $m\ge1$. Put
$$
D(z)=\det(z_i^{a_j})_{1\le i,j\le m},
\qquad
V(z)=\prod_{1\le i<j\le m}(z_j-z_i).
$$
Then $D=VQ$ with $Q\in\mathbb Z[z_1,\ldots,z_m]$, and
$$
\left(\prod_{r=0}^{m-1}r!\right)Q(1,\ldots,1)
=\prod_{1\le i<j\le m}(a_j-a_i).
$$

**Proof.** The determinant vanishes as a polynomial when $z_j=z_i$, since the two rows then coincide. Division by the monic linear polynomial $z_j-z_i$, treating $z_j$ as the variable, shows that this difference divides $D$ over the integers. Each difference is prime in the polynomial ring because its quotient ring is an integer polynomial ring in the remaining variables. Distinct ordered pairs yield nonassociate linear polynomials, as is seen from their coefficients. Applying primality successively shows that their product divides $D$. This gives the integral quotient $Q$ before any evaluation.

Write $z_i=1+u_i$ and put $d=m(m-1)/2$. Then $V(1+u)=V(u)$ is homogeneous of degree $d$. The monomial $u_1^0u_2^1\cdots u_m^{m-1}$ has coefficient $1$ in $V(u)$. To get $u_m^{m-1}$, choose $u_m$ from all $m-1$ factors involving it. Continue with $u_{m-1}$ through $u_2$ in the remaining factors. The degree-$d$ part of $D(1+u)=V(u)Q(1+u)$ is $V(u)Q(1,\ldots,1)$, so its coefficient at that monomial is $Q(1,\ldots,1)$.

In the determinant the same coefficient is $\det\bigl(\binom{a_j}{i-1}\bigr)_{i,j=1}^m$. This follows by expanding each row in its own variable $u_i$, using coefficient zero when $i-1>a_j$. Multiplying row $i$ by $(i-1)!$ replaces its entries by the values at $a_j$ of the monic polynomial $t(t-1)\cdots(t-i+2)$ of degree $i-1$, with empty product $1$ for $i=1$. This change from monomials to monic polynomials of successive degrees is triangular with diagonal entries $1$. The resulting determinant is therefore $\det(a_j^{i-1})_{i,j=1}^m$.

The last determinant is the transpose of the ordinary Vandermonde evaluation matrix. To see its product formula, use the same repeated-row divisibility argument for the evaluation determinant with variable points. The difference product and the determinant both have degree $d$, and the coefficient of the monomial with exponents $0,1,\ldots,m-1$ is $1$ on each side. Thus the quotient is $1$. Specializing to the points $a_j$ gives the displayed identity, with positive orientation for increasing $a_j$. $\square$ [Chapter 5, ordinary and projective Vandermonde](05-the-square-root-barrier-core-gm.md#53122-how-embedding-differences-become-the-trace-discriminant)

### Chebotarev's theorem on the Fourier minors [Expository]

If $p$ is prime, every square minor of $(\zeta_p^{-kx})_{k,x\in C_p}$ is nonzero.

**Proof.** Choose $m$ rows indexed by distinct $k_i$ and representatives $0\le a_1<\cdots<a_m<p$ of the chosen columns. For $z_i=\zeta_p^{-k_i}$ the chosen submatrix is $(z_i^{a_j})$. The distinct frequencies give distinct $z_i$, so $V(z)\ne0$. In the integer identity of the preceding lemma, each difference $a_j-a_i$ is nonzero modulo $p$. Since $m\le p$, each $r!$ with $0\le r\le m-1$ is a unit modulo $p$. Consequently $Q(1,\ldots,1)$ is nonzero modulo $p$. The cyclotomic reduction lemma gives $Q(z)\ne0$, hence $D(z)=V(z)Q(z)\ne0$. The size-one case uses empty products, and the empty minor, if included, has determinant $1$. $\square$

The integer quotient is important because all the chosen roots reduce to $1$. A direct reduction would make every matrix entry $1$. Cancelling the differences as polynomial factors first retains the dependence on the chosen exponents through the product of their differences.

## Proof of additive uncertainty [Expository]

**Theorem.** For prime $p$ and every nonzero $f:C_p\to\mathbb C$,
$$
|\operatorname{supp}f|+|\operatorname{supp}\widehat f|\ge p+1.
$$
Conversely, every pair of nonempty subsets $A,B\subseteq C_p$ with $|A|+|B|\ge p+1$ occurs as the exact spatial and Fourier supports of some $f$.

**The inequality.** Let $A=\operatorname{supp}f$, $s=|A|\ge1$, and $Z=C_p\setminus\operatorname{supp}\widehat f$. If $|Z|\ge s$, choose $s$ indices $R\subseteq Z$. Restricting the transform equations to these rows and using that $f$ vanishes outside $A$ gives
$$
0=p\,\widehat f|_R=M_{R,A}\,(f|_A).
$$
Chebotarev's theorem makes this square matrix invertible over $\mathbb C$, forcing $f|_A=0$, a contradiction. Thus $|Z|\le s-1$, so $|\operatorname{supp}\widehat f|=p-|Z|\ge p-s+1$.

**Exact supports at the boundary.** Suppose $|A|+|B|=p+1$, so $|C_p\setminus B|=s-1$. Choose $b\in B$ and take $R=(C_p\setminus B)\cup\{b\}$. The restricted transform $p^{-1}M_{R,A}$ is invertible. Solve for a vector on $A$ whose transform on $R$ is $1$ at $b$ and $0$ on $C_p\setminus B$, and extend it by zero outside $A$. It is nonzero and has both supports contained in $A$ and $B$. The inequality forces the sum of the actual sizes to be at least $p+1$, so both containments are equalities.

**Larger support pairs.** For each $b\in B$, choose a subset of $B$ of size $p+1-s$ containing $b$, and let $f_b$ realize the boundary pair with spatial support $A$ and that frequency subset. Order $B$ as $b_0,\ldots,b_{t-1}$ and put $g_\lambda=\sum_{j=0}^{t-1}\lambda^j f_{b_j}$. At each $x\in A$, $g_\lambda(x)$ is a nonzero polynomial in $\lambda$ because its constant coefficient is $f_{b_0}(x)\ne0$. At each $b_j$ the polynomial $\widehat g_\lambda(b_j)$ has nonzero coefficient of $\lambda^j$. A finite union of finite root sets leaves a complex $\lambda$ at which all these polynomials are nonzero. The supports stay within $A$ and $B$ by linearity and attain both sets at that parameter. $\square$

## Notes

**Why the previous bounds give a different conclusion.** Put $s=|\operatorname{supp}f|$ and $t=|\operatorname{supp}\widehat f|$. The product bound gives $t\ge\lceil p/s\rceil$. The prime-order result gives $t\ge p+1-s$. The implication back to the product follows from $(s-1)(t-1)\ge0$, which gives $st\ge s+t-1\ge p$. The five-point calculation shows the numerical gap. The Shannon companion combines the entropy lower bound with the upper bounds $\log s$ and $\log t$ for distributions on those supports. That comparison yields the product bound. For example, uniform distributions on hypothetical supports of sizes $3$ and $2$ would have entropy sum $\log 6>\log 5$. The minor argument rules out that support pair for Fourier-related vectors at order five. [Shannon support comparison](FINITE_FOURIER_SHANNON_ENTROPY_TEXTBOOK_EN.md#recovering-the-support-product-expository)

**Sparse polynomials.** If $P(z)=\sum_{j=1}^{s}c_jz^{a_j}$ with nonzero complex coefficients and distinct $0\le a_j<p$, take $f(a_j)=c_j$ and extend by zero on $C_p$. The zeros of $P$ on the $p$th roots of unity are precisely the frequencies where $\widehat f(k)=P(\zeta_p^{-k})/p$ vanishes, under the bijection $k\mapsto\zeta_p^{-k}$. There are at most $s-1$ such roots. This is a count of distinct roots on that finite set. [Tao, arXiv v6, p. 5](https://arxiv.org/pdf/math/0308286v6#page=5)

**The actual Chapter 5 averages [Lean, read].** In P6 the host is $G=E_0\times H$, where $E_0=C_2\times C_2$. The identity $\mathbf 1_{\Phi^c}=(1-\mathrm{ch}_C)/2$ makes the two averaged colour coefficients $+1/2$ and $-1/2$. The counting sum in `colour_sum` gives $+|\Phi|$ and $-|\Phi|$. In the nontrivial-character term of `ch_balance`, the second coefficient multiplies $-a\ell(\mathrm{ch}_C)$ and division by $|\Phi|$ yields $+a\ell(\mathrm{ch}_C)$. The inertia calculation averages the positive phase on $h+I$ with factor $1/|I|$. Its character sum uses the conjugated phase at the spatial point $g$ and divisor $|\Phi|=|G|/2$, giving $2\,\mathbf 1_{h+I}(g)/|I|$. The atom calculation in `sum_A` uses a counting sum over $A_0$ and keeps exactly the characters trivial on that subgroup. These exact identities use character orthogonality. The prime-order theorem is classical background for the companion. [Chapter 5, character balance](05-the-square-root-barrier-core-gm.md#prime-to-character-fourier-identity) · [Chapter 5, atom subgroup](05-the-square-root-barrier-core-gm.md#atom-subgroup-average) · [Declaration map](../sources/SOURCES.md#prime-cyclic-fourier-uncertainty-sources)

**Classical attribution.** Terence Tao's *An uncertainty principle for cyclic groups of prime order*, *Mathematical Research Letters* **12** (2005), 121–127, gives the additive theorem and exact-support converse. In the author preprint arXiv:math/0308286v6 (22 July 2004), see Theorem 1.1 on p. 2, the cyclotomic reduction and Chebotarev's lemma on pp. 3–4, and the restriction argument and converse on pp. 4–5. Tao credits Nikolai Chebotarev with the 1926 minor theorem and records independent discoveries of the support inequality by András Biró and Roy Meshulam in the note on p. 2. The proof here uses the same integer Vandermonde quotient as Tao, computing its value by a binomial coefficient extraction. [Author preprint v6](https://arxiv.org/abs/math/0308286v6) · [Journal record](https://doi.org/10.4310/MRL.2005.v12.n1.a11)
