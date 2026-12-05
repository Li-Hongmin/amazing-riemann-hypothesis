# 13.4.54 The Amitsur–Levitzki standard matrix identity

The [matrix Fourier decomposition](13-complex-group-algebra-and-matrix-fourier.md) turns multiplication in the complex group algebra of a finite group into multiplication in full matrix blocks. What identities hold in one block? Matrices can fail to commute even in dimension two, but alternating sufficiently long products always gives zero. The first two sizes show what the cancellation means.

## Two small sizes

Write $[A,B]=AB-BA$. For $n=1$ the matrices are scalars and the degree-two standard expression is $ab-ba=0$.

For $n=2$, the degree-four expression is
$$
\begin{aligned}
s_4(A,B,C,D)={}&[A,B][C,D]+[C,D][A,B]\\
&-[A,C][B,D]-[B,D][A,C]\\
&+[A,D][B,C]+[B,C][A,D].
\end{aligned}
$$
Indeed, partition the 24 words by the unordered pairing of their first two and last two letters. The three pairings have representatives $ABCD$, $ACBD$ and $ADBC$, with signs $+,-,+$. Reversing a pair changes the sign, and exchanging the two pairs preserves it. Expanding the six products gives exactly these words.

Take the ordered basis $A=E_{11}$, $B=E_{12}$, $C=E_{22}$, $D=E_{21}$, where $E_{ij}$ has a single $1$ in position $(i,j)$. Use $E_{ij}E_{k\ell}=\delta_{jk}E_{i\ell}$. A surviving word must traverse both directed edges $1\to2$ and $2\to1$, and take each loop at its own vertex. Its cyclic order must therefore be $ABCD$. The four nonzero words, with signs attached, give
$$
ABCD-BCDA+CDAB-DABC=E_{11}-E_{11}+E_{22}-E_{22}=0.
$$
An alternating multilinear expression on four inputs from a four-dimensional space is determined by its value on an ordered basis. Expanding each input in that basis kills all terms with a repeated basis vector. The remaining terms are signed copies of this calculation. This proves $s_4=0$ for arbitrary $2\times2$ matrices by hand.

For the three inputs $A,B,C$, the only nonzero product among the six orders is $ABC=E_{12}$. The edge $1\to2$ must lie between the loop at $1$ and the loop at $2$. Hence $s_3(E_{11},E_{12},E_{22})=E_{12}$. Also $AB=E_{12}$ and $BA=0$. The four-input identity is cancellation among ordered products, and these inputs still exhibit noncommutativity.

## The standard polynomial

Let $F$ be a field of characteristic zero. In the free associative $F$-algebra, the **standard polynomial** of degree $k\ge1$ is
$$
s_k(x_1,\ldots,x_k)=\sum_{\sigma\in S_k}\operatorname{sgn}(\sigma)
x_{\sigma(1)}\cdots x_{\sigma(k)}.
$$
Here $S_k$ is the group of permutations of $1,\ldots,k$. Each word uses every variable exactly once, so evaluation in any associative $F$-algebra is multilinear. Transposing two argument labels reindexes the terms and multiplies all signs by $-1$. If two inputs coincide, terms pair with opposite signs. The expression is therefore alternating. It is a polynomial identity of an algebra if all its evaluations there are zero.

**Theorem (Amitsur–Levitzki) [Expository].** For $n\ge1$ and all $A_1,\ldots,A_{2n}\in M_n(F)$,
$$
s_{2n}(A_1,\ldots,A_{2n})=0.
$$

The proof below expands Rosset’s exterior-algebra argument in characteristic zero. We construct the signs explicitly and prove the matrix Newton relation over the commutative ring where it is needed. [Rosset, pp. 187–188](https://doi.org/10.1007/BF02756797)

## Exterior variables and the even square

**Lemma 1.** An exterior algebra is graded-commutative. The square of a matrix of degree-one entries has coefficients in its commutative even part.

Let $m=2n$. Construct the Grassmann algebra $E$ as the $F$-vector space with basis $e_S$ for subsets $S\subseteq\{1,\ldots,m\}$. Define multiplication bilinearly by
$$
e_Se_T=
\begin{cases}
0 & S\cap T\ne\varnothing,\\
(-1)^{N(S,T)}e_{S\cup T} & S\cap T=\varnothing,
\end{cases}
\qquad
N(S,T)=\#\{(s,t)\in S\times T:s>t\}.
$$
The identity is $e_{\varnothing}$. In a triple product, if two of the three sets intersect, both parenthesizations give zero. For pairwise disjoint $S,T,U$, both parenthesizations have sign exponent $N(S,T)+N(S,U)+N(T,U)$. This proves associativity. Set $e_i=e_{\{i\}}$. Then $e_i^2=0$ and $e_ie_j=-e_je_i$ for $i\ne j$. For $i_1<\cdots<i_r$ the product $e_{i_1}\cdots e_{i_r}$ is the basis element for that subset. In particular $e_1\cdots e_m$ is nonzero. Equivalently this is the algebra on the $e_i$ with the indicated relations. Those relations reduce every word to zero or a signed ordered monomial, and the subset model shows that the ordered monomials are independent.

Grade $E$ by $\deg(e_S)=|S|$. For disjoint subsets, $N(S,T)+N(T,S)=|S||T|$. The product is zero in either order if they intersect. By bilinearity, homogeneous elements of degrees $r,s$ thus obey $uv=(-1)^{rs}vu$. In particular, degree-one elements anticommute, and the even part
$$
R=\bigoplus_{d\text{ even}}E^d
$$
is a commutative unital $F$-subalgebra contained in the center of $E$.

Embed $M_n(F)$ in $M_n(E)$ and form $X=\sum_{i=1}^{m}e_i A_i$. A scalar matrix with entry $e_i$ commutes with every matrix over $F$, since $F$ is central in $E$. Distributing and pairing the two orders of each pair of distinct indices gives
$$
Y=X^2=\sum_{1\le i<j\le m}e_ie_j[A_i,A_j].
$$
All entries of $Y$ have degree two. Thus $Y$ belongs to $M_n(R)$, where its entries commute with one another. The ordinary determinant and characteristic polynomial below are formed over $R$ for $Y$.

## Why the even traces vanish

**Lemma 2.** For the matrix $X$ constructed above, $\operatorname{tr}(X^{2j})=0$ for every $j\ge1$.

For matrices over $E$ use the trace only as the sum of diagonal entries. If $x_{ab}$ denotes the degree-one entry of $X$ in row $a$, column $b$, then for every $j\ge1$, writing $r=2j$ gives
$$
\operatorname{tr}(X^r)=
\sum_{a_1,\ldots,a_r=1}^{n}
x_{a_1a_2}x_{a_2a_3}\cdots x_{a_ra_1}.
$$
Move the first factor past the other $r-1$ factors. Each swap of two odd entries gives a minus sign, so the resulting sign is $(-1)^{r-1}=-1$. The rotated word is the summand with labels $(a_2,\ldots,a_r,a_1)$, and this rotation is a bijection on all index tuples. Consequently $\operatorname{tr}(X^r)=-\operatorname{tr}(X^r)$, including when some entries or indices repeat. The scalar $2$ is invertible in $E$, so this trace is zero. Associativity gives $Y^j=X^{2j}$. Since $R$ embeds in $E$, we obtain $\operatorname{tr}(Y^j)=0$ in $R$.

## Newton identities over a commutative ring

**Lemma 3.** The coefficients of $\det(I-zB)$ and the traces of the powers of $B$ satisfy the following Newton recurrence over any commutative ring.

For a commutative ring $C$ and $B\in M_n(C)$, set
$$
D(z)=\det(I-zB)=\sum_{k=0}^n c_k z^k,
\qquad p_j=\operatorname{tr}(B^j),\qquad c_0=1.
$$
Expanding the determinant shows that $\det(tI-B)=t^n+c_1t^{n-1}+\cdots+c_n$. Equivalently, factor $t$ from each row in the Laurent polynomial ring and compare coefficients in $t^n D(t^{-1})$.

Here is the matrix form of the Newton identities, valid even when $C$ has zero divisors. Put $H=I-zB$. Differentiating the determinant's permutation sum replaces one row at a time by its derivative. Expanding each such term along the replaced row gives $D'(z)=\operatorname{tr}(\operatorname{adj}(H)H')$. The adjugate is the transpose of the cofactor matrix, with the empty minor assigned determinant $1$. The products $\operatorname{adj}(H)H$ and $H\operatorname{adj}(H)$ both equal $D(z)I$. On the diagonal this is cofactor expansion, and off the diagonal it is expansion of a determinant with a duplicated column or row.

In $M_n(C[[z]])$ the geometric series $\sum_{r\ge0}z^r B^r$ is a two-sided inverse of $H$. Multiplying by $I-zB$ cancels all positive-degree coefficients. Thus $\operatorname{adj}(H)=D(z)H^{-1}$. Substituting $H'=-B$ gives
$$
D'(z)=-D(z)\sum_{j\ge1}p_j z^{j-1}.
$$
Comparing the coefficient of $z^{k-1}$ gives the Newton relation
$$
k c_k=-\sum_{j=1}^{k}c_{k-j}p_j
\qquad (1\le k\le n).
$$
Take $C=R$ and $B=Y$. Every trace on the right is zero. Each $k$ from $1$ through $n$ has a reciprocal in the characteristic-zero field $F$, and hence in $R$. It follows that all $c_1,\ldots,c_n$ vanish and $\det(tI-Y)=t^n$.

## Cayley–Hamilton and the top coefficient

For completeness, Cayley–Hamilton over any commutative ring $C$ follows from the same cofactor identity. Write $\operatorname{adj}(tI-B)=\sum_{r=0}^{n-1}D_r t^r$ with $D_r\in M_n(C)$. Then
$$
\det(tI-B)I
=\operatorname{adj}(tI-B)(tI-B)
=\sum_{r=0}^{n-1}(D_r t^{r+1}-D_r B t^r).
$$
On matrix polynomials apply the additive map $\sum M_rt^r\mapsto\sum M_r B^r$ with powers on the right. Each pair on the right maps to $D_r B^{r+1}-D_r B B^r=0$. The left maps to the characteristic polynomial evaluated at $B$. This argument uses the stated additive map and the displayed factorization. Applying it in $M_n(R)$ to $Y$ yields $Y^n=0$, and in $M_n(E)$ this says $X^{2n}=0$.

Expanding $X^{2n}$ gives one term $e_{i_1}\cdots e_{i_{2n}}A_{i_1}\cdots A_{i_{2n}}$ for each index tuple. If an index repeats, move the repeated generators adjacent and use $e_i^2=0$. A tuple with distinct indices is a permutation $\sigma$ of $1,\ldots,2n$. Sorting its generators contributes the inversion sign $\operatorname{sgn}(\sigma)$. The matrix factors keep their order, so
$$
0=X^{2n}=e_1\cdots e_{2n}\,s_{2n}(A_1,\ldots,A_{2n}).
$$
In each entry take the coefficient of the basis element $e_{\{1,\ldots,2n\}}$. This proves the theorem.

## The preceding standard polynomial and matrix blocks

In $M_n(F)$ evaluate $s_{2n-1}$ on the ordered list
$$
E_{11},E_{12},E_{22},E_{23},E_{33},\ldots,E_{n-1,n},E_{nn},
$$
understood as $E_{11}$ for $n=1$. A nonzero word must follow a walk along the edges of the matrix units. The inter-vertex edges only go from $i$ to $i+1$. To use them all the walk must start at $1$. At each vertex it must take the loop before leaving, since it cannot return, and it must finish with the loop at $n$. Exactly the given order survives and its product is $E_{1n}$ with a positive sign. This proves nonvanishing for the preceding **standard** polynomial. A classification of arbitrary polynomial identities is outside this argument.

Grouping the permutation sum by its first argument gives
$$
s_{k+1}(A_1,\ldots,A_{k+1})
=\sum_{i=1}^{k+1}(-1)^{i-1} A_i\,
s_k(A_1,\ldots,A_{i-1},A_{i+1},\ldots,A_{k+1}).
$$
The sign accounts for moving label $i$ into first position. Thus if $s_k$ is an identity, all subsequent standard polynomials are identities. Together with the matrix-unit evaluation, this identifies $2n$ as the first degree of a standard identity on $M_n(F)$.

For a representation of dimension $d\ge1$ over $F$, the linear extension of the group action to the group algebra takes values in $M_d(F)$ after choosing a basis. Every $2d$ elements of its image satisfy the standard identity. For a finite group over $\mathbb C$, the [Fourier decomposition](13-complex-group-algebra-and-matrix-fourier.md) identifies the whole group algebra with the product of the matrix algebras of the irreducibles. If $d$ is the largest irreducible dimension, the identity $s_{2d}=0$ holds in every block by the recurrence and hence in the product. A block of size $d$ carries the matrix-unit evaluation above. Putting zero in the other blocks gives $s_{2d-1}\ne0$ in the group algebra.

## Scope and source reading

Amitsur and Levitzki's theorem also holds over arbitrary commutative coefficient rings, including in positive characteristic [Paper]. The characteristic-zero derivation here divides by positive integers in the Newton step. [Amitsur and Levitzki, Theorem 1](https://doi.org/10.1090/S0002-9939-1950-0036751-9) · [Rosset, p. 187, item (i)](https://doi.org/10.1007/BF02756797)

The source ledger records the pinned exterior, trace, determinant, Newton and Cayley–Hamilton bodies, including the distinction between symmetric-polynomial Newton identities in Mathlib and the matrix derivation above. It also records actual trace and Cayley–Hamilton calls on representations and separately credits the external ATLAS formalization. The standard identity is classical matrix-algebra background for P16. [Source map and reading limits](../sources/amitsur-levitzki-source-map.md)
