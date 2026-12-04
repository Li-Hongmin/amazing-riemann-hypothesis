# Polynomial resultants and discriminants

**Motivation.** When do two polynomials describe disjoint groups of roots? When does a single polynomial have a repeated root? A determinant in the coefficients answers both questions over a field. Over a coefficient ring it also gives an explicit polynomial combination and a unit test. That unit is the input needed when lifting coprime factors or inverting the Jacobian of their coefficient equations. [Chapter 6, §6.4.17.1](06-stepanovs-method-and-multiplicity.md#64171-from-adic-completeness-to-a-local-norm-solution) · [Chapter 12, universal coprime factors](12-galois-representations-and-local-langlands.md#the-universal-coprime-factorization-ring-and-its-residue-points)

## Three calculations to set the sign

**Example 1. A monic quadratic.** For $f=X^2+bX+c$, the columns $f',Xf',f$ in increasing powers of $X$ give
$$
\operatorname{Res}_{2,1}(f,f')=
\det\begin{pmatrix}b&0&c\\2&b&b\\0&2&1\end{pmatrix}
=b(b-2b)+4c=4c-b^2.
$$
The discriminant is $b^2-4c$, since the degree-two sign is $-1$. For $X^2-3X+2$ the resultant is $-1$ and the discriminant is $1=(1-2)^2$. In characteristic $2$ the same matrix uses the original bound $1$ on the now constant derivative $b$.

**Example 2. A monic cubic.** In $R[X]/(X^3+pX+q)$ we have $X^3=-pX-q$ and $X^4=-pX^2-qX$. The products of $3X^2+p$ with $1,X,X^2$ have columns
$$
\begin{pmatrix}
p&-3q&0\\
0&-2p&-3q\\
3&0&-2p
\end{pmatrix}.
$$
Expansion in the first row gives $4p^3+27q^2$. The quotient determinant formula below identifies this with $\operatorname{Res}_{3,2}(f,f')$. The degree-three sign is also $-1$, so the discriminant is $-4p^3-27q^2$. For $X^3-2$ the two values are $108$ and $-108$.

**Example 3. A nonmonic sign and leading coefficient.** For $f=2X^2+X+1$ the columns $f',Xf',f$ give
$$
\operatorname{Res}_{2,1}(f,f')=
\det\begin{pmatrix}1&0&1\\4&1&1\\0&4&2\end{pmatrix}
=(2-4)+16=14.
$$
The discriminant over $\mathbb Q$ is $-14/2=-7$, also the value of the normalized determinant over $\mathbb Z$. To see the sign under interchange, take $u=2X+1$ and $v=X-1$. Then $\operatorname{Res}(u,v)=(-1)(2)-1=-3$ and $\operatorname{Res}(v,u)=3$. Root evaluation for the first order gives $2v(-1/2)=-3$.

## The fixed Sylvester determinant

**Definition.** Let $R$ be a commutative unital ring. For $d\geq0$ let $P_d=R[X]_{<d}$ have ordered basis $1,X,\ldots,X^{d-1}$, with $P_0=0$. Fix bounds $m,n\geq0$ such that $f$ has zero coefficients above $m$ and $g$ has zero coefficients above $n$. The condition is coefficientwise and includes zero inputs. In these bases write $S_{m,n}(f,g)$ for the matrix of
$$
P_m\oplus P_n\longrightarrow P_{m+n},\qquad (B,A)\longmapsto Bg+Af.
$$
The first $m$ columns are $g,Xg,\ldots,X^{m-1}g$, the next $n$ columns are $f,Xf,\ldots,X^{n-1}f$, and the rows read coefficients from degree zero up. Each product has zero coefficients at degree $m+n$ and above. Put $\operatorname{Res}_{m,n}(f,g)=\det S_{m,n}(f,g)$. With actual degrees we write $\operatorname{Res}(f,g)$, using natural degree zero for a zero input as in Lean. This is the fixed Mathlib convention, including the empty determinant $1$. Interchanging $f,g$ swaps the column blocks, making $mn$ crossings and giving $\operatorname{Res}_{m,n}(f,g)=(-1)^{mn}\operatorname{Res}_{n,m}(g,f)$. [Fixed definitions and sign](../sources/SOURCES.md#chapter-6-polynomial-resultants-and-discriminants)

**Lemma 1 (base change and adjugate).** For a unital map $\phi:R\to T$, write $f_T,g_T$ for the coefficient images. With the original bounds,
$$
\phi(\operatorname{Res}_{m,n}(f,g))=\operatorname{Res}_{m,n}(f_T,g_T).
$$
If $m+n>0$, there are $A\in P_n$ and $B\in P_m$ with $Af+Bg=\operatorname{Res}_{m,n}(f,g)$ as a polynomial identity with constant right side. The construction commutes with $\phi$.

**Proof.** Applying $\phi$ to the entries gives exactly the target matrix in the base-changed monomial bases. It is also the matrix of the tensor extension of the linear map. The determinant commutes with $\phi$ by the signed permutation formula. For the adjugate, $S\operatorname{adj}(S)=\det(S)I$ by cofactor expansion. Each off-diagonal entry is a determinant with a repeated row. Apply the identity to the coordinate vector of $1$ in $P_{m+n}$. The two output blocks of the adjugate give $B$ and $A$. Cofactors use only ring operations, so they commute with $\phi$ as well. When $m=n=0$ the constant vector is absent and the determinant is $1$. Both degree-bounded witnesses would have to be zero, which is impossible for this identity in a nonzero ring. Over the zero ring the identities hold with the unique scalars and coefficients.

**Example (reading the adjugate column).** For the nonmonic quadratic of Example 3, the first column of the adjugate is the list of cofactors from the first row, namely $(-2,-8,16)$. The first two coordinates give $B=-2-8X$ and the third gives $A=16$. Expanding gives $16(2X^2+X+1)+(-2-8X)(4X+1)=14$.

**Lemma 2 (padding and degree drop).** Write $[X^i]h$ for the coefficient of $X^i$ in $h$. With $f,g$ supported in the given bounds,
$$
\begin{aligned}
\operatorname{Res}_{m+1,n}(f,g)&=(-1)^n[X^n]g\,\operatorname{Res}_{m,n}(f,g),\\
\operatorname{Res}_{m,n+1}(f,g)&=[X^m]f\,\operatorname{Res}_{m,n}(f,g).
\end{aligned}
$$

**Proof.** After raising the left bound, the only possible nonzero entry of the last row is $[X^n]g$ in the new column $X^m g$. Its row and column indices start at zero and are $m+n$ and $m$, giving the sign $(-1)^n$. Deleting that row and column gives $S_{m,n}(f,g)$. After raising the right bound the only possible entry is $[X^m]f$ in the last column $X^n f$. Its cofactor has positive sign and the same minor. If both top slots vanish and both bounds are positive, the original last row is zero. When only one degree drops, iteration gives the corresponding signed power of the surviving top coefficient times the resized determinant. In particular, right padding has factor $1$ when $f$ is monic of degree $m$. If a coefficient map preserves both degrees the fixed and resized determinants coincide.

**Example 4. Reduction modulo $5$.** For $f=5X+1$ and $g=5X+2$ the matrix at $(1,1)$ is $\begin{pmatrix}2&1\\5&5\end{pmatrix}$ and its determinant is $5$. In $\mathbb F_5$ this fixed determinant is $0$ because the last row is zero. Recomputing for the two nonzero constants at $(0,0)$ gives $1$. For a one-sided drop, take $f=5X+2$ and $g=3X+1$. The integer determinant is $5-6=-1$, reducing to $4$. The resized determinant for $2$ and $3X+1$ is $2$. The factor relating them is $-3$, the signed surviving top coefficient.

## Coprimality over fields and multiplication over rings

**Lemma 3 (field criterion).** For polynomials over a field $K$ with at least one input nonzero, the resultant at the natural degrees is nonzero exactly when $f$ and $g$ generate $K[X]$. Equivalently they have no common root in an algebraic closure.

**Proof.** First take both inputs nonzero and $m+n>0$. If the determinant is nonzero, divide the adjugate identity by it to obtain $Af+Bg=1$. Conversely, if $Uf+Vg=1$ and $Af+Bg=0$ in the degree bounds, then $B=BUf+BVg$ is divisible by $f$. Since $B\in P_m$ and $f$ has degree $m$, this forces $B=0$. Now $Af=0$ forces $A=0$. The square map has trivial kernel and nonzero determinant. If both inputs are nonzero constants, they generate the unit ideal and the determinant is $1$. If exactly one input is zero, the other generates the unit ideal precisely when it is a nonzero constant. That is also when the determinant is $1$. For positive degree of the other input the matrix is a positive-dimensional zero matrix. Two zero inputs at natural degrees give the exceptional empty determinant $1$.

A Bézout identity rules out a common root by evaluation. If no such identity exists, the Euclidean algorithm gives a nonconstant greatest common divisor, which has a root in an algebraic closure. This proves the geometric formulation in the stated cases.

**Lemma 4 (multiplication in the monic quotient).** Suppose $f$ is monic of degree $m$, and $g$ has degree at most $n$. Let $Q=R[X]/(f)$ and let $M_g:Q\to Q$ be multiplication by the class of $g$. Then
$$
\operatorname{Res}_{m,n}(f,g)=\det_R M_g.
$$
Consequently the resultant is a unit exactly when $Af+Bg=1$ for some $A,B\in R[X]$.

**Proof.** Division by $f$ exists because subtracting a leading monomial times $f$ removes the highest term without dividing its coefficient. It is unique because the leading coefficient of a nonzero multiple $fq$ is the leading coefficient of $q$. Thus $Q$ has basis $1,X,\ldots,X^{m-1}$. On the codomain of the Sylvester map, the inverse to taking remainder and quotient is
$$
P_m\oplus P_n\longrightarrow P_{m+n},\qquad(r,q)\longmapsto r+fq.
$$
The columns $1,\ldots,X^{m-1},f,Xf,\ldots,X^{n-1}f$ have leading coefficient $1$ in successive degrees, giving a triangular matrix of determinant $1$. In the remainder and quotient coordinates the map is
$$
(B,A)\longmapsto\bigl(M_g B,\ \operatorname{quo}_f(Bg)+A\bigr).
$$
Its diagonal blocks are $M_g$ and $I_n$, proving the identity. For $m=0$ we have $f=1$, $Q=0$ and determinant $1$. Over the zero ring each side has its unique scalar value.

A square matrix over $R$ is invertible exactly when its determinant is a unit, by multiplicativity and the adjugate. If $M_g$ is invertible, the preimage of $1$ gives an inverse to $g$ in $Q$ and hence a Bézout identity. Conversely such an identity makes the class of $g$ invertible in $Q$. This also works when the quotient is zero.

**Remark (zero divisors).** Over $R=\mathbb Z/6\mathbb Z$, take $f=X$ and $g=X+2$. The resultant $2$ is nonzero and is a zero divisor. A Bézout identity would give $2B(0)=1$, which is impossible. The polynomials have no common root even in a ring containing $R$ injectively, since their difference is the nonzero scalar $2$. They have a common root in the residue field $\mathbb F_2$. For a monic first input the ring criterion is invertibility, equivalently nonvanishing in every maximal residue field. Indeed, a nonunit generates a proper ideal and hence lies in some maximal ideal. Lemmas 1–4 identify the fibers with vanishing resultant as exactly those with a common root in an algebraic closure of the fiber field.

## Root products with multiplicities

**Lemma 5 (split formula).** For $f,g\in K[X]$ with $K$ a field and $g$ of degree at most $n$, suppose $f$ is monic and splits in an extension $L/K$ as $\prod_{i=1}^m(X-\alpha_i)$. Then in $L$
$$
\operatorname{Res}_{m,n}(f,g)=\prod_{i=1}^m g(\alpha_i).
$$
The list repeats each root according to its multiplicity. For nonzero $f$ of degree $m$ with leading coefficient $a$ the right side acquires the factor $a^n$. If also $g=b\prod_{j=1}^n(X-\beta_j)$ has actual degree $n$, this gives
$$
\operatorname{Res}(f,g)=a^n b^m\prod_{i=1}^m\prod_{j=1}^n(\alpha_i-\beta_j).
$$

**Proof.** Work in $L$ using Lemma 1. For monic $f$, put $p_i=\prod_{j=1}^{i}(X-\alpha_j)$ for $0\leq i\leq m$, so $p_0=1$ and $p_m=f$. The classes of $p_0,\ldots,p_{m-1}$ form a basis of $L[X]/(f)$ since they are monic of successive degrees. Multiplication by $X$ is triangular with diagonal $\alpha_1,\ldots,\alpha_m$, because $Xp_i=p_{i+1}+\alpha_{i+1}p_i$ and $p_m=0$ in the quotient. A polynomial in that matrix is triangular with diagonal $g(\alpha_i)$. Take its determinant and apply Lemma 4. The basis works when roots coincide because it depends only on the successive leading terms. It gives the empty product for $f=1$. For general $f$ replace it by $a^{-1}f$. Scaling back multiplies the $n$ columns in the $f$ block by $a$, giving $a^n$ even when the degree of $g$ is smaller than the bound $n$. Evaluating the split product for $g$ gives the two-list formula.

## The discriminant and repeated roots

**Definition and lemma (remove one leading coefficient).** Let $f$ have positive degree $d$ and leading coefficient $a$. Write $N=d(d-1)/2$. In $S_{d-1,d}(f',f)$ the last row is $a$ times the row with a $1$ at column $d-2$ if $d\geq2$, a $d$ at column $2d-2$, and zeros elsewhere, with indices starting at zero. Only the highest shift in each nonempty block can reach the last row. Define $\operatorname{Disc}(f)$ as $(-1)^N$ times the determinant after replacing the last row by the stated row. This gives a polynomial in the coefficient slots for each prescribed positive degree. At the actual degree it is Mathlib's <code>Polynomial.discr</code>. Over a field,
$$
\operatorname{Disc}(f)=
(-1)^N a^{-1}\operatorname{Res}_{d,d-1}(f,f')
=a^{2d-2}\prod_{i<j}(\alpha_i-\alpha_j)^2.
$$

**Proof.** Swapping the blocks between $S_{d-1,d}(f',f)$ and $S_{d,d-1}(f,f')$ has sign $(-1)^{d(d-1)}=1$. The coefficient of $X^{d-1}$ in $f'$ is $da$ in every characteristic. Multilinearity in the last row gives the ring identity
$$
\operatorname{Res}_{d,d-1}(f,f')=(-1)^N a\operatorname{Disc}(f).
$$
The replacement row is specified directly, including when $a$ is a zero divisor. When specializing the normalized matrix keep the slot $d$ fixed. Recomputing from the new actual degree after a drop can give a different discriminant.

In a field $a$ is invertible. For each listed root, the product rule gives $f'(\alpha_i)=a\prod_{j\ne i}(\alpha_i-\alpha_j)$, including when roots coincide. In Lemma 5 at bound $d-1$ on $f'$, the resultant gives $a^{d-1}$ and the $d$ evaluations give another $a^d$. Normalization removes one $a$. Each unordered pair contributes $(\alpha_i-\alpha_j)(\alpha_j-\alpha_i)$, so the sign $(-1)^N$ cancels the normalization sign. In degree one the replacement row is the single entry $1$, giving discriminant $1$. We also set the discriminant of a constant to $1$ and use the resultant identity only in positive degree.

**Corollary (the geometric squarefree criterion).** For any field $K$ and any $f$ of positive degree, the following are equivalent.

- $\operatorname{Disc}(f)\ne0$.
- $\operatorname{Res}_{d,d-1}(f,f')\ne0$.
- $\gcd(f,f')=1$ up to units.
- All roots in an algebraic closure are simple.

**Proof.** The leading coefficient is a unit in $K$ and stays nonzero in a splitting field. The two discriminant formulas give the first, second and fourth equivalences. For the third, if $e$ is the natural degree of $f'$, then Lemma 2 gives
$$
\operatorname{Res}_{d,d-1}(f,f')=
a^{d-1-e}\operatorname{Res}_{d,e}(f,f').
$$
This covers $f'=0$ with $e=0$. The factor $a^{d-1-e}$ is a unit, so Lemma 3 applies to the resized determinant. Directly, factoring $f=(X-\alpha)h$ in the splitting field gives $f'(\alpha)=h(\alpha)$, which vanishes exactly when $\alpha$ occurs again.

**Remark (positive characteristic and the meaning of squarefree).** In characteristic $p>0$, $f'=0$ exactly when all nonconstant exponents with nonzero coefficient are multiples of $p$. Over an algebraic closure each coefficient has a $p$-th root, so then $f$ is a $p$-th power there. For example $X^3-2$ becomes $(X+1)^3$ over $\mathbb F_3$. Its derivative vanishes and its discriminant is $-108\bmod 3=0$. A drop in the derivative degree can also preserve separability. In characteristic $2$, $X^2+X+1$ has derivative $1$ and fixed resultant $1$.

A polynomial can have no repeated irreducible factor in $K[X]$ and still have a repeated root over an algebraic closure. In $\mathbb F_p(t)[X]$, $X^p-t$ is irreducible by Eisenstein at $t$ in $\mathbb F_p[t]$, yet over the algebraic closure it is $(X-t^{1/p})^p$. The corollary detects geometric squarefreeness, also called separability. Over a perfect field each irreducible is separable, and different irreducibles cannot share a root by Bézout, so the two meanings of squarefree agree.

## Where the resultant is consumed

**The unit that the factorization ring needs.** In the Chapter 12 presentation let $F,G$ be the ordered monic factors of degrees $m,n$. In the coefficient convention above its previously established Jacobian is $\Delta=(-1)^{m+n}\operatorname{Res}_{m,n}(F,G)$. In the localization $\Delta$ is a unit, so the two actual factors have a Bézout identity by Lemma 4. Conversely a proposed ordered coprime factorization defines a map on the coefficient ring. Its resultant is a unit by Lemma 4, so the map extends and sends $1/\Delta$ to the inverse of the image of $\Delta$. Nonvanishing alone cannot supply this inverse. For the Chapter 12 pair $F=X+6,\ G=X^2+7X+8$, the determinant is $G(-6)=2$, a unit over $\mathbb Z_5$, and $\Delta=-2$. [Chapter 12, the existing Jacobian proof and localization](12-galois-representations-and-local-langlands.md#the-universal-coprime-factorization-ring-and-its-residue-points)

In the pinned source <code>isCoprime_factor₁_factor₂</code> uses unit-to-coprime after mapping the resultant to the localization. The inverse of <code>homEquiv</code> uses coprime-to-unit when it invokes <code>liftAlgHom</code>. The residue point is consumed by the étale wrapper on the actual factors of the annihilator $X\operatorname{minpoly}(s)$. The Bézout relation produces the projector at the original separator $s$. In the complete-DVR argument the same residue determinant is a field unit, so the bounded coefficient correction map is invertible. [Pinned call sites](../sources/SOURCES.md#chapter-6-polynomial-resultants-and-discriminants) · [Complete-DVR coefficient corrections](COMPLETE_DVR_COPRIME_FACTOR_HENSEL_TEXTBOOK_EN.md)

**Fixed sizes in two archive calls.** In A2, the residue-coprimality proof behind <code>UpperTheory.V.Ws.phiRigid</code> allows the second polynomial to drop degree modulo the maximal ideal. It uses right padding with factor $1$ because the first input stays monic. Evaluation of the resulting Bézout identity at $M$ inverts the geometric sum, so $M^m=1$ forces $M=1$. The characteristic-polynomial test in <code>OmDense.lean</code> uses size $(d,d)$ even though the derivative has degree at most $d-1$ for $d>0$. Fixed sizes make coefficient reduction commute with the test, and monicity makes the padded test equivalent to separability over the fraction field. [Pinned A2 calls](../sources/SOURCES.md#chapter-6-polynomial-resultants-and-discriminants)

**Source note.** This is a classical derivation [Expository]. The fixed pin contains the Sylvester matrix, coefficient map, adjugate, field criterion, split products and signed derivative identity [Lean, read]. The quotient-determinant identity, its triangular proof with repeated roots, and the assembled discriminant formula and imperfect-field boundary are textbook proofs. For an independent account of the classical determinant and leading-coefficient normalization see Parrilo, Lecture 6, pp. 1–2. [Declaration and literature register](../sources/SOURCES.md#chapter-6-polynomial-resultants-and-discriminants) · [MIT OpenCourseWare](https://ocw.mit.edu/courses/6-972-algebraic-techniques-and-semidefinite-optimization-spring-2006/resources/lecture_06/)
