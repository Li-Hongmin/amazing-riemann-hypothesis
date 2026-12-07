# Affine matrix points from maximal ideals

## Motivation

A fiber of a polynomial map on matrices is given by equations in the entries of one unknown matrix. Once its equation ideal is proper, a maximal ideal containing it supplies a quotient field. To get a complex solution, the structure map from $\mathbb C$ to that field must be an isomorphism. Its inverse sends all the coordinate classes back to $\mathbb C$ at once. This is the step used in [Closed images of generating invariants](13-closed-images-of-generating-invariants.md) and in [Separating a matrix coset by invariants](13-separating-a-matrix-coset-by-invariants.md).

## Two calculations by hand [Expository]

### Four coordinates in one residue field

Let $P=\mathbb C[a,b,c,d]$, with the variables arranged by rows, and let $I=(a-1,b-2,c,d-1)$. In $P/I$ the four coordinate classes are $1,2,0,1$. Conversely, evaluation at these four constants kills each generator of $I$ and fixes constants. Successive monic divisions in $a,b,c,d$ give a sum of multiples of $a-1,b-2,c,d-1$ and the constant remainder $f(1,2,0,1)$. This proves that evaluation has kernel $I$ and induces the inverse of the structure map $\mathbb C\to P/I$.

The quotient has one maximal ideal, $(0)$, which pulls back to $I$. In the other direction, the corresponding point is
$$
Y=\begin{pmatrix}1&2\\0&1\end{pmatrix}.
$$
Its determinant is $1\cdot1-2\cdot0=1$, and $ad-bc-1=(a-1)d+(d-1)-bc$ lies in $I$. Evaluating every equation at the same matrix amounts to taking the same quotient map on every polynomial. Since $I$ is maximal, its radical is $I$ itself.

### One point and nonzero nilpotents

Put $P=\mathbb C[x,y]$, $J=(x^2,y^3)$ and $B=P/J$. The six classes
$$
1,\quad \bar y,\quad \bar y^2,\quad \bar x,\quad \bar x\bar y,\quad \bar x\bar y^2
$$
form a basis. The ideal $J$ is spanned by monomials divisible by $x^2$ or $y^3$, and every other monomial occurs in the displayed list. Thus $\bar x,\bar y^2$ are nonzero while $\bar x^2=\bar y^3=0$. Even $\bar x\bar y^2$ is nonzero and has square zero. If $\mathfrak n=(\bar x,\bar y)$, then $\mathfrak n^4=0$ by degree and $\mathfrak n^3\ne0$ by the class $\bar x\bar y^2$. A class with nonzero constant term $c$ is a unit. Write it as $c(1+h)$ with $h\in\mathfrak n$ and use inverse $c^{-1}(1-h+h^2-h^3)$. The quotient by $\mathfrak n$ is $\mathbb C$, so $\mathfrak n$ is the unique maximal ideal.

On complex points $x^2=y^3=0$ forces $(x,y)=(0,0)$. The point's evaluation kernel in $P$ is $(x,y)$, which is also $\sqrt J$, since $J\subset(x,y)$ and both variables have powers in $J$. In $B$ that kernel becomes $\mathfrak n$. Replacing $J$ by $(x,y)$ preserves the point and kills the five nonconstant basis classes. The original quotient retains their nilpotent information.

## Definitions

Let $k$ be a field, $E$ a finite index set, $P=k[X_e\mid e\in E]$, and $I$ an ideal of $P$. We use commutative rings and unital maps. The residue field at a maximal ideal $\mathfrak n$ of $B=P/I$ is $B/\mathfrak n$ with structure map $k\to B\to B/\mathfrak n$.

Write $\operatorname{ev}_u(f)=f(u)$ for evaluation at $u\in k^E$. The zero locus $V_k(I)$ is the set of $u$ for which $\operatorname{ev}_u(I)=0$. For $S\subseteq k^E$, let $\mathcal I_k(S)$ be the ideal of polynomials vanishing on all of $S$. It is the intersection of the evaluation kernels for $u\in S$, with the whole ring as the empty intersection. The radical $\sqrt I$ consists of the $f$ with $f^m\in I$ for some positive integer $m$.

## Lemmas and proofs

### Finite-type fields over a Jacobson base [Expository]

The full argument below comes from [Chapter 12, §12.4.4](12-galois-representations-and-local-langlands.md#why-finite-type-fields-over-jacobson-rings-are-finite). It gives the algebra behind Mathlib's integral constant map, including both inductions on the number of variables.

**Definitions.** All rings below are commutative with identity, and maps preserve identity. For an ideal $I$ of $A$ write $J_A(I)$ for the intersection of all maximal ideals of $A$ containing $I$. The ring $A$ is *Jacobson* if $J_A(P)=P$ for every prime ideal $P$. This is equivalent to $J_A(I)=I$ for every radical ideal $I$, since a radical ideal is the intersection of the primes above it, and each maximal ideal is prime. In particular, a Jacobson domain has $J_A(0)=0$. A field is Jacobson because its only prime is already maximal. The Jacobson condition passes to quotients by the correspondence of ideals above the kernel. A *Noetherian* ring satisfies the ascending chain condition on ideals. We will use the intersection property of maximal ideals throughout.

For a map $A\to B$, an element of $B$ is *integral over $A$* if it satisfies a monic polynomial with coefficients mapped from $A$. The map is integral if every element does. An $A$-algebra $B$ is *of finite type* if finitely many elements generate it using addition and multiplication over $A$. It is *finite over $A$* if finitely many elements span it using $A$-linear combinations. Denote by $A_a=A[1/a]$ the localization at $1,a,a^2,\ldots$.

**Lemma A (the principal localization and integral extension steps) [Expository].** If $A$ is Jacobson, then $A_a$ is Jacobson and every maximal ideal of $A_a$ contracts to a maximal ideal of $A$ avoiding $a$. An integral algebra over a Jacobson ring is Jacobson.

*Proof.* Primes of $A_a$ correspond to primes of $A$ avoiding $a$. For such a prime $P$ and any $b\notin P$, the product $ab$ is outside $P$, so there is a maximal ideal $\mathfrak m\supseteq P$ avoiding $ab$. Then $\mathfrak m$ avoids $a$ and $b$, and its extension to $A_a$ is maximal because the localization of $A/\mathfrak m$ at the image of $a$ is the same field. This separates any fraction $b/a^k$ outside $PA_a$ from $PA_a$ by a maximal ideal above it. Equivalently, if $b$ lies in all maximal ideals above $P$ that avoid $a$, then $ab$ lies in every maximal ideal above $P$, so $ab\in P$ and $b\in P$. Taking $P$ to be the contraction of a maximal ideal of $A_a$, one such $\mathfrak m$ extends to that maximal ideal by maximality. Its contraction is $\mathfrak m$. If $A_a$ is the zero ring there are no prime ideals to check.

For $A\to B$ integral and $Q$ prime in $B$, pass to the integral inclusion $D=A/(Q\cap A)\subseteq E=B/Q$ of domains. The ring $D$ is Jacobson. For any maximal ideal of $D$, lying over gives a prime of $E$ over it, and that prime is maximal. Indeed its quotient is a domain integral over a field, hence a field: after choosing a monic equation of smallest degree for a nonzero element, its constant coefficient is nonzero and the equation gives an inverse. Therefore the contraction of $J_E(0)$ to $D$ is zero. Every nonzero ideal of $E$ meets $D$ nontrivially: a nonzero element $z$ of the ideal satisfies a monic equation over $D$ of smallest degree, with nonzero constant coefficient because $E$ is a domain. That coefficient lies in $zE$. It follows that $J_E(0)=0$, and the quotient correspondence gives $J_B(Q)=Q$. The [lying-over proof](12-galois-representations-and-local-langlands.md#how-an-integral-map-lifts-a-prescribed-prime) supplies the prime over the specified maximal ideal. The other field criterion used below is its elementary converse for an integral inclusion $D\subseteq E$ with $E$ a field. For any $0\ne a\in D$, a monic equation of degree $d$ for $a^{-1}$, multiplied by $a^{d-1}$, expresses $a^{-1}$ in $D$. Thus $D$ is a field. $\square$

**Lemma B (the leading coefficient) [Expository].** Let $P$ be a prime of $R[X]$, write $R_0=R/(P\cap R)$ and $B=R[X]/P$, and let $\phi:R_0\hookrightarrow B$ be induced by the constant map. If $p\in P$ has nonzero image $\bar p$ in $R_0[X]$, let $a$ be the leading coefficient of $\bar p$. Then $(R_0)_a\to B_{\phi(a)}$ is integral.

*Proof.* Reduce the coefficients before choosing the leading coefficient. The degree might fall in the quotient, and the surviving leading coefficient must be nonzero. In this case $\bar p$ cannot be a nonzero constant, since evaluation at the class $t$ of $X$ gives $\bar p(t)=0$ and $R_0\hookrightarrow B$ is injective. After localization, $a^{-1}\bar p$ is a monic equation for $t$. Every numerator in $B$ is a polynomial in $t$ over the image of $R_0$. The ring $B_{\phi(a)}$ is generated by $t$ over $(R_0)_a$, since all allowed denominators come from that base. In the source proof, the images of constants are integral by their linear equations, and the images of all polynomials lie in the subring generated by those constants and $t$. Integral elements form a subring. Explicitly, if a numerator satisfies a monic equation of degree $d$ with coefficients $c_i$ and the denominator is the image of a base unit $s$, the fraction satisfies the monic equation with coefficients $c_i/s^{d-i}$. This is the unit rescaling used in the proof after presenting a localization element as a fraction. $\square$

**Lemma C (returning maximal ideals from the localization) [Expository].** Suppose $A\hookrightarrow B$ is an inclusion of domains, $A$ is Jacobson, $a\in A$ is nonzero, and $A_a\to B_a$ is integral, where the second localization inverts the image of $a$. Then $J_B(0)=0$.

*Proof.* Let $N$ be maximal in $B_a$ and let $n=N\cap B$. By integrality, $N\cap A_a$ is maximal, by the field criterion of Lemma A applied to the residue inclusion. By the principal localization part of Lemma A, $m=n\cap A$ is maximal in $A$. There is a commutative square of induced maps with top row $A/m\to B/n$ and bottom row $A_a/(N\cap A_a)\to B_a/N$. The left vertical map is an isomorphism: $a$ is nonzero in the field $A/m$, and fractions reduce by multiplying by its inverse. The right vertical map is injective by the definition of $n$. The bottom map is integral by reduction of the monic equations. Thus the composite from $A/m$ to $B_a/N$ is integral. For an element of $B/n$, a monic equation for its image under the injection remains valid in $B/n$. Consequently $B/n$ is a domain integral over the field $A/m$, so is a field and $n$ is maximal in $B$.

Lemma A also makes $A_a$ Jacobson and then $B_a$ Jacobson. The latter is a domain because $B$ is a domain and $a$ has nonzero image. Therefore $J_{B_a}(0)=0$. Any element of $J_B(0)$ belongs to every contraction $n$ just considered. Its image in $B_a$ is zero, and the localization map is injective, giving the result. $\square$

**Proposition D (Jacobson polynomial rings) [Expository].** For every ring $R$, the ring $R[X]$ is Jacobson if and only if $R$ is Jacobson. In particular, for a Jacobson ring $R$ and any finite set of variables $\sigma$, the ring $R[X_i\mid i\in\sigma]$ is Jacobson.

*Proof.* Suppose $R$ is Jacobson. For a prime $P$ in $R[X]$, let $R_0=R/(P\cap R)$ and let $Q$ be the image of $P$ under coefficient reduction to $R_0[X]$. This is the source's passage to the range of constants in $R[X]/P$. The kernel consists of polynomials all of whose coefficients belong to $P\cap R$, so the kernel is contained in $P$. Every polynomial in the target lifts coefficient by coefficient. Thus $Q$ is prime and $R[X]/P\cong R_0[X]/Q$. The contraction of $Q$ to $R_0$ is zero: a constant in $Q$ lifts to a constant whose class in $R[X]/P$ is zero. In particular $R_0$ is a Jacobson domain.

If $Q=0$, we show $J_{R_0[X]}(0)=0$ by testing coefficients at maximal ideals $\mathfrak m$ of $R_0$. Over the residue field $k=R_0/\mathfrak m$ the radical $J_{k[X]}(0)$ is zero. Indeed, if $g\in J_{k[X]}(0)$ then $1-Xg$ is a unit: a maximal ideal containing it would contain both $Xg$ and $1-Xg$, hence $1$. For $g\ne0$, the degree of $1-Xg$ is positive and it cannot be a unit in $k[X]$. Now an element of $J_{R_0[X]}(0)$ has image in $J_{k[X]}(0)$ because inverse images of maximal ideals under a surjection are maximal. All its coefficients therefore lie in every $\mathfrak m$, and hence are zero. This argument works over finite residue fields as well.

If $Q\ne0$, select a nonzero polynomial in $Q$. Its leading coefficient in $R_0$ is nonzero, and it has positive degree since $Q$ contains no nonzero constants. Apply Lemma B to $Q$ over $R_0$ and Lemma C to $R_0\hookrightarrow R_0[X]/Q$. This gives $J_{R_0[X]/Q}(0)=0$ in the second case. Either way the quotient correspondence gives $J_{R[X]}(P)=P$. For the converse use the surjection evaluating $X$ at $1$. For the finite-variable assertion, no variables gives $R$, and adjoining one more variable identifies the ring with $S[X]$ where $S$ is the previous polynomial ring. Apply the one-variable result and transport along the resulting isomorphism. In Lean the induction uses <code>finSuccEquiv</code> and an arbitrary finite index type is renamed to <code>Fin n</code>. $\square$

**Lemma E (maximal ideals and constants in one variable) [Expository].** If $S$ is Jacobson and $P$ is maximal in $S[X]$, then $P\cap S$ is maximal in $S$ and the map $S\to S[X]/P$ is integral.

*Proof.* Pass as in Proposition D to $A=S/(P\cap S)$ and a maximal ideal $Q$ in $A[X]$ contracting to zero in $A$. Write $F=A[X]/Q$. The induced inclusion $A\hookrightarrow F$ has domain a nonzero Jacobson ring. The ideal $Q$ is nonzero, because $A[X]$ is not a field ($X$ is a nonunit). Choose $0\ne p\in Q$. With $a$ its leading coefficient, Lemma B gives the integral inclusion $A_a\hookrightarrow F_a$. Since $a$ has nonzero image in the field $F$, the localization $F_a$ is canonically $F$. The field criterion of Lemma A makes $A_a$ a field. Its maximal ideal $(0)$ contracts to $(0)$ in $A$, by injectivity of localization of the domain, and that contraction is maximal by Lemma A. Thus $A$ is a field and $P\cap S$ is maximal. In particular $A\to A_a$ is an isomorphism as well. The integral inclusion $A_a\to F_a$ therefore gives integrality of $A\to F$. The quotient $S\to A$ is surjective and hence integral, or one can lift the coefficients of each monic equation over $A$ to $S$. This proves the assertion. The source first proves the contraction with zero constant kernel, calls it to discharge the localization of $A$ in its integrality proof, and afterwards recovers general maximal contraction from the integral quotient map. $\square$

**Lemma F (the induction on maximal quotients) [Expository].** For every Jacobson ring $R$, every $n\ge0$ and every maximal ideal $P$ of $R[X_1,\ldots,X_n]$, the structural map from $R$ to the quotient by $P$ is integral.

*Proof.* With no variables the structural map is surjective, and any element in its image satisfies a monic linear equation. For the induction step, let $S=R[X_1,\ldots,X_n]$, let $v:S[X]\xrightarrow{\sim}T$ be the $R$-algebra isomorphism to the next polynomial ring, and let $P$ be maximal in $T$. Put $Q=v^{-1}(P)$, which is maximal in $S[X]$, and $Q'=Q\cap S$. The structural map to $T/P$ factors as
$$
R\longrightarrow S/Q'\longrightarrow S[X]/Q\xrightarrow{\sim}T/P.
$$
Proposition D supplies the Jacobson property of $S$. Lemma E gives maximality of $Q'$ and integrality of the middle map, which is obtained by descending the constant map to the quotient by its kernel. The induction hypothesis now makes the first map integral. The last map is an $R$-algebra isomorphism induced by $v$, so the displayed composite agrees with the structural map on every $r\in R$. Transitivity of integrality proves the step. This is <code>MvPolynomial.aux_IH</code>. It applies to any commutative $R$-algebras $S,T$ with the displayed isomorphism, provided $S$ is Jacobson and the stated induction hypothesis holds for all its maximal quotients. Proposition D supplies the Jacobson instance. The induction hypothesis on all maximal quotients of $S$ comes from the preceding case of Lemma F. $\square$

**Theorem G (finite-type fields) [Expository].** Let $R$ be a Jacobson ring and let $L$ be a field with a specified $R$-algebra structure. If $L$ is of finite type over $R$, then $L$ is a finite $R$-module.

*Proof.* Choose algebra generators $b_1,\ldots,b_n$. Sending $X_i$ to $b_i$ defines a surjective $R$-algebra map from the polynomial ring to $L$. Its kernel $P$ is maximal because the target is a field. The map on constants agrees with the given structural map, so Lemma F makes $R\to L$ integral through the quotient identification. In Mathlib the presentation can start with any finite index type, and the surjection is renamed along a bijection with <code>Fin n</code> before taking its kernel.

For each $i$ choose a monic equation of degree $d_i\ge1$ for $b_i$ over $R$. Its coefficient of degree $d_i$ is $1$, so $b_i^{d_i}$ is an $R$-linear combination of lower powers. For $e\ge d_i$, multiply this equation by $b_i^{e-d_i}$ to express $b_i^e$ in lower exponents. Induction on $e$ reduces all powers. Commutativity permits this in every coordinate of each monomial, so the finitely many products $\prod_i b_i^{e_i}$ with $0\le e_i<d_i$ span $L$ as an $R$-module. For $n=0$ the empty product gives the single generator $1$. This is the finite family of integral generators used by <code>Algebra.IsIntegral.finite</code>. The same power reduction proves the spanning assertion in any commutative algebra generated by such a family. For the zero algebra the spanning assertion is automatic. In the general library the theorem delegates to <code>fg_adjoin_of_finite</code>. The general integral-closure, determinant-trick and transitivity interfaces are recorded in the source ledger. $\square$


A field is Jacobson, so Theorem G gives the finite residue extension over a field base. The original sources compare the leading-coefficient argument with Zariski's field-base proof. Stacks derives the Jacobson-base theorem from the field-base Nullstellensatz. [Zariski, §§1–2, pp. 363–366](https://www.math.uwaterloo.ca/~moraru/NullstellensatzZariski.pdf) · [Stacks, principal localization](https://stacks.math.columbia.edu/tag/00G6) · [Stacks, finite-type fields](https://stacks.math.columbia.edu/tag/0CY7) · [Stacks, finite-type algebras](https://stacks.math.columbia.edu/tag/00GB)

### The normalization route and the structure map [Expository]

[Chapter 6's Tsen companion](06-tsen-rational-function-field.md#why-a-surplus-of-homogeneous-unknowns-suffices) uses a second route to the same residue-field conclusion. Here is the argument from the [Noether normalization companion](NOETHER_NORMALIZATION_TEXTBOOK_EN.md), followed by its use for fields.

#### 1. Powers, finite towers, and integral towers

If $c$ satisfies a monic relation of degree $N\ge 1$ over $R$, expressing $c^N$ in lower powers and multiplying by further powers gives, by induction on the exponent,
$$
R[c]=R+Rc+\cdots+Rc^{N-1}.
$$
In a tower $R\subseteq B\subseteq C$, suppose $b_1,\ldots,b_r$ span $B$ over $R$ and $c_1,\ldots,c_s$ span $C$ over $B$. Expanding each coefficient $\beta_j\in B$ of a sum $\sum_j\beta_jc_j$ in the $b_i$ shows that the products $b_i c_j$ span $C$ over $R$. In particular, an algebra generated by finitely many integral elements is finite. Adjoin them one at a time, use their original monic equations over each enlarged coefficient ring, and apply the product rule for spanning lists.

Conversely, suppose $C$ is finite over $R$ and fix $c\in C$. For an $R$-module generating list $m_1,\ldots,m_s$, write $cm_i=\sum_j a_{ij}m_j$ with $a_{ij}\in R$. With $M=(a_{ij})$, the column $m$ of generators satisfies $(cI_s-M)m=0$. Multiplication by the adjugate shows that $\det(cI_s-M)$ kills every $m_i$. Since $1$ is in their span, the determinant is zero in $C$. The polynomial $\det(TI_s-M)$ is monic in $R[T]$. This proof of integrality works even when the generating list is dependent.

Finally, suppose $C$ is integral over $B$ and $B$ is integral over $R$. For $c\in C$, put the finitely many coefficients $\beta_i$ of one monic equation for $c$ into $B_0=R[\beta_i]$. This algebra is finite over $R$, and $B_0[c]$ is finite over $B_0$ by the power calculation. The product rule makes $B_0[c]$ finite over $R$. The determinant argument now makes $c$ integral over $R$, proving transitivity of integrality without finite generation hypotheses on the tower.

#### 2. A triangular change with a nonzero scalar leading coefficient

Let $f\in k[X_1,\ldots,X_{n-1},T]$ be nonzero, with $n\ge 1$. Write $f=\sum_{\alpha\in S}c_\alpha X_1^{\alpha_1}\cdots X_{n-1}^{\alpha_{n-1}}T^{\alpha_n}$, where $S$ is the finite set of exponent vectors of its nonzero terms. Choose an integer $b\ge 2$ larger than every exponent in $S$. Give $T$ weight one and $X_i$ weight $b^i$, and put
$$
w(\alpha)=\alpha_n+\sum_{i=1}^{n-1}\alpha_i b^i.
$$
If two such integer weights are equal, reducing modulo $b$ gives equality of the two $T$-exponents, since both lie between $0$ and $b-1$. Subtract the equal digits, divide by $b$ in the integers, and repeat. The resulting equalities recover every exponent, so the weights separate the support.

Substitute $X_i=U_i+T^{b^i}$, fixing $T$. This gives an isomorphism to $k[U_1,\ldots,U_{n-1},T]$, with inverse substitution $U_i=X_i-T^{b^i}$. Both compositions fix every variable. In the image of the monomial with exponent $\alpha$, the term of degree $w(\alpha)$ in $T$ comes from taking the highest power of $T$ in each factor. Its coefficient is one before multiplication by $c_\alpha$. Every other choice loses a positive power of $T$. Thus the unique $\alpha$ of maximal weight supplies the leading coefficient of the transformed polynomial $g(U,T)$:
$$
\deg_T g=w(\alpha),\qquad \operatorname{lc}_T(g)=c_\alpha\in k^\times.
$$
The polynomial $c_\alpha^{-1}g$ is monic and has the same zero relation under evaluation. If $f$ is nonconstant, some term has positive weight, so the monic polynomial has positive degree. When $n=1$ the substitution is the identity. The digit calculation is over the integers, independently of the characteristic of $k$.

#### 3. Proof of Noether normalization

**Theorem.** For every finitely generated domain $A$ over a field $k$, there are algebraically independent elements $y_1,\ldots,y_d$ of $A$ such that $A$ is finite over $k[y_1,\ldots,y_d]$, with $d=\operatorname{trdeg}_k\operatorname{Frac}(A)$.

**Proof.** First prove existence by induction on the length $n$ of a generating list $a_1,\ldots,a_n$. The empty list gives $A=k$. Whenever the list is algebraically independent, evaluation identifies its polynomial ring with $A$ and the module is generated by $1$. Otherwise choose a nonzero polynomial relation $f(a_1,\ldots,a_n)=0$. A nonzero constant remains nonzero in $A$, so $f$ is nonconstant.

Apply Lemma 2 with the last old variable corresponding to $a_n$. Inside $A$ set
$$
v_i=a_i-a_n^{b^i}\quad (1\le i<n),\qquad B=k[v_1,\ldots,v_{n-1}].
$$
The reverse identities $a_i=v_i+a_n^{b^i}$ give $A=B[a_n]$. With $U_i$ evaluated at $v_i$ and $T$ at $a_n$, the transformed relation evaluates to $f(a_1,\ldots,a_n)=0$. After dividing by its scalar leading coefficient, evaluate the $U_i$ to get a monic equation for $a_n$ over $B$. The degree stays positive because the leading coefficient maps to one in the nonzero ring $B$.

Lemma 1 makes $A$ finite over $B$, with spanning list $1,a_n,\ldots,a_n^{N-1}$, where $N$ is the degree of the equation. The algebra $B$ is a domain because it is a subring of $A$, and it has a displayed list of $n-1$ generators. Induction produces algebraically independent $y_1,\ldots,y_r\in B$ over which $B$ is finite. Independence persists in $A$ because $B$ embeds in $A$. The products of the two spanning lists make $A$ finite over $R=k[y_1,\ldots,y_r]$. The list length decreases at every dependent stage and the procedure stops when the current evaluation map is injective. At a dependent stage the displayed powers need only span $A$ over $B$, since other relations can give dependencies among them.

To count the surviving parameters, write $F=\operatorname{Frac}(R)=k(y_1,\ldots,y_r)$ and invert the nonzero elements of $R$ in $A$. The resulting domain $D=(R\setminus\{0\})^{-1}A$ embeds in $\operatorname{Frac}(A)$ and is spanned over $F$ by the same finite module generators. For any nonzero $z\in D$, multiplication by $z$ is an injective linear map on the finite-dimensional $F$-vector space $D$. It is therefore surjective, and some element maps to $1$. Thus $D$ is a field containing $A$ and contains every fraction of elements of $A$. Hence $D=\operatorname{Frac}(A)$. Each $z\in D$ is algebraic over $F$, by linear dependence of sufficiently many of its powers. The $y_i$ form a transcendence basis of $\operatorname{Frac}(A)$, and $r=d$. In particular if $d=0$, the algebra $A$ is itself a finite field extension of $k$.

Apply this theorem to a field $L$ of finite type over $k$. The inclusion $k[Y_1,\ldots,Y_s]\subseteq L$ is finite and therefore integral. For nonzero $a$ in the polynomial subring, the monic equation of $a^{-1}$ over that subring, multiplied by $a^{d-1}$ for an equation of degree $d$, puts $a^{-1}$ in the subring. The subring is a field, hence $s=0$ since an indeterminate is a nonunit. Thus $L$ is finite over the image of $k$. [Milne, §§6 and 8](https://www.jmilne.org/math/xnotes/CA.pdf#page=34) · [Eisenbud, §13.1](https://www.math.ens.psl.eu/~benoist/refs/Eisenbud.pdf#page=286) · [Stacks, Hilbert's Nullstellensatz](https://stacks.math.columbia.edu/tag/00FV)

Now suppose $k$ is algebraically closed. The structure map $\iota:k\to L$ is injective, since it sends $1$ to $1$ in a field. For $\lambda\in L$, finiteness gives a nonzero polynomial over $k$ that vanishes at $\lambda$. Factor it over $k$. One factor $\lambda-\iota(c)$ must vanish in the field, so $\lambda=\iota(c)$. Thus $\iota$ is bijective. For any maximal ideal $\mathfrak n$ in a finite-type $k$-algebra $B$, the quotient $L=B/\mathfrak n$ satisfies these hypotheses, because the images of the original generators generate the quotient. The inverse of this particular structure map is the unique $k$-algebra map $L\to k$. For $k=\mathbb C$, the residue map has target the original coefficient field and fixes all its scalars.

### The point, its evaluations, and its maximal ideal [Expository]

Assume $k$ is algebraically closed. Let $\pi:P\to B=P/I$. There are natural bijections between $V_k(I)$, the $k$-algebra maps $B\to k$, the maximal ideals of $B$, and the maximal ideals $M$ of $P$ containing $I$.

Starting with $u\in V_k(I)$, evaluation fixes constants and kills $I$, so there is a unique descended map $B\to k$, sending $\pi(f)$ to $f(u)$. It is surjective because of constants. Its kernel is maximal and pulls back to $\mathfrak m_u=\ker\operatorname{ev}_u$ in $P$. In $P$ the exact formula is
$$
\mathfrak m_u=\mathcal I_k(\{u\})=(X_e-u_e\mid e\in E).
$$
The first equality is the definition of vanishing on a singleton. The generators on the right vanish at $u$. Modulo their ideal each variable equals its assigned scalar, so every monomial and hence every polynomial equals its value at $u$. This gives the converse ideal inclusion.

Starting with $M\supseteq I$ maximal, take $\mathfrak n=M/I$. The residue map $B\to B/\mathfrak n$, followed by the inverse structure map, gives $\rho:B\to k$ with kernel $\mathfrak n$. Set $u_e=\rho(\pi(X_e))$. Evaluation at $u$ and $\rho\circ\pi$ agree on constants and every variable, so agree on every polynomial. Hence $u\in V_k(I)$ and $\mathfrak m_u=M$. Conversely any $k$-algebra map $B\to k$ is determined by its values on the variable classes. It is surjective, and its induced map from the quotient by its kernel is the inverse of the structure map. These facts give both inverse identities on points and ideals. If $I=P$, all four sets are empty. For $E$ empty, the ambient polynomial ring is $k$ and its only point has the empty tuple of coordinates.

In particular, a proper $I$ lies in a maximal $M$, and the point from $M$ solves every equation of $I$. For matrix entries use $E=\Lambda\times\Lambda$ and $Y_{ij}=u_{(i,j)}$. The inverse sends $Y$ to the function $(i,j)\mapsto Y_{ij}$. Thus $\operatorname{ev}_u(f)$ equals the matrix evaluation of $f$ at $Y$. If $I$ is generated by the differences $\Phi_j-z_j$ for generator indices $j$, then $I\subseteq M$ implies $\Phi_j(Y)=z_j$ for every $j$. Conversely these equalities imply $I\subseteq\ker\operatorname{ev}_Y$, since evaluation preserves sums and products. Both directions use the same matrix and the same evaluation on the entire polynomial ring.

### The strong zero-point principle [Expository]

Here is the full extra-variable argument used in the [Tsen companion](06-tsen-rational-function-field.md#why-a-surplus-of-homogeneous-unknowns-suffices). For $f\notin\sqrt I$ the class $\bar f\in B=P/I$ is nonnilpotent. Adjoining an inverse gives
$$
B[W]/(W\bar f-1)\cong B[1/\bar f].
$$
The class of $W$ is an inverse of $\bar f$, so the universal property of localization gives a map from the right side to the left. The map sending $W$ to $1/\bar f$ kills $W\bar f-1$ and gives the inverse on the stated generators. This algebra is nonzero, since $1=0$ in the localization would require a power of $\bar f$ to be zero in $B$. It is finite type over $k$ using the old coordinate classes and $W$. Take a maximal ideal and use its residue map to $k$. The images of the coordinate classes give a point $u\in V_k(I)$, and the image $w$ of $W$ obeys $wf(u)=1$. Thus $f$ fails to vanish at $u$. Conversely if $f^m\in I$ for $m>0$, then $f(u)^m=0$ for every $u\in V_k(I)$, and the field has no nonzero nilpotents. This proves
$$
\mathcal I_k(V_k(I))=\sqrt I=\bigcap_{u\in V_k(I)}\mathfrak m_u.
$$
The last ideal records the vanishing conditions on the whole set. The individual $\mathfrak m_u$ records one point, and $I$ records the original relations in $B$. All point evaluations on $B$ factor through $P/\sqrt I$, whose kernel from $B$ is $\sqrt I/I$, the ideal of nilpotents of $B$. For $I=P$, the equality reads $\mathcal I_k(\varnothing)=P$. [Stacks 00FV](https://stacks.math.columbia.edu/tag/00FV)

## Remarks

### What the two matrix consumers call [Lean, read]

In the fixed Mathlib source, <code>eq_vanishingIdeal_singleton_of_isMaximal</code> works over a field $k$ with points valued in an algebraically closed extension $K$. For finitely many variables, it makes the maximal quotient a field and uses the Jacobson result for the integral constant map. Algebraicity permits <code>IsAlgClosed.lift</code> into $K$. The point is the tuple of images of the variable classes. The proof identifies <code>aeval</code> with the composite from the polynomial quotient into $K$ by agreement on the variables and constants. The field map is injective and gives the asserted evaluation kernel. In the case $k=K=\mathbb C$, this lift is forced to be the inverse structure map described above. In the reverse implication of <code>isMaximal_iff_eq_vanishingIdeal_singleton</code>, the evaluation from the polynomial ring over $K$ onto $K$ is surjective by the constant polynomials.

The strong theorem in the same file uses the Jacobson intersection, with the radical equal to the intersection of the maximal ideals above $I$ in the finite-variable ring over $k$. For each of those maximal ideals it takes the point over $K$ and uses that $I$ is contained in the singleton vanishing ideal. The reverse inclusion uses prime evaluation kernels. The preceding extra-variable proof is the classical route reused from the Tsen chapter. [Pinned Mathlib proof bodies](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Nullstellensatz.lean#L96-L181)

- In <code>IsClosedImageSLUnderGeneratingInvariants.lean:59–67</code>, the proper fiber ideal is already supplied. Line 59 extends it to $M$, line 60 uses <code>eq_vanishingIdeal_singleton_of_isMaximal ℂ</code>, and line 61 forms <code>Matrix.of fun i j =&gt; x (i, j)</code>. For each generator index, line 62 places the difference in $M$. Lines 63–67 convert singleton membership to zero evaluation, simplify evaluation of the constant polynomial, and return the equality in the order required by the tuple $z$. The determinant-one equation enters downstream at lines 92–93 of the closed-image proof.
- In <code>ExistsLeftInvariantPolySeparatingCoset.lean:82–92</code>, the proper ideal in the contradiction is the sum of the two complex vanishing ideals of the group and its right coset. Line 86 uses the forward direction of <code>isMaximal_iff_eq_vanishingIdeal_singleton</code>, and line 87 makes the matrix with the same entry indexing. Lines 88–91 establish zero evaluation for every element of the sum at this one matrix. Both summands therefore vanish there. The later right-translation and group argument is the coset consumer's next step. [Pinned archive and declaration register](../sources/SOURCES.md#ch13-affine-matrix-points-sources)

### Removing hypotheses [Expository]

**Without algebraic closedness.** Take $I=(x^2+1)\subset\mathbb R[x]$. The quadratic has no real root and is irreducible. The quotient is the field $\mathbb C$ via $u+v\bar x\mapsto u+vi$ for real $u,v$. The structural map is the inclusion of real scalars and misses $i$. Thus $I$ is maximal, even though $V_{\mathbb R}(I)=\varnothing$ and its real vanishing ideal is the unit ideal. After extending scalars the ideal is $((x-i)(x+i))\subset\mathbb C[x]$, the zeros are $i$ and $-i$, and the two kernels in $\mathbb C[x]$ are $(x-i)$ and $(x+i)$. Their intersection is the ideal of their product by coprimality. The two evaluations into $\mathbb C$ from $\mathbb R[x]$ have the same real kernel $I$.

**Without finite type.** In the polynomial ring $P_\infty=\mathbb C[T,U_a\mid a\in\mathbb C]$, put $J_\infty=((T-a)U_a-1\mid a\in\mathbb C)$. The quotient is the localization of $\mathbb C[T]$ at the products of the $T-a$, by the universal property of making all these factors units. Every nonzero polynomial over $\mathbb C$ is a scalar times such a product, so this localization is the field $\mathbb C(T)$ and $J_\infty$ is maximal. If a complex point existed and its $T$ coordinate were $t$, the equation indexed by $a=t$ would read $-1=0$. In particular $V_{\mathbb C}(J_\infty)=\varnothing$ and $\sqrt{J_\infty}=J_\infty$ is proper. To see explicitly that the residue field is outside the finite-type hypothesis, take any finite list of rational functions and the product $D\ne0$ of their denominators. The algebra they generate is contained in $\mathbb C[T,1/D]$. For any $a$ outside the finite zero set of $D$, the fraction $1/(T-a)$ cannot be $F(T)/D(T)^n$: clearing denominators and evaluating at $a$ gives $D(a)^n=0$. Thus no finite list generates $\mathbb C(T)$ as a $\mathbb C$-algebra.
