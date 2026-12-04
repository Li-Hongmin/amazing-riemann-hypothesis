# Noetherianity of finite-variable Tate algebras

**Classical textbook companion.**

In the [one-variable ideal theorem](IDEALS_IN_THE_ONE_VARIABLE_TATE_ALGEBRA_TEXTBOOK_EN.md), minimizing the last index that attains the Gauss norm gives a principal generator. With several variables we can still use division by one element to reduce the problem. The remainder space now has coefficients in a smaller Tate algebra. To use that space we first need a change of coordinates that puts a chosen nonzero element of the ideal into a form suitable for division.

Two calculations guide the argument. The relation $Y^2=X$ should reduce every series to an even part and an odd part, written $a(X)+Yb(X)$. The ideal $(X,Y)$, on the other hand, has two independent linear terms at the origin. The first example illustrates the finite free module that makes induction possible. The second shows why the conclusion is finite generation in place of principality.

## Restricted series and regrouping

**Definition.** Fix a field $K$ complete for a real-valued nonarchimedean absolute value $|\cdot|$, which may be trivial. For a multi-index $\alpha=(\alpha_1,\ldots,\alpha_n)\in\mathbb N^n$ write $t^\alpha=\prod_i t_i^{\alpha_i}$. Set
$$
T_n=K\langle t_1,\ldots,t_n\rangle
=\left\{\sum_{\alpha\in\mathbb N^n} a_\alpha t^\alpha:
     \text{for each }\epsilon>0,\ \{\alpha:|a_\alpha|\ge\epsilon\}\text{ is finite}\right\},
\qquad
\|f\|=\sup_\alpha|a_\alpha|.
$$
For $n=0$ the index set consists of the empty multi-index and $T_0=K$. The norm is zero at the zero series. For a nonzero series, choose any nonzero coefficient. Only finitely many coefficient norms are at least that large, so the supremum is a positive maximum. For finite $n$, the restriction is equivalent to $|a_\alpha|\to0$ as the total degree $\alpha_1+\cdots+\alpha_n$ tends to infinity.

**Lemma (completeness of the coefficient model).** Let $A$ be a commutative unital complete normed ring with $\|1\|=1$, the strong triangle inequality and $\|ab\|\le\|a\|\|b\|$. Over $A$, the same restriction on coefficient families on $\mathbb N^m$ defines a complete normed ring with the Gauss norm. Polynomials over $A$ are dense. If $A$ is a normed $K$-algebra with $\|\lambda a\|=|\lambda|\|a\|$, the new ring has the same scalar norm property.

**Proof.** Addition and the strong triangle inequality follow coefficientwise. The product coefficient at $\gamma$ is the finite sum $\sum_{\alpha+\beta=\gamma}a_\alpha b_\beta$. Its norm is bounded by the product of the two Gauss norms. To prove decay, fix $\epsilon>0$ and choose finite sets $E,F$ outside which $\|a_\alpha\|<\epsilon/\max(1,\|b\|)$ and $\|b_\beta\|<\epsilon/\max(1,\|a\|)$, respectively. For $\gamma$ outside the finite set $E+F$, every summand has a factor outside its chosen set and has norm less than $\epsilon$. The strong triangle inequality proves the restriction on the product. The ring identities follow from the finite coefficient sums, and the product bound gives continuity of multiplication. Scalar norms are obtained by taking suprema.

Every Gauss-Cauchy sequence converges coefficientwise by completeness of $A$. Given $\epsilon>0$, any two sufficiently late terms are at Gauss distance at most $\epsilon/2$. Passing to the coefficient limits with one of those terms fixed gives the same bound uniformly in the index. Outside a finite set that fixed term also has coefficients of norm less than $\epsilon/2$, so the limit has coefficient norms less than $\epsilon$ there. This proves that the limit is restricted, and the uniform bound gives Gauss convergence. Keeping only the finitely many coefficients above any fixed positive threshold approximates the series by polynomials. In one variable, truncation through degree $N$ does so as $N\to\infty$. $\square$

**Lemma (last-variable regrouping).** For $n\ge1$, put $A=T_{n-1}$, write $t'=(t_1,\ldots,t_{n-1})$, and put $Y=t_n$. The map
$$
 \sum_{\beta,j}a_{\beta,j}(t')^\beta Y^j
 \ \longmapsto\ \sum_{j\ge0}b_jY^j,\qquad
 b_j=\sum_\beta a_{\beta,j}(t')^\beta,
$$
is an isometric Banach $A$-algebra isomorphism with $A\langle Y\rangle=\{\sum_j b_jY^j:\ b_j\in A,\ \|b_j\|\to0\}$.

**Proof.** Restriction of the original family implies restriction on each slice at fixed $j$. If $\|b_j\|\ge\epsilon>0$, the maximum in that slice is attained, so some $|a_{\beta,j}|\ge\epsilon$. There are only finitely many such $j$. Conversely, for a sequence of restricted slices with $\|b_j\|\to0$, only finitely many slices can contribute coefficients of norm at least $\epsilon$, with finitely many in each. Reading the slice coefficients gives the inverse, and both norms equal $\sup_{\beta,j}|a_{\beta,j}|$. The map fixes $A$, is additive and respects multiplication. Indeed the $\beta$ coefficient of the $j$-th product coefficient is the sum over $i+k=j$ and $\mu+\nu=\beta$ of the products of the two scalar coefficients at $(\mu,i)$ and $(\nu,k)$. These are exactly the summands of the original multivariable Cauchy product. Both sums are finite for these fixed indices. Completeness on each side follows from the preceding lemma, and the isometry gives continuity in both directions. $\square$

**Lemma (last maximizing index).** For a nonzero restricted series $v=\sum_j v_jY^j$ over a ring $A$ as above, let $d(v)$ be the largest $j$ with $\|v_j\|=\|v\|$. If the norm of $A$ is multiplicative, then for nonzero $v,w$
$$
 \|vw\|=\|v\|\|w\|,\qquad d(vw)=d(v)+d(w).
$$

**Proof.** At degree $d(v)+d(w)$ the term $v_{d(v)}w_{d(w)}$ has norm $\|v\|\|w\|$. Every other pair of indices at that degree has one index greater than the corresponding last maximizing index and hence strictly smaller product norm. A finite sum with a unique strictly largest term has the norm of that term, by applying the strong triangle inequality to the sum and then to the largest term expressed as the sum minus the other terms. At every larger degree all terms have strictly smaller norm. This proves the claim, including that the product is nonzero. Starting from the multiplicative absolute value of $K=T_0$, regrouping and this lemma give multiplicativity of the Gauss norm on every $T_n$. $\square$

**Remark (formal series).** The same Cauchy sums define the formal series ring, with arbitrary coefficient families. The formal identity $(1-Y)\sum_{j\ge0}Y^j=1$ uses a series whose coefficients all have norm one. In the restricted ring, partial sums converge in the Gauss norm precisely when the coefficient tails go to zero. Formal regrouping gives an algebraic isomorphism of formal series rings. The two-way decay check above is what restricts regrouping to an isometric isomorphism of the analytic rings. The [formal-series Noetherianity theorem in Chapter 11](11-the-window-bound-vwin.md#formal-power-series-noetherian) uses the variable-adic recursion for prime ideals. When the absolute value is trivial the restriction makes $T_n$ exactly the polynomial ring.

## Making a series distinguished in the last variable

**Definition.** In $A\langle Y\rangle$ for $A=T_{n-1}$, a series $g=\sum_j b_jY^j$ is *distinguished of degree* $d$ if $b_d$ is a unit of $A$, $\|b_d\|=\|g\|$, and $\|\sum_{j>d} b_jY^j\|<\|g\|$. Thus $d=d(g)$. Since $A$ has a multiplicative norm, $\|b_d^{-1}\|=\|g\|^{-1}$. Dividing by $b_d$ gives a normalized divisor with coefficient $1$ at $d$, all coefficients of norm at most one, and tail of norm less than one.

**Lemma (triangular change of coordinates).** For every nonzero $f\in T_n$ with $n\ge1$, one polynomial substitution
$$
 \sigma(t_i)=t_i+Y^{w_i}\quad (1\le i<n),\qquad \sigma(Y)=Y,
$$
with positive integers $w_i$, extends to an isometric $K$-algebra automorphism of $T_n$ for which $\sigma(f)$ is distinguished in $Y$.

**Proof.** On polynomials, sending each variable to an element of Gauss norm at most one gives a contraction. Each monomial image has norm at most one by submultiplicativity and the sum is bounded by the largest coefficient norm. Both the given polynomial map and the map with minus signs are contractions. They extend by polynomial density and completeness, and the extensions preserve products by continuity. The two composites are the identity on polynomials, since $Y$ is fixed, and hence everywhere. The two contraction inequalities now give equality of norms.

Write $f=\sum_\alpha a_\alpha t^\alpha$ and $M=\|f\|>0$. The set $S=\{\alpha:|a_\alpha|=M\}$ is finite and nonempty. Choose an integer $B\ge2$ strictly greater than every coordinate occurring in $S$. Use $w_i=B^i$ for $1\le i<n$ and define
$$
 W(\alpha)=\alpha_n+\sum_{i=1}^{n-1}w_i\alpha_i .
$$
The residues modulo $B$ recover $\alpha_n$, then division by $B$ and repetition recover $\alpha_1,\ldots,\alpha_{n-1}$. Thus $W$ is injective on $S$. Let $\alpha^{(0)}$ be its unique maximizer on $S$ and $d=W(\alpha^{(0)})$.

For each monomial with index in $S$, the top power of $Y$ after substitution is $Y^{W(\alpha)}$ with coefficient $1$. It is obtained by taking the $Y^{w_i}$ summand in every factor. Any choice of a $t_i$ lowers the power of $Y$. Thus after substituting in the finite sum supported on $S$, the $Y^d$ coefficient is the scalar $a_{\alpha^{(0)}}$ and all higher coefficients vanish. The complementary series $e$ has norm strictly less than $M$: it is zero or has an attained positive maximum among the remaining coefficients. Isometry gives $\|\sigma(e)\|=\|e\|<M$, uniformly in every coefficient of every $Y$-degree, even though arbitrarily high powers can come from this tail.

Write the full coefficient at $Y^d$ as $b_d=a_{\alpha^{(0)}}+u$ with $\|u\|<M$. It is invertible in $A$. The geometric series in $-u/a_{\alpha^{(0)}}$ converges by completeness and yields the inverse of $1+u/a_{\alpha^{(0)}}$, which is then multiplied by $a_{\alpha^{(0)}}^{-1}$. In detail, the norms of its terms tend to zero, and every finite tail sum has norm bounded by its largest term. Multiplication of partial sums by $1+u/a_{\alpha^{(0)}}$ and passage to the limit gives the inverse identity. The coefficient $b_d$ has norm $M$ by strict dominance, and the entire tail above $d$ has norm at most $\|e\|$. These are the distinguished conditions. The empty substitution for $n=1$ and the possibility $d=0$ are included. $\square$

## Division over the smaller Tate algebra

**Theorem (Weierstrass division).** Let $g$ be distinguished of degree $d$ in $A\langle Y\rangle$ with $A=T_{n-1}$. Let $V_d$ be the $A$-module of polynomials in $Y$ of degree less than $d$, including zero, so $V_0=\{0\}$. Every $f\in A\langle Y\rangle$ has a unique expression
$$
 f=qg+r,\qquad q\in A\langle Y\rangle,\quad r\in V_d,\qquad
 \|f\|=\max(\|g\|\|q\|,\|r\|).
$$

**Proof.** Put $G=b_d^{-1}g=p+h$ where $p$ is the truncation through degree $d$. The polynomial $p$ is monic with all coefficients of norm at most one. Put $c=\|h\|<1$. Long division by $p$ in $A[Y]$ works over this coefficient ring because at each step on a polynomial of degree $m\ge d$ we subtract its leading coefficient times $Y^{m-d}p$. This cancels the leading term without division in $A$. The degree drops, and the norm cannot increase. Each quotient term and the final remainder are bounded by the input norm. Uniqueness on polynomials follows because the product of any nonzero polynomial with a monic polynomial of degree $d$ has degree at least $d$, by its uncancelled leading term. This also proves $A$-linearity of the two polynomial operators $Q_p,R_p$.

The target of $R_p$, namely $V_d$, is closed since every coefficient projection is contractive and $V_d$ is defined by vanishing of all coefficients at degrees at least $d$. Apply $Q_p,R_p$ to polynomial truncations of the input. The norm bounds on differences and completeness give limits in $A\langle Y\rangle$ and $V_d$. These are the unique continuous $A$-linear extensions, with both operator norms at most one. Taking limits gives $F=(Q_pF)p+R_pF$.

Start with $F_0=f$. For $m\ge0$ put
$$
 q_m=Q_pF_m,\qquad r_m=R_pF_m,\qquad F_{m+1}=-q_mh.
$$
Then $F_m=q_mG+r_m+F_{m+1}$ and
$$
 \|F_{m+1}\|\le c\|F_m\|,\qquad \|q_m\|,\|r_m\|\le c^m\|f\|.
$$
Use $c^0=1$, including $c=0$. The strong triangle inequality and completeness give $Q=\sum_m q_m$ and $r=\sum_m r_m$ with $r\in V_d$. For $N\ge1$, each partial sum through index $N-1$ differs from its limit by at most $c^N\|f\|$. The telescoping error is $F_N$, with the same bound. Thus $f=QG+r$ and $q=b_d^{-1}Q$. The error bound for the corresponding partial sum for $q$ is $c^N\|f\|/\|g\|$. If $h=0$, the first pass gives the entire division.

For any $q\ne0$, the product $qg$ has norm $\|q\|\|g\|$ and a coefficient of that norm at degree $d(q)+d$, by the last-index lemma over the multiplicatively normed $A$. The remainder has zero coefficient there. If $\|r\|\le\|q\|\|g\|$, this coefficient gives the lower bound for the norm identity. If $\|r\|>\|q\|\|g\|$, strict dominance of $r$ gives the equality. The case $q=0$ is immediate from the expression. Applying the identity to the difference of two expressions for $f$ gives uniqueness, which also gives $A$-linearity of division by $g$. When $d=0$, the same proof gives remainder zero and the normalized polynomial part is $1$. $\square$

**Corollary (preparation and the finite free quotient).** For the same $g$, the quotient $A\langle Y\rangle/(g)$ is a free $A$-module of rank $d$ with basis the classes of $1,Y,\ldots,Y^{d-1}$ if $d>0$. There is a unique monic polynomial $P\in A[Y]$ of degree $d$ with coefficients of norm at most one that generates $(g)$.

**Proof.** Remainder is an $A$-linear map onto $V_d$, with kernel $(g)$ by the division identity and uniqueness. It is the identity on $V_d$. This gives the asserted basis and gives the zero module when $d=0$.

For preparation, divide $Y^d$ by $G$ and write $Y^d=QG+r$. The first polynomial quotient is $1$, so $\|Q-1\|\le c<1$. The geometric series makes $Q$ a unit. Hence $P=Y^d-r=QG$ generates $(g)$, is monic, and has all lower coefficients of norm at most one by the division estimate. If another such polynomial generates $(g)$, then $Y^d-P'$ is a remainder of $Y^d$ modulo $g$ of degree less than $d$, so uniqueness gives $P'=P$. In degree zero this construction gives $P=1$. $\square$

## Induction on the number of variables

**Theorem.** For every finite $n\ge0$, the ring $T_n$ is Noetherian, meaning that each of its algebraic ideals is finitely generated.

**Proof.** The base $T_0=K$ is a field. Assume that $A=T_{n-1}$ is Noetherian. We use the fact that every submodule of $A^d$ is finitely generated for finite $d$. To prove it, induct on $d$ from $A^0=0$. The projection of a submodule $L\subset A^d$ onto its last coordinate is an ideal of $A$. Choose finitely many generators of this ideal and a lift in $L$ of each. The kernel is a submodule of $A^{d-1}$ with finitely many generators by induction. Subtracting a linear combination of the chosen lifts puts each element of $L$ in the kernel, so the two finite lists together generate $L$.

The zero ideal of $T_n$ has the empty generating set. For an ideal $I\ne0$, pick a nonzero $f\in I$, and let $\sigma$ be the automorphism that makes $g=\sigma(f)$ distinguished. Put $J=\sigma(I)$, so $(g)\subseteq J$. By the quotient corollary, $J/(g)$ is an $A$-submodule of a free $A$-module of finite rank $d$. Choose finitely many $A$-generators and lift them to $h_1,\ldots,h_s\in J$. For any $h\in J$ there are $a_i\in A$ with $h-\sum_i a_i h_i\in(g)$. Hence $g,h_1,\ldots,h_s$ generate $J$ as an ideal of $T_n$. Applying $\sigma^{-1}$ gives generators of $I$. For $d=0$ the quotient module is zero and $g$ alone generates $J=T_n$. $\square$

## Two examples in two variables

**The rank-two remainder for $Y^2-X$.** In $K\langle X\rangle\langle Y\rangle$, the polynomial $Y^2-X$ is monic distinguished of degree two with zero tail. For $f=\sum_j b_j(X)Y^j$, its remainder is
$$
 r(X,Y)=
 \sum_{m\ge0} b_{2m}(X)X^m
 +Y\sum_{m\ge0} b_{2m+1}(X)X^m .
$$
For polynomials in $Y$ this follows from $Y^{2m}\equiv X^m$ and $Y^{2m+1}\equiv YX^m$. For the series, both sums converge in $K\langle X\rangle$, since $\|X^m\|=1$ and $\|b_j\|\to0$. The remainder operator is continuous by the division estimate, so truncation gives the displayed formula. For instance $Y^5+XY^2$ has remainder $X^2(1+Y)$, with quotient $Y^3+XY+X$ by direct multiplication. The classes of $1,Y$ are independent over $K\langle X\rangle$ by uniqueness. The product of two remainders is represented by $(a+Yb)(c+Ye)\equiv ac+Xbe+Y(ae+bc)$, so the multiplication on the rank-two module remembers $Y^2=X$.

For a nonpolynomial input over $\mathbb Q_3$, take $f=(1-3Y)^{-1}=\sum_{j\ge0}3^jY^j$. The even and odd sums give $r=(1+3Y)/(1-9X)$. Both denominators are units by geometric series. Multiplication by $(1-3Y)(1-9X)$ gives $f-r=9(Y^2-X)/((1-3Y)(1-9X))$, in agreement with exact division.

**The ideal $(X,Y)$ needs two generators.** The one-variable companion already detects this by the degree-one terms. We can identify the entire quotient that records those terms. [Degree-one obstruction](IDEALS_IN_THE_ONE_VARIABLE_TATE_ALGEBRA_TEXTBOOK_EN.md#remarks-on-scope-and-sources)

Set $D=K\langle X,Y\rangle$ and $\mathfrak m=(X,Y)$. Every series with zero constant term is in $\mathfrak m$: factor out $X$ from terms with positive $X$-exponent and $Y$ from the remaining terms, whose $Y$-exponents are positive. The resulting coefficient families remain restricted because these index shifts are injective on their respective subsets. Hence $D/\mathfrak m=K$. Every element of $\mathfrak m^2$ has all terms of total degree below two equal to zero, by the product coefficient formula. Conversely, a series whose terms all have total degree at least two can be split into terms with $X$-exponent at least two, terms with $X$-exponent exactly one, and terms with $X$-exponent zero. Factor out $X^2,XY,Y^2$, respectively. The index shifts again preserve restriction, so the series lies in $\mathfrak m^2$. Consequently $\mathfrak m/\mathfrak m^2$ has $K$-basis the classes of $X,Y$. If $\mathfrak m=(u)$, each element is $hu$ and has class $h(0,0)[u]$, since $h-h(0,0)\in\mathfrak m$. The quotient would have dimension at most one, contradicting the two independent classes.

## Sources and the three kinds of series

The argument extends the [published one-variable truncation and correction proof](WEIERSTRASS_DIVISION_AND_PREPARATION_ON_THE_CLOSED_DISC_TEXTBOOK_EN.md). Kedlaya gives distinction, division and preparation in Theorem 3, pp. 3–5, and proves the analytic Hilbert basis theorem in Proposition 4, p. 5. Here the finite free quotient supplies the entire ideal induction over the smaller ring. [Kedlaya's Tate algebra notes](https://kskedlaya.org/18.727/tate-algebras.pdf) · [Source register](../sources/SOURCES.md#finite-variable-tate-noether-sources)

The A2 Breuil–Kisin disc starts with the localization $W[[u]][1/\ell]$ of a formal Witt coefficient series ring. It completes that ring for a gauge with weights determined by $\ell$ and a radius $0<\rho<1$. The coefficient theorem takes values in the completed localized Witt coefficient ring and gives decay of $\|a_j\|\rho^j$. In particular the formal series $\sum_{j\ge0}u^j$ from $W[[u]]$ has coefficients of norm one there, with decay supplied by $\rho^j$. The archive proves its weighted product formula and supplies division by the specified Eisenstein polynomial, with a power of $\ell$ clearing the denominators of the remainder. In the radius-one induction here the coefficient ring is $T_{n-1}$ itself, the coefficients decay in that ring's unweighted Gauss norm, and the divisor becomes distinguished by the explicit substitution. These classical proofs concern the Tate algebras defined above. The archive's calls retain their specific period-comparison data. [Chapter 6 reading guide](06-period-comparison-reading-guide.md) · [Fixed declarations, proofs and consumers](../sources/SOURCES.md#finite-variable-tate-noether-sources)

The next companion applies the finite free remainder to prime quotients and recovers evaluation maps from the resulting finite residue fields. [The affinoid weak Nullstellensatz and points of the closed polydisc](AFFINOID_WEAK_NULLSTELLENSATZ_TEXTBOOK_EN.md)
