# Weierstrass division and preparation on the closed unit disc

**[Expository]** In the [closed-ball root count](NONARCHIMEDEAN_CLOSED_BALL_ROOT_COUNT_TEXTBOOK_EN.md), the last coefficient to attain the Gauss maximum of a polynomial gives the number of its roots in the closed unit ball, counted with multiplicity. An infinite series with coefficients tending to zero also has a last maximizing coefficient. There is no highest term from which to begin ordinary long division. Weierstrass division restores long division by using a finite truncation and correcting its error. Weierstrass preparation then puts all the zeros on the disc into one monic polynomial.

## Two calculations to look for

Work over $\mathbb Q_3$, with $|3|=1/3$. The series $1+3T+9T^2+\cdots$ is the inverse of $1-3T$ on the closed unit disc.

- Multiply this series by $T-1$. The resulting series has a zero on the boundary at $1$, even though it has an invertible constant term in the formal series ring.
- Multiply $(1+3T^2+9T^4+\cdots)$ by $(T-1)(T-3)$. Now there is also a zero strictly inside the disc. The coefficient at degree two is $10$, whereas the polynomial carrying the two roots has leading coefficient $1$. We will calculate the division remainders and identify the prepared polynomials in both cases.

## Restricted power series and the Gauss norm

**Definition.** Let $K$ be a field complete for a real-valued nonarchimedean absolute value $|\cdot|$. Its valuation ring is $K^\circ=\{a:|a|\le1\}$, its maximal ideal is $K^{\circ\circ}=\{a:|a|<1\}$, and its residue field is $k=K^\circ/K^{\circ\circ}$. The one-variable Tate algebra is
$$
A=K\langle T\rangle=\left\{\sum_{n\ge0}a_nT^n\in K[[T]]: |a_n|\longrightarrow0\right\}.
$$
Its members are called restricted power series. We write $\|f\|=\max_n |a_n|$ for the Gauss norm, with $\|0\|=0$. For $f\ne0$, there is a positive coefficient norm and only finitely many coefficients at least that large. Thus the maximum is attained and there is a largest maximizing index $d(f)$.

**Lemma (Gauss completeness).** Coefficientwise addition and the usual Cauchy product make $A$ a complete normed $K$-algebra. Polynomials are dense and the norm satisfies the strong triangle inequality.

**Proof.** Addition, scalar multiplication and the strong triangle inequality follow coefficient by coefficient. For $f=\sum a_iT^i$ and $h=\sum b_jT^j$, the coefficient of $T^n$ in the product is the finite sum $\sum_{i+j=n}a_i b_j$, of norm at most $\|f\|\|h\|$. Given $\epsilon>0$, choose $N$ so that $|a_i|<\epsilon/\max(1,\|h\|)$ and $|b_i|<\epsilon/\max(1,\|f\|)$ for $i\ge N$. For $n\ge2N$, one of $i,j$ is at least $N$ in each term. The strong triangle inequality now bounds the coefficient by a number strictly less than $\epsilon$. Thus $fh\in A$ and multiplication is continuous.

For a Gauss-Cauchy sequence $f_m=\sum_n a_{m,n}T^n$, each coefficient is Cauchy in $K$. Let $a_n$ be its limit. Given $\epsilon>0$, choose $M$ so that $\|f_m-f_M\|\le\epsilon/2$ for all $m\ge M$. Passing to the limit in each coefficient gives $|a_n-a_{M,n}|\le\epsilon/2$ for all $n$. For large $n$ also $|a_{M,n}|\le\epsilon/2$, so $|a_n|\le\epsilon/2$. The limit series belongs to $A$, and the same uniform estimate with any sufficiently late base index gives convergence in the Gauss norm. Finally the error of truncation after degree $N$ has norm $\max_{n>N}|a_n|$, which tends to zero. $\square$

**Remark.** In a complete space with the strong triangle inequality, a series of vectors whose norms tend to zero converges. Every finite sum from the tail has norm at most the largest norm of its terms, so the partial sums are Cauchy. We will also use this estimate to bound the distance from a partial sum to its limit.

**Lemma (products and the last index).** If $f,h\in A$ are nonzero, then
$$
\|fh\|=\|f\|\|h\|,\qquad d(fh)=d(f)+d(h).
$$

**Proof.** Write $i=d(f)$ and $j=d(h)$. In the coefficient at degree $i+j$, the term $a_i b_j$ has norm $\|f\|\|h\|$. Every other pair of indices of that total degree has one index greater than $i$ or $j$ and gives a term of strictly smaller norm. A finite sum with a unique strictly largest term has the norm of that term, by applying the strong triangle inequality both to the sum and to the largest term written as the sum minus the smaller terms. At every degree greater than $i+j$, each contributing term has strictly smaller norm. This proves both equalities. $\square$

**Reduction.** The unit ball of $A$ maps to $k[T]$ by reducing each coefficient. Since the coefficients tend to zero, only finitely many survive. Coefficientwise reduction respects the finite product sums and has kernel $\{f:\|f\|<1\}$. Indeed, if all coefficients have norm less than one, the maximum is strictly less than one. Each polynomial over $k$ has a lift in the unit ball. For a series of norm one, the degree of its reduction is $d(f)$.

**Lemma (units).** A nonzero $f=\sum a_nT^n$ is a unit in $A$ if and only if $d(f)=0$. Equivalently $a_0\ne0$ and $\|f-a_0\|<|a_0|$. In this case $\|f^{-1}\|=\|f\|^{-1}$.

**Proof.** If $fh=1$, additivity of $d$ gives $d(f)+d(h)=0$. Conversely, for $d(f)=0$, put $v=f/a_0-1$. Its norm is less than one. The terms of $\sum_{m\ge0}(-v)^m$ have norms tending to zero. Multiplying the finite sums by $1+v$ and taking the Gauss limit gives the inverse of $1+v$. The product norm identity gives the norm of $f^{-1}$. $\square$

## Weierstrass division

**Definition.** Let $g=\sum b_nT^n\ne0$, put $d=d(g)$ and $a=b_d$. Its normalization $G=g/a$ has norm one and coefficient $1$ at degree $d$. A series in this form is *normalized distinguished of degree* $d$. Its coefficients below degree $d$ have norm at most one, and its tail above degree $d$ has Gauss norm strictly less than one. A *monic distinguished polynomial* of degree $d$ is a monic polynomial of that degree with every lower coefficient in $K^\circ$. Its reduction can have arbitrary lower coefficients. Write $V_d=\{r\in K[T]:\deg r<d\}$, taking $\deg 0=-\infty$ and $V_0=\{0\}$. The space $V_d$ is closed in $A$, since each coefficient functional is continuous.

**Theorem (division).** For every $f\in A$ there is a unique pair $(q,r)\in A\times V_d$ such that $f=qg+r$. It satisfies
$$
\|f\|=\max\bigl(\|q\|\|g\|,\|r\|\bigr).
$$

**Proof.** First divide by $G$. Write $G=p+h$, where $p$ is the truncation through degree $d$ and $c=\|h\|<1$. Ordinary long division by $p$ sends each polynomial $F$ to $(Q_pF,R_pF)$ with $F=(Q_pF)p+R_pF$ and $R_pF\in V_d$. At a step on a current polynomial of degree $m\ge d$, subtract its leading coefficient times $T^{m-d}p$. Its degree drops, and the Gauss norm cannot increase because $\|p\|=1$. Every quotient term therefore has norm at most $\|F\|$, as does the final remainder. The operators are linear by polynomial division uniqueness. When $d=0$ the truncation is $p=1$, so $Q_p$ is the identity and $R_p=0$.

For $F\in A$, apply these operators to successive polynomial truncations. Linearity and the bounds show that both output sequences are Cauchy. Their limits belong to $A$ and $V_d$ by completeness and closedness. Taking limits in the division identity gives $F=(Q_pF)p+R_pF$ on $A$, with $\|Q_pF\|,\|R_pF\|\le\|F\|$.

Start with $F_0=f$ and form the corrections
$$
q_m=Q_pF_m,\qquad r_m=R_pF_m,\qquad F_{m+1}=-q_m h .
$$
Then $F_m=q_mG+r_m+F_{m+1}$. The coefficient norm bounds and continuity of multiplication give
$$
\|F_{m+1}\|\le c\|F_m\|,\qquad
\|q_m\|,\|r_m\|\le c^m\|f\|.
$$
Here $c^0=1$ even if $h=0$. If $h=0$, every correction after the initial division vanishes. Otherwise the estimates imply convergence of $Q=\sum_{m\ge0}q_m$ and $r=\sum_{m\ge0}r_m$, with $r\in V_d$. The telescoping identity for the first $N$ terms has error $F_N$. Its norm tends to zero, so $f=QG+r$. For the original divisor set $q=Q/a$.

For uniqueness and the exact norm, consider any expression $Qg+r$ with $r\in V_d$. If $Q=0$ or the two summands have unequal norms, the claimed formula follows from the strong triangle inequality and the product norm. In the remaining case $Q\ne0$ and $\|Qg\|=\|r\|$. The coefficient at degree $d(Q)+d$ of $Qg$ has norm $\|Q\|\|g\|$. The remainder has zero coefficient there. Thus the sum still has this norm. Applying the identity to the difference of two divisions with the same $f$ forces both differences to vanish. $\square$

**Remark.** The partial quotient and remainder for the normalized divisor, after terms $0$ through $N-1$, differ from their limits by at most $c^N\|f\|$ in the Gauss norm. The strict contraction is attached to the tail of this particular divisor. The value group may be dense and there need be no common constant less than one bounding all elements of $K^{\circ\circ}$. For each fixed divisor the tail tends to zero, so a nonzero tail has a largest coefficient norm and it is strictly less than one. With a trivial absolute value every restricted series is a polynomial and the tail is zero.

## Weierstrass preparation

For ideal generators, quotient norms and maximal ideals, apply this preparation and the preceding division theorem in the next companion. [Ideals in the one-variable Tate algebra](IDEALS_IN_THE_ONE_VARIABLE_TATE_ALGEBRA_TEXTBOOK_EN.md)

**Theorem (preparation).** With $a,d,G,p,c$ as above, there are a unique unit $u\in A^\times$ and a unique monic distinguished $P\in K[T]$ of degree $d$ such that $g=uP$. They satisfy
$$
\|P\|=1,\qquad \|u\|=|a|,\qquad \|u^{-1}\|=|a|^{-1},\qquad
\|P-p\|\le c,\qquad \|u/a-1\|\le c.
$$
In particular the reductions of $P$ and $G$ agree.

**Proof.** Divide $T^d$ by $G$, writing $T^d=QG+r$. Set $P=T^d-r$. The norm identity gives $\|r\|\le1$, so $P$ is monic distinguished and $\|P\|=1$. In the first division by the truncation $p$, the quotient is $1$ and the remainder is $T^d-p$. All later terms have norm at most $c$. Hence $\|Q-1\|\le c$ and $\|P-p\|\le c$. The geometric-series argument makes $Q$ a unit, with $\|Q\|=\|Q^{-1}\|=1$. Since $P=QG$, put $u=aQ^{-1}$. The identity $Q^{-1}-1=Q^{-1}(1-Q)$ and multiplicativity give the asserted control. Also $P-p$ and $G-p$ have norms at most $c<1$, giving the reduction claim.

If $g=u'P'$ is another such factorization, then
$$
T^d=(u')^{-1}g+(T^d-P')
$$
is a division by $g$ with remainder in $V_d$. Uniqueness identifies the polynomial and the unit. In fact if a monic distinguished factor of unspecified degree is allowed, that degree must equal $d(g)$, by additivity of $d$ and the unit criterion. $\square$

**Degree zero.** The prepared polynomial is $1$, $u=g$, and division is $q=fg^{-1}$ with zero remainder. There is no zero to count. At the other extreme, when the tail is zero, $P=G$ and $u=a$.

## Passing from the polynomial to the zeros

Let $L/K$ be an isometric extension that is complete and in which $P$ splits. One may use a finite splitting field with the extended complete absolute value. The embedding $A\to L\langle T\rangle$ preserves the norm and sends inverses to inverses. For $z\in L$ with $|z|\le1$, evaluation is the continuous extension of polynomial evaluation because $|F(z)|\le\|F\|$ for polynomials $F$. This extension is a ring homomorphism by density and continuity of multiplication. It sends $u$ to a nonzero number, with $|u(z)|=|a|$ by $\|u/a-1\|<1$.

For multiplicity, translate polynomials by $T=z+S$. The estimate $\|z+S\|\le1$ bounds substitution on polynomials by one, so substitution extends to $L\langle T\rangle\to L\langle S\rangle$. Substituting $S=T-z$ gives its inverse, by checking the polynomial identities and extending by continuity. The order of vanishing at $z$ is the least exponent with nonzero coefficient after translation. The translated unit has constant coefficient $u(z)\ne0$, so multiplication by it preserves the order of $P(z+S)$.

Apply the [published polynomial closed-ball theorem](NONARCHIMEDEAN_CLOSED_BALL_ROOT_COUNT_TEXTBOOK_EN.md) to $P$ in $L$ at radius one. Its last dominant index is $d$ because it is monic of degree $d$ and all coefficients have norm at most one. Thus $g$ has exactly $d$ zeros in the closed unit disc over $L$, counted with multiplicity, including any boundary zeros. In a complete extension that does not split $P$, the same evaluation and translation statements identify the zeros and their orders among the points of that extension. Under the hypotheses of the [published Newton slope factorization](NEWTON_SLOPE_FACTORIZATION_TEXTBOOK_EN.md), one can further group the nonzero roots of $P$ by valuation over the base field. Any initial power of $T$ records the zeros at zero separately. [Finite-extension norm background](../sources/SOURCES.md#chapter-11-finite-extensions-in-the-same-valuation-topology)

## Worked examples over the 3-adic field

**1. A boundary zero and two divisions.** Put $U=(1-3T)^{-1}=\sum_{n\ge0}3^nT^n$ and $g=(T-1)U$. The constant coefficient of $g$ is $-1$, and the coefficient at degree $n\ge1$ is $-2\cdot3^{n-1}$. Hence $d(g)=1$, $a=-2$ and the normalized tail has norm $c=1/3$. The series $U$ is a unit since its constant coefficient is $1$ and its tail has norm $1/3$. The prepared polynomial is $P=T-1$. To divide the nonpolynomial $f=U$ by $g$, subtract the proposed remainder $f(1)=-1/2$. The resulting identity is
$$
U+\frac12=\frac{-3}{2}\,(T-1)U .
$$
This gives $q=-3/2$ and $r=-1/2$. Division of $T$ by the same $g$ gives the nonconstant quotient $1-3T$ and remainder $1$. The norm check for $f=U$ reads $1=\max(1/3,1)$. For the normalized division of $T$, the first pass uses $p=T+1/2$ and gives $q_0=1$ and $r_0=-1/2$. The final normalized quotient is $-2(1-3T)$, and the final remainder is $1$. Both changes from the first pass have norm $1/3$, attaining the error bound with $N=1$. The polynomial has last maximizing degree $1$, and its sole simple root $1$ lies on the boundary.

**2. A prepared polynomial different from the truncation.** Put $V=(1-3T^2)^{-1}=\sum_{m\ge0}3^mT^{2m}$ and $g=(T-1)(T-3)V$. Its first three coefficients are $3,-4,10$. With $p_0=10T^2-4T+3$, the difference is
$$
g-p_0=3T^3(10T-4)V .
$$
The tail has norm $1/3$. Thus $d(g)=2$, $a=10$, and the normalized truncation is $p=p_0/10$. Since $V$ is a unit and $P=T^2-4T+3$ is monic distinguished, this $P$ is the prepared polynomial. In fact $P-p=-(9/10)(4T-3)$, of norm $1/9$.

Modulo $P$ one has $T^2=4T-3$ and $T^3=13T-12$. The exact identity $T^3=(T+4)P+(13T-12)$ then gives $q=(T+4)(1-3T^2)$ and $r=13T-12$ on dividing $T^3$ by $g$. Both have norm one. Here the two simple roots $1$ and $3$ give the boundary and interior contributions. On the prepared polynomial, the slope companion groups them by valuations $0$ and $1$ for the normalization $v_3(3)=1$.

## Where the hypotheses enter

**Dropping completeness.** Give $K=\mathbb Q(t)$ the $t$-adic absolute value with $0<|t|<1$. Consider the restricted series $f(T)=\sum_{n\ge2}t^{n!}T^n$ with coefficients in $K$. In the completion $\mathbb Q((t))$, division by $T-1$ gives the constant remainder $s=\sum_{n\ge2}t^{n!}$, by evaluation at $1$. This $s$ is outside $K$. To see this, if it were rational we could write $D(t)s=B(t)$ for polynomials with $D(0)\ne0$ after removing common powers of $t$. Choose $n$ with $n!>\deg B$ and $n!-(n-1)!>\deg D$. In degree $n!$, the product has coefficient $D(0)$ because the preceding coefficients of $s$ in the range of $D$ vanish. The polynomial $B$ has zero coefficient there, a contradiction. Any division in restricted series over $K$ would extend to the completion and have the same remainder, so division over $K$ fails even for the monic polynomial $T-1$.

**Dropping coefficient decay.** The bounded formal series $H=\sum_{n\ge0}T^n$ satisfies $(1-T)H=1$ and has infinitely many coefficients of maximum norm. It has no last maximizing index and its terms at $T=1$ do not tend to zero. If such bounded formal series are admitted as quotients, division of $1$ by the monic $T-1$ with remainder of degree below one has the two expressions $1=0\cdot(T-1)+1=(-H)(T-1)+0$. The formal inverse uses the nonzero constant coefficient. The Tate algebra unit criterion uses strict Gauss dominance of that coefficient.

For composition at the formal origin, finite coefficient cutoffs give a formula for an inverse coordinate and its composites. [Lagrange–Bürmann inversion of formal power series](06-lagrange-burmann-inversion.md)

## Sources and the scope of the archive comparison

The next analytic division theorem works with coefficients in a smaller Tate algebra. [Noetherianity of finite-variable Tate algebras](NOETHERIANITY_OF_FINITE_VARIABLE_TATE_ALGEBRAS_TEXTBOOK_EN.md)

Tate describes the restricted-series algebra as a completion in §2 of *Rigid analytic spaces*. [Tate’s text, pp. 4–5 in the Russian translation](https://www.mathnet.ru/eng/mat511)

The proof follows the classical truncation and correction method in Kedlaya's *Tate algebras*, Lemmas 1(c) and 2 and Theorem 3(a)–(b), pp. 2–4. The one-variable last-index identity makes the quotient–remainder norm equality immediate and gives a direct coefficient proof of the unit criterion. The estimates above also quantify the change from truncation to preparation. [Author's lecture notes](https://kskedlaya.org/18.727/tate-algebras.pdf)

**[Lean, read]** In A2, `GlobalTheory.newton_step_root_in_disc` acts on a finite `g : K[X]`, at a positive radius, with the two coefficient inequalities supplied as hypotheses. Its root-count consumers take the root multiset of a finite polynomial. The archive also has a weighted Breuil–Kisin gauge completion and uses ideal-adic Weierstrass results for formal series over coefficient rings. The formal division bound there uses the order of the residue series, which comes from its first nonzero coefficient. Our bound uses the degree of the residue polynomial, which comes from its last nonzero coefficient. The precise objects, proof ranges and calls are given in the source register. The theorem here has classical expository status. [Declaration and source register](../sources/SOURCES.md#closed-disc-weierstrass-sources)
