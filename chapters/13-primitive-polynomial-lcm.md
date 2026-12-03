# 13.4.33 Primitive polynomial least common multiples over a GCD domain

The polynomial GCD structure used along the general library route to factorization has two pieces to assemble. Scalar coefficients have their own divisibility, while the polynomial with its scalar content removed retains the divisibility that can be seen over the fraction field. The assembly needs a primitive common multiple that divides every common multiple in the original polynomial ring. This section supplies that step for the general library construction used in §13.4.32. [The factorization section and its library paths](13-monic-polynomial-factorization.md#13432-monic-irreducible-factorization-over-a-field)

## Two examples by hand

**Integer coefficients.** Let $A=2X+1$, $B=X+1$ and $D=3X+1$. Take
$$
p=AB=2X^2+3X+1,\qquad q=AD=6X^2+5X+1.
$$
Both contents are $1$. In $\mathbb Q[X]$, $B$ and $D$ generate the unit ideal because $(3B-D)/2=1$. If $s$ is a common multiple of $p,q$ in $\mathbb Q[X]$, write $s=A z$ and cancel $A$ in the two divisibilities. Then $B,D\mid z$. Multiplying the displayed Bézout identity by $z$ shows $BD\mid z$. Thus the monic field lcm is $ABD/6$:
$$
ABD=6X^3+11X^2+6X+1.
$$
Clear denominators with $6$. The result already has content $1$, so take $r=ABD$. The two quotients over $\mathbb Z$ are $r/p=3X+1$ and $r/q=X+1$. For any integer common multiple $s$, $r\mid s$ in $\mathbb Q[X]$ by the same Bézout calculation, and the quotient-descent lemma below puts the quotient in $\mathbb Z[X]$. For an example with scalar content, take $f=-6p$ and $g=15q$. Their contents are $6$ and $15$, their primitive parts are $-p$ and $q$, and $30r=180X^3+330X^2+180X+30$ has quotients $-5D$ and $2B$, respectively. Every common multiple of $f,g$ has content divisible by $30$ and is divisible by $r$ in its primitive part whenever that common multiple is nonzero. The assembly below gives $30r$ as the normalized lcm. The direct degree argument can also be seen on the common multiple $s=pq=Ar$. Its leading coefficient is $12$, so cancelling the leading term against $r$ gives $6s-12Xr=6r$, of degree $3$ instead of $4$.

**A valuation domain with no irreducibles.** Use the increasing union $V=\bigcup_{n\ge1}\mathbb Q[[t^{1/n!}]]$ from Chapter 17. Its fraction field $K$ is the corresponding union of Laurent series fields, and $v$ is the lowest exponent of a nonzero series. Every series in $V$ of value $\gamma$ is $t^\gamma$ times a unit of $V$. Therefore normalized representatives are the monomials $t^\gamma$, with zero represented by zero. Divisibility compares values and the normalized gcd and lcm of two nonzero elements take their minimum and maximum. Every nonzero nonunit has positive value $\gamma$ and factors as $t^{\gamma/2}$ times another element of value $\gamma/2$, so $V$ is a nonfield GCD domain with no irreducibles. [Chapter 17, valuation-domain example](17-behrends-sphere-lemma-and-host-geometry.md#174185-why-finitely-many-prime-powers-recover-an-ideal)

Put $a=t^{1/2}$, $A=aX+1$, $B=X+1$ and $D=X+a$. Now
$$
p=AB=aX^2+(1+a)X+1,\qquad
q=AD=aX^2+(1+a^2)X+a.
$$
The unit coefficients $1$ and $1+a^2$ give content $1$ in the two cases. Also $D-B=a-1$ is a unit of $V$. The identity $(D-B)/(a-1)=1$ shows that if $B$ and $D$ divide $z$ then $BD$ divides $z$, by multiplying the identity by $z$. Over $K$ this again gives the field lcm $ABD/a$. Clearing denominators with $a$ gives
$$
r=ABD=aX^3+(1+a+a^2)X^2+(1+a+a^2)X+a.
$$
The middle coefficients are units, so this is the primitive part of the cleared polynomial. The normalization fixes $r$ because its leading coefficient is the chosen representative $a=t^{1/2}$. Its two quotients are $D$ and $B$. For a common multiple $s$ in $V[X]$, write $s=Az$ using $p\mid s$. Cancel the same $A$ using both divisibilities, then multiply the unit identity by $z$ to obtain $BD\mid z$ already in $V[X]$. This explicitly checks the universal divisibility for the displayed $r$.

## Content and removal of scalars

Let $R$ be a GCD domain, meaning a nonzero integral domain in which each pair has a gcd for divisibility. We use a chosen normalization, a representative of each associate class obtained by multiplying by a unit, with $0$ and $1$ fixed. In the pinned source the exact context is $R$ with `[CommRing R] [NormalizedGCDMonoid R]`. It provides cancellation of nonzero factors and the normalized gcd and lcm operations. In the nontrivial case it gives an integral domain. The theorem as stated in Lean also allows the trivial ring, where there is only one polynomial, its sole coefficient is a unit, and all the claimed relations are automatic. Write $a\sim b$ for association, $C(a)$ for the constant polynomial, $c(f)$ for content, and $f_0$ for `primPart f` (the primitive part).

A polynomial $f$ is **primitive** if every $a$ with $C(a)\mid f$ is a unit of $R$. Its content $c(f)$ is the normalized gcd of its finitely many nonzero coefficients, with empty gcd $0$. A constant divides a polynomial exactly when its value divides every coefficient, by taking the quotient coefficient by coefficient. Hence
$$
a\mid c(f)\quad\Longleftrightarrow\quad C(a)\mid f.
$$
In particular $f$ is primitive exactly when $c(f)=1$. Content is zero exactly at the zero polynomial, and $c(C(a))=\operatorname{normalize}(a)$. A primitive constant is a unit polynomial. Monic polynomials are primitive because a scalar divisor must divide the leading coefficient $1$. [Mathlib, Content.lean:39–112, 153–221](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/Content.lean#L153-L221)

**Lemma (scalar removal).** For every $f$ there is an exact factorization
$$
f=C(c(f))f_0,\qquad c(f_0)=1 .
$$
For $f\ne0$ the quotient is unique for the chosen content, and has the same degree as $f$. The convention is $0_0=1$, and `natDegree` sends zero and constants to $0$. If $f$ is primitive then $f_0=f$. For $a\ne0$, $(C(a))_0$ is the constant unit with value $a/\operatorname{normalize}(a)$.

*Proof.* For $a\ne0$ multiplication by $C(a)$ preserves the support. The finite gcd of the new coefficients is associated to $a$ times the old gcd. Indeed for a nonzero scalar the common-divisor characterization gives $\gcd(au,av)\sim a\gcd(u,v)$: the gcd of the scaled inputs is divisible by $a$, and its quotient by $a$ satisfies the original common-divisor characterization by cancellation. Fold this identity over the support, including the empty gcd. For $a=0$ both contents in the association are zero. Thus $c(C(a)h)\sim a\,c(h)$. Choose $f_0$ from $C(c(f))\mid f$ when $f\ne0$. The scalar formula gives $c(f)\sim c(f)c(f_0)$. Cancel the nonzero $c(f)$, including the unit in the association, to obtain $c(f_0)\sim1$, hence $c(f_0)=1$. Cancellation also gives uniqueness for the chosen scalar. Degree is preserved under a nonzero constant factor. At zero the convention gives the same factorization and a primitive quotient, and when $c(f)=1$ the factorization gives $f_0=f$. For a nonzero constant use the quotient of the scalar by its normalized associate. $\square$ [Mathlib, Finset.lean:124–164, 226–229](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/GCDMonoid/Finset.lean#L124-L164) · [Mathlib, Content.lean:141–151, 223–280](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/Content.lean#L223-L280)

## Products and divisibility

**Lemma (content of a product).** For $f,g\in R[X]$, $c(fg)\sim c(f)c(g)$. In particular primitive polynomials have primitive product.

*Proof.* The zero product cases are immediate from $c(0)=0$. Induct on the sum of degrees of the two nonzero factors, allowing zero products separately at every stage. Scalar removal and the scalar-content rule reduce the current pair to primitive $F=f_0$ and $G=g_0$ of the same degrees. For a nonzero $H$, write $E(H)$ for the polynomial with its leading term erased. Write $a=\operatorname{lc}(F)$, $b=\operatorname{lc}(G)$, $m=\deg F$, $n=\deg G$ and $k=c(E(FG))$. Splitting off the leading coefficient in the support gcd gives $c(FG)=\gcd(ab,k)$. The two identities
$$
E(FG)-E(F)G=aX^m E(G),\qquad
E(FG)-F E(G)=bX^n E(F)
$$
give congruences of every coefficient modulo $a$ and $b$, respectively. Taking a gcd with $a$ of the content on either side of the first congruence gives the same result, since a divisor of $a$ divides all coefficients on one side exactly when it does on the other. The second congruence works with $b$. By induction $c(E(F)G)\sim c(E(F))$ and $c(F E(G))\sim c(E(G))$, using primitivity of $G$ and $F$ and the degree decrease when the erased polynomial is nonzero. Therefore
$$
\gcd(a,k)=\gcd(a,c(E(F)))=c(F)=1,\qquad
\gcd(b,k)=c(G)=1.
$$
The scalar GCD rule $\gcd(k,ab)\mid\gcd(k,a)\gcd(k,b)$ gives $\gcd(k,ab)\mid1$. This rule follows by splitting the divisor $\gcd(k,ab)$ as a product of divisors of $a$ and $b$ using the coefficient GCD monoid's divisor decomposition. Both pieces also divide $k$. To see the scalar splitting, for a nonzero divisor $d$ of a nonzero product $uv$ put $e=\gcd(d,u)$. The element $d$ divides both $dv$ and $uv$, hence divides their gcd, associated to $ev$ by the scalar rule. Write $d=ed_1$ and cancel $e$ to get $d_1\mid v$, with $e\mid u$. The zero factors in this splitting can be handled directly by assigning $d$ to a zero factor and $1$ to the other factor. Thus $c(FG)=1$, which proves the induction step and the lemma. The association suffices here. Exact multiplicativity of content in the source uses the stronger `StrongNormalizedGCDMonoid` assumption, under which products of normalized elements are normalized. $\square$ [Mathlib, GCDMonoid/Basic.lean:573–594](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/GCDMonoid/Basic.lean#L573-L594) · [Mathlib, Content.lean:191–200, 300–377](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/Content.lean#L300-L377)

If $fg\ne0$, comparing the two content decompositions of $fg$ and cancelling the nonzero scalar content gives $(fg)_0\sim f_0g_0$. Consequently for primitive $u$ and $s\ne0$,
$$
u\mid s_0\quad\Longleftrightarrow\quad u\mid s.
$$
The forward direction uses $s=C(c(s))s_0$. For the reverse, write $s=uh$ and use $s_0\sim u_0h_0=uh_0$. In particular a nonzero scalar can be dropped from the dividend of a primitive divisor: for $a\ne0$, $s\ne0$, $(C(a)s)_0\sim s_0$, since $(C(a))_0$ is a unit. [Mathlib, Content.lean:379–403](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/Content.lean#L379-L403)

**Lemma (descent of the quotient).** Let $K=\operatorname{Frac}(R)$ and write $f_K$ for coefficient extension. If $u\in R[X]$ is primitive and $s\in R[X]$, then
$$
u_K\mid s_K \quad\Longleftrightarrow\quad u\mid s.
$$

*Proof.* Extension preserves the quotient on passage from $R[X]$ to $K[X]$. For descent, write $s_K=u_K h$ and choose a nonzero $d\in R$ clearing the finitely many denominators of $h$. Let $H\in R[X]$ have image $C(d)h$. Injectivity gives $uH=C(d)s$. Taking content and using $c(u)=1$ gives $c(H)\sim d\,c(s)$, so $d\mid c(H)$. Thus $H=C(d)Q$ for a polynomial $Q\in R[X]$. Cancel $C(d)$ in $uH=C(d)s$ to obtain $s=uQ$. This works for $s=0$ with $Q=0$. The pinned fraction-field wrapper takes `[IsDomain R] [IsGCDMonoid R]`, a fraction field $K$ of $R$, and a primitive divisor. It chooses a coefficient normalization inside the content argument. [Mathlib, GaussLemma.lean:216–252, 299–312](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/GaussLemma.lean#L236-L252)

[§13.4.36](13-finite-common-denominator-polynomial-lift.md#ch13-common-denominator) supplies the same pair $d,H$ in the quotient argument and the pair $d,T$ obtained by clearing the field lcm below. It proves the image identity and preserves the support and degree of each field polynomial.

## The primitive least common multiple

**Theorem.** For primitive $p,q\in R[X]$ there is a primitive $r\in R[X]$ such that for every $s\in R[X]$,
$$
p\mid s\ \text{and}\ q\mid s\quad\Longleftrightarrow\quad r\mid s.
$$
In particular $p\mid r$ and $q\mid r$ by applying the equivalence at $s=r$.

*Construction via the fraction field.* Take a field lcm $L$ of $p_K,q_K$ using the existing polynomial Euclidean and Bézout result. Concretely if $d_K$ is their gcd, write $p_K=d_K b$, $q_K=d_K e$. A Bézout identity for the gcd gives $ub+ve=1$. The polynomial $d_K be$ is a common multiple, and any common multiple has the form $d_K z$ with $b\mid z$ and $e\mid z$. Multiply the identity by $z$ to obtain $be\mid z$. Thus $d_K be$, or its monic associate, can be used as $L$. The primitive inputs are nonzero, so $L\ne0$. Take any nonzero $d\in R$ clearing the denominators of $L$, and let $T$ have image $C(d)L$. Put $r=T_0$. It is primitive, and
$$
r_K=C(d/c(T))L
$$
is associated to $L$ over $K$. Thus $p_K,q_K\mid r_K$, so the quotient-descent lemma gives $p,q\mid r$ in $R[X]$, using the primitivity of the respective divisors. If $s$ is any common multiple over $R$, then $L\mid s_K$, hence $r_K\mid s_K$. Apply descent with the primitive divisor $r$ to obtain $r\mid s$. The reverse implication is transitivity with $p,q\mid r$. [Chapter 5, §5.3.1.11, Proposition C](05-the-square-root-barrier-core-gm.md#53111-the-separable-greatest-common-divisor-in-the-primitive-element-proof)

*The fixed proof body [Lean, read].* `exists_primitive_lcm_of_isPrimitive` begins with the candidate $pq$, primitive by the product lemma, and chooses a primitive common multiple $r$ of least `natDegree`. In this paragraph $r$ denotes that chosen polynomial. If the desired implication fails, pick a common multiple $s$ of least `natDegree` among those with $r\nmid s$. Then $s\ne0$, since every $r$ divides zero. Its primitive part $s_0$ is also a common multiple by primitive-divisor removal, with the same degree, so $\deg r\le\deg s$. If $\deg s=0$, then $r$ is a primitive constant and hence a unit, contradicting $r\nmid s$. For positive degree form the following `cancelLeads r s`:
$$
w=C(\operatorname{lc}(r))s-C(\operatorname{lc}(s))X^{\deg s-\deg r}r.
$$
The summands have equal leading terms, so $w$ has strictly smaller `natDegree` than $s$, even when $w=0$. Both $p$ and $q$ divide it, as they divide $s$ and $r$. The minimal choice of the counterexample gives $r\mid w$. Adding back the second term gives $r\mid C(\operatorname{lc}(r))s$. Because $r$ is nonzero, its leading coefficient is nonzero. Primitive-divisor removal drops this scalar and gives $r\mid s$, a contradiction. The other implication uses the two divisibilities in the minimal-degree witness. This proof carries out the construction and the return entirely in $R[X]$. [Mathlib, CancelLeads.lean:39–83](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/CancelLeads.lean#L39-L83) · [Mathlib, Content.lean:405–446](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/Content.lean#L405-L446)

*Identification of the witnesses.* The fraction-field construction and the fixed proof give primitive lcms of the very same $p,q$. Each divides the other by the two universal properties. Cancelling the nonzero polynomial in the resulting composition of two quotients shows that those quotients are units. Polynomial units over a domain are exactly the constants with unit values, by additivity of degree and the constant product identity. Thus the witnesses differ by a unit of $R$, and their normalizations agree exactly. This also proves independence of the denominator and the choice of field associate after normalization. Primitivity alone allows, for example, both $r$ and $-r$ over $\mathbb Z$.

## The call inside the normalized polynomial GCD instance

For $s\ne0$, the pinned divisibility test for arbitrary $f$ is
$$
f\mid s\quad\Longleftrightarrow\quad c(f)\mid c(s)\ \text{and}\ f_0\mid s_0 .
$$
If $s=fh$, content multiplicativity up to associates gives the first condition. Also $f_0\mid f\mid s$ and $f_0$ is primitive, so $f_0\mid s_0$. Conversely multiply the two given quotient identities in the exact decompositions of $f$ and $s$. The test has a nonzero dividend hypothesis: in $\mathbb Z[X]$, $X\mid0$ and $1=c(X)\mid0$, while $X$ does not divide the chosen primitive part $1$ of zero. [Mathlib, Content.lean:448–457](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/Content.lean#L448-L457)

In `Polynomial.normalizedGcdMonoid` take arbitrary $f,g$ and apply the primitive theorem to the same $f_0,g_0$ from their content decompositions. Write $r$ for that witness, $m=\operatorname{lcm}(c(f),c(g))$ in $R$, and $W=C(m)r$. The construction passes $W$ and its universal property to `normalizedGCDMonoidOfExistsLCM`.

- If $s=0$, all three divisibilities into $s$ hold. If $s\ne0$ and at least one input is zero, then $m=0$ and $W=0$. Both the joint divisibility and $W\mid s$ are false.
- If $f,g,s$ are nonzero, then $m\ne0$. The scalar-content rule gives $c(W)\sim m$ because $r$ is primitive. Also $W_0\sim (C(m))_0r_0\sim r$. The two scalar conditions $c(f)\mid c(s)$ and $c(g)\mid c(s)$ are equivalent to $m\mid c(s)$, and the two primitive conditions $f_0\mid s_0$ and $g_0\mid s_0$ are equivalent to $r\mid s_0$ by the actual primitive lcm call. These are exactly the two conditions for $W\mid s$.
- Evaluating this property at $s=W$ proves $f,g\mid W$. The generic constructor chooses a witness satisfying the same equivalence and normalizes it, preserving all divisibilities. Its lcm is therefore exactly $\operatorname{normalize}(W)$, including if the fraction-field representative is used for the primitive piece. The pinned polynomial normalization multiplies by the constant normalizing unit of the leading coefficient. Over $\mathbb Z$ it chooses positive leading coefficient for a nonzero polynomial, which still allows leading coefficients such as $6$.

The generic constructor also recovers the gcd. For $f,g\ne0$, let $\Lambda$ be the normalized lcm. Since $\Lambda\mid fg$, write $fg=\Lambda H$. This product is nonzero. From $\Lambda=ga$ and cancellation of $g$ we get $f=aH$, and from $\Lambda=fb$ we get $g=bH$. If $d$ divides both, then $d\ne0$ and $f=du$, $g=dv$. The element $duv$ is a common multiple, so $duv=\Lambda z$. Now $\Lambda H=fg=d(duv)=\Lambda d z$, thus $d\mid H$. The constructor takes $\operatorname{normalize}(H)$ and records the product relation up to a unit. For one zero input the lcm is zero and the gcd is the normalization of the other input, including zero if both are zero. The resulting polynomial `IsGCDMonoid` instance uses a chosen coefficient normalization when only `IsGCDMonoid R` is given. This supplies the polynomial divisor decomposition along the general library route recorded in §13.4.32. [Mathlib, Content.lean:459–477, 489–495](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/Content.lean#L459-L495) · [Mathlib, GCDMonoid/Basic.lean:1214–1266, 1323–1331](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/GCDMonoid/Basic.lean#L1214-L1266)

## Hypotheses and reading boundary

- **Primitive inputs and constants.** Over $\mathbb Z$, $2$ divides $1$ in $\mathbb Q[X]$ with quotient $1/2$. Over $\mathbb Z[X]$ it does not. For the pair $(2,1)$ any common multiple has even coefficients, so a primitive common multiple cannot exist. When an input is instead a primitive constant, it is a unit and the other primitive input itself is an lcm. If both are primitive constants, $1$ is the normalized lcm. Zero is outside the primitive theorem in every nonzero domain, and the arbitrary-input instance handles it.
- **The coefficient GCD hypothesis.** In $R=\mathbb Q[t^2,t^3]$, with fraction field $\mathbb Q(t)$, both $t^2$ and $t^3$ divide $t^5$ and $t^6$. Every divisor in $R$ of a monomial is a scalar times a monomial, by factoring out its lowest power in $\mathbb Q[t]$ and comparing degrees. The two numbers $5$ and $6$ belong to the set of exponents $\{0,2,3,4,\ldots\}$, but an exponent $j\in\{0,2,3,\ldots\}$ of a common divisor of $t^5,t^6$ must have both $5-j$ and $6-j$ in that set. This allows only $j=0,2,3$. Neither $j=2$ nor $j=3$ dominates the other for divisibility, so no gcd of $t^5,t^6$ exists. The polynomial $p=t^2X+t^3$ is primitive, because the only common scalar divisors of $t^2,t^3$ are units. But $p^2$ has all coefficients divisible by the nonunit $t^2$. Also $s=t^3X+t^4$ satisfies $s_K=C(t)p_K$, with unique quotient $t$ outside $R$. Both product primitivity and fraction-field descent can therefore fail.
- **Earlier Gauss and monic descent results.** Chapter 19 proves the integer versions of Gauss's lemma and primitive-divisor descent, and Chapter 10 treats content over a DVR in the determinant argument. Chapter 12 uses integral closedness and a **monic dividend** to lift the **monic normalization of a fraction-field factor**. Here the divisor is already over $R$ and primitive, and descent lifts its quotient even with a nonmonic dividend. The displayed $ABD/6$ over $\mathbb Q$ illustrates why the monic field lcm itself may require a scalar before it has coefficients in $R$. For the integer classical statements see J. S. Milne, *Fields and Galois Theory*, v5.10, printed p. 12, Propositions 1.13–1.14. [Chapter 19 Gauss lemma](19-published-layer-case-studies-ii.md#19318-cyclotomic-irreducibility-and-the-primitive-roots-minimal-polynomial) · [Chapter 10 DVR application](10-congruence-modules-to-sha.md#1045-the-dvr-determinant-lemma-and-block-cocycle-lengths) · [Chapter 12 descent](12-galois-representations-and-local-langlands.md#why-monic-fraction-field-factors-descend-to-the-coefficient-ring) · [Milne](https://www.jmilne.org/math/CourseNotes/FT.pdf#page=12)

[Expository] The fraction-field construction, identification and hand calculations explain the classical algebra. [Lean, read] The direct coefficient and polynomial supplies and the call to the generic constructor were read at Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, pinned by A2 (SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`). [Open] Independent review, kernel replay, the elaborated instance choice at the A2 call, and compiled reachability from `Main.lean`. [Declaration map and retained inputs](../sources/SOURCES.md#ch13-primitive-polynomial-lcm)
