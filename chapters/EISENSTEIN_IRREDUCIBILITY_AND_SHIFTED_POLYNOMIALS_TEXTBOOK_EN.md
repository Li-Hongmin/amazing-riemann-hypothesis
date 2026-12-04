# Eisenstein irreducibility and shifted polynomials

## Motivation

The [DVR construction in §6.4.40](06-stepanovs-method-and-multiplicity.md#discrete-valuation-ring-production) gives a uniformizer, a residue field, and the original valued field as the fraction field of its integers. To adjoin a root by a polynomial quotient over that field, we need to know when the quotient is a field. Eisenstein's criterion answers this by inspecting the coefficients in the valuation ring.

The [exact root towers in §6.4.39](06-stepanovs-method-and-multiplicity.md#perfection-exact-root-towers) recover compatible powers of elements in an ambient ring. For instance, the element $a_2$ in the square-root example satisfies $a_2^4=2$. The criterion below shows that $X^4-2$ is its minimal polynomial over the original base $\mathbb Q_2$. The tower's lifting theorem supplies exact root identities. The coefficient argument determines irreducibility over the base.

## First calculation: a power minus a uniformizer

Let $R$ be a unique factorization domain (UFD), let $\pi$ be a prime element, and let $n\ge1$. For $f=X^n-\pi$ the coefficient list is
$$
a_n=1,\qquad a_i=0\quad(0<i<n),\qquad a_0=-\pi.
$$
The leading coefficient is a unit, so $f$ is primitive and $\pi\nmid a_n$. Each intermediate coefficient is $\pi\cdot0$ and the constant coefficient is $\pi(-1)$. If $-\pi=\pi^2 b$ for some $b\in R$, cancellation of $\pi\ne0$ gives $-1=\pi b$, contradicting that $\pi$ is a nonunit. This verifies the criterion below for every $n\ge1$, including $n=1$ with no intermediate coefficients.

For example, in $\mathbb Z_5$ the coefficients of $X^3-5$ in descending order are $1,0,0,-5$. They reduce to $1,0,0,0$ modulo $5$ and $a_0=-5\equiv20\pmod{25}$. The criterion proves irreducibility in $\mathbb Q_5[X]$. In a polynomial quotient over $\mathbb Q_5$, the class of $X$ then has minimal polynomial $X^3-5$. This follows because evaluation at that class has kernel $(X^3-5)$ and the quotient by an irreducible polynomial over a field is a field.

The local-field companion computes the integer basis and the normal closure of this cubic. [A tame cubic and its normal closure](11-tame-local-extension-models.md#a-tame-cubic-and-its-normal-closure)

## Definitions

Let $R$ be an integral domain and put $K=\operatorname{Frac}(R)$, with its given coefficient inclusion. We use $f_K$ for the image of $f\in R[X]$ in $K[X]$. A polynomial is **primitive** if every common divisor of its coefficients is a unit of $R$. Over a UFD this means that its content, the gcd of its coefficients up to units, is a unit. In particular, a unit leading coefficient implies primitivity.

An element $\pi$ is prime if it is a nonzero nonunit and $\pi\mid ab$ implies $\pi\mid a$ or $\pi\mid b$. Thus $P=(\pi)$ is prime, $D=R/P$ is a domain, and $P^2=(\pi^2)$. We write bars for coefficientwise reduction to $D[X]$. The quotient $D$ need only be a domain. For instance, $R=\mathbb Z[T]$ and $\pi=T$ give $D\cong\mathbb Z$.

For a nonconstant $f=\sum_{i=0}^n a_i X^i$, the **Eisenstein coefficient conditions at $P$** are
$$
a_n\notin P,\qquad a_i\in P\quad(0\le i<n),\qquad a_0\notin P^2.
$$
The predicate can be written for any ideal. Primality, positive degree and primitivity are separate hypotheses of the ring irreducibility theorem. [Pinned definition and theorem](../sources/SOURCES.md#eisenstein-irreducibility-source)

## Two lemmas

**Gauss descent.** Let $R$ be a UFD and $f\in R[X]$ be primitive. If $f_K$ factors into two positive-degree polynomials, then $f=gh$ with $g,h\in R[X]$ both of positive degree.

*Proof.* Write $f_K=AB$ with $\deg A,\deg B>0$. Clear denominators with nonzero $d,e\in R$, so $dA=G_K$ and $eB=H_K$ for $G,H\in R[X]$. Injectivity on coefficients gives $de f=GH$. Remove contents by writing $G=cG_0$ and $H=bH_0$ with $G_0,H_0$ primitive. By the content product law the content of $GH$ is associated to $cb$. Since $f$ is primitive, the content of $de f$ is associated to $de$. Thus $cb=u de$ for a unit $u\in R^\times$. Cancelling $de$ gives $f=(uG_0)H_0$. All the scalars used are nonzero, so the two factors retain the degrees of $A$ and $B$. [Denominator clearing](13-finite-common-denominator-polynomial-lift.md) · [Primitive parts and the content product law](13-primitive-polynomial-lcm.md)

**Factors of a monomial.** In a domain $D$, suppose $G,H\in D[X]$ satisfy $GH=cX^n$ with $c\ne0$. Then $G=bX^r$ and $H=dX^s$ for nonzero $b,d\in D$, with $bd=c$ and $r+s=n$.

*Proof.* For a nonzero polynomial, let its lowest exponent be the least exponent with nonzero coefficient. The lowest exponents of $G$ and $H$ add in the product because exactly one pair contributes at their sum, with nonzero coefficient. The degrees add by the same argument for the highest exponents. Both sums equal $n$. The difference between highest and lowest exponent is nonnegative in each factor and the two differences sum to zero. Both differences are therefore zero. This proves the claimed shapes and comparing the sole coefficient gives $bd=c$.

## The criterion and its proof

**Theorem.** Let $R$ be a UFD, $\pi\in R$ a prime element, and $f=\sum_{i=0}^n a_i X^i\in R[X]$ primitive of degree $n>0$. If
$$
\pi\nmid a_n,\qquad \pi\mid a_i\quad(0\le i<n),\qquad \pi^2\nmid a_0,
$$
then $f_K$ is irreducible in the same $K[X]$, where $K=\operatorname{Frac}(R)$.

*Proof.* The positive degree makes $f_K$ a nonunit. If it is reducible, write $f=gh$ by Gauss descent, with $r=\deg g>0$ and $s=\deg h>0$. The inclusion into $K$ was used to descend the factorization. Now apply the different coefficient map $R\to D=R/(\pi)$ to that equality. If $b$ and $d$ are the leading coefficients of $g$ and $h$, then $bd=a_n$, so $\bar b\bar d=\bar a_n\ne0$. Hence the leading terms of both factors survive reduction. In particular, $\deg\bar g=r$ and $\deg\bar h=s$. The lower coefficient conditions give
$$
\bar g\,\bar h=\bar f=\bar a_n X^n.
$$
Primality makes $D$ a domain. The lemma now gives $\bar g=\bar b X^r$ and $\bar h=\bar d X^s$. Both exponents are positive, so $g(0)$ and $h(0)$ belong to $(\pi)$. Their product is the original $a_0$, and belongs to $(\pi)^2=(\pi^2)$. This contradicts the last hypothesis.

**General prime-ideal form.** For an arbitrary domain $R$ and prime ideal $P$, the same reduction and constant-term steps apply to any factorization in $R[X]$. With positive degree and the three coefficient conditions, they rule out two positive-degree factors. A constant factor of a primitive polynomial must be a unit because it divides every coefficient. This proves irreducibility in $R[X]$ for primitive $f$. A passage from this ring conclusion to the fraction field requires a descent result such as Gauss's lemma over a UFD. The fraction field of the **residue domain** $R/P$, when used to analyze the reduced factors, is a different field from $K$.

**DVR specialization.** Let $R$ be a DVR with uniformizer $\pi$, residue field $k=R/(\pi)$ and fraction field $K$. Write $v(\pi)=1$ and $v(0)=+\infty$. Here the tests are precisely
$$
v(a_n)=0,\qquad v(a_i)\ge1\quad(0\le i<n),\qquad v(a_0)=1 .
$$
The leading coefficient is a unit and therefore supplies primitivity. The factorization of each nonzero element into a power of $\pi$ times a unit gives the UFD property. The theorem applies over the original $K$ even when $R$ is incomplete or $k$ is infinite. In the [simple-root Hensel lemma](06-stepanovs-method-and-multiplicity.md#64171-from-adic-completeness-to-a-local-norm-solution) the derivative modulo the ideal must be a unit. Here when $n>1$, the root zero of $\bar a_n X^n$ has derivative zero. The constant-term test uses precision $(\pi^2)$ to extract information from that repeated-root reduction.

## Second calculation: shifting a prime cyclotomic polynomial

**Translation lemma.** For $a\in K$, the map $T_a\colon K[X]\to K[X]$ given by $T_a(f)(X)=f(X+a)$ preserves irreducibility in both directions.

*Proof.* Substitution preserves addition, multiplication, and $1$. Applying $T_{-a}$ after $T_a$ substitutes $(X-a)+a=X$, and reversing the order substitutes $(X+a)-a=X$. These identities make $T_a$ an automorphism. Both directions carry units to units and transport any factorization with two nonunit factors. Thus $f$ is irreducible exactly when $f(X+a)$ is.

Let $p$ be a rational prime. For prime index, $\Phi_p(Y)=1+Y+\cdots+Y^{p-1}$, since the roots of $(Y^p-1)/(Y-1)$ in characteristic zero are precisely the nontrivial $p$-th roots of unity, each of order $p$. The identity of polynomials $X\Phi_p(X+1)=(X+1)^p-1$ gives
$$
\Phi_p(X+1)=\frac{(X+1)^p-1}{X}
=\sum_{j=1}^{p}\binom pj X^{j-1}.
$$
Here the numerator has zero constant term before division.

- The coefficient of $X^{p-1}$ is $\binom pp=1$.
- The coefficient of $X^0$ is $\binom p1=p$. It is in $(p)$ and outside $(p^2)$.
- For each $1\le i\le p-2$, the coefficient of $X^i$ is $\binom p{i+1}$. With $j=i+1$ the identity $j\binom pj=p\binom{p-1}{j-1}$ holds in $\mathbb Z$. Since $1\le j<p$, the primality of $p$ gives $p\mid\binom pj$.

So $\Phi_p(X+1)$ is monic and Eisenstein at $p$ over $\mathbb Z$, and over $\mathbb Z_p$ by the same coefficient test. Apply the theorem in $\mathbb Q[X]$ or $\mathbb Q_p[X]$ respectively, then apply $T_{-1}$ in the same polynomial ring to obtain irreducibility of $\Phi_p(X)$.

For $p=2$, the quotient is $(2X+X^2)/X=X+2$. Its leading coefficient is $1$ and its constant coefficient is $2\pmod 4$. The intermediate range is empty, and translation back gives $\Phi_2(X)=X+1$. For $p=5$, the binomial coefficients give
$$
\frac{5X+10X^2+10X^3+5X^4+X^5}{X}
=X^4+5X^3+10X^2+10X+5.
$$
The coefficients below degree four are $5(1,2,2,1)$ in descending order, and the constant term is $5\pmod{25}$. Translation back gives $X^4+X^3+X^2+X+1$. The book's [prime-power conductor examples](19-published-layer-case-studies-ii.md#19314-integral-power-bases-and-discriminants-at-prime-power-conductor) use a separate computation of their shifted coefficients.

## Remarks and limits

- **Where the hypotheses enter.** The UFD and primitivity supply the exact integral factorization in the Gauss step. Positive degree makes $f_K$ a nonunit. The leading coefficient test keeps both degrees under reduction, and the lower coefficient test gives the monomial product. Primality lets the extreme exponents add in the residue domain. The constant-term exclusion from $(\pi^2)$ gives the contradiction back in $R$. A leading coefficient prime to $\pi$ need not be a unit in a UFD. For example, $3X^2+2X+2$ over $\mathbb Z$ is primitive and satisfies the test at $2$.
- **The role of content.** If $f$ has nonunit content $c$ but meets the three divisibility tests in a UFD, then $\pi\nmid c$ by the leading coefficient test. The primitive part still meets the tests by primality and $a_0\notin(\pi^2)$. The scalar $c$ is a unit in $K$, so this also gives field irreducibility. For example, $3(X^2-2)$ is reducible in $\mathbb Z[X]$ and irreducible in $\mathbb Q[X]$. Primitivity is the hypothesis used above to descend to an exact factorization of $f$ and to exclude constant nonunit factors over $R$.
- **Dropping the square condition.** Over $\mathbb Z$ with $\pi=2$, the monic polynomial $(X+2)^2=X^2+4X+4$ meets the leading and lower coefficient tests and reduces to $X^2$. Its constant term is divisible by $4$, and the displayed factorization remains proper over $\mathbb Q$. A pure power modulo $\pi$ by itself permits reducibility.
- **Primality of the modulus.** With $4$ in place of $\pi$, the same polynomial $(X+2)^2$ has leading coefficient $1$, both lower coefficients divisible by $4$, and constant term outside $(16)$. In $\mathbb Z/4\mathbb Z$ it reduces to $X^2$, even though each reduced factor is $X+2$. The lowest-coefficient product can vanish because $2\cdot2=0$ in that quotient.
- **Sufficiency.** The polynomial $X^2+X+1$ is irreducible over $\mathbb Q$ since $4(X^2+X+1)=(2X+1)^2+3$ has no rational zero. Its coefficient of $X$ is $1$, so the unshifted polynomial meets the test at no rational prime. Its shift $X^2+3X+3$ illustrates why changing the variable can reveal the criterion.
- **Existing local examples.** The [ramification-tower](11-ramification-residue-tower.md), [local norm example](11-the-window-bound-vwin.md#114319-cyclic-cup-products-and-the-norm-criterion), and [finite local cohomology](10-congruence-modules-to-sha.md#10415-finite-first-cohomology-for-the-fundamental-local-cocycle) discussions supply their own local arithmetic. The result here gives the irreducibility input, as in the chapter's quadratic $X^2-5$ and translated cyclotomic $X^2+3X+3$.
- **Source boundary.** [Expository] The proofs and calculations here explain the classical criterion of Ferdinand Gotthold Eisenstein. The pinned Mathlib theorem proves irreducibility at a prime ideal in the coefficient ring and its Gauss lemma transfers that result to the fraction field. [Lean, read] In A2, `GroundTheory.LocalField.irreducible_map_of_isEisensteinAt` applies these steps to the integer ring of the same local field $K$. The Lubin–Tate consumer uses the mapped monic polynomial as the minimal polynomial of its root before descending divisibility by monic division. In the Witt-vector consumer, the target of the coefficient map is the specified fraction field `Kunr l a`. The number-field cyclotomic consumer also uses the inverse of translation to remove its shift. These are direct calls in their respective modules. The chapter's exact-root reconstruction via `FitsEx.eps_root` uses the Teichmüller specification. That reconstruction and the DVR construction serve here as reading context. The Eisenstein series elsewhere in the book are automorphic forms and refer to a different construction. [Declaration map, call sites and classical references](../sources/SOURCES.md#eisenstein-irreducibility-source)
