# The Mason–Stothers polynomial abc theorem

## Motivation

A polynomial of degree $d$ can have a single root of multiplicity $d$. A relation $A+B=C$ between coprime polynomials limits how often this can happen. In characteristic zero the largest degree is at most the number of distinct geometric roots of $ABC$ minus one. The relation gives a single auxiliary polynomial that must vanish at least $e-1$ times at each root of $ABC$ of multiplicity $e$.

The functions $A/C$ and $B/C$ on the $t$-line sum to $1$. The roots of $A,B,C$ are the finite points where $A/C$ takes the values $0,1,\infty$, respectively. The [Lüroth companion](06-rational-function-fields-and-luroth.md) explains how the degrees of a reduced fraction measure the degree of the field it generates. [Tsen’s theorem](06-tsen-rational-function-field.md) uses bounded-degree polynomials to find a zero of a form over this field. Our relation already holds, and differentiation constrains the degrees of the given polynomials. The first Hasse–Schmidt derivative in [Chapter 6, §6.3.1](06-stepanovs-method-and-multiplicity.md#631-hasseschmidt-higher-derivations-and-curve-function-fields) is the ordinary derivative used below.

## Examples to keep in view

Work over $\mathbb Q$ and compute $W=AB'-A'B$ in each case.

1. For $t^2+(2t+1)=(t+1)^2$, the distinct roots are $0,-1/2,-1$. The largest degree is $2=3-1$, and $W=-2t(t+1)$. Each double root contributes one linear factor to $W$.
2. Take $(A,B,C)=(t^3,1,t^3+1)$. The three roots of $C$ are simple because $C'=3t^2$ vanishes only at $0$, where $C=1$. Including the root of $A$ gives four distinct roots. The largest degree is $3=4-1$, and $W=-3t^2$. A constant summand is allowed.
3. For $t^2+(t-1)^2=2t^2-2t+1$, the polynomial on the right is $1$ at both $0$ and $1$. Its discriminant is $-4$, so its two geometric roots are distinct. The largest degree is $2<4-1$, and $W=2t(t-1)$. The leading terms cancel in the Wronskian of the two quadratics.
4. For $t+(t-1)=2t-1$, all three roots $0,1,1/2$ are simple. The largest degree is $1<3-1$, and $W=1$. There are no repeated factors to divide out.

## Definitions

Every nonzero $F\in k[t]$ factors uniquely as $F=u\prod_i\pi_i^{e_i}$, where $u\in k^\times$ and the $\pi_i$ are distinct monic irreducibles with $e_i\ge1$. Define
$$
\operatorname{rad}(F)=\prod_i\pi_i,\qquad
D_F=\frac{F}{\operatorname{rad}(F)}=u\prod_i\pi_i^{e_i-1}.
$$
For a nonzero constant the radical is the empty product $1$, and the degree is $0$. The zero polynomial has no factorization of this kind and is outside the domain of our radical and ordinary integer degree. Two polynomials are **coprime** if their monic gcd is $1$. Polynomial division then gives a Bézout identity. A triple is **pairwise coprime** if each pair is coprime. In a relation $A+B=C$, one coprime pair suffices, since a common divisor of any two divides the third.

Write $v_\pi(F)$ for the exponent of an irreducible $\pi$ in $F\ne0$. For a root $\alpha$ in a field containing the coefficients, its multiplicity is $v_{t-\alpha}(F)$ over that field. The **Wronskian** of polynomials $F,G$ is
$$
W(F,G)=FG'-F'G.
$$

## Two derivative lemmas

**Lemma 1.** In characteristic zero, the ordinary derivative on $k(t)$ has kernel $k$.

**Proof.** The product rule gives the quotient rule $(P/Q)'=(P'Q-PQ')/Q^2$ for $Q\ne0$. Multiplying both entries by a nonzero polynomial multiplies the numerator of the rule and its denominator by the same square. Putting equal fractions over a common denominator therefore shows the rule is well defined. Take a nonzero fraction $P/Q$ in lowest terms. If its derivative vanishes, then $P'Q=PQ'$. From $P\mid P'Q$ and a Bézout identity for $P,Q$ we get $P\mid P'$. Likewise $Q\mid Q'$. A nonzero derivative has smaller degree than its polynomial, so both derivatives must be zero. A polynomial of degree $d>0$ with leading coefficient $a$ has derivative with leading term $da t^{d-1}$ in characteristic zero. Thus $P,Q\in k^\times$. All constants, including zero, have zero derivative. $\square$

**Lemma 2.** Suppose $k$ has characteristic zero and $\pi$ occurs in $F$ with exponent $e\ge1$. Then $v_\pi(F')=e-1$. In particular, the monic gcd of $F$ and $F'$ is the monic associate of $D_F$.

**Proof.** Write $F=\pi^e U$ with $\pi\nmid U$. The power and product rules give
$$
F'=\pi^{e-1}(e\pi' U+\pi U').
$$
Modulo $\pi$, the bracket is $e\pi'U$. Each factor is nonzero modulo $\pi$. The integer $e$ is nonzero in $k$, and $\pi'$ is nonzero of smaller degree than $\pi$. Since $k[t]/(\pi)$ is a field, the bracket is nonzero there, proving the exact exponent. The gcd has exponent $\min(e,e-1)=e-1$ at each factor of $F$ and no others. For a nonzero constant $F$, its gcd with $F'=0$ is $1$ and $D_F$ is a unit. Taking $\pi=t-\alpha$ gives the same calculation at a root in any extension of $k$. $\square$

**Counting roots over an algebraic closure.** The coefficient injection $k\hookrightarrow\bar k$ keeps the leading coefficient nonzero and preserves degrees. Mapping each Bézout identity for $A,B,C$ keeps the pairs coprime over $\bar k$. The same argument keeps the distinct $\pi_i$ coprime, so their root sets are disjoint. Each $\pi_i$ has $\gcd(\pi_i,\pi_i')=1$ by the degree drop and irreducibility. This Bézout identity persists after extension, and differentiation commutes with mapping coefficients. A repeated root would vanish in both $\pi_i$ and $\pi_i'$ by the product rule. Thus $\pi_i$ splits into $\deg\pi_i$ distinct linear factors, each occurring in $F$ with multiplicity $e_i$. Hence $\deg\operatorname{rad}(F)$ equals the number of distinct roots of $F$ over $\bar k$.

## The polynomial abc theorem

**Theorem.** Let $k$ be a field of characteristic zero. Let $A,B,C\in k[t]$ be nonzero and pairwise coprime, with $A+B=C$. If at least one is nonconstant, then
$$
\max(\deg A,\deg B,\deg C)\le\deg\operatorname{rad}(ABC)-1.
$$

**Proof.** Put $W=W(A,B)$. If $W=0$, division by $AB$ gives $A'/A=B'/B$. The quotient rule then gives $(A/B)'=0$. Lemma 1 makes $A=\lambda B$ for $\lambda\in k^\times$. Coprimality makes $B$ a unit. Then $A,B$ and their sum $C$ are all constants, a contradiction. Thus $W\ne0$. Expanding $C=A+B$ and $C'=A'+B'$ gives
$$
W=AB'-A'B=AC'-A'C=CB'-C'B.
$$
Indeed $AC'-A'C=A(A'+B')-A'(A+B)$ and $CB'-C'B=(A+B)B'-(A'+B')B$ both reduce to $AB'-A'B$.

Let $\pi^e$ be the exact power of an irreducible $\pi$ in $ABC$. Pairwise coprimality places all $e$ copies in exactly one factor.

- If $\pi^e\mid A$, then $\pi^{e-1}\mid A'$ by Lemma 2. Both $AB'$ and $A'B$ are divisible by $\pi^{e-1}$.
- If $\pi^e\mid B$, the first term of $AB'-A'B$ contains $B'$ and the second contains $B$, giving $\pi^{e-1}$ in both.
- If $\pi^e\mid C$, use $AC'-A'C$. Its terms contain $C'$ and $C$, respectively, so both are multiples of $\pi^{e-1}$.

The powers belonging to distinct $\pi$ are coprime, so their product divides $W$. Multiplying this divisor by the unit in $D_{ABC}$ preserves divisibility. Thus $D_{ABC}\mid W$ in $k[t]$. Over $\bar k$ the same argument gives the factor $(t-\alpha)^{e-1}$ at each root $\alpha$ of multiplicity $e$.

Let $a=\deg A$, $b=\deg B$, $c=\deg C$ and $r=\deg\operatorname{rad}(ABC)$. Nonzero divisibility gives $a+b+c-r=\deg D_{ABC}\le\deg W$. In each expression for $W$, every nonzero summand has degree at most the sum of the degrees of the two chosen polynomials minus one. This also works when a constant makes one derivative zero. We obtain
$$
\begin{aligned}
a+b+c-r &\le\deg W\le a+b-1 &&\Longrightarrow c\le r-1,\\
a+b+c-r &\le\deg W\le a+c-1 &&\Longrightarrow b\le r-1,\\
a+b+c-r &\le\deg W\le c+b-1 &&\Longrightarrow a\le r-1.
\end{aligned}
$$
This gives the stated maximum. $\square$

## Polynomial Fermat in characteristic zero

**Corollary.** For an integer $n\ge3$, if nonzero pairwise coprime polynomials $X,Y,Z\in k[t]$ over a field of characteristic zero satisfy $X^n+Y^n=Z^n$, then all three are constants.

**Proof.** Suppose $d=\max(\deg X,\deg Y,\deg Z)>0$. The powers are nonzero and remain pairwise coprime because taking positive powers preserves the sets of irreducible factors. The same observation gives $\operatorname{rad}(X^nY^nZ^n)=\operatorname{rad}(XYZ)$. Applying abc to the powers yields
$$
nd\le\deg\operatorname{rad}(XYZ)-1
\le\deg X+\deg Y+\deg Z-1
\le 3d-1.
$$
But $nd\ge3d$ for $n\ge3$, a contradiction. Thus $d=0$. $\square$

The constant solutions are exactly the triples in $(k^\times)^3$ satisfying the scalar Fermat equation in $k$. For instance, over $\mathbb C$ the constants $(1,1,2^{1/n})$ give a solution. If a zero coordinate is allowed and pairwise coprimality is retained, each of the other two coordinates must be a unit, since $\gcd(0,F)$ is the monic associate of $F$ for $F\ne0$. At exponent $2$, the squares of $2t$ and $1-t^2$ sum to the square of $1+t^2$. Both $1-t^2$ and $1+t^2$ have value $1$ at $0$, and their sum is $2$, so the triple is pairwise coprime.

## Remarks on the hypotheses and on Stepanov’s method

**Common factors.** Over $\mathbb Q$, take $A=t^3$, $B=t^2$, $C=t^2(t+1)$. Then $A+B=C$ and $\operatorname{rad}(ABC)=t(t+1)$, so the proposed bound gives $3\le1$. The prime $t$ occurs in all three terms. The product has $t$-exponent $7$, whereas $W=-t^4$ has $t$-exponent $4$. The required $t^6$ divisibility fails even with $W\ne0$.

**Positive characteristic.** Over $\mathbb F_p$ take $A=t^p$, $B=1$, $C=(t+1)^p$. Frobenius gives $A+B=C$ and pairwise coprimality follows from the disjoint root sets $\{0\}$ and $\{-1\}$. The radical has degree $2$, so the proposed bound gives $p\le1$. The derivatives all vanish and $A/B=t^p$ is nonconstant. For every prime $p\ge3$ this also gives a polynomial Fermat solution of exponent $p$ with base triple $(t,1,t+1)$. The pinned Mathlib abc theorem includes the all-derivatives-zero alternative. [Pinned declaration and proof](../sources/SOURCES.md#ch06-mason-stothers-sources)

**Comparison with Stepanov.** Both arguments bound a sum of forced local vanishing orders by the degree of a nonzero auxiliary object. On the affine line this is a polynomial degree bound. On a smooth projective curve it is the equality of the degrees of the zero and pole divisors of a nonzero rational function. Here a given identity supplies $W$ and forces an order of at least $e-1$ at an existing root of multiplicity $e$. Coprimality assigns that root to one factor, and characteristic zero guarantees that $W$ survives. In Stepanov’s finite-field method one constructs an auxiliary function to vanish to a chosen order $m$ at many $\mathbb F_q$-points, often using Hasse derivatives and the special behavior of $q$-th powers. The construction must give a nonzero function with controlled poles. The resulting bound counts rational points, while abc bounds degrees in a prescribed polynomial relation. This analogy belongs to the classical motivation for P7. The archive’s chain bounds take their hypotheses from the P7 data. [Chapter 6, §6.1](06-stepanovs-method-and-multiplicity.md#61-motivation) · [P7 source boundary](../sources/SOURCES.md#ch06-mason-stothers-sources)

**Sources and scope.** The pinned Mathlib polynomial abc theorem and the polynomial Fermat proof have complete proof bodies [Lean, read]. Mathlib uses $a+b+c=0$ and writes the abc inequality with $+1$ on the left. Set $c=-C$ to match the theorem above. The rational derivative kernel, the geometric root count, and the direct characteristic-zero Fermat deduction are given here in textbook form [Expository]. [Declaration-by-declaration sources](../sources/SOURCES.md#ch06-mason-stothers-sources)
