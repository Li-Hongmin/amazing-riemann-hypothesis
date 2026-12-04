# Chevalley–Warning and nonzero common zeros

## Motivation [Expository]

The finite Fourier companions count vanishing coefficients over $\mathbb C$ by exploiting cancellation in a finite sum. Here the sum takes values in the finite field itself. We will turn each polynomial equation into a factor that is $1$ when the equation holds and $0$ otherwise. A bound on the total degree of the product then forces its evaluation sum to vanish. In characteristic $p$ this is an integer congruence modulo $p$. [Chapter 5, finite-field multiplicative groups](05-the-square-root-barrier-core-gm.md#5316-cyclic-multiplicative-groups-of-finite-fields) · [Finite Fourier support](FINITE_ABELIAN_FOURIER_SUPPORT_AND_EQUALITY_TEXTBOOK_EN.md) · [Prime-order Fourier minors](PRIME_CYCLIC_FOURIER_UNCERTAINTY_TEXTBOOK_EN.md)

## Three counts by hand [Expository]

**A ternary quadratic over $\mathbb F_3$.** Let $f=X^2+Y^2+Z^2$. The squares of $0,1,2$ in that order are $0,1,1$. Thus the value of $f$ is the number of nonzero coordinates reduced modulo $3$. The complete count is

| Nonzero coordinates | Number of triples | Value of $f$ in $\mathbb F_3$ |
| --- | --- | --- |
| $0$ | $1$ | $0$ |
| $1$ | $3\cdot 2=6$ | $1$ |
| $2$ | $3\cdot 2^2=12$ | $2$ |
| $3$ | $2^3=8$ | $0$ |

There are $27$ triples, and the zeros are the origin and the eight triples in $\{1,2\}^3$. The count is $9$, divisible by $3$. The total degree is $2<3$.

**A linear equation and a redundant equation over $\mathbb F_4$.** Put $K=\mathbb F_2[T]/(T^2+T+1)$ and write $\alpha$ for the class of $T$. The quadratic has no root in $\mathbb F_2$, so $K$ is a field with elements $0,1,\alpha,\alpha+1$. We have $\alpha^2=\alpha+1$, $\alpha(\alpha+1)=1$ and $\alpha^3=1$. Take $f_1=X+\alpha Y+Z$ and $f_2=\alpha f_1$. Both have degree $1$, so $1+1<3$. For each pair $(y,z)$ the unique admissible $x$ is $\alpha y+z$. The table gives that $x$ for every pair.

| $y$ and $\alpha y$ | $z=0$ | $z=1$ | $z=\alpha$ | $z=\alpha+1$ |
| --- | --- | --- | --- | --- |
| $0$, $0$ | $0$ | $1$ | $\alpha$ | $\alpha+1$ |
| $1$, $\alpha$ | $\alpha$ | $\alpha+1$ | $0$ | $1$ |
| $\alpha$, $\alpha+1$ | $\alpha+1$ | $\alpha$ | $1$ | $0$ |
| $\alpha+1$, $1$ | $1$ | $0$ | $\alpha+1$ | $\alpha$ |

All $16$ triples from the table satisfy the redundant equation. The other $64-16=48$ fail the first equation. The nonzero elements are $1,\alpha,\alpha^2$, and all cube to $1$. Consequently $(1-f_1(x,y,z)^3)(1-f_2(x,y,z)^3)$ contributes $16$ copies of $1$ in $K$ and $48$ copies of $0$. In $K$ that sum is zero because $1+1=0$. The field sum gives $2\mid 16$. The integer count also gives $4\mid 16$. The cast to $K$ sends both $2$ and $4$ to zero, so the field-sum calculation alone cannot distinguish their residue classes modulo $4$.

**A binary quadratic at the degree boundary.** For $g=X^2+Y^2$ the entries below give all nine values in $\mathbb F_3$.

| $x$ and $x^2$ | $y=0$ | $y=1$ | $y=2$ |
| --- | --- | --- | --- |
| $0$, $0$ | $0$ | $1$ | $1$ |
| $1$, $1$ | $1$ | $2$ | $2$ |
| $2$, $1$ | $1$ | $2$ | $2$ |

Here $\deg g=2=n$. There is exactly one zero, so both characteristic divisibility and the existence of a nonzero zero can fail at equality.

## Definitions [Expository]

Write $K=\mathbb F_q$ with characteristic $p$, where $q=p^a$ with $a\ge 1$, and take $n\ge 1$. For $\nu=(\nu_1,\ldots,\nu_n)\in\mathbb N^n$, set $X^\nu=\prod_{j=1}^n X_j^{\nu_j}$ and $|\nu|=\sum_{j=1}^n\nu_j$. The *total degree* of $f=\sum_\nu c_\nu X^\nu$ is the largest $|\nu|$ among its nonzero coefficients. We use $\deg 0=0$, so zero equations contribute zero to the degree budget. A polynomial is *homogeneous of degree $d$* if all its nonzero monomials have total degree $d$. The zero polynomial satisfies this support condition in every degree.

Let $Z=\{x\in K^n:f_i(x)=0\text{ for all }1\le i\le r\}$ and write $N=|Z|$ in the integers. For a nonnegative integer $m$, write $[m]_K=m\cdot 1_K$. The defining property of characteristic $p$ gives $[m]_K=0$ exactly when $p\mid m$, by dividing $m$ by $p$ and using the minimality of $p$. In particular $[q]_K=0$ and $[q-1]_K=-1_K$.

## Lemmas [Expository]

**Why the multiplicative group is cyclic.** Let $m=q-1$ and let $E$ be the least common multiple of the orders of the elements of $K^\times$. Each order divides $m$ by the coset count, so $E\mid m$. The polynomial $T^E-1$ has the $m$ nonzero field elements as roots. A nonzero polynomial of degree $E$ has at most $E$ distinct roots, since division by $T-b$ at a root $b$ removes that root and lowers the degree. Thus $E=m$. For every prime power $\ell^v$ exactly dividing $E$, some element has order divisible by $\ell^v$. Raising it to its order divided by $\ell^v$ gives an element of order $\ell^v$. Multiply these elements. They commute, and their orders are pairwise coprime. If the product has $k$th power $1$, raising that identity to $E/\ell^v$ shows $\ell^v\mid k$ for every such $\ell$. The product has order $E=m$ and generates $K^\times$. For $m=1$ the identity is the generator. [Chapter 5 cyclicity proof](05-the-square-root-barrier-core-gm.md#5316-cyclic-multiplicative-groups-of-finite-fields)

**Lemma 1 (power sums).** For every integer $e\ge 0$,
$$
S(e)=\sum_{t\in K}t^e=
\begin{cases}
0 & e=0,\\
-1_K & e>0\text{ and }(q-1)\mid e,\\
0 & e>0\text{ and }(q-1)\nmid e.
\end{cases}
$$

**Proof.** For $e=0$, the constant monomial evaluates to $1$ even at $0$. The sum is $[q]_K=0$. For positive $e$ the zero element contributes zero. If $q-1$ divides $e$, every nonzero element contributes $1$ and the sum is $[q-1]_K=-1_K$. Otherwise a generator $u$ satisfies $u^e\ne 1$. Multiplication by $u$ permutes $K^\times$, so
$$
\sum_{t\in K^\times}t^e=\sum_{t\in K^\times}(ut)^e
=u^e\sum_{t\in K^\times}t^e.
$$
Since $1-u^e$ is invertible, this sum vanishes. For $q=2$ there is no positive exponent in the last case. $\square$

**Lemma 2 (summing a low-degree polynomial).** If $P\in K[X_1,\ldots,X_n]$ has $\deg P<n(q-1)$, then $\sum_{x\in K^n}P(x)=0$ in $K$.

**Proof.** Expand $P$ into monomials and exchange the finite coefficient and point sums. For each term, repeated distributivity gives
$$
\sum_{x\in K^n} c_\nu X^\nu(x)
=c_\nu\prod_{j=1}^{n}\left(\sum_{t\in K}t^{\nu_j}\right).
$$
Indeed, with the other coordinates fixed, summation in one coordinate pulls out all the factors independent of that coordinate. Repeat in the remaining coordinates. If every $\nu_j\ge q-1$, then $|\nu|\ge n(q-1)$, contrary to the strict degree bound. Thus some $\nu_j<q-1$. If it is zero, the corresponding factor is $[q]_K=0$. If it is positive, it is too small to be a multiple of $q-1$, and Lemma 1 gives zero again. Every summand in the monomial expansion vanishes after summing over the points. The zero polynomial gives the empty expansion. $\square$

## Chevalley–Warning and the homogeneous corollary [Expository]

**Theorem (Chevalley–Warning divisibility).** Let $f_1,\ldots,f_r\in K[X_1,\ldots,X_n]$. If $\sum_{i=1}^r\deg f_i<n$, then $p\mid N$.

**Proof.** Define the polynomial
$$
I(X)=\prod_{i=1}^r\left(1-f_i(X)^{q-1}\right).
$$
At any point $x$, the factor for $i$ is $1$ if $f_i(x)=0$, because $q-1>0$. If $f_i(x)\ne0$, its $(q-1)$st power is $1$ by the order of $K^\times$, and the factor is zero. Hence $I(x)$ is exactly the indicator of $Z$ with values in $K$, and $\sum_{x\in K^n}I(x)=[N]_K$.

In any product of polynomials, the monomials come from adding exponents, and cancellation can only remove monomials. Thus each $f_i^{q-1}$ has degree at most $(q-1)\deg f_i$. Adding the constant $1$ preserves this upper bound, even when the resulting factor is the zero polynomial. Multiplying the factors gives
$$
\deg I\le(q-1)\sum_{i=1}^r\deg f_i<n(q-1).
$$
Lemma 2 gives $[N]_K=0$. The characteristic property gives $p\mid N$. The conventions also cover an empty system, whose indicator is $1$, and a system with a nonzero constant equation, whose indicator is $0$. $\square$

**Corollary (a nonzero common zero).** If the $f_i$ are homogeneous of positive degrees $d_i$ with $\sum_i d_i<n$, then some $x\in K^n\setminus\{0\}$ satisfies every equation.

**Proof.** All positive-degree homogeneous forms vanish at the origin. If a form is zero, its actual total degree is $0$ under our convention and the degree bound still holds. Thus $N\ge 1$, and the theorem implies $N\ge p\ge 2$. At least one solution is distinct from the origin. Homogeneity is used here to supply the first solution. In fact any system under the same degree bound with a known solution has a second one. $\square$

## Remarks [Expository]

**What survives at equality.** For the binary quadratic above the indicator over $\mathbb F_3$ is $1-X^4-2X^2Y^2-Y^4$. The constant and pure powers sum to zero over the grid because a missing variable contributes $S(0)=0$. The mixed term contributes $-2S(2)^2=-2=1$ in $\mathbb F_3$. Its two exponents are both $q-1=2$. Equality at the degree boundary allows this term and explains the nonzero field sum.

**The modulus.** When $q=p$, the characteristic modulus and the field cardinality agree. In an extension field the same proof yields $N\equiv0\pmod p$. Ax–Katz is a separate divisibility theorem. For a nonempty system of positive degrees with $D=\sum_i\deg f_i<n$ and $d=\max_i\deg f_i$, it gives $q^{\lceil(n-D)/d\rceil}\mid N$, in particular $q\mid N$. The field-sum proof only reads the characteristic congruence. [Ax's paper](https://doi.org/10.2307/2373163) · [Katz, Theorem 1.0, pp. 485–486](https://www.math.mcgill.ca/goren/SeminarOnCohomology/Katz.pdf#page=2)

**Classical attribution.** Chevalley proved the exclusion of a unique solution, and Warning proved the characteristic divisibility. Their papers appeared consecutively in volume 11 of the Hamburg journal in 1935. The modern account of Clark, Forrow and Schmitt states the two conclusions as Theorem 1.1(a)–(b), p. 1 of arXiv v2, and distinguishes them from Warning's second theorem on p. 2. [Chevalley, pp. 73–75](https://doi.org/10.1007/BF02940714) · [Warning, pp. 76–83](https://doi.org/10.1007/BF02940715) · [Modern statement, pp. 1–2](https://arxiv.org/pdf/1404.7793v2#page=1) · [Lidl and Niederreiter, *Finite Fields*, 2nd ed., Theorem 6.8 and Corollary 6.9, p. 273](https://doi.org/10.1017/CBO9780511525926.008)

## Correspondence with the fixed Lean sources [Lean, read]

**One-coordinate sum.** `FiniteField.sum_pow_units` constructs the power character on the units. The cyclic generator detects whether it is trivial, and the nontrivial sum is computed via equal fibers over a cyclic image and a geometric series. The unit count in the trivial case casts to $-1_K$. `FiniteField.sum_pow_lt_card_sub_one` handles exponent zero by the full field cardinality, and for a positive exponent removes the zero term before applying the unit formula. [Pinned finite-field source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/FieldTheory/Finite/Basic.lean#L274-L325)

**Actual production.** `MvPolynomial.sum_eval_eq_zero` expands over support, interchanges sums, and obtains the small coordinate from `exists_degree_lt`. It groups points by all other coordinates and uses the one-coordinate sum in each fiber. The body of `char_dvd_card_solutions_of_sum_lt` constructs the indicator, identifies its sum with the cast of the subtype cardinality, applies the characteristic criterion, and checks the strict degree bound. The unary, binary, and full finite-type versions specialize this body. [Pinned Mathlib proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/FieldTheory/ChevalleyWarning.lean#L55-L194)

**Archive applications.** A2's `GlobalTheory.NonzeroIsotropic.exists_nonzero_isotropic` uses the unary theorem for a ternary quadratic. The origin proves that the solution type is inhabited, so cardinality divisible by the prime characteristic supplies another point. `GlobalTheory.NormUnits.exists_point_mod` uses the same step over a finite residue field and lifts the coordinates to integral elements, at least one of norm one. A2 also uses the one-variable power sums directly in its Stickelberger calculations. These local source calls give the scope of the archive comparison. [Declaration and consumer map](../sources/SOURCES.md#ch05-chevalley-warning)

[Return to Chapter 5](05-the-square-root-barrier-core-gm.md#chevalley-warning-companion)
