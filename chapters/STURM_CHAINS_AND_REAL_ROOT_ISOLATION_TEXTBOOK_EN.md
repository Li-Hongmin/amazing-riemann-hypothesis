# Sturm chains, repeated roots, and real root isolation

[Chapter 6](06-stepanovs-method-and-multiplicity.md) · [Sources and declaration map](../sources/SOURCES.md#sturm-chains-sources)

## Motivation

A real polynomial can touch the axis and turn back. It can also cross the axis twice between two sample points. In both cases the signs at the ends can agree even though the interval contains roots. Sturm's idea is to evaluate a whole list of polynomials at each end. The list comes from Euclidean division, and its variation falls by one at each distinct real root.

The [power-basis discussion in Chapter 5](05-the-square-root-barrier-core-gm.md#53110-power-bases-from-the-quotient-ring-remainders-multiplication-matrices-and-transport) uses the unique low-degree remainder to represent a polynomial class. Its [separable gcd](05-the-square-root-barrier-core-gm.md#53111-the-separable-greatest-common-divisor-in-the-primitive-element-proof) and [root multiset](05-the-square-root-barrier-core-gm.md#53112-root-multisets-and-separable-root-counting) discussions give the two algebraic inputs here. Over an ordered field the signs of the representatives matter as well. The negative sign in the remainder recurrence is what makes the internal sign changes cancel.

Chapter 6's Newton companions group roots by valuation and use multiplicities in horizontal lengths and closed-ball counts. Here the independent variable moves in the real order and the count is over a real interval. The Newton source reading concerns the last maximizing coefficient, bounds for the closed-ball calculation, and their specified consumers. The real-interval proof below is a classical supplement. [Newton slope factorization](NEWTON_SLOPE_FACTORIZATION_TEXTBOOK_EN.md) · [Closed-ball root counts](NONARCHIMEDEAN_CLOSED_BALL_ROOT_COUNT_TEXTBOOK_EN.md)

Allow 60–90 minutes for the proof and two calculations, and another 20–30 minutes to do the checks at the end. The prerequisites are polynomial division over a field, the factor theorem, the product rule for the formal derivative, and continuity of real polynomial evaluation. The monic irreducible factorization used below is developed in [Chapter 13](13-monic-polynomial-factorization.md).

## A first example [Expository]

Let $f=X^2-1$. The negative remainder of $f$ by $2X$ is $1$, because $f=(X/2)(2X)-1$. The next remainder is zero. The chain is therefore $(X^2-1,2X,1)$. At $-2$ it has signs $(+,-,+)$ with two variations, and at $2$ it has signs $(+,+,+)$ with none. At $0$ the list is $(-,0,+)$, which has one variation after zero is deleted. Immediately on either side of $0$ there is still one variation. The root of $2X$ at $0$ is a first example of how an auxiliary zero can leave the variation unchanged.

Appending the ordinary remainder without negating it gives $(X^2-1,2X,-1)$. The endpoint words $(+,-,-)$ and $(+,+,-)$ both have one variation. Their difference is zero, even though $-1$ and $1$ both lie in $(-2,2)$. At $0$ the entries on either side of the middle zero are both negative. The invalid variation jumps from zero to two as $x$ crosses $0$. Making each term monic can make precisely this kind of sign error.

## Definitions [Expository]

Let $p\in\mathbb R[X]$ be nonzero. Write $d=\gcd(p,p')$ for the **monic** gcd and put $f=p_{\mathrm{sf}}=p/d$. A nonzero constant $p$ gives $d=1$. For a nonzero polynomial $h$, the multiplicity of $r$ is the largest $m\ge 0$ such that $(X-r)^m$ divides $h$. A root is simple if $m=1$. A polynomial is square-free if no square of a nonconstant irreducible divides it.

For nonconstant $f$, start with $s_0=f$ and $s_1=f'$, and whenever the remainder is nonzero set
$$
s_{i+1}=-\operatorname{rem}(s_{i-1},s_i),\qquad
s_{i-1}=q_i s_i-s_{i+1}.
$$
End the list at the last nonzero polynomial $s_m$. Thus the final division has identity $s_{m-1}=q_m s_m$ and the terminal zero remainder is omitted. For constant $f$, use the one-term chain $(f)$.

The **sign word** at $x$ is the list of signs of $s_0(x),\ldots,s_m(x)$. Delete every entry equal to zero and let $V(x)$ be the number of disagreements between consecutive remaining signs. A word of length at most one has variation zero. Deleting a zero in a sign word is an evaluation rule. The polynomial producing it remains in the chain.

## Lemma 1. The square-free quotient preserves the root set [Expository]

Over any field of characteristic zero, write the unique monic irreducible factorization as $p=c\prod_j P_j^{e_j}$ with $c$ a nonzero scalar. Then
$$
d=\prod_j P_j^{e_j-1},\qquad f=c\prod_j P_j,\qquad \gcd(f,f')=1.
$$

**Proof.** Fix a factor $P$ occurring with exponent $e$ and write $p=P^e H$ with $P\nmid H$. The product rule gives
$$
p'=P^{e-1}(eP'H+PH').
$$
The derivative $P'$ has smaller degree than $P$ and is nonzero, since the leading term differentiates to a nonzero term in characteristic zero. In the field of residues modulo $P$, the classes of $e$, $P'$ and $H$ are all nonzero. The parenthesis therefore has nonzero residue and the exponent of $P$ in $p'$ is exactly $e-1$. Taking the smaller exponent in the gcd yields the formula for $d$. Applying the same argument with $e=1$ gives $\gcd(f,f')=1$. If $p$ is constant, the formulas are empty products and the monic gcd with zero is $1$.

At a real point $r$, the linear factor $X-r$ divides $p$ exactly when it divides $f$. Its exponent in $f$ is one. In particular, writing $f=(X-r)h$ at a real root gives $h(r)=f'(r)\ne0$. ∎

## Lemma 2. The last entry and the neighbours [Expository]

The chain is finite, its last term is a nonzero constant, and no consecutive entries share a root. If an interior term $s_i$ vanishes at $t$, its two neighbours have nonzero opposite signs at $t$.

**Proof.** For nonconstant $f$, the degrees drop from $f$ to $f'$ and again at every appended, nonzero remainder. The final division is exact. The identity $s_{i-1}=q_i s_i-s_{i+1}$ makes the common divisors of $(s_{i-1},s_i)$ exactly the common divisors of $(s_i,s_{i+1})$. By the last division, the final term is a gcd up to multiplication by a nonzero constant. Lemma 1 makes it a nonzero constant. A common root of consecutive terms would give the common divisor $X-t$, which would also divide the gcd. For an interior zero, evaluation gives $s_{i-1}(t)=-s_{i+1}(t)$, and neither value can be zero. The one-term chain has a nonzero constant by definition. ∎

## Lemma 3. The local change of variation [Expository]

For each $t\in\mathbb R$, the one-sided values $V(t^-)$ and $V(t^+)$ exist. At a point where $f(t)\ne0$ they both equal $V(t)$. At a root of $f$, $V(t^-)=V(t^+)+1$ and $V(t)=V(t^+)$.

**Proof.** Every chain term is continuous because it is a finite sum of monomials. Each term is a nonzero polynomial and has finitely many real zeros, by repeated use of the factor theorem and the degree bound. The union of their zero sets is finite. Near $t$, a term whose value at $t$ is nonzero keeps its sign, and all signs are fixed on each sufficiently small punctured side of $t$ by continuity and the intermediate value theorem.

First examine an interior zero at index $i$. Its neighbours keep opposite signs. The two adjacent pairs indexed by $(i-1,i)$ and $(i,i+1)$ contribute exactly one disagreement on either punctured side, regardless of the sign of $s_i$. At $t$, deleting $s_i(t)$ joins the two opposite signs and gives the same one disagreement. If several interior terms vanish together, their indices are nonadjacent by Lemma 2. The two edges accounted for at one zero are distinct from the edges at any other zero. Two such groups can share a nonzero neighbour, which does not double-count an edge. Every edge outside those groups and outside a possible first edge at a zero of $f$ has fixed signs.

Now suppose $s_0(t)=f(t)=0$. We have $s_1(t)=f'(t)=h(t)\ne0$ for $h=f/(X-t)$. Since $h$ and $s_1$ have the same sign near $t$, $s_0(x)=(x-t)h(x)$ has the opposite sign from $s_1(x)$ on the left and the same sign on the right. The first pair contributes one on the left and zero on the right. At $t$ deleting the first entry removes that pair and gives zero. The contribution of all internal zeros is already accounted for. The final term never vanishes. These facts give the claimed identities, including when a first-term zero and interior zeros coincide. ∎

## Sturm's theorem and endpoint conventions [Expository]

**Theorem.** If $a<b$ are finite and $p(a)p(b)\ne0$, the number of **distinct** real roots of $p$ in $(a,b)$ is $V(a)-V(b)$.

**Proof.** The real roots of $p$ and $f$ coincide by Lemma 1. List in increasing order all points in $(a,b)$ where any chain term vanishes. Between two such points each sign is constant by continuity. By Lemma 3 an interior zero of an auxiliary term contributes no net change, and each zero of $f$ contributes a drop of one. Sum the differences of the consecutive one-sided values. The nonroot endpoint identities in Lemma 3 identify the two outer values with $V(a)$ and $V(b)$, including if an auxiliary term vanishes at either endpoint. For a nonzero constant the variation and root count are both zero. ∎

**Finite endpoints.** For arbitrary finite $a<b$ the same sum gives the following counts. The signs $a^+$ and $a^-$ denote approach from the right and left, respectively, and likewise for $b$.

| Interval | Number of distinct roots |
| --- | --- |
| $(a,b)$ | $V(a^+)-V(b^-)$ |
| $[a,b)$ | $V(a^-)-V(b^-)$ |
| $(a,b]$ | $V(a^+)-V(b^+)$ |
| $[a,b]$ | $V(a^-)-V(b^+)$ |

For example $V(a^-)-V(a^+)$ adds exactly the root at $a$ when present. The deletion value $V(t)$ is the right-hand value for the chain used here, so $V(a)-V(b)$ counts $(a,b]$ even when the endpoints are roots. To compute a one-sided word at a rational $t$, factor each nonzero chain term as $s_i=(X-t)^k H_i$ with $H_i(t)\ne0$. Use the sign of $H_i(t)$ on the right and that sign multiplied by $(-1)^k$ on the left. Repeated exact division by $X-t$ and evaluation of the quotients determine $k$ and $H_i(t)$, including $k=0$.

**Infinite endpoints.** Let $c_i$ and $n_i$ be the leading coefficient and degree of $s_i$. The eventual sign as $x\to+\infty$ is the sign of $c_i$, and as $x\to-\infty$ it is the sign of $(-1)^{n_i}c_i$. Indeed $s_i(x)/x^{n_i}$ tends to $c_i$ at both ends because every lower term becomes a negative power of $x$. The formula also holds for a constant. Use the two eventual words to define $V(-\infty)$ and $V(+\infty)$. All chain zeros are confined to a finite interval, so replacing an infinite endpoint by a sufficiently far finite endpoint leaves the corresponding count and variation unchanged.

## Exact isolation over the rationals [Expository]

Suppose $p\in\mathbb Q[X]$. The monic gcd and $f$ can be computed in $\mathbb Q[X]$. The same gcd is valid in $\mathbb R[X]$ because the exact divisibilities and a Bézout identity for $d$ survive coefficient inclusion. Each subsequent quotient and remainder has the same image as its real counterpart by uniqueness of division. Thus every rational endpoint evaluation or one-sided sign calculation is exact rational arithmetic.

**A finite initial interval.** If $f=\sum_{i=0}^n a_iX^i$ has $n\ge1$, take $M=\max_{i<n}|a_i/a_n|$ and $B=2+M$. For $|x|\ge B$,
$$
\frac{\bigl|\sum_{i<n}a_ix^i\bigr|}{|a_nx^n|}
\le M\sum_{j=1}^n |x|^{-j}
\le \frac{M}{|x|-1}<1 .
$$
The leading term therefore dominates and all real roots lie strictly between $-B$ and $B$. A constant requires no interval.

**Subdivision.** Count the roots of the current open interval $(u,v)$ using the one-sided formula. Discard it if the count is zero and keep it as an isolating interval if the count is one. If it has two or more, put $w=(u+v)/2$, record the exact point $w$ separately if $f(w)=0$, and process $(u,w)$ and $(w,v)$. These three sets partition $(u,v)$, and the count at the point is zero or one. Open endpoints prevent omission or double counting when a split point is a root. Kept open intervals are pairwise disjoint and disjoint from recorded points. Each nonempty output contains one root, and the count identity ensures all roots are accounted for. For a prescribed interval with rational endpoints, start with its open interior intersected with $(-B,B)$. Discard an empty intersection and test any included endpoints separately.

**Termination.** If there is at most one distinct real root, the first count stops the process. Otherwise let $\delta$ be the minimum distance between two distinct real roots. It is strictly positive because the root set is finite. A depth-$k$ open descendant of $(-B,B)$ has length $2B/2^k$. Choose a finite depth $k$ at which that is at most $\delta$. No such open interval can contain two roots, since the distance between any two of its points is strictly smaller than its length. The tree has at most two children per vertex and depth at most $k$, so it has finitely many vertices. Knowing the numeric value of $\delta$ is unnecessary for the stopping test. Degree descent terminates the calculation of the sign chain. Shrinking lengths and the finite separation of the roots terminate the subdivision.

**A variant with nonroot endpoints throughout.** Put $n+1$ distinct rational candidates in the central third of $(u,v)$. The degree bound ensures at least one is a nonroot, which can be found by exact evaluation. Split there. Both children have length at most two thirds of the parent's length. The same separation proof yields finite depth and every output is an open rational interval with nonroot endpoints. Exact rational roots can be left inside such intervals.

## Recovering multiplicities [Expository]

Group the monic irreducible factors of $p$ by their exponents. Write
$$
p=c\prod_{j\ge1} h_j^j,\qquad h_j=\prod_{e_i=j}P_i.
$$
The $h_j$ are monic, square-free, pairwise coprime, and almost all are $1$. A real root occurring in $h_j$ has multiplicity $j$ in $p$. Thus, if $N_{h_j}(I)$ denotes the distinct-root count from the appropriate endpoint formula for $h_j$ on $I$, the count for $p$ with multiplicity is $\sum_{j\ge1}jN_{h_j}(I)$. To label one isolating interval, find the unique layer having count one there. For a recorded rational point use exact evaluation of the layers.

The layers can themselves be recovered without factoring into irreducibles. Start with the monic part $D_0=p/c$ and define $D_{i+1}$ as the monic gcd of $D_i$ with its derivative. Lemma 1 shows that the exponent of $P$ in $D_i$ is $\max(e_P-i,0)$, by induction on $i$. Therefore $E_i=D_{i-1}/D_i$ for $i\ge1$ contains $P$ once exactly when $e_P\ge i$, and $h_i=E_i/E_{i+1}$. A nonconstant $D_i$ decreases in degree at each step. Once $D_i=1$, all subsequent terms are $1$. This proves both the recovery and its stopping criterion.

## Two complete calculations [Expository]

### A. A double root and two endpoints that are roots

Take $p=X^4-X^2$ and ask for the roots in $(-1,1)$ and in $[-1,1]$. Ordinary Euclidean division of $p$ and $p'=4X^3-2X$ gives
$$
p=(X/4)p'-X^2/2,\quad
p'=(-8X)(-X^2/2)-2X,\quad
-X^2/2=(X/4)(-2X).
$$
The ordinary remainder list ends at $-2X$, whose monic normalization is $d=X$. Consequently $f=X^3-X$. All the divisions for the Sturm chain are
$$
\begin{aligned}
X^3-X&=(X/3)(3X^2-1)-(2/3)X,\\
3X^2-1&=(9X/2)((2/3)X)-1,\\
(2/3)X&=((2/3)X)\cdot1+0 .
\end{aligned}
$$
The whole chain is $(X^3-X,\,3X^2-1,\,(2/3)X,\,1)$. The following words retain zeros before deletion. For instance at $x=\pm 1/2$ the second entry is $-1/4$. Near $x=0$ its sign is still negative and the first and third entries vanish together at zero.

| Endpoint or side | Sign word | Variation |
| --- | --- | ---: |
| $-\infty$ | `- + - +` | 3 |
| $-3/2$ | `- + - +` | 3 |
| $-1^-$ | `- + - +` | 3 |
| $-1$ | `0 + - +` | 2 |
| $-1^+$ | `+ + - +` | 2 |
| $-1/2$ | `+ - - +` | 2 |
| $0^-$ | `+ - - +` | 2 |
| $0$ | `0 - 0 +` | 1 |
| $0^+$ | `- - + +` | 1 |
| $1/2$ | `- - + +` | 1 |
| $1^-$ | `- + + +` | 1 |
| $1$ | `0 + + +` | 0 |
| $1^+$ | `+ + + +` | 0 |
| $3/2$ | `+ + + +` | 0 |
| $+\infty$ | `+ + + +` | 0 |

The signs of the first entry follow from $X(X-1)(X+1)$, those of the second from $3x^2-1$, and those of the third from $x$. The open interval $(-1,1)$ has $2-1=1$ distinct root, while the closed interval has $3-0=3$. The raw deletion difference $V(-1)-V(1)=2$ gives the half-open count in $(-1,1]$.

The whole-line count is three. The intervals $(-3/2,-1/2)$, $(-1/2,1/2)$ and $(1/2,3/2)$ each have a drop of one and account for all three roots. For the closed interval problem one may also record the endpoints as exact singleton roots and use $(-1/2,1/2)$ for the remaining root. Starting the midpoint subdivision at $(-3/2,3/2)$ instead records $\{0\}$ and keeps $(-3/2,0)$ and $(0,3/2)$. Their counts are $V(-3/2)-V(0^-)=1$ and $V(0^+)-V(3/2)=1$. The monic layers are $h_1=X^2-1$ and $h_2=X$, since $D_0=p$, $D_1=X$ and $D_2=1$. They label the three isolating intervals with multiplicities $1,2,1$. The count with multiplicity is two in $(-1,1)$ and four in $[-1,1]$.

### B. A rational polynomial with an irreducible quadratic factor

Take $p=(X^2-2)(X^2+1)=X^4-X^2-2$. The quadratic $X^2+1$ is irreducible over $\mathbb Q$ because it has no rational root, and it is positive over $\mathbb R$. Use $p$ and $p'$ for the preliminary Euclidean calculation. In the signed divisions below, each next term is the negative of the ordinary remainder.
$$
\begin{aligned}
X^4-X^2-2&=(X/4)(4X^3-2X)-(X^2/2+2),\\
4X^3-2X&=(8X)(X^2/2+2)-18X,\\
X^2/2+2&=(X/36)(18X)-(-2),\\
18X&=(-9X)(-2)+0 .
\end{aligned}
$$
The common-divisor identity of Lemma 2 applies to these divisions regardless of square-freeness. Hence the constant last term gives $d=1$, $f=p$, and the displayed calculation already gives the entire Sturm chain $(X^4-X^2-2,\,4X^3-2X,\,X^2/2+2,\,18X,\,-2)$.

| Endpoint or side | Sign word | Variation |
| --- | --- | ---: |
| $-\infty$ | `+ - + - -` | 3 |
| $-2$ | `+ - + - -` | 3 |
| $-1$ | `- - + - -` | 2 |
| $0^-$ | `- + + - -` | 2 |
| $0$ | `- 0 + 0 -` | 2 |
| $0^+$ | `- - + + -` | 2 |
| $1$ | `- + + + -` | 2 |
| $2$ | `+ + + + -` | 1 |
| $+\infty$ | `+ + + + -` | 1 |

For the finite rows, $s_0(\pm2)=10$, $s_0(\pm1)=-2$ and $s_0(0)=-2$. The second entry is $2x(2x^2-1)$, and the last three entries have signs given by $+$, the sign of $x$, and $-$. The two internal zeros at $0$ contribute one each, whether their zero entries are deleted or evaluated on either side.

There are $3-1=2$ distinct real roots on the whole line. Splitting $(-2,2)$ at $0$ gives one in each half, and the counts on $(-2,-1)$ and $(1,2)$ sharpen the two isolating intervals. Both roots have multiplicity one because $f=p$. The interval proof has accounted for the entire real root set despite the quadratic factor with no real zero.

## Notes and checks [Expository]

- Positive rescaling of individual entries is harmless for the sign words. If $\tilde s_i=c_i s_i$ with $c_i>0$, the recurrence has coefficients $(c_{i-1}/c_i)q_i$ and $-c_{i-1}/c_{i+1}$ in front of the middle and next terms, respectively. The coefficient of the next term stays negative. In particular one may clear positive denominators. Multiplication of the whole chain by a common negative scalar reverses every sign and preserves variation. An isolated negative rescaling can fail, as in the first example.
- The theorem takes a nonzero real polynomial. The zero polynomial vanishes at every real point. The characteristic-zero input is used for the square-free quotient. For example $X^\ell-1=(X-1)^\ell$ over $\mathbb F_\ell$ has derivative zero and dividing by the monic gcd would remove its only root. Rational coefficients enter the exact comparison and subdivision argument.
- Check the absence of a first-term crossing when the auxiliary zero in $X^2-1,2X,1$ is encountered at $0$. Then re-evaluate the three entries at $-1^-$, $-1$ and $-1^+$ using the one-sided factor rule. The three words are $(+,-,+)$, $(0,-,+)$ and $(-,-,+)$, with variations $2,1,1$.
- As a second check, use the same quadratic to count $[-1,1)$ and $(1,+\infty)$. The first count is one, since its start uses $V(-1^-)=2$ and its end uses $V(1^-)=1$. The second count is zero because $V(1^+)=V(+\infty)=0$.

**Attribution.** The real-interval count is Charles François Sturm's classical theorem. The proof here uses the sign change at a simple root and the cancellation at the other zeros. The midpoint and central-third arguments above give elementary finite-depth proofs for the stated isolation conventions. [Classical references and page numbers](../sources/SOURCES.md#sturm-chains-sources)

**Lean reading boundary.** The pinned Mathlib source supplies Euclidean division and gcd, separability and root multiplicity, continuity of evaluation, and leading-term asymptotics. In A2 the direct remainder calls identified here recover a finite-dimensional polynomial span, and the direct gcd calls descend the polynomial of an intersection of finite root sets. The source map records those calls and a separable characteristic-polynomial consumer. The search found no complete real-interval Sturm declaration in the pinned trees and no corresponding A2 consumer. Mathlib's coefficient sign variations concern Descartes' rule, and its named Sturm bound concerns modular forms. The theorem, endpoint conventions, isolation proof and examples on this page are classical exposition. [Pinned declarations and actual uses](../sources/SOURCES.md#sturm-chains-sources)
