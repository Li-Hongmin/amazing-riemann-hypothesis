# The affinoid strong Nullstellensatz and radical ideals

[Expository] This Chapter 6 algebra companion continues the weak Nullstellensatz. It proves that common zeros in the closed unit polydisc determine the radical of an arbitrary Tate ideal. The result belongs to classical affinoid algebra and supplies background for the book’s local arithmetic. [The affinoid weak Nullstellensatz](AFFINOID_WEAK_NULLSTELLENSATZ_TEXTBOOK_EN.md) · [Chapter 6](06-stepanovs-method-and-multiplicity.md)

## Motivation

The weak Nullstellensatz tells us where a maximal ideal of a Tate algebra comes from. For the strong theorem we need to find a maximal ideal with two properties at once. It must contain a specified ideal $I$, and it must leave out a specified function $f$ whenever no positive power of $f$ belongs to $I$. The second requirement is what makes this a separation problem. Finding an arbitrary closed point of the quotient does not address it.

The separation will take place first in a prime quotient. A finite normalization provides a smaller Tate algebra inside that quotient. The algebraic step is to find a nonzero element of the smaller ring divisible by the image of $f$. The analytic step is to find a point where that element is nonzero. We can then lift the point through a finite algebra.

## Two calculations

Throughout let $K$ be complete and algebraically closed with a nontrivial non-Archimedean absolute value. Write $T_n=K\langle X_1,\ldots,X_n\rangle$ and $T_0=K$.

### One point with nilpotents

In $T_2=K\langle X,Y\rangle$, put $I=(X^2,Y^3)$. A field has no nonzero nilpotents, so the equations force $X=Y=0$. The polydisc zero set is the single point $(0,0)$.

Write a restricted series as $g=\sum_{i,j\ge0}a_{ij}X^iY^j$. Split its coefficient array into the rectangle $i<2$, $j<3$, the region $i\ge2$, and the region $i<2$, $j\ge3$. The last two regions give $X^2u$ and $Y^3v$, respectively. Their shifted coefficient arrays still tend to zero, so $u,v\in T_2$. Every element of $I$ has zero coefficients in the rectangle. Thus each class in $T_2/I$ has a unique representative on the basis
$$
 1,\quad x,\quad y,\quad xy,\quad y^2,\quad xy^2,
$$
where $x,y$ are the images of $X,Y$. Multiplication discards monomials with $x$ exponent at least $2$ or $y$ exponent at least $3$.

The classes with zero constant coefficient form $\mathfrak n=(x,y)$. Every product of four elements of $\mathfrak n$ is zero, since every surviving monomial has total degree at most three. The product $xy^2$ is nonzero, so $\mathfrak n^3\ne0$. In particular, $x$ and $y$ have nilpotence indices two and three. A class with nonzero constant coefficient is a unit, since one can factor out its constant and invert the remaining $1+w$ by a finite geometric sum with $w\in\mathfrak n$. The set of nilpotent classes is exactly $\mathfrak n$.

Evaluation at the origin reads the constant coefficient. Its kernel is $(X,Y)$, since the terms of positive degree split into those divisible by $X$ and the remaining ones divisible by $Y$, with restricted quotients. This calculation gives
$$
 I(V(I))=(X,Y)=\sqrt{(X^2,Y^3)}.
$$
For instance, $X$ vanishes at the point while its class in $T_2/I$ survives.

### Two distinct points with a reduced quotient

Put $J=(Y,X(X-1))$ in the same bidisc. Its joint zeros are exactly $(0,0)$ and $(1,0)$, both in the closed unit bidisc. Consider the map
$$
 g\longmapsto \bigl(g(0,0),g(1,0)\bigr)
$$
to $K\times K$. The polynomial $u+(v-u)X$ takes the values $(u,v)$, so the map is onto. To compute the kernel, first write $g=h(X)+Yg_1$ by shifting the coefficients of the terms with positive $Y$ exponent. Put $h(X)=\sum_{m\ge0}b_mX^m$. If $g$ lies in the kernel then $b_0=0$, and $h=Xq$ with $q=\sum_{m\ge0}d_m X^m$, where $d_m=b_{m+1}$. Also $q(1)=0$. The formula
$$
 q(X)-q(1)
   =(X-1)\sum_{m\ge1}d_m(1+X+\cdots+X^{m-1})
$$
holds in $T_1$. Indeed each polynomial on the right inside the sum has Gauss norm $1$, and $d_m\to0$, so the sum converges in the complete Gauss norm. The finite identities pass to the limit. This proves $h\in(X(X-1))$ and hence $\ker(g\mapsto(g(0,0),g(1,0)))=J$.

Consequently
$$
 T_2/J\simeq K\times K,\qquad
 J=(X,Y)\cap(X-1,Y)=\sqrt J.
$$
The product of the two nonzero classes of $X$ and $X-1$ is zero, so $J$ is nonprime. Each nonzero residue class survives at one of the two points. The classes of $1-X$ and $X$ are the two coordinate idempotents.

## Definitions and published inputs

A restricted series $\sum_\alpha c_\alpha X^\alpha$ has, for each $\epsilon>0$, only finitely many coefficients with $|c_\alpha|\ge\epsilon$. Its Gauss norm is the supremum of the coefficient norms. Put
$$
 D^n(K)=\{a\in K^n: |a_i|\le1\text{ for every }i\}.
$$
The set $D^0(K)$ consists of the empty tuple. At a point of $D^n(K)$ each summand in an evaluation has absolute value at most $|c_\alpha|$. The tail bound and completeness give convergence. Evaluation is a contractive $K$-algebra map by continuity from polynomials. Write $\mathfrak m_a=\ker(\operatorname{ev}_a)$.

For an ideal $I\subseteq T_n$ and a subset $S\subseteq D^n(K)$, use
$$
 \begin{aligned}
 V(I)&=\{a\in D^n(K):g(a)=0\text{ for every }g\in I\},\\
 I(S)&=\{g\in T_n:g(a)=0\text{ for every }a\in S\},\\
 \sqrt I&=\{g\in T_n:g^m\in I\text{ for some integer }m\ge1\}.
 \end{aligned}
$$
In particular $I(\varnothing)=T_n$. A ring is **Jacobson** if each prime ideal is the intersection of the maximal ideals containing it. A finite algebra here means one that is finite as a module over its stated base.

We quote the following results. The finite-variable Tate algebra is Noetherian and complete for its Gauss norm. For every prime $\mathfrak p$ of $T_n$ there is a finite injective $K$-algebra map $T_d\hookrightarrow T_n/\mathfrak p$ for some $0\le d\le n$. Every maximal residue field of an affinoid quotient is finite over $K$. Since $K$ is algebraically closed, the maximal ideals of $T_n$ are exactly the $\mathfrak m_a$, with $a\in D^n(K)$ unique. Surjectivity of a quotient map gives the same point description for maximal ideals of $T_n/I$ at the points of $V(I)$. The proof below applies to arbitrary ideals using containment and reduction modulo the ideal. [Finite-variable Tate algebras](NOETHERIANITY_OF_FINITE_VARIABLE_TATE_ALGEBRAS_TEXTBOOK_EN.md) · [Finite normalization and closed points](AFFINOID_WEAK_NULLSTELLENSATZ_TEXTBOOK_EN.md#finite-normalization-of-a-prime-quotient)

## Separation lemmas

**Lemma 1 (prime avoidance of one element).** If $f\notin\sqrt I$, some prime $\mathfrak p\supseteq I$ omits $f$.

**Proof.** The multiplicative set $\{1,f,f^2,\ldots\}$ is disjoint from $I$. The union of a nonempty chain of ideals containing $I$ and disjoint from this set is again such an ideal. By Zorn's lemma take a maximal such ideal $\mathfrak p$. It is proper because it omits $1$. If $rs\in\mathfrak p$ with $r,s\notin\mathfrak p$, each of $\mathfrak p+(r)$ and $\mathfrak p+(s)$ meets the multiplicative set. Multiplying a power of $f$ from each ideal gives a power of $f$ in $\mathfrak p$, because their product ideal is contained in $\mathfrak p+(rs)=\mathfrak p$. This contradicts disjointness. $\square$

**Lemma 2 (detecting a restricted series).** If $b\ne0$ in $T_d$, then $b(a)\ne0$ for some $a\in D^d(K)$.

**Proof.** For $d=0$ the value is the nonzero constant. For $d>0$, group the series in its last variable as $b=\sum_{j\ge0} b_j X_d^j$, where $b_j\in T_{d-1}$ and $\|b_j\|\to0$. Pick a nonzero coefficient series $b_{j_0}$. By induction there is an $a'\in D^{d-1}(K)$ where this coefficient is nonzero. Contractive evaluation gives $c_j=b_j(a')$ with $|c_j|\le\|b_j\|$. The series $\sum_{j\ge0}c_j Z^j$ is restricted. Evaluating it at $|z|\le 1$ gives $b(a',z)$, since this holds on polynomials and both evaluations are continuous for the Gauss norm.

Let $m$ be the first index with $c_m\ne0$ and set $C=\sup_j|c_j|>0$. Choose $\pi\in K$ with $0<|\pi|<1$. For a sufficiently high power $z=\pi^N$ we have $C|z|<|c_m|$. For $j>m$ all $|c_j z^j|$ are bounded by $C|z|^{m+1}<|c_m z^m|$. The same upper bound holds for the sum of those terms. Thus the ultrametric inequality gives $|b(a',z)|=|c_m z^m|>0$. $\square$

**Lemma 3 (a finite injection transfers separation).** Let $R\hookrightarrow B$ be a finite injective homomorphism of domains. Suppose the maximal ideals of $R$ separate its nonzero elements. Then for each $0\ne g\in B$, there is a maximal ideal of $B$ omitting $g$.

**Proof.** Identify $R$ with its image. Let $F=\operatorname{Frac}(R)$ and invert the nonzero elements of $R$ in $B$. The resulting ring $B\otimes_R F$ is a finite-dimensional $F$-algebra and a domain, with $B$ embedded in it. Linear dependence gives a polynomial relation on $g$ over $F$. Choose a nonzero relation of least degree. Its constant coefficient is nonzero because a relation with zero constant coefficient could be divided by $g$ in the domain, lowering the degree. Clearing the finitely many denominators gives a relation in $B$ with coefficients in $R$ and nonzero constant term $b$. In particular $b\in gB\cap R$.

Choose a maximal ideal $\mathfrak m$ of $R$ omitting $b$. We verify that the fiber ring $B/\mathfrak m B$ is nonzero. Use ordinary algebraic localization at $R\setminus\mathfrak m$, and write $R_{\mathfrak m}$ and $B_{\mathfrak m}$ for the two rings so obtained. The second is a nonzero finite $R_{\mathfrak m}$-module by injectivity and finite generation. If $\mathfrak m B=B$, then $\mathfrak m R_{\mathfrak m} B_{\mathfrak m}=B_{\mathfrak m}$. Choose a generating list $e_1,\ldots,e_s$ of least length, with $s\ge1$. The equality expresses $e_s=\sum_{j=1}^s u_j e_j$ with every $u_j\in\mathfrak m R_{\mathfrak m}$. The element $1-u_s$ is a unit in the local ring $R_{\mathfrak m}$, so $e_s$ lies in the span of the earlier generators. This is impossible. Thus the fiber is nonzero.

Take a maximal ideal of that fiber and pull it back to a maximal ideal $\mathfrak n$ of $B$. The induced map from $R/\mathfrak m$ to $B/\mathfrak n$ is a unital map of fields, so is injective. In particular $\mathfrak n\cap R=\mathfrak m$. Since $b\notin\mathfrak n$ and $b\in gB$, we have $g\notin\mathfrak n$. $\square$

The localizations in this proof are fraction rings used to obtain a relation and test whether a finite module has a nonzero fiber. They are entirely algebraic. A norm on those localizations or a substitution of a fraction into a restricted series never enters the construction.

## Strong Nullstellensatz

**Theorem.** For every ideal $I$ of $T_n$,
$$
 I(V(I))=\sqrt I.
$$
Equivalently, for any affinoid quotient $T_n/I$, an element vanishes at every closed point exactly when it is nilpotent. If $I$ is proper, its common zero set is nonempty.

**Proof.** If $f^m\in I$ for some $m\ge1$, then at each point $a\in V(I)$ one has $f(a)^m=0$ in $K$, hence $f(a)=0$. In the other direction, suppose $f\notin\sqrt I$. Lemma 1 gives $\mathfrak p\supseteq I$ with $f\notin\mathfrak p$. Set $B=T_n/\mathfrak p$ and $g=f+\mathfrak p\ne0$. Apply finite normalization to obtain $R=T_d\hookrightarrow B$. Lemma 2 gives the separation hypothesis of Lemma 3, because the evaluations are onto the field $K$. Lemma 3 produces a maximal ideal $\mathfrak n$ of $B$ that omits $g$.

Pull back $\mathfrak n$ along $T_n\to B$. The inverse image $\mathfrak M$ is maximal, since $T_n/\mathfrak M\simeq B/\mathfrak n$ is a field. It contains $\mathfrak p$, hence $I$, and omits $f$. By the published point classification, $\mathfrak M=\mathfrak m_a$ for some $a\in D^n(K)$. Containment of $I$ gives $a\in V(I)$, while $f\notin\mathfrak M$ gives $f(a)\ne0$. Thus $f\notin I(V(I))$.

For $I=T_n$ the zero set is empty and both ideals are $T_n$. If $I$ is proper, apply the separation just proved to $f=1$ to find a point of $V(I)$. In the quotient, $f+I$ is nilpotent exactly when $f\in\sqrt I$. Evaluations at points of $V(I)$ factor through this quotient, which gives the stated equivalent form. $\square$

Taking $I=\mathfrak p$ prime proves that $T_n$ is Jacobson. Explicitly, every $f\notin\mathfrak p$ is omitted by a maximal ideal above $\mathfrak p$. Likewise, in any quotient, a prime comes from a prime upstairs and the separating maximal ideals above that prime descend to the quotient. For general $I$ the intersection of maximal ideals above $I$ is exactly $I(V(I))$, since these ideals are precisely the evaluation kernels with $a\in V(I)$. In particular $V(I)=V(\sqrt I)$, and two ideals have the same zero set exactly when they have the same radical.

## Remarks and boundary examples

**The extra variable in the Rabinowitsch argument.** In a polynomial ring $A[U]$, adjoining $Uf=1$ gives $A[1/f]$ by the universal property. This is nonzero if $f$ is not nilpotent. In a Tate algebra the variable $U$ is restricted. For example, take the nonzero scalar $\pi$ above. The sum $\sum_{j\ge0}\pi^j U^j$ is restricted and inverts $1-\pi U$ by the finite geometric identities and convergence. Thus $K\langle U\rangle/(1-\pi U)=0$, while $K[1/\pi]=K$.

For a precise pointwise description, take $c\in K^\times$ and form the ordinary ideal quotient $T_{n+1}/(IT_{n+1},Uf-c)$. Its closed points correspond to the pairs $(a,u)$ with $a\in V(I)$, $|u|\le1$, and $u f(a)=c$, by the same published closed-point classification in $n+1$ variables. Each $a$ lifts to such a pair exactly when $|f(a)|\ge |c|$, and then $u=c/f(a)$ is unique. This uses the equation only inside the closed polydisc. There is an algebraic map $(T_n/I)[1/\bar f]\to T_{n+1}/(IT_{n+1},Uf-c)$ since $U/c$ inverts $\bar f$ there. The point description entails no isomorphism with an algebraic localization or with a quotient defined using another radius. The finite-normalization proof establishes the required existence of a detecting point directly.

**Algebraic finite type and analytic completion.** The general finite-type theorem for Jacobson rings uses a surjection from an ordinary polynomial algebra in finitely many variables. In the Tate algebra, the coordinates generate a dense polynomial subalgebra. Density alone gives no such algebraic presentation. Finite normalization gives the finite-module map used in Lemma 3 and reduces the separation to an explicit calculation with restricted series. [Pinned algebra interfaces](../sources/SOURCES.md#affinoid-strong-nullstellensatz-mathlib)

**The role of the absolute value and the ground field.** Nontriviality supplies the small powers in Lemma 2 and the convergent inverse in the added-variable example. With the trivial absolute value, restricted series are polynomials and the closed unit polydisc is all of $K^n$. Over an algebraically closed field the assertion in that case is the polynomial Nullstellensatz. Completeness is used for evaluation of restricted sums and the elementary Gauss-norm limits above. Algebraic closure makes every finite maximal residue field equal to $K$. For example, in $\mathbb Q_5\langle X\rangle$ the ideal $(X^2-5)$ has empty zero set on the $\mathbb Q_5$-rational disc, since $2v_5(x)=1$ has no solution in $\mathbb Q_5$. Yet the ideal is proper. In the complete finite extension $\mathbb Q_5(\sqrt5)$ the element $\sqrt5$ has absolute value $5^{-1/2}$, and evaluation there kills $X^2-5$ while sending $1$ to $1$. Thus rational zeros alone would give the whole ring as vanishing ideal while the radical remains proper.

**The closed radius.** The ideal $(X-1)$ is proper in $T_1$ by evaluation at $1$. Its only zero lies on the boundary, so evaluating on $|x|<1$ would give the empty set and the wrong vanishing ideal. Outside the closed unit disc the analytic evaluation itself can fail. At $x=\pi^{-1}$ the terms of the restricted series $\sum_{j\ge0}\pi^jX^j$ are all $1$. Equivalently, $1-\pi X$ is a unit of $T_1$ that a homomorphism with $X\mapsto\pi^{-1}$ would have to send to zero.

**Classical sources.** Tate’s *Rigid analytic spaces* (1971), Theorem 5.3 and Corollary 1, p. 265, give the nilpotence criterion and the Jacobson property. Theorem 5.1, pp. 263–264, relates the restricted-variable unit to topological nilpotence. Bosch proves the Jacobson property in §2.2, Proposition 16, pp. 21–22 of *Lectures on Formal and Rigid Geometry* (2014). His §3.1, Proposition 3(ii), p. 32 passes to affinoid quotients, and §3.2, Theorem 4, p. 44 identifies the vanishing ideal with the radical. The proof here makes the finite fiber explicit and uses a small-argument proof of point detection on the normalizing polydisc. [Tate, journal edition](https://doi.org/10.1007/BF01403307) · [Bosch, Proposition 16](https://math.bu.edu/people/yangzhe/Bosch_FormalRigidGeometry.pdf#page=28) · [Bosch, Theorem 4](https://math.bu.edu/people/yangzhe/Bosch_FormalRigidGeometry.pdf#page=50) · [Chapter 6 source register](../sources/SOURCES.md#affinoid-strong-nullstellensatz-sources)

[Expository] The related fixed Breuil–Kisin construction uses a weighted gauge completion, coefficient maps and division by the datum’s Eisenstein series. Those constructions explain the surrounding analytic algebra in Chapter 6. This companion’s Jacobson argument and radical identity are classical statements about the closed unit polydisc. [Chapter 6 reading guide](06-period-comparison-reading-guide.md) · [Fixed weighted-disc sources](../sources/SOURCES.md#affinoid-weak-nullstellensatz-sources)
