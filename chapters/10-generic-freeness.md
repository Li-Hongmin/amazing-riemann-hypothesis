# Generic freeness over a Noetherian domain

[Chapter 10, finite presentations](10-fitting-ideals.md) · [Noether normalization companion](NOETHER_NORMALIZATION_TEXTBOOK_EN.md) · [Buchberger companion](BUCHBERGER_CRITERION_AND_LEXICOGRAPHIC_ELIMINATION_TEXTBOOK_EN.md) · [Source map](../sources/SOURCES.md#chapter-10-generic-freeness-sources)

> **Status tags used on this page.** `[Lean, read]` marks the archive declarations whose proof bodies we read line by line: the statement and the complete closing of `GenericFreeness.full` in the four `*GenericFreeness*.lean` files, the direct consumer `GenericFibreTor.proof`, and the pseudo-division supplier. `[Lean]` marks declarations cited at statement level only, in particular the Noether-normalization chart `exists_monic_change_of_variables`, whose body we did not read. Everything mathematical on this page, including the complete Gröbner-basis proof, is `[Expository]`: it is classical, with the sources listed at the end. Nothing here is on the main path of the Riemann Hypothesis proof unless the reachability record in the source map says so.

## Motivation

A finitely generated module over a domain $A$ becomes a vector space over the fraction field $K=\operatorname{Frac}(A)$, and vector spaces have bases. The question of this page is how much of a basis survives before passing to $K$. The answer, Grothendieck's generic freeness lemma, is that one single nonzero element $f\in A$ suffices: after inverting $f$ the module is free. The statement is used in the archive in exactly this form, for the coefficient ring $A=\mathbb C[\sigma]$ of a parameter space and a module $M=\mathbb C[\sigma][\iota]/L$, to show that the fibres of $\operatorname{Spec}\mathbb C[\sigma][\iota]/L$ over a dense open set of parameters behave as if the family were flat.

Two things make the statement harder than it looks. First, the module need not be finitely generated over $A$ at all: $M$ is only finitely generated over a finitely generated $A$-algebra $B$, so the basis may be infinite, and "rank" is not a number. Second, a $K$-basis of $M\otimes_A K$ does not produce the element $f$. Each element of $M$ has coordinates with some denominator, but infinitely many elements can require infinitely many denominators. Example 2 below shows this with the ring $\mathbb Z[x]/(2x-1)$. The uniform denominator comes from somewhere else: from finitely many leading coefficients of a Gröbner basis. That is the route taken on this page.

The archive proves the same theorem by a different route: dévissage over prime quotients, Noetherian induction, short exact sequences, and a Noether-normalization-with-denominators lemma supplied by the Capelli-identities block. The section on the archive's route below compares the two declaration by declaration.

## Three calculations first

### Example 1. Torsion over $\mathbb Z$ [Expository]

Let $A=B=\mathbb Z$ and $M=\mathbb Z^2\oplus\mathbb Z/6$. As a module over $\mathbb Z=\mathbb Z[\varnothing]$ it is presented on three generators $e_1,e_2,e_3$ with the single relation $6e_3$. Over $K=\mathbb Q$ the relation module is $\mathbb Q e_3$, with Gröbner basis $\{6e_3\}$ for any order; the leading monomial is $e_3$ and the leading coefficient is $6$. The theorem below produces $f=6$ and the standard monomials $e_1,e_2$. Indeed
$$
M_6=\mathbb Z[\tfrac16]^2\oplus(\mathbb Z/6)\otimes_{\mathbb Z}\mathbb Z[\tfrac16]=\mathbb Z[\tfrac16]^2,
$$
because $6$ is invertible in $\mathbb Z[\tfrac16]$ and kills $\mathbb Z/6$. The module $M_6$ is free of rank $2$.

The element $f$ cannot be arbitrary. For $f=5$ the ring $\mathbb Z[\tfrac15]$ is a domain and $M_5=\mathbb Z[\tfrac15]^2\oplus\mathbb Z/6$, since $5$ is already a unit modulo $6$. The element $(0,0,1)$ is killed by $6$, and a free module over a domain has no nonzero element killed by a nonzero scalar. So $M_5$ is not free. In general $M_f$ is free exactly when $(\mathbb Z/6)_f=0$, that is when some power of $f$ is divisible by $6$, that is when $6\mid f$.

The fibre dimensions are
$$
\dim_{\mathbb F_p}M\otimes\mathbb F_p=\begin{cases}2,&p\nmid 6,\\ 3,&p\in\{2,3\},\end{cases}
$$
constant on the open set $D(6)$ and jumping at the two closed points it misses.

### Example 2. An infinite basis, and why denominators do not add up [Expository]

Let $A$ be any Noetherian domain, $B=M=A[x]$. There is no relation, the Gröbner basis is empty, $f=1$, and every monomial $x^k$ is standard: $A[x]$ is free over $A$ on the infinite basis $1,x,x^2,\ldots$. The module is finitely generated over $B$, not over $A$, and no finite rank can be attached to it.

Now let $A=\mathbb Z$ and $B=M=\mathbb Z[x]/(2x-1)$. Over $\mathbb Q$ this is $\mathbb Q[x]/(2x-1)\cong\mathbb Q$ with basis $\{\bar 1\}$. The element $\bar 1$ lies in $M$, so one might hope that $M$ is already free on $\bar 1$. It is not: $\bar x=\tfrac12\bar 1$, $\bar x^2=\tfrac14\bar1$, and $\bar x^k=2^{-k}\bar 1$. As a $\mathbb Z$-module $M\cong\mathbb Z[\tfrac12]$, which is not finitely generated and not free. No single denominator clears the coordinates of all elements of $M$. The theorem nevertheless gives a single $f$: the Gröbner basis is $\{2x-1\}$ with leading monomial $x$ and leading coefficient $2$, so $f=2$, and
$$
M_2=\mathbb Z[\tfrac12][x]/(2x-1)\cong\mathbb Z[\tfrac12],\qquad x\mapsto\tfrac12,
$$
is free of rank one on $\bar 1$. Inverting the leading coefficient once makes every $x^k$ reducible to a multiple of $1$ by the division algorithm. The uniform denominator is a property of the finitely many relations, not of the infinitely many elements.

### Example 3. A fibre that jumps at one prime [Expository]

Let $A=\mathbb Z$, $B=\mathbb Z[x]$, $M=\mathbb Z[x]/(2x,\,x^2)$. The module is finitely generated over $\mathbb Z$ by $\bar 1,\bar x$, with $2\bar x=0$ and $\bar x^2=0$, so $M\cong\mathbb Z\oplus\mathbb Z/2$ as a $\mathbb Z$-module.

Over $\mathbb Q$ the ideal $(2x,x^2)\mathbb Q[x]$ equals $(x)$. A Gröbner basis of the relation module $N_{\mathbb Q}$ taken inside $N=(2x,x^2)$ is $G=\{2x\}$, with leading monomial $x$ and leading coefficient $2$. Clearing denominators: $g=2x$ is already a relation, so $d=1$; the relation $x^2=\tfrac x2\cdot 2x$ needs $d'=2$; the leading coefficient gives $a=2$. The recipe of Theorem 7 returns $f=dd'a=4$, and $D(4)=D(2)$. The only standard monomial is $1$, and
$$
M_2=\mathbb Z[\tfrac12][x]/(2x,x^2)=\mathbb Z[\tfrac12][x]/(x)\cong\mathbb Z[\tfrac12]
$$
is free of rank one. The fibres are
$$
M\otimes\mathbb F_p=\mathbb F_p[x]/(2x,x^2)=\begin{cases}\mathbb F_p[x]/(x),&p\ne2,\ \dim 1,\\ \mathbb F_2[x]/(x^2),&p=2,\ \dim 2.\end{cases}
$$
On $D(2)$ the rank is constantly $1$; at the special fibre over $2$ it jumps to $2$. For odd $f$ the module $M_f$ keeps the torsion summand $\mathbb Z/2$ and is not free.

### Example 4. The element $f$ depends on the monomial order [Expository]

Let $A=\mathbb Z$, $B=M=\mathbb Z[x,y]/(2y-x^2)$. With the lexicographic order $y\succ x$ the leading term of $2y-x^2$ is $2y$, the recipe gives $f=2$, the standard monomials are $x^k$, and $M_2\cong\mathbb Z[\tfrac12][x]$ is free on $1,x,x^2,\ldots$. With $x\succ y$ the leading term is $-x^2$, the leading coefficient is a unit, $f=1$, and the standard monomials $y^j,\ xy^j$ form a basis of $M$ over $\mathbb Z$ itself. Both answers are correct. The element $f$ produced by the method is a certificate of freeness on $D(f)$, not the largest open set on which $M$ is free.

## Definitions

Throughout, $A$ is a Noetherian domain with fraction field $K$, and $R=A[x_1,\ldots,x_n]$. All rings are commutative with identity. For $f\in A$ nonzero, $A_f=A[f^{-1}]$ and $M_f=A_f\otimes_AM$. Since $A_f$ is a localization of $A$, the functor $A_f\otimes_A-$ is exact, and $R_f=A_f[x_1,\ldots,x_n]$.

**Module monomials.** A monomial of the free module $R^t$ is an element $x^\alpha e_i$ with $\alpha\in\mathbb N^n$ and $1\le i\le t$. It divides $x^\beta e_j$ when $i=j$ and $\alpha\le\beta$ coordinatewise. Every $v\in K[x]^t$ is uniquely a finite sum $\sum c_\mu\mu$ over monomials $\mu$ with $c_\mu\in K$; the support of $v$ is the set of $\mu$ with $c_\mu\ne0$.

**Module monomial order.** Fix an admissible monomial order $\prec$ on the monomials of $R$ in the sense of the [Buchberger companion](BUCHBERGER_CRITERION_AND_LEXICOGRAPHIC_ELIMINATION_TEXTBOOK_EN.md#definitions). A *module monomial order* on $R^t$ is a total order, also written $\prec$, on the monomials $x^\alpha e_i$ such that

- (M1) $\mu\prec\nu$ implies $x^\beta\mu\prec x^\beta\nu$ for every $\beta$;
- (M2) $x^\alpha\prec x^\beta$ in $R$ implies $x^\alpha\mu\prec x^\beta\mu$ for every $\mu$;
- (M3) $\mu\preceq x^\beta\mu$ for every $\mu,\beta$.

The position-over-term order, $x^\alpha e_i\prec x^\beta e_j$ when $i>j$, or $i=j$ and $x^\alpha\prec x^\beta$, satisfies all three; so does the term-over-position order. For $v\ne0$ write $\operatorname{LM}(v)$ for the largest monomial in its support, $\operatorname{LC}(v)\in K$ for its coefficient, and $\operatorname{LT}(v)=\operatorname{LC}(v)\operatorname{LM}(v)$.

**Initial module, Gröbner basis, standard monomials.** For a $K[x]$-submodule $U\subseteq K[x]^t$ let $\operatorname{in}(U)$ be the $K[x]$-submodule generated by the monomials $\operatorname{LM}(w)$, $0\ne w\in U$. A finite list $G=(g_1,\ldots,g_m)$ of nonzero elements of $U$ is a *Gröbner basis* of $U$ when $\operatorname{in}(U)$ is generated by $\operatorname{LM}(g_1),\ldots,\operatorname{LM}(g_m)$. A monomial of $R^t$ is *standard* for $G$ when no $\operatorname{LM}(g_j)$ divides it. The empty list is a Gröbner basis of $U=0$, and then every monomial is standard.

**The objects of the theorem.** $B$ is an $A$-algebra of finite type and $M$ a finitely generated $B$-module. Choosing generators $x_1,\ldots,x_n$ of $B$ over $A$ gives a surjection $R\to B$, and $M$ is then a finitely generated $R$-module. Choosing generators $m_1,\ldots,m_t$ of $M$ gives a surjection $R^t\to M$ with kernel $N\subseteq R^t$, so $M\cong R^t/N$. Put $N_K=K[x]\cdot N\subseteq K[x]^t$, the $K[x]$-submodule generated by $N$, and $N_f=R_f\cdot N\subseteq R_f^t$ for $f\ne0$ in $A$.

## Lemmas

### Lemma 1. Finite presentation and localization [Expository]

*The submodule $N$ is generated by finitely many relations $r_1,\ldots,r_s\in R^t$. For every nonzero $f\in A$ the natural map $A_f\otimes_AN\to R_f^t$ is injective with image $N_f$, the $R_f$-span of $r_1,\ldots,r_s$, and $M_f\cong R_f^t/N_f$. Moreover $N_K=K\otimes_AN$ is the $K[x]$-span of $r_1,\ldots,r_s$, and $K\otimes_AM\cong K[x]^t/N_K$.*

**Proof.** By the Hilbert basis theorem $R$ is Noetherian, so the submodule $N$ of the finitely generated module $R^t$ is finitely generated. Tensoring the exact sequence $0\to N\to R^t\to M\to0$ with the flat $A$-module $A_f$ keeps it exact, and $A_f\otimes_AR^t=R_f^t$; the image of $A_f\otimes_AN$ is the $A_f$-span of $R\cdot\{r_k\}$, which is the $R_f$-span of the $r_k$. The same argument with $K=A_0$ in place of $A_f$ gives the last two assertions. $\square$

The pinned library proves the Hilbert basis theorem for $R$ as `MvPolynomial.isNoetherianRing_fin` and the instance `MvPolynomial.isNoetherianRing` (`Mathlib/RingTheory/Polynomial/Basic.lean:925,935`) [Lean]. Lemma 1 is where the Noetherian hypothesis on $A$ enters the textbook route; nothing else below uses it.

### Lemma 2. Well-order and products [Expository]

*(i) A module monomial order is a well-order. (ii) For $0\ne h\in K[x]$ and $0\ne v\in K[x]^t$, $\operatorname{LM}(hv)=\operatorname{LM}(h)\operatorname{LM}(v)$ and $\operatorname{LC}(hv)=\operatorname{LC}(h)\operatorname{LC}(v)$. (iii) A monomial lies in the $K[x]$-submodule generated by monomials $\mu_1,\ldots,\mu_m$ exactly when one of the $\mu_j$ divides it.*

**Proof.** (i) An infinite strictly decreasing sequence of monomials $x^{\alpha_k}e_{i_k}$ has infinitely many terms in one position $i$. By Dickson's lemma (Lemma 2 of the [Buchberger companion](BUCHBERGER_CRITERION_AND_LEXICOGRAPHIC_ELIMINATION_TEXTBOOK_EN.md#two-order-facts)) two of them satisfy $\alpha_k\le\alpha_l$ with $k<l$. Then $x^{\alpha_l}e_i=x^{\alpha_l-\alpha_k}x^{\alpha_k}e_i\succeq x^{\alpha_k}e_i$ by (M3), contradicting strict decrease.

(ii) For a monomial $x^\alpha$ of $h$ and a monomial $\mu$ of $v$, (M2) gives $x^\alpha\mu\preceq\operatorname{LM}(h)\mu$ with equality only for $x^\alpha=\operatorname{LM}(h)$, and (M1) gives $\operatorname{LM}(h)\mu\preceq\operatorname{LM}(h)\operatorname{LM}(v)$ with equality only for $\mu=\operatorname{LM}(v)$. So the monomial $\operatorname{LM}(h)\operatorname{LM}(v)$ arises from exactly one pair of terms, and every other product is strictly smaller. Its coefficient $\operatorname{LC}(h)\operatorname{LC}(v)$ is nonzero because $K$ is a field.

(iii) Every element of the submodule is a $K$-combination of monomials $x^\beta\mu_j$, each divisible by its $\mu_j$. A monomial equal to such a combination equals one of these products by uniqueness of coordinates. The converse is clear. $\square$

### Lemma 3. Gröbner bases over the fraction field exist and generate [Expository]

*Every $K[x]$-submodule $U\subseteq K[x]^t$ has a finite Gröbner basis $G$, and then $U$ is the $K[x]$-span of $G$. Replacing an element of $G$ by a nonzero $K$-multiple gives again a Gröbner basis with the same standard monomials.*

**Proof.** For each position $i$ the exponents $\alpha$ with $x^\alpha e_i\in\operatorname{in}(U)$ form an upward-closed subset of $\mathbb N^n$, which by Dickson's lemma has finitely many minimal elements; the finitely many monomials $x^\alpha e_i$ so obtained generate $\operatorname{in}(U)$ by Lemma 2(iii). Each of them is $\operatorname{LM}(w)$ for some $w\in U$; the list of these $w$ is a Gröbner basis $G$.

For generation, let $w\in U$ and divide $w$ by $G$ over $K$ (Theorem 3 of the Buchberger companion, which applies verbatim to $K[x]^t$ with module monomials, using Lemma 2(i) for termination and Lemma 2(ii) for the cancellation of leading terms): $w=\sum_jq_jg_j+r$ with every monomial of $r$ standard. Then $r\in U$. If $r\ne0$, then $\operatorname{LM}(r)\in\operatorname{in}(U)$ is divisible by some $\operatorname{LM}(g_j)$ by Lemma 2(iii), contradicting standardness. So $r=0$ and $w$ is in the span of $G$. Scalar multiples do not change leading monomials, so the last assertion is clear. $\square$

Buchberger's criterion and completion (Theorems 5 and 6 of the companion) compute such a $G$ from the relations $r_1,\ldots,r_s$; the module version replaces S-polynomials of polynomials by S-vectors of pairs with leading monomials in the same position. The existence proof above is all the theorem needs.

### Lemma 4. Clearing denominators and leading coefficients [Expository]

*Let $G=(g_1,\ldots,g_m)$ be a Gröbner basis of $N_K$. There are nonzero $d,d',a\in A$ and a Gröbner basis $G'=(g_1',\ldots,g_m')$ of $N_K$ with the same standard monomials such that*

1. *$g_j'\in R^t$ and $\operatorname{LC}(g_j')\in A$ divides $a$, for every $j$;*
2. *$d\,g_j'\in N$ for every $j$ (the chosen Gröbner relations are, up to $d$, original relations);*
3. *$d'\,r_k\in R\cdot\{g_1',\ldots,g_m'\}$ for every $k$ (the original relations are, up to $d'$, combinations of the chosen ones).*

*Consequently, for $f=dd'a$: the leading coefficients of the $g_j'$ are units of $A_f$, and*
$$
N_f=R_f\cdot\{g_1',\ldots,g_m'\}\qquad\text{inside }R_f^t. \tag{E}
$$

**Proof.** Multiply each $g_j$ by a common denominator of its finitely many coefficients to get $g_j'\in R^t$; by Lemma 3 this is again a Gröbner basis with the same standard monomials. Put $a=\prod_j\operatorname{LC}(g_j')$, nonzero because $A$ is a domain.

By Lemma 1, $g_j'\in N_K$ is a $K[x]$-combination $g_j'=\sum_kh_{jk}r_k$. Let $d$ be a common denominator of all coefficients of all $h_{jk}$; then $dh_{jk}\in R$ and $d g_j'=\sum_k(dh_{jk})r_k\in N$. Conversely, by Lemma 3 each $r_k\in N_K$ is a $K[x]$-combination $r_k=\sum_ju_{kj}g_j'$; a common denominator $d'$ of all coefficients of all $u_{kj}$ gives $d'r_k\in R\cdot\{g_j'\}$.

Over $A_f$ the elements $d,d',a$ are units, hence so is every $\operatorname{LC}(g_j')$. From (2), $g_j'=d^{-1}(dg_j')\in N_f$, so $R_f\cdot\{g_j'\}\subseteq N_f$. From (3), $r_k=d'^{-1}(d'r_k)\in R_f\cdot\{g_j'\}$, and $N_f$ is the $R_f$-span of the $r_k$ by Lemma 1, so $N_f\subseteq R_f\cdot\{g_j'\}$. $\square$

Both inclusions in (E) are paid separately, by $d$ and by $d'$. Remark 9 below shows that the second one also follows from the first together with the division argument, so $d'$ could be dropped from $f$; it is kept because it makes (E) visible before any division is performed.

### Lemma 5. Division with unit leading coefficients over $A_f$ [Expository]

*Let $f$ and $G'$ be as in Lemma 4, so that each $\operatorname{LC}(g_j')$ is a unit of $A_f$. For every $v\in R_f^t$ there are $q_1,\ldots,q_m\in R_f$ and $r\in R_f^t$ with*
$$
v=\sum_{j=1}^mq_jg_j'+r,
$$
*every monomial of $r$ standard, and $\operatorname{LM}(q_jg_j')\preceq\operatorname{LM}(v)$ whenever $q_jg_j'\ne0$ and $v\ne0$. The division terminates after finitely many steps.*

**Proof.** Start with the working vector $p=v$, quotients $q_j=0$ and remainder $r=0$. While $p\ne0$, let $c\,u$ be its leading term, $c\in A_f$, $u$ a monomial of $R_f^t$. If some $\operatorname{LM}(g_j')$ divides $u$, say $u=x^\beta\operatorname{LM}(g_j')$, take the first such $j$ and replace $p$ by $p-c\operatorname{LC}(g_j')^{-1}x^\beta g_j'$, adding $c\operatorname{LC}(g_j')^{-1}x^\beta$ to $q_j$. The multiplier lies in $R_f$ because $\operatorname{LC}(g_j')$ is a unit of $A_f$; this is the only place where the leading coefficients are inverted. By (M1) the leading term of $x^\beta g_j'$ is $\operatorname{LC}(g_j')u$ and all its other monomials are strictly below $u$, so the leading term of $p$ cancels and the new $p$ has strictly smaller leading monomial. If no $\operatorname{LM}(g_j')$ divides $u$, move the term $cu$ from $p$ to $r$; again the leading monomial of $p$ strictly decreases. Both steps preserve $v=p+\sum_jq_jg_j'+r$, and every term entering $r$ is standard.

The leading monomials of the successive working vectors form a strictly decreasing sequence, which is finite by Lemma 2(i). At termination $p=0$. Each multiple $c\operatorname{LC}(g_j')^{-1}x^\beta g_j'$ added to $q_jg_j'$ has leading monomial $u\preceq\operatorname{LM}(v)$, and a sum of such multiples, if nonzero, has leading monomial at most the largest of them. $\square$

The division over $K$ used in Lemma 3 is the same algorithm with $A_f$ replaced by $K$. The difference is in the coefficient ring of the output: over $A_f$ the quotients and the remainder have coefficients in $A_f$, which is what the theorem needs.

### Lemma 6. The leading-monomial test for membership in $N_K$ [Expository]

*Let $G'$ be as in Lemma 4. If $0\ne w\in K[x]^t$ has only standard monomials in its support, then $w\notin N_K$. In particular, for $f$ as in Lemma 4, a nonzero $A_f$-combination of standard monomials does not lie in $N_f$.*

**Proof.** If $w\in N_K$, then $\operatorname{LM}(w)\in\operatorname{in}(N_K)$, which is generated by the $\operatorname{LM}(g_j')$, so by Lemma 2(iii) some $\operatorname{LM}(g_j')$ divides $\operatorname{LM}(w)$. But $\operatorname{LM}(w)$ is a monomial of $w$, hence standard. For the second assertion, $R_f^t\subseteq K[x]^t$ and $N_f\subseteq N_K$ because $A_f\subseteq K$ and $N\subseteq N_K$; a nonzero $A_f$-combination of distinct monomials is a nonzero element of $K[x]^t$, since monomials are a basis of the free module $R_f^t$. $\square$

## The theorem

### Theorem 7. Generic freeness [Expository]

*Let $A$ be a Noetherian domain, $B$ an $A$-algebra of finite type, and $M$ a finitely generated $B$-module. Choose a presentation $M\cong R^t/N$ as in the Definitions, a module monomial order, a Gröbner basis $G$ of $N_K$, and $d,d',a,G'$ as in Lemma 4. Put $f=dd'a\ne0$. Then $M_f$ is a free $A_f$-module, and the classes of the standard monomials of $R^t$ form a basis. In particular there is a nonzero $f\in A$ with $M_f$ free over $A_f$. The basis may be infinite.*

**Proof.** By Lemma 1, $M_f\cong R_f^t/N_f$, and by Lemma 4 the leading coefficients of $G'$ are units of $A_f$ and (E) holds.

*Generation.* Let $\bar v\in M_f$ be the class of $v\in R_f^t$. Lemma 5 writes $v=\sum_jq_jg_j'+r$ with $q_j\in R_f$ and $r$ an $A_f$-combination of standard monomials. By the inclusion $R_f\cdot\{g_j'\}\subseteq N_f$ of (E), $\sum_jq_jg_j'\in N_f$, so $\bar v=\bar r$ is an $A_f$-combination of classes of standard monomials.

*Independence.* Suppose $\sum_\mu c_\mu\bar\mu=0$ in $M_f$ for finitely many standard monomials $\mu$ and $c_\mu\in A_f$ not all zero. Then $w=\sum_\mu c_\mu\mu$ is a nonzero element of $R_f^t$ lying in $N_f$, with only standard monomials in its support. Lemma 6 says this is impossible.

So the classes of standard monomials form a basis of $M_f$ over $A_f$. The set of standard monomials is determined by the finitely many leading monomials $\operatorname{LM}(g_j')$; it is infinite as soon as some position $i$ has $e_i$ standard and some variable $x_l$ with no $\operatorname{LM}(g_j')$ of the form $x_l^ke_i$, as in Example 2 with $N=0$. $\square$

### Where each hypothesis was used

- *$A$ Noetherian:* only in Lemma 1, to make $N$ finitely generated, which supplies the finitely many relations $r_k$ behind $d'$ in item (3) of Lemma 4. The method does not need it. Each $g_j'\in N_K=K[x]\cdot N$ is a $K[x]$-combination of finitely many elements of $N$, so a common $d$ with $dg_j'\in N$ exists over any domain, and Remark 9 shows that $f_1=da$ already gives (E) without $d'$. Stacks Lemma 10.118.2 proves the version with $B$ and $M$ of finite presentation over an arbitrary domain, and Stacks Lemma 10.118.7 proves generic freeness for $B$ of finite type and $M$ finite over $B$ over any reduced ring. The Noetherian hypothesis of Theorem 7 is therefore a convenience of this exposition, not a necessary condition.
- *$A$ a domain:* $K$ is a field, products $dd'a$ of nonzero elements are nonzero, leading coefficients multiply without vanishing (Lemma 2(ii)), and $A_f\subseteq K$ is injective, so that $N_f\subseteq N_K$ in Lemma 6. The counter-controls below show what fails without it.
- *$B$ of finite type and $M$ finite over $B$:* they give the finite presentation $R^t\to M$ with $R$ a polynomial ring in finitely many variables. Finitely many variables is what makes Dickson's lemma, hence the finiteness of $G$, available.

### Corollary 8. The finite case: ranks and fibres [Expository]

*Let $A,B,M,f$ be as in Theorem 7 and assume in addition that $M$ is finitely generated as an $A$-module. Then the basis of standard monomials is finite, of cardinality $r=\dim_K(K\otimes_AM)$, and for every prime $\mathfrak p\subset A$ with $f\notin\mathfrak p$,*
$$
\dim_{\kappa(\mathfrak p)}M\otimes_A\kappa(\mathfrak p)=r,\qquad\kappa(\mathfrak p)=A_{\mathfrak p}/\mathfrak pA_{\mathfrak p}.
$$
*For primes containing $f$ the fibre dimension is at least $r$, and it can be larger.*

**Proof.** $M_f$ is finitely generated over $A_f$, being generated by the images of finitely many generators of $M$. A free module with an infinite basis is not finitely generated: finitely many generators involve finitely many basis vectors, and a further basis vector would then be a combination of those, contradicting independence. So the basis is finite, say with $r$ elements, and $K\otimes_AM=K\otimes_{A_f}M_f\cong K^r$. If $f\notin\mathfrak p$, then $A\to\kappa(\mathfrak p)$ factors through $A_f$, so $M\otimes_A\kappa(\mathfrak p)=M_f\otimes_{A_f}\kappa(\mathfrak p)\cong\kappa(\mathfrak p)^r$. For any prime $\mathfrak p$, the local module $M_{\mathfrak p}$ is finitely generated over the local ring $A_{\mathfrak p}$ and $\dim_{\kappa(\mathfrak p)}M\otimes\kappa(\mathfrak p)$ is its minimal number of generators by Nakayama's lemma; those generators span $K\otimes_AM=K\otimes_{A_{\mathfrak p}}M_{\mathfrak p}$ over $K$, so their number is at least $r$. Example 3 shows a strict jump. $\square$

**Warning.** The corollary is only for modules finite over $A$. For a module finite over $B$ but not over $A$ the basis of $M_f$ can be infinite: for $A[x]$ or $\mathbb Z[x,y]/(2y-x^2)$ in Example 4 it is, the fibres $M\otimes\kappa(\mathfrak p)$ for $f\notin\mathfrak p$ are infinite-dimensional $\kappa(\mathfrak p)$-vector spaces, and the rank $\dim_K(K\otimes_AM)$ is an infinite cardinal. Failure of finiteness over $A$ does not force this, however. For $A=k[t]$ and $B=M=A[u]/(tu-1)=A[t^{-1}]$, the module $M$ is not finitely generated over $A$, since finitely many elements have bounded powers of $t$ in their denominators, yet $M_t=A_t$ is free of rank one and every fibre over $D(t)$ is one-dimensional. The hypotheses permit the rank as a possibly infinite cardinal; asserting that it is finite needs $M$ finite over $A$ or a separate argument.

### Remark 9. The second inclusion of (E) is automatic [Expository]

Let $f_1=da$, and suppose only items (1) and (2) of Lemma 4. Over $A_{f_1}$ the leading coefficients are units and $R_{f_1}\cdot\{g_j'\}\subseteq N_{f_1}$. For $v\in N_{f_1}$, Lemma 5 gives $v=\sum_jq_jg_j'+r$ with $r\in N_{f_1}$ (because $v$ and the $g_j'$ are) and $r$ standard; Lemma 6 forces $r=0$, so $v\in R_{f_1}\cdot\{g_j'\}$. Thus (E) holds already over $A_{f_1}$, and $G'$ is a Gröbner basis of $N_{f_1}$ over $R_{f_1}$ in the sense of Cid-Ruiz and Smirnov (their Setup-Definition 2.1 and Theorem 2.5(i), where the element inverted is a common multiple of the leading coefficients of a Gröbner basis of $N$ itself). In Example 3 this gives $f_1=2$ instead of $f=4$. We kept $d'$ in the statement so that the reader sees both directions of the comparison between the original relation module and the chosen Gröbner relations paid explicitly, as the generation step and the independence step use the two directions in opposite ways.

## Counter-controls: what the hypotheses exclude [Expository]

**(a) The element $f$ must be chosen; it is not arbitrary.** Example 1 with $f=5$: $A=\mathbb Z$ is a Noetherian domain, $M=\mathbb Z^2\oplus\mathbb Z/6$, and $M_5$ is not free. The theorem asserts the existence of one good $f$, here any multiple of $6$, and nothing about other nonzero elements.

**(b) A reduced ring that is not a domain: the good locus is dense but not the complement of one hypersurface.** Let $A=\mathbb Z\times\mathbb Z$, Noetherian and reduced, and $M=\mathbb Z\times0\cong A/(0\times\mathbb Z)$. Take $f=(2,1)$, which is nonzero and not nilpotent. Then $A_f=\mathbb Z[\tfrac12]\times\mathbb Z$ and $M_f=\mathbb Z[\tfrac12]\times0$. A free $A_f$-module $A_f^{(I)}$ restricts to the two factors of $\operatorname{Spec}A_f$ as free modules of the same cardinality $|I|$; $M_f$ restricts to a rank-one module on the first factor and to zero on the second. So $M_f$ is not free, although $M\otimes_A\operatorname{Frac}$ makes no sense here and no "generic" obstruction is visible. The conclusion of the theorem does hold for $f=(1,0)$, with $A_f=\mathbb Z$ and $M_f=\mathbb Z$, and trivially for $f=(0,1)$, with $M_f=0$. This is the shape of Stacks Lemma 10.118.7 for reduced rings: a dense open set, covered by several $D(f)$, rather than one $D(f)$.

**(c) A non-reduced ring: the conclusion fails for every $f$ that does not kill the ring.** Let $A=k[\varepsilon]/(\varepsilon^2)$ over a field $k$ and $M=A/(\varepsilon)\cong k$. Every $f=\alpha+\beta\varepsilon$ with $\alpha\ne0$ is a unit, so $A_f=A$ and $M_f=k$, which is not free over $A$: a nonzero free $A$-module has $k$-dimension $2|I|$, even or infinite, while $\dim_kk=1$. Every $f$ with $\alpha=0$ is nilpotent, so $A_f=0$ and $M_f=0$, and the zero module is free over the zero ring. Thus the sentence "there is $f\ne0$ with $M_f$ free" is true for $A=k[\varepsilon]/(\varepsilon^2)$ for a vacuous reason and false for every $f$ that leaves the ring nonzero. The hypothesis "$A$ is a domain" in the theorem, and the instance `IsDomain A` in the archive's statement, make $f\ne0$ equivalent to $A_f\ne0$ and remove both pathologies at once.

**(d) The Noetherian hypothesis.** It is used once, in Lemma 1, and only for $d'$; Remark 9 removes even that use, as explained under "Where each hypothesis was used". There is no non-Noetherian counterexample for a domain $A$. The Stacks Project proves the finite-presentation version (Lemma 10.118.2) by descending the data to a finitely generated subring of $A$, which is Noetherian, but finite presentation is a sufficient alternative, not an exact replacement: Lemma 10.118.7 needs only $B$ of finite type and $M$ finite over $B$, over a reduced base, and for a domain a nonempty open subset of the good locus contains some $D(f)$ with $f\ne0$.

## The archive's route, declaration by declaration

The archive states the theorem as `GenericFreeness.Statement` and closes it as `GenericFreeness.full`. The following table records, for each declaration we read, its hypotheses and the step of the classical dévissage proof it performs. Lines refer to the pinned archive files listed in the source map; all are in `lean/src/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/` unless a path is given.

| Declaration | File:lines | Hypotheses it needs | Content | Reading |
|---|---|---|---|---|
| `GenericFreeness.Statement` | `StGenericFreeness.lean:8–12` | `A` `CommRing`, `IsDomain`, `IsNoetherianRing`; `B` `CommRing`, `Algebra A B`, `Algebra.FiniteType A B`; `M` `AddCommGroup`, `Module B M`, `Module A M`, `IsScalarTower A B M`, `Module.Finite B M`; three universes | $\exists f\ne0$, `Module.Free (Localization.Away f) (LocalizedModule (powers f) M)`. This is Theorem 7 without the explicit basis. | [Lean, read] |
| `IsGenericallyFree A M` | `PGenericFreenessLoc.lean:14–15` | `A` `CommRing` | The conclusion as a predicate on $A$-modules. | [Lean, read] |
| `free_iff_of_isLocalizedModule` | `:17–44` | any localization model of $A_f$ and of $M_f$ | Freeness does not depend on the model of the localization. | [Lean, read] |
| `isLocalizedModule_powers_mul` | `:46–94` | none beyond `CommRing` | Localizing at $a$ and then at $c$ is localizing at $ac$. | [Lean, read] |
| `free_away_mul` | `:96–110` | none | Free at $f$ implies free at $fg$ for every $g$ (shrinking $D(f)$). | [Lean, read] |
| `IsGenericallyFree.of_linearEquiv` | `:112–117` | none | Transport along an $A$-linear isomorphism. | [Lean, read] |
| `isGenericallyFree_of_smul_eq_zero` | `:119–128` | $a\ne0$, $aM=0$ | $M_a=0$ is free: the case $M=R/\mathfrak q$ with $\mathfrak q\cap A\ne0$. | [Lean, read] |
| `isGenericallyFree_of_free` | `:130–133` | `Nontrivial A` | $f=1$ for a free module. | [Lean, read] |
| `IsGenericallyFree.of_injective` | `:135–161` | `IsDomain A`; $N\hookrightarrow M$ with $a^kM\subseteq N$ elementwise | $N$ generically free implies $M$ generically free, with $F=fa$. | [Lean, read] |
| `IsGenericallyFree.of_exact` | `:163–183` | `IsDomain A`; $0\to N_1\to N_2\to N_3\to0$ exact | $f=f_1f_3$; localization is exact, $N_{3,f}$ free hence projective, the sequence splits, $N_{2,f}\cong N_{1,f}\oplus N_{3,f}$. Extension of free modules is free. | [Lean, read] |
| `isGenericallyFree_of_primes` | `PGenericFreeness.lean:15–36` | `IsDomain A`; `R` Noetherian `A`-algebra; every $R/\mathfrak p$ generically free over $A$ | Every finite $R$-module is generically free, by `IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime` (zero module, prime quotients, closure under short exact sequences). This is the dévissage of Stacks Lemma 10.62.1. | [Lean, read] |
| `isGenericallyFree_of_comap_ne_bot` | `:38–46` | $\mathfrak q\cap A\ne0$ | $R/\mathfrak q$ is killed by a nonzero $a\in A$. | [Lean, read] |
| `isGenericallyFree_quotient_bot` | `:48–51` | `IsDomain A` | $R/0=R$ is free over $A$. | [Lean, read] |
| `isGenericallyFree_quotient` | `:53–89` | `hNN`; `A` Noetherian domain; $\mathfrak q$ prime in $A[x_0,\ldots,x_n]$ | Induction on $n$. If $\mathfrak q\cap A\ne0$ or $\mathfrak q=0$, done. Otherwise `hNN` gives $a\ne0$, elements $z_1,\ldots,z_n\in D=R/\mathfrak q$ and a finite set $s\subset D$ such that every $d\in D$ has $a^kd$ in the $A[z]$-span of $s$. The span $N$ is a finite module over $A[y_1,\ldots,y_n]$, generically free by the induction hypothesis through `isGenericallyFree_of_primes`; then `of_injective` with the saturation by powers of $a$. | [Lean, read] |
| `GenericFreeness.proof` | `:93–108` | `hNN` | Presents $B$ as a quotient of `MvPolynomial (Fin n) A` (`Algebra.FiniteType.iff_quotient_mvPolynomial''`), makes $M$ a finite module over the polynomial ring, and applies `isGenericallyFree_of_primes`. | [Lean, read] |
| `GenericFreeness.full` | `PGenericFreenessClosed.lean:10–11` | none | `proof` applied to `GenericNoetherNormalisation.proof`. | [Lean, read] |
| `GenericNoetherNormalisation.Statement` | `StGenericNoetherNormalisation.lean:10–16` | `A` a domain (not necessarily Noetherian); $\mathfrak q$ prime, nonzero, $\mathfrak q\cap A=0$ in $A[x_0,\ldots,x_n]$ | $\exists a\ne0$, $z:\operatorname{Fin}n\to D$, finite $s\subset D$: $\forall d\in D\ \exists k$, $a^kd\in\sum_{t\in s}A[z]\,t$. A Noether normalization up to a denominator: after inverting $a$, $D$ is finite over $A_a[z_1,\ldots,z_n]$. | [Lean, read] |
| `GenericNoetherNormalisation.proof` | `PGenericNoetherNormalisation.lean:204–205` | none | Delegates to `UpperTheory.Reformulated.B.GenericNoetherNormalisationCapelliIdentities.proof`. | [Lean, read] |
| `…CapelliIdentities.proof` | `Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ProofSimp.lean:6–49` | as the statement | Picks $0\ne f\in\mathfrak q$; the chart $e$ makes $e(f)$ a polynomial in one variable over $A[y_1,\ldots,y_n]$ with leading coefficient a nonzero scalar $a$; pseudo-division of any $p$ by $e(f)$ gives $a^kp=e(f)s+r$ with $\deg r<N=\deg e(f)$; modulo $\mathfrak q$ this is $a^k\bar p=\bar r\in\sum_{j<N}A[z]\,\bar X^j$, so $s=\{\bar X^j:j<N\}$. | [Lean, read] |
| `UpperTheory.pseudo_division` | `…/CapelliIdentities/PseudoDivision.lean:5–39` | `R` `CommRing`, $g\ne0$ | $\exists k,q,r$: $\operatorname{lc}(g)^kp=gq+r$, $\deg r<\deg g$; induction on $\deg p$. | [Lean, read] |
| `UpperTheory.exists_monic_change_of_variables` | `…/CapelliIdentities/NoetherNormalizationChart.lean:81–82` | `A` a domain, $f\ne0$ | $\exists$ an $A$-algebra isomorphism $e:A[x_0,\ldots,x_n]\cong A[y_1,\ldots,y_n][X]$ and $a\ne0$ with $\operatorname{lc}(e(f))=a$. The body (`:1–118`) is the weighted shear of the [Noether normalization companion](NOETHER_NORMALIZATION_TEXTBOOK_EN.md#2-a-triangular-change-with-a-nonzero-scalar-leading-coefficient), Lemma 2 there; we did not read it. | [Lean] |

**Unused production in the same file.** `PGenericNoetherNormalisation.lean` also contains a section `Nagata` (`:13–115`: `nagata`, `nagataEquiv`, `degreeOf_zero_nagata`, `exists_leadingCoeff_nagata`), a section `Combination` (`:117–188`: `CombAfterPower` and its closure lemmas, `combAfterPower_pow`), and `algHom_eq_eval₂_finSuccEquiv` (`:190–200`). None of these is used by `GenericNoetherNormalisation.proof`, which delegates at `:204–205`, and a name search over `GroundTheory/HeightsAndTheta` finds no other user. They are a second, unfinished route to the same statement and are not covered by this page.

**What the Lean route gives and what it does not.** It gives $f$ as a product of elements each of which comes from one of three sources: an element of $\mathfrak q\cap A$, the scalar leading coefficient $a$ of a Noether chart, or the product rule of `of_exact`. It does not exhibit a basis of $M_f$; the basis of the free module in `of_exact` is assembled through a splitting chosen by `Module.projective_lifting_property`, which is not constructive in the sense of the division algorithm. The textbook route gives the basis explicitly as the standard monomials and $f$ as the product $dd'a$ of three denominators read off from one Gröbner computation. The textbook route uses `IsDomain A` for nonvanishing of products of nonzero elements and for the fraction field $K$ (Lemmas 3 and 6). The Lean route read here works over $A$ itself: the four `*GenericFreeness*.lean` files never mention a fraction field, and their uses of `IsDomain A` are nonvanishing of products such as $f_1f_3$ in `of_exact` and $fa$ in `of_injective`. Both use the Noetherian hypothesis once: Lean for the module induction over the Noetherian ring $A[x_1,\ldots,x_n]$, this page for the finite presentation. The Noether normalization statement `hNN` is needed only by the Lean route; the Gröbner route replaces it by the division algorithm with unit leading coefficients.

### Mathlib declarations entering the Lean closing [Lean]

All at the pinned commit `0df444a` (files hashed in the source map): `IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime` (`Mathlib/RingTheory/Ideal/AssociatedPrime/Finiteness.lean:119`), `Algebra.FiniteType.iff_quotient_mvPolynomial''` (`Mathlib/RingTheory/FiniteType.lean:174`), `Module.free_of_isLocalizedModule` (`Mathlib/RingTheory/LocalProperties/Projective.lean:37`), `Module.projective_lifting_property` (`Mathlib/Algebra/Module/Projective.lean:91`), `Function.Exact.splitSurjectiveEquiv` (`Mathlib/Algebra/Exact/Basic.lean:381`), `IsLocalizedModule.map_injective` and `map_surjective` (`Mathlib/Algebra/Module/LocalizedModule/Basic.lean:1258,1269`), `Submodule.exists_mem_ne_zero_of_ne_bot` (`Mathlib/Algebra/Module/Submodule/Lattice.lean:101`), and the Noetherianity of polynomial rings `MvPolynomial.isNoetherianRing_fin`, `isNoetherianRing` (`Mathlib/RingTheory/Polynomial/Basic.lean:925,935`). We read `induction_on_isQuotientEquivQuotientPrime`, `iff_quotient_mvPolynomial''`, `free_of_isLocalizedModule` and `isTrivialRelation_of_sum_smul_eq_zero` at statement level and did not read their bodies.

## Where the archive uses the theorem

The only producer–consumer pair in the pinned archive is `GenericFibreTor.proof` (`PGenericFibreTor.lean:32–116`), applied to `GenericFreeness.full` in `AutoClose.GenericFibreTor` (`LocalFiniteness/InjectiveHolomorphicJacobianNeZeroHolds.lean:154–155`). The statement `GenericFibreTor.Statement` (`StGenericFibreTor.lean:12–16`) reads: for finite index types $\sigma,\iota$ and an ideal $L$ of $\mathbb C[\sigma][\iota]$, there is $0\ne F\in\mathbb C[\sigma]$ such that for every point $t\in\mathbb C^\sigma$ with $F(t)\ne0$,
$$
L\cap\ker(\mathrm{ev}_t)\subseteq\ker(\mathrm{ev}_t)\cdot L,
$$
where $\ker(\mathrm{ev}_t)$ is the ideal of $\mathbb C[\sigma][\iota]$ generated by the maximal ideal $\mathfrak m_t\subset\mathbb C[\sigma]$ of the point $t$ (the file first identifies the kernel of the fibre map $\mathbb C[\sigma][\iota]\to\mathbb C[\iota]$ with that ideal, `ker_fibreMap`, `:10–13`). The inclusion is the vanishing of $\operatorname{Tor}_1^{\mathbb C[\sigma]}(\mathbb C[\sigma]/\mathfrak m_t,\ \mathbb C[\sigma][\iota]/L)$, that is, exactness of $0\to L\to\mathbb C[\sigma][\iota]\to\mathbb C[\sigma][\iota]/L\to0$ after tensoring with the residue field at $t$.

The proof we read [Lean, read] applies Theorem 7 with $A=\mathbb C[\sigma]$, $B=M=\mathbb C[\sigma][\iota]/L$, in universe $0$, to get $F$ with $M_F$ free over $A_F$. Free implies flat (`Module.Flat.of_free`), $A_F$ is flat over $A$ (`IsLocalization.flat`), so $M_F$ is flat over $A$ (`Module.Flat.trans`). For $x\in L\cap\ker(\mathrm{ev}_t)$ write $x=\sum_ma_m\mu_m$ over its monomials $\mu_m$ in $\iota$ with coefficients $a_m\in\mathfrak m_t$; the relation $\sum_ma_m\bar\mu_m=0$ in $M_F$ is trivial by the equational criterion for flatness (`Module.Flat.isTrivialRelation_of_sum_smul_eq_zero`, `Mathlib/RingTheory/Flat/EquationalCriterion.lean:177`): $\bar\mu_m=\sum_jA_{mj}y_j$ in $M_F$ with $\sum_ma_mA_{mj}=0$. Denominators are cleared back into $M$ (`IsLocalizedModule.exist_integer_multiples_of_finite`), the finitely many equalities in $M_F$ are lifted to equalities in $M$ after multiplying by elements $c_m$ of the powers of $F$, and the product $V$ of these with the denominator $b$ gives $(Vb)x\in\mathfrak m_t L$ (`hJ`). Since $(Vb)(t)\ne0$ on $D(F)$, the unit factor is removed by `mem_of_smul_mem` (`:12–30`), and $x\in\mathfrak m_tL$. The consumer uses only "free implies flat"; the basis itself is never used.

Further consumers, cited at statement level [Lean]: `GenericFibreRadical.proof` (`PGenericFibreRadical.lean:35`) and `GenericFibreRadicalPrime.proof` (`PGenericFibreRadicalPrime.lean:194`), applied to `AutoClose.GenericFibreTor` in `LocalFiniteness/BranchInverseOffHypersurfaceHolds.lean:68` and `ParametrisationSheetsConnectedHolds.lean:86`. Whether this chain is on the dependency closure of the five main theorems is recorded in the [source map](../sources/SOURCES.md#chapter-10-generic-freeness-sources) from the export-closure check; we make no claim about it in this text.

## Remarks on the sources

Grothendieck states the theorem as Lemme (6.9.2) in EGA IV, Seconde partie, §6.9 "Le théorème de platitude générique", for $A$ a Noetherian domain, $B$ an $A$-algebra of finite type and $M$ a finite $B$-module, and proves it by induction on the dimension of $B\otimes_AK$; Théorème (6.9.1) is the scheme-theoretic form over an integral locally Noetherian base. The Stacks Project gives the same proof as Lemma 10.118.1, with dévissage into prime quotients and Noether normalization over a localization, and in Lemma 10.118.2 removes the Noetherian hypothesis in favour of finite presentation. Its Lemma 10.118.7 is the reduced-base statement illustrated in counter-control (b). Eisenbud's Theorem 14.4 is the same statement. Matsumura's proof via a filtration $M_{n+1}=M_n+TM_n$ whose successive quotients eventually stabilize, as retold by Staats, is a third dévissage route and is close in spirit to the archive's `of_exact` step.

The Gröbner route of this page is the one made explicit by Cid-Ruiz and Smirnov (Theorem 2.5(i) and Corollary 2.6), who attribute the idea of inverting the leading coefficients of a Gröbner basis over a Noetherian domain to Vasconcelos and to Derksen and Kemper; their "generic Macaulay theorem" is our Theorem 7 with $f$ taken as a common multiple of the leading coefficients of a Gröbner basis of $N$ over $R$ itself, where "Gröbner basis over $A$" means that the initial submodule, generated by leading terms with coefficients, is generated by the leading terms of $G$. Our Lemma 4 instead computes over $K$ and then pays the two denominators $d,d'$, which is the elementary form of the same idea and avoids defining Gröbner bases over a ring that is not a field. Blechschmidt gives a constructive proof for reduced rings, by induction over staircases of monomials ordered by Dickson's lemma; it is the same standard-monomial picture with the field replaced by a reduced ring and the single $f$ replaced by a dense open set.

## Masullo's counterpart

None. Masullo's draft has no generic freeness, no Gröbner bases and no module over a parameter ring; its commutative algebra is that of adelic function spaces (Chapters 2–3).
