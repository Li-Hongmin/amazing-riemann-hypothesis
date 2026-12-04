# 17 companion. Bollobás’s set-pair inequality

**[Expository]** The proof below is the uniform-permutation argument. The pinned Mathlib tree has no declaration of this theorem, so the whole proof is classical. The finite-set, permutation-count and binomial bodies used along the way are read at the pin and recorded in the source map. [Declaration and literature map](../sources/SOURCES.md#ch17-bollobas-sources)

## Motivation

The LYM inequality charges each member of an antichain the reciprocal of its layer size and proves that the total charge is at most one. Erdős–Ko–Rado fixes one layer and asks how many sets can pairwise meet. Bollobás’s inequality handles a third selection rule. Instead of single sets it selects pairs $(A_i,B_i)$ of disjoint sets, and the rule is a cross condition: the first set of one pair must meet the second set of every other pair. The charge for a pair depends only on the two sizes, and the total charge is again at most one. The LYM inequality is the special case where the second set of each pair is the complement of the first. [LYM and Sperner](17-lym-and-sperner.md) · [Erdős–Ko–Rado](17-erdos-ko-rado.md)

The proof samples a uniform random linear order of the ground set and watches, for each pair, whether every element of $A_i$ comes before every element of $B_i$. The cross condition makes these events pairwise disjoint, and the probability of each event is a single reciprocal binomial coefficient.

## An example with six pairs on four points

Take $X=\{1,2,3,4\}$ and let $A$ run over the six two-element subsets, with $B=X\setminus A$:
$$
(12,34),\quad(13,24),\quad(14,23),\quad(23,14),\quad(24,13),\quad(34,12).
$$
Here $12$ abbreviates $\{1,2\}$. Each pair is disjoint. For two different pairs $A\ne A'$, the set $A$ is not contained in $A'$ because both have two elements, so $A$ meets $X\setminus A'$. Each pair receives the charge $1/\binom{4}{2}=1/6$, and six pairs give exactly $1$. The $4!=24$ orders of $X$ fall into six classes of $4$ according to which two-element set occupies the first two positions, so the six events partition the sample space. The orders $(1,2,3,4)$, $(1,2,4,3)$, $(2,1,3,4)$ and $(2,1,4,3)$ form the class of $(12,34)$.

## Definitions

Throughout, all sets are finite. Let $I$ be a finite index set, possibly empty. A **cross-intersecting system of set pairs** is a family $(A_i,B_i)_{i\in I}$ with

1. $A_i\cap B_i=\varnothing$ for every $i\in I$, and
2. $A_i\cap B_j\ne\varnothing$ for every two distinct $i,j\in I$.

Write $a_i=\lvert A_i\rvert$ and $b_i=\lvert B_i\rvert$. Condition 2 is required in both directions: $A_i$ meets $B_j$ and $A_j$ meets $B_i$. The **ground set** is $U=\bigcup_{i\in I}(A_i\cup B_i)$, with $N=\lvert U\rvert$. The unions $A_i\cup B_i$ are allowed to differ from one index to another and need not equal $U$.

A **linear order** of $U$ is a bijection $\sigma$ from $\{1,\ldots,N\}$ onto $U$. The element $\sigma(p)$ is in position $p$. There are $N!$ linear orders. For disjoint subsets $A,B\subseteq U$, say that **$A$ precedes $B$ in $\sigma$** if every position of an element of $A$ is smaller than every position of an element of $B$. If $A$ or $B$ is empty, the condition holds for every $\sigma$. Let
$$
E_i=\{\sigma : A_i \text{ precedes } B_i \text{ in } \sigma\}.
$$

<a id="relative-order-count"></a>

## The relative-order count

**Lemma (relative order of two disjoint sets).** Let $U$ have $N$ elements and let $A,B\subseteq U$ be disjoint with $\lvert A\rvert=a$ and $\lvert B\rvert=b$. The number of linear orders of $U$ in which $A$ precedes $B$ is
$$
\frac{N!}{\binom{a+b}{a}}=\binom{N}{a+b}\,a!\,b!\,(N-a-b)!.
$$
In particular the proportion $1/\binom{a+b}{a}$ does not depend on $N$.

**Proof.** Put $S=A\cup B$, so $\lvert S\rvert=a+b\le N$. A linear order $\sigma$ of $U$ determines three data: the set $P\subseteq\{1,\ldots,N\}$ of positions occupied by elements of $S$, the induced order of $S$, and the induced order of $U\setminus S$. Here the induced order of a subset lists its elements in increasing position. Conversely, given a set $P$ of $a+b$ positions, an order of $S$ and an order of $U\setminus S$, fill the positions in $P$ from left to right with the order of $S$ and the remaining positions with the order of $U\setminus S$. The two constructions are inverse to each other, so linear orders correspond bijectively to triples. Counting triples gives
$$
N!=\binom{N}{a+b}\,(a+b)!\,(N-a-b)!.
$$
The condition that $A$ precedes $B$ depends only on the induced order of $S$. It holds exactly when the first $a$ entries of that order are the elements of $A$ in some order and the last $b$ entries are the elements of $B$ in some order. There are $a!\,b!$ such orders of $S$. Replacing $(a+b)!$ by $a!\,b!$ in the triple count gives the number of orders in which $A$ precedes $B$ as $\binom{N}{a+b}a!\,b!\,(N-a-b)!$. Dividing by the triple count of all orders and using $\binom{a+b}{a}a!\,b!=(a+b)!$ gives the proportion $a!\,b!/(a+b)!=1/\binom{a+b}{a}$. When $a=0$ or $b=0$ the condition is vacuous, every order qualifies, and $\binom{a+b}{a}=1$ agrees. $\square$

The lemma is the only place where the size of the ground set enters, and it cancels. This is what allows pairs with different unions in one system.

<a id="disjoint-events"></a>

## The events are pairwise disjoint

**Lemma (order contradiction).** Let $(A_i,B_i)_{i\in I}$ be a cross-intersecting system and let $i\ne j$. No linear order of $U$ lies in both $E_i$ and $E_j$.

**Proof.** By condition 2 choose $x\in A_i\cap B_j$ and $y\in A_j\cap B_i$. Since $x\in A_i$ and $y\in B_i$ and $A_i\cap B_i=\varnothing$, the elements $x$ and $y$ are distinct. Suppose $\sigma\in E_i\cap E_j$. In $E_i$, every element of $A_i$ comes before every element of $B_i$, so $x$ comes before $y$. In $E_j$, every element of $A_j$ comes before every element of $B_j$, so $y$ comes before $x$. Two distinct elements cannot each come before the other. $\square$

Condition 2 is used in both directions: $A_i\cap B_j$ supplies $x$ and $A_j\cap B_i$ supplies $y$. The counterexample below shows that neither direction can be dropped.

<a id="bollobas-theorem"></a>

## The inequality

**Theorem (Bollobás).** For every cross-intersecting system $(A_i,B_i)_{i\in I}$ of finite sets,
$$
\sum_{i\in I}\frac{1}{\binom{a_i+b_i}{a_i}}\le 1.
$$

**Proof.** Let $U$ be the ground set and $N=\lvert U\rvert$. The sets $E_i$ are subsets of the set of all $N!$ linear orders of $U$, and by the order contradiction they are pairwise disjoint. The cardinality of a union of pairwise disjoint finite sets is the sum of the cardinalities, so
$$
\sum_{i\in I}\lvert E_i\rvert=\Bigl\lvert\bigcup_{i\in I}E_i\Bigr\rvert\le N!.
$$
By the relative-order count, $\lvert E_i\rvert=N!/\binom{a_i+b_i}{a_i}$ for every $i$, because $A_i$ and $B_i$ are disjoint subsets of $U$. Division by $N!>0$ gives the inequality. $\square$

In probabilistic language, a uniform random linear order of $U$ lies in $E_i$ with probability $1/\binom{a_i+b_i}{a_i}$, and the events exclude one another, so the probabilities add up to at most one. Equality holds exactly when every linear order lies in some $E_i$. The six-pair example above has this property.

**Boundary cases.**

- **Empty index set.** The sum is empty and equals $0\le1$. The ground set is empty and has one linear order.
- **One pair.** The system has no cross condition to satisfy, and the sum is $1/\binom{a+b}{a}\le1$. Equality holds exactly when $a=0$ or $b=0$, including the pair $(\varnothing,\varnothing)$ with $\binom{0}{0}=1$. For $a,b\ge1$, the strict inequality $\binom{a+b}{a}\ge a+b\ge2$ holds.
- **Empty sets in a larger system.** If $\lvert I\rvert\ge2$, condition 2 forces every $A_i$ and every $B_i$ to be nonempty, since each must contain an element of some intersection. Hence all weights are at most $1/2$. It also forces the pairs to be distinct: if $(A_i,B_i)=(A_j,B_j)$ with $i\ne j$, then $A_i\cap B_j=A_i\cap B_i=\varnothing$ contradicts condition 2.
- **A system with two indices.** The pairs $(\{1\},\{2\})$ and $(\{2\},\{1\})$ have total weight $1/2+1/2=1$. The two orders of $\{1,2\}$ are split one to each event.

## The uniform corollary and its sharpness

**Corollary (uniform sizes).** If $a_i=r$ and $b_i=s$ for all $i\in I$ then $\lvert I\rvert\le\binom{r+s}{r}$. The bound is attained by any $(r+s)$-element set $X$ with $A$ running over all $r$-subsets of $X$ and $B=X\setminus A$.

**Proof.** Every weight equals $1/\binom{r+s}{r}$, so the theorem reads $\lvert I\rvert/\binom{r+s}{r}\le1$. For the construction, each pair is disjoint by definition, and there are $\binom{r+s}{r}$ pairs since $A$ determines $B$. For two distinct $r$-subsets $A\ne A'$, the set $A$ is not a subset of $A'$ because both have exactly $r$ elements, so $A\cap(X\setminus A')\ne\varnothing$. The system is cross-intersecting and has $\binom{r+s}{r}$ members. $\square$

In the construction, every linear order of $X$ lies in exactly one event, namely the event of the $r$-set occupying the first $r$ positions. Each event has $r!\,s!$ orders, and $\binom{r+s}{r}r!\,s!=(r+s)!$ is the identity behind the equality.

<a id="non-uniform-example"></a>

## A non-uniform example

Take the three pairs
$$
(\{1\},\{2,3\}),\qquad(\{2\},\{1,3\}),\qquad(\{3,4\},\{1,2\}).
$$
Each pair is disjoint. The six cross conditions are $\{1\}\cap\{1,3\}$, $\{2\}\cap\{2,3\}$, $\{1\}\cap\{1,2\}$, $\{3,4\}\cap\{2,3\}=\{3\}$, $\{2\}\cap\{1,2\}$ and $\{3,4\}\cap\{1,3\}=\{3\}$, all nonempty. The first two pairs have union $\{1,2,3\}$ and the third has union $\{1,2,3,4\}$, so the unions differ and the ground set is $U=\{1,2,3,4\}$ with $N=4$. The weights are $1/\binom{3}{1}+1/\binom{3}{1}+1/\binom{4}{2}=1/3+1/3+1/6=5/6$.

Among the $24$ orders of $U$, the first event has $24/3=8$ members: those in which $1$ comes before both $2$ and $3$, whatever the position of $4$. The second event has $8$ members by the same rule for $2$. The third event has $24/6=4$ members, namely $(3,4,1,2)$, $(3,4,2,1)$, $(4,3,1,2)$ and $(4,3,2,1)$. These $8+8+4=20$ orders are distinct, as the order contradiction predicts. The remaining $4$ orders are those in which $3$ comes before $1$ and $2$ while $4$ does not: $(3,1,2,4)$, $(3,1,4,2)$, $(3,2,1,4)$ and $(3,2,4,1)$. The count $20\le24$ is the inequality $5/6\le1$, and the run script lists all $24$ orders and checks each membership exactly.

This system cannot be completed to total weight $1$ by a fourth pair of weight $1/6$. A weight of $1/6$ requires sizes $(2,2)$, $(1,5)$ or $(5,1)$. For $(2,2)$, the new $B_4$ must meet $A_1=\{1\}$ and $A_2=\{2\}$, so $B_4=\{1,2\}$, and then $A_4\cap B_3=A_4\cap\{1,2\}=A_4\cap B_4=\varnothing$. For $(1,5)$, the single element of $A_4$ must lie in $B_1\cap B_2\cap B_3=\{2,3\}\cap\{1,3\}\cap\{1,2\}=\varnothing$. For $(5,1)$, the single element of $B_4$ must lie in $A_1\cap A_2\cap A_3=\varnothing$. The argument does not depend on the ground set, so no enlargement helps.

<a id="skew-counterexample"></a>

## Dropping the two-sided cross condition

**Without any cross condition.** Take the same pair $(\{1\},\{2\})$ at two indices. Condition 1 holds and the total weight is $1/2+1/2=1$; three indices give $3/2>1$. The events coincide instead of being disjoint.

**With the cross condition in one direction only.** Order the indices as $1,\ldots,m$ and require $A_i\cap B_j\ne\varnothing$ only for $i<j$. Take
$$
A_i=\{i\},\qquad B_i=\{1,\ldots,i-1\}\qquad(1\le i\le m).
$$
Then $A_i\cap B_i=\varnothing$, and for $i<j$ the element $i$ lies in $B_j$, so the one-sided condition holds. The weight of the $i$th pair is $1/\binom{i}{1}=1/i$, and the total is $1+1/2+\cdots+1/m$, which equals $3/2$ already for $m=2$ and grows without bound. The two-sided condition fails because $A_j\cap B_i=\{j\}\cap\{1,\ldots,i-1\}=\varnothing$ for $i<j$. In the proof, the order contradiction needs both $x\in A_i\cap B_j$ and $y\in A_j\cap B_i$. With $m=2$ the event $E_1$ is the whole sample space, since $B_1=\varnothing$, so it cannot be disjoint from $E_2$.

For uniform sizes the one-sided condition still gives $m\le\binom{r+s}{r}$. This is Lovász’s skew version, proved by exterior algebra, with a short proof by Frankl. In the harmonic example the sizes $b_i=i-1$ vary, which is why the sum escapes. The uniform skew statement is cited here from the literature and not proved in this companion. [Lovász 1977](https://zbmath.org/?q=an%3A0361.05027) · [Frankl 1982](https://doi.org/10.1016/S0195-6698%2882%2980025-5)

## Comparison with LYM and Erdős–Ko–Rado

For an antichain $\mathcal F\subseteq2^{[n]}$, the pairs $(A,[n]\setminus A)$ for $A\in\mathcal F$ form a cross-intersecting system: $A\cap([n]\setminus A')\ne\varnothing$ because $A\not\subseteq A'$. The weight of such a pair is $1/\binom{n}{\lvert A\rvert}$, so Bollobás’s inequality specializes to the LYM inequality. The permutation events are the same: $A$ precedes its complement exactly when $A$ is the first $\lvert A\rvert$ entries of the order, which is the maximal-chain incidence in the LYM companion. [LYM weight budget](17-lym-and-sperner.md#the-weight-budget)

Erdős–Ko–Rado restricts one layer and bounds an intersecting family by $\binom{n-1}{k-1}$. Its hypothesis concerns single sets: no two members may be disjoint. The Bollobás hypothesis concerns pairs: the first member of one pair may not miss the second member of another pair. The six-pair example has the disjoint sets $\{1,2\}$ and $\{3,4\}$ among its first members, so it is not an intersecting family in the Erdős–Ko–Rado sense. Conversely, every antichain, intersecting or not, yields a cross-intersecting system of complement pairs, and for a $k$-uniform family the Bollobás bound on those pairs is the layer size $\binom{n}{k}$, not the Erdős–Ko–Rado bound $\binom{n-1}{k-1}$. The two theorems bound different objects, and neither contains the other. [Erdős–Ko–Rado companion](17-erdos-ko-rado.md)

## Notes on sources and Chapter 17

**[Lean, read]** The pinned Mathlib tree contains the LYM inequality, Sperner’s theorem and the Erdős–Ko–Rado upper bound, read in the two previous companions, but no form of Bollobás’s inequality. The finite bodies used by the proof above are present and were read at the pin: the factorial count of permutations of a finite set by recursion on a list and the no-duplicates argument on head images; the identity $\binom{n}{k}k!(n-k)!=n!$ by induction with Pascal’s rule; the disjoint-union cardinality identity and its iterated form for pairwise disjoint finite unions; and the two-element characterization of disjointness. The archive uses these same bodies in a permutation-probability count: it splits the permutations of $\{0,\ldots,N-1\}$ containing a $p$-cycle according to that cycle, proves the parts pairwise disjoint through the disjoint-union identity on supports, counts each part by a product bijection, and evaluates the total by the factorial identity. [Pinned permutation count](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Fintype/Perm.lean#L38-L46) · [Factorial identity](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Choose/Basic.lean#L140-L157) · [Declaration map](../sources/SOURCES.md#ch17-bollobas-sources)

**[Expository]** Bollobás proved the inequality in 1965 as a statement about generalized graphs. The permutation proof is Katona’s 1974 solution of a problem of Ehrenfeucht and Mycielski; Jaeger and Payan and Tarján found related proofs independently. [Bollobás 1965](https://doi.org/10.1007/BF01904851) · [Katona 1974](https://doi.org/10.1016/0097-3165%2874%2990018-1)

This companion belongs to Chapter 17’s classical background on finite-set selection. The host construction obtains its bounded-ratio relation exclusion and orbit-window bound from a sphere layer and a carry-free integer encoding, documented in the mother chapter. The pair selection here is background and creates no formal dependency. [Chapter 17 finite-set background](17-behrends-sphere-lemma-and-host-geometry.md#p13-set-pair-companion)
