# 17 companion. The Erdős–Ko–Rado theorem

**[Expository]** The proof below uses Katona’s circle method. The pinned Mathlib theorem proves the same upper bound by a shadow argument. [Declaration and literature map](../sources/SOURCES.md#ch17-ekr-sources)

## Motivation

In the Boolean lattice, distinct subsets of the same size are automatically incomparable under inclusion. The LYM inequality and Sperner’s theorem control families of incomparable sets across all sizes. If the size has already been fixed, we can ask a different question: how many sets can we keep if every two have to meet? Permutation chains sample the layers in the LYM proof. Circular orders let us sample several members of one layer at a time and see which of them can coexist. [LYM and Sperner](17-lym-and-sperner.md)

## A star and a triangle on five points

For $n=5$ and $k=2$, think of a two-element subset as an edge on five labelled vertices. The four edges
$$
\{1,2\},\quad \{1,3\},\quad \{1,4\},\quad \{1,5\}
$$
all meet at vertex $1$. They form a **star**. The three edges
$$
\{1,2\},\quad \{1,3\},\quad \{2,3\}
$$
also meet pairwise. Their three pairwise intersections are $\{1\}$, $\{2\}$ and $\{3\}$, and their total intersection is empty. The theorem gives an upper bound of $\binom{4}{1}=4$. The star reaches it and the triangle has one fewer edge.

## Definitions and theorem

Write $[n]=\{1,\ldots,n\}$ and $\binom{[n]}{k}=\{A\subseteq[n]: |A|=k\}$. A subfamily of this layer is **intersecting** if $A\cap B\ne\varnothing$ for all distinct members $A,B$. When $k\ge 1$, each member also meets itself.

<a id="erdos-ko-rado-theorem"></a>

**Theorem (Erdős–Ko–Rado).** Let $n,k$ be integers with $1\le k\le n/2$. If $\mathcal F\subseteq\binom{[n]}{k}$ is intersecting, then
$$
|\mathcal F|\le \binom{n-1}{k-1}.
$$
For every $x\in[n]$, the star $\{A\in\binom{[n]}{k}:x\in A\}$ attains the bound. [Original theorem, 1961, Theorem 1, p. 313; this is its uniform special case](https://doi.org/10.1093/qmath/12.1.313)

A **circular order** is a clockwise list $(x_0,\ldots,x_{n-1})$ of the $n$ different labels, taken up to cyclic rotation. We impose no identification by reversal. The reversed list gives a different order when $n\ge 3$, since the successor of a label becomes its predecessor. For $n=2$ the reversed list is already a rotation. Each order has a unique representative starting with label $1$, so there are $(n-1)!$ orders.

In one representative, the interval starting at position $a$ is
$$
I_a=\{x_a,x_{a+1},\ldots,x_{a+k-1}\},
$$
with subscripts taken modulo $n$. Here $1\le k<n$. The predecessor of $x_a$ is outside $I_a$, and each other label in $I_a$ has its predecessor inside it. The labels are distinct, so the set $I_a$ determines its unique start and the $n$ possible starts give $n$ different sets.

## The interval lemma

<a id="katona-interval-lemma"></a>

**Lemma.** On a fixed circular order of $n$ labels with $1\le k\le n/2$, every intersecting family of length-$k$ intervals has at most $k$ members.

**Proof.** An empty family satisfies the bound. Otherwise rotate the indexing so that one member is $I_0$. For an integer start $a$ with $k\le a\le n-k$, its positions $a,\ldots,a+k-1$ all lie between $k$ and $n-1$. Thus $I_a$ is disjoint from $I_0$. The other possible starts, apart from $0$, are exactly
$$
1,\ldots,k-1 \qquad\text{and}\qquad n-k+1,\ldots,n-1.
$$
Pair start $i$ with start $i-k$ modulo $n$ for each $1\le i\le k-1$. The second starts are precisely $n-k+1,\ldots,n-1$, each once. For a given $i$, the two intervals use the consecutive position ranges $i-k,\ldots,i-1$ and $i,\ldots,i+k-1$. The combined run of $2k$ positions has distinct residues modulo $n$: the difference between any two positions in the run is nonzero and has absolute value at most $2k-1<n$. Hence the two intervals in each pair are disjoint. At most one start from each pair occurs in the family, giving $1+(k-1)=k$.

At $n=2k$ the same run covers every position exactly once, and the excluded range $k\le a\le n-k$ consists of the single start $k$. At $k=1$ there are no pairs of candidate starts and only $I_0$ can occur. $\square$

## Counting incidences with circular orders

<a id="circle-double-count"></a>

Let $\mathcal C$ be the set of circular orders under the rotation convention above. Count
$$
\mathcal D=\{(C,A): C\in\mathcal C,\ A\in\mathcal F,\ A\text{ is an interval of }C\}.
$$
For each $C$, the interval lemma bounds its contribution by $k$, so $|\mathcal D|\le k(n-1)!$.

Fix $A\in\mathcal F$. Whenever $A$ is an interval, rotate the list so that the unique start of $A$ is first. The next $k-1$ entries finish the elements of $A$ and the remaining $n-k$ entries list its complement. Conversely, every ordering of $A$ followed by every ordering of its complement gives such a circle. Both lists can be recovered from the circle by starting at that unique label, so this is a bijection. The number of circular orders containing $A$ as an interval is therefore $k!(n-k)!$. In a count with a distinguished position $0$ there would be $n$ representatives per circle, multiplying **both** counts by $n$.

Together the counts give
$$
|\mathcal D|=|\mathcal F|\,k!(n-k)!\le k(n-1)!,
\qquad
|\mathcal F|\le \frac{k(n-1)!}{k!(n-k)!}=\binom{n-1}{k-1}.
$$
For a fixed $x$, all members of its star meet at $x$. Deleting $x$ gives a bijection with the $(k-1)$-subsets of the other $n-1$ labels, so the star has the stated size. $\square$

For $n=5$ and $k=2$, there are $4!=24$ circles and each specified edge occurs on $2!3!=12$ circles. The star has $4\cdot 12=48$ incidences, two on every circle since the two incident edges at $1$ are its two neighbour edges. The triangle has $3\cdot 12=36$ incidences. For instance, in the order $(1,2,4,3,5)$ only the edge $\{1,2\}$ of the triangle is consecutive.

## Boundary cases and comparison with Sperner

**At $n=2k$.** The $k$-subsets fall into $\frac12\binom{2k}{k}$ complementary pairs. Each pair contributes at most one member. Two disjoint $k$-sets in this layer must be complements, since together they use all $2k$ labels. Thus choosing one from each pair also gives an intersecting family with $\binom{2k-1}{k-1}$ members.

<a id="six-point-non-star"></a>

For $n=6$ and $k=3$, take every triple with at least two labels in $\{1,2,3\}$. Writing $123$ for $\{1,2,3\}$, the members are
$$
123,\quad 124,\ 125,\ 126,\quad 134,\ 135,\ 136,\quad 234,\ 235,\ 236.
$$
There are $\binom{3}{3}+\binom{3}{2}\binom{3}{1}=1+9=10=\binom{5}{2}$ members. Any two share a label in $\{1,2,3\}$, since two subsets of size at least two in a three-element set cannot be disjoint. The total intersection is empty: $123$ excludes the outside labels, and $234$, $134$ and $124$ exclude $1$, $2$ and $3$ respectively. This family attains the bound and has no star centre.

**Above half the ground set.** For $n/2<k\le n$, any two $k$-sets satisfy $|A\cap B|=2k-|A\cup B|\ge 2k-n>0$. The whole layer is intersecting. For $k<n$ its size $\binom{n}{k}$ exceeds $\binom{n-1}{k-1}$ by $\binom{n-1}{k}>0$. For $k=n$ the layer and the star both consist of the whole ground set. The theorem assumes $k\ge 1$. At $k=0$ the only possible member is $\varnothing$ and there is no star member containing a fixed point.

**Sperner’s theorem.** Its hypothesis forbids inclusion between distinct members of a family of subsets of $[n]$, possibly of different sizes. Its sharp bound is $\binom{n}{\lfloor n/2\rfloor}$. The Erdős–Ko–Rado hypothesis fixes one size and forbids disjoint pairs, giving the sharp bound $\binom{n-1}{k-1}$ under $2k\le n$. For example, the full two-element layer on five points is a Sperner antichain of size $10$, and it contains the disjoint pair $\{1,2\}$ and $\{3,4\}$. [LYM and Sperner](17-lym-and-sperner.md)

## Notes on sources and Chapter 17

**[Lean, read]** In the pinned Mathlib upper-bound proof, one takes the complement of each member of the family and forms the iterated shadow consisting of all $k$-subsets of those complements. This shadow is disjoint from the original family by intersection. The Lovász form of Kruskal–Katona forces the two disjoint families together to exceed the whole layer if the proposed bound fails. The circle lemma and counting bijection above are the book’s classical exposition of Katona’s method. [Pinned theorem body](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SetFamily/KruskalKatona.lean#L347-L389) · [Katona’s 1972 note, pp. 183–184](https://doi.org/10.1016/0095-8956%2872%2990054-8)

This companion belongs to Chapter 17’s classical background on finite-set selection. The host construction uses a sphere layer and an integer encoding to supply its bounded-relation exclusion. [Chapter 17 finite-set background](17-behrends-sphere-lemma-and-host-geometry.md#p13-intersecting-family-companion)
