# The LYM inequality and Sperner’s theorem

> This P13 companion gives classical textbook proofs [Expository]. The pinned Mathlib proof of the
> same LYM inequality and its Sperner consequence is discussed at the end of the page [Lean, read].
> [Chapter 17](17-behrends-sphere-lemma-and-host-geometry.md#p13-boolean-layer-companion) · [Source map](../sources/SOURCES.md#ch17-lym-sources)

## Motivation

An antichain of subsets can concentrate in one layer of the Boolean lattice or spread across several.
How much of each layer can it occupy? A set in a small layer costs more than a set in a large one,
because it lies on a greater fraction of the maximal chains. Counting these fractions gives a
single weight budget across all layers.

## An example on four elements

On $\{1,2,3,4\}$, take the family consisting of $\{1\}$, $\{2,3\}$, $\{2,4\}$ and $\{3,4\}$.
The pairs have equal size and all avoid $1$, so the family is an antichain. It takes $1/4$ of the
singleton layer and $3/6$ of the pair layer, for a total weight of $3/4$. Taking all six pairs gives
weight $6/6=1$ and will attain the size bound.

## Definitions and the chain count

Let $[n]=\{1,\ldots,n\}$ for $n\ge 0$. Order its power set $2^{[n]}$ by inclusion. A **chain** is a
family in which every two members are comparable. Its length is the number of members. A chain is
**maximal** if it cannot be enlarged as a chain in $2^{[n]}$. An **antichain** is a family in which
every two distinct members are incomparable. Write $L_k$ for the layer of $k$-element subsets,
$b_k=\binom{n}{k}=\lvert L_k\rvert$ and $\mathcal F_k=\mathcal F\cap L_k$. For any family define its
**Lubell weight**
$$
W(\mathcal F)=\sum_{A\in\mathcal F}\frac{1}{b_{\lvert A\rvert}}
=\sum_{k=0}^n\frac{\lvert\mathcal F_k\rvert}{b_k}.
$$
All the $b_k$ in this formula are positive, since a $k$-element subset exists for $0\le k\le n$.

**Lemma (maximal chains through a set).** There are $n!$ maximal chains, and a fixed $k$-set $A$
lies on $k!(n-k)!$ of them.

**Proof.** A maximal chain contains $\varnothing$ and $[n]$, since either endpoint can be added to
any chain. If successive members $X\subsetneq Y$ have a gap of at least two in size, add
$X\cup\{y\}$ for any $y\in Y\setminus X$. This enlarges the chain, so every gap has size one.
Conversely, a chain with one member at each size is maximal. A set comparable with the member
of its own size must equal that member.

Thus a maximal chain is recovered from the order in which its elements are added. A permutation
$(a_1,\ldots,a_n)$ gives the chain with members $C_j=\{a_1,\ldots,a_j\}$ for $0\le j\le n$.
The unique element of $C_j\setminus C_{j-1}$ recovers $a_j$. There are $n(n-1)\cdots 1=n!$ orders,
with one empty order when $n=0$. To contain $A$, the chain must have $C_k=A$. Its first $k$ entries
are therefore an arbitrary ordering of $A$, and its last $n-k$ entries an independent ordering of
$[n]\setminus A$. Concatenation and restriction are inverse operations, giving exactly $k!(n-k)!$
chains, including the endpoints by $0!=1$. $\square$

## The weight budget

**Theorem (Lubell–Yamamoto–Meshalkin).** Every antichain $\mathcal F\subseteq 2^{[n]}$ satisfies
$W(\mathcal F)\le 1$.

**Proof.** Count the pairs $(A,C)$ with $A\in\mathcal F$ and $C$ a maximal chain containing $A$.
For each $A$, the lemma gives $\lvert A\rvert !(n-\lvert A\rvert)!$ choices of $C$. For each $C$,
any two distinct members are comparable, so at most one can lie in the antichain. Hence
$$
\sum_{A\in\mathcal F}\lvert A\rvert !(n-\lvert A\rvert)!\ \le n!.
$$
For a fixed $k$, every chain meets exactly one $k$-set. Counting all orders by that $k$-set gives
$b_k k!(n-k)!=n!$. Division of the incidence bound by $n!$ now yields $W(\mathcal F)\le 1$.
$\square$

Equivalently, $W(\mathcal F)$ is the mean number of hits on a uniformly random maximal chain. For
the four-element example, there are $4!=24$ chains. The singleton lies on $1!3!=6$ chains, and each
of the three pairs lies on $2!2!=4$. The hit chains are all distinct, and the total is
$(6+3\cdot4)/24=3/4$. The six-pair family hits every chain once. [Lubell’s permutation-count precedent](https://doi.org/10.1016/S0021-9800%2866%2980035-2)

**Why incomparability matters.** With $n=4$, the family consisting of $\varnothing$ and $\{1\}$
has weight $1+1/4=5/4$. The six chains through $\{1\}$ count twice. In the full power set every
layer contributes one, so its weight is $n+1$.

## Sperner’s size bound and equality

**Corollary (Sperner).** Every antichain $\mathcal F$ satisfies
$$
\lvert\mathcal F\rvert\le\binom{n}{\lfloor n/2\rfloor}.
$$

**Proof.** For $0\le k<n$, the factorial identity from the chain count gives
$$
\frac{b_{k+1}}{b_k}
=\frac{k!(n-k)!}{(k+1)!(n-k-1)!}
=\frac{n-k}{k+1}.
$$
The ratio is greater than, equal to or less than $1$ according as $2k+1$ is less than, equal to
or greater than $n$. Thus for $n=2m>0$ the coefficients strictly increase up to $m$ and strictly
decrease afterward. For $n=2m+1>1$ they strictly increase up to $m$, tie at $m,m+1$, and strictly
decrease afterward. When $n=0$, there is just the empty set, with $b_0=1$. When $n=1$, the two
subsets form a chain and $b_0=b_1=1$. In both cases the maximum antichain has size one.

Set $M=b_{\lfloor n/2\rfloor}$. Each summand in $W(\mathcal F)$ is at least $1/M$, so
$\lvert\mathcal F\rvert/M\le W(\mathcal F)\le 1$. For equality in size every member must have a
size with $b_k=M$. When $n$ is even, that forces all members into the sole middle layer. Having
$M$ members forces the whole layer, including $\{\varnothing\}$ when $n=0$. When $n$ is odd, each
of the two full middle layers is an antichain of size $M$, including the two one-member layers
when $n=1$. $\square$

## Families with bounded chain length

**Theorem (generalized LYM and the Erdős size bound).** Let $1\le r\le n+1$ and suppose
$\mathcal G\subseteq 2^{[n]}$ contains no strict inclusion chain of $r+1$ members. Then
$W(\mathcal G)\le r$, and $\lvert\mathcal G\rvert$ is at most the sum of the $r$ largest
coefficients among $b_0,\ldots,b_n$, counting tied coefficients at distinct indices separately.
Both bounds are attained by the union of $r$ layers of those sizes.

**Proof.** For $A\in\mathcal G$, let $h(A)$ be the greatest length of a chain in $\mathcal G$
ending at $A$. The singleton chain is available, the family is finite, and the hypothesis gives
$1\le h(A)\le r$. If $A\subsetneq B$ are both in $\mathcal G$, append $B$ to a longest chain
ending at $A$ to get $h(B)\ge h(A)+1$. Consequently each class of constant $h$ is an antichain.
The $r$ classes, allowing empty classes, partition $\mathcal G$. Adding their LYM bounds gives
$W(\mathcal G)\le r$.

To convert weight to size, put $x_k=\lvert\mathcal G\cap L_k\rvert/b_k$. Then $0\le x_k\le 1$ and
$\sum_k x_k\le r$. Let $I$ be a set of $r$ indices with the largest $b_k$, and let
$t=\min_{i\in I} b_i$. Since $b_k\le t$ outside $I$, and $b_i\ge t$ for $i\in I$,
$$
\sum_{k\notin I}b_k x_k
\le t\sum_{k\notin I}x_k
\le t\sum_{i\in I}(1-x_i)
\le \sum_{i\in I} b_i(1-x_i).
$$
Adding $\sum_{i\in I}b_i x_i$ gives the claimed size bound. In the union of all $L_i$ for $i\in I$,
every strict inclusion increases size, so a chain has at most $r$ members. The union takes full
weight one from each selected layer and has size exactly $\sum_{i\in I}b_i$. This also covers
$r=n+1$, when the union is the full power set. $\square$

**Hand calculation for $n=5$, $r=2$.** The layer sizes are $1,5,10,10,5,1$. Take the two
singletons $\{1\},\{2\}$ and the three pairs in $\{1,2,3\}$, namely $\{1,2\},\{1,3\},\{2,3\}$.
The singletons have longest-chain rank one and each pair contains a selected singleton, so the
pairs have rank two. The two ranks spend $2/5$ and $3/10$, respectively, for a total of $7/10$.
For the sharp family, take all ten pairs and all ten triples. It has $20$ members and weight
$10/10+10/10=2$. Among the $5!=120$ maximal chains, each pair or triple lies on $12$ chains,
and each chain meets the family twice, giving $20\cdot12=2\cdot120$ incidences.

## Notes on the formal proof and the host chapter

**[Lean, read]** In the fixed Mathlib pin, the local inequality counts inclusions between
a family of $j$-sets and its lower shadow, the family of $(j-1)$-sets obtained by deleting one
element. Each $j$-set contributes $j$ deletions and each shadow member can be extended in at most
$n-j+1$ ways. The adjacent binomial identity converts this into the comparison of layer
fractions. For an antichain, the $k$-sets lying below some member of the family split into its
own $k$-slice and the lower shadow of the $(k+1)$-sets lying below the family. These parts are
disjoint because membership in both would give a proper inclusion between two antichain members.
The induction bounds the sum of fractions from the top down to size $k$ by the fraction of
that layer lying below the family. At size zero that fraction is at most one. The proof then
regroups by set size to give the inverse-binomial form. The Sperner declaration consumes that
form by bounding each summand below by the inverse of the middle coefficient. [Pinned LYM proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SetFamily/LYM.lean#L64-L245) · [Declaration map](../sources/SOURCES.md#ch17-lym-sources)

**[Expository]** In the Boolean lattice a full layer spends one unit of weight, and the largest
layer gives the most sets for that unit. In Behrend’s construction the integer box is partitioned
by squared norm, and averaging gives a sphere layer with many points. Strict convexity then
excludes collinear triples of distinct points on that sphere. The analogy is the choice of a
large layer. The host obtains its bounded-ratio relation exclusion and orbit-window bound
from its sphere argument and carry-free encoding. [Chapter 17, sphere construction](17-behrends-sphere-lemma-and-host-geometry.md#173-definitions)
