# 17 companion. The Erdős–Rado sunflower lemma

**[Expository]** A large family of small sets contains repeats in its pattern of intersections. The sunflower lemma tells us when that pattern can be made exact: among the selected sets, every pair shares precisely the same elements. The size threshold depends only on the size of a member and the number of sets we want to select. The proof turns a maximal disjoint subfamily into a small set that meets every member, then uses that small set to find a point to remove. This is a further finite-family question alongside the Chapter 17 companions on chains, intersection conditions, set pairs and shadows. [LYM and Sperner](17-lym-and-sperner.md) · [Erdős–Ko–Rado](17-erdos-ko-rado.md) · [Bollobás](17-bollobas-set-pairs.md) · [Kruskal–Katona](17-kruskal-katona.md)

## Three edges at a time

Consider three families of two-element sets.

- The three edges $\{1,2\},\{3,4\},\{5,6\}$ have empty intersection in every pair. Their common core is empty.
- The three edges $\{1,2\},\{1,3\},\{1,4\}$ have intersection $\{1\}$ in every pair. Removing $1$ leaves the disjoint sets $\{2\},\{3\},\{4\}$.
- The triangle $\{1,2\},\{1,3\},\{2,3\}$ is pairwise intersecting, but its three pair intersections are $\{1\}$, $\{2\}$ and $\{3\}$. Its only three-member subfamily therefore fails the sunflower condition.

## Definition

A family $\mathcal F$ is a finite set of finite sets. Its members are distinct, and it is **$k$-uniform** if each member has exactly $k$ elements. Fix an integer $r\ge 2$. An **$r$-petal sunflower**, or **$\Delta$-system** of size $r$, consists of distinct members $A_1,\ldots,A_r$ of $\mathcal F$ and a core $C$ with
$$
A_i\cap A_j=C\qquad (1\le i<j\le r).
$$
Since $r\ge 2$, every $A_i$ belongs to a pair and hence contains $C$. The equality also forces $C=\bigcap_{i=1}^r A_i$. Equivalently, each $A_i$ is the union of $C$ and its residual petal $A_i\setminus C$, and these residual petals are pairwise disjoint. In one direction, any point common to two residual petals would be a point of the corresponding pair intersection outside $C$. In the other direction, residual disjointness rules out every such point, and all pairs contain $C$. The core may be empty, in which case the selected sets themselves are pairwise disjoint. In a non-uniform family a residual petal may be empty if its member equals the core.

## The sunflower lemma

**Theorem (Erdős–Rado, classical uniform bound).** Let $k\ge 0$ and $r\ge 2$ be integers. A finite $k$-uniform family $\mathcal F$ with
$$
|\mathcal F|>k!(r-1)^k
$$
contains an $r$-petal sunflower. The proof below uses a simplified recurrence from the distinct-set part of Erdős and Rado’s Theorem III. [1960 journal version, pp. 85–86 and 90](https://users.renyi.hu/~p_erdos/1960-04.pdf#page=6)

**Proof.** Fix $r$ and induct on $k$. When $k=0$, the only possible member is $\varnothing$. Thus $|\mathcal F|\le 1=0!(r-1)^0$, so the strict hypothesis never holds. When $k=1$, distinct singletons are pairwise disjoint. The hypothesis is $|\mathcal F|>r-1$, so integrality gives at least $r$ distinct singletons, an empty-core sunflower.

Suppose $k\ge 2$ and the theorem holds at $k-1$. Let $\mathcal M\subseteq\mathcal F$ be inclusion-maximal among pairwise disjoint subfamilies. One exists because we can start with the empty family and add a disjoint member whenever possible. Each addition increases the size by one, and at most $|\mathcal F|$ additions are possible. If $|\mathcal M|\ge r$, choose any $r$ of its members and take the empty core.

In the remaining case put $m=|\mathcal M|\le r-1$ and $T=\bigcup_{M\in\mathcal M}M$. Every member of $\mathcal M$ meets $T$, since it is nonempty and contained in $T$. Every other member of $\mathcal F$ meets $T$ by maximality: a set disjoint from $T$ could be added. Thus $T$ is a **transversal**, a set meeting every member of $\mathcal F$. The hypothesis makes $\mathcal F$ nonempty, so $T$ is nonempty as well. Pairwise disjointness and uniformity give
$$
1\le |T|=km\le k(r-1).
$$

For $x\in T$ write $d(x)=|\{A\in\mathcal F:x\in A\}|$. Count the pairs $(x,A)$ with $A\in\mathcal F$ and $x\in A\cap T$ in two orders. For fixed $x$ there are $d(x)$ pairs, and for fixed $A$ there are $|A\cap T|\ge 1$. Put $b=(k-1)!(r-1)^{k-1}$. Then
$$
\sum_{x\in T}d(x)
=\sum_{A\in\mathcal F}|A\cap T|
\ge |\mathcal F|
> k!(r-1)^k
= k(r-1)b
\ge |T|b .
$$
The middle inequality is strict by hypothesis. If every $d(x)$ were at most $b$, the sum on the left would be at most $|T|b$. Consequently some $x\in T$ has $d(x)>b$.

Use only the sets containing this $x$ and form
$$
\mathcal G=\{A\setminus\{x\}: A\in\mathcal F,\ x\in A\}.
$$
Each image has size $k-1$. If two images are equal, adjoining $x$ to each recovers equal original sets. The deletion is therefore injective on the selected subfamily, and $|\mathcal G|=d(x)>b$. The strict induction hypothesis applies and yields distinct $B_1,\ldots,B_r\in\mathcal G$ with core $D$. Since $x$ is absent from every $B_i$, it is absent from $D$. Put $A_i=B_i\cup\{x\}$. Every $A_i$ lies in the original family by the definition of $\mathcal G$, and equality of two $A_i$ would imply equality of their deletions. For $i\ne j$,
$$
A_i\cap A_j=(B_i\cap B_j)\cup\{x\}=D\cup\{x\}.
$$
The residual petals are unchanged by this lift, since $A_i\setminus(D\cup\{x\})=B_i\setminus D$. If the recursive core is empty, the lifted core is exactly $\{x\}$. This completes the induction. $\square$

## A run of the proof at $k=2$, $r=3$

Use two distinct points $a,b$ and four further points $1,2,3,4$. Take all four edges $\{a,i\}$, all four $\{b,i\}$, and $\{a,b\}$. There are $9>2!\cdot 2^2=8$ members.

1. Start with $\{a,1\}$ and $\{b,2\}$. They are disjoint and every edge contains $a$ or $b$, so the subfamily is maximal. Its union is $T=\{a,b,1,2\}$.
2. The degrees on $T$ are $5,5,2,2$. The incidence sum is $14$, which is at least $9$ and strictly larger than $|T|\cdot 2=8$. The recursion threshold is $1!\cdot 2=2$. Choose $x=a$ with degree $5>2$.
3. Delete $a$ from its five edges. The image is $\{\{1\},\{2\},\{3\},\{4\},\{b\}\}$. The singleton case gives, for instance, $\{1\},\{2\},\{3\}$ with empty core.
4. Restore $a$. The three original edges $\{a,1\},\{a,2\},\{a,3\}$ have pairwise intersection $\{a\}$. The two sets used to start the proof served to locate the transversal. The lift determines the actual three output members.

**Counting repeated entries.** Take nine copies of the entry $\{1,2\}$. Counting entries gives $9>8$, but the underlying family has just one member and cannot supply three distinct sets. Equivalently, the deletion of $1$ sends all nine entries to the single distinct set $\{2\}$. This is a counterexample if the input count includes repetitions while the output still requires distinct members. With Erdős and Rado’s original indexed convention, three copies at distinct indices already form a $\Delta$-system with core $\{1,2\}$. That convention poses a different counting problem. [Original definitions, p. 85](https://users.renyi.hu/~p_erdos/1960-04.pdf#page=1)

## A layer bound for non-uniform families

**Corollary.** Let $\mathcal F$ be a finite family of distinct sets of size at most $k$. If it contains no $r$-petal sunflower, then
$$
|\mathcal F|\le \sum_{j=0}^k j!(r-1)^j.
$$

**Proof.** For each integer $0\le j\le k$ put $\mathcal F_j=\{A\in\mathcal F:|A|=j\}$. An $r$-petal sunflower in a layer would also be one in $\mathcal F$. By the uniform theorem, the absence of a sunflower gives $|\mathcal F_j|\le j!(r-1)^j$ for each $j$. The layer $j=0$ contributes at most $1$, from the single possible empty set. Each member belongs to exactly one layer, so summing proves the bound. $\square$

The sum is a weak layer-by-layer bound. It ignores obstructions that involve sets from several layers. For example, for $r=2$ any two distinct sets form a sunflower with their intersection as core, so a sunflower-free family has size at most one across all layers. For historical context, Alweiss, Lovett, Wu and Zhang give a substantially smaller large-width sufficient threshold for fixed $r\ge 3$ in Theorem 1.4 of their 2021 journal article, of the form $(Cr^3\log k\log\log k)^k$. The theorem and its later refinements are outside this proof. [Annals of Mathematics 194 (2021), p. 796](https://bimsa.net/doc/publication/2554.pdf#page=2)

## What the forbidden patterns test

**Bollobás.** A set pair $(A_i,B_i)$ has $A_i\cap B_i=\varnothing$. For two distinct indices the two cross intersections $A_i\cap B_j$ and $A_j\cap B_i$ must both be nonempty. A missing cross intersection violates the set-pair condition. A sunflower test instead uses just one family and checks whether all pair intersections in a selected subfamily agree exactly, including when they are all empty. For instance the triangle can serve as the three first components in complement pairs on $\{1,2,3\}$, satisfying the two cross conditions, while its first components contain no three-petal sunflower. [Bollobás companion](17-bollobas-set-pairs.md)

**Behrend.** Three-term progression exclusion is about the equation $u+w=2v$ for distinct integers in one set. The set $\{1,2,3\}$ contains such a progression, while its family of three singletons is an empty-core sunflower. The set $\{1,2,4\}$ has no such progression, and its family of singletons is also an empty-core sunflower. In the pinned host proof the actual witness is a large squared-radius fiber of an integer box, encoded into the integers using a carry-free map. A sphere relation argument supplies the stronger bounded-coefficient exclusion `NoRel`. The sunflower lemma is background to finite-family methods. The archive host call uses the sphere size bound and the sphere relation argument. [Chapter 17](17-behrends-sphere-lemma-and-host-geometry.md#p13-sunflower-companion) · [Source map](../sources/SOURCES.md#ch17-sunflower-sources)

**Reading boundary.** The fixed Mathlib pin and the A2 source tree yielded no matching sunflower or finite delta-system declaration in the scoped search. The proof above is classical exposition. The sources distinguish the finite-set bodies read at the pin, their actual consumers, and the analogies to the disjoint subfamily and incidence steps. [Declaration map](../sources/SOURCES.md#ch17-sunflower-sources)
