# Finite posets, matchings, and Dilworth’s theorem

## Motivation

Suppose we need to arrange a finite collection into as few lists as possible, with every list increasing in a given partial order. Each strict comparison lets us join the end of one list to the start of another, provided the joins use each element at most once as a predecessor and at most once as a successor. How many joins can we make at once? Conversely, a set of mutually incomparable elements forces its members into separate lists. Dilworth’s theorem says that this obstruction measures the entire cost of the partition.

The two features that make local comparisons support a global chain partition are **transitivity**, which makes each directed path a chain, and **strictness**, which rules out cycles. The matching proof keeps the incoming and outgoing roles of an element separate. A vertex cover then gives an explicit obstruction on the original elements.

## A first example

Take a diamond with bottom $a$, middle elements $b,c$, and top $d$. The lists $a<b<d$ and $c$ cover all four elements. Since $b$ and $c$ are incomparable, a single list cannot suffice. The joins $a<b$ and $b<d$ both involve $b$. They can coexist because the first uses $b$ as a successor and the second uses it as a predecessor.

## Definitions and the lower bound

A **partial order** is a reflexive, antisymmetric, transitive relation $\le$. Its strict order $x<y$ means $x\le y$ and $x\ne y$. A **chain** is a subset whose distinct elements are pairwise comparable. An **antichain** is a subset whose distinct elements are pairwise incomparable. A **chain partition** consists of pairwise disjoint nonempty chains with union $P$. Write $w(P)$ for the largest size of an antichain, and $c(P)$ for the smallest number of parts in a chain partition. The empty antichain and empty partition give $w(\varnothing)=c(\varnothing)=0$.

Every antichain meets each chain in at most one element. Sending an antichain element to its part in any chain partition is therefore injective. This proves $w(P)\le c(P)$. The strict order and the chain–antichain intersection fact have pinned Mathlib counterparts. The finite extremal argument below is classical textbook mathematics [Expository]. [Pinned declarations and classical sources](../sources/SOURCES.md#ch17-dilworth-sources)

In a **bipartite graph** $G=(L\sqcup R,E)$, an edge joins one vertex of $L$ to one of $R$. A **matching** is a set of edges with pairwise disjoint endpoints. A vertex is **unmatched** when no matching edge meets it. A **vertex cover** is a set of vertices meeting every edge. Each edge in a matching requires its own cover vertex, so $|M|\le |C|$ for every matching $M$ and cover $C$.

## The two copies of the poset

**Lemma 1 [Expository].** Make a bipartite graph $G_P$ with left and right copies $P_L$ and $P_R$ of $P$. Put an edge $x_Ly_R$ in $G_P$ exactly when $x<y$. If $n=|P|$, a matching $M$ gives a chain partition with $n-|M|$ parts, and a chain partition with $k$ parts gives a matching of size $n-k$.

**Proof.** Put all original elements in a directed graph and draw $x\to y$ for each matched edge $x_Ly_R$. Each element has at most one outgoing arrow because its left copy is used at most once. It has at most one incoming arrow because its right copy is used at most once. A directed cycle would imply $x<x$ by transitivity. Following predecessors from any vertex must therefore terminate at a vertex with no predecessor. Starting there and following successors yields a directed path containing the original vertex. The uniqueness of predecessors and successors makes these paths disjoint, and a vertex with no incident arrow gives a singleton path. Transitivity orders every pair on a path. Exactly $|M|$ vertices have an incoming arrow, so there are $n-|M|$ starting vertices and hence as many chains.

Conversely, list each part in increasing order $x_1<\cdots<x_t$. Take the $t-1$ edges $(x_i)_L(x_{i+1})_R$ for $1\le i<t$. Each copy of an element is used at most once within its part, and different parts have disjoint labels. The resulting matching has size $\sum(t-1)=n-k$. This uses the graph of **all** strict comparisons, since consecutive elements of a partition chain can have other elements of $P$ strictly between them. For instance, with $a,b<m<c,d$ and no other comparisons except those forced by transitivity, the chains $a<m<c$ and $b<d$ need the edge $b_Ld_R$ even though $m$ lies between $b$ and $d$. $\square$

If $\nu(G_P)$ is the maximum cardinality of a matching, both directions give $c(P)=n-\nu(G_P)$.

## Kőnig’s matching–cover theorem

**Lemma 2 [Expository].** In a finite bipartite graph, a maximum-cardinality matching $M$ yields a minimum vertex cover of size $|M|$.

**Proof.** Orient edges outside $M$ from left to right and edges of $M$ from right to left. Start at every unmatched left vertex, and let $Z_L$ and $Z_R$ be the reachable vertices on the two sides. Include the starting vertices in $Z_L$.

Every vertex of $Z_R$ is matched. Otherwise a shortest directed path from an unmatched left vertex to an unmatched right vertex would have distinct vertices and alternate between edges outside and inside $M$. Its first and last edges lie outside $M$. Remove its matching edges and insert its other edges. Each internal vertex loses its one matched edge and gains one, and each endpoint gains one. The rest of the matching is untouched. The path contains one more inserted edge than removed edges, contradicting maximum cardinality.

For any matched edge $\ell r$, we have $\ell\in Z_L$ if and only if $r\in Z_R$. In one direction, reachability of $r$ propagates along the edge $r\to\ell$. In the other direction, a matched $\ell$ is never a starting vertex, and its only incoming directed edge is from its matched partner $r$. A path reaching $\ell$ must therefore pass through $r$.

Now set
$$C=(L\setminus Z_L)\cup Z_R.$$
For an edge $\ell r$, if $\ell\notin Z_L$, then $\ell\in C$. If $\ell\in Z_L$ and the edge is outside $M$, its orientation gives $r\in Z_R$. If $\ell\in Z_L$ and the edge is in $M$, the matched-edge equivalence also gives $r\in Z_R$. These cases cover every edge. Every vertex of $L\setminus Z_L$ is matched because all unmatched left vertices are starting vertices. Every vertex of $Z_R$ is matched by the path argument. Each matched edge has exactly one endpoint in $C$ by the equivalence. Thus $|C|=|M|$, which attains the matching lower bound for any cover. The argument includes graphs with no edges and either side empty. $\square$ [Goemans, §1.1, pp. 2–4](https://math.mit.edu/~goemans/18433S09/matching-notes.pdf)

## Dilworth’s theorem

**Theorem [Expository].** For every finite poset $P$, the minimum number of chains in a partition of $P$ equals the largest size of an antichain.

**Proof.** Take a maximum matching $M$ in $G_P$ and the vertex cover $C$ from Lemma 2. Define two subsets of the original ground set by
$$
S={x\in P:x_L\in C},\qquad T={x\in P:x_R\in C}.
$$
Put $A=P\setminus(S\cup T)$, the set of labels with neither copy in the cover. If $x,y\in A$ and $x<y$, the edge $x_Ly_R$ has neither endpoint in $C$. This contradicts the cover property. Exchanging $x$ and $y$ rules out the other direction, so $A$ is an antichain.

The cover counts vertices in the two copies separately. The deletion of labels counts each label once. In particular,
$$
|A|=n-|S\cup T|=n-(|S|+|T|)+|S\cap T|=n-|M|+|S\cap T|.
$$
Lemma 1 gives a chain partition with $n-|M|$ parts. Its intersection with $A$ has at most one member in each part, so $|A|\le n-|M|$. Consequently $S\cap T=\varnothing$, $|A|=n-|M|$, and each part contains exactly one element of $A$. The inequalities $|A|\le w(P)\le c(P)\le n-|M|$ are all equalities. If $P$ is empty the graph, matching, cover, partition and antichain are all empty. $\square$ [Dilworth, pp. 161–166](https://doi.org/10.2307/1969503) · [Fulkerson’s matching precedent, pp. 701–702](https://doi.org/10.1090/S0002-9939-1956-0078334-6)

## Three hand calculations

In the examples below a pair written $x_Ly_R$ is an edge of the bipartite graph. The left and right reachability sets refer to the displayed final matching.

### The diamond

The strict edges are $a_Lb_R,a_Lc_R,a_Ld_R,b_Ld_R,c_Ld_R$. Choose $M=\{a_Lb_R,b_Ld_R\}$. The unmatched left copies $c_L,d_L$ start the search. From $c_L$ it goes to $d_R$ and then back to $b_L$. No further vertices are reached. Thus $Z_L=\{b_L,c_L,d_L\}$, $Z_R=\{d_R\}$, and $C=\{a_L,d_R\}$. The vertex $a_L$ covers the first three listed edges, and $d_R$ covers the last two. This cover certifies that two matching edges are optimal. The partition is $a<b<d$ and $c$, and the surviving labels form the antichain $\{b,c\}$. Both sizes are $4-2=2$.

### Two disjoint chains

Take $a<b<c$ and $d<e$, with all cross-chain pairs incomparable. The strict edges are $a_Lb_R,a_Lc_R,b_Lc_R,d_Le_R$. Choose $M=\{a_Lb_R,b_Lc_R,d_Le_R\}$. The unmatched left copies $c_L,e_L$ have no outgoing edges. Thus $Z_L=\{c_L,e_L\}$, $Z_R=\varnothing$, and $C=\{a_L,b_L,d_L\}$. This covers all four edges by their left endpoints and certifies optimality of the three matching edges. The partition is the displayed pair of chains, and the surviving labels are $\{c,e\}$. Both sizes are $5-3=2$.

### An alternating path that improves a greedy matching

Take five elements $a,b,c,p,q$ with the strict comparisons $a<p,a<q,b<p,c<p$. There are no others. The matching $M_0=\{a_Lp_R\}$ is maximal by inclusion because every other edge touches one of its endpoints. Yet the directed path
$$b_L\longrightarrow p_R\longrightarrow a_L\longrightarrow q_R$$
starts and ends unmatched. Flipping the path gives $M=\{b_Lp_R,a_Lq_R\}$.

For this matching the unmatched left copies are $c_L,p_L,q_L$. The search follows $c_L\to p_R\to b_L$ and ends there, so $Z_L=\{b_L,c_L,p_L,q_L\}$ and $Z_R=\{p_R\}$. The cover is $C=\{a_L,p_R\}$. The first two strict edges meet $a_L$, and the last two meet $p_R$. The cover certifies that the new matching is maximum. Its chains are $a<q$, $b<p$, and $c$. The surviving antichain is $\{b,c,q\}$, with one member from each chain. Both sizes are $5-2=3$.

## Two consequences for finite orders

### Mirsky’s theorem from longest-chain ranks

**Theorem [Expository].** The minimum number of antichains in a partition of a finite poset is its height $h$, the size of a longest chain.

**Proof.** For each $x\in P$, let $\rho(x)$ be the maximum length of a chain ending at $x$, counting $x$ itself. If $x<y$, append $y$ to a longest chain ending at $x$. This gives $\rho(y)\ge\rho(x)+1$. Thus each nonempty layer $\{x:\rho(x)=j\}$ is an antichain. These layers partition $P$ into at most $h$ parts since $1\le\rho(x)\le h$. Conversely, a chain of length $h$ needs at least $h$ antichain parts, as each contains at most one of its members. The empty poset has height zero and the empty partition. In the diamond the layers are $\{a\},\{b,c\},\{d\}$. $\square$ [Mirsky, pp. 876–877](https://doi.org/10.1080/00029890.1971.11992886)

### Erdős–Szekeres for distinct real numbers

**Corollary [Expository].** If $r,s\ge 2$, every sequence of $(r-1)(s-1)+1$ distinct real numbers contains an increasing subsequence of length $r$ or a decreasing one of length $s$.

**Proof.** For a sequence $a_1,\dots,a_N$, order its indices by $i\le_P j$ if and only if $i\le j$ and $a_i\le a_j$. This is a partial order by the two coordinate orders. When listed in increasing index order, a chain is an increasing subsequence. In an antichain, if $i<j$ then $a_i>a_j$, since comparability in the forward direction would require $a_i\le a_j$. Conversely, every decreasing subsequence is an antichain. If there is no decreasing subsequence of length $s$, the width is at most $s-1$. Dilworth partitions the indices into at most $s-1$ increasing chains. If each has at most $r-1$ elements, their union has size at most $(r-1)(s-1)$. This contradicts the assumed length. $\square$

For sharpness, concatenate $r-1$ decreasing blocks of size $s-1$. In block $j$, list $j(s-1),j(s-1)-1,\dots,(j-1)(s-1)+1$. All values of an earlier block are smaller than all values of a later block. An increasing subsequence takes at most one value from each block. A decreasing subsequence stays in a single block. The length is $(r-1)(s-1)$ and both bounds are attained. For $r=4,s=3$ the example is $2,1,4,3,6,5$. The formula also gives threshold one if either requested length is one, with the empty sequence as the sharp example. [Erdős–Szekeres, §2, pp. 467–468](https://numdam.org/item/CM_1935__2__463_0/)

## Reading boundary in Chapter 17

[Lean, read] At the archive’s Mathlib pin, the chain–antichain intersection lemma uses pairwise comparability and its negation. The matching interface supplies the two endpoint uniqueness facts. Hall’s formalized theorem uses injective representatives for finite neighbor sets, and the cover interface gives the complement characterization and attainment of the cover number. Mathlib also has an infinitary monotone-subsequence theorem. The source map follows these declarations to their actual uses and records separate Atlas Lean proofs of the finite theorem statements [Community]. The finite Kőnig construction, the strict-order matching translation and the finite extremal consequences proved here have [Expository] status. [Declaration map](../sources/SOURCES.md#ch17-dilworth-sources)

These results concern pairwise comparability on a given finite set. Even the total order $1<2<3$ has width one while the integer representatives violate `NoRel` for $L\ge 2$: with $i=1$ and $j=2$, $2(2-1)=1(3-1)$. The host needs a large set of representatives with the specified range and bounded-ratio exclusion. Its archived thick-set construction supplies that witness, and the long-window consumer explicitly takes the resulting `second_set_no_relation` field. The companion supplies no `NoRel` witness and no new RH existence bridge. [Chapter 17, §17.1](17-behrends-sphere-lemma-and-host-geometry.md#171-motivation) · [Host supply and consumer](../sources/SOURCES.md#ch17-dilworth-sources)
