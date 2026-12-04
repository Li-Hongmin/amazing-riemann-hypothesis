# The Kruskal–Katona shadow theorem

## Motivation

A family of triples covers a pair if some triple contains it. How few pairs can seven triples cover? Counting the three deletions from each triple gives $21$ incidences. On five labels, a pair belongs to at most three triples, so this count gives the lower bound $7$. The sharp answer is $9$. To get it, we need to account for which triples can share their pairs.

The same incidence count in general is the local LYM estimate
$$
k|\mathcal F|\le (n-k+1)|\partial\mathcal F|
$$
for a family of $k$-sets on $n$ labels. The global LYM inequality gives a weight budget for antichains and yields Sperner’s theorem. Here we fix a single layer and determine exactly how much of the next lower layer it must cover. [LYM and Sperner](17-lym-and-sperner.md)

## First examples

Write $123$ for $\{1,2,3\}$ and $12$ for $\{1,2\}$. The ten triples on $[5]=\{1,2,3,4,5\}$ cover all ten pairs on those labels. Each pair extends to a triple by choosing any of the other three labels. The theorem will show that ten triples on any ground set cover at least ten pairs.

For seven triples, start with $123,124,134,234$ on $[4]$ and append $125,135,235$. The first four cover
$$
12,\ 13,\ 14,\ 23,\ 24,\ 34.
$$
The last three add precisely $15,25,35$. Their pairs $12,13,23$ were already covered. The number of triples is $\binom{4}{3}+\binom{3}{2}=7$, and the number of pairs is $\binom{4}{2}+\binom{3}{1}=9$.

Replace $235$ by $236$. All nine old pairs still occur. In particular, $23$ occurs in $123$, $25$ in $125$, and $35$ in $135$. The new triple adds $26,36$, giving eleven pairs. Replacing $6$ by $5$ in that triple restores the seven-triple family with nine pairs.

## Shadows and colex order

Let $[n]=\{1,\ldots,n\}$ and let $\binom{[n]}{k}$ be the family of its $k$-subsets. A family $\mathcal F\subseteq\binom{[n]}{k}$ is **$k$-uniform**. Its **lower shadow** is
$$
\partial\mathcal F=\{A\setminus\{x\}: A\in\mathcal F,\ x\in A\}.
$$
Write $\partial^0\mathcal F=\mathcal F$ and $\partial^{d+1}\mathcal F=\partial(\partial^d\mathcal F)$. For $0\le d\le k$, $\partial^d\mathcal F$ consists of the $(k-d)$-subsets of members of $\mathcal F$. This follows by deleting the $d$ missing elements one at a time.

For distinct sets $A,B$, write $A<_{\mathrm{colex}} B$ if the largest element of their symmetric difference belongs to $B$. Equivalently, list each $k$-set from its greatest to its least label and compare the resulting lists lexicographically. To see directly that the relation is a strict total order, assign
$$
w(A)=\sum_{a\in A}2^{a-1}.
$$
If $b$ is the largest differing label, its weight $2^{b-1}$ exceeds the sum $2^{b-1}-1$ of all smaller weights. Thus the comparison of $w(A)$ and $w(B)$ is decided by the set containing $b$.

A **colex initial segment** in a layer contains every set of that layer earlier than one of its members. Write $I_k(m)$ for the first $m$ members in colex on the positive integers. It is well defined because all sets with maximum at most $b$ form the first $\binom{b}{k}$ positions, and each block of fixed maximum is finite. In the zero layer put $I_0(0)=\varnothing$ and $I_0(1)=\{\varnothing\}$. If $m\le\binom{n}{k}$, then $I_k(m)\subseteq\binom{[n]}{k}$. The only segment of length zero is the empty family.

The beginning of triple colex is
$$
123,\ 124,\ 134,\ 234,\ 125,\ 135,\ 235,\ 145,\ 245,\ 345.
$$
Ordinary lex order reads increasing lists from their least label. Its first four triples on $[5]$ are $123,124,125,134$, with eight pairs $12,13,14,15,23,24,25,34$. The first four triples in colex cover the six pairs on $[4]$. Ordinary lex can therefore give a strictly larger lower shadow.

## The theorem

**Kruskal–Katona [Expository].** Let $1\le k\le n$ and let $\mathcal F\subseteq\binom{[n]}{k}$ have size $m>0$. There is a unique expansion
$$
m=\sum_{i=t}^{k}\binom{a_i}{i},
\qquad a_k>a_{k-1}>\cdots>a_t\ge t\ge 1.
$$
Choose each $a_i$ greedily, taking the largest top index whose binomial coefficient fits the remainder at that step. Then
$$
|\partial\mathcal F|\ \ge\ \sum_{i=t}^{k}\binom{a_i}{i-1}.
$$
The minimum is attained by $I_k(m)$. More generally, for $0\le d\le k$,
$$
|\partial^d\mathcal F|\ \ge\ |\partial^d I_k(m)|
=\sum_{i=t}^{k}\binom{a_i}{i-d},
$$
with $\binom{a}{b}=0$ for $b<0$ or $b>a$.

## Compression preserves the size of a family

Fix disjoint nonempty sets $U,V\subseteq[n]$ of equal size. A set $A$ is eligible for the replacement $V\to U$ if $V\subseteq A$ and $A\cap U=\varnothing$. Write $c(A)=(A\setminus V)\cup U$ when eligible, and $c(A)=A$ otherwise. The **$UV$-compression** $C_{U,V}(\mathcal F)$ replaces an eligible $A\in\mathcal F$ by $c(A)$ only when $c(A)\notin\mathcal F$. The membership test uses the original family throughout the step. For $U=V=\varnothing$ use the identity compression.

The replacements preserve the size of each member. Different moved members have different targets because the reverse exchange $U\to V$ recovers the original member. Targets are outside the original family, so the number of members is preserved. A family is fixed by the compression exactly when every eligible member already has its target in the family. Two further consequences of the definition will be used below. If $A$ is a new member, it contains $U$, avoids $V$, and its reverse exchange is in the old family. If an eligible member survives in the compressed family, its target is in the old family, because new members avoid the nonempty set $V$. [Pinned compression definitions and counting bodies](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SetFamily/Compression/UV.lean#L79-L280)

## When compression does not increase the shadow

**Lemma.** Suppose that for each $x\in U$ one can choose $y\in V$ such that $\mathcal F$ is fixed by $C_{U\setminus\{x\},\,V\setminus\{y\}}$. Then $|\partial C_{U,V}(\mathcal F)|\le|\partial\mathcal F|$.

**Proof.** Put $\mathcal F'=C_{U,V}(\mathcal F)$. We match each new shadow member $S\in\partial\mathcal F'\setminus\partial\mathcal F$ to a distinct member of $\partial\mathcal F\setminus\partial\mathcal F'$. For any $x\notin S$ with $S\cup\{x\}\in\mathcal F'$, the superset $S\cup\{x\}$ is new to $\mathcal F'$, since $S\notin\partial\mathcal F$. It therefore contains $U$, avoids $V$, and comes from
$$
A=((S\cup\{x\})\setminus U)\cup V\in\mathcal F.
$$

If $x\in U$, use the assumed smaller compression for $x$ and its chosen $y$. The set $A$ contains $V\setminus\{y\}$ and avoids $U\setminus\{x\}$. Its smaller replacement is $S\cup\{y\}$, which must belong to $\mathcal F$. Since $y\notin S$, this puts $S$ in the old shadow, a contradiction. When $|U|=1$ the smaller exchange is the identity, and $A$ is already $S\cup\{y\}$.

Thus $x\notin U$, so $U\subseteq S$. The reverse exchange of $S$ is $T=(S\setminus U)\cup V$. We have $A=T\cup\{x\}$ with $x\notin T$, hence $T\in\partial\mathcal F$. If $T$ were also in $\partial\mathcal F'$, choose $z\notin T$ with $T\cup\{z\}\in\mathcal F'$. This superset contains $V$, so it belongs to the original family. There are two cases.

- If $z\in U$, use the smaller compression for $z$ and its chosen $y\in V$. The set $T\cup\{z\}$ contains $V\setminus\{y\}$ and avoids $U\setminus\{z\}$. Its smaller replacement is $S\cup\{y\}\in\mathcal F$. This again puts $S$ in the old shadow.
- If $z\notin U$, it is outside $S\cup V$ because $z\notin T$. The superset $T\cup\{z\}$ is eligible for the full exchange and survived in $\mathcal F'$. Its target $S\cup\{z\}$ therefore belongs to $\mathcal F$, with the same contradiction.

Consequently $T$ is a lost shadow member. The map $S\mapsto T$ is injective, with inverse $T\mapsto(T\setminus V)\cup U$. The shared shadow members contribute equally to the two cardinalities, which proves the lemma. $\square$ [Pinned shadow inclusion and cardinality bodies](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SetFamily/Compression/UV.lean#L282-L399)

The smaller-compression condition matters. With $U=\{1,2\}$, $V=\{3,4\}$ and $\mathcal F=\{345,356\}$, the exchange moves $345$ to $125$ and keeps $356$. The two original triples share the pair $35$, so their shadow has five pairs. The two resulting triples share no pair, so their shadow has six.

## Choosing the exchanges and recognizing the terminal family

Call an exchange **downward** if $\max U<\max V$. If any downward compression changes the current family, choose one with the smallest possible order $q=|U|=|V|$. Every downward compression of smaller order fixes the current family. For each $x\in U$, choose $y=\min V$. If $q>1$, then $V\setminus\{y\}$ retains $\max V$, and $U\setminus\{x\}$ has maximum at most $\max U$. The smaller exchange is therefore downward. If $q=1$, both smaller sets are empty and their compression is the identity. The lemma applies in both cases. [Pinned choice and exceptional first-order case](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SetFamily/KruskalKatona.lean#L129-L170)

Each moved set loses $\max V$ and gains only labels below it, so its colex position and its weight $w$ strictly decrease. The surviving sets keep their weights. Because the targets are distinct, the nonnegative integer
$$
\Phi(\mathcal F)=\sum_{A\in\mathcal F}w(A)
$$
strictly decreases at each step. There can be only finitely many steps. At termination the family $\mathcal B$ is fixed by every downward compression and has the original size. [Pinned decreasing measure and recursion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SetFamily/KruskalKatona.lean#L197-L257)

If an absent $k$-set $B$ precedes a present $k$-set $A$ in colex, use $U=B\setminus A$ and $V=A\setminus B$. They are nonempty and disjoint, and have equal size because $A$ and $B$ are in the same layer. The largest difference lies in $V$, so this is a downward exchange that sends $A$ to the missing $B$. That contradicts termination. In the disjoint case this exchange has order $k$ and replaces the entire member. It is included in the algorithm. The case $A=B$ cannot be an inversion. Thus $\mathcal B$ is downward closed in the layer, so $\mathcal B=I_k(m)$. Since no step increased the shadow, we have proved the one-step colex comparison. [Pinned terminal structure and comparison](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SetFamily/KruskalKatona.lean#L172-L195) · [One-step comparison](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SetFamily/KruskalKatona.lean#L270-L283)

A **shifted** family is fixed by the downward exchanges of order one. The lex example $123,124,125,134$ is shifted, because replacing one label by a smaller absent label moves a triple earlier in ordinary lex. The family still omits $234$, which precedes $125$ in colex. An exchange of order two, replacing $\{1,5\}$ by $\{3,4\}$, fills this gap. The terminal structure uses exchanges of all orders.

## Greedy expansion and the count of an initial segment

At a step in layer $i$ with positive remainder $s$, choose the greatest $a\ge i$ with $\binom{a}{i}\le s$. Such an $a$ exists because $\binom{i}{i}=1$ and the binomial coefficients grow without bound as $a$ increases. By Pascal’s identity the new remainder obeys
$$
0\le s-\binom{a}{i} < \binom{a+1}{i}-\binom{a}{i}=\binom{a}{i-1}.
$$
If that remainder is positive, the next top index is strictly less than $a$. At $i=1$ the remainder is zero after the choice. This proves existence and the strict index conditions.

For uniqueness, suppose a valid expansion in layer $i$ starts at $a$ and $i>1$. At each smaller index $j$ the top index is at most $a-i+j$. The entire tail is at most
$$
\sum_{j=1}^{i-1}\binom{a-i+j}{j}=\binom{a}{i-1}-1.
$$
The identity follows by summing Pascal’s rule for $\binom{a-i+j+1}{j}$ and cancelling successive terms, then subtracting the $j=0$ term of size one. Hence the proposed expansion lies between $\binom{a}{i}$ inclusive and $\binom{a+1}{i}$ exclusive. Its first term is forced, and the same argument forces each subsequent term until the remainder vanishes. At $i=1$ the sole top index is the remainder itself.

Put $a=a_k$ and $r=m-\binom{a}{k}$. All $k$-sets in $[a]$ come first. The next block has maximum $a+1$, and deleting that common maximum identifies the block, in order, with the $(k-1)$-sets of $[a]$. Since $r<\binom{a}{k-1}$, we obtain the following disjoint union. The second term is empty for $r=0$.
$$
I_k(m)=\binom{[a]}{k}\ \cup\
\{B\cup\{a+1\}:B\in I_{k-1}(r)\}.
$$
When $k=1$, $r=0$ and only the first term is needed.

For $k\ge2$ and $0\le d<k$, the $(k-d)$-subsets of the first block fill $\binom{[a]}{k-d}$ because $a\ge k$. Every shadow member from the second block that omits $a+1$ is already counted there. A shadow member retaining $a+1$ comes from deleting $d$ elements of its $(k-1)$-set. Thus
$$
\partial^d I_k(m)=\binom{[a]}{k-d}\ \cup\
\{D\cup\{a+1\}:D\in\partial^d I_{k-1}(r)\}.
$$
The two parts are disjoint. Induction on $k$ proves that this is an initial segment in the $(k-d)$-layer, since the second part is itself a prefix of the next maximum block. The count is $\binom{a_k}{k-d}$ plus the count for the tail. Iterating the recurrence gives $\sum_{i=t}^k\binom{a_i}{i-d}$. At $d=k$ only the empty set survives for a nonempty family, matching the single nonzero term $\binom{a_k}{0}=1$. The induction starts at $k=1$, where the first shadow and the count are immediate, and an empty prefix has empty shadows at every step.

To transfer the count to $\mathcal F$, apply the one-step comparison to its successive shadows. If at some step $\partial^j\mathcal F$ has at least as many members as $\partial^j I_k(m)$, take a subfamily of the former with exactly the size of the latter. The one-step theorem bounds the shadow of this subfamily below by the shadow of the colex prefix $\partial^j I_k(m)$. That lower bound also applies to $\partial^{j+1}\mathcal F$, since taking shadows preserves inclusion. The starting sizes agree at $j=0$, giving the inequality for every $d$, including $d=1$. $\square$

## Boundaries and further checks

- **$k=1$.** For $m>0$ the expansion is $\binom{m}{1}$. Deleting the unique element of any singleton gives the empty set, so the lower shadow is $\{\varnothing\}$ and has size $\binom{m}{0}=1$.
- **Empty family.** Use an empty sum for $m=0$. Every iterated shadow is empty, including at depth $k$. In particular $\partial(\varnothing)=\varnothing$ as a family, whereas $\{\varnothing\}$ is a one-member family.
- **Single binomial coefficient.** If $m=\binom{a}{k}$ with $a\ge k$, the segment is the full $k$-layer on $[a]$. Its $d$-fold shadow is the full $(k-d)$-layer on $[a]$, of size $\binom{a}{k-d}$. For $a=k$ the initial segment is a single set and its subsets give all of these counts.

For $k=3$ and $m=10=\binom{5}{3}$, the successive lower layers of the initial segment have sizes $10,5,1$. For $m=7=\binom{4}{3}+\binom{3}{2}$, they have sizes $6+3=9$, $4+1=5$ and $1+0=1$. The five singletons in the second example are the four on $[4]$ and the singleton $\{5\}$.

## Notes on the formal proof and Chapter 17

**[Lean, read]** At the archive pin, Mathlib proves the colex comparison for a reference prefix of size at most that of the input. It proves the iterated comparison using the fact that the shadow of a nonempty prefix ending at $A$ ends at $A\setminus\{\min A\}$. The fixed-pin comparison and the prefix recursion above give two ways of tracking the iterated colex family. The greedy expansion and general integer sum here have their own classical proof. [Pinned shadow closure](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SetFamily/KruskalKatona.lean#L53-L118) · [Pinned iterated comparison](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SetFamily/KruskalKatona.lean#L270-L293) · [Declaration and literature map](../sources/SOURCES.md#ch17-kruskal-katona-sources)

The pinned upper-bound proof for Erdős–Ko–Rado uses the integer full-layer comparison on the family of complements. Its iterated shadow is disjoint from the original intersecting family. The Erdős–Ko–Rado companion proves that bound by labelled circular orders. The host material in Chapter 17 gives the separate sphere construction used for bounded integer relations. [Pinned EKR consumer](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SetFamily/KruskalKatona.lean#L359-L389) · [Erdős–Ko–Rado companion](17-erdos-ko-rado.md#notes-on-sources-and-chapter-17) · [Chapter 17 finite-set background](17-behrends-sphere-lemma-and-host-geometry.md#p13-shadow-companion)
