# The Hewitt–Savage zero–one law

**Chapter 12 · P14 probability companion · [Expository]**

## Motivation

Which information about an infinite record survives every finite rearrangement? Kolmogorov’s tail law answers the corresponding question when an event can be read after deleting any finite prefix. A rearrangement can preserve information that deletion erases. For example, rearranging finitely many tosses keeps the total number of heads, even on a record with only one head. To use independence here, we will approximate the event by a finite observation and move that observation to a disjoint block. [The tail-law example in the reverse-martingale companion](12-reverse-martingales-and-levy-downward.md#forgetting-successive-independent-signs) · [Chapter 12](12-galois-representations-and-local-langlands.md#124-lemmas-and-proofs)

## Example. Two copies of a finite observation

Use the fair Bernoulli path law $q$, with coordinate bits $X_i$. The prefix laws give each binary word of length $n$ mass $2^{-n}$. Each word has two extensions of half its mass, so the published finite-state extension gives the path law. Let $C$ be the event that the first two bits differ. It consists of the words $01$ and $10$ at that prefix, so $q(C)=1/2$. Swap coordinates $1,2$ with $3,4$ in order to obtain $C'$ from the second block. The length-four words in $C\cap C'$ are $0101,0110,1001,1010$, so $q(C\cap C')=4/16=q(C)q(C')$. The observed-set characterization of conditional expectation gives
$$
\mathbb E_q[\mathbf 1_{C'}\mid \sigma(X_1,X_2)]=1/2.
$$
Indeed each of the four atoms of $\sigma(X_1,X_2)$ has mass $1/4$ and meets $C'$ in mass $2/16$. For an invariant infinite event, the same rearrangement of any approximating observation gives a second approximation to the original event. [Finite-state Kolmogorov extension](12-finite-state-kolmogorov-extension.md#definitions-and-theorem) · [Conditional expectation](02-functional-equations-and-primitive-characters.md#l1-conditional-expectation)

## Definitions. The path law and its events

Fix a probability space $(\Omega,\mathcal F,P)$ and measurable, independent, identically distributed random elements $X_i\colon\Omega\to(S,\mathcal S)$, $i\ge1$. We allow any measurable value space $(S,\mathcal S)$. On $S^{\mathbb N}$ use the product $\sigma$-algebra $\mathcal G=\mathcal S^{\otimes\mathbb N}$, with $\mathbb N=\{1,2,\ldots\}$ here. Write $x_i$ for the path coordinates, $X(\omega)=(X_i(\omega))_{i\ge1}$ and $q=X_{\#}P$ for the joint law. Then
$$
\sigma(X_i:i\ge1)=\{X^{-1}(B):B\in\mathcal G\}.
$$
The right side is a $\sigma$-algebra containing all coordinate events. Conversely, the path events whose preimages belong to the left side form a $\sigma$-algebra containing the coordinate generators of $\mathcal G$.

A **finite cylinder** is $r_n^{-1}(D)$, where $r_n(x)=(x_1,\ldots,x_n)$ and $D\in\mathcal S^{\otimes n}$. An event tested on any finite index set has this form by taking a prefix that contains that set. The cylinders form an algebra $\mathcal C$ because one can take complements at the same level and unions and intersections at a common larger prefix. They generate $\mathcal G$ because they are product measurable and include every single-coordinate test.

Let $\mu$ be the common law of the $X_i$. For any finite list of distinct indices, independence gives the rectangle probabilities as products of the corresponding $\mu$-probabilities. Rectangles are a $\pi$-system containing the whole space and generating the finite product $\sigma$-algebra. Uniqueness on this $\pi$-system gives the product law on every measurable set of the finite block. Thus $q$ is the countable product law, uniquely determined by its finite rectangles, which also form a generating $\pi$-system on path space. Existence here is supplied by the given sequence via its joint law. The finite-state examples use the published extension to construct that law without starting with a sequence on another space.

A finite permutation is a bijection $\pi\colon\mathbb N\to\mathbb N$ whose support $\{i:\pi(i)\ne i\}$ is finite. Define $T_\pi x$ by $(T_\pi x)_i=x_{\pi(i)}$. This is a measurable bijection with measurable inverse $T_{\pi^{-1}}$. The paths in a finite rectangle are tested at distinct indices after reindexing, so $q(T_\pi^{-1}B)=q(B)$ for each finite rectangle $B$. Uniqueness on the generating $\pi$-system gives the equality for all $B\in\mathcal G$.

An event $B\in\mathcal G$ is **permutation invariant** if $T_\pi^{-1}B=B$ for every finite permutation $\pi$. On $\Omega$ the corresponding events are $A=X^{-1}(B)$ for such $B$. This definition uses rearrangements of paths and requires no permutation maps on $\Omega$.

## Lemma. Approximation by one finite cylinder

For every $B\in\mathcal G$ and $\varepsilon>0$ there is $C\in\mathcal C$ with $q(B\triangle C)<\varepsilon$. The same holds for events in the $q$-completion of $\mathcal G$, with $q$ extended to that completion.

**Proof.** Among events of $\mathcal G$, consider the family admitting such an approximation for every $\varepsilon>0$. It contains $\mathcal C$ and is closed under complements because complementary pairs have the same symmetric difference. If $B_j$ belong to the family, put $U=\bigcup_{j\ge1}B_j$ and $U_m=\bigcup_{j=1}^m B_j$. By continuity from below and $q(U)\le1$, choose $m\ge1$ with $q(U\setminus U_m)<\varepsilon/2$. Choose $C_j\in\mathcal C$ with $q(B_j\triangle C_j)<\varepsilon/(2m)$ for $1\le j\le m$. Their union $C$ belongs to $\mathcal C$, and
$$
U\triangle C\subseteq (U\setminus U_m)\cup\bigcup_{j=1}^m(B_j\triangle C_j).
$$
The union bound gives $q(U\triangle C)<\varepsilon$. The approximable events therefore form a $\sigma$-algebra containing the generators. For a completed event, choose an original measurable representative agreeing outside a measurable null set. The symmetric-difference error is unchanged when that representative is used. $\square$

## Theorem. Hewitt–Savage

If $A$ is a permutation-invariant event of the i.i.d. sequence in the sense above, then $P(A)\in\{0,1\}$. The same conclusion holds in the completion of $\sigma(X_i:i\ge1)$ when the event’s class modulo null sets is invariant under the path action, as made precise below.

### Proof

It suffices first to work with a pointwise invariant path event $B$, since $P(X^{-1}B)=q(B)$. Fix $\varepsilon>0$ and choose a cylinder $C=r_n^{-1}(D)$ with $q(B\triangle C)<\varepsilon$, taking $n\ge1$. Set
$$
\pi(i)=
\begin{cases}
i+n & 1\le i\le n,\\
i-n & n<i\le 2n,\\
i & i>2n .
\end{cases}
$$
The first two branches exchange the blocks in pairs, so $\pi^2$ is the identity and the support lies in $\{1,\ldots,2n\}$. Put $C'=T_\pi^{-1}C=\{x:(x_{n+1},\ldots,x_{2n})\in D\}$. The two blocks have the same joint law $\mu^{\otimes n}$. The law on their pair is the product of these two block laws: both measures agree on the rectangles in the $2n$ individual coordinates. Thus
$$
q(C')=q(C),\qquad q(C\cap C')=q(C)q(C')=q(C)^2.
$$
Because $T_\pi$ preserves $q$ and $T_\pi^{-1}B=B$, we have
$$
q(B\triangle C')=q(T_\pi^{-1}(B\triangle C))=q(B\triangle C)<\varepsilon .
$$
If the indicators of both cylinders equal that of $B$ at a path, the indicator of their intersection equals it too. Hence
$$
B\triangle(C\cap C')\subseteq (B\triangle C)\cup(B\triangle C').
$$
With $a=q(B)$ and $c=q(C)$, this gives $|a-c^2|<2\varepsilon$, using $|q(E)-q(F)|\le q(E\triangle F)$, which follows by splitting off $E\cap F$. Also $|a-c|<\varepsilon$, so $|a^2-c^2|=|a-c|(a+c)<2\varepsilon$. We obtain $|a-a^2|<4\varepsilon$ for every $\varepsilon>0$. Therefore $q(B\cap B)=q(B)^2$: $B$ is independent of itself and $q(B)$ is $0$ or $1$. Pulling back gives $P(A\cap A)=P(A)^2$ and the conclusion. $\square$

### Completion and a pointwise invariant representative

On path space, each $T_\pi$ preserves the completed measure too. If a completed event agrees with an original measurable event off a measurable null set $N$, its preimage agrees with the original preimage off $T_\pi^{-1}N$, a measurable null set. Suppose $\overline B$ is completed and $q(\overline B\triangle T_\pi^{-1}\overline B)=0$ for each finite $\pi$. Choose a raw measurable representative $B_0$. The triangle inequality for symmetric difference and preservation of null sets give $q(B_0\triangle T_\pi^{-1}B_0)=0$ for each $\pi$.

The group $G$ of finite permutations is countable, being the increasing union of the finite groups supported on the first $n$ indices. Set $B_*=\bigcap_{\pi\in G}T_\pi^{-1}B_0$. It is raw measurable and contained in $B_0$ by the identity permutation. The difference $B_0\setminus B_*$ lies in a countable union of null disagreement sets, so $q(B_0\triangle B_*)=0$. For fixed $\rho\in G$, precomposing each rearrangement with $T_\rho$ reindexes the intersection over $G$ by group multiplication. Consequently $T_\rho^{-1}B_*=B_*$ pointwise. The theorem applies to $B_*$ and gives the same probability for $\overline B$.

For an event in the completion of $\sigma(X_i:i\ge1)$, choose a raw representative $X^{-1}(B_0)$ and interpret invariance modulo null sets as $q(B_0\triangle T_\pi^{-1}B_0)=0$ for every finite $\pi$. This property is well defined. If two representatives agree almost surely, their path sets have $q$-null symmetric difference by the law of $X$, and reindexing preserves that null difference. The construction gives $X^{-1}(B_*)$ as a pointwise invariant-path representative of the original event modulo $P$. It also applies to any ambient measurable event agreeing almost surely with such a pullback.

## Worked examples and remarks

### Limiting frequency and total count

On the same fair Bernoulli path space let $H_n=\sum_{i=1}^n x_i$. The event $F=\{\lim_n H_n/n=1/2\}$ is measurable. It is the countable intersection, over $k\ge1$, of the events that $|H_n/n-1/2|<1/k$ for all sufficiently large $n$. A finite permutation supported on the first $m$ indices leaves every $H_n$ for $n\ge m$ unchanged, so $F$ is invariant. Deleting the first $m$ terms changes $H_n/n$ by at most $m/n$. The same limit test with the deleted-prefix sum uses only $x_i$ with $i>m$, so $F$ is also tail measurable. Kolmogorov’s law in the fair-sign example applies to these same coordinate $\sigma$-algebras, since $x_i\mapsto 2x_i-1$ is invertible. It gives the same zero–one conclusion for $F$. The published strong law identifies $q(F)=1$ because the mean of each bit is $1/2$. [Kolmogorov tail law](12-reverse-martingales-and-levy-downward.md#forgetting-successive-independent-signs) · [Strong law](12-kolmogorov-maximal-inequality-and-strong-law.md)

Now let $U=\{\sum_{i\ge1}x_i=1\}$. It is the disjoint union of the singleton paths $e_j$ with the one head at index $j$. These are measurable because each singleton is an intersection of its prefix cylinders. A finite permutation permutes the singleton paths among themselves. For $n\ge j$ the prefix cylinder of $e_j$ has probability $2^{-n}$, so continuity from above gives $q(\{e_j\})=0$. Countable additivity gives $q(U)=0$. The same finite arithmetic gives $q(H_n=1)=n2^{-n}$, by counting the $n$ possible positions of the head.

### Infinitely many returns for real increments

Still using the same fair bits, put $\xi_i=2x_i-1$ and $S_n=\sum_{i=1}^n\xi_i$, the partial sums of real-valued increments. The event
$$
R=\bigcap_{m\ge1}\bigcup_{n\ge m}\{S_n=0\}
$$
asks for infinitely many returns to zero. Each event in the unions is a measurable prefix event. The reordering leaves $S_n$ unchanged once $n$ contains the support, so every finite permutation preserves $R$. The theorem gives $q(R)\in\{0,1\}$. At time $2$ a return requires either $01$ or $10$, with probability $1/2$. At time $4$ it requires two heads, with probability $\binom{4}{2}/16=3/8$. These finite-time calculations concern single visits. To select a value for $q(R)$ needs an additional argument about infinitely many visits.

### A single coordinate

For $J=\{x_1=1\}$, the transposition of indices $1$ and $2$ gives $T_\pi^{-1}J=\{x_2=1\}$. Their symmetric difference is the union of prefixes $01$ and $10$, of mass $1/2$. This event of probability $1/2$ fails even the almost-sure invariance condition.

### A null modification outside the raw tail $\sigma$-algebra

The raw tail $\sigma$-algebra is $\mathcal T=\bigcap_{m\ge1}\sigma(x_i:i>m)$. Each event in $\sigma(x_i:i>m)$ has constant membership on paths agreeing at all indices $i>m$: the sets with that property form a $\sigma$-algebra containing the coordinate generators in question. This shows that every tail event is invariant under finite permutations. It also gives a way to detect failure of tail membership.

The event $B=F\cup U$ is a measurable, invariant modification of $F$ because $q(U)=0$. The all-zero path and $e_1$ agree at every index greater than $1$. Both have limiting frequency zero, and only $e_1$ lies in $U$. Thus $B$ contains one path of this pair and excludes the other, which proves $B\notin\sigma(x_i:i>1)$ and $B\notin\mathcal T$. The raw tail $\sigma$-algebra is strictly contained in the raw invariant $\sigma$-algebra. In the measure algebra, Hewitt–Savage gives every invariant event the class of either $\varnothing$ or the whole space, both of which are tail events. In this example $F$ itself represents the same class as $B$.

### Exchangeability with a shared bias

Choose a common bias $\Theta$ equal to $1/4$ or $3/4$ with probability $1/2$ each. Given $\Theta=\theta$, take independent Bernoulli$(\theta)$ coordinates, using finite-state extension for each of the two consistent prefix families. The resulting path law is the average of the two product laws. A word of length $n$ with $k$ heads has conditional probability $\theta^k(1-\theta)^{n-k}$. For each bias the full product law is invariant under finite permutations, so their average is exchangeable.

Each bit has marginal head probability $1/2$, but the probability of two heads in the first two positions is
$$
\tfrac12(1/4)^2+\tfrac12(3/4)^2=5/16.
$$
This differs from the product $1/4$ of the marginal head probabilities. The event $\{\lim_n H_n/n=3/4\}$ is invariant by the same finite-sum argument for $F$. The published strong law under each conditional product law gives its probability as zero under bias $1/4$ and one under bias $3/4$. Its probability under the mixture is exactly $1/2$. Exchangeability gives equal laws for the two finite blocks in the proof, while their independence was needed for the product of the cylinder probabilities. [Strong law](12-kolmogorov-maximal-inequality-and-strong-law.md)

## Attribution and source scope

Edwin Hewitt and Leonard J. Savage established the classical law in 1955. Durrett’s Theorem 2.5.4 is a textbook precedent for the block-swap proof. Atlas Lean’s roadmap records the statements. Its separately pinned MathlibExt files supply full proof bodies for the raw product law and the sequence pullback theorem. The book gives a paper proof with the completion argument and examples above. In the book’s pinned RH archive, finite product reindexing and independent product integration have concrete consumers in the automorphic and restricted-product arguments. The declaration map records those component calls. [Hewitt and Savage](https://doi.org/10.1090/S0002-9947-1955-0076206-8) · [Durrett, §2.5, pp. 82–83](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=90) · [Declaration map](../sources/SOURCES.md#ch12-hewitt-savage-sources)
