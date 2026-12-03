<a id="cofinality-infinite-pigeonhole"></a>

# 11.4.3.29 Cofinality and the infinite pigeonhole principle

## Motivation

When a basis is infinite, each vector still has a finite coordinate support. The fixed Mathlib comparison groups the indices of an independent family by that support. If there were more indices than possible supports, an infinite fiber would put infinitely many independent vectors in the span of one finite set. This section proves the fiber theorem behind that step. The criterion for a fiber as large as the entire domain involves its **cofinality**. The criterion needed for the support argument is weaker. [Arbitrary bases and fraction-field rank](11-arbitrary-bases-and-fraction-rank.md#arbitrary-bases-and-fraction-rank)

## Example 1. Three colors on the natural numbers

Give $0$ its own color $\ast$, and color each positive integer by its parity. The fibers over $*,0,1$ are respectively $\{0\}$, $\{2,4,6,\ldots\}$ and $\{1,3,5,\ldots\}$. The last two have size $\aleph_0$, with bijections from $\mathbb N=\{0,1,\ldots\}$ given by $n\mapsto 2n+2$ and $n\mapsto 2n+1$. For an arbitrary finite coloring of $\mathbb N$, if all fibers were finite, their finitely many sizes would have a finite maximum $m$. With $r$ colors there would then be at most $rm$ integers. The general proof needs a way to obtain a common bound even when the set of colors is infinite.

## Initial ordinals and cofinality

We work in classical set theory with the axiom of choice. We use choice to well-order sets and to choose a family of injections into a common size bound. Regard an ordinal $\alpha$ as the set of its predecessors. For a cardinal $\kappa$, write $\operatorname{ord}(\kappa)$ for the least ordinal of cardinality $\kappa$, called its **initial ordinal**. In the fixed code this is `Cardinal.ord`. We use $\omega$ for the initial ordinal of $\aleph_0$ and $\omega_\nu$ for the initial ordinal of $\aleph_\nu$, in particular $\omega_1$ for the first uncountable ordinal. An ordinal below $\operatorname{ord}(\kappa)$ has cardinality strictly less than $\kappa$, by inclusion and minimality.

An infinite initial ordinal is a limit ordinal. Indeed, for any infinite ordinal $\beta$ the sets $\beta+1$ and $\beta$ have equal size. Send the new last element $\beta$ to $0$, each finite ordinal $n$ to $n+1$, and fix all other predecessors. Thus $\beta+1$ cannot be the first ordinal of its size.

A subset $C\subseteq\alpha$ is **cofinal** if for every $\xi<\alpha$ some $\eta\in C$ satisfies $\xi\le\eta$. The **cofinality** $\operatorname{cf}(\alpha)$ is the least cardinality of a cofinal subset of $\alpha$. For a cardinal $\kappa$ we abbreviate $\operatorname{cf}(\operatorname{ord}(\kappa))$ to $\operatorname{cf}(\kappa)$. Taking the entire initial ordinal as the cofinal subset gives $\operatorname{cf}(\kappa)\le\kappa$. An infinite cardinal is **regular** when equality holds and **singular** when the inequality is strict. In $\omega$, every finite subset has an upper bound below $\omega$ and $\omega$ itself is cofinal, so $\operatorname{cf}(\aleph_0)=\aleph_0$. [Fixed definitions and bounds](../sources/SOURCES.md#chapter-11-cofinality-and-infinite-pigeonhole)

## Lemma. A small family of smaller cardinals has a strict common bound

Let $\kappa$ be infinite, let $|I|<\operatorname{cf}(\kappa)$ and let $c_i<\kappa$ for all $i\in I$. Then $\sup_{i\in I}c_i<\kappa$.

**Proof.** Put $\alpha=\operatorname{ord}(\kappa)$. The ordinals $\operatorname{ord}(c_i)$ lie below $\alpha$. Their range has cardinality at most $|I|$, so it is too small to be cofinal in $\alpha$. By negating cofinality there is $\xi<\alpha$ with $\operatorname{ord}(c_i)<\xi$ for every $i$. Inclusion gives $c_i\le|\xi|<\kappa$, so the cardinal supremum is at most $|\xi|$. This also works for the empty family, whose cardinal supremum is zero. [`Cardinal.iSup_lt_of_lt_cof_ord`](../sources/SOURCES.md#chapter-11-cofinality-and-infinite-pigeonhole)

## Lemma. Cardinal products and unions

For any infinite cardinal $\lambda$, we have $\lambda\cdot\lambda=\lambda$. Consequently, for $\kappa$ infinite and $a,b<\kappa$, we have $a\cdot b<\kappa$. If a family $(X_i)_{i\in I}$ satisfies $|X_i|\le d$ for all $i$, then its union has size at most $|I|\cdot d$.

**Proof of the product bound.** Induct on infinite cardinals. Write $L=\operatorname{ord}(\lambda)$. Well-order $L\times L$ by the lexicographic key $(\max(x,y),x,y)$. This is a well-order because in any nonempty collection of keys one can minimize the first coordinate, then the second among those with minimal first coordinate, then the third. Every predecessor of $(x,y)$ lies in $(\gamma+1)\times(\gamma+1)$ for $\gamma=\max(x,y)$. Since $L$ is a limit initial ordinal, $\gamma+1<L$ and $\mu=|\gamma+1|<\lambda$. If $\mu$ is finite then its square is finite, and if $\mu$ is infinite then $\mu\cdot\mu=\mu$ by induction. Every predecessor set thus has size strictly less than $\lambda$. If the order type of $L\times L$ exceeded $L$, its element at position $L$ would have $\lambda$ predecessors. Hence this order type is at most $L$, giving $\lambda\cdot\lambda\le\lambda$. The diagonal embedding gives the reverse inequality.

Now let $m=\max(a,b)<\kappa$. If $m$ is finite then $a\cdot b\le m\cdot m$ is finite. If $m$ is infinite then $a\cdot b\le m\cdot m=m$. In both cases this is strictly below $\kappa$, including when $\kappa=\aleph_0$. [Pinned multiplication proofs](../sources/SOURCES.md#chapter-11-cofinality-and-infinite-pigeonhole)

**Proof of the union bound.** Let $D$ have size $d$, and choose injections $j_i:X_i\to D$. The tagged disjoint union injects into $I\times D$ by $(i,x)\mapsto(i,j_i(x))$. Forgetting the tag maps onto $\bigcup_i X_i$. For an explicit injection in the opposite direction, well-order $I$ and send $x$ to the pair formed by its least tag and $x$. When the $X_i$ are the fibers of a function, each element already has a unique tag. [Pinned union and sum bounds](../sources/SOURCES.md#chapter-11-cofinality-and-infinite-pigeonhole)

## Theorem. A fiber of full size

Let $f:B\to A$ with $|B|=\kappa$ infinite and $|A|<\operatorname{cf}(\kappa)$. There is a single $a\in A$ whose fiber $F_a=\{x\in B:f(x)=a\}$ has size $\kappa$.

**Proof.** Every $F_a$ is a subset of $B$. If none has size $\kappa$, all its fiber sizes $c_a=|F_a|$ are strictly less than $\kappa$. The small-family lemma gives $d=\sup_{a\in A}c_a<\kappa$. Also $|A|<\operatorname{cf}(\kappa)\le\kappa$. The original fibers partition $B$, so the union and strict product bounds give
$$
\kappa=|B|=\left|\bigcup_{a\in A}F_a\right|
 \le \sum_{a\in A}|F_a|
 \le |A|\cdot d <\kappa.
$$
This is impossible. Equivalently some fiber has size at least $\kappa$, and its inclusion into $B$ gives equality. An infinite $B$ is nonempty, so the existence of $f$ entails a nonempty $A$. [`Cardinal.infinite_pigeonhole`](../sources/SOURCES.md#chapter-11-cofinality-and-infinite-pigeonhole)

**A threshold on the same domain.** Suppose $\aleph_0\le\theta\le|B|$ and $|A|<\operatorname{cf}(\theta)$. Choose an injection from a set of size $\theta$ into $B$, and let $S\subseteq B$ be its image. Apply the theorem to $f|_S:S\to A$. The resulting fiber is $F_a\cap S$, of size $\theta$. Its inclusion into the original $F_a$ proves $|F_a|\ge\theta$. In the set-domain formulation, if $f$ is defined on a given $B\subseteq X$, the same fiber can be viewed as the subset $\{x\in X:x\in B,\ f(x)=a\}$ of the ambient set, with $f(x)$ evaluated using $x\in B$. This gives the original monochromatic subset and its membership witness. [`infinite_pigeonhole_card` and `infinite_pigeonhole_set`](../sources/SOURCES.md#chapter-11-cofinality-and-infinite-pigeonhole)

## Successor cardinals and the infinite-fiber corollaries

**Regularity of successors.** For any infinite cardinal $\lambda$, let $\lambda^+$ be the least cardinal strictly greater than $\lambda$. Suppose the initial ordinal $\alpha=\operatorname{ord}(\lambda^+)$ had a cofinal subset $C$ of cardinality less than $\lambda^+$. Then $|C|\le\lambda$. For each $\eta\in C$, $\eta+1<\alpha$ because $\alpha$ is a limit ordinal. Thus $|\eta+1|<\lambda^+$, hence $|\eta+1|\le\lambda$. Cofinality gives $\alpha=\bigcup_{\eta\in C}(\eta+1)$, so the union bound and infinite square give $|\alpha|\le |C|\cdot\lambda\le\lambda$. This contradicts $|\alpha|=\lambda^+$. Therefore $\operatorname{cf}(\lambda^+)=\lambda^+$. The argument is in ZFC and concerns successors of infinite **cardinals**. An ordinal successor $\eta+1$ has cofinality one, witnessed by $\{\eta\}$. [`Cardinal.isRegular_succ` and classical reference](../sources/SOURCES.md#chapter-11-cofinality-and-infinite-pigeonhole)

**Recovering the original statements.** Let $B$ be infinite and $\lambda=|A|<|B|$.

- For $\lambda<\aleph_0$, take $\theta=\aleph_0$. Then $\theta\le |B|$ and $\lambda<\operatorname{cf}(\theta)=\aleph_0$. The threshold theorem yields $|F_a|\ge\aleph_0>\lambda$.
- For $\lambda\ge\aleph_0$, take $\theta=\lambda^+$. The strict cardinal inequality gives $\theta\le |B|$, and successor regularity gives $\lambda<\operatorname{cf}(\theta)=\theta$. The threshold theorem yields $|F_a|\ge\lambda^+>\lambda$.

These are the two branches of `infinite_pigeonhole_card_lt`. The fixed `exists_infinite_fiber` calls the threshold theorem directly in the finite-target branch and calls `infinite_pigeonhole_card_lt` in the infinite-target branch, where $\aleph_0\le\lambda<|F_a|$. In `exists_infinite_fiber'` the given infinitude of $A$ and $|A|<|B|$ first imply that $B$ is infinite, and then the preceding lemma applies to the original $f$. The fixed statements through this wrapper use domain and codomain types in the same Lean universe. [Fixed corollaries](../sources/SOURCES.md#chapter-11-cofinality-and-infinite-pigeonhole)

## Example 2. Countably many colors on an uncountable set

Take $B=\omega_1\times\mathbb N$ and $A=\mathbb N$. Color $(\alpha,n)$ by $n$ when $\alpha<\omega$, and by $0$ when $\omega\le\alpha<\omega_1$. The domain has size $\aleph_1$, since it contains $\omega_1\times\{0\}$ and embeds into $\omega_1\times\omega_1$. For every $n>0$ the fiber is exactly $\omega\times\{n\}$, of size $\aleph_0$. The zero fiber is
$$
(\omega_1\times\{0\})\ \cup\ ([\omega,\omega_1)\times(\mathbb N\setminus\{0\})).
$$
It has size $\aleph_1$ by the inclusion of the first summand and the upper bound from $B$. Here the hypothesis for a full-size fiber is $\aleph_0<\operatorname{cf}(\aleph_1)=\aleph_1$. If countably many countable ordinals were cofinal in $\omega_1$, their successor segments would cover $\omega_1$ by a countable union of countable sets.

## Remark. Why a smaller codomain can fall short

Let $\kappa=\aleph_\omega=\sup_{n<\omega}\aleph_n$ and use $B=\omega_\omega=\bigcup_{n<\omega}\omega_n$, the initial ordinal of $\kappa$. Its size is at least every $\aleph_n$ and hence at least $\kappa$. The union injects into a tagged product of size at most $\aleph_0\cdot\kappa=\kappa$. Every proper initial segment is contained in some $\omega_n$, so $B$ is initial. The sequence of $\omega_n$ is cofinal, and no finite set is cofinal in this limit ordinal. Therefore $\operatorname{cf}(\kappa)=\aleph_0$.

Define $f:B\to\mathbb N$ by taking $f(\xi)$ to be the least $n$ with $\xi<\omega_n$. Its zero fiber is $\omega_0=\omega$. For $n\ge 1$ its $n$th fiber is $[\omega_{n-1},\omega_n)$. If the interval had size less than $\aleph_n$, it and $\omega_{n-1}$ would each have size at most $\aleph_{n-1}$, and their union would have size at most $2\cdot\aleph_{n-1}\le\aleph_{n-1}\cdot\aleph_{n-1}=\aleph_{n-1}$. Since that union is $\omega_n$, the interval must have size $\aleph_n$. Thus each fiber has size strictly less than $\kappa$, even though $|A|=\aleph_0<\kappa$. The supremum of their sizes reaches $\kappa$ precisely where the strict cofinality bound fails. The weaker corollary still works on this map: the fiber over $1$ has size $\aleph_1$.

More generally, whenever $|A|\ge\operatorname{cf}(\kappa)$, a map from any given $B$ of size $\kappa$ to $A$ can fail to have a full-size fiber. Identify $B$ with its initial ordinal, choose a cofinal subset $C$ of minimum size and embed $C$ into $A$. Send each ordinal to the color of the least member of $C$ above it or equal to it. Each used fiber lies in one proper segment $\eta+1$ and all other fibers are empty. This gives the exact bound for the universal statement about all maps. For the weaker infinite-fiber corollary, equality $|A|=|B|$ already allows a bijection with singleton fibers. The infinitude of $B$ is also essential there, as the constant map from a two-element set to a singleton shows.

## Where the original support arguments use these fibers

**The independent-family comparison.** For the original basis $b=(b_j)_{j\in J}$ and independent family $v=(v_i)_{i\in I}$ in Mathlib's strong-rank-condition setting, the infinite-basis branch takes $\Phi(i)=\operatorname{supp}(b.\operatorname{repr}(v_i))$ in $\operatorname{Finset}(J)$. For infinite $J$, this target has cardinality $|J|$ by the finite-list argument of §11.4.3.28. Under the contradiction hypothesis $|J|<|I|$, `exists_infinite_fiber'` gives an infinite subtype of the **original** $I$, namely $F_s=\{i:\Phi(i)=s\}$ for one finite support $s$. Restrict $v$ by the inclusion $F_s\hookrightarrow I$. Independence is preserved, and each of these same vectors lies in the span of $b(s)$ by its original coordinates. The already established finite-span comparison makes $F_s$ finite, a contradiction. This is the call in `linearIndependent_le_infinite_basis`, which supplies the infinite branch of `linearIndependent_le_basis` used by `Module.Basis.mk_eq_rank''`. [Original support and rank calls](../sources/SOURCES.md#chapter-11-cofinality-and-infinite-pigeonhole)

**The support-cover comparison.** There is a second call on a different function. When the original $S_i=\operatorname{supp}(b.\operatorname{repr}(v_i))$ cover $J$, the library takes $A=\{S_i:i\in I\}$ and chooses for each $j\in J$ one $S_i$ containing it. The resulting $g:J\to A$ sends $j$ to that actual finite set $S_i$. If $|A|<|J|$, `exists_infinite_fiber` gives an infinite fiber of $g$ over some $s\in A$. Membership gives the inclusion $g^{-1}(\{s\})\hookrightarrow s$, which contradicts finiteness of $s$. Thus $|J|\le|A|$. In the maximal-independent-family comparison the support cover is the already established one on the original $J$. The surjection from $I$ onto the range $A$ gives $|A|\le |I|$. This counts a support only once even if several indices have it. [Original cover and range calls](../sources/SOURCES.md#chapter-11-cofinality-and-infinite-pigeonhole)

The inherited module-rank and PID sections supply the chosen independent family, its fraction-field basis and the integral basis of the same upper integer module $\mathcal O_L$ over $\mathcal O_K$. A2 uses the finite rank equality on that module and on $L/K$, then uses the chosen integral-basis indices for the residue basis on the unramified edge. Chapter 13 uses the inherited finite basis count on $\operatorname{Hom}(V/W,W)$ after its extension construction. These finite calls use the corresponding finite comparisons. The fiber theorem explains the infinite branch of the general library comparison and the separate infinite support-cover argument. [Module rank](11-maximal-independent-module-families.md#maximal-independent-module-families) · [PID basis](11-finite-torsion-free-pid-basis.md#finite-torsion-free-pid-basis) · [Chapter 13 extension and Hom count](13-greens-theorem-and-the-literature-layer.md#134612-linear-extensions-right-inverses-and-hom-fibers) · [A2 calls](../sources/SOURCES.md#chapter-11-cofinality-and-infinite-pigeonhole)

**Source and status.** [Lean, read] marks the local reading of the pinned Mathlib bodies and the original call sites listed in the source register. The ZFC proofs and the explicit examples are the book's exposition. Kernel replay, compiled `Main` reachability, independent mathematical review and peer review are [Open] for this section. [Versions, authors and classical reference](../sources/SOURCES.md#chapter-11-cofinality-and-infinite-pigeonhole)
