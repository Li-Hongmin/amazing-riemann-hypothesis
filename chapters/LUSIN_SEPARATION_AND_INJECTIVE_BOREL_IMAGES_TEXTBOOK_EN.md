# Lusin separation and injective Borel images

## Motivation

Measurability controls preimages. A change of variables over a set $S$ also uses a forward image $f[S]$, and its measurability calls for a separate argument. Injectivity lets us tell apart the images of disjoint source neighborhoods. A countable collection of those distinctions, together with a complete metric on the source, recovers the range.

Three classical results with similar names occur in this book. Lusin separation uses a Borel set to separate disjoint analytic sets. Lusin–Souslin gives measurability of injective Borel images. The Lusin theorem mentioned in Chapter 14 concerns making a measurable function continuous on a subset with small exceptional measure. The density proof there uses Urysohn's continuous separator for disjoint closed sets. The proofs below use topology and a sigma-algebra, with no measure or exceptional set.

## Two examples to keep in view

### Binary sequences and the middle-thirds Cantor set

Index bits from $1$. For $a=(a_j)_{j\ge1}$, set
$$
T(a)=\sum_{j\ge1}2a_j3^{-j}.
$$
Give $\{0,1\}^{\mathbb N}$ the product topology. The distance $2^{-k}$ for first disagreement at $k$ is a compatible complete metric: every coordinate of a Cauchy sequence eventually stabilizes, and the sequence converges to the coordinatewise stabilized sequence. The eventually zero sequences form a countable dense set.

For a word $s$ of length $n$, let $L_s=\sum_{j=1}^n2s_j3^{-j}$, and let $I_s=[L_s,L_s+3^{-n}]$. The geometric tail sums to $3^{-n}$ when all tail digits are $1$, so $T([s])\subseteq I_s$, where $[s]$ denotes the sequences beginning with $s$. The two children keep the left and right thirds of $I_s$, since $L_{s0}=L_s$ and $L_{s1}=L_s+2\cdot3^{-(n+1)}$. If two sequences first differ at $k$ with $a_k=0$ and $b_k=1$, then
$$
T(b)-T(a)\ \ge\ 2\cdot3^{-k}-\sum_{j>k}2\cdot3^{-j}=3^{-k}.
$$
This also bounds the gap between the two corresponding descendant intervals from below: their first differing siblings have gap $3^{-k}$. Agreement through $n$ places bounds the distance of the values by $3^{-n}$. Thus $T$ is continuous and injective.

Write $K=\bigcap_{n\ge0}\bigcup_{|s|=n}I_s$. A point of $K$ belongs to exactly one interval at every level because the level intervals are disjoint. The words are compatible by the child containment, and their left endpoints converge to the point since the interval lengths tend to zero. Reading those words gives its unique binary preimage. In particular $T([s])=K\cap I_s$. For example, the word $01$ gives $[2/9,1/3]$. The point $1/3$ is read as $0111\ldots$ in binary labels, since $2/9+\sum_{j\ge3}2\cdot3^{-j}=1/3$. The same-level gap makes $K\cap I_s$ relatively clopen, so the inverse on $K$ is continuous in this example.

There is also a direct instance of the range formula proved below. Use all cylinders as the source basis, and for incomparable words $s,t$ choose $Q_{st}=I_s$, $Q_{ts}=I_t$. Each $T([s])$ is the closed set $K\cap I_s$, lies in every required $Q_{st}$, and avoids $Q_{ts}$. Thus the closed and separated piece $E_s$ of the formula is exactly $K\cap I_s$. Cylinders of length at least $n$ cover the source, so the union of these $E_s$ is $K$ at each $n$.

### A continuous bijection with a discontinuous inverse

Let $X=\{0\}\sqcup(0,1]$ with the topological sum topology, and let $p:X\to[0,1]$ send each point to its numerical value. On the positive piece use $d(x,y)=|1/x-1/y|$. The reciprocal is an isometry onto $[1,\infty)$, so this metric is complete and has the usual relative topology. Truncate it at $1$ and set every cross-piece distance to $2$. This gives a complete metric on $X$: a Cauchy sequence eventually stays in one piece, where it converges. The isolated point and the positive rational points give a countable dense set. The target has its usual complete metric and a countable dense set.

The two restrictions of $p$ are continuous and cover the target bijectively. The inverse sends $1/n\to 0$ in the target to points at distance $2$ from the isolated $0$ of $X$. Equivalently the inverse preimage of the open singleton of $X$ is $\{0\}\subseteq[0,1]$, which is closed and fails to be open. To calculate every image, a Borel set of $X$ consists of an optional isolated point and a set $B$ Borel in $(0,1]$. Write $B=(0,1]\cap C$ with $C$ Borel in $[0,1]$, by the subspace Borel sigma-algebra. Its image is $B$ or $B\cup\{0\}$, both Borel. For instance $[1/2,1]$ in the positive piece is the reciprocal preimage of $[1,2]$, and adjoining the isolated point gives the image $\{0\}\cup[1/2,1]$. This bijection has a Borel inverse and illustrates the difference between a measurable embedding and a topological embedding.

## Definitions and preliminary facts

A **Polish space** is a separable space with a compatible complete metric. A **standard Borel space** is a measurable space whose sigma-algebra is the Borel sigma-algebra of some Polish topology on its underlying set. A measurable space is **countably separated** if countably many measurable sets distinguish any two distinct points by membership. The Borel sigma-algebra is generated by the open sets.

Use the product of discrete copies of $\mathbb N$ for the **Baire space** $\mathcal N=\mathbb N^{\mathbb N}$, with coordinates starting at $0$. For a finite word $s$, its cylinder $[s]$ consists of all extensions of $s$. The cylinders form an open basis. A set $A$ in a topological space $Y$ is **analytic** if $A=\varnothing$ or $A$ is the range of a continuous map $\mathcal N\to Y$. In a measurable space $(Y,\Sigma)$, $A,B$ are **measurably separable** if there is $D\in\Sigma$ with $A\subseteq D$ and $B\cap D=\varnothing$. Then $D$ and $Y\setminus D$ are disjoint measurable supersets. For a Borel sigma-algebra this is Borel separation. [Pinned definitions and countable assembly, Basic.lean lines 175–189 and 375–392](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L375-L392)

**Lemma 1 (Polish parametrization).** Every nonempty Polish space $P$ is a continuous image of $\mathcal N$. Consequently a continuous image of an open subset of a Polish space is analytic.

*Proof.* For a compatible complete metric on $P$, start with $U_{\varnothing}=P$. Cover each nonempty $U_s$ by a countable list of nonempty open sets $U_{s^\frown i}$ whose closures lie in $U_s$ and whose diameters are at most $2^{-|s|-1}$. Small balls with closure in $U_s$ give a cover, second countability gives a countable subcover, and repetitions allow a finite list to be indexed by $\mathbb N$. Along a branch, the successive closures are nested, nonempty and of diameter tending to zero. Choosing a point from each gives a Cauchy sequence. Its limit is in every closure and is unique by the diameter bound. It is in every $U_s$ along the branch by the next closure containment. The resulting map is continuous because a common prefix of length $n\ge1$ confines the limits to one set of diameter at most $2^{-n}$. It is onto because any point can be kept in a child at every step.

An open subset $U$ of $P$ is Polish. For a proper nonempty $U$ add $|1/d(x,P\setminus U)-1/d(y,P\setminus U)|$ to $d(x,y)$ on $U$. A Cauchy sequence for the new metric converges in $P$ and the reciprocal distances are bounded, so the limit lies in $U$. Continuity of the distance to the complement gives convergence for the new metric and equality of the two relative topologies. Separability follows from second countability. The empty and whole-space cases are immediate. A continuous map on $U$ can now be composed with the parametrization. For a closed subset the restricted complete metric already works. $\square$

The parametrization above uses nested open covers. The pinned Mathlib body instead codes a common point of shrinking closed balls about a dense sequence, obtains a closed set of codes, and retracts Baire space onto it. Both routes supply the same analytic ranges. [Mathlib Polish parametrization and open images, Basic.lean lines 191–207](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L191-L207)

**Lemma 2 (countable assembly).** If $A_i$ and $B_j$ can be measurably separated for every $i,j\in\mathbb N$, their respective unions can be measurably separated.

*Proof.* Choose measurable $D_{ij}$ containing $A_i$ and missing $B_j$. The set $D=\bigcup_i\bigcap_jD_{ij}$ is measurable and contains every $A_i$. Each point in a fixed $B_j$ is outside $D_{ij}$ for every $i$, hence outside $D$. $\square$

## Lusin separation

**Theorem.** Let $Y$ be Hausdorff and let $\Sigma$ contain its open sets. Disjoint analytic subsets $A,B$ of $Y$ are measurably separable. In particular they have a Borel separator, by using $\Sigma=\mathcal B(Y)$.

*Proof.* If $A$ is empty use $\varnothing$, and if $B$ is empty use $Y$. Otherwise write $A=f[\mathcal N]$ and $B=g[\mathcal N]$ with $f,g$ continuous. Suppose the ranges are inseparable. Start with empty words $s_0,t_0$. If $f([s_n])$ and $g([t_n])$ are inseparable, split each cylinder according to its next coordinate. Their images are countable unions of the child images. By Lemma 2 at least one child pair remains inseparable. Choose such a pair, for example the first in a fixed enumeration of $\mathbb N^2$, to obtain words $s_{n+1},t_{n+1}$ of length $n+1$ extending $s_n,t_n$.

The words determine two actual elements $a,b\in\mathcal N$, since at coordinate $k$ the value selected at stage $k+1$ persists at every later stage. Hence the length-$n$ cylinders of $a,b$ are precisely $[s_n],[t_n]$. The disjointness assumption gives $f(a)\ne g(b)$. Choose disjoint open neighborhoods $V,W$ of these points. By continuity there are prefixes of $a,b$ whose cylinders map into $V,W$, respectively. Taking a common larger length $n$ preserves both containments. Now $V$ separates $f([s_n])$ from $g([t_n])$, a contradiction. $\square$

This is the inseparable-branch argument in the pinned production body. Lean iterates a successor on the subtype of inseparable pairs, proves stationarity separately for each coordinate, and fits the two cylinders into preimage balls using the bound $2^{-n}$. The cylinder-neighborhood proof above uses the same common length. It uses only the definition of analytic, countable assembly, and Hausdorff separation. [Lean, read] [Basic.lean lines 398–518](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L398-L518)

**Corollary (Suslin's theorem, analytic plus analytic complement).** Under the same target assumptions, if $A$ and $Y\setminus A$ are analytic, then $A$ is measurable. The separator contains $A$ and avoids its entire complement, so the separator equals $A$. The range proof below uses separation for pairs of small neighborhoods. The analytic-complement corollary requires a separate certificate for the complement, so it provides no shortcut for the range proof. [Lean, read] [Basic.lean lines 522–526](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L522-L526)

## Lusin–Souslin for the original range

**Theorem.** Let $X$ be Polish, $Y$ Hausdorff, and $\Sigma$ a sigma-algebra on $Y$ containing its opens. If $f:X\to Y$ is continuous and injective, then its range belongs to $\Sigma$. Taking $\Sigma=\mathcal B(Y)$ yields the Borel assertion with no second countability or metric assumption on $Y$.

*Proof.* Fix a compatible complete metric $d$ on $X$ and a countable basis $(U_i)_{i\in I}$ of nonempty open sets. The empty source has empty range, so suppose $X$ is nonempty. For every ordered pair $i,j$ with $U_i\cap U_j=\varnothing$, Lemma 1 gives analytic images and injectivity makes them disjoint. Choose once a separator $Q_{ij}$ containing $f[U_i]$ and missing $f[U_j]$, using the separation theorem. Define, with closure in $Y$,
$$
E_i=\overline{f[U_i]}\ \cap\
\bigcap_{j:\,U_i\cap U_j=\varnothing}(Q_{ij}\setminus Q_{ji}),\qquad
F_n=\bigcup_{i\in I_n}E_i,\qquad
I_n=\{i\in I: U_i\text{ is bounded and }\operatorname{diam}(U_i)\le 2^{-n}\}.
$$
All operations are countable, and closed sets are measurable. Thus every $E_i,F_n$ is measurable. The same chosen family $Q_{ij}$ is used for every $n$. Every $E_i$ contains $f[U_i]$. If $U_i,U_j$ are disjoint, $E_i$ and $E_j$ are disjoint because the two opposite set differences cannot contain a common point.

We prove the exact identity
$$
f[X]=\bigcap_{n\ge0}F_n.
$$
For $x\in X$ and each $n$, use a basis neighborhood of $x$ contained in the ball of radius $2^{-n-1}$ about $x$. By the triangle inequality it is bounded with diameter at most $2^{-n}$. Its image contains $f(x)$, giving the forward inclusion.

For the reverse inclusion let $y\in\bigcap_nF_n$. For each $n$ select an index $i_n$ witnessing $y\in F_n$, and choose $x_n\in U_{i_n}$. The sets $U_{i_m}$ and $U_{i_n}$ meet since their $E$-sets both contain $y$. For a point $w$ in their intersection,
$$
d(x_m,x_n)\le d(x_m,w)+d(w,x_n)\le 2^{-m}+2^{-n}.
$$
These sets need only intersect pairwise. The estimate makes $(x_n)$ Cauchy, so it converges to a point $x\in X$ in the chosen complete metric. If $f(x)\ne y$, choose disjoint open neighborhoods $V$ of $f(x)$ and $W$ of $y$. Continuity gives a ball of radius $\delta>0$ about $x$ whose image lies in $V$. For large $n$ we have $2^{-n}+d(x_n,x)<\delta$, so every $a\in U_{i_n}$ obeys
$$
d(a,x)\le d(a,x_n)+d(x_n,x)\le 2^{-n}+d(x_n,x)<\delta.
$$
Thus $f[U_{i_n}]\subseteq V$. But $y\in E_{i_n}$ implies $y\in\overline{f[U_{i_n}]}\subseteq\overline V$, and the open set $W$ is disjoint from $\overline V$. This contradiction proves $f(x)=y$ and completes the identity. $\square$

The closure condition retains the target point during limit recovery. The proof needs the entire small source neighborhood eventually in the preimage of $V$, since the point chosen in that neighborhood need not map to $y$. Mathlib uses positive radii $u_n\downarrow 0$ and the bound $u_m+u_n\le2u_m$ for $m\le n$. [Lean, read] [Basic.lean lines 658–802](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L658-L802)

## From continuous ranges to Borel maps

**Lemma 3 (Polish refinements).** Given a Polish topology, any Borel set can be made clopen by a finer Polish topology. Countably many such requirements can be imposed at once.

*Proof.* A closed set and its open complement are Polish by Lemma 1 and the closed-subspace argument. Their topological sum gives a finer Polish topology on the same underlying set, with both pieces clopen. For completeness, use the two complete metrics truncated at $1$ and put the cross-piece distance equal to $2$. This gives the assertion for closed and open sets, and clopenability is stable under complement.

To combine countably many finer Polish topologies, take the diagonal in the product of the original space and all the finer versions. This diagonal is closed: for each coordinate the condition is equality of its image in the original Hausdorff space with the original coordinate. The coordinate maps to the original space are continuous. The product is Polish by taking bounded complete coordinate metrics and their sum with weights $2^{-j-1}$, with a countable dense set obtained by restricting finitely many coordinates to dense sets and fixing basepoints elsewhere. Coordinatewise completeness and the summable tail give completeness. The pulled-back diagonal topology is Polish and finer than all the given topologies. For a countable union of clopenable sets, combine their witnessing topologies to make the union open, then apply the open-set case in that topology. The clopenable sets therefore include the sigma-algebra generated by the original opens. Combining countably many witnesses proves the simultaneous claim. The empty case uses its unique topology. $\square$

Only preservation of the original Borel sets under refinement is needed below. In Lean the order on topologies writes $t'\le t$ for a finer $t'$, so Borel inclusion runs in the opposite direction. [Lean, read] [Basic.lean lines 306–347](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L306-L347)

**Continuous on a Borel set.** If $S\subseteq X$ is Borel and $f$ is continuous and injective on $S$, make $S$ clopen by Lemma 3. Its refined subspace is closed in a Polish space, hence Polish. The restriction remains continuous because the source topology is finer, and the range theorem now gives measurability of $f[S]$ in the original target. For an originally closed set the proof uses its original Polish subspace directly. [Lean, read] [Basic.lean lines 804–829](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L804-L829)

**Measurable and injective on a measurable set.** Let $X$ be standard Borel, $Y$ countably separated, $f:X\to Y$ measurable, and $S\subseteq X$ measurable with $f$ injective on $S$. Choose a compatible Polish topology on $X$. Using a countable separating family $(D_j)$ of measurable subsets of $Y$, give $Y$ the topology induced by the injection $y\mapsto(1_{D_j}(y))_j$ into the binary product. This topology is Hausdorff and second countable, and its opens are measurable: basic sets impose finitely many membership conditions and an open set is a countable union of basic sets. In particular its Borel sigma-algebra is contained in the original target sigma-algebra. Refine $X$ by Lemma 3 to make the inverse images of a countable basis open. Then $f$ is continuous and $S$ is still Borel in the refined source. The preceding Borel-subset result gives $f[S]$ measurable for the original target sigma-algebra. Mathlib uses a topology with measurable opens supplied by its countably separated space lemma, and refines using a basis of the topological range of $f$. The ambient basis used here gives the same continuity lift in this application. [Lean, read] [Basic.lean lines 834–850](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L834-L850)

**Measurable inverse on the range.** For a measurable injection on all of $X$, take $S=X$ to see that $R=f[X]$ is measurable. Give $R$ the trace sigma-algebra. Write $h:R\to X$ for the inverse of the range factorization. For each measurable $A\subseteq X$, the inverse preimage $h^{-1}[A]$ is exactly $f[A]$ viewed inside $R$. It is measurable in $R$ by the image theorem. This proves that $f$ is a measurable isomorphism onto $R$. When injectivity holds only on $S$, a trace-measurable subset of $S$ has the form $S\cap A$ with $A$ measurable in $X$, so the same argument applies on $S$. The pinned continuous embedding wrappers package measurability, injectivity and the forward-image field, with Borel instances on both sides. The measurable wrapper uses the standard Borel and countably separated hypotheses above. Mathlib packages the inverse as a measurable equivalence in <code>MeasurableEmbedding.equivRange</code>. [Lean, read] [Basic.lean lines 853–887](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L853-L887) · [Embedding.lean lines 691–705](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean#L691-L705)

## Boundaries

- **Omitting injectivity.** Fremlin's existence theorem 423M gives a non-Borel analytic subset $A$ of every uncountable analytic Hausdorff space, in particular of $\mathcal N$. Such an $A$ is nonempty and is a continuous image of the Polish space $\mathcal N$. Any continuous surjection witnessing this must fail injectivity by the theorem above. The image of the whole Borel source can therefore fail to be Borel. [Paper] [Fremlin, 423M, pp. 24–25](https://www1.essex.ac.uk/maths/people/fremlin/chap42.pdf)
- **Omitting the standard Borel source.** Use the existence theorem to take a non-Borel subset $A$ of $\mathcal N$ and put the power-set sigma-algebra on $A$. Inclusion into Baire space with its Borel sigma-algebra is measurable and injective with image $A$. In topological terms $A$ with the subspace topology is second-countable metrizable and admits no compatible complete metric: such a metric would make the continuous inclusion eligible for the range theorem.
- **Omitting countable separation of the measurable target.** The identity from $\mathbb R$ with its Borel sigma-algebra to $\mathbb R$ with the trivial sigma-algebra is measurable and injective. The Borel singleton $\{0\}$ has a nonmeasurable image for that target. Both the target assumption in the measurable theorem and the requirement about open sets in the topological theorem matter.
- **Replacing Borel by a completed sigma-algebra.** The Cantor set $K$ has real Lebesgue measure zero since the level-$n$ cover has length $(2/3)^n$. It is an uncountable analytic Hausdorff space, so 423M gives a non-Borel subset in $K$. This subset is measurable for completed Lebesgue measure, and its image under the identity into the Borel line is outside the target Borel sigma-algebra. A completion must be tracked separately from the Borel sigma-algebra.

## Reading the change of variables in Chapter 3

The finite-dimensional real Jacobian development obtains continuity on $S$ from differentiability within $S$. Its declaration <code>measurable_image_of_fderivWithin</code> applies the Borel-subset theorem. Its <code>measurableEmbedding_of_fderivWithin</code> applies the restricted embedding theorem. The Bochner change-of-variables proof uses that embedding through <code>integral_map</code> after the weighted pushforward identity. The nonnegative integral and integrability versions use <code>lintegral_map</code> and <code>integrable_map_iff</code>. Measurability is supplied even though the determinant identity requires separate work. [Lean, read] [Jacobian.lean lines 757–789](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/Jacobian.lean#L757-L789) · [lines 1183–1222](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/Jacobian.lean#L1183-L1222)

In Chapter 3, A2's <code>poleData_change</code> identifies $\exp[(0,\infty)]=(1,\infty)$, then calls <code>integral_image_eq_integral_abs_deriv_smul</code> with the measurable ray, derivative of $\exp$ and its injectivity. <code>windowHypU_of_windowHyp</code> uses the same integral wrapper and its integrability companion on the closed logarithmic window. The one-dimensional wrappers pass the derivative as a real linear map and reduce its determinant to the scalar derivative. These are actual source paths to the measurable embedding result. The call to separation occurs in Mathlib’s continuous-range proof. The Chapter 3 constructions of outer measure, completion and Radon–Nikodym decomposition use their own measure-theoretic inputs, so separation is classical background for those constructions. Two further A2 consumers occur in the archimedean orbit development. The chart change <code>chart_change</code> calls the measurable-image theorem directly. The stabilizer unfolding <code>unfold_stab</code> applies the analytic-complement corollary to identify the quotient measurable structure with the quotient Borel structure. [One-dimensional Mathlib wrappers, lines 52–71](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/JacobianOneDim.lean#L52-L71)

The classical separation theorem is attributed to Nikolai Lusin and the analytic-complement theorem to Mikhail Souslin. Mathlib cites Alexander S. Kechris, *Classical Descriptive Set Theory*, Theorem 14.7 for the branch argument, and D. H. Fremlin, *Measure Theory*, Vol. 4, §423I, pp. 22–23, for the range argument. The classical result and the original proof archive are distinct sources. The proofs of the examples and the presentation here are the book's exposition. [Kechris, Springer 1995, §14, pp. 85–88](https://doi.org/10.1007/978-1-4612-4190-4_14) · [Fremlin, Chapter 42](https://www1.essex.ac.uk/maths/people/fremlin/chap42.pdf)

**Reading status.** Author-level local R3 applies to the displayed Mathlib separation, range, and Borel image production bodies and the traced call sites. The two examples are [Expository]. The chapter follows the pinned sources. Fresh kernel replay, compiled reachability from A2's Main, and independent mathematical review are [Open] for this reading. The source correspondence and the book build carry no peer-review status.

[Chapter 3, Mellin–Laplace substitution](03-landau-window-criterion.md#measurable-images-in-the-mellin-substitution) · [Logarithmic windows](03-landau-window-criterion.md#measurable-images-in-logarithmic-windows) · [Declaration and consumer map](../sources/SOURCES.md#ch03-lusin-souslin-sources)
