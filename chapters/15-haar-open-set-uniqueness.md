# 15.4.3.3a. Haar uniqueness on open sets

**Motivation.** The test-function argument in §15.4.3.3 fixes a scalar between two Haar measures and compares their values on sets with compact closure. An open set may meet uncountably many compact neighborhoods. We will use one family of translates for both measures. A countable family gives a measurable partition into pieces with compact closure. An uncountable disjoint family with positive mass in every piece forces infinite mass by finite additivity. [Lemmas 15.7b–c and Theorem 15.8][unique]

**Example 1 (an unbounded real open set of mass one).** Let $\mu=dx$ on the additive group $\mathbb R$, and let $\mu'$ be Haar with $\mu'((-1,1))=6$. With $K=[-1,1]$, take
$$
I_n=(4n-2^{-n-1},4n+2^{-n-1}),\qquad U=\bigcup_{n\ge1}I_n.
$$
The centers $4n$ lie in $U$ and the translates $4n+K$ are disjoint. Any other center lies in an $I_n$ and its translate meets $4n+K$, so the family is maximal. The enlarged translate $4n+(K-K)=[4n-2,4n+2]$ meets $U$ in exactly $I_n$. The resulting partition has pieces $I_n$.

The inherited compact-closure comparison on $(-1,1)$ gives $c=6/2=3$. The tent $f(x)=(1-|x|)_+$ has $\mu$-integral $2\int_0^1(1-x)\,dx=1$. For $0<t<1$ its strict superlevel set is $(-(1-t),1-t)$, of $\mu'$-mass $6(1-t)$ by the same local comparison. Integrating those masses over $t$ gives $\int f\,d\mu'=3$, so the test-function quotient also gives $3$. Now
$$
\mu(I_n)=2^{-n},\quad \mu'(I_n)=3\cdot2^{-n},\qquad
\mu(U)=1,\quad \mu'(U)=3.
$$
Calibrating on $U$ gives the same $3/1=3$. Replace the intervals by $(4n-\tfrac12,4n+\tfrac12)$ and the same centers give pieces of masses $1$ and $3$. Both series now diverge to infinity. [Compact-closure and test-function inputs][unique]

**Definitions.** Let $G$ be a locally compact topological group with its Borel sigma-algebra. A Haar measure here is left invariant, finite on compact sets and positive on nonempty open sets. For a measure $\rho$, a set $S$ is *everywhere positive* if $\rho(N)>0$ for every $x\in S$ and every neighborhood $N$ of $x$ within $S$. Equivalently, $\rho(S\cap V)>0$ for every ambient neighborhood $V$ of each $x\in S$. Indeed $S\cap V$ is a relative neighborhood, and every relative neighborhood contains one of that form. The measure on any set in this definition is its outer mass. If $U$ is open, any relative neighborhood of $x\in U$ contains a nonempty ambient open set inside $U$. Thus $U$ is everywhere positive for any open-positive measure, including the empty set by vacuity. [Pinned predicate and open-set input][ep] · [Haar class][haar]

Fix Haar measures $\mu',\mu$ and put $c=\operatorname{haarScalarFactor}(\mu',\mu)$ and $\nu=c\mu$. The scalar belongs to $\mathbb R_{\ge0}$ and is strictly positive. By Lemma 15.7b it is $\int f\,d\mu'/\int f\,d\mu$ for a nonnegative continuous compactly supported $f$ positive at the identity. By Lemma 15.7c, $\mu'(B)=\nu(B)$ for every $B$ with compact closure, including arbitrary subsets of compact neighborhoods. [Scalar][factor] · [Positivity][positive] · [Compact-closure comparison][compact]

## The covering lemma

**Lemma.** Fix a closed compact neighborhood $K$ of the identity $1$. For any $S\subseteq G$ there is a subset $M\subseteq S$ whose left translates $xK$, $x\in M$, are pairwise disjoint, with
$$
S\subseteq\bigcup_{x\in M}x(KK^{-1}).
$$
Each enlarged translate is closed and compact.

**Proof.** A closed compact neighborhood of $1$ is available by taking the closure of a compact neighborhood. Choose $M$ maximal by inclusion among subsets of $S$ with disjoint translates of $K$. The union of a chain still has disjoint translates, since any two centers in the union occur together in a single member of the chain. Zorn's lemma therefore gives $M$. If $y\in S$ belongs to $M$, then $y\in y(KK^{-1})$ since $1\in K$. Otherwise $yK$ must meet some $xK$ for $x\in M$. Write a point of intersection as $xa=yb$ with $a,b\in K$. Then $y=xab^{-1}\in x(KK^{-1})$. This product order works in a noncommutative group. Inversion and multiplication preserve compactness of the sets in question. The product $KK^{-1}$ is closed because $K$ is compact and $K^{-1}$ is closed, and left translation is a homeomorphism. [Pinned covering construction][cover]

## The open-set comparison

**Theorem (Haar comparison on everywhere-positive sets). [Lean, read]** Under the hypotheses above, if $S$ is Borel and everywhere positive for $\mu$, then
$$
\mu'(S)=\nu(S)=c\,\mu(S).
$$
In particular this holds for every open $U$. The same $c$ is determined by $\mu'(W)/\mu(W)$ for any open $W$ with $0<\mu(W)<\infty$. There is always such a $W$, for example the interior of a compact neighborhood of $1$. A compact set with nonempty interior gives the same quotient by the inherited compact-closure comparison. [Pinned theorem and open-set specialization][body]

**Proof.** Use the same $K$ and $M$ from the lemma for both measures. If $M$ is empty, the cover forces $S$ to be empty. Suppose $M$ is nonempty and countable. Enumerate it as the range of a sequence $(x_n)_{n\ge0}$, allowing repetitions if it is finite. Set
$$
A_n=S\cap x_n(KK^{-1}),\qquad
D_n=A_n\setminus\bigcup_{j<n}A_j.
$$
These sets are Borel. The $D_n$ are disjoint and their union is $S$, since each point of $S$ has a first covering index. The closure of $D_n$ is compact because $D_n$ lies in the closed compact set $x_n(KK^{-1})$. For the finite cut $J_N=\bigcup_{n<N}D_n$ we have
$$
\mu'(J_N)=\sum_{n<N}\mu'(D_n)=\sum_{n<N}\nu(D_n)=\nu(J_N).
$$
Thus $\mu'(J_N)\le\nu(S)$ and $\nu(J_N)\le\mu'(S)$. Taking suprema in $N$ gives both inequalities on $S$. Equivalently, as in Lean, write the two masses as the two countable sums over $D_n$ and match the terms. If either sum is infinite, the common partial sums force the other to be infinite as well. [Countable branch and the same disjoint partition][countable]

Suppose $M$ is uncountable. For any measure $\rho$ for which $S$ is everywhere positive, the pieces $B_x=S\cap xK$, $x\in M$, are Borel and pairwise disjoint. Each has positive mass because $xK$ is a neighborhood of $x$. For every finite $F\subseteq M$,
$$
\rho(S)\ge\sum_{x\in F}\rho(B_x).
$$
If $\rho(S)$ were finite, then for every integer $j\ge1$ the set of $x$ with $\rho(B_x)\ge 1/j$ would have at most $j\rho(S)$ elements. The union of these countably many finite sets contains all $x\in M$, a contradiction. In Lean, the same step bounds the arbitrary-index nonnegative sum of the masses by $\rho(S)$ and uses countability of the support of a finite sum in the extended nonnegative reals. The support is the whole indexing subtype $M$. This bound only needs finite additivity on finite subfamilies. [Infinite-mass branch][infinite]

Apply this argument to $\nu$, since $c>0$ preserves positivity. For $\mu'$, let $x\in S$ and let $N$ be any neighborhood of $x$ within $S$. Choose a compact ambient neighborhood $T$ of $x$. The intersection $N\cap T$ is still a neighborhood within $S$ and has compact closure. Thus
$$
\mu'(N)\ge\mu'(N\cap T)=\nu(N\cap T)>0.
$$
This transfers everywhere positivity to $\mu'$ and gives $\mu'(S)=\infty=\nu(S)$. Since $0<c<\infty$, also $\mu(S)=\infty$. The open-set wrapper uses Borel measurability and everywhere positivity of $U$. On a finite positive $W$, division determines $c$ uniquely. A zero mass or a mass of infinity gives the same value after multiplication by any positive finite scalar, so neither can calibrate $c$. [Positivity transfer][ep-transfer] · [Open-set wrapper][wrapper]

**Hypotheses.** Both declarations are in `MeasureTheory.Measure` and inherit `[TopologicalSpace G] [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]`. They add `[LocallyCompactSpace G]` and both `[IsHaarMeasure μ]` and `[IsHaarMeasure μ']`. Their names are `measure_isHaarMeasure_eq_smul_of_isEverywherePos` and `measure_isHaarMeasure_eq_smul_of_isOpen`. The additive variants replace `HaarMeasure` by `AddHaarMeasure` in those names. The first takes `MeasurableSet S` and `IsEverywherePos μ S`, and the second takes `IsOpen U`.

- Local compactness supplies $K$ and $T$. Finiteness on compact sets gives finite mass in these neighborhoods, hence local finiteness. The inherited scalar and compact-closure arguments use compact finiteness and left invariance.
- Hausdorff separation suffices for compact sets to be closed. The pinned signature has no separate `[T2Space G]`. The proof takes the closure of the initial compact neighborhood, uses `IsClosed.smul_left_of_isCompact` for the enlarged translate, and uses `IsCompact.closure_of_subset` when bounding a subset by a compact set. The topological group has regular topology, which supplies the preregularity (@R1Space@) used for compact closures. Borel compatibility makes the closed translates and open targets measurable.
- Everywhere positivity of $S$ enters the uncountable branch. Open positivity of the measures gives positivity of the scalar and makes the condition on $S$ automatic for open targets. There is no global regularity, second-countability, sigma-compactness or sigma-finiteness hypothesis. [Ambient signature][ambient] · [Haar class][haar] · [Group topology][group-regular] · [Proof body][body]

## Normalization in the original consumers

**Corollary (open-set calibration and the half-density constant).** Two Haar measures with the same finite positive mass on one open set agree on every open set, including those of infinite mass. If both measures are outer regular, the infima over open supersets give equality as Borel measures by `OuterRegular.ext_isOpen`. On a second-countable locally compact group, Haar measures are automatically regular, so Theorem 15.8(3) supplies equality of the scaled measures. Its regular version covers the wider case of a regular left-invariant numerator that need not be Haar. The proof of that version uses compact inner approximation on opens and then outer regularity. [Extensionality on opens][outer] · [Regular and second-countable calls][regular] · [Compact inner regularity in Chapter 3][inner]

In Theorem 15.6 let $\rho_S=(\nu_S|_{K_S^\times}).\mathrm{withDensity}(\Delta_S^{-1})$, the multiplicative Haar measure constructed there. Every open $W\subseteq K_S^\times$ of positive finite $\rho_S$-mass recovers
$$
c_S=\frac{\mu_S(W)}{\rho_S(W)}
   =\frac{\mu_S(W)}{\displaystyle\int_W\Delta_S^{-1}\,d\nu_S}.
$$
For the changes of normalization in Corollary 15.9, calibrate $\nu'$ against $\nu_S$ on a finite positive additive open set and $\mu'$ against $\mu_S$ on a finite positive multiplicative one. Write $\lambda$ and $\kappa$ for the two quotients, respectively. The finite products of local fields and their multiplicative groups here are locally compact and second countable. Theorem 15.8(3) recovers the original identities $\nu'=\lambda\nu_S$ and $\mu'=\kappa\mu_S$ as measures. Since the weighted measure for $\nu'$ is $\lambda\rho_S$ and $\mu'=\kappa c_S\rho_S$, the original density and transport are
$$
\mu'=c'\Delta_S^{-1}\nu'|_{K_S^\times},\qquad
c'=\frac{\kappa c_S}{\lambda},\qquad
U'_{S,a}g=c'^{-1/2}\Delta_S^a g|_{K_S^\times}.
$$
At $a=1/2$ the integral of the weighted diagonal of $k(x,y)=g(x)\overline{h(y)}$ is $c'\langle h,g\rangle_{L^2(\nu')}$ in Mathlib's first-variable conjugate-linear convention, by Corollary 15.9(5). The original product normalization is Masullo's (12.4.1.17), p. 518. [Theorem 15.6][transport] · [Theorem 15.8 and Corollary 15.9][unique] · [Masullo source register][ledger]

**Example 2 (a multiplicative open-set calibration at $5$).** In $K=\mathbb Q_5$ let $\nu(\mathbb Z_5)=1$, let $\Delta(x)=|x|_5$, and let $\mu$ be multiplicative Haar measure with $\mu(\mathbb Z_5^\times)=1$. Put $\rho=(\nu|_{K^\times}).\mathrm{withDensity}(\Delta^{-1})$. The five translates of $5\mathbb Z_5$ partition $\mathbb Z_5$, so $\nu(5\mathbb Z_5)=1/5$. The compact open group $W_0=\mathbb Z_5^\times$ has $\rho(W_0)=\nu(W_0)=4/5$ since its density is one. Thus $c_5=1/(4/5)=5/4$.

Now take the open union $W=W_0\cup5W_0\cup25W_0$. The shells are disjoint by valuation. The same coset count gives $\nu(5^j\mathbb Z_5)=5^{-j}$ for $j=0,1,2,3$, by induction using the five classes at each step. On $5^jW_0$ the density is $5^j$, giving $\rho$-mass $5^j(5^{-j}-5^{-j-1})=4/5$. Each shell has $\mu$-mass $1$ by multiplicative invariance. Hence $\rho(W)=12/5$ and $\mu(W)=3$, and the quotient is again $5/4$. If $\nu'=2\nu$ and $\mu'=3\mu$, the mass of $W$ for the weighted additive reference becomes $24/5$ and $\mu'(W)=9$. The quotient is $9/(24/5)=15/8=(3/2)(5/4)$. At $a=1/2$ the multiplier is $(8/15)^{1/2}|x|_5^{1/2}$ and Theorem 15.6 gives the diagonal coefficient $15/8$. [Local Haar masses and normalizations][padic] · [Half-density transport][transport]

## The Borel boundary on a non-sigma-compact group

**Example 3 (the original discrete product).** Return to $G=\mathbb R_d\times\mathbb R$ and the two Haar measures $m_\Sigma$ and $m_{\mathrm{reg}}$ of Example 3(e) in §15.4.3.3. Here $m_\Sigma(E)=\sum_{x\in\mathbb R}|E_x|$, the supremum of finite sums of Lebesgue slice masses, and $m_{\mathrm{reg}}$ is the regular Haar measure normalized on $\{0\}\times[0,1]$. The slice formula and the normalization give both measures mass one there, fixing $c=1$. Each compact set projects to finitely many first coordinates, so $G$ is not sigma-compact. [Original example][unique] · [Construction of the regular reference][construction]

For the open set $U=\bigcup_{n\ge1}\{n\}\times(-2^{-n-1},2^{-n-1})$, use $K=\{0\}\times[-1,1]$ and centers $(n,0)$. Their translates are disjoint and maximal. Every other center lies within distance one from the center on its fiber. Each enlarged translate restricts to exactly its slice of $U$. Each slice has mass $2^{-n}$ for both measures by compact-closure comparison, and both sums are $1$. For $O=\mathbb R_d\times(0,1)$, take centers $(x,1/2)$, one per fiber. The translates of $K$ are maximal and disjoint, now uncountably many. Any $N$ distinct slices of $O$ have combined mass $N$ for each measure, giving $m_\Sigma(O)=m_{\mathrm{reg}}(O)=\infty$. Neither Haar measure is sigma-finite. For either measure, a finite-mass Borel set can meet only countably many of the strips $\{x\}\times(0,1)$ in positive mass, by the finite-subfamily bound. In a countable Borel cover of $O$, some member would have to meet each given strip in positive mass, since each strip has mass one. Countably many finite-mass sets can therefore cover only countably many whole strips. [The two branches][body]

For $E=\mathbb R_d\times\{0\}$ the slice sum gives $m_\Sigma(E)=0$. In every open superset of $E$ each fiber contains an interval about zero. Some common radius $1/j>0$ fits on infinitely many fibers, since the union over $j\ge1$ of the sets of fibers where it fits is uncountable. Choosing any $N$ of these gives mass at least $2N/j$ under the regular measure by equality on the bounded slices. Outer regularity gives $m_{\mathrm{reg}}(E)=\infty$, while $m_\Sigma$ fails outer regularity at $E$. Even positive total mass is insufficient in place of everywhere positivity. Adjoin the open slice $\{0\}\times(1,2)$ to $E$. The enlarged Borel set has $m_\Sigma$-mass $1$ and $m_{\mathrm{reg}}$-mass $\infty$, and at $(1,0)$ it has a relative neighborhood of zero $m_\Sigma$-mass. [Original Borel boundary][unique]

**Reading and attribution.** The author-level [Lean, read] here covers the open-set branch of Sébastien Gouëzel's pinned `Haar/Unique.lean:720–831` and the direct interfaces listed in the source register. The book calculations and calibration corollary are [Expository]. Mathlib credits Colin McQuillan's January 2024 MathOverflow answer for the completion-regularity approach. Gouëzel's February 14 comment records the compact-closure and open-set scope. D. H. Fremlin's *Measure Theory*, vol. 4, §443M, p. 29 of the linked chapter, records Halmos's completion-regularity theorem used by the inherited compact-closure step. Haar construction, Urysohn, the compact-closure and scalar proofs, general regularity and the Halmos shear proof enter at their existing interfaces. The archive SHA-256 is `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc` and its Mathlib pin is `0df444a360eaa60ab8c11dca51a86af692955474`. Kernel replay, compiled Main reachability, independent final review and peer review have separate evidence requirements. [MathOverflow discussion][mo] · [Fremlin, Chapter 44][fremlin] · [Source register][ledger]

[unique]: 15-two-proofs-side-by-side.md#15433-uniqueness-of-haar-measure-proportionality-normalization-and-the-constant-in-the-half-density-transport
[transport]: 15-two-proofs-side-by-side.md#15432-from-real-linear-haar-determinants-to-density-weighted-l2-transport
[construction]: 15-two-proofs-side-by-side.md#15434-constructing-haar-measure-from-finite-covers
[padic]: 15-two-proofs-side-by-side.md#154311-haar-measure-on-p-adic-balls-and-shells
[inner]: 03-landau-window-criterion.md#from-compact-exhaustions-to-radon-inner-regularity
[ledger]: ../sources/SOURCES.md#chapter-15-haar-uniqueness-on-open-sets
[ambient]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Haar/Unique.lean#L102-L107
[haar]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Group/Measure.lean#L758-L781
[ep]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/EverywherePos.lean#L50-L54
[ep-transfer]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/EverywherePos.lean#L173-L205
[factor]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Haar/Unique.lean#L277-L320
[positive]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Haar/Unique.lean#L417-L423
[compact]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Haar/Unique.lean#L645-L668
[cover]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Haar/Unique.lean#L733-L770
[body]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Haar/Unique.lean#L720-L831
[countable]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Haar/Unique.lean#L771-L790
[infinite]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Haar/Unique.lean#L791-L819
[wrapper]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Haar/Unique.lean#L821-L831
[outer]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Regular.lean#L480-L486
[regular]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Haar/Unique.lean#L898-L924
[mo]: https://mathoverflow.net/a/461705
[fremlin]: https://www1.essex.ac.uk/maths/people/fremlin/chap44.pdf#page=29
[group-regular]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Algebra/Group/Pointwise.lean#L307-L323
