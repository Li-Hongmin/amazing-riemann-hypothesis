# 9.4.50 Detecting the original maps on a principal-open cover {#ch09-principal-cover-detection}

## Motivation

Suppose a single linear map has a local preimage of a given target element on every principal open of a cover. Those preimages can differ on overlaps by kernel elements. To obtain a global preimage, clear denominators in each equation against the same target element, then combine the resulting numerators with coefficients expressing $1$ as a sum of powers of the cover generators. This also explains why a kernel element or a missing image class cannot disappear on every open. We use the finite power identity from Chapter 18 and the localization comparisons from Chapter 12. [Finite power identity](18-auditing-the-published-layer-case-studies.md#18338-how-compatible-local-fractions-give-one-global-element) · [Module localization and exactness](12-galois-representations-and-local-langlands.md#why-localization-preserves-short-exact-sequences)

## Two calculations

**The cover $D(2)\cup D(3)$ of $\operatorname{Spec}\mathbb Z$.** Use the maps
$$
\mathbb Z^2\xrightarrow{F}\mathbb Z^2\xrightarrow{G}\mathbb Z,\qquad
 F(a,b)=(2a+3b,0),\qquad G(v,w)=w.
$$
The identity $3-2=1$ gives the cover. Over $A=\mathbb Z[1/2]$, $F_2(a,b)=(2a+3b,0)$ has image $A\times 0=\ker G_2$ since $(v/2,0)$ lifts $(v,0)$. Its kernel is $A(-3/2,1)$ and the cokernel is $A$ under projection to the second coordinate. Over $B=\mathbb Z[1/3]$, $(0,v/3)$ lifts $(v,0)$. The kernel is $B(1,-2/3)$ and the image and cokernel are $B\times0$ and $B$, respectively, with the same projection. Both $G_2$ and $G_3$ are onto by $w\mapsto(0,w)$.

For $y=(5,0)$ the two local lifts $(5/2,0)$ and $(0,5/3)$ differ on $D(6)$ by $(-5/6)(-3,2)$. Clearing to a common exponent of two gives $F(10,0)=4y$ and $F(0,15)=9y$. Since $9-2\cdot4=1$, a global lift is
$$
x=-2(10,0)+(0,15)=(-20,15),\qquad F(x)=(5,0).
$$
For any $v\in\mathbb Z$, the same coefficients give $F(-4v,3v)=(v,0)$. Thus $\operatorname{im}F=\mathbb Z\times0=\ker G$ and the middle homology is zero. Directly, $2a=-3b$ implies $b$ is even, so $\ker F=\mathbb Z(-3,2)$, whose generator stays nonzero on both opens. The class of $(0,1)$ in $\operatorname{coker}F=\mathbb Z$ also stays nonzero on both. Accordingly $F$ is neither injective nor surjective and hence fails bijectivity, while the pair is exact at its middle.

**A cover by two zero divisors.** Let $R=\mathbb Z/6\mathbb Z$ and put $e=\bar 3$, $d=\bar 4$. Then $e+d=1$, $ed=0$, $e^2=e$, and $d^2=d$. Thus $D(e)$ and $D(d)$ cover the spectrum with empty overlap. The map $R_e\to eR$ given by $a/e^n\mapsto ea$ is well defined by the fraction equality test: multiplication by $e$ kills any difference identified by a power of $e$. Conversely, $ea=eb$ implies equality of any such fractions with numerator $a,b$, using comparison multiplier $e$. It is onto and sends $1/1$ to the identity $e$ of $eR$. The same argument gives $R_d\simeq dR$. Here $eR=\{0,3\}\simeq\mathbb F_2$ and $dR=\{0,2,4\}\simeq\mathbb F_3$. For example $1/1=e/1$ in $R_e$ because $e(1-e)=ed=0$, although $1\ne e$ in $R$.

Take $F=\times e$ and $G=\times d$ on $R$. The local pair on $D(e)$ is identity followed by zero, and on $D(d)$ it is zero followed by identity. In both cases image equals kernel. Globally $F(a)=3a\bmod6$, so $\ker F=dR=\operatorname{im}G$ and $\operatorname{im}F=eR=\ker G$. The cokernel of $F$ is $dR$ via $a\mapsto da$, since $da=0$ holds precisely for $a\in eR$ and $d$ acts identically on $dR$. The nonzero element $d\in\ker F$ and the class of $1$ in $\operatorname{coker}F$ vanish on $D(e)$ and survive on $D(d)$, where they are both represented by $d$.

For the same target $y=e\in\ker G$, take the local lifts $1/1$ on $D(e)$ and $1/1$ on $D(d)$. On $D(d)$ the equality of their image with $y/1$ holds because $de=0$. Use the numerators $e\cdot1$ and $d\cdot1$ after multiplying the two equations by $e$ and $d$ respectively. They satisfy $F(e)=e\,y=e$ and $F(d)=d\,y=0$. With weights $1,1$ for $e+d=1$ the global numerator is $e+d=1$ and $F(1)=y$.

## Definitions and the finite power lemma

Let $R$ be a commutative ring with identity, $s\subseteq R$ a set, and $\operatorname{span}_R(s)$ its generated ideal. Assume $\operatorname{span}_R(s)=R$. This is equivalent to the principal opens $D(r)=\{\mathfrak p\in\operatorname{Spec}R:r\notin\mathfrak p\}$ for $r\in s$ covering the spectrum, by the ideal test in Chapter 18. Write $M_r$ for the localization of a unital $R$-module $M$ by the powers $1,r,r^2,\ldots$, and write $F_r(x/r^a)=F(x)/r^a$ for the localization of a fixed $R$-linear map $F$. The fraction relation gives
$$
\frac{x}{r^a}=\frac{y}{r^b}
\quad\Longleftrightarrow\quad
r^k r^b x=r^k r^a y\text{ for some }k\ge0.
$$
In particular $z/1=0$ precisely when some power kills this same $z$. [Cover and powers](18-auditing-the-published-layer-case-studies.md#18338-how-compatible-local-fractions-give-one-global-element) · [Module fraction laws](12-galois-representations-and-local-langlands.md#why-localization-preserves-short-exact-sequences)

In an arbitrary Away model use an $R$-linear structure map $j_{M,r}:M\to X_{M,r}$. Multiplication by each $r^a$ is invertible on $X_{M,r}$, every element becomes a structure image after such a multiplication, and equality of two structure images descends to equality after a power in $M$. These are the Chapter 12 localization conditions for the powers of $r$. The comparison $E_{M,r}:M_r\to X_{M,r}$ is the unique linear isomorphism sending $x/1$ to $j_{M,r}(x)$. The induced arrow is $E_{N,r}F_rE_{M,r}^{-1}$. For $M\xrightarrow{F}N\xrightarrow{G}L$, the pair uses the same $E_{N,r}$ at the middle. Thus kernel and image are compared inside one module, and both endpoint properties are preserved under these comparisons. [Chapter 12 model comparison and naturality](12-galois-representations-and-local-langlands.md#why-localization-preserves-short-exact-sequences)

**Finite power lemma.** For any choice of exponents $q_r\ge0$ on a finite $T\subseteq s$ that generates $R$, there are coefficients $c_r\in R$ with $\sum_{r\in T}c_r r^{q_r}=1$. Indeed such a $T$ is obtained from one finite expression for $1$ in the original generators. For nonempty $T$ take $K=\max_{r\in T}q_r$. Lemma 18.3.38A gives $1=\sum b_r r^K$. Take $c_r=b_r r^{K-q_r}$. If $T$ is empty then $R$ is the zero ring and every unital module is zero. The empty sum is valid in that case. [Chapter 18, Lemma 18.3.38A](18-auditing-the-published-layer-case-studies.md#18338-how-compatible-local-fractions-give-one-global-element)

## Elementwise reflection and gluing

**Lemma.** An element $x\in M$ is zero if its class $x/1$ vanishes on each open. More generally, for any submodule $P\subseteq M$, if $x/1$ lies on each open in the image of $P_r\to M_r$, then $x\in P$. If $x$ is in $M$ and each $x/1$ is in the image of the localization of a fixed $F:U\to M$, there is one $u\in U$ with $F(u)=x$.

**Proof.** For zero detection choose, on each member of the finite $T$, a power $r^{q_r}$ with $r^{q_r}x=0$. Then $x=\sum c_r r^{q_r}x=0$. In the submodule case write $x/1=p_r/r^{a_r}$ with $p_r\in P$. The fraction test gives an actual relation $r^{k_r+a_r}x=r^{k_r}p_r$ in $M$. Put $q_r=k_r+a_r$ and use the same unit combination to express $x$ as $\sum c_r r^{k_r}p_r\in P$. In the quotient $M/P$ the powers have all killed the same class $x+P$.

For the image assertion, choose a preimage $v_r/r^{a_r}$ in $U_r$. The equality $F(v_r)/r^{a_r}=x/1$ gives $F(r^{k_r}v_r)=r^{k_r+a_r}x$ for some $k_r$. Now
$$
 u=\sum_{r\in T}c_r r^{k_r}v_r,\qquad
 F(u)=\sum_{r\in T}c_r r^{k_r+a_r}x=x .
$$
This produces a single lift whose restrictions are local lifts on every member of $s$. They can differ from the chosen local lifts by kernel elements. The construction only needs those choices over $T$, and the finite set of powers can depend on $x$ and the local witnesses. In particular there is no requirement of a single exponent working for an entire module. To reflect an inclusion $P\subseteq P'$ from all localized inclusions, apply the membership test to each $x\in P$ using $x/1$ in the localized $P$ as the local witness. Testing both inclusions reflects equality. $\square$

## Detection theorem and proof

**Theorem.** Let $R,s$ be as above. For arbitrary modules $M,N,L$ and the fixed maps $M\xrightarrow{F}N\xrightarrow{G}L$, choose arbitrary Away models at each cover member. Each of the following properties holds globally if and only if its counterpart holds in the chosen models at every member of the cover.

1. $F$ is injective.
2. $F$ is surjective.
3. $F$ is bijective.
4. $\operatorname{im}F=\ker G$ as submodules of $N$.

**Proof.** Preservation follows from Chapter 12 exactness and endpoint preservation for the powers of each $r$, followed by the comparison of models. For reflection it suffices by the same comparison to use fractions.

1. If $F(x)=F(y)$ then $F_r(x/1)=F_r(y/1)$ for all $r$. Local injectivity gives $(x-y)/1=0$ everywhere. Zero detection in $M$ gives $x=y$. A nonzero element of the original kernel would therefore survive on at least one open, as an element of the kernel of that same $F_r$.
2. For any $n\in N$ local surjectivity gives preimages of $n/1$. The lemma constructs a global $m$ with $F(m)=n$, equivalently killing the original class $n+\operatorname{im}F$ in the cokernel. If the class is nonzero, the fraction criterion for membership ensures that $n/1$ lies outside the localized image on some member of the cover.
3. The preceding two tests apply to the same $F$.
4. For each $m\in M$, local exactness implies that $(GF(m))/1=0$ on every open. Zero detection in $L$ gives $GF(m)=0$, so the original pair is a complex. Fix $n\in\ker G$. Then $n/1\in\ker G_r=\operatorname{im}F_r$ on each open, and the lemma constructs $m$ with $F(m)=n$. This proves the reverse inclusion. At this stage the defect measured is $n+\operatorname{im}F$ in the original $\ker G/\operatorname{im}F$. The local class of $n/1$ is its image under the quotient of the two localized submodules from Chapter 12. $\square$

The theorem works with arbitrary generation and presentation and without a Noetherian hypothesis. It includes denominators that are zero divisors or nilpotents, as well as the zero ring. Middle reflection starts only from local exactness, so no separate global complex hypothesis is needed. [Preservation and naturality](12-galois-representations-and-local-langlands.md#why-localization-preserves-short-exact-sequences)

## How the fixed Lean proofs reflect the same objects

**[Lean, read] Equality and membership.** In `LocalProperties/Submodule.lean:153–175`, Lean tests the equalizer ideal $J=\{u:ux=uy\}$ for two elements, and the ideal $I=\{u:ux\in P\}$ for submodule membership. The latter is the comap of $P$ along $u\mapsto ux$. In each test, membership of $1$ gives the desired global statement. If the ideal is proper, `Ideal.exists_disjoint_powers_of_span_eq_top` chooses a maximal ideal containing it and then $r\in s$ outside that maximal ideal. Primality keeps every power outside the maximal ideal and hence outside the tested ideal. In the equality proof the local denominator witness is a power in $J$. In the membership proof a local numerator $a\in P$, denominator $t$ and comparison multiplier $u$ give $(ut)x=ua\in P$, so the power $ut$ is in $I$. Both contradict the chosen disjointness. The textbook's finite power sum proves membership of $1$ directly. Over a ring these ideals are the annihilators of $x-y$ and $x+P$, respectively. Lean's proofs use equality of a pair and membership of a submodule, which also make sense for a commutative semiring. [Submodule.lean:153–192][subspan] · [Ideal/Maximal.lean:172–179][maximal]

**[Lean, read] Four arrow tests.** In `injective_of_isLocalized_span` the two local structure images of an original equal-image pair have equal images under the same localized arrow by `map_apply`. Local injectivity and the equalizer test give equality of the original pair. In `surjective_of_isLocalized_span`, `range_eq_top` expresses surjectivity. The localized range formula replaces the range of the induced arrow by the localized original range, giving equality with the top submodule everywhere. The membership test reflects this equality of submodules. `bijective_of_isLocalized_span` combines both endpoint calls. `exact_of_isLocalized_span` rewrites `Function.Exact` as kernel equal to range and uses the localized kernel and range formulas in the common middle model. The submodule equality supplier applies the membership test in both directions. In the kernel formula, if $G(a)/b=0$, a witness $c$ gives $G(ca)=0$ and replaces $a/b$ by $(ca)/(cb)$. In the range formula the image of a presented fraction has numerator in the original range, and every such numerator lifts to a fraction in the source. [Exactness.lean:127–183][exactspan] · [LocalizedModule/Submodule.lean:326–369][locsub]

**[Lean, read] Scope and wrappers.** The fixed arrow declarations take a `CommSemiring`, `AddCommMonoid` and `Module` instances on the original and model objects, and `IsLocalizedModule.Away` for the given structure maps. They work with induced $R$-linear maps. The statement of middle exactness is equality of the zero fiber and the range, also in this semiring setting. The primed sibling submodule tests have explicit localized scalar rings and use restriction of scalars to the underlying $R$-submodules. The ring exposition above refers to ordinary additive-group modules and their difference elements and quotient classes. The canonical `injective_of_localized_span`, `surjective_of_localized_span` and `exact_of_localized_span` choose `LocalizedModule.mkLinearMap` in each original slot. `bijective_of_localized_span` pairs the two canonical endpoint calls. [Exactness.lean:187–214][canonical] · [Submodule.lean:194–205][primed]

## Deleting the cover hypothesis

Over $\mathbb Z$, take $s=\{5,10\}$, whose span is $(5)$. Both opens are nonempty and omit $(5)$. Let $V=\mathbb Z/5\mathbb Z$ and $F=0:V\to V$. Inverting either generator kills the same nonzero class $\bar1$ and all its multiples. Thus the maps on both opens are bijective maps of zero modules. Globally both the kernel and cokernel are $V$. Also take $G:V\to0$; the local pairs are exact but the original middle defect is $\bar1+\operatorname{im}F=\bar1$. Here the powers with positive exponent that kill the class lie in $(5)$ and their finite combinations cannot give $1$.

## The same tensor arrow in Chapter 9

In A2 put $R=\mathcal O_E$ and $Q=\Lambda/N_\Lambda$, where $N_\Lambda$ is the comap of the scalar restriction of $X$ to the original lattice. Fix the original test inclusion $i:U\hookrightarrow P$ and put $T_i=1_Q\otimes_R i$. At any cover member $r$, with $A=R[1/r]$, the Chapter 12 tensor comparison carries the localization of $T_i$ to $1_{Q_r}\otimes_A i_r$. For a generator $(q\otimes u)/r^k$, either path to the localized target takes it to $(q/r^k)\otimes(i(u)/1)$. Thus if local flatness of $Q_r$ over $A$ is supplied for every $r$ in a unit-ideal cover, preservation of injectivity for $i_r$ and this section's reflection give injectivity of the original $T_i$. The inherited tensor-inclusion criterion then gives flatness of $Q$. The local flatness premises in this cover test are inputs. [Localizing a tensor product](12-galois-representations-and-local-langlands.md#localizing-a-tensor-product) · [Original quotient and inclusion test](09-maximal-localization-detection.md#the-tensor-map-used-for-the-original-quotient)

**The pinned cover consumer [Lean, read].** Mathlib also applies this exact reflection theorem in `Module.flat_of_isLocalized_span`. Its general statement uses a tensor base $R$ and an acting $R$-algebra $S$. The set $s$ generates the unit ideal of $S$, and the hypothesis in line 91 is that each localized module is flat over the tensor base $R$. After rewriting the flatness criterion in lines 93–94, line 95 applies `injective_of_isLocalized_span` to the original tensor inclusion. Lines 96–97 use the right tensors of the same $S$-linear structure map in both slots. Line 98 then rewrites the induced arrow as the left tensor of the original inclusion by the localized module, still over $R$. The local hypothesis tests that arrow. The canonical wrapper in lines 100–103 uses `LocalizedModule.mkLinearMap` and tests flatness over $S$. In the above case $S=R$, flatness over $R[1/r]$ supplies flatness over $R$ for $Q_r$ by `flat_iff_of_isLocalization`. [Flat/Localization.lean:80–103][flatspan] · [Localization/BaseChange.lean:243–262][tensorproduction] · [Flat/Localization.lean:52–55][flat]

The fixed A2 route uses `Module.flat_of_isLocalized_maximal` and the same $T_i$. Its line 70 calls maximal-ideal detection, line 73 identifies the localized arrow via `IsLocalizedModule.map_lTensor`, and the Dedekind instance supplies the flatness test through the comparison of scalar rings. The A2 body `lretr_rho` forms $Q$ at lines 33–45 of `LretrCancel.lean`, adds finite presentation at line 46 for the subsequent projectivity step, and lifts the identity along its original quotient map `N.mkQ` at line 48. This section's cover test gives a conditional test of that same arrow. [Actual Flat call][flat] · [Fixed A2 source record](../sources/SOURCES.md#ch09-principal-cover-detection-sources)

## Sources and status
 The Stacks Project Authors give localization exactness in *Commutative Algebra*, Proposition 9.12 (printed p. 18), the finite module gluing sequence in Lemma 24.1 (p. 47), and maximal-ideal detection in Lemma 23.1 (pp. 44–45). Their finite gluing sequence concerns the diagonal restriction and overlap difference. The four proofs and examples here are [Expository], with author-level local R3 [Lean, read] for the specified Mathlib bodies. Sihan Su, Yongle Hu and Yi Song are credited in the exactness file, and Andrew Yang and David Swinarski in the submodule file. The pin is `0df444a360eaa60ab8c11dca51a86af692955474`. A2 is by Levent Alpöge with Claude, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. New independent reviews, Lean kernel replay and compiled `Main` reachability remain [Open]. [Stacks 00CS](https://stacks.math.columbia.edu/tag/00CS) · [Stacks 00EK](https://stacks.math.columbia.edu/tag/00EK) · [Stacks 00HN](https://stacks.math.columbia.edu/tag/00HN) · [Source ledger](../sources/SOURCES.md#ch09-principal-cover-detection-sources)

[subspan]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/LocalProperties/Submodule.lean#L153-L192
[maximal]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Ideal/Maximal.lean#L172-L179
[exactspan]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/LocalProperties/Exactness.lean#L127-L183
[locsub]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/LocalizedModule/Submodule.lean#L326-L369
[canonical]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/LocalProperties/Exactness.lean#L187-L214
[primed]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/LocalProperties/Submodule.lean#L194-L205
[flat]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/Localization.lean#L52-L78
[flatspan]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/Localization.lean#L80-L103
[tensorproduction]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Localization/BaseChange.lean#L243-L262
