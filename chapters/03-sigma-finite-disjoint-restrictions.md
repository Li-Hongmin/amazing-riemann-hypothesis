<a id="sigma-finite-disjoint-restrictions"></a>

# Disjoint finite restrictions and the Radon–Nikodym sum

A countable cover by finite-mass sets lets us work on a space of infinite total mass. If the sets overlap, summing the restrictions counts some points more than once. A disjoint cover assigns each point to its first covering set. In the [Lebesgue–Radon–Nikodym decomposition][rn], the reference measure supplies that cover, and the last sum must recover the original numerator on every measurable test set.

## Two examples

**Blocks of the real line.** Let $\lambda$ be Borel length on $\mathbb R$. Use the finite-mass interval cover from the [interval covering and local finiteness section][intervals]. A convenient choice here is $W_n=[-(n+1),n+1)$ for $n\ge0$, with $\lambda(W_n)=2(n+1)$. Its first-entry blocks are $D_0=[-1,1)$ and $D_n=[-n-1,-n)\cup[n,n+1)$ for $n\ge1$. Each block has length $2$. On $A=[-5/2,3/2)$ the first three restrictions give $2$, $3/2$ and $1/2$, and all later terms are zero. Their sum is $4$. For $A=\{0\}$ every length is zero. For $A=\mathbb R$ the sum of the block lengths is $\infty$.

On the same blocks, take the finite numerator $\rho=3\lambda|_{[-5/2,3/2)}+2\delta_0$, where $\delta_0$ is the unit point mass at zero. Its restrictions on the interval test above have masses $8$, $9/2$ and $3/2$, for a total of $14$. The local singular part is $2\delta_0$ in the first block and zero elsewhere. The local density in each block can be taken as $3$ on that block's intersection with $[-5/2,3/2)$ and zero elsewhere. After extension by zero and summation the density is $3$ on $[-5/2,3/2)$ and zero elsewhere. For every Borel $B$ the reconstructed value is $2\delta_0(B)+3\lambda(B\cap[-5/2,3/2))=\rho(B)$. The test $B=\{0\}$ has numerator mass $2$ and density mass zero. [Expository] [Earlier interval length and cover inputs][intervals]

**One atom of infinite mass.** Give $X=\{p\}$ all its subsets as measurable sets. For $n\ge0$ put $q_n=\delta_p$. Each $q_n(X)=1$, and the sum $\rho=\sum_n q_n$ gives $\rho(\varnothing)=0$ and $\rho(\{p\})=\infty$. Thus $\rho$ is s-finite. Every cover contains a set containing $p$, and that set has $\rho$-mass $\infty$. In a disjoint cover exactly one block contains $p$, so the corresponding restriction of $\rho$ has infinite total mass. A countable sum of finite restrictions on a disjoint partition is therefore impossible. With reference $\mu=\delta_p$, each $q_n$ has density $1$ and zero singular part. The sum has density $\infty$ at $p$ and zero singular part. Integration over $\varnothing$ gives zero and integration over $\{p\}$ gives $\infty$, recovering both values of the same $\rho$. [Expository] [The finite-summand branch][rn]

## Definitions and the same partition theorem

On a measurable space $(X,\mathcal A)$, write $\theta|_D$ for restriction of $\theta$ to $D$, as a measure on $(X,\mathcal A)$. For measurable $A$ and $D$ it evaluates to $\theta(A\cap D)$. A measure is finite when its value on $X$ is finite. It is $\sigma$-finite when $X$ has a countable measurable cover of finite mass. It is **s-finite** when it is a countable sum of finite measures on $(X,\mathcal A)$. To evaluate such a sum, sum the values on the same measurable test set. All masses and series here lie in $[0,\infty]$. [Lean, read] [Restriction evaluation][restrict-eval] · [Measure sum][sum] · [Finiteness classes][sfinite-def]

**Theorem.** Fix a measurable space $(X,\mathcal A)$. For each $\sigma$-finite reference measure $\mu$ there exists one sequence $(D_n)_{n\ge0}$ of measurable sets with $D_i\cap D_j=\varnothing$ for $i\ne j$, $\bigcup_n D_n=X$, and $\mu(D_n)<\infty$ for every $n$. For this same sequence, **every** measure $\rho$ on $(X,\mathcal A)$ satisfies

$\displaystyle \sum_{n\ge0}\rho|_{D_n}=\rho,\qquad \forall A\in\mathcal A,\quad \sum_{n\ge0}\rho(A\cap D_n)=\rho(A).$

Each reference restriction is finite, with $(\mu|_{D_n})(X)=\mu(D_n)\le\mu(W_n)<\infty$ for the chosen spanning set $W_n$. If $\rho$ is finite then $(\rho|_{D_n})(X)\le\rho(X)$ for every $n$. In particular, using $\rho=\mu$ gives s-finiteness of every $\sigma$-finite measure. Conversely, the existence of a countable measurable partition with all restrictions of $\mu$ finite gives $\sigma$-finiteness directly. [Lean, read] [SFinite.lean:188–198][same-partition] · [Finite restriction][finite-restrict]

## Restriction to a disjoint union

**Lemma.** Let $(D_i)_{i\in I}$ be a countable family of pairwise disjoint measurable sets, let $U=\bigcup_i D_i$, and let $\rho$ be any measure. Then $\rho|_U=\sum_i \rho|_{D_i}$ on $(X,\mathcal A)$. [Lean, read] [Restrict.lean:301–312,520–526][restrict-cut]

**Proof.** Fix an arbitrary $A\in\mathcal A$. The cuts $A\cap D_i$ are measurable, inherit pairwise disjointness, and have union $A\cap U$. Restriction evaluation, countable additivity on these cuts and evaluation of the sum give

$\displaystyle (\rho|_U)(A)=\rho(A\cap U)=\sum_i\rho(A\cap D_i)=\left(\sum_i\rho|_{D_i}\right)(A).$

The measurable-set extensionality theorem gives equality of the two measures. In the fixed proof, `restrict_iUnion` passes to `restrict_iUnion_ae`, which uses `Measure.ext` on $A$ and applies `sum_apply` and `restrict_iUnion_apply_ae`. The last lemma distributes intersection over the union and calls `measure_iUnion₀`. Genuine measurability and disjointness supply the null-measurability and a.e.-disjointness hypotheses of that call. Extensionality uses agreement on measurable sets to identify the canonical outer values as well, via trimming. [Lean, read] [Evaluation on cuts][restrict-cut] · [Measure equality][restrict-ext] · [Extensionality and trimming][measure-ext]

Every term is nonnegative. If $\rho(A\cap U)=0$, every cut has mass zero, and conversely. If $\rho(A\cap U)=\infty$, the sum is $\infty$. This includes a single infinite cut and the case when every cut is finite but finite partial sums are unbounded. For a countable family the sum is the supremum over sums of finite subfamilies. No subtraction or cancellation occurs.

## Proof of the partition theorem

Take $W_n=\mathrm{spanningSets}(\mu,n)$ from [the measurable envelope and its original spanning-set application][hull]. That construction supplies one increasing sequence of measurable sets covering $X$, with $\mu(W_n)<\infty$ for every $n$. Its finite-mass bounds are those of the reference. Put

$\displaystyle D_n=W_n\setminus\bigcup_{j<n}W_j.$

The sets are measurable. For $i<j$, membership in $D_i$ implies membership in $W_i$, which is excluded by $D_j$. Each $x\in X$ belongs to the block at the least index of a $W_n$ containing it. Hence the blocks cover $X$. Monotonicity gives $\mu(D_n)\le\mu(W_n)<\infty$. Restriction evaluation on $X$ gives the claimed finite bounds for both measures, with finiteness of $\rho$ used only for its bound. The same blocks have now been chosen independently of $\rho$ and $A$. They can be empty. For an increasing sequence, $D_0=W_0$ and $D_{n+1}=W_{n+1}\setminus W_n$. [Lean, read] [Set disjointification][disjointed] · [Spanning-set inputs][spanning]

Apply the lemma to this sequence and any $\rho$. Since the union is $X$, restriction to it equals $\rho$. In `sum_restrict_disjointed_spanningSets`, lines 190–192 first rewrite the sum backwards by `restrict_iUnion` and then use `iUnion_disjointed`, `iUnion_spanningSets` and `restrict_univ`. Lines 194–198 specialize the identity to the reference itself. The finite-mass facts for its blocks supply finite restrictions, and this very sequence of restrictions witnesses `SFinite`. Lean's field records the original measure equal to the sum, so the instance uses the symmetry of the sum identity. [Lean, read] [SFinite.lean:188–198][same-partition]

## The last step of Lebesgue–Radon–Nikodym

In the book's notation $\rho$ is the numerator and $\mu$ the reference. In `Lebesgue.lean` these are named `μ` and `ν`, respectively. In the finite-numerator branch, use the theorem's single sequence $D_n=\mathrm{disjointed}(\mathrm{spanningSets}(\mu),n)$ for both measures. Write $\rho_n=\rho|_{D_n}$ and $\mu_n=\mu|_{D_n}$. Finiteness of $\rho$ and the block bounds for $\mu$ supply the two local finite measures. The [finite decomposition theorem][rn-finite] supplies the selected pair $(s_n,g_n)$ with $\rho_n=s_n+\mu_n.\mathrm{withDensity}(g_n)$ and $s_n\perp\mu_n$. Here $\eta.\mathrm{withDensity}(g)(A)=\int_A g\,d\eta$ for measurable $A$, with a nonnegative integral. The [original carrier argument][rn-glue] makes $\sum_n s_n$ singular to $\mu$ by using the union of the local null carriers intersected with their own $D_n$. [Lean, read] [Lebesgue.lean:950–973][lean-rn]

Let $f_n$ equal $g_n$ on $D_n$ and zero on its complement. For each measurable $A$, the indicator identity gives $\int_A f_n\,d\mu=\int_A g_n\,d\mu_n$. The function $f=\sum_n f_n$ is measurable as a monotone limit of measurable partial sums. On the same arbitrary $A$, the addition and sum of measures and monotone convergence give

$\displaystyle \left(\sum_n s_n\right)(A)+\int_A f\,d\mu=\sum_n\left(s_n(A)+\int_A f_n\,d\mu\right)=\sum_n\rho(A\cap D_n)=\rho(A).$

The last step is precisely the partition theorem on the original numerator of this branch. At lines 977–978 Lean moves the sum of densities into a sum of measures and joins the two measure sums. Lines 979–980 use the indicator identity and the finite decomposition on the original restrictions. Line 981 invokes `sum_restrict_disjointed_spanningSets` on those restrictions. The existential witness at line 982 is the singular sum and the measurable summed density. The proof works for zero and infinite values, including an infinite density on a null set whose integral there is zero. [Lean, read] [Indicator and density sum][density] · [Adding measure sums][add-sums] · [Lebesgue.lean:974–982][lean-rn]

For a general s-finite numerator $\rho$, the outer step at lines 952–953 takes one sequence of finite measures $q_k$ summing to $\rho$. Each finite problem uses the same reference $\mu$ and its cover $(D_n)$. Use the finite-numerator branch for each $q_k$, giving $q_k=t_k+\mu.\mathrm{withDensity}(u_k)$ with $t_k\perp\mu$. The countable union of their measurable $\mu$-null carriers carries $\sum_k t_k$. For every measurable $A$, summing the component identities and applying monotone convergence gives $(\sum_k t_k)(A)+\int_A\sum_k u_k\,d\mu=\sum_k q_k(A)=\rho(A)$. The $q_k$ can charge the same point, as on the infinite atom. Their sum recovers the original numerator. [Lean, read] [S-finite choice and equality][sfinite-def] · [Outer reduction][lean-rn-outer] · [Summing decompositions][sum-left]

## What the hypotheses control

On the unit point mass on $\{p\}$, two copies of the whole measurable space give two restrictions of mass $1$ and a union of mass $1$. The sum gives mass $2$. This detects deletion of disjointness. A cover missing $p$ gives sum zero even if its sets are measurable and disjoint. The lemma still recovers the restriction to their union. The hypothesis of a full cover is what gives the original measure for every numerator. [Expository]

For the measurability condition, use $X=\{a,b\}$ with only $\varnothing$ and $X$ measurable and give $X$ mass $1$. By the [canonical outer value calculation][constructor], each singleton has outer mass $1$. The arbitrary-set restriction to each singleton has value $1$ on the measurable test $X$. The singletons are disjoint and cover $X$, yet the sum of their restrictions assigns $2$ to $X$. The fixed lemma also permits null-measurable a.e.-disjoint pieces. The two singleton pieces here have no measurable representative modulo a null set. [Expository] [Restriction evaluation][restrict-eval] · [A.e. version][restrict-ext]

The infinite atom shows why reference s-finiteness alone cannot supply finite reference blocks. It can even break decomposition existence with a finite numerator. Keep $X=\{p\}$, use $\mu=\sum_n\delta_p$ as reference and $\rho=\delta_p$ as numerator. The only $\mu$-null measurable carrier is $\varnothing$, forcing the singular part to vanish. A density zero at $p$ gives mass zero there. Any positive density at $p$ gives infinite mass, seen by bounding it below by a finite positive constant. Neither gives the numerator mass $1$. [Expository] [Original deletion example][rn-boundary]

## Sources and reading scope

Vákár and Ong, *On S-Finite Measures and Kernels*, arXiv v2, §3, pp. 8–9, give the countable finite-summand definition and the disjoint finite-mass cover for $\sigma$-finite measures. Their kernel setting distinguishes uniformity conditions. Here all measures and restrictions live on a single measurable space. [Paper] [arXiv:1810.01837][vakar]

The production bodies for the restriction sum, the $\sigma$-finite to s-finite instance and the terminal RN consumer have author-level local R3 [Lean, read] at the fixed Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, pinned by [A2][a2]. The measure constructor, envelope, spanning sets and finite decomposition are used at their original interfaces. Countable additivity, the general nonnegative sum and integral machinery, and the finite-summand choice are named inputs. Independent review of this section, fixed Lean kernel replay and compiled reachability from A2's `Main` remain [Open]. [Declaration and reading record][sources]

[intervals]: 03-real-order-interval-compactness.md#return-to-interval-length-and-local-finiteness
[hull]: 03-measurable-mass-envelope.md#the-original-radonnikodym-calls
[rn]: 03-lebesgue-radon-nikodym-decomposition.md#lebesgue-radon-nikodym-decomposition
[rn-finite]: 03-lebesgue-radon-nikodym-decomposition.md#the-construction-when-both-measures-are-finite
[rn-glue]: 03-lebesgue-radon-nikodym-decomposition.md#restoring-the-original-measures
[rn-boundary]: 03-lebesgue-radon-nikodym-decomposition.md#failure-of-the-finite-mass-hypotheses
[constructor]: 03-measure-of-measurable.md#what-the-hypotheses-control
[a2]: ../sources/SOURCES.md#a2
[sources]: ../sources/SOURCES.md#chapter-3-sigma-finite-disjoint-restrictions-sources
[vakar]: https://arxiv.org/abs/1810.01837v2
[restrict-eval]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Restrict.lean#L64-L74
[sum]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/MeasureSpace.lean#L1299-L1312
[sfinite-def]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean#L26-L46
[same-partition]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean#L188-L198
[finite-restrict]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Typeclasses/Finite.lean#L30-L54
[restrict-cut]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Restrict.lean#L301-L312
[restrict-ext]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Restrict.lean#L520-L526
[measure-ext]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean#L142-L148
[disjointed]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Order/Disjointed.lean#L308-L333
[spanning]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean#L95-L143
[lean-rn]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L950-L982
[lean-rn-outer]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L935-L953
[sum-left]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L144-L148
[density]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/WithDensity.lean#L184-L196
[add-sums]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/MeasureSpace.lean#L1410-L1414
