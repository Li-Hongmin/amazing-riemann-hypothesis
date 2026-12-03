<a id="lebesgue-radon-nikodym-decomposition"></a>

# The Lebesgue–Radon–Nikodym decomposition

If the reference is length and the numerator places an extra mass $3$ at $1/2$, integrating a density against length cannot give mass to the singleton. For instance, the numerator $\rho(A)=\int_A(1+2x)\,dx+3\mathbf 1_A(1/2)$ on $[0,1]$ suggests the pair $3\delta_{1/2}$ and $1+2x$. We need to produce such a pair for general measures before choosing any shrinking family.

## Definitions and theorem

Fix a measurable space $(X,\mathcal A)$. The measures are nonnegative and equality of measures is tested on $\mathcal A$. For a measurable function $f:X\to[0,\infty]$, the measure $\mu.\mathrm{withDensity}(f)$ has value $\int_A f\,d\mu$ at each measurable $A$, where the integral uses the restriction $\mu|_A$. This is a measure by countable additivity of the integral over disjoint domains. It is absolutely continuous with respect to $\mu$ because every integral over a $\mu$-null set is zero. Write $\sigma\perp\mu$ when a measurable $N$ satisfies $\mu(N)=0$ and $\sigma(X\setminus N)=0$. We say $N$ carries $\sigma$. Mathlib's `MutuallySingular` uses the complement of $N$ as its witness.

A finite measure has finite mass on $X$. A $\sigma$-finite measure admits a countable cover of $X$ by measurable finite-mass sets. Mathlib starts with finite spanning sets, takes measurable hulls of equal mass, and takes successive finite unions to make the cover increasing. The hulls exist by the [minimum theorem](03-measurable-mass-envelope.md#measurable-mass-envelope). An s-finite measure is a countable sum of finite measures on the same space. A $\sigma$-finite measure is s-finite by disjointifying a cover and summing the restrictions. The summands in an s-finite measure may charge the same points repeatedly.

**Theorem [Lean, read].** For every measurable space, every s-finite $\rho$ and every $\sigma$-finite $\mu$, there exist a measure $\rho_s$ and a measurable $f:X\to[0,\infty]$ such that
$$
 \rho(A)=\rho_s(A)+\int_A f,d\mu\qquad(A\in\mathcal A),\qquad
 \rho_s\perp\mu .
$$
The singular measure and the density measure are unique whenever the displayed decomposition exists, without finiteness hypotheses. For $\sigma$-finite $\mu$ the density is unique $\mu$-almost everywhere, including among a.e. measurable candidates. This uniqueness takes the decomposition as a hypothesis and applies to arbitrary $\rho$.

## The construction when both measures are finite

### Lemma 1. Finite Hahn comparison

For finite measures $\alpha,\beta$ there is a measurable $P$ such that $\beta(B)\le\alpha(B)$ for every measurable $B\subseteq P$ and $\alpha(B)\le\beta(B)$ for every measurable $B\subseteq X\setminus P$.

**Proof.** Set $d(B)=\alpha(B)-\beta(B)$ in the reals and let $m$ be its supremum on measurable sets. The values are bounded above by $\alpha(X)$ and include zero. Choose measurable $E_j$ with $d(E_j)>m-2^{-j}$. For $j\le k$ put $F_{jk}=\bigcap_{i=j}^k E_i$. The identity
$$
 d(U\cap V)=d(U)+d(V)-d(U\cup V)
$$
follows from finite additivity on the disjoint parts. It gives $d(F_{jk})\ge m-\sum_{i=j}^{k}2^{-i}$ by induction: intersecting with $E_{k+1}$ costs at most $2^{-(k+1)}$ since $d(F_{jk}\cup E_{k+1})\le m$. The finite measures are continuous under decreasing and increasing measurable limits, so their finite real difference has the same property. First let $k\to\infty$ to obtain $d(\bigcap_{i\ge j}E_i)\ge m-2^{1-j}$. Then let $j\to\infty$ along the increasing tail intersections. Their union $P$ is measurable with $d(P)=m$. For measurable $B\subseteq P$, $m=d(P\setminus B)+d(B)$ gives $d(B)\ge0$. For measurable $B\subseteq X\setminus P$, $d(P\cup B)=m+d(B)\le m$ gives $d(B)\le0$. [Hahn.lean:44–170](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Hahn.lean#L44-L170)

### Lemma 2. A positive gain from a nonsingular residual

If $r,\mu$ are finite and $r$ is not singular with respect to $\mu$, there exist a finite $\varepsilon>0$ and a measurable $E$ with $\mu(E)>0$ such that $\varepsilon\mu(A\cap E)\le r(A\cap E)$ for every measurable $A$.

**Proof.** For each $n\ge0$ apply Lemma 1 to $r$ and $\mu/(n+1)$ and call its positive side $P_n$. For $D=\bigcap_n(X\setminus P_n)$, one has $0\le r(D)\le\mu(D)/(n+1)$ for every $n$. Finiteness of $\mu$ gives $r(D)=0$. If $\mu(X\setminus D)=0$, then $X\setminus D$ would witness singularity. Hence $\mu(\bigcup_n P_n)>0$, and some $P_n$ has positive mass by countable subadditivity. Its positive comparison on all measurable $A\cap P_n$ proves the claim for $\varepsilon=1/(n+1)$. [Lebesgue.lean:694–761](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L694-L761)

### Proof for finite numerator and reference

[From a function on measurable sets to a measure](03-measure-of-measurable.md#measure-of-measurable) proves the constructor used below for the density measure and the residual.

Let $\rho,\mu$ be finite. The admissible family, called `LebesgueDecomposition.measurableLE` with the reference as its first argument, consists of all measurable $g:X\to[0,\infty]$ with $\int_A g\,d\mu\le\rho(A)$ for every measurable $A$. It contains zero. If $g,h$ are admissible, split any $A$ at the measurable set $\{g\le h\}$, integrate $h$ on that side and $g$ on the other, and add the bounds. Therefore $\max(g,h)$ is admissible.

Let $m$ be the supremum of their integrals on $X$. It is finite since $m\le\rho(X)$. For each $n$ choose $g_n$ with integral greater than $m-2^{-n}$ in the finite real range. The Lean body invokes `exists_seq_tendsto_sSup` for the set of achievable integrals and chooses an admissible preimage for each term. The running maxima $h_n=\max_{k\le n}g_k$ are admissible, and $f=\sup_n h_n$ is measurable. Monotone convergence for every restriction $\mu|_A$ gives $\int_A f\,d\mu\le\rho(A)$. On $X$ the integrals of the $h_n$ are bounded by $m$ from above and by the integrals of the $g_n$ from below. Thus $\int_X f\,d\mu=m$. The measure $\tau=\mu.\mathrm{withDensity}(f)$ is dominated by $\rho$ and finite. [Lebesgue.lean:765–892](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L765-L892)

Define $r(A)=\rho(A)-\tau(A)$ on measurable sets. All differences are finite and nonnegative. For a disjoint sequence, the finite partial sums of differences are the differences of the finite partial sums. Both original series have finite totals, giving countable additivity upon passage to the limit. The empty set has mass zero. The construction gives $\rho=r+\tau$. Any measure $b$ satisfying $\rho\le b+\tau$ satisfies $r\le b$ by cancellation of the finite value $\tau(A)$ on each test set. Thus $r$ is the least such $b$, agreeing with the infimum that defines subtraction of measures. This explains `Measure.sub_apply` here: its producer builds the candidate using `Measure.ofMeasurable` and identifies it with that infimum. [Sub.lean:34–40,73–103](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Sub.lean#L73-L103)

If $r$ were not singular, it is finite by $r\le\rho$, so Lemma 2 yields $\varepsilon,E$. For every measurable $A$ the integral of $f+\varepsilon\mathbf 1_E$ is
$$
 \int_A f\,d\mu+\varepsilon\mu(A\cap E)
 \le\tau(A)+r(A\cap E)\le\rho(A).
$$
This is the same test as the source's sum of the bounds on $A\cap E$ and $A\setminus E$. The new function is measurable and admissible. Its integral on $X$ is $m+\varepsilon\mu(E)>m$ since $m<\infty$ and $\varepsilon\mu(E)>0$. The contradiction proves $r\perp\mu$ and finishes the finite construction. [Lebesgue.lean:893–933](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L893-L933)

## Restoring the original measures

[Disjoint finite restrictions and the Radon–Nikodym sum](03-sigma-finite-disjoint-restrictions.md#sigma-finite-disjoint-restrictions) gives the direct proof of the restriction identity and the precise finiteness requirements for its use here.

The instance first reduces the s-finite numerator to finite summands using `HaveLebesgueDecomposition.sfinite_of_isFiniteMeasure`. In the finite-numerator branch, the reference is still the original $\sigma$-finite measure. We prove that branch and then apply the s-finite sum.

**Finite numerator, $\sigma$-finite reference.** Let $W_n$ be the increasing measurable finite-mass spanning sets of $\mu$, and put $D_n=W_n\setminus\bigcup_{j<n}W_j$. These are measurable, pairwise disjoint and of finite $\mu$-mass, and they cover $X$ because each point has a first index of membership. Both measures are restricted on the same space $X$. The numerator $\rho_n=\rho|_{D_n}$ is finite because the numerator in this branch is finite. The reference $\mu_n=\mu|_{D_n}$ is finite by $\mu(D_n)<\infty$. Apply the finite theorem and choose its pair $s_n,g_n$ so that
$$
 \rho_n=s_n+\mu_n.\mathrm{withDensity}(g_n),\qquad s_n\perp\mu_n .
$$
Since $s_n\le\rho_n$, $s_n$ is carried by $D_n$. If $N_n$ is a measurable $\mu_n$-null carrier for $s_n$, then $N_n\cap D_n$ still carries $s_n$ and is $\mu$-null. The union of these intersections is a measurable $\mu$-null carrier for $s=\sum_n s_n$. This is the set calculation underlying the source's use of singularity with respect to the restrictions of $\mu$ to $D_n$ and its complement. [Lebesgue.lean:950–973](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L950-L973)

Set $f_n=g_n$ on $D_n$ and $0$ outside it, using the measurable indicator. Then for every measurable $A$,
$$
 \mu.\mathrm{withDensity}(f_n)(A)=\int_{A\cap D_n}g_n\,d\mu
 =\mu_n.\mathrm{withDensity}(g_n)(A).
$$
Put $f=\sum_n f_n$, measurable by monotone limits of the partial sums. The indicator identity uses only measurability of $D_n$. Monotone convergence and the disjoint cover now give, for all measurable $A$,
$$
 s(A)+\int_A f,d\mu
 =\sum_n\left(s_n(A)+\int_A f_n,d\mu\right)
 =\sum_n\rho(A\cap D_n)=\rho(A).
$$
The last equality exhausts the original numerator on $A$. All terms are extended nonnegative numbers. [Lebesgue.lean:974–982](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L974-L982)

**s-Finite numerator, same reference.** Choose the finite $q_k$ with $\rho=\sum_k q_k$ from `sfiniteSeq` and `sum_sfiniteSeq`. For each $k$, the branch just proved gives $q_k=s_k+\mu.\mathrm{withDensity}(u_k)$ with measurable $u_k$ and $s_k\perp\mu$. Set $\rho_s=\sum_k s_k$ and $f=\sum_k u_k$. The union of the countable collection of $\mu$-null carriers carries $\rho_s$ and is $\mu$-null. For every measurable $A$, monotone convergence gives
$$
 \rho_s(A)+\int_A f,d\mu
 =\sum_k\left(s_k(A)+\int_A u_k,d\mu\right)
 =\sum_k q_k(A)=\rho(A).
$$
The summands $q_k$ may overlap. Disjointness was used for the reference pieces within the finite-numerator branch. The function $f$ is measurable and can be infinite on a set of positive reference mass. [Lebesgue.lean:144–148](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L144-L148) · [Lebesgue.lean:935–953](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L935-L953)

## Uniqueness and the chosen pair

**The two measures.** Suppose $\rho=\sigma_i+\mu.\mathrm{withDensity}(f_i)$ for $i=1,2$, with the required singularity and measurability. Let $N$ be the union of the two $\mu$-null measurable carriers. On each measurable $A$, both density measures vanish on $A\cap N$ and both singular measures vanish on $A\setminus N$. Consequently
$$
 \sigma_i(A)=\rho(A\cap N),\qquad
 (\mu.\mathrm{withDensity}(f_i))(A)=\rho(A\setminus N).
$$
These equalities give uniqueness of the measures even when their values are infinite. An a.e. measurable density may be replaced by a measurable version, since a.e. equality preserves every set integral. [Singular part](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L391-L435) · [Density measure](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L514-L563)

**The function.** Under $\sigma$-finiteness of $\mu$, use measurable versions of two a.e. measurable functions $f,g$ with equal density measures. Cut with the increasing finite reference sets $W_n$ and take
$$
 H_n=W_n\cap\{g\le n\}\cap\{g+2^{-n}\le f\}.
$$
Here $\int_{H_n}g\,d\mu\le n\mu(H_n)<\infty$. The pointwise gap and equality of set integrals give
$$
 \int_{H_n}g\,d\mu+2^{-n}\mu(H_n)
 \le\int_{H_n}f\,d\mu=\int_{H_n}g\,d\mu.
$$
Finite cancellation gives $\mu(H_n)=0$. Every point with $g(x)<f(x)$ has finite $g(x)$, eventually belongs to $W_n$, and eventually meets both thresholds, including if $f(x)=\infty$. Hence $\{g<f\}$ is null. Interchanging the two functions gives equality a.e., and the converse follows by equality of integrals of a.e.-equal functions.

The Lean supplier proves each a.e. inequality directly, with a.e. measurability of the upper function. When the test set $H$ lacks measurability, it uses its finite-mass measurable hull $H^\sharp$. For each measurable $B$, split $H$ and $H^\sharp$ by $B$. The two sums are equal and finite, and the summands for $H$ are bounded by those for $H^\sharp$. Therefore $\mu(H\cap B)=\mu(H^\sharp\cap B)$, so the restrictions coincide. This permits the integral test on the measurable hull. The source bounds the smaller function on the cut and uses countably many null cuts. Applying this inequality in both directions supplies `withDensity_eq_iff_of_sigmaFinite`. [AEEqOfLIntegral.lean:52–120](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/AEEqOfLIntegral.lean#L52-L120) · [AEEqOfLIntegral.lean:205–209](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/AEEqOfLIntegral.lean#L205-L209)

**The library's pair.** The proposition `HaveLebesgueDecomposition` contains a single existential pair. When it holds, `singularPart` and `rnDeriv` take the two projections of the same `Classical.choose` witness, and `Classical.choose_spec` gives measurability, singularity and the sum identity. The definitions return zero in the other branch, so measurability and singularity hold unconditionally. The sum identity uses the existence class. The theorem above supplies it on the original $\rho,\mu$. Uniqueness identifies $\rho_s$ with $\rho.\mathrm{singularPart}(\mu)$ and $f$ with $\rho.\mathrm{rnDeriv}(\mu)$ a.e. The candidate decomposition $\mu.\mathrm{withDensity}(f)=0+\mu.\mathrm{withDensity}(f)$ then gives
$$
 (\mu.\mathrm{withDensity}(f)).\mathrm{rnDeriv}(\mu)=f\quad\mu\text{-a.e.}
$$
Its hypotheses are reference $\sigma$-finiteness and a.e. measurability of $f$, with a measurable specialization. This concludes the proof. [Lebesgue.lean:62–117](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L62-L117) · [Lebesgue.lean:565–592](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L565-L592)

## Calculations on the original spaces

### A continuous density and a singular atom

On Borel $[0,1]$ let $\mu$ be length and define
$$
 \rho(A)=\int_A(1+2x)\,d\mu(x)+3\mathbf 1_A(1/2).
$$
Both measures are finite. The density is $f(x)=1+2x$, the singular measure is $3\delta_{1/2}$, and $N=\{1/2\}$ is its $\mu$-null carrier. For every Borel $A$, the defining terms are precisely the two proposed measures on $A$. In particular $\rho([0,t])=t+t^2+3\mathbf 1_{[0,t]}(1/2)$ for $0\le t\le1$, and the two total masses are $2$ and $3$.

For a competing pair $(\sigma,g)$ with $\sigma$ carried by a Borel $\mu$-null set $M$, both density measures vanish on $M\cup N$. Hence on every Borel $A$, $\sigma(A)=\rho(A\cap(M\cup N))=3\mathbf 1_A(1/2)$. On $A\setminus(M\cup N)$ both singular measures vanish. Thus $\int_A g\,d\mu=\int_A f\,d\mu$ for all Borel $A$. On $\{g\ge f+1/k\}$, $k\ge1$, this equality and $f\le3$ give $(1/k)\mu\{g\ge f+1/k\}=0$ by finite cancellation. On $\{f\ge g+1/k\}$ the smaller function $g$ is bounded there by $3$ and the reverse estimate gives zero mass. The two countable families exhaust the strict inequalities, so $g=f$ a.e. In particular $f(1/2)$ may be replaced by any value, including $\infty$. The atom still has mass $3$.

### Countable atoms with infinite total mass

Let $X=\{a_n,b_n:n\ge1\}$ consist of distinct points with all subsets measurable. On the original space set
$$
 \mu(A)=\sum_{a_n\in A}1,\qquad
 \rho(A)=\sum_{a_n\in A}(1+2^{-n})+\sum_{b_n\in A}n .
$$
Each singleton has finite mass, so the two measures are $\sigma$-finite. Both total masses are infinite. The density at $a_n$ is $(1+2^{-n})/1$. Set $f(b_n)=0$ and $\rho_s(A)=\sum_{b_n\in A}n$. For every subset $A$, monotone convergence of the finite singleton sums gives $\int_A f\,d\mu=\sum_{a_n\in A}(1+2^{-n})$. This gives the original sum identity, including when one or both terms are infinite. The set $N=\{b_n:n\ge1\}$ carries $\rho_s$ and is $\mu$-null. On the finite piece $\{a_n,b_n\}$ the two respective masses are $1+2^{-n}$ and $n$.

In any competing decomposition the singular measure vanishes on each $a_n$ because $\mu\{a_n\}=1$. The density measure vanishes on each $b_n$ because $\mu\{b_n\}=0$. Testing at every singleton therefore forces $g(a_n)=1+2^{-n}$ and $\sigma\{b_n\}=n$. Countable additivity determines both measures on every subset. Every assignment of values to $g(b_n)$ is measurable and yields the same density measure.

To see the extra scope of s-finiteness on the same space, replace $\rho$ by $\widetilde\rho=\rho+\sum_{j\ge1}\delta_{a_1}$. The finite pair restrictions of $\rho$ and the repeated finite measures $\delta_{a_1}$ form one countable sum. Every set containing $a_1$ has infinite $\widetilde\rho$-mass, so no countable cover by sets of finite mass exists. The extra term is $0$ on sets omitting $a_1$ and $\infty$ on sets containing $a_1$. Replacing $f(a_1)$ by $\infty$ produces exactly these new masses with the same $\rho_s$. The singleton $\{a_1\}$ forces the new density to be infinite there, because its reference mass is $1$ and every competing singular part vanishes there. All other singleton tests carry over.

## Failure of the finite-mass hypotheses

**Reference s-finiteness alone.** On $X=\{p\}$ let $\mu=\sum_{j\ge1}\delta_p$, which is s-finite and gives the full space infinite mass. Its only null set is empty, so a singular part must be zero. For every density $g$, the empty set integral is zero. On $\{p\}$ the integral is zero if $g(p)=0$ and infinite if $g(p)>0$, by the scalar integral of a constant. Therefore the finite numerator $\delta_p$ has no decomposition: its singleton mass is $1$. For the numerator $\rho=\mu$ a decomposition exists, but the densities $1$ and $2$ yield the same density measure on both measurable sets. They differ on a set of positive mass. The two component measures remain unique.

**Without numerator s-finiteness.** On Borel $[0,1]$ let $\mu$ be length and let $\rho$ count all points, with value $\infty$ on every infinite set. Countable additivity follows by counting a disjoint union, with infinite cardinality giving an infinite sum. A finite measure charges at most countably many singletons: for each $k\ge1$ it can charge only finitely many with mass at least $1/k$. A countable sum of finite measures can thus charge only countably many singletons. The numerator here charges every singleton and fails s-finiteness. If a decomposition existed with singular part carried by a Borel $\mu$-null set $N$, choose $x\in[0,1]\setminus N$ using $\mu([0,1])=1$. On $\{x\}$ both components give zero, even if the density there is infinite, and $\rho\{x\}=1$. Existence fails with a finite reference.

## Return to the original measure ratio

At `Differentiation.lean:688` the numerator is the original $\rho$, the reference is the original $\mu$, and the family is the original $v$ for $\mu$. Local finiteness and second countability give $\sigma$-finiteness of both measures by a countable subcover of finite-mass neighborhoods. For the numerator this supplies s-finiteness. Both components are dominated by $\rho$ and inherit local finiteness. The decomposition above provides the identity at line 688 and the singularity at line 690. With $t=\mu.\mathrm{withDensity}(\rho.\mathrm{rnDeriv}(\mu))$, line 692 identifies $t.\mathrm{rnDeriv}(\mu)$ with the original density a.e. Line 694 uses $t\ll\mu$. Lines 695–700 consume the already proved singular and absolutely continuous limits on their common a.e. domain and substitute the same decomposition in the numerator. Line 672 uses the density identity in the absolutely continuous argument as well. [Original assembly](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Covering/Differentiation.lean#L669-L700)

If $\rho$ is itself $\sigma$-finite, then $f<\infty$ $\mu$-a.e. on $X$. On each finite-$\rho$ spanning set the integral of $f$ is bounded by the set's finite $\rho$-mass, so the infinite level there is $\mu$-null. The countable cover exhausts that level. A measurable change on a $\mu$-null set may still assign the value $\infty$ there. [Lebesgue.lean:362–390](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L362-L390)

**Sources and scope.** Hunter's *Measure Theory*, UC Davis Chapter 6, release listed July 2011, gives the finite positive-gain lemma on printed p. 75 and the maximum argument and $\sigma$-finite signed extension in Theorem 6.27 on pp. 75–77. The pinned instance here takes a nonnegative s-finite numerator. Kexing Ying is credited in the decomposition file, Johannes Hölzl and Loic Simon in the unsigned Hahn file, and Sébastien Gouëzel in the differentiation file. The English proof and calculations are the book's exposition. Their source correspondence has author-level [Lean, read] status. Independent review of this exposition, pinned kernel replay and compiled reachability from `Main` are [Open]. [Hunter, Chapter 6](https://www.math.ucdavis.edu/~hunter/measure_theory/measure_notes_ch6.pdf)

[Declaration and consumer map](../sources/SOURCES.md#ch03-lebesgue-radon-nikodym-sources) · [Chapter 3 measure ratios](03-landau-window-criterion.md#vitali-radon-nikodym-ratio)

[Continue to finite signed measures](03-finite-signed-measures-hahn-jordan-variation.md#finite-signed-measures-hahn-jordan-variation) for the Hahn partition, the unique Jordan pair and the two formulas for total variation.
