<a id="finite-signed-measures-hahn-jordan-variation"></a>

# Finite signed measures: Hahn–Jordan decomposition and total variation

## Motivation and first examples

A real integrand can contribute positive mass on one part of a region and negative mass on another. To tell cancellation from absence of mass, test the region on smaller measurable sets. On $[0,1]$ with length $dx$, the integral of $x-\tfrac12$ over the whole interval is zero. The right half contributes $\tfrac18$, and the left half contributes $-\tfrac18$. The whole interval has total variation $\tfrac14$. Likewise, two atoms of weights $2$ and $-2$ form a pair with signed mass zero and total variation $4$. A third point of weight zero can go on either side of a Hahn partition.

The preceding [Lebesgue–Radon–Nikodym decomposition](03-lebesgue-radon-nikodym-decomposition.md#lebesgue-radon-nikodym-decomposition) splits a **nonnegative** numerator as $\rho=\rho_s+\rho_a$ relative to a reference $\mu$. Here $\rho_s\perp\mu$ and $\rho_a\ll\mu$, so the two components are also mutually singular. The [ratio theorem](03-landau-window-criterion.md#vitali-radon-nikodym-ratio) identifies the density of $\rho_a$ using the original shrinking family. In the Hahn–Jordan problem we begin with a **signed** measure $\nu$ and recover its intrinsic difference $\nu^+-\nu^-$, with $\nu^+\perp\nu^-$. The reference measure determines the first division. The signs of $\nu$ on measurable subsets determine the second.

## Definitions

Let $(X,\mathcal A)$ be an arbitrary measurable space. A **finite real signed measure** is a function $\nu:\mathcal A\to\mathbb R$ with $\nu(\varnothing)=0$ and
$$
 \nu\left(\bigcup_{n\ge0}A_n\right)=\sum_{n\ge0}\nu(A_n)
$$
for every disjoint sequence in $\mathcal A$. The disjoint series is absolutely convergent. Indeed, the same axiom applied to the subsequences with positive and negative terms shows that each of the two sums of magnitudes is finite. Finiteness of the total variation will follow from the construction below.

A measurable set $P$ is **positive** if $\nu(B)\ge0$ for every measurable $B\subseteq P$. A measurable set $N$ is **negative** if $\nu(B)\le0$ for every measurable $B\subseteq N$. A **Hahn partition** is a positive $P$ and a negative $N$ with $X=P\sqcup N$. A measurable set $D$ is **null for $\nu$** if $\nu(B)=0$ for every measurable $B\subseteq D$. A positive measure $\alpha$ is **carried by** $P$ if $\alpha(X\setminus P)=0$. Two positive measures are **mutually singular** if they are carried by complementary measurable sets. We use “positive measure” to include the zero measure.

## Lemma 1. A set of negative mass contains a negative set of negative mass

**Proof.** Let $E$ be measurable with $\nu(E)<0$. Starting with $R_0=E$, stop if $R_n$ is negative. Otherwise there is a measurable $C\subseteq R_n$ of positive mass. Since $1/(k+1)\to0$, there is a least integer $k_n\ge0$ such that a measurable subset of $R_n$ has mass strictly above $1/(k_n+1)$. Choose such a set $C_n$ and let $R_{n+1}=R_n\setminus C_n$. The removed sets are measurable, pairwise disjoint and of positive mass.

If the construction stops at $n$, then $\nu(R_n)=\nu(E)-\sum_{j<n}\nu(C_j)\le\nu(E)<0$, and $R_n$ is the required negative set. Otherwise put $R=E\setminus\bigcup_{n\ge0}C_n$. Countable additivity gives
$$
 \nu(R)=\nu(E)-\sum_{n\ge0}\nu(C_n)\le\nu(E)<0.
$$
The positive series is finite, so $\nu(C_n)\to0$. If a measurable $B\subseteq R$ had $\nu(B)>0$, choose $k$ with $1/(k+1)<\nu(B)$. The set $B$ is contained in every $R_n$, so minimality gives $k_n\le k$ for all $n$. Then every removed set has $\nu(C_n)>1/(k_n+1)\ge1/(k+1)$, contradicting convergence to zero. Thus $R$ is negative. [Pinned signed Hahn proof][hahn-extract]

## Theorem 2. A Hahn partition exists

**Proof.** Countable unions of measurable negative sets are negative. Given negative sets $N_j$ and a measurable $B\subseteq\bigcup_j N_j$, partition $B$ into the measurable disjoint sets
$$
 B_j=B\cap\left(N_j\setminus\bigcup_{i<j}N_i\right).
$$
Each term $\nu(B_j)$ is nonpositive, so $\nu(B)=\sum_j\nu(B_j)\le0$. Also, if measurable $D$ lies in a negative set $N$, then $\nu(N)=\nu(D)+\nu(N\setminus D)\le\nu(D)$.

The set of masses of measurable negative sets contains zero and is bounded below. Otherwise choose negative $N_j$ with $\nu(N_j)<-j$. Their union is negative and has mass at most $\nu(N_j)$ for every $j$, impossible for a real set value. Let $m$ be the infimum of these masses. Choose negative $N_j$ with masses tending to $m$, and let $N=\bigcup_j N_j$. Since $m\le\nu(N)\le\nu(N_j)$ for every $j$, we have $\nu(N)=m$.

Put $P=X\setminus N$. If $P$ contained measurable $E$ with $\nu(E)<0$, Lemma 1 would give a measurable negative $D\subseteq E$ with $\nu(D)<0$. The negative set $N\sqcup D$ would have mass $m+\nu(D)<m$. Thus $P$ is positive, and $X=P\sqcup N$ is a Hahn partition. [Pinned Hahn assembly][hahn-main]

## Theorem 3. The Jordan pair exists and is unique

**Existence.** Given a Hahn partition $X=P\sqcup N$, for each $A\in\mathcal A$ put
$$
 \nu^+(A)=\nu(A\cap P),\qquad
 \nu^-(A)=-\nu(A\cap N).
$$
Both are nonnegative, vanish at the empty set and are countably additive, by intersecting any disjoint sequence with the respective side and applying the signed measure axiom. Their masses on $X$ are the finite numbers $\nu(P)$ and $-\nu(N)$. The positive part is carried by $P$ and the negative part by $N$, so they are mutually singular. Finite additivity on $A=(A\cap P)\sqcup(A\cap N)$ proves $\nu(A)=\nu^+(A)-\nu^-(A)$ for every measurable $A$. [Pinned construction and reconstruction][jordan-build]

**Independence of the Hahn partition.** For another Hahn partition $X=P'\sqcup N'$, each measurable subset of $P\setminus P'$ lies in both $P$ and $N'$ and therefore has signed mass zero. Every measurable subset of $P'\setminus P$ likewise lies in $P'$ and $N$ and has mass zero. Splitting a measurable subset of $P\triangle P'$ into these two pieces shows that it too has mass zero. The negative sides have the same symmetric difference. For every $A$, deleting $A\cap(P\setminus P')$ and $A\cap(P'\setminus P)$ leaves the common set $A\cap P\cap P'$, so $\nu(A\cap P)=\nu(A\cap P')$. The same comparison holds on the negative sides. [Pinned Hahn comparison][hahn-null] · [Pinned restriction equality][jordan-null]

**Uniqueness among singular pairs.** Suppose $\nu=\alpha-\beta$ for finite positive measures $\alpha,\beta$ carried by complementary measurable sets $Q,X\setminus Q$, respectively. On every measurable subset of $Q$, $\nu$ equals $\alpha$, and on every measurable subset of $X\setminus Q$, $\nu$ equals $-\beta$. Thus these two sets form a Hahn partition, and the formulas above recover $\alpha(A)=\nu(A\cap Q)$ and $\beta(A)=-\nu(A\cap(X\setminus Q))$. Independence now gives $(\alpha,\beta)=(\nu^+,\nu^-)$. In particular, reconstructing a signed measure and decomposing it again returns the original singular pair. Singularity is essential. For any finite positive $\gamma$, the pair $(\nu^++\gamma,\nu^-+\gamma)$ has the same difference. [Pinned singular witness][jordan-carrier] · [Pinned injectivity][jordan-unique]

## Theorem 4. Total variation counts both signs

Define the finite positive measure $|\nu|=\nu^++\nu^-$. For every $A\in\mathcal A$,
$$
 |\nu|(A)=\sup_{\substack{A=\bigsqcup_{i=1}^m A_i\\A_i\in\mathcal A,\ m\ \mathrm{finite}}}
               \sum_{i=1}^m|\nu(A_i)|.
$$
Empty pieces may be omitted, with the empty partition available for $A=\varnothing$.

**Proof.** For a measurable $B$, the difference formula gives $|\nu(B)|\le\nu^+(B)+\nu^-(B)=|\nu|(B)$. Sum over any finite measurable partition of $A$ and use finite additivity of $|\nu|$ for the upper bound. The partition by $A\cap P$ and $A\cap N$ achieves equality, since their absolute signed masses are exactly $\nu^+(A)$ and $\nu^-(A)$, respectively. This uses the same Hahn partition on every $A$. It also shows that $|\nu|$ is the least positive measure dominating $|\nu(B)|$ on every measurable $B$. Apply any such domination to the two Hahn pieces of $A$ and add. [Pinned total variation][variation-def] · [Pinned equivalence with partition variation][variation-eq]

**Null sets and uniqueness of the Hahn sets.** If $|\nu|(D)=0$, then for every measurable $B\subseteq D$ we have $|\nu(B)|\le|\nu|(B)\le|\nu|(D)=0$. Conversely, if $\nu$ vanishes on all these $B$, the Hahn pieces $D\cap P$ and $D\cap N$ have mass zero, and their absolute masses sum to $|\nu|(D)$. This is also equivalent to $\nu^+(D)=\nu^-(D)=0$. Thus any two positive Hahn sides satisfy $|\nu|(P\triangle P')=0$, and the same holds for the negative sides. Conversely, if a measurable $Q$ satisfies $|\nu|(P\triangle Q)=0$, every measurable $B\subseteq Q$ has $\nu(B)=\nu(B\cap P)\ge0$, since $B\setminus P$ is null. Every measurable $B\subseteq X\setminus Q$ has $\nu(B)=\nu(B\cap N)\le0$, since $B\cap P$ is null. Hence $Q,X\setminus Q$ is a Hahn partition. The equation $\nu(D)=0$ alone says $\nu^+(D)=\nu^-(D)$, which permits both to be strictly positive. [Pinned subset-null criterion][variation-null]

## Theorem 5. Bounded measurable tests attain the variation

For a bounded measurable real function $f$ define
$$
 \int_A f\,d\nu=\int_A f\,d\nu^+-\int_A f\,d\nu^- .
$$
Both integrals are finite by boundedness and finiteness of the parts. The test $f=1$ gives $\nu(A)$. With the bound imposed pointwise on $A$, we have
$$
 |\nu|(A)
   =\sup_{\substack{f:X\to\mathbb R\ \mathrm{bounded,\ measurable}\\ |f|\le1\ \mathrm{on}\ A}}
        \int_A f\,d\nu
   =\sup_{\substack{f:X\to\mathbb R\ \mathrm{bounded,\ measurable}\\ |f|\le1\ \mathrm{on}\ A}}
        \left|\int_A f\,d\nu\right|.
$$
For $A=X$ this gives the dual formula for the total mass $|\nu|(X)$.

**Proof.** Fix one Hahn partition and define $\sigma=\mathbf 1_P-\mathbf 1_N$. This is measurable and takes values in $\{1,-1\}$. For each bounded measurable $f$,
$$
 \int_A f\,d\nu=\int_A f\sigma\,d|\nu|.
$$
Indeed, integrate $f\sigma$ against $\nu^++\nu^-$. The first measure is carried by $P$, where $\sigma=1$, and the second by $N$, where $\sigma=-1$. Hence
$$
 \left|\int_A f\,d\nu\right|\le\int_A |f|\,d|\nu|\le|\nu|(A)
$$
under the test bound. The same function $f=\sigma$ achieves both suprema for every $A$, since $\sigma^2=1$. If the tests on $X$ are required to vanish off $A$, use $f=\mathbf 1_A\sigma$ and integrate over $X$. An a.e. bound with respect to $|\nu|$ gives the same proof. In the partition formula the two pieces are the level sets of this same $\sigma$ intersected with $A$.

## Two calculations

### 1. Density $x-\tfrac12$ on the unit interval

For Borel $A\subseteq[0,1]$ put $\nu(A)=\int_A(x-\tfrac12)\,dx$. Splitting the bounded density on the two halves gives a finite signed measure by countable additivity of the two ordinary integrals. Choose $P=[\tfrac12,1]$ and $N=[0,\tfrac12)$. The density has the required sign on each side, so for every Borel $A$,
$$
 \begin{aligned}
 \nu^+(A)&=\int_{A\cap[\frac12,1]}(x-\tfrac12)\,dx,&
 \nu^-(A)&=\int_{A\cap[0,\frac12)}(\tfrac12-x)\,dx,\\
 |\nu|(A)&=\int_A |x-\tfrac12|\,dx .
 \end{aligned}
$$
With $u_+=\max(u,0)$, direct integration gives for $0\le a\le b\le1$,
$$
 \begin{aligned}
 \nu([a,b]) &= \tfrac12(b-a)(a+b-1),\\
 \nu^+([a,b]) &= \tfrac12\left((b-\tfrac12)_+^2-(a-\tfrac12)_+^2\right),\\
 \nu^-([a,b]) &= \tfrac12\left((\tfrac12-a)_+^2-(\tfrac12-b)_+^2\right).
 \end{aligned}
$$
The last two formulas use the antiderivatives of the clipped linear functions. They give $\nu^+([0,1])=\nu^-([0,1])=\tfrac18$, so $\nu([0,1])=0$ while $|\nu|([0,1])=\tfrac14$. The cut at $\tfrac12$ attains $\tfrac18+\tfrac18$ in the partition formula. With $\sigma=1$ on the right and $\sigma=-1$ on the left, $\int_0^1\sigma(x)(x-\tfrac12)\,dx=\tfrac14$. Moving the midpoint to the negative side changes $\sigma$ there and preserves both parts, since the point has zero variation.

Both Jordan parts are absolutely continuous with respect to length. By the preceding positive-measure RN decomposition, each has zero singular part relative to length, even though they are singular **to each other**. For $0<x<1$ and $0<r<\min(x,1-x)$, the first interval formula gives $\nu([x-r,x+r])/(2r)=x-\tfrac12$. In the setting of the preceding ratio theorem, we may apply that theorem separately to the two finite positive numerators $\nu^+,\nu^-$. On the common full-measure set, the denominators are eventually positive and finite and the two RN densities are finite. Subtracting the real limits gives the difference of those densities as the limit of the signed ratio along the same family. [Positive-measure ratio theorem](03-landau-window-criterion.md#vitali-radon-nikodym-ratio)

### 2. Opposite atoms and a zero atom

On $X=\{p,n,z\}$ with all subsets measurable, take $\nu=2\delta_p-2\delta_n$. The Hahn partitions are
$$
 (\{p,z\},\{n\})\qquad\text{and}\qquad(\{p\},\{n,z\}).
$$
The singletons of nonzero mass force $p$ to the positive side and $n$ to the negative side. Every subset of each indicated side has the required inequality, and $z$ has no mass. Both partitions give $\nu^+=2\delta_p$ and $\nu^-=2\delta_n$, hence $|\nu|=2\delta_p+2\delta_n$. Their positive sides differ by $\{z\}$ of variation zero. On $A=\{p,n\}$, the one-piece partition gives $|\nu(A)|=0$. The two-singleton partition gives $2+2=4$, and the test with $\sigma(p)=1$, $\sigma(n)=-1$ gives $\int_A\sigma\,d\nu=2\cdot1+(-2)\cdot(-1)=4$. Either value at $z$ works for the same calculation over $X$. The set $A$ has signed mass zero, but $\{p\}\subseteq A$ has signed mass $2$.

## Scope and sources

The conclusions hold on the original sigma algebra, with no topology, completeness, reference measure or covering hypothesis. The real-valued countable additivity assumption supplies finite values for the Hahn infimum argument and yields finite Jordan parts. To see the role of countable additivity, on the power set of $\mathbb N$ let $\eta(A)=\mathbf 1_{\{0\in A\}}-\mathbf 1_{\{A\in\mathcal U\}}$, for a free ultrafilter $\mathcal U$ on $\mathbb N$. The ultrafilter indicator is finitely additive on disjoint sets, since at most one belongs to $\mathcal U$ and their union belongs exactly when one does. Each singleton away from $0$ has $\eta$-mass zero, but their union has mass $-1$. A countably additive Jordan pair would give countable additivity of $\eta$. Extended-valued signed measures require a convention about infinite signs. For example, counting measure on $\mathbb N$ has infinite variation on the whole space and its constant-one test integral is infinite.

**Classical source [Paper].** John K. Hunter’s *Measure Theory*, UC Davis, Chapter 6 PDF listed July 21, 2011, gives the finite signed-measure convention and null-set definition on printed p. 71, the subset lemma and Hahn theorem on pp. 72–73, and Jordan decomposition and total variation on pp. 73–74. This is the same source used for the chapter’s positive-measure RN and differentiation readings. The bounded-test computation above follows directly from the Jordan pair. [Hunter, §§6.6–6.8](https://www.math.ucdavis.edu/~hunter/measure_theory/measure_notes_ch6.pdf)

**Pinned Mathlib [Lean, read].** The signed Hahn and Jordan files credit Kexing Ying. The equivalence of variation definitions credits Oliver Butterley and Yoh Tanimoto. The signed Hahn proof removes positive pieces using the least reciprocal threshold, then minimizes the mass of negative sets. The printed comparison removes negative pieces and maximizes positive mass. Pinned Jordan injectivity compares restrictions on the positive sides, then cancels their common finite signed conversion. The proof above uses both sides directly. The library takes `SignedMeasure` to be a real vector measure and evaluates it as zero on nonmeasurable sets by convention. The bounded-test maximum and its common attaining sign are textbook proofs. [Declaration and contribution register](../sources/SOURCES.md#ch03-finite-signed-measures-sources)

**A2 context [Expository].** In A2, `globalZeta` integrates a complex-valued Tate integrand against the positive idèle measure. The real prime-window smoothing integral uses $(\psi(u)-u)/u^2$ against length. Its sign is in the integrand. The source-level RN route goes through the norm average for positive `volume` used in `mollify_tendsto_ae` and then in `reg_ball`. This is a classical companion. No direct A2 use of its signed Hahn–Jordan or total-variation declarations was found in the traced routes. The book’s source reading and mathematical derivations are author-level. Pinned kernel replay, compiled reachability from `Main`, independent mathematical review and peer review of this section are [Open]. [A2 source locations and review scope](../sources/SOURCES.md#ch03-finite-signed-measures-sources)

[hahn-extract]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/VectorMeasure/Decomposition/Hahn.lean#L93-L330
[hahn-main]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/VectorMeasure/Decomposition/Hahn.lean#L334-L412
[hahn-null]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/VectorMeasure/Decomposition/Hahn.lean#L414-L444
[jordan-build]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/VectorMeasure/Decomposition/Jordan.lean#L196-L239
[jordan-null]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/VectorMeasure/Decomposition/Jordan.lean#L245-L326
[jordan-carrier]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/VectorMeasure/Decomposition/Jordan.lean#L169-L186
[jordan-unique]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/VectorMeasure/Decomposition/Jordan.lean#L345-L403
[variation-def]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/VectorMeasure/Decomposition/Jordan.lean#L459-L484
[variation-eq]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/VectorMeasure/Variation/SignedMeasure.lean#L33-L79
[variation-null]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/VectorMeasure/Variation/Basic.lean#L204-L211
