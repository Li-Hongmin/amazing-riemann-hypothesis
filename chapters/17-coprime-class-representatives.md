# Choosing integral ideal representatives away from a modulus

*Chapter 17 companion. Living draft. The classical existence result is already used in §17.4.15. This reading follows the archive's particular construction and its call in Chapter 18.*

## Motivation

In a sum over integral ideals, multiplying an ideal by a representative of its inverse class makes the product principal. This lets us replace the ideal by a generator in a lattice. If the character of the representative is to be divided out, that representative must avoid the primes at which the character is zero. The two requirements are therefore an ordinary ideal class and a finite set of primes to avoid. [Chapter 17, §17.4.15](17-behrends-sphere-lemma-and-host-geometry.md#17415-ray-class-size-and-theta-counts-at-a-fixed-modulus) · [Chapter 18 continuation](18-ray-class-l-nonvanishing.md#from-the-smoothed-lattice-estimate-to-the-entire-continuation)

## Examples

**Over the rationals. [Expository]** Take $J=(6)$ in the trivial class and modulus $\mathfrak m=(10)$. The bad primes are $(2)$ and $(5)$. Modulo $J\mathfrak m=(60)$, choose $a_2=30$ in $J(5)$ and $a_5=12$ in $J(2)$. At $(2)$ the first choice lies outside $J(2)$ and the second lies inside it. At $(5)$ the roles reverse. Thus $a=42$ gives $(60)+(42)=(6)$ and $(42)=(6)(7)$. The ideal $(7)$ is a representative in the trivial class that avoids both bad primes, although $J$ itself shares a prime with the modulus.

**A nonprincipal class over $\mathbb Q(\sqrt{-5})$. [Expository]** Write $u=\sqrt{-5}$ and $R=\mathbb Z[u]$. Take $P=(2,1+u)$, $Q=(3,u-1)$, $J=P$, and $\mathfrak m=PQ$. The primes $P,Q$ are the kernels of evaluation at $1$ modulo $2,3$ respectively. The identity $P^2=(2)$ is the calculation already used in the [prime-power CRT example](17-behrends-sphere-lemma-and-host-geometry.md#174184-how-one-element-controls-finitely-many-prime-places). The class of $P$ is nonprincipal because a generator of this index-two ideal would satisfy $x^2+5y^2=2$, which has no integer solution. Thus $[P]^{-1}=[P]$.

Take $a_P=1-u\in PQ=P\cap Q$ and $a_Q=2\in P^2$. The first is outside $P^2=2R$ and the second is outside $PQ$ because its residue at $Q$ is $2$. Their sum is $a=3-u$. The ideal $H=(7,u-3)$ is the kernel of evaluation at $3$ modulo $7$, which respects $u^2=-5$. Since $a$ belongs to both $P$ and $H$, $(a)\subseteq PH$. The index of $(a)$ is $3^2+5=14$, by the determinant of multiplication by $a$, and $PH=P\cap H$ also has index $2\cdot7=14$ by CRT. Hence $(a)=PH$. The output $L=H$ avoids $P,Q$ and has class $[P]^{-1}=[P]$. At the bad primes the element $a$ has exactly the divisibility already required by $J$, even though $a$ itself is divisible by $P$. [Milne, *Algebraic Number Theory*, Example 2.41](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=41)

**An inverse class of order five. [Expository]** Use the [existing class computation in §17.4.15](17-behrends-sphere-lemma-and-host-geometry.md#17415-ray-class-size-and-theta-counts-at-a-fixed-modulus) for $R=\mathbb Z[\omega]$, $\omega^2-\omega+26=0$. There $P=(2,\omega)$ has order five in the class group, $\bar P=(2,\omega-1)$, $P\bar P=(2)$ and $P^2=(4,\omega-2)$. Set $c=[P]^{-1}$, $J=P$, and $\mathfrak m=(2)$. Take $a_P=2\in P\bar P$ outside $P^2$ and $a_{\bar P}=\omega-2\in P^2$ outside $P\bar P$. The test at $P^2$ is evaluation at $2$ modulo $4$. The test at $P\bar P=2R$ is whether both coefficients are even. Then $a=\omega$ lies in both $P$ and $(13,\omega)$, and the two distinct primes have product of index $26$. Multiplication by $\omega$ has determinant $26$, so $(\omega)=P(13,\omega)$. The output $(13,\omega)$ avoids both primes above $2$ and represents $c$, which differs from $[P]$.

## Definitions

Let $R=\mathcal O_K$ for a number field $K$. Write $(a)=aR$, and let $[I]$ denote the ordinary class of a nonzero integral ideal $I$. The ordinary class group is the group of nonzero fractional ideals modulo principal fractional ideals. Clearing a denominator represents any class by a nonzero integral ideal. In Lean this is the surjectivity of `ClassGroup.mk0` from the nonzero-divisor submonoid `(Ideal R)⁰`. In the ideal monoid of a Dedekind domain these are precisely the nonzero ideals. Its additive zero and lattice bottom are the zero ideal, and its multiplicative unit and lattice top are $R$.

For a nonzero integral modulus $\mathfrak m$, the bad primes are the nonzero prime ideals $\mathfrak p$ containing $\mathfrak m$. Write $I+\mathfrak m=R$ for coprimality, expressed by `I ⊔ m = ⊤` in Lean. For $I\ne0$ this says that the exponent of each bad prime in $I$ is zero. Ideal containment reverses divisibility: $A\mid B$ means $B=AL$ for an **integral** ideal $L$, equivalently $B\subseteq A$. For $A\ne0$ the quotient is $A^{-1}B$ and is integral because $A^{-1}B\subseteq A^{-1}A=R$. This formula allows $B=0$. [Pinned declarations](../sources/SOURCES.md#ch17-coprime-class-representatives-sources)

## The finite choice inside an ideal

**Lemma [Lean, read].** In a Dedekind domain, if $0\ne I\subseteq J$, then some $a\in J$ satisfies $I+(a)=J$. This is Mathlib's `IsDedekindDomain.exists_sup_span_eq`.

**Proof.** The pinned body starts with `Ideal.dvd_iff_le` to write $I=JD$. Both $J$ and $D$ are nonzero. The code reuses the name `I` for the factor we call $D$. It looks for $L$ and $a$ such that $(a)=JL$ and $D+L=R$. Distributing multiplication then gives $JD+(a)=J$.

Let $S$ be the finite set of prime divisors of $D$. Mathlib injects these primes into the finite type of divisors of $D$. The latter is obtained by taking products of submultisets of the normalized factor multiset, with unit multiples. For ideals the only multiplicative unit is $R$. Only the support of the factorization enters $S$, irrespective of the multiplicities.

For each $\mathfrak p\in S$ the code chooses
$$
a_{\mathfrak p}\in J\prod_{\mathfrak q\in S\setminus\{\mathfrak p\}}\mathfrak q
\quad\text{with}\quad
a_{\mathfrak p}\notin J\prod_{\mathfrak q\in S}\mathfrak q.
$$
Multiplication of the first ideal by $\mathfrak p\subsetneq R$ yields the second. The first ideal is nonzero, so multiplication by it preserves strict inclusion, giving the required element. Set $a=\sum_{\mathfrak p\in S}a_{\mathfrak p}$. Every summand is in $J$, so $a\in J$ and divisibility gives $(a)=JL$ with $L$ integral.

Suppose a maximal ideal $\mathfrak p$ contained $D+L$. Since $D\ne0$ we have $\mathfrak p\ne0$ and $\mathfrak p\in S$. The sum $a$ would belong to $JL\subseteq J\mathfrak p$. Every $a_{\mathfrak q}$ with $\mathfrak q\ne\mathfrak p$ already belongs to $J\mathfrak p$, because its complementary product contains $\mathfrak p$. Subtracting these summands puts $a_{\mathfrak p}$ in $J\mathfrak p$. Its defining inclusion also puts it in each $J\mathfrak q$ with $\mathfrak q\ne\mathfrak p$. The pinned proof now rewrites
$$
\bigcap_{\mathfrak q\in S}J\mathfrak q
=J\Bigl(\bigcap_{\mathfrak q\in S}\mathfrak q\Bigr)
=J\prod_{\mathfrak q\in S}\mathfrak q.
$$
The first equality uses `Ideal.mul_iInf` on the nonempty index set furnished by $\mathfrak p\in S$. Its nonzero-multiplier proof writes the intersection on the left as $J$ times an integral ideal and cancels $J$ in the inclusions into each $J\mathfrak q$. The second uses `IsDedekindDomain.inf_pow_eq_prod_of_prime` with every exponent equal to $1$. That declaration uses pairwise comaximality of powers of distinct maximal ideals, followed by the finite product–intersection identity from [§17.4.18.4](17-behrends-sphere-lemma-and-host-geometry.md#174184-how-one-element-controls-finitely-many-prime-places). We have contradicted the choice of $a_{\mathfrak p}$. Thus $D+L=R$, and the initial distribution gives the lemma. $\square$ [Mathlib proof and suppliers](../sources/SOURCES.md#ch17-coprime-class-representatives-sources)

**CRT interpretation.** The complementary ideals act like coordinate selectors for the quotients $J/J\mathfrak p$. At its own prime each $a_{\mathfrak p}$ has nonzero residue, and at every other prime it has zero residue. Their sum retains all those nonzero residues. The pinned body implements this separation through the product–intersection identity. The familiar ring CRT and its proof are available in §17.4.18.4. If $S$ is empty then $D=R$, the sum is $a=0$, and $I=J$ already. If $D$ is proper, $S$ is nonempty and the retained residue at any member rules out $a=0$. [Milne, *Class Field Theory*, V §1, Lemma 1.1 and Remark 1.2](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=157)

## The archive's ordinary-class representative

**Proposition [Lean, read].** For a nonzero integral modulus $\mathfrak m$ and every $c\in\mathrm{Cl}(K)$ there is a nonzero integral ideal $L$ with $[L]=c$ and $L+\mathfrak m=R$. This is the existence statement used in the [two-fibre lemma of §17.4.15](17-behrends-sphere-lemma-and-host-geometry.md#17415-ray-class-size-and-theta-counts-at-a-fixed-modulus). The following reading tracks the witness in `GlobalTheory.exists_integral_ideal_in_class_coprime`.

**Lines 9–14.** Pick a nonzero integral ideal $J$ with $[J]=c^{-1}$ by `ClassGroup.mk0_surjective`. The product $J\mathfrak m$ is contained in $J$ and is nonzero since both factors are nonzero. Apply the finite choice lemma to obtain $J\mathfrak m+(a)=J$. The right summand is contained in $J$, so $a\in J$.

**Lines 15–20.** From $(a)\subseteq J$, use `Ideal.dvd_iff_le` to obtain an integral ideal $L$ with $(a)=JL$. Then
$$
J(\mathfrak m+L)=J\mathfrak m+JL=J\mathfrak m+(a)=J=JR.
$$
Cancel the nonzero $J$ to obtain $\mathfrak m+L=R$. In fractional-ideal notation this is multiplication by $J^{-1}$. The cancellation applies even when an ideal on one side of the proposed cancellation could be zero.

**Lines 21–24.** The code splits on $L=0$. Since $J\ne0$, this is equivalent to $a=0$: $(a)=JL$ is zero exactly when $L=0$. The equality $\mathfrak m+L=R$ now forces $\mathfrak m=R$. For this unit modulus the source calls `ClassGroup.mk0_surjective` again, this time on $c$ itself. Any resulting nonzero representative is coprime to $R$. In particular the zero ideal is never returned. The case $\mathfrak m=R$ would also permit a nonzero $a$ from a different choice theorem implementation, in which case the next branch applies.

**Lines 25–32.** For $L\ne0$, package $L$ as a member of the nonzero ideal submonoid. Then $JL=(a)$ is nonzero principal. Multiplicativity and `ClassGroup.mk0_eq_one_iff` give $[J][L]=1$. Since $[J]=c^{-1}$, it follows that $[L]=c$. For proper nonzero $\mathfrak m$, this is the only possible branch. [Pinned A2 proof](../sources/SOURCES.md#ch17-coprime-class-representatives-sources)

**What fails at the zero modulus.** The product hypothesis for the finite choice lemma would fail, since $J0=0$. The proposed conclusion would force $L+0=R$, hence $L=R$. The nonprincipal class of $P=(2,1+\sqrt{-5})$ above therefore has no such representative. Even the requested scalar equation would force $J=(a)$, impossible for this $J$. The unit modulus and zero modulus have different effects, despite both requiring attention to zero terms in ideal expressions.

## Using the choice in the continuation

Fix $K,\mathfrak m,X,\phi$ with the hypotheses of [Chapter 18's continuation](18-ray-class-l-nonvanishing.md#definitions-and-continuation-inputs). In particular $X(0)=0$, $X$ is multiplicative, its values on nonzero coprime ideals have modulus one, and it vanishes on ideals that fail coprimality. The infinity type $\phi$ is multiplicative, invariant under positive real dilations, smooth and of modulus one on the nonzero mixed-norm locus. It agrees with $X((\beta))$ on the mixed embedding of every nonzero $\beta\equiv1\pmod{\mathfrak m}$. Fix a smooth complex-valued weight $w$ on $\mathbb R$ supported in $[\alpha,\beta]$ with $\alpha>0$. Write $S_w(t)=\sum_I X(I)w(tNI)$, where $N$ is the absolute ideal norm.

**Quantifiers [Lean, read at the call].** The estimate of `smoothedSum_main_term_representatives` first provides $\kappa\in\mathbb C$. For **every** family $B$ of nonzero integral ideals indexed by the ordinary class group, require that $c\mapsto[B_c]$ be bijective and that each $B_c+\mathfrak m=R$. Then for every integer $A\ge0$ there exists $C\in\mathbb R$ such that for all $0<t\le1$,
$$
\left|S_w(t)-\frac{\kappa\sum_c X(B_c)^{-1}}{t}\right|\le C t^A.
$$
Thus $C$ can depend on $B,A$. The value of $\kappa$ can depend on the fixed field, modulus, character, infinity type and weight. The producer calls `IdealSum.ideal_sum_periodic_dilate` at line 348, obtaining $\kappa$ before introducing $B$ at line 349. At lines 355–357 it then uses nonzeroness and coprimality of each $B_c$ to obtain and sum the individual error constants. In each class the lattice dilation radius is $r_c=(t/NB_c)^{1/d}$ for $d=[K:\mathbb Q]$. The denominator in its main term is $NB_c\,r_c^d=t$. Taking the lattice error of order $Ad$ yields $r_c^{Ad}=(t/NB_c)^A\le t^A$, and the inverse character has modulus one. This is how the classwise estimates assemble with a common $\kappa$. The analytic lattice estimate is inherited from the [periodic ideal-lattice companion](17-periodic-ideal-lattice-sums.md). [Pinned producer and direct call](../sources/SOURCES.md#ch17-coprime-class-representatives-sources)

For the family supplied by the proposition, choose $b_c$ with $[b_c]=c$. Line 154 of `idealCharacter_LSeries_continuation` makes this simultaneous choice. Lines 155–159 prove bijectivity by identifying the class map with the identity and pass the individual coprimalities. The general estimate can accept other bijective labelings too. For a nonzero ideal $I$, its contribution goes in the unique position with $[B_c]=[I]^{-1}$, since exactly there $IB_c$ is principal. This is the direction in `existsUnique_isPrincipal_mul_classRep`. The factor $X(B_c)^{-1}$ in the main term comes from $X(I)=X(IB_c)X(B_c)^{-1}$, valid even for terms where $X(I)=0$.

The first use of the estimate, at lines 186–188, passes `hκ b hbij hbm` to the Mellin supplier. The second use concerns a nonzero ideal $T$ with $T+\mathfrak m=R$ and $X(T)\ne1$. Set $b'_c=b_{c[T]^{-1}}T$. Its class is $c$, and its coprimality follows from those of the two factors. Multiplicativity and permutation of the class labels give
$$
\sum_c X(b'_c)^{-1}=X(T)^{-1}\sum_c X(b_c)^{-1}.
$$
At lines 215–216 the source applies the **same** witness `hκ` to the two families at $A=0$, allowing two different error bounds. Multiplying each estimate by $t$ and taking $t\downarrow0$ identifies both leading coefficients with the same limit of $tS_w(t)$. Since $X(T)^{-1}\ne1$, this coefficient vanishes. The [existing Chapter 18 proof](18-ray-class-l-nonvanishing.md#from-the-smoothed-lattice-estimate-to-the-entire-continuation) carries the vanishing through Mellin continuation and the removal of the pole numerator's zero at one by division. It also supplies the ensuing nonvanishing argument. The choice lemma supplies exactly the ordinary-class family needed for the two calls.

The [ideal-norm companion](18-ideal-norm-absolute-convergence.md) supplies absolute convergence and the domination needed for the Mellin exchange.

## Notes on ray classes, signs, and reading scope

The finite set in the choice lemma controls only the prime exponents of the ideal output at the modulus. It specifies neither a generator's congruence to $1$ modulo prime powers nor its real signs. For instance $(1)$ and $(3)$ are coprime to $(8)$ in $\mathbb Z$ and have the same ordinary class. Their finite ray classes are distinct because the unit residue orbits $\{1,7\}$ and $\{3,5\}$ differ. The ideals $(1)$ and $(7)$ are in the same finite ray class since $-7\equiv1\pmod8$. With the real place included, the only positive generator of $(7)$ is $7$, whose residue is $7$. Thus their classes differ for the modulus that includes the real place. The full residue–sign fibre, inverse ray representative and ray count are already proved in [§17.4.15](17-behrends-sphere-lemma-and-host-geometry.md#17415-ray-class-size-and-theta-counts-at-a-fixed-modulus). The modulus-one and narrow comparison is in [Chapter 11](11-ray-class-modulus-one.md). [Milne, *Class Field Theory*, V §1, Proposition 1.6 and Theorem 1.7](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=159)

The [source register](../sources/SOURCES.md#ch17-coprime-class-representatives-sources) marks actual proof bodies and the inherited inputs at their fixed revisions. This companion records local author-level source reading and hand calculations. Independent review and Lean kernel replay are open.
