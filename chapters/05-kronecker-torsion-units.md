# Kronecker’s criterion for torsion units

## Motivation

The weighted logarithmic map records the sizes of a unit at the infinite places. Why does zero in every logarithmic coordinate force a positive power of the unit to equal $1$? Taking powers keeps all the conjugates on the unit circle. Algebraic integrality then puts the powers in a single finite set. Chapter 11 uses the same test to recognize a root of unity when it adjusts the generator of an ideal. [The weighted unit lattice](05-the-square-root-barrier-core-gm.md#53126-dirichlets-weighted-logarithmic-unit-lattice) · [The binary minus defect](11-the-window-bound-vwin.md#11434-signs-of-real-generators-and-the-binary-minus-defect)

## Examples

**Gaussian units.** The two embeddings of $\mathbb Q(i)$ send $i$ to $i$ and $-i$. They give a single complex place of weight $2$. The norm of a Gaussian integer $a+bi$ is $a^2+b^2$. A unit and its integral inverse have positive integer norms whose product is $1$, so $a^2+b^2=1$. The four solutions are $1,-1,i,-i$, all units and roots of unity. Conjugation $J$ fixes the real units $1,-1$, and $i/J(i)=-1$. Thus the image of $u\mapsto u/J(u)$ is $\{1,-1\}$ inside the four-element group of roots of unity. [Milne, *Algebraic Number Theory*, Example 2.41 for $\mathcal O_{\mathbb Q(i)}=\mathbb Z[i]$](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**A real quadratic unit.** In $\mathbb Q(\sqrt2)$ let $\epsilon=1+\sqrt2$. Its inverse is $\sqrt2-1$, and both are integral. At the two real embeddings, the values are $1+\sqrt2$ and $1-\sqrt2=-1/\epsilon$. The moduli are $\epsilon>1$ and $\epsilon^{-1}<1$, and both place weights are $1$. The norm is $-1$, while the weighted logarithms are $(\log\epsilon,-\log\epsilon)$. The powers grow strictly at the first embedding, so $\epsilon$ has infinite order. In a real field a root of unity has image $1$ or $-1$ under a real embedding, and injectivity gives the same equality in the field.

## Units, embeddings and places

Let $K$ be a number field, $\mathcal O_K$ its ring of integers, and $U_K=\mathcal O_K^\times$ its unit group. Write $\mu(K)$ for the roots of unity in $K$. An element of $K$ satisfying $x^n=1$ for $n>0$ is integral by the monic polynomial $X^n-1$. Its inverse $x^{n-1}$ is integral as well. Thus $\mu(K)$ identifies with the finite-order elements of $U_K$ via the injective multiplicative map $U_K\to K^\times$. Each field embedding $\sigma:K\hookrightarrow\mathbb C$ induces an injective homomorphism $U_K\to\mathbb C^\times$ by applying $\sigma$ to a unit and its inverse.

An infinite place is the function $x\mapsto|\sigma(x)|$ of an embedding. The conjugate embedding $\bar\sigma(x)=\overline{\sigma(x)}$ gives the same place. To see that these are the only identifications, suppose $\sigma$ and $\tau$ give the same modulus function. Expanding $|\sigma(x)+1|^2$ gives equality of their real parts for every $x$. If $\sigma$ is real, equality of real parts and moduli forces $\tau=\sigma$. Otherwise take $a$ with nonzero imaginary part under $\sigma$. After conjugating $\tau$ if needed, $\tau(a)=\sigma(a)$, by equality of real parts and moduli at $a$. Now compare $\operatorname{Re}\sigma(ax)$ and $\operatorname{Re}\tau(ax)$. The coefficient of the imaginary part of $\sigma(x)$ or $\tau(x)$ is $-\operatorname{Im}\sigma(a)\ne0$, so these imaginary parts agree too. Each place $w$ therefore has a representative $\sigma_w$ and an ordinary modulus $|x|_w=|\sigma_w(x)|$. Its multiplicity $m_w$ is $1$ for a real embedding and $2$ for a nonreal pair.

In Lean, `Units.complexEmbedding` composes the unit maps for $\mathcal O_K\to K\to\mathbb C$. `InfinitePlace.eq_iff_eq` goes from places to embeddings by taking the place induced by a given embedding and back by choosing a representative. The body of `mk_eq_iff` classifies the fibers by transferring to a distance-preserving map on $\sigma(K)$ and invoking the identity-or-conjugation theorem for uniformly continuous ring maps. The fiber count supplies precisely the multiplicity used in the product formula. [Lean, read] [Units/Basic.lean:70–99,105–122](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/Units/Basic.lean#L70-L122) · [InfinitePlace/Basic.lean:98–176,274–318,370–380](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/InfinitePlace/Basic.lean#L98-L176)

## The finite set that contains the powers

**Finiteness input.** For every real $B\ge0$ the set
$$
S_B(K)=\{x\in\mathcal O_K:|\sigma(x)|\le B
                       \text{ for every }\sigma:K\hookrightarrow\mathbb C\}
$$
is finite. The [Hermite finiteness companion](05-the-square-root-barrier-core-gm.md#53128-from-a-small-primitive-integer-to-hermite-finiteness) supplies the bounded coefficients and finite union of root sets. The [Burnside companion, Lemma 3](13-burnside-solvability.md#all-conjugates-and-the-scalar-criterion) shows how the same finiteness idea applies in the closed unit disk. [Milne, Proposition 5.5](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**How the pinned producer applies those ingredients.** The domain of `Embeddings.finite_of_norm_le` is $K$. Its predicate combines integrality over $\mathbb Z$ with the all-embedding bound. Set $d=[K:\mathbb Q]$. For any candidate $x$, the roots of its rational minimal polynomial in $\mathbb C$ are exactly the values $\sigma(x)$. Embeddings preserve the polynomial relation. In the other direction a root gives an embedding of $\mathbb Q(x)$ which extends to $K$ by algebraic closedness. In Lean, `range_eval_eq_rootSet_minpoly` transfers the general algebraic-extension evaluation theorem from rational algebra homomorphisms to ring homomorphisms.

The proof of `coeff_bdd_of_norm_le` maps that rational polynomial to $\mathbb C$, preserving coefficient norms. The polynomial is monic, splits, and has degree $e\le d$. The inherited Vieta estimate bounds coefficient $i\le e$ by $B^{e-i}\binom ei$, using products of $e-i$ roots. Enlarging the radius to $\max(B,1)$ and using the middle binomial coefficient gives the uniform bound $\max(B,1)^d\binom d{\lfloor d/2\rfloor}$, also valid for coefficients above the degree.

The producer takes the ceiling $C$ of this bound. The integer minimal polynomial maps to the rational one by `minpoly.isIntegrallyClosed_eq_field_fractions'`, preserving monic degree. Translating the rational coefficient norms back to integer absolute values puts each original coefficient in $[-C,C]$. The finite union `bUnion_roots_finite` indexes the polynomials by their coefficient tuples in degrees $0$ through $d$ and takes the union of their mapped root sets in $K$. The candidate $x$ belongs to this union because its integer minimal polynomial is nonzero and vanishes at $x$. This last subset inclusion proves fixed-field finiteness, including for $x$ generating a proper subfield of $K$. [Lean, read] [Embeddings.lean:74–120](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/InfinitePlace/Embeddings.lean#L74-L120) · [Polynomial/Roots.lean:605–618](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/Roots.lean#L605-L618) · [Inherited coefficient and integral-polynomial proofs](../sources/SOURCES.md#ch05-hermite-finiteness)

## Kronecker’s criterion and the logarithmic kernel

**Theorem (torsion criterion).** For $u\in U_K$, these conditions are equivalent.

1. $u$ has finite order in $U_K$.
2. Every embedding $\sigma:K\hookrightarrow\mathbb C$ satisfies $|\sigma(u)|=1$.
3. Every infinite place $w$ satisfies $|u|_w=1$.

**Proof.** If $u^N=1$ for $N>0$, then $\sigma(u)^N=1$ and the nonnegative real number $|\sigma(u)|$ has $N$th power $1$. Therefore $|\sigma(u)|=1$. Conditions 2 and 3 are equivalent by taking the place of each embedding and a representative of each place.

Assume condition 2. Every power $u^j$ for $j\ge0$ is integral and satisfies $|\sigma(u^j)|=|\sigma(u)|^j=1$. All the powers, including $u^0=1$, belong to $S_1(K)$. There exist $a>b\ge0$ with $u^a=u^b$ in $K$. Factor $u^a=u^{a-b}u^b$ and cancel the nonzero $u^b$. The resulting identity $u^{a-b}=1$ in $K$ lifts through the injective unit map to the same identity in $U_K$, with positive exponent. $\square$

**The proof of `NumberField.Units.mem_torsion`.** The initial rewrite converts the place condition to the all-embedding condition and unfolds torsion membership as finite order. The forward direction maps the unit into $\mathbb C^\times$ and invokes the modulus-one fact for finite-order complex units. The reverse direction extracts integrality from the integer underlying the unit. `Embeddings.pow_eq_one_of_norm_eq_one` uses an embedding to exclude zero and passes to the closed-disk bound. The body of `pow_eq_one_of_norm_le_one` sends the natural exponents into $S_1(K)$, takes a collision of distinct exponents, swaps them if necessary and factors out the smaller power. The zero-factor branch contradicts the original nonzero hypothesis. Back in `mem_torsion`, the power coercion and extensionality lift the relation to the unit group. The next proof embeds the torsion subgroup into $K$ and places its image in $S_1(K)$ by integrality and the forward implication. This proves finiteness of the subgroup itself. [Lean, read] [Units/Basic.lean:145–169](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/Units/Basic.lean#L145-L169) · [Embeddings.lean:122–143](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/InfinitePlace/Embeddings.lean#L122-L143)

**Return to the logarithmic map.** A unit has rational norm in $\{1,-1\}$, so $\prod_w |u|_w^{m_w}=1$ and $\sum_w m_w\log |u|_w=0$. All $|u|_w$ and $m_w$ are positive. Thus $m_w\log|u|_w=0$ exactly when $|u|_w=1$. In the deleted-coordinate map used by Mathlib, vanishing at the retained coordinates implies vanishing at the omitted one by the sum identity. This includes the one-place case with an empty retained list. Conversely all moduli equal to one make every coordinate zero. The inherited `logEmbedding_ker` is an equality of additive subgroups because the domain is the additive presentation of $U_K$. The same finite set construction at a larger radius supplies the finiteness input for discreteness in the mother chapter. [Lean, read, inherited] [Units/DirichletTheorem.lean:84–130,181–197](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/Units/DirichletTheorem.lean#L84-L197) · [Weighted lattice source ledger](../sources/SOURCES.md#ch05-weighted-unit-lattice-sources)

## CM units and the sign calculation

**Definition.** A CM field is a totally imaginary quadratic extension $K/F$ of a totally real field $F=K^+$. Let $J$ be the nonidentity automorphism over $F$. For any embedding $\sigma:K\hookrightarrow\mathbb C$, the embeddings $\bar\sigma$ and $\sigma$ agree on $F$ and are distinct, since $K$ has no real embeddings. A fixed embedding of $F$ has at most two lifts to $K$, since the image of a quadratic generator must solve a quadratic. The two distinct lifts $\sigma$ and $\sigma\circ J$ exhaust them. Consequently
$$
\sigma(Jx)=\overline{\sigma(x)}\qquad(x\in K).
$$
The pinned proof uses the two-element automorphism group to identify the conjugation obtained from any embedding with the chosen `complexConj`. In particular $|Jx|_w=|x|_w$ at every infinite place. [Lean, read] [CMField.lean:119–168](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/CMField.lean#L119-L168)

**Lemma (the CM unit quotient).** The rule $\delta(u)=u/J(u)$ is a homomorphism $U_K\to\mu(K)$ with kernel $U_F$, under the natural inclusion of real units.

**Proof.** An automorphism fixing $\mathbb Q$ preserves every monic integer equation. Thus $J(u)$ and $J(u^{-1})$ are integral inverses, so $J(u)\in U_K$. The quotient and its inverse are products of units. For every embedding $\sigma$,
$$
|\sigma(\delta(u))|
=\frac{|\sigma(u)|}{|\overline{\sigma(u)}|}=1,
$$
since $\sigma(u)\ne0$. The torsion criterion places $\delta(u)$ in $\mu(K)$. Multiplicativity follows from commutativity and $J(uv)=J(u)J(v)$. A unit is in the kernel exactly when fixed by $J$. A fixed unit and its inverse lie in $F$ and are integral over $\mathbb Z$, hence belong to $\mathcal O_F$. Every unit from $F$ is fixed. $\square$

`unitsComplexConj` lifts the ring automorphism to the unit group. The `toFun` in `unitsMulComplexConjInv` forms the quotient in that group and calls `mem_torsion`. Its place computation uses invariance under $J$ and cancellation with the nonzero modulus of the unit. The source proves the homomorphism laws in the torsion subgroup and uses the fixed-unit criterion in `unitsMulComplexConjInv_ker`. [Lean, read] [CMField.lean:258–283,306–342](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/CMField.lean#L258-L342)

**How a root of unity corrects an ideal generator.** Take $x\in\mathrm{Cl}(K)$ with $x+Jx=0$ and represent it by a nonzero integral ideal $I$. Then $I J(I)=(b)$ for nonzero $b\in\mathcal O_K$. The ideal is fixed by $J$, so $J(b)t=b$ for a unit $t$. Equality of the two principal ideals gives factors in both directions, and cancellation shows that they are inverse. Applying $J$ to the equation and substituting gives $tJ(t)=1$. Under any embedding, this implies $1=|\sigma(t)|^2$. Thus both $t$ and $t^{-1}$ lie in $\mu(K)$. This is the direct `Units.mem_torsion` call in `realGen`, applied to the unit produced by equality of ideals.

If $\delta$ is surjective, choose $v\in U_K$ with $v/J(v)=t^{-1}$. Then $J(bv)=b\,t^{-1}J(v)=bv$. Multiplication by $v$ leaves the ideal unchanged, and the new generator $bv$ lies in $F$. Chapter 11’s `hMinus` uses such generators to take signs at embeddings modulo the sign vectors of real units. The index bound uses the additional finite unramified and norm inputs there. In `sgnCyc`, the surjectivity premise comes from `unitSurj` at conductor $M=f2^n$ with $f>1$ odd and $n\ge2$. That proof uses the unit $1-\zeta_M$, whose quotient is $-\zeta_M$ and generates the roots of unity in that layer. The Gaussian example shows why surjectivity is an extra premise. [Lean, read, inherited] [Chapter 11 proof and premises](11-the-window-bound-vwin.md#11434-signs-of-real-generators-and-the-binary-minus-defect) · [Pinned call sites](../sources/SOURCES.md#ch05-kronecker-torsion-sources) · [Lemmermeyer, Proposition 1](https://doi.org/10.4064/aa-72-4-347-359)

## Remarks and further checks

**Roots of unity times real units.** For $\xi\in\mu(K)$, its complex image has modulus one, so $\sigma(J\xi)=\overline{\sigma(\xi)}=\sigma(\xi)^{-1}$. Injectivity gives $J\xi=\xi^{-1}$ and hence $\delta(\xi)=\xi^2$. Thus $u=\xi v$ with $v\in U_F$ implies $\delta(u)=\xi^2$. Conversely, if $\delta(u)=\xi^2$, then $\delta(u/\xi)=1$, so $u/\xi\in U_F$. A unit is real precisely when its quotient is $1$, and it is a root of unity times a real unit precisely when its quotient is a square in $\mu(K)$. [Milne, Proposition 5.12](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**A cyclotomic hand calculation.** Take $\zeta=e^{2\pi i/12}$ and $K=\mathbb Q(\zeta)$ with real subfield $\mathbb Q(\sqrt3)$, since $\zeta+\zeta^{-1}=\sqrt3$. For $u=1-\zeta$,
$$
uJ(u)=2-\sqrt3,\qquad
(2-\sqrt3)(2+\sqrt3)=1,\qquad
\frac{1-\zeta}{1-\zeta^{-1}}=-\zeta=\zeta^7 .
$$
The inverse $J(u)(2+\sqrt3)$ is integral, so $u$ is a unit. Its quotient has order $12$ because $\gcd(7,12)=1$. For the real unit $2+\sqrt3$ the quotient is $1$, and for $\zeta$ it is $\zeta^2$. If $\xi^2=\zeta^7$, then $\xi$ has order $24$. A primitive $24$th root has degree $\varphi(24)=8$ over $\mathbb Q$, while $[K:\mathbb Q]=\varphi(12)=4$. So $\delta(u)$ has no square root in $\mu(K)$ and $u$ lies outside even $\mu(K)U_F$. This is the $f=3,n=2$ layer of the Chapter 11 example. [Chapter 11 calculation](11-the-window-bound-vwin.md#11434-signs-of-real-generators-and-the-binary-minus-defect)

**Why integrality matters.** The number $z=(3+4i)/5$ has exactly the two conjugates $(3\pm4i)/5$, both of modulus $1$. It generates $\mathbb Q(i)$ since $i=(5z-3)/4$. Its monic rational minimal polynomial is
$$
(X-z)(X-\bar z)=X^2-\frac{6}{5}X+1 .
$$
The coefficient $-6/5$ rules out integrality, since the monic minimal polynomial of an algebraic integer has integer coefficients. Every root of unity is integral by $X^n-1$. Thus $z$ has infinite multiplicative order. [Milne, Remark 5.7](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Sources and status.** The Mathlib references use commit `0df444a360eaa60ab8c11dca51a86af692955474`, pinned by archive A2 (SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`). The displayed proofs explain classical mathematics. The declaration readings are local source readings. Independent review of this companion, Lean kernel replay and compiled reachability from `Main` remain [Open]. This page is part of the living draft. [Declaration ledger](../sources/SOURCES.md#ch05-kronecker-torsion-sources) · [Contributions](../CONTRIBUTIONS.md#ch05-kronecker-torsion-contribution)
