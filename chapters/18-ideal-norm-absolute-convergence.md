# Absolute convergence for ideal norms

> Living draft. The proofs below are classical. The Lean reading concerns the pinned declarations listed at the end.

## Motivation

A smoothed sum over ideals can be finite at each positive smoothing parameter and still require a separate argument before its Mellin integral can be taken term by term. The range of ideal norms in the sum grows as the parameter tends to zero. The ray-class continuation companion needs a single summable majorant to control this growth. Its elementary comparison with rational primes is already available. The archive takes a different route. It counts ideals of norm at most $x$, obtains a linear bound, and applies Abel summation to the coefficients indexed by natural numbers. [Ray-class L-functions at one](18-ray-class-l-nonvanishing.md)

## Example 1. The three Gaussian local factors

In $\mathbb Z[i]$, the quotient by $(p)$ is $\mathbb F_p[T]/(T^2+1)$. For odd $p$, this polynomial has two distinct roots when $p\equiv1\pmod4$, since then the cyclic group $\mathbb F_p^\times$ contains an element of order four. When $p\equiv3\pmod4$, it has no root and is irreducible. At $2$ there is a repeated root. The ideal $(2)$ is the square of $(1+i)$ because the element $(1+i)^2$ is $2i$. Put $u=p^{-s}$.

| Rational prime | Ideals over it and their norms | Local series over ideals supported there | Value at $s=2$ for the indicated prime |
|---|---|---|---|
| $p=5$, split | $(2+i)$ and $(2-i)$, each of norm $5$ | $(1-u)^{-2}=\sum_{k\ge0}(k+1)u^k$ | $625/576$ |
| $p=3$, inert | $(3)$, of norm $9$ | $(1-u^2)^{-1}=\sum_{j\ge0}u^{2j}$ | $81/80$ |
| $p=2$, ramified | $(1+i)$, of norm $2$ | $(1-u)^{-1}=\sum_{k\ge0}u^k$ | $4/3$ |

At $5$, the two kernels of $i\mapsto\pm2$ are distinct and each has index five. Equivalently, the two displayed generators have element norm five and generate those kernels. The coefficient at $5^2$ is three, from the two squares and the product. At $3^2$ there is one ideal, namely the prime $(3)$ itself. At $2^2$ the single ideal is the square of the prime. Thus two distinct prime ideals of norm $5$ must contribute two summands each time a prime-ideal series is grouped by norm. The ramification exponent at $2$ describes the ideal $(2)$ and contributes only one prime to the local factor. [Chapter 2, Gaussian example](02-functional-equations-and-primitive-characters.md#2521-two-abelian-examples-by-hand)

## Definitions

Let $K$ be a number field of degree $d$, with ring of integers $R=\mathcal O_K$. Write $\mathcal I$ for the nonzero integral ideals of $R$ and $\mathcal P$ for its nonzero prime ideals. For $I\in\mathcal I$, the absolute norm is $NI=[R:I]$. It is a positive integer, multiplicative on $\mathcal I$, and equals $1$ precisely for $R$. For $P\in\mathcal P$, the quotient is a finite field of cardinality $p^{f(P/p)}$, where $p\mathbb Z=P\cap\mathbb Z$. In particular $NP\ge2$. We use unique factorization of nonzero ideals, the multiplicativity of the ideal norm, and the class group and unit theorems. [Ideal norms and multiplicities in Chapter 17](17-behrends-sphere-lemma-and-host-geometry.md#17423-multiplicativity-of-the-absolute-ideal-norm)

For $n\ge1$ put $a(n)=\#\{I\in\mathcal I:NI=n\}$ and let $A(x)=\sum_{1\le n\le x}a(n)$ for real $x\ge1$. Chapter 17 proves that each fixed norm fibre is finite by reducing ideals in the fibre to ideals of $R/(n)$. The fibres are disjoint, and their union over positive integers is $\mathcal I$. Adding the zero ideal still leaves a countable set. Finiteness of bounded norm sets follows from the finite union up to $\lfloor x\rfloor$. [Chapter 17, fixed and bounded norm fibres](17-behrends-sphere-lemma-and-host-geometry.md#17427-finitely-many-ideals-of-fixed-or-bounded-absolute-norm)

For $y>0$ and $s\in\mathbb C$, write $y^{-s}=\exp(-s\log y)$ with $\log y$ real. If $\sigma=\Re s$, taking the real part in the exponent gives $|y^{-s}|=y^{-\sigma}$.

## Lemma 1. A linear count of ideals

**[Expository]** For fixed $K$ there is a constant $B_K$ such that $A(x)\le B_K x$ for every $x\ge1$.

**Proof.** Fix an ordinary ideal class $C$ and an integral ideal $J\ne0$ of class $C^{-1}$. Ordinary integral representatives suffice here. Multiplication by $J$ is a bijection from integral ideals in $C$ to nonzero principal integral ideals contained in $J$. Its inverse sends $(\alpha)\subseteq J$ to $(\alpha)J^{-1}\subseteq R$. The norm cutoff becomes $|N_{K/\mathbb Q}\alpha|\le xNJ$ by multiplicativity and the principal ideal norm formula.

In the Minkowski space $V=\mathbb R^{r_1}\times\mathbb C^{r_2}$ let $v$ run over its coordinates, with weights $m_v=1$ on real coordinates and $m_v=2$ on complex ones. For a vector $z$ with each coordinate nonzero define $F(z)=\prod_v |z_v|^{m_v}$ and the logarithmic coordinates
$$
\ell_v(z)=m_v\left(\log|z_v|-\frac{\log F(z)}{d}\right),
\qquad \sum_v\ell_v(z)=0.
$$

Under multiplication by a unit the logarithmic coordinates translate by its weighted logarithms. By Dirichlet's unit theorem these translations form a full lattice in the sum-zero hyperplane. Use a bounded half-open fundamental parallelepiped $D$ for that lattice, with $D=\{0\}$ in rank zero. Every principal ideal above has a generator in $J$ whose logarithmic coordinates lie in $D$. All such generators differ by torsion units, the kernel of the logarithm map. Multiplication by units preserves $J$. [Chapter 5, torsion units](05-kronecker-torsion-units.md)

There is a fixed $M$ such that $|z_v|\le M F(z)^{1/d}$ for all $v$ whenever $\ell(z)\in D$, by boundedness of $D$. Hence these generators are in a box of radius $M(xNJ)^{1/d}$. The image of $J$ is a full lattice in the $d$-dimensional real space $V$. In coordinates of a lattice basis the box is contained in a cube of radius $L_J(xNJ)^{1/d}$ for a constant $L_J$. The number of integer vectors in that cube is at most $(1+2L_J(xNJ)^{1/d})^d=O_J(x)$ for $x\ge1$. Each ideal in class $C$ contributes at least one of these points, and a point generates just one principal ideal. Summing the bound over the finite ordinary class group gives $B_K x$. $\square$

**How the production count obtains a limit. [Lean, read]** The cone used in Mathlib is the inverse image of the same kind of logarithmic fundamental domain on the nonzero mixed-norm locus. The truncated cone $\Omega=\{z:\ell(z)\in D,\ F(z)\le1\}$ is bounded and measurable with null frontier. For a positive cutoff $T$, homogeneity $F(rz)=r^d F(z)$ makes the domain $T^{1/d}\Omega$. In lattice basis coordinates the normalized count is a grid Riemann sum for the indicator of the transformed domain. Its frontier has measure zero, so the integral gives volume. The pinned proof identifies the fine-grid tags with lattice points, takes the Riemann limit, and uses nested dilates with floor and ceiling to pass to real dilations. The basis change introduces the covolume in the denominator. [Mathlib grid count](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/BoxIntegral/UnitPartition.lean#L385-L510)

For the class $C$, set $T=xNJ$. The count in $T^{1/d}\Omega$ is exactly the class count multiplied by $w_K$, the number of torsion units. Each admissible generator has a free torsion orbit, since the generator is nonzero. Thus the limit in that class is $NJ\,\operatorname{vol}(\Omega)/(w_K\operatorname{covol}(J))$. The lattice index identity $\operatorname{covol}(J)=NJ\operatorname{covol}(R)$ cancels $NJ$. With Lebesgue measure on the real coordinates and ordinary area on the complex coordinates, Mathlib computes $\operatorname{vol}(\Omega)=2^{r_1}\pi^{r_2}\operatorname{Reg}_K$ and $\operatorname{covol}(R)=2^{-r_2}\sqrt{|D_K|}$, where $\operatorname{Reg}_K$ is the regulator and $D_K$ the discriminant. Multiplying the class limit by the class number $h_K$ gives
$A(x)/x\to 2^{r_1}(2\pi)^{r_2}h_K\operatorname{Reg}_K/(w_K\sqrt{|D_K|})$.
Mathlib calls this constant `dedekindZeta_residue K`. The convergence proof uses the arithmetic count and the resulting bounded ratio. The interpretation as a residue comes from a later analytic step in the class number formula. [Pinned ideal-count proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/Ideal/Asymptotics.lean#L42-L145)

## Lemma 2. Abel's estimate

**[Expository]** Suppose $b(n)\ge0$ and $B(x)=\sum_{1\le n\le x}b(n)\le Cx$ for all $x\ge1$. For every real $\sigma>1$ and $M\ge1$,
$$
\sum_{n>M}b(n)n^{-\sigma}\le
\frac{C\sigma}{\sigma-1}M^{1-\sigma}.
$$

**Proof.** For $T>M$, use $n^{-\sigma}=T^{-\sigma}+\sigma\int_n^T u^{-\sigma-1}\,du$ in each term with $M<n\le T$. The finite sum gives
$$
\sum_{M<n\le T} b(n)n^{-\sigma}
=B(T)T^{-\sigma}-B(M)M^{-\sigma}
  +\sigma\int_M^T B(u)u^{-\sigma-1}\,du .
$$
The first boundary term tends to zero by the linear bound, and the second is nonpositive. The integral is bounded by $C\sigma\int_M^\infty u^{-\sigma}\,du$. The left side increases with $T$ and has a finite limit, giving the claimed bound. The term at $1$ is finite, so the full series converges. $\square$

The formal partial-sums theorem allows growth $O(x^r)$ with $0\le r<\sigma$. It applies Abel's identity to the norms. The product of the coefficient partial sum and $n^{-\sigma}$ is bounded by $O(n^{r-\sigma})$. The derivative of the norm of the weight at $t>0$ is $-\sigma t^{-\sigma-1}$. Multiplied by the partial sum at $\lfloor t\rfloor$, it is bounded by $O(t^{r-\sigma-1})$, integrable at infinity. The formal Abel lemma bounds every finite sum of norms by a common endpoint bound plus the integral of the absolute derivative term. The application to the ideal coefficients takes $r=1$. [Mathlib partial-sums criterion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/SumCoeff.lean#L45-L92)

## Theorem. The two norm sums

**[Expository]** For every number field $K$ and every real $\sigma>1$, both $\sum_{I\in\mathcal I}(NI)^{-\sigma}$ and $\sum_{P\in\mathcal P}(NP)^{-\sigma}$ converge absolutely. For $\Re s=\sigma$ the same holds with exponent $-s$.

**Proof.** The positive integer norm partitions $\mathcal I$ into its finite fibres. For any finite set of ideals the norm sum is bounded by the sum over all fibres up to its largest norm. Conversely the ideals in all those fibres form a finite set. Taking suprema of the nonnegative sums gives
$$
\sum_{I\in\mathcal I}(NI)^{-\sigma}
=\sum_{n\ge1}a(n)n^{-\sigma}<\infty
$$
by Lemmas 1 and 2. Passing from prime ideals to ideals is injective and preserves the norm. A norm may occur more than once among the primes. Each finite subset of primes gives a sum over the corresponding subset of ideals and hence is bounded by the full ideal sum. For complex $s$, the identity $|(NI)^{-s}|=(NI)^{-\sigma}$ gives the stated absolute convergence. $\square$

**The zero ideal and natural-number series. [Lean, read]** Lean's `Ideal.absNorm` gives the zero ideal norm $0$. The fibre at $0$ is a singleton and the count at $0$ is $1$. Thus the count of all ideals of norm at most a natural $n$ is the nonzero count plus $1$. When forming the coefficient sum over $1\le k\le n$, `lseriesSummable_card_absNorm` subtracts the singleton by this partition. It transports the real count limit to natural cutoffs, converts the count ratio to $O(n)$ and applies the partial-sums theorem.

The `LSeries.term` at $0$ is defined to be $0$ for any coefficient and exponent. At positive $n$ it is the coefficient divided by $(n:\mathbb C)^s$. Both `Complex.cpow` and `Real.rpow` at zero base are $0$ when the exponent is nonzero and $1$ when it is zero. These are totalized powers. In this theorem $-s$ and $-\sigma$ are nonzero, so including the zero ideal adds the term $0$. For positive $n$, the norm of the complex power is the real power by the zero argument of the positive real base. At $n=0$ both sides are $0$ here. The condition on the exponent matters: for $s=i$, the complex power of zero is $0$ while the real power with exponent $\Re s=0$ is $1$.

In `Mem.summable_norm_absNorm_cpow` the equivalence `Equiv.sigmaFiberEquiv` sends a norm-labelled ideal back to the original ideal. Nonnegativity permits the sum of norms over this disjoint union. Each finite fibre has constant summand $|(n:\mathbb C)^{-s}|$. Its sum equals the norm of the natural-number `LSeries.term` because the coefficient is a nonnegative count. At $0$ this is the separate zero branch just described. Finally `countable_ideal_and_summable_absNorm_rpow` uses the union of all natural fibres for countability, specializes the complex estimate to a real input, and restricts along `P ↦ P.asIdeal`. In the Dedekind domain $R$, `HeightOneSpectrum R` indexes the nonzero prime ideals, and `HeightOneSpectrum.ext` gives injectivity on underlying ideals.

## Bounded characters, Euler logarithms and the Mellin exchange

Let $X$ be a complex weight on $\mathcal I$ with $|X(I)|\le H$ for a fixed $H$. For a compact set $E\subset\{s:\Re s>1\}$ take $\sigma_0=\min_{s\in E}\Re s>1$ when $E$ is nonempty. For all $s\in E$ the absolute value of the weighted summand is at most $H(NI)^{-\sigma_0}$. The theorem supplies a summable majorant and Lemma 2 bounds the norm tail uniformly. In particular the series is holomorphic on this half-plane by locally uniform convergence, and may be grouped by norm with coefficients $a_X(n)=\sum_{NI=n}X(I)$. For a finite ray character the values off the modulus are roots of unity and are extended by zero at bad ideals. In this case $H=1$, with the additional normalization $X(R)=1$ and multiplicativity supplied by the character.

For the Euler logarithm use multiplicative $X$ with $X(R)=1$ and $|X(I)|\le1$. Put $z_P(s)=X(P)(NP)^{-s}$. For $s\in E$, $|z_P(s)|\le (NP)^{-\sigma_0}$ and hence $1-z_P(s)$ lies in the open right half-plane. There the principal logarithm gives $-\log(1-z_P(s))=\sum_{k\ge1}z_P(s)^k/k$. Uniformly on $E$,
$$
\left|\frac{z_P(s)^k}{k}\right|
\le (NP)^{-\sigma_0}\,\frac{2^{-(k-1)\sigma_0}}{k},
\qquad
\sum_P\sum_{k\ge1}\sup_{s\in E}\left|\frac{z_P(s)^k}{k}\right|
\le\frac{\sum_P(NP)^{-\sigma_0}}{1-2^{-\sigma_0}}.
$$
This proves absolute and locally uniform convergence on the product index, so the sums over primes and powers can be interchanged. Exponentiating the sum gives the Euler product. For its agreement with the ideal series use the finite-prime expansion by unique factorization and the summable ideal majorant when exhausting the primes. This is the same identification used in the ray-class companion. The sum of the local logarithms is a holomorphic logarithm of the ideal series on this half-plane. [Euler logs in the ray-class companion](18-ray-class-l-nonvanishing.md)

For the Mellin step take a continuous $w$ supported in $[a,b]\subset(0,\infty)$ and let $S_w(t)=\sum_I X(I)w(tNI)$. Given $t>0$, the norm cutoff $NI\le b/t$ makes the sum finite. For a nonempty compact $E$ as above let $\sigma_1=\max_{s\in E}\Re s$. The substitution $y=tNI$ yields the uniform bound
$$
\int_0^\infty\sup_{s\in E}
  |X(I)w(tNI)t^{s-1}|\,dt
\le H(NI)^{-\sigma_0}
\int_a^b |w(y)|\max(y^{\sigma_0-1},y^{\sigma_1-1})\,dy .
$$
Indeed $t^{\Re s-1}\,dt$ becomes $(NI)^{-\Re s}y^{\Re s-1}\,dy$ for each $s$, and the change of variable is independent of $s$. Summing the bound proves absolute integrability of the family, permitting the exchange in the original half-plane. The zero weight on the zero ideal in the archive makes its integrand identically zero, so the change of variable is only needed at positive norms. This supplies $\int_0^\infty S_w(t)t^{s-1}\,dt=M_w(s)D_X(s)$ with the notation of the published companion. Its subsequent continuation and Landau argument use additional inputs. Algebraic selection of coprime representatives belongs to [Chapter 17's companion](17-coprime-class-representatives.md). [Published Mellin argument](18-ray-class-l-nonvanishing.md#from-the-smoothed-lattice-estimate-to-the-entire-continuation)

## Example 2. Quadratic splitting and a real quadratic calculation

For a quadratic field the identity $\sum_{P\mid p}e(P/p)f(P/p)=2$ gives exactly the following types. The Euler factor of the untwisted series depends on the residue degrees, with a factor for each distinct prime. Put $u=p^{-s}$.

| Type of $p$ | Pairs $(e,f)$ | Ideal norms supported above $p$ | Local factor |
|---|---|---|---|
| Split | $(1,1),(1,1)$ | $p^k$ has multiplicity $k+1$ | $(1-u)^{-2}$ |
| Inert | $(1,2)$ | $p^{2j}$ has multiplicity $1$, and odd exponents give $0$ | $(1-u^2)^{-1}$ |
| Ramified | $(2,1)$ | $p^k$ has multiplicity $1$ | $(1-u)^{-1}$ |

For $K=\mathbb Q(\sqrt2)$ the integer ring is $\mathbb Z[\sqrt2]$. Write $r=\sqrt2$. At $7$, $T^2-2$ has the roots $\pm3$, giving $(7,r-3)$ and $(7,r+3)$ of norm $7$. At $3$ there is no root, so $(3)$ is prime of norm $9$. At $2$ the ideal $(r)$ has quotient $\mathbb F_2$ and $(r)^2=(2)$. At $s=2$ the three factors for $7,3,2$ respectively are $2401/2304$, $81/80$ and $4/3$. The two prime ideals at $7$ already give three ideals of norm $49$. Multiplying by the unique ideal of norm $9$ gives three ideals of norm $441$. Their untwisted contribution is $3\cdot441^{-s}$. The arithmetic uses the residue quotients in the monogenic ring and unique ideal factorization. [Chapter 18, the degree identity](18-auditing-the-published-layer-case-studies.md#18337-how-the-prime-layers-add-up-to-the-extension-degree)

## Boundary at one

Over $\mathbb Q$ the nonzero ideals $(n)$ have norm $n$. At $\sigma=1$, each block $2^j\le n<2^{j+1}$ contributes at least $1/2$ to the ideal sum, so it diverges. The prime sum also diverges at $1$. Using the same finite-prime comparison as Chapter 2, if $\sum_p p^{-1}$ were finite then $-\log(1-p^{-1})\le2/p$ would make $\prod_{p\le T}(1-p^{-1})^{-1}$ uniformly bounded. Its positive geometric expansion includes $1/n$ for every $n\le T$, contradicting the harmonic lower bound. This argument uses finite products and the independently established harmonic divergence. In the ray-class application, conclusions at $1$ concern the continued function and require the separate continuation and nonvanishing arguments. The convergence theorem here concerns $\Re s>1$. [Chapter 2, the finite-prime comparison](02-functional-equations-and-primitive-characters.md#natural-number-euler-product)

## Lean declarations and reading boundary

The read-only A2 archive is pinned by joined `lean.tar.gz` SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, with Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. A2 paths below are relative to `lean/src/Development/AbelianVarietyTheory/Proofs/`. The source record gives the line ranges down to the count and the convergence estimate. [Source record](../sources/SOURCES.md#ch18-ideal-norm-sources)

| Declaration or call | What the proof uses |
|---|---|
| `NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop`, `tendsto_norm_le_div_atTop₀` in Mathlib `NumberTheory/NumberField/Ideal/Asymptotics.lean:42–145` | Inverse-class multiplication, the truncated fundamental cone in the ideal lattice, the torsion correction and the sum over classes. [Lean, read] |
| `LSeriesSummable_of_sum_norm_bigO_and_nonneg`, Mathlib `NumberTheory/LSeries/SumCoeff.lean:45–92` and `summable_mul_of_bigO_atTop'`, `NumberTheory/AbelSummation.lean:328–364,378–397` | The partial-summation bound and the integrable majorant. [Lean, read] |
| `GlobalTheory.Mem.lseriesSummable_card_absNorm`, `finite_absNorm_fiber`, `summable_norm_absNorm_cpow`, `IwasawaDecomposition/RayLSeriesEulerProduct.lean:89–129` | The natural-number series, finite fibres, and regrouping with the separate norm-zero term. [Lean, read] |
| `GlobalTheory.countable_ideal_and_summable_absNorm_rpow`, `AdelicLatticeProofs/CountableIdealSummableAbsNormRpow.lean:12–30` | Countability and the two real-power sums. [Lean, read] |
| `GlobalTheory.Mem.RayData.coef_eq_tsum`, `lseries_eq_exp_tsum`, `IwasawaDecomposition/RayLSeriesEulerProduct.lean:133–229` | Character values of norm one on a finite group, the coefficient sum in each norm fibre, and injective restriction to primes prime to the modulus. [Lean, read] |
| `GlobalTheory.tsum_ideal_mul_absNorm_cpow_eq_exp_tsum`, `AdelicLatticeProofs/TsumIdealMulAbsNormCpowEqExpTsum.lean:9–52` | Uses the complex norm estimate at lines 36–39. The shared product proof removes a finite set of primes, takes a dominated limit supported at the unit ideal and compares it with the exponential limit. See `IwasawaDecomposition/RayLSeriesEulerProduct.lean:9–87`. [Lean, read] |
| `GlobalTheory.idealCharacter_LSeries_continuation`, `AdelicLatticeProofs/IdealCharacterLSeriesContinuation.lean:152–188`, and `SmoothedSumMellin.mellin_sum`, `AdelicLatticeProofs/ExistsEntireMellinSmoothedDirichletSum.lean:76–151` | The first uses countability and weighted summability to call the Mellin producer. The second computes the absolute integrals and invokes exchange of integral and sum. [Lean, read] locally |
| `GlobalTheory.idealCharacterL_continuation_ne_zero_one`, `AdelicLatticeProofs/IdealCharacterLContinuationNeZeroOne.lean:79–88` | The prime component is passed to the existing Euler-log obstruction at one. Inherited local reading. |

The earlier companion supplies the continuation theorem and its conditional nonvanishing proof. Its review applies to that work. The source comparison here records local reading of the named bodies. Independent review and Lean kernel replay of this companion are pending.

**Masullo's counterpart.** Chapter 3 of Masullo's draft supplies the broader Tate-thesis context. The declaration-by-declaration comparison here concerns the Alpöge–Claude archive and its Mathlib dependencies. [Source register](../sources/SOURCES.md#ch18-ideal-norm-sources)
