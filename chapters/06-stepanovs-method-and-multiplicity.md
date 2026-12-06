# Chapter 6. Stepanov's method and multiplicity over the integers

Part I closed at Corollary 5.6 (`level_gm_le_on_family_scales`,
`src/Development/AutomorphicArithmetic/PrimitiveCosets/LevelGmLeOnFamilyScales.lean:28`) [Lean, read]:
every target theorem of `src/Main.lean` follows from classical harmonic analysis once, at each
window scale $x$, we can inhabit the chain-existence predicate `CoreAtH`
(`src/Development/AutomorphicArithmetic/PrimitiveCosets/CoreAtH.lean:29`) [Lean, read] and the
Tate–Shafarevich window bound `VWin` (`src/Development/AutomorphicArithmetic/CharacterBoxes/ExistsPageN.lean:49`) [Lean, read].
Part II (Chapters 6–11) opens `CoreAtH` and `VWin`.

Before plunging into definite unitary groups, Weil representations, and Arakelov lattices, we have
to understand the **organizing idea** of the entire arithmetic engine. In his four-page announcement,
Alpöge explains where the architecture came from in three sentences [Paper; remark p. 1]:

> "In Stepanov's argument resolving Riemann over function fields one uses a divisor involving
> multiplicity. This argument is a descendant of Stepanov's, but multiplicity is hard to find over
> the integers, corresponding to something like differentiating whole numbers. ... The line: for the
> von Mangoldt sum of length $X$, Claude's suggested length of chain of theta lifts, in view of each
> mimicking multiplicity, was $\sqrt{X}$."

This chapter does two jobs:

1. **The classical function-field model (`[Expository]`, following `[Stepanov1969]`, `[Bombieri1973]`,
   `[Schmidt1976]`, `[HasseSchmidt1937]`):** We prove the Hasse–Weil square-root bound
   $\lvert \#C(\mathbb F_q) - (q + 1) \rvert \le 2g\sqrt{q}$ for hyperelliptic and smooth projective
   curves over finite fields from scratch by the **Stepanov–Bombieri auxiliary-polynomial method**,
   using zero intersection theory on surfaces and zero $\ell$-adic cohomology. Along the way we see
   precisely *why* multiplicity $m = 1$ gives only the trivial bound $O(q)$, *how* Hasse–Schmidt
   divided-power derivations $D^{(k)}$ interact with the Frobenius $q$-th power so that $m$ vanishing
   orders cost degree proportional to $m^2$ rather than $m q$, *why* optimizing $q/m + g m$ selects
   $m \asymp \sqrt{q}$, and *how* curve point counting converts directly into square-root bounds for
   multiplicative and additive character sums `[Weil1948]`, `[IwaniecKowalski2004]`.
2. **The formal P7 bridge to $\mathbb Z$ (`[Lean, read]` on node `P7`):** We inspect the actual Lean
   files of node `P7` — `MeanBoundSecondForm.lean`, `WeightedMeanData.lean`,
   `QuotientSlopeBoundsWith.lean`, `src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean`, `src/Formalism/SizeWindowBrackets/SChain.lean`, `DataParams₂.lean`,
   `EvenCeil.lean`, and `TieGlobal.lean` — and prove in full human prose the archive's unconditional
   algebraic deduction `each_unit_bound_statement` (`src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:175`) [Lean, read]. Doing
   so reveals an exact structural isomorphism between Stepanov's zero-versus-pole inequality over
   $\mathbb F_q(x)$ and the archive's 11-clause package `SizeData₂` (`src/Formalism/SizeWindowBrackets/SChain.lean:17`) [Lean, read],
   while keeping a strict line between the elementary algebra genuinely proved in `P7` (`[Lean, read]`)
   and the deep arithmetic hypotheses packaged as `structure` fields (`[Lean]` / `[Open]`).

---

The host geometry supplies the pure signatures used by `gram0Def` and the finite adelic sign change. [Pure host signatures (§6.4.16)](#6416-producing-pure-signatures-from-the-host-spaces) · [Finite adelic norm minus one (§6.4.17)](#6417-producing-the-finite-adelic-element-of-norm-minus-one)

At a chosen finite place, global integers are dense in the upper completed valuation ring. A compactness argument identifies that ring with the integral closure of the lower completed integers for the trace calculation in Chapter 11. [Local integers and closed integral closure](06-local-integers-and-closed-integral-closure.md)

The compact integer ball also forces the first positive valuation depth. The companion links the existing general proof to the finite-place instances and gives a complete dense-value example with finite residue field. [Compact valuation rings force discreteness](06-compact-valuation-rings-force-discreteness.md)

<a id="crystalline-period-module"></a>

The crystalline period module follows the fixed-ratio and stable-line inputs to the local comparison. [Tensor injectivity and stable lines (§6.4.18)](#crystalline-tensor-and-lines) · [Gauss endpoint and slope (§6.4.19)](#acris-gauss-slope) · [Localization and completion (§6.4.20)](#acris-gauss-extension)

The field and injection used in the ratio argument come from the principal adic parameter. [The de Rham field (§6.4.31)](#bdr-field-production) · [A core for the same local model (§6.4.32)](#fitted-local-period-core) · [The integral crystalline logarithm (§6.4.33)](#integral-crystalline-logarithm) · [The Teichmüller lift (§6.4.38)](#perfection-teichmuller-limit) · [Exact root towers (§6.4.39)](#perfection-exact-root-towers)

The uniformizer and the original fraction field give a coefficient test for irreducibility in the chapter’s extension examples. [Eisenstein irreducibility and shifted polynomials](EISENSTEIN_IRREDUCIBILITY_AND_SHIFTED_POLYNOMIALS_TEXTBOOK_EN.md)

The polynomial calculation between exact root towers, Eisenstein and the Gauss slope explains how the largest tie index counts roots on a closed boundary. [Last dominant coefficients and roots in a closed ball](NONARCHIMEDEAN_CLOSED_BALL_ROOT_COUNT_TEXTBOOK_EN.md)

For a restricted series, division and preparation give a monic polynomial carrying the zeros on the closed unit disc. [Weierstrass division and preparation on the closed unit disc](WEIERSTRASS_DIVISION_AND_PREPARATION_ON_THE_CLOSED_DISC_TEXTBOOK_EN.md)

The coefficients of a formal inverse can be extracted using a formal residue change of variable. [Lagrange–Bürmann inversion of formal power series](06-lagrange-burmann-inversion.md)

Minimizing the last Gauss index gives a generator for each ideal, and the prepared polynomial describes the quotient and its residue fields. [Ideals in the one-variable Tate algebra](IDEALS_IN_THE_ONE_VARIABLE_TATE_ALGEBRA_TEXTBOOK_EN.md)

A triangular coordinate change and the resulting finite free quotient give finite generation in any finite number of variables. [Noetherianity of finite-variable Tate algebras](NOETHERIANITY_OF_FINITE_VARIABLE_TATE_ALGEBRAS_TEXTBOOK_EN.md)

The finite remainders also give finite normalization of prime quotients, finite residue fields and the evaluation description of closed polydisc points. [The affinoid weak Nullstellensatz and points of the closed polydisc](AFFINOID_WEAK_NULLSTELLENSATZ_TEXTBOOK_EN.md)

For an ordinary polynomial algebra, a triangular change separates the degrees of the finitely many terms of a relation. The resulting monic equation gives a finite module over a smaller subalgebra, even over a finite field. [Noether normalization over an arbitrary field](NOETHER_NORMALIZATION_TEXTBOOK_EN.md)

The strong form uses finite normalization to separate a nonnilpotent class from zero at a closed point and identifies each radical with the vanishing ideal of its zeros. [Classical algebra companion](AFFINOID_STRONG_NULLSTELLENSATZ_TEXTBOOK_EN.md)

A bounded inverse coordinate cuts a closed annulus out of the bidisc. Eliminating the mixed powers gives bilateral Laurent series and a norm controlled by the two endpoint Gauss norms. [Closed annulus companion](CLOSED_ANNULUS_LAURENT_SERIES_AND_NORMS_TEXTBOOK_EN.md)

The same Laurent monomial must strictly dominate on both boundary circles for an analytic inverse to exist. The companion proves the two extremal-index identities and computes inverse errors and finite-extension zeros. [Closed-annulus units](ANALYTIC_UNITS_ON_THE_CLOSED_ANNULUS_TEXTBOOK_EN.md)

Over a complete discretely valued field, the same slope data give factors over the base field and a single-segment irreducibility test. [Newton slope factorization and single-segment irreducibility](NEWTON_SLOPE_FACTORIZATION_TEXTBOOK_EN.md)

Over the real numbers, signed Euclidean remainders count distinct roots between ordered endpoints. The companion separates that count from multiplicity and proves that exact rational subdivision terminates. [Sturm chains, repeated roots, and real root isolation](STURM_CHAINS_AND_REAL_ROOT_ISOLATION_TEXTBOOK_EN.md)

For finite polynomial ideals over a field, S-polynomials account for leading-term cancellation. The companion proves termination, recovers exact membership identities in the original generators, and computes elimination ideals. [Buchberger’s criterion, ideal membership, and lexicographic elimination](BUCHBERGER_CRITERION_AND_LEXICOGRAPHIC_ELIMINATION_TEXTBOOK_EN.md)

The residue arguments use algebraic Galois approximation and completion. [The de Rham fixed field (§6.4.34)](#bdr-fixed-field) · [Nonzero twists (§6.4.35)](#nonzero-tate-twist-vanishing) · [Ax approximation (§6.4.36)](#ax-nearby-fixed-points) · [Recovering a closed subgroup (§6.4.37)](#krull-closure-fixed-field) · [Separating left cosets (§6.4.41)](#closed-subgroup-coset-separation) · [Constructing the Krull topology (§6.4.42)](#group-filter-basis-to-krull-topology)

The local coefficient step for the prismatic datum uses the normalized Frobenius matrix of a quasi-logarithm basis. [Adapted Frobenius matrices (§6.4.21)](#6421-why-the-frobenius-matrix-in-an-adapted-basis-is-a-unit) · [First torsion group (§6.4.22)](#6422-reading-the-second-block-on-the-first-torsion-group)

The local period comparison uses three steps. [Potentially semistable rank (§6.4.24)](#dpst-unramified-rank-bound) · [Full-rank comparison (§6.4.25)](#period-ring-full-rank-surjectivity) · [Crystalline period matrices (§6.4.25.3)](#crystalline-period-matrix-and-frobenius) · [Fixed coordinates (§6.4.26)](#semilinear-coordinate-descent) · [Restriction datum (§6.4.27)](#potentially-crystalline-restriction) · [Crystallinity up a finite extension (§6.4.28)](#crystalline-up-and-unramified-action) · [Crystalline to semistable (§6.4.29)](#crystalline-to-semistable) · [Crystalline ratio descent (§6.4.30)](#crystalline-ratio-descent)

## 6.1 Motivation

### 6.1.1 Why multiplicity beats the trivial bound without algebraic geometry

Let $C$ be a smooth projective geometrically connected curve of genus $g \ge 1$ over the finite
field $\mathbb F_q$, with $N_1 := \#C(\mathbb F_q)$ rational points. For an elliptic curve ($g = 1$)
given in affine Weierstrass form
$$E : y^2 = f(x) = x^3 + a x + b, \qquad 4a^3 + 27b^2 \neq 0 \text{ in } \mathbb F_q \quad (\operatorname{char}\mathbb F_q \neq 2, 3),$$
each $x_0 \in \mathbb F_q$ yields $1 + \chi_2(f(x_0)) \in \{0, 1, 2\}$ affine points $(x_0, y_0) \in E(\mathbb F_q)$,
where $\chi_2 : \mathbb F_q^\times \to \{\pm 1\}$ (extended by $\chi_2(0) = 0$) is the quadratic
character. Including the point at infinity $P_\infty$,
$$N_1 = \#E(\mathbb F_q) = 1 + \sum_{x_0 \in \mathbb F_q} \bigl(1 + \chi_2(f(x_0))\bigr)
= q + 1 + \sum_{x_0 \in \mathbb F_q} \chi_2(f(x_0))$$
[Expository]. The trivial bound $\lvert \chi_2(f(x_0)) \rvert \le 1$ gives only $1 \le N_1 \le 2q + 1$,
missing the square-root Hasse–Weil bound $\lvert N_1 - (q + 1) \rvert \le 2\sqrt{q}$ `[Hasse1936]`,
`[Weil1948]` by a full power $q^{1/2}$.

How could pure polynomial algebra ever see $\sqrt{q}$? Try first the naive polynomial method at
**multiplicity $m = 1$** [Expository]. Over a prime field $\mathbb F_p$ ($p \ge 5$), Euler's
criterion says that for $x_0 \in \mathbb F_p$,
$$f(x_0) \text{ is a nonzero square in } \mathbb F_p \iff f(x_0)^{(p-1)/2} \equiv 1 \pmod p.$$
The single polynomial $P_{\mathrm{naive}}(x) := f(x)^{(p-1)/2} - 1 \in \mathbb F_p[x]$ is nonzero of
degree $\frac{3(p-1)}{2}$ and vanishes at every $x_0 \in \mathbb F_p$ where $f(x_0) \in (\mathbb F_p^\times)^2$.
Each such $x_0$ contributes **two** points $(x_0, \pm y_0)$ to $E(\mathbb F_p)$ and at least **one**
root to $P_{\mathrm{naive}}$, so the number $N_+$ of such $x_0$ satisfies $N_+ \le \frac{3(p-1)}{2}$ —
worse than the trivial bound $N_+ \le p$!

Now watch what changes if we can manufacture a nonzero polynomial $H(x) \in \mathbb F_p[x]$ (or a
rational function $\Phi \in \mathbb F_q(C)$) that vanishes at every rational point not to order $1$,
but to **multiplicity $m \ge 1$** [Expository]:

1. **Zero-count lower bound from multiplicity:** If $\Phi \neq 0$ vanishes to order $\ge m$ at each
   of $N$ distinct points, then the total number of zeros of $\Phi$ (counted with multiplicity) is at
   least $m \cdot N$. Since a rational function on a projective curve has as many zeros as poles,
   $$m \cdot N \le \deg(\Phi)_\infty \implies N \le \frac{\deg(\Phi)_\infty}{m}.$$
   Notice the division by $m$! Any pole cost that was independent of $m$ (say of size $\approx q$)
   immediately shrinks from $q$ to **$q / m$**!
2. **Why differentiating $x^q$ is "free":** Why doesn't forcing $m$ derivatives to vanish at every
   point of $\mathbb F_q$ blow up $\deg(\Phi)_\infty$ to $m \cdot q$, cancelling the division by $m$?
   Because on $\mathbb F_q$, **every element satisfies $x_0^q = x_0$, while in the polynomial ring
   $\mathbb F_q[x]$ the $q$-th power $x^q$ has vanishing derivatives up to order $q - 1$**! More
   precisely, for the Hasse–Schmidt divided-power operators $D^{(k)}$ (`[HasseSchmidt1937]`, Section 6.3),
   $$D^{(k)}\bigl(u(x)^q\bigr) = 0 \qquad \text{for every } 1 \le k < q.$$
   Consequently, if we build $\Phi$ as a linear combination of low-degree basis functions multiplied
   by $q$-th powers,
   $$\Phi = \sum_{i = 1}^{M} s_i\,u_i^q,$$
   then applying $D^{(0)}, D^{(1)}, \dots, D^{(m-1)}$ ($m \le q$) **never differentiates the high-degree
   factor $u_i^q$**! Each derivative $D^{(k)}\Phi = \sum_i (D^{(k)} s_i) u_i^q$ lands in a space
   whose pole order grows only with the tiny "coefficient" functions $s_i$, not with $m \cdot q$!
3. **Linear-algebra dimension vs. degree (`[Stepanov1969]`, `[Bombieri1973]`):** Choosing $M$ large
   enough that the number of free coefficients in $(s_1, \dots, s_M)$ strictly exceeds the number of
   linear constraints imposed by $D^{(0)}\Phi = \dots = D^{(m-1)}\Phi \equiv 0$ on Frobenius points
   forces the pole degree $\deg(\Phi)_\infty$ to look like
   $$\deg(\Phi)_\infty \approx q \cdot (\text{small shift}) + c_g\,m^2 + m q / (\dots),$$
   so dividing by $m$ produces a bound with the signature two-term shape
   $$\frac{q}{m} + c_g\,m.$$
   Minimizing $\frac{q}{m} + c_g m$ over $m$ forces **$m \asymp \sqrt{q}$**, yielding an upper bound
   of order $q + O_g(\sqrt{q})$ — and pairing the upper bound over extensions $\mathbb F_{q^n}$ (or
   on quadratic twists) sharpens the constant to the exact Hasse–Weil bound $2g\sqrt{q}$!

The [finite-grid multiplicity companion](06-multiplicity-schwartz-zippel.md) shows how the same translation coefficients give a degree budget on a product of finite sets. Its fiber proof recovers a nonzero one-variable slice by applying a Hasse derivative to the polynomial before specializing.

### 6.1.2 Why "multiplicity over $\mathbb Z$" needs a new mechanism

Look back at Equation (5.2.2) in Chapter 5 (`proposition_size_bound`,
`src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LipschitzWeightAndMinimum.lean:507`) [Lean, read]:
the normalized prime-sum bound in `core_gm` had the *exact same* algebraic shape,
$$\Lambda.\mathrm{Gm}(x) \lesssim \frac{x}{m} + m\,x^{O(\varepsilon)} \qquad\text{optimized at}\qquad m \asymp x^{1/2}!$$
Why couldn't Riemann, Landau, or Stepanov simply write down an auxiliary polynomial over $\mathbb Z$
with multiplicity $m \approx \sqrt{x}$? Three fundamental obstructions separate $\mathrm{Spec}\,\mathbb Z$
from a curve $C / \mathbb F_q$ [Expository]:

1. **No global constant field and no Frobenius endomorphism on $\mathbb Z$:** Over $\mathbb F_q(x)$,
   $\mathbb F_q$ is a subfield of constants ($D^{(1)} c = 0$ for all $c \in \mathbb F_q$) and
   $u \mapsto u^q$ is a ring endomorphism fixing $\mathbb F_q$ pointwise while annihilating
   $D^{(1)}, \dots, D^{(q-1)}$. Over $\mathbb Z$, any integer $n$ satisfies $(d/dn)(n) = 1$: there is
   no non-identity ring endomorphism of $\mathbb Z$, and reducing modulo $p$ changes the base ring
   at every prime $p$!
2. **Product formula vs. Riemann–Roch:** Over $\mathbb Z$ (or a number field $E$), the analogue of
   "$\#\text{zeros} = \#\text{poles}$" is the **Arakelov product formula** $\sum_v \log\lvert \alpha \rvert_v = 0$
   for $\alpha \in E^\times$, upgraded on higher-rank Hermitian vector bundles over $\mathrm{Spec}\,\mathcal O_E$
   to **Bost's slope inequality** (`Data.SlopeIneq`, `src/Formalism/RankGapBounds/MeanBoundSecondForm.lean:151` [Lean, read],
   instantiating the abstract `Prop` `Formalism.HN.SlopeIneq` at
   `src/Formalism/HarderNarasimhan/Statement.lean:91` whose full proof at
   `src/Formalism/HarderNarasimhan/HarderNarasimhanProofs/SlopeIneq.lean:507` is read in Chapter 9
   [Lean, read]): if a nonzero $\mathcal O_E$-linear
   evaluation map between Hermitian lattices is highly divisible by prime ideals $\mathfrak p \mid p$
   at finite places while having bounded archimedean operator norm at infinite places, then the sum
   of its $\mathfrak p$-adic valuation orders is bounded above by the archimedean height plus slope
   spread!
3. **Replacing $D^{(0)}, \dots, D^{(m-1)}$ by an $m$-step chain of theta lifts:** If high $p$-adic
   valuation $\operatorname{ord}_{\mathfrak p}(\det \text{ or period}) \ge m \cdot (\text{signal})$
   at primes $p$ inert in $K = \mathbb Q(\sqrt{-d})$ replaces $m$-fold vanishing $D^{(k)}\Phi(P) = 0$,
   how do we create $m$ independent layers of $p$-adic divisibility without squaring the archimedean
   height? According to Alpöge's note (`remark.pdf` p. 1, p. 3 item 2, and p. 4 items 8–10, 13–14)
   [Paper; remark pp. 1, 3–4], the archive replaces $m$ derivatives on one curve by **$m$ iterated theta lifts
   $U(X_0) \to U(X_1) \to \dots \to U(X_m)$ between totally definite unitary groups** over the CM
   host $E/F$ (Chapter 7), where each step twists by a carefully spaced Hecke character $\mu_j$ so
   that at primes $p$ inert in $K = \mathbb Q(\sqrt{-d})$, local supersingular/theta-kernel vanishing
   contributes one fresh unit of Riesz prime-sum divisibility (`SDiv = ∑ t, m * (...)`,
   `src/Formalism/RankGapBounds/RankGapProofs/WeightedMeanData.lean:129` [Lean, read]) while the congruence/Selmer cost per step stays linear
   in $m$ rather than quadratic!

---

## 6.2 Worked examples

Before proving the general theorems, we carry out two explicit calculations you can check with pen
and paper: first, an explicit multiplicity-$2$ Stepanov polynomial over $\mathbb F_5$ and $\mathbb F_7$
whose derivative vanishes at every rational $x$-coordinate; second, the $m$-optimization on a
hyperelliptic curve compared side-by-side with `evenCeil` and `mAt` in `EvenCeil.lean`.

### 6.2.1 Hand-computed Stepanov polynomial on $y^2 = x^3 + x + 1$ over $\mathbb F_5$ and $y^2 = x^3 + 2$ over $\mathbb F_7$

Let $p \ge 5$ be an odd prime, put $s := \frac{p - 1}{2}$ (note $s \equiv -2^{-1} \pmod p$), and let
$f(x) \in \mathbb F_p[x]$ be a monic squarefree cubic defining the elliptic curve $E : y^2 = f(x)$
over $\mathbb F_p$ [Expository].

At $m = 1$, $f(x)^s - 1$ had degree $3s = \frac{3(p-1)}{2}$ and gave nothing nontrivial. Let us ask
for **multiplicity $m = 2$** on the $x$-line, using a linear combination of $1$, $f(x)^s$, and the
Frobenius binomial $(x^p - x)$:
$$H_0(x) := P_0(x) + Q_0(x)\,f(x)^s \in \mathbb F_p[x].$$
Watch how differentiating $f(x)^s$ in $\mathbb F_p[x]$ stays inside $\mathbb F_p[x] + \mathbb F_p[x] f(x)^s$
once we multiply by $f(x)$! Since $s = \frac{p-1}{2}$,
$$f(x)\,\frac{d}{dx}\bigl(f(x)^s\bigr) = s\,f'(x)\,f(x)^s.$$
Therefore $f(x)\,H_0'(x) = P_1(x) + Q_1(x)\,f(x)^s$ with
$$P_1(x) = f(x) P_0'(x), \qquad Q_1(x) = f(x) Q_0'(x) + s\,f'(x) Q_0(x).$$
At any $x_0 \in \mathbb F_p$ where $f(x_0)$ is a **nonzero square** in $\mathbb F_p$, we have
$x_0^p - x_0 = 0$ and $f(x_0)^s = 1$, so $H_0(x_0) = P_0(x_0) + Q_0(x_0)$ and
$f(x_0) H_0'(x_0) = P_1(x_0) + Q_1(x_0)$. To make **both** vanish modulo $(x^p - x)$:

- Set $P_0(x) := -Q_0(x) + C(x)(x^p - x)$, so $P_0(x) + Q_0(x) = C(x)(x^p - x) \equiv 0 \pmod{x^p - x}$
  automatically!
- Differentiate $P_0(x)$ in characteristic $p$, where $(x^p - x)' = p x^{p-1} - 1 = -1$:
  $$P_0'(x) = -Q_0'(x) + C'(x)(x^p - x) - C(x) \equiv -Q_0'(x) - C(x) \pmod{x^p - x}!$$
- Substitute into $P_1 + Q_1$ modulo $(x^p - x)$: the $Q_0'$ terms cancel identically, leaving
  $$P_1(x) + Q_1(x) \equiv f(x)\bigl(-Q_0'(x) - C(x)\bigr) + f(x) Q_0'(x) + s\,f'(x) Q_0(x)
  = s\,f'(x) Q_0(x) - f(x) C(x) \pmod{x^p - x}!$$

Look at $s f'(x) Q_0(x) - f(x) C(x) = 0$: we can solve it **explicitly with zero linear algebra** by
choosing $Q_0(x) := f(x)$ and $C(x) := s\,f'(x)$! That gives the explicit closed-form Stepanov
polynomial
$$H_0(x) = f(x)\bigl(f(x)^{(p-1)/2} - 1\bigr) + \frac{p - 1}{2}\,f'(x)\,(x^p - x) \in \mathbb F_p[x]$$
together with its exact derivative (using $1 + \frac{p-1}{2} = \frac{p+1}{2}$ in $\mathbb F_p$)
$$H_0'(x) = \frac{p + 1}{2}\,f'(x)\bigl(f(x)^{(p-1)/2} - 1\bigr) + \frac{p - 1}{2}\,f''(x)\,(x^p - x)$$
[Expository]! Check three facts immediately:

1. **Guaranteed non-vanishing:** Since $f$ is monic of degree $3$, $\deg\bigl(f^{(p+1)/2}\bigr) = \frac{3(p+1)}{2}$,
   whereas $\deg\bigl(f'(x)(x^p - x)\bigr) = p + 2$. For every prime $p \ge 5$,
   $\frac{3(p+1)}{2} - (p + 2) = \frac{p - 1}{2} \ge 2 > 0$, so the two top degrees cannot cancel:
   $H_0(x)$ is **monic of exact degree $\frac{3(p+1)}{2}$**!
2. **Multiplicity at every affine point of $E(\mathbb F_p)$:** For each $x_0 \in \mathbb F_p$:
   - if $f(x_0) \in (\mathbb F_p^\times)^2$ (giving $2$ affine points $(x_0, \pm y_0) \in E(\mathbb F_p)$),
     then $x_0^p - x_0 = 0$ and $f(x_0)^{(p-1)/2} - 1 = 0$, so $H_0(x_0) = H_0'(x_0) = 0$ and
     $\operatorname{ord}_{x_0}(H_0) \ge 2$;
   - if $f(x_0) = 0$ (giving $1$ affine $2$-torsion point $(x_0, 0) \in E(\mathbb F_p)$), then
     $H_0(x_0) = 0 \cdot (-1) + 0 = 0$, so $\operatorname{ord}_{x_0}(H_0) \ge 1$.
   Summing over all $x_0 \in \mathbb F_p$ already proves, in four lines of Freshman algebra,
   $$\#E_{\mathrm{aff}}(\mathbb F_p) \le \sum_{x_0 \in \mathbb F_p} \operatorname{ord}_{x_0}(H_0)
   \le \deg H_0 = \frac{3(p + 1)}{2}, \qquad\text{so}\qquad \#E(\mathbb F_p) \le \frac{3}{2}p + \frac{5}{2} < 2p + 1!$$
3. **Explicit numerical check at $p = 5$ and $p = 7$:**
   - Take **$p = 5$ ($s = 2$) and $E : y^2 = f(x) = x^3 + x + 1$**. Evaluating $f(x) \bmod 5$ gives
     $f(0) = 1$, $f(1) = 3$ (non-square mod $5$), $f(2) = 11 \equiv 1$, $f(3) = 31 \equiv 1$, and
     $f(4) = 69 \equiv 4$, so $E(\mathbb F_5)$ has $8$ affine points plus $P_\infty$, i.e.
     $\#E(\mathbb F_5) = 9 = 5 + 1 + 3$ (saturating $\lvert 9 - 6 \rvert = 3 \le \lfloor 2\sqrt{5}\rfloor = 4$).
     Expanding $H_0(x) = (x^3 + x + 1)^3 - (x^3 + x + 1) + 2(3x^2 + 1)(x^5 - x)$ in $\mathbb F_5[x]$ gives
     $$H_0(x) = x^9 + 4x^7 + 3x^6 + x^4 + 2x^3 + 3x^2 = x^2(x - 2)^3(x - 3)^2(x - 4)^2 \in \mathbb F_5[x]!$$
     Notice how $H_0$ has degree $9$, vanishes to order $2, 3, 2, 2$ at $x_0 = 0, 2, 3, 4$ (and is
     nonzero, $H_0(1) = 4$, at the lone non-residue point $x_0 = 1$), and gives
     $\#E_{\mathrm{aff}}(\mathbb F_5) \le 2\lfloor 9/2 \rfloor = 8$, **hitting the exact point count
     $\#E(\mathbb F_5) = 9$ on the nose**!
   - Take **$p = 7$ ($s = 3$) and $E' : y^2 = f(x) = x^3 + 2$**. In $\mathbb F_7[x]$,
     $(x^3 + 2)^4 = x^{12} + 8x^9 + 24x^6 + 32x^3 + 16 \equiv x^{12} + x^9 + 3x^6 + 4x^3 + 2 \pmod 7$,
     while $3(3x^2)(x^7 - x) \equiv 2x^9 - 2x^3 \pmod 7$, so
     $$H_0(x) = (x^{12} + x^9 + 3x^6 + 3x^3) + (2x^9 - 2x^3)
     = x^{12} + 3x^9 + 3x^6 + x^3 = x^3(x^3 + 1)^3 = x^3(x - 3)^3(x - 5)^3(x - 6)^3 \in \mathbb F_7[x]!$$
     Without solving a single equation by brute force, the Stepanov combination factors cleanly into
     cubes at the exact four $x$-coordinates $\{0, 3, 5, 6\} \subset \mathbb F_7$ where $x^3 + 2 \in \{1, 2, 4\}$
     is a square!

### 6.2.2 Scaling the multiplicity $m$ on hyperelliptic curves vs. `evenCeil` in `EvenCeil.lean`

Why did $m = 2$ reduce the trivial coefficient $2p$ down to $\frac{3}{2}p$, and how does larger $m$
push the coefficient of $p$ all the way down to $1$ with a $O(\sqrt{p})$ remainder?

Suppose $y^2 = f(x)$ has odd degree $d = 2g + 1$ over $\mathbb F_q$ ($q$ odd; in Section 6.4 we allow
arbitrary $q = p^r$ using Hasse–Schmidt derivations $D^{(k)}$ so $m$ is *not* stopped by small
characteristic $p$!). When we build an auxiliary function $\Phi = \sum_{j=0}^1 \sum_{\ell=0}^{L-1} a_{j,\ell}(x) y^j x^{\ell q}$
with $\deg a_{j,\ell} \le K$ that vanishes to even multiplicity $m$ at every rational point
$P \in C(\mathbb F_q)$ [Expository]:

1. **Free parameters:** $2 L (K + 1)$ coefficients in $\mathbb F_q$.
2. **Linear constraints:** $m$ vanishing conditions ($k = 0, \dots, m - 1$), each reducing modulo
   $y^q = f(x)^{(q-1)/2} y$ and $x^q = x$ to a polynomial of degree at most
   $K + \frac{d(q-1)}{2} + (L - 1) + (m - 1)(d - 1)$ (or, in Bombieri's Riemann–Roch setup over
   $\mathbb F_{q^2}$ `[Bombieri1973]`, a section in $\mathcal L\bigl((m K' + q L')P_\infty\bigr)$).
   Requiring $\#\text{parameters} > \#\text{constraints}$ roughly sets $2 L \approx m\bigl(1 + \frac{d}{2K/q}\bigr)$,
   and dividing the pole order at $P_\infty$ by $m$ yields an upper bound of the form
   $$N_1 \le q + \frac{q}{L} + c_{d}\,L\,m \qquad\text{with } L \asymp m \asymp \sqrt{q},$$
   balancing $\frac{q}{m} + c_d m$ at **$m \asymp \sqrt{q}$**!

Now open `src/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EvenCeil.lean:11–25`
(read in full, `[Lean, read]`) and compare the archive's parameter schedule at scale $s = (x, \varepsilon)$:

```lean
def evenCeil (y : ℝ) : ℕ := 2 * ⌈y / 2⌉₊
def eAt : ℕ := Nat.clog 2 ⌈s.x ^ (2 + 8 * s.eps)⌉₊
def nAt : ℕ := 2 ^ eAt s
def mAt : ℕ := evenCeil (Real.sqrt (s.x * s.delta1))
def kAt : ℕ := evenCeil (s.x ^ (9 / 2 + 10 * s.eps))
```

Look at concrete numbers when $x = 10^4$ and $\varepsilon = 1/64 < 1/52$ (`Scale.delta1 = x^{-ε/8}`,
`src/Formalism/LocalRingCardinality/DataParams₂.lean:45` [Lean, read]):

- $\delta_1 = (10^4)^{-1/512} \approx 0.9822$, so $\sqrt{x\,\delta_1} \approx 99.10$, and
  `mAt = 2 * ⌈99.10 / 2⌉₊ = 100` — an **even** chain length $m = 100 = x^{1/2}$ (`Ranks.m_even`,
  `src/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EvenCeil.lean:51` [Lean, read]), playing the exact role of even vanishing multiplicity $m$!
- $x^{2 + 8\varepsilon} = (10^4)^{2 + 1/8} = 10^{8.5} \approx 3.16 \times 10^8$, so `eAt = 29` and
  `nAt = 2^29 = 536,870,912` — the size of the real $2$-cyclotomic host layer $\varphi.\mathrm{ord}$,
  which Alpöge compares (`remark.pdf` p. 4, item 11: *"Iwasawa tower via analogy to pigeonhole on
  $\mathbb F_{q^n}/\mathbb F_q$"* [Paper; remark p. 4]) to passing to a controlled field tower to
  create linear-algebra room!
- `kAt` $= 2\lceil (10^4)^{9/2 + 10/64}/2 \rceil = 4{,}216{,}965{,}034{,}285{,}822{,}486 \approx 4.22 \times 10^{18}$
  (`10^{18.625}`) — the auxiliary Hermitian rank parameter (`Ranks.k_even`, `:50`) chosen large enough
  that the word-ratio error $x m / k$ (`SZ.T2`) is negligible while $k / n^2 \approx 14.63 \le x^{1/2 - \varepsilon} \approx 86.60$
  (`SZ.T4`) stays well below the square-root barrier!

---

## 6.3 Definitions

We begin with the exact algebraic definitions of Hasse–Schmidt derivations and curve function fields
needed for Stepanov–Bombieri, followed by the formal definitions of node `P7` in the Lean archive.

### 6.3.1 Hasse–Schmidt higher derivations and curve function fields

The [rational function field companion](06-rational-function-fields-and-luroth.md) proves the degree formula and Lüroth’s theorem over arbitrary fields. Its characteristic-$p$ example shows why the substitution on a rational field and the extension across a separable algebraic step are distinct constructions.

The [Tsen companion](06-tsen-rational-function-field.md) proves that a form of degree $d>0$ in more than $d$ variables over $k(t)$ has a nonzero zero when $k$ is algebraically closed. Its search in bounded-degree polynomial coordinates leads to homogeneous coefficient equations, with a common zero supplied by Krull’s height theorem and the Nullstellensatz.

The [Mason–Stothers companion](06-mason-stothers.md) uses the ordinary derivative in characteristic zero. The Wronskian of a given polynomial relation must absorb each repeated factor with its multiplicity lowered by one. Comparing its degree in three ways proves polynomial abc and the polynomial Fermat corollary.

The [Artin–Schreier companion](06-artin-schreier.md) classifies the cyclic degree-$p$ extensions that arise from $y^p-y=a$. Its pole test applies over the rational function field, and its trace test governs the finite-field fibres in Corollary 6.4(2).

The [Riemann–Hurwitz companion](06-riemann-hurwitz.md) computes genus over the complex numbers by lifting cells and counting ramification. It compares this genus and the local indices with their function-field definitions in characteristic zero. Its two-sheeted examples explain the pole orders below, and its different calculation distinguishes the tame quadratic and wild Artin–Schreier settings of the later point-count applications.

Why do we need Hasse–Schmidt derivations rather than repeated ordinary differentiation $(d/dx)^k$?
Because over any field $K$ of prime characteristic $p > 0$, $(d/dx)^p(x^n) = n(n-1)\cdots(n-p+1)x^{n-p} = 0$
for **every** $n \ge 0$, so $(d/dx)^p \equiv 0$ identically! Thus ordinary derivatives cannot detect
vanishing multiplicity $m > p$ — which kills the $\sqrt{q}$ optimization whenever $q = p^r$ ($r \ge 3$)
has $\sqrt{q} = p^{r/2} > p$! Hasse and F. K. Schmidt `[HasseSchmidt1937]` solved this permanently by
dividing out $k!$ *before* reducing modulo $p$.

**Definition 6.1 (Hasse–Schmidt higher derivations on polynomials and function fields).** Let $K$ be
any field (in particular $K = \mathbb F_q$ or $\overline{\mathbb F}_q$) `[HasseSchmidt1937]`,
`[Schmidt1976]` [Expository]:

1. **On the polynomial ring $K[x]$:** Introduce a formal power-series indeterminate $T$ and consider
   the $K$-algebra homomorphism $\Delta_T : K[x] \to K[x][[T]]$ sending $x \mapsto x + T$. Define
   $K$-linear operators $D^{(k)} : K[x] \to K[x]$ ($k \ge 0$) as the Taylor coefficients of $\Delta_T$:
   $$F(x + T) = \sum_{k = 0}^{\infty} \bigl(D^{(k)} F\bigr)(x)\,T^k \qquad\text{in } K[x][[T]].$$
   Explicitly, on monomials $x^n$ ($n \ge 0$),
   $$D^{(k)}(x^n) = \binom{n}{k}\,x^{n - k} \quad (0 \le k \le n), \qquad D^{(k)}(x^n) = 0 \quad (k > n),$$
   where $\binom{n}{k} \in \mathbb Z$ is projected into $K$ (so $D^{(0)} = \mathrm{id}$, $D^{(1)} = d/dx$,
   and for $k! \neq 0$ in $K$, $D^{(k)} = \frac{1}{k!}(d/dx)^k$, whereas in characteristic $p > 0$
   $D^{(p)}(x^p) = \binom{p}{p} x^0 = 1 \neq 0$!).
2. **Unique extension to rational and separable algebraic functions:** Because $\Delta_T(F) = F(x) + \sum_{k \ge 1} (D^{(k)}F) T^k$
   has invertible constant term $F(x) \in K(x)^\times$ whenever $F \neq 0$, $\Delta_T$ extends
   uniquely to a field homomorphism $\Delta_T : K(x) \to K(x)((T))$, and by Hensel's lemma in the
   complete discrete valuation ring $L[[T]]$ to **any finite separable extension $L / K(x)$** (given
   an étale local parameter $t$ at a smooth point $P \in C(\overline{K})$ with completion
   $\widehat{\mathcal O}_{C,P} \cong \overline{K}[[t]]$, setting $f(t + T) = \sum_{k \ge 0} (D_t^{(k)} f)(t)\,T^k$
   defines $D_t^{(k)}$ on the whole function field $\overline{K}(C)$!).
3. **Riemann–Roch pole spaces $\mathcal L(r P_\infty)$:** Let $C / \mathbb F_q$ be a smooth projective
   geometrically connected curve of genus $g \ge 0$ with a fixed rational point $P_\infty \in C(\mathbb F_q)$.
   For each integer $r \ge 0$, write
   $$\mathcal L(r P_\infty) := \{0\} \cup \bigl\{u \in \mathbb F_q(C)^\times : \operatorname{div}(u) + r P_\infty \ge 0\bigr\}$$
   for the finite-dimensional $\mathbb F_q$-vector space of functions regular on $C \setminus \{P_\infty\}$
   with a pole of order at most $r$ at $P_\infty$. By the Riemann–Roch inequality (whose elementary
   lower bound $\dim_{\mathbb F_q}\mathcal L(r P_\infty) \ge r + 1 - g$ and equality for $r > 2g - 2$
   on plane/hyperelliptic curves require only counting monomials!), for a hyperelliptic curve
   $y^2 = f(x)$ of odd degree $d = 2g + 1$ with unique point $P_\infty$ at infinity,
   $\operatorname{ord}_{P_\infty}(x) = -2$, $\operatorname{ord}_{P_\infty}(y) = -d = -(2g+1)$, and
   $$\mathcal L(r P_\infty) = \operatorname{Span}_{\mathbb F_q}\bigl\{x^a y^b : a \ge 0,\ b \in \{0, 1\},\ 2a + (2g+1)b \le r\bigr\}$$
   has exact dimension $r + 1 - g$ for every $r \ge 2g$ `[Schmidt1976]`!

### 6.3.2 Formal P7 chain data (`Data`, `SizeData₂`, `evenCeil`, and `ChainTied`)

Now compare Definition 6.1 with how the Lean archive packages "multiplicity $m$ over $\mathbb Z$" in
node `P7`. Note carefully a naming detail in the archive that can confuse first-time readers: the
identifier `SizeData₂` appears in **two** namespaces [Lean, read]:

- `Formalism.BasicNotions.SizeData₂ (D : D7)` (`src/Formalism/LocalRingCardinality/DataParams₂.lean:76–182`)
  is a concrete **data `structure`** attached to a global unitary-chain datum `D : D7`, storing the
  scale `sc : Scale`, integer top/bottom cutoffs `aT, bT`, finite place support `supp`, per-lift
  inert-prime divisibility gains `gain j w`, Fourier/period terms `F j w`, congruence error exponents
  `E u j w`, and Harish-Chandra window bounds `win_thick`, `win_top`, `win_thin` (through `lenMN` at `:182`),
  while `namespace SizeData₂` (`:184–245`) defines the derived totals `Fo` (`:218`), `Ga` (`:220`),
  `Ee` (`:222`), `MAIN` (`:232`), and the `D`-level $Ш^1$ sum `VV l` (`:238`, depending on `D` and `l`
  without taking a `SizeData₂ D` term);
- `Formalism.LFunctionChainParameters.LChain.SizeData₂ (Dd : Data U0 W Top m f) (C : Consts) (Xpp : ℝ) : Prop`
  (`src/Formalism/SizeWindowBrackets/SChain.lean:17`) is the **11-clause `Prop` conjunction** on the
  abstract numerical record `Data U0 W Top m f` (`src/Formalism/RankGapBounds/MeanBoundSecondForm.lean:37`),
  bridged to `D7` by `TieGlobal`, `TieLocal`, `TieArith`, and `ChainTied`
  (`src/Formalism/SharpRestriction/GlobalSchurBounds/TieGlobal.lean:50,63,84,97`)!

The local period data stored on `D7` and their use in an inertia test are described in [§6.4.23](#local-record-inertia-polynomial).

**Definition 6.2 (Abstract Arakelov–Stepanov record `Data` and the 11-clause proposition `SizeData₂`, `src/Formalism/RankGapBounds/MeanBoundSecondForm.lean:37`, `src/Formalism/SizeWindowBrackets/QuotientSlopeBoundsWith.lean:19–35`, `src/Formalism/SizeWindowBrackets/SChain.lean:17`).**
Fix a finite index set $U_0$ (shift cosets in $H = \varphi.A$), nonempty finite word sets $W(u_0)$
($u_0 \in U_0$), a finite set `Top` of cardinality $n_T = \lvert TT \rvert$, chain length $m \in \mathbb N$,
and CM-type place count $f = 2\lvert H \rvert$. A record `Dd : Data U0 W Top m f` packages scalar
scales $(x, \varepsilon, a, b, b', k, L, L_a, B_0, N_c, \gamma, L'/L, v, \mathrm{lg}, \log\Gamma)$,
top thresholds $a_t$ ($t \in \mathrm{Top}$), place weights $w_{u_0, j, \rho} > 0$, word lattice
ranks $d(u_0, u) > 0$, level primes $T(u_0, u) > 0$, Hermitian minimum/maximum slopes
$(\mu_N, \mu_{\max, N}, \mu_M, \mu_{\max, M})$, word heights $h(u_0, u)$, per-lift congruence
losses $\mathrm{Ee}_J(u_0, u, j)$, dual target slopes $(\mu_{CC}, \mu_{\min, CC})$, total gains
$\mathrm{Ga}(u_0)$, Fourier shifts $\mathrm{Fo}(u_0)$, inert-prime sums $\mathrm{ASK}(u_0)$,
in-out losses $\mathrm{IO}(u_0)$, and near-orthogonality defect parameters $(\mathrm{HH}, \delta, \eta, e)$
[Lean, read].

Given nonnegative constants `C : Consts` (`src/Formalism/RankGapBounds/MeanBoundSecondForm.lean:15`) and $X'' \in \mathbb R$,
`SizeData₂ Dd C Xpp` (`src/Formalism/SizeWindowBrackets/SChain.lean:17–19`) is the conjunction of **eleven clauses** [Lean, read]:

1. `Dd.HidaSetting C` (`src/Formalism/RankGapBounds/MeanBoundSecondForm.lean:111`): positivity/ordering of scales, weights
   $w_{u_0,j,\rho} > 0$, lattice ranks $d(u_0, u) > 0$, $\mu_N \le \mu_{\max, N}$, $\bar\delta < 1$,
   and $0 \le \bar e \le 1/4$.
2. `Dd.DIV C` (`:118`, **the global divisibility inequality**): for every $(u_0, u)$,
   $$\mu_{CC}(u_0) + h(u_0, u) - \mathrm{Fo}(u_0)
   \le \sum_{t \in \mathrm{Top}} \Bigl[m\bigl(\mathrm{ph}(a_t) - a_t \log\Omega\bigr) - a_t \log T(u_0, u)\Bigr]
   + c_{\mathrm{Div}} n_T a L_a + c_{\mathrm{Div}} m (B_0 + N_c) x^{e_{\mathrm{Div}}\varepsilon},$$
   where $\mathrm{ph}(y) = y\log y - y$ and $\log\Omega = \gamma + \log(\pi / v) - \mathrm{LpL}$.
3. `EComp5 Dd C` (`src/Formalism/SizeWindowBrackets/QuotientSlopeBoundsWith.lean:24`, **congruence-loss concentration**):
   $\bigl\lvert \mathrm{Ee}(u_0, u) - m\,\mathrm{sum}_A\cdot\mathrm{lg} \bigr\rvert \le c_E m B_0$,
   where $\mathrm{Ee}(u_0, u) = \sum_{j=0}^{m-1} \mathrm{Ee}_J(u_0, u, j)$ and $\mathrm{sum}_A = \sum_t a_t$.
4. `Dd.HComp C` (`src/Formalism/RankGapBounds/MeanBoundSecondForm.lean:126`, **word-to-word height variation**): for all $u, u' \in W(u_0)$,
   $\bigl\lvert (h(u) + \mathrm{sum}_A\log T(u)) - (h(u') + \mathrm{sum}_A\log T(u')) \bigr\rvert \le c_H(n_T a L_a + m B_0)$.
5. `Count5 Dd C` (`src/Formalism/SizeWindowBrackets/QuotientSlopeBoundsWith.lean:27`, **level-prime size bracket**):
   $\log T(u_0, u)$ is bounded below by
   $\sum_{j=0}^{m-1} \frac{1}{f}\sum_{\rho=1}^f \log\bigl(w_{u_0,j,\rho} v / \pi\bigr) + m\,\mathrm{lg} - c_{\mathrm{Count}}(L_a + m^2 L_a / k)$,
   bounded above by $c_{\mathrm{Count}} m L$, and varies across $u, u' \in W(u_0)$ by at most $c_{\mathrm{Count}}\log k$.
6. `Dd.Slopes C` (`src/Formalism/RankGapBounds/MeanBoundSecondForm.lean:139`, **source lattice archimedean slopes**):
   $-c_{\mathrm{Slope}} n_T a L_a (1 + m/k) \le \mu_M(u_0, u)$ and $\mu_{\max, M}(u_0, u) \le c_{\mathrm{Slope}} n_T a L_a$.
7. `QuotientSlopeBoundsWith Dd C Xpp` (`src/Formalism/SizeWindowBrackets/QuotientSlopeBoundsWith.lean:19`, **quotient slope transfer across $m$ lifts**):
   $$\mu_M + \mathrm{Ga} + \mathrm{Fo} - \mathrm{Ee} - \mathrm{Lo}_5 \le \mu_N,
   \qquad
   \mu_{\max, N} \le \mu_{\max, M} + \mathrm{Ga} + \mathrm{Fo} - \mathrm{Ee} + c_{\mathrm{Sl1}} m B_0.$$
8. `LossBounds Dd C` (`:34`, **inert-prime vs. gain comparison**):
   $\mathrm{ASK}(u_0) - \mathrm{Ga}(u_0) \le \mathrm{Lo}_P$ and $\mathrm{IO}(u_0) \le \mathrm{Lo}_P$,
   where $\mathrm{Lo}_P = c_{\mathrm{Loss}} n_T m b\,x^{e_{\mathrm{Loss}}\varepsilon}$.
9. `Dd.SlopeIneq` (`src/Formalism/RankGapBounds/MeanBoundSecondForm.lean:151`, **Bost / Harder–Narasimhan near-orthogonal slope inequality**):
   for the rank-weighted mean slope $s(u_0) := \frac{\sum_u d(u)(\mu_N(u) - h(u))}{\sum_u d(u)}$ and
   slope spread $u_F(u_0) := \max_u(\mu_{\max, N}(u) - h(u)) - s(u_0) \ge 0$,
   $$s(u_0) - \log\lvert W(u_0) \rvert
   - (1 - \delta)^{-1}\Bigl(4 u_F \log\Bigl(1 + \frac{\mathrm{HH}}{u_F}\Bigr) + (\eta + 4\sqrt{e})\,\mathrm{HH}\Bigr)
   \le \mu_{CC}(u_0).$$
10. `Dd.HHBound C` (`:158`): $s(u_0) - \mu_{\min, CC}(u_0) \le \mathrm{HH}(u_0)$ and $0 < \mathrm{HH}(u_0) \le x^{c_{\mathrm{HH}}} b$.
11. `Dd.FParams` (`:161`): $0 \le \delta(u_0) \le \bar\delta$, $0 \le \eta(u_0) \le \bar\eta$, and $0 \le e(u_0) \le \bar e$.

---

## 6.4 Lemmas and proofs

We now give complete, self-contained proofs of (A) the classical Stepanov–Bombieri curve bound and
its exponential-sum corollaries over finite fields, and (B) the archive's algebraic P7 deduction
`each_unit_bound_statement` from `SizeData₂`.

### 6.4.1 Hasse–Schmidt derivations and the multiplicity criterion

[§8.4.10.3](08-hasse-iteration-p-typical-generators-and-kernels.md) uses the iteration law below to recover all Hasse operators in characteristic $p$ from their prime-power orders and computes the corresponding common kernels.


**Lemma 6.1 (Algebraic laws and multiplicity criterion for Hasse–Schmidt derivations).** *Let $K$ be
any field (of characteristic $0$ or $p > 0$), and let $(D^{(k)})_{k \ge 0}$ be the Hasse–Schmidt
derivations on $K[x]$ (or with respect to an étale local parameter $t$ in $\overline{K}[[t]]$ at a
smooth point $P$ of a curve $C / K$)* `[HasseSchmidt1937]`, `[Schmidt1976]` [Expository]:

1. *(Product / Leibniz rule)* *For all $F, G$ and $k \ge 0$,
   $D^{(k)}(FG) = \sum_{i + j = k} D^{(i)}F \cdot D^{(j)}G$.*
2. *(Composition / iteration rule)* *For all $i, j \ge 0$,
   $D^{(i)} \circ D^{(j)} = \binom{i + j}{i}\,D^{(i + j)}$.*
3. *($q$-th power annihilation in characteristic $p$)* *Suppose $\operatorname{char} K = p > 0$ and
   $q = p^r$ ($r \ge 1$). Then for every $U$ and every $k \ge 0$,*
   $$D^{(k)}(U^q) = \begin{cases} \bigl(D^{(k/q)} U\bigr)^q & \text{if } q \mid k,\\ 0 & \text{if } q \nmid k.\end{cases}$$
   *In particular, for every $F, U$ and every $0 \le k < q$, $D^{(k)}(F \cdot U^q) = (D^{(k)} F)\cdot U^q$.*
4. *(Exact vanishing-multiplicity criterion)* *Let $P \in C(\overline{K})$ be a smooth point with
   local uniformizer $t$ ($\operatorname{ord}_P(t) = 1$). For any $f \in \overline{K}(C)$ regular at
   $P$ and any integer $m \ge 1$,*
   $$\operatorname{ord}_P(f) \ge m \iff \bigl(D_t^{(k)} f\bigr)(P) = 0 \quad \text{for all } 0 \le k < m.$$

*Proof.*
(1) Since $\Delta_T(FG) = \Delta_T(F)\,\Delta_T(G)$ in $R[[T]]$ ($R = K[x]$ or $\overline{K}[[t]]$),
equating coefficients of $T^k$ in $\bigl(\sum_{i \ge 0} D^{(i)}F\,T^i\bigr)\bigl(\sum_{j \ge 0} D^{(j)}G\,T^j\bigr)$
immediately gives $\sum_{i+j=k} D^{(i)}F \cdot D^{(j)}G$.

(2) Introduce two commuting formal variables $S, T$. Expanding $F(x + S + T)$ first in $T$ and then
in $S$ gives $\sum_{j \ge 0} \sum_{i \ge 0} D^{(i)}(D^{(j)} F)\,S^i T^j$; expanding directly in
$(S + T)^n = \sum_{i+j=n} \binom{i+j}{i} S^i T^j$ gives $\sum_{i, j \ge 0} \binom{i+j}{i} D^{(i+j)}F\,S^i T^j$.
Comparing coefficients of $S^i T^j$ yields $D^{(i)} \circ D^{(j)} = \binom{i+j}{i} D^{(i+j)}$.

(3) In characteristic $p$, the Frobenius map $z \mapsto z^q$ ($q = p^r$) is a ring homomorphism on
$R[[T]]$ sending $T \mapsto T^q$. Hence
$$\sum_{k = 0}^{\infty} D^{(k)}(U^q)\,T^k = \Delta_T(U^q) = \bigl(\Delta_T(U)\bigr)^q
= \Bigl(\sum_{\ell = 0}^{\infty} (D^{(\ell)} U)\,T^\ell\Bigr)^q
= \sum_{\ell = 0}^{\infty} (D^{(\ell)} U)^q\,T^{\ell q}.$$
Matching powers of $T$ gives $D^{(k)}(U^q) = 0$ whenever $q \nmid k$ and $(D^{(k/q)}U)^q$ when $q \mid k$.
For $0 \le k < q$, only $j = 0$ in (1) has $q \mid j$, so $D^{(k)}(F U^q) = (D^{(k)}F)\,D^{(0)}(U^q) = (D^{(k)}F) U^q$.

(4) In the completion $\widehat{\mathcal O}_{C,P} \cong \overline{K}[[t]]$, write $f = \sum_{n = 0}^{\infty} c_n t^n$
($c_n \in \overline{K}$). Then $\operatorname{ord}_P(f) \ge m \iff c_0 = c_1 = \dots = c_{m-1} = 0$.
On the other hand, applying $\Delta_T(t^n) = (t + T)^n = \sum_{k=0}^n \binom{n}{k} t^{n-k} T^k$ and
evaluating at $t = 0$ (which corresponds to $P$) kills every term with $n > k$, leaving
$\bigl(D_t^{(k)} f\bigr)(P) = \binom{k}{k} c_k = c_k$ for all $k \ge 0$! Hence
$\operatorname{ord}_P(f) \ge m \iff (D_t^{(k)} f)(P) = 0$ for all $0 \le k < m$. $\square$

### 6.4.2 Linear independence of Frobenius powers and the Stepanov–Bombieri theorem

We now prove Bombieri's clean general version `[Bombieri1973]` of Stepanov's theorem `[Stepanov1969]`
for any smooth projective geometrically connected curve $C / \mathbb F_q$ of genus $g$ (assuming only
the Riemann–Roch inequality $\dim_{\mathbb F_q} \mathcal L(r P_\infty) \ge r + 1 - g$ and the degree
inequality $\#\text{zeros} \le \#\text{poles}$ for rational functions on $C$, both of which are
completely elementary on plane/hyperelliptic models `[Schmidt1976]`).

**Lemma 6.2 (Linear independence over Frobenius $q$-th powers).** *Let $C / \mathbb F_q$ be a smooth
projective geometrically connected curve with a rational point $P_\infty \in C(\mathbb F_q)$, and let
$u_1, \dots, u_B \in \mathcal L(\ell P_\infty)$ be $\mathbb F_q$-linearly independent functions. If
$s_1, \dots, s_B \in \mathcal L(r P_\infty)$ with **$r < q$**, then*
$$\sum_{b = 1}^{B} s_b\,u_b^q = 0 \text{ in } \mathbb F_q(C) \iff s_1 = s_2 = \dots = s_B = 0.$$
*(Classical: `[Bombieri1973]`, Lemma 1, p. 236.)* [Expository]

*Proof.* Suppose $s_1, \dots, s_B \in \mathcal L(r P_\infty)$ are not all zero. Because
$\operatorname{ord}_{P_\infty}$ is a discrete valuation on $\mathbb F_q(C)$ and $u_1, \dots, u_B$
are $\mathbb F_q$-linearly independent, Gaussian elimination over $\mathbb F_q$ produces a new basis
$u_1', \dots, u_B'$ of $\operatorname{Span}_{\mathbb F_q}(u_1, \dots, u_B)$ whose pole orders
$d_b := -\operatorname{ord}_{P_\infty}(u_b')$ satisfy $d_1 < d_2 < \dots < d_B$ in $\mathbb Z$; writing
$\sum_{b=1}^B s_b u_b^q = \sum_{b=1}^B s_b' (u_b')^q$ via the invertible $\mathbb F_q$-change-of-basis
matrix (using $(c u)^q = c u^q$ for $c \in \mathbb F_q$) leaves $s_b' \in \mathcal L(r P_\infty)$ not
all zero.

Now examine $\operatorname{ord}_{P_\infty}(s_b')$ for each $b$ with $s_b' \neq 0$: since $s_b'$ has
no poles outside $P_\infty$ and pole order at most $r$ at $P_\infty$, we have $\operatorname{ord}_{P_\infty}(s_b') \ge -r$;
on the other hand, if $\operatorname{ord}_{P_\infty}(s_b') > 0$, then $s_b'$ would be regular everywhere
on the projective curve $C$ and vanish at $P_\infty$, forcing $s_b' = 0$. Thus
$$-r \le \operatorname{ord}_{P_\infty}(s_b') \le 0, \qquad\text{so}\qquad
\operatorname{ord}_{P_\infty}\bigl(s_b' (u_b')^q\bigr) = \operatorname{ord}_{P_\infty}(s_b') - q d_b \in [-r - q d_b,\ -q d_b].$$
Because $d_1 < d_2 < \dots < d_B$ are integers and **$r < q$**, for every $b < b'$ we have
$-q d_{b'} \le -q(d_b + 1) = -q d_b - q < -q d_b - r$, so the intervals $[-r - q d_b, -q d_b]$ are
**pairwise disjoint**! By the strict ultrametric triangle inequality for $\operatorname{ord}_{P_\infty}$,
a nonempty sum of nonzero terms with pairwise distinct valuations at $P_\infty$ cannot vanish. $\square$

**Theorem 6.3 (The Stepanov–Bombieri theorem: Hasse–Weil bound for curves over finite fields).** *Let
$C / \mathbb F_q$ be a smooth projective geometrically connected curve of genus $g \ge 0$. Then*
$$\bigl\lvert \#C(\mathbb F_q) - (q + 1) \bigr\rvert \le 2g\sqrt{q}.$$
*(Classical: `[Hasse1936]` for $g = 1$, `[Weil1948]` for all $g$, elementary auxiliary-polynomial proof
by `[Stepanov1969]`, `[Bombieri1973]`, `[Schmidt1976]`.)* [Expository]

*Proof.* For $g = 0$, every smooth projective geometrically connected genus-$0$ curve over $\mathbb F_q$
is isomorphic to $\mathbb P^1_{\mathbb F_q}$ with $\#C(\mathbb F_q) = q + 1$; assume $g \ge 1$. We
prove the bound in three clean steps following `[Bombieri1973]` and `[Schmidt1976]`.

<a id="stepanov-auxiliary-vanishing"></a>

**Step 1: Stepanov upper bound $\#C(\mathbb F_Q) \le Q + C_0 Q^{1/2}$ over any large extension $\mathbb F_Q = \mathbb F_{q^n}$.**
Fix a base extension $\mathbb F_{q_1}$ over which $C$ has at least one rational point $P_\infty \in C(\mathbb F_{q_1})$,
and pick a separating variable $t \in \mathcal L((2g + 1)P_\infty) \setminus \mathbb F_{q_1}(C)^p$:
such a $t$ exists because $\dim_{\mathbb F_{q_1}}\mathcal L((2g+1)P_\infty) = g + 2$ whereas the subspace
of $p$-th powers lies inside $\bigl(\mathcal L(\lfloor (2g+1)/p \rfloor P_\infty)\bigr)^p$ of dimension at
most $\lfloor (2g+1)/2 \rfloor + 1 = g + 1 < g + 2$. Let $S_{\mathrm{ram}} \subset C(\overline{\mathbb F}_q) \setminus \{P_\infty\}$
be the finite locus where $dt$ vanishes or fails to be an étale uniformizer; since $\deg(\operatorname{div}(dt)) = 2g - 2$
and $-\operatorname{ord}_{P_\infty}(dt) \le 2g + 2$, we have $\lvert S_{\mathrm{ram}} \rvert \le 4g$
independently of any further field extension! Moreover, in the finite separable extension
$\mathbb F_{q_1}(C) / \mathbb F_{q_1}(t)$, differentiating the minimal polynomial of a primitive
generator $Y \in \mathcal L(c_1 P_\infty)$ inductively with respect to $\Delta_T$ produces a fixed
nonzero clearing element $R_1 \in \mathcal L(c_1 P_\infty) \setminus \{0\}$ (explicitly $R_1 = f(x)$
with $c_1 = 2(2g+1)$ and $c_C = 4g$ on any hyperelliptic model $y^2 = f(x)$ with $t = x$) and a
constant $c_C \ge 1$ depending **only on $(C, P_\infty, t)$** such that for every extension $\mathbb F_Q \supseteq \mathbb F_{q_1}$,
every $r \ge 0$, every $s \in \mathcal L_{\mathbb F_Q}(r P_\infty)$, and every $k \ge 0$,
$$R_1^k\,D_t^{(k)} s \in \mathcal L_{\mathbb F_Q}\bigl((r + c_C k) P_\infty\bigr).$$

Now let $\mathbb F_Q = \mathbb F_{q^n} \supseteq \mathbb F_{q_1}$ be a large extension, fix positive
integers $m, r, \ell$ satisfying **$m < Q$** and **$r < Q$**, let $u_1, \dots, u_B$ be an
$\mathbb F_Q$-basis of $\mathcal L_{\mathbb F_Q}(\ell P_\infty)$ ($B \ge \ell + 1 - g$ by Riemann–Roch),
and consider the Frobenius-power Ansatz
$$\Phi = \sum_{b = 1}^{B} s_b\,u_b^Q \in \mathcal L_{\mathbb F_Q}\bigl((r + Q\ell) P_\infty\bigr),
\qquad s_1, \dots, s_B \in \mathcal L_{\mathbb F_Q}(r P_\infty).$$
By Lemma 6.1(3) (since $0 \le k < m < Q$), $D_t^{(k)}\Phi = \sum_{b=1}^B (D_t^{(k)} s_b)\,u_b^Q$.
Evaluate at any rational point $P \in C(\mathbb F_Q) \setminus (\{P_\infty\} \cup S_{\mathrm{ram}})$:
because $u_b$ is regular at $P$ and defined over $\mathbb F_Q$, we have $u_b(P) \in \mathbb F_Q$,
whence **$u_b(P)^Q = u_b(P)$**! Thus at every such $P$,
$$(D_t^{(k)}\Phi)(P) = \sum_{b = 1}^{B} \bigl(D_t^{(k)} s_b\bigr)(P)\,u_b(P) = \Theta_k(P),
\qquad\text{where}\qquad
\Theta_k := \sum_{b = 1}^{B} \bigl(D_t^{(k)} s_b\bigr)\,u_b \in \mathbb F_Q(C).$$
Notice what happened to the pole order: whereas $\Phi$ has pole order $\le r + Q\ell$ at $P_\infty$,
each cleared constraint function $R_1^k \Theta_k$ has **no factor of $Q$** in its pole bound:
$$R_1^k\,\Theta_k \in \mathcal L_{\mathbb F_Q}\bigl((r + c_C k + \ell) P_\infty\bigr)
\subseteq \mathcal L_{\mathbb F_Q}\bigl((r + c_C m + \ell) P_\infty\bigr) \qquad (0 \le k < m)!$$
Consider the $\mathbb F_Q$-linear map $\mathcal T : \mathcal L_{\mathbb F_Q}(r P_\infty)^B \to \mathcal L_{\mathbb F_Q}\bigl((r + c_C m + \ell)P_\infty\bigr)^m$
sending $(s_1, \dots, s_B) \mapsto (R_1^0 \Theta_0, R_1^1 \Theta_1, \dots, R_1^{m-1}\Theta_{m-1})$:
- $\dim_{\mathbb F_Q}(\text{domain}) = B \cdot \dim_{\mathbb F_Q}\mathcal L(r P_\infty) \ge (\ell + 1 - g)(r + 1 - g)$;
- $\dim_{\mathbb F_Q}(\text{codomain}) \le m\,(r + c_C m + \ell + 1)$ (since $\dim_{\mathbb F_Q}\mathcal L(D P_\infty) \le D + 1$
  for every $D \ge 0$ by jet evaluation at $P_\infty$).

Set **$\ell := m + 2g - 1$** (so $\ell + 1 - g = m + g$). Then $\dim(\text{domain}) > \dim(\text{codomain})$
holds whenever $(m + g)(r + 1 - g - m) > m(r + c_C m + g)$, which rearranges to
$$g\,r > (c_C + 1)m^2 + (3g - 1)m + g(g - 1).$$
Choose
$$m := \Bigl\lfloor \frac{1}{2}\sqrt{\frac{g}{c_C + 2}}\,Q^{1/2} \Bigr\rfloor,
\qquad
r := \Bigl\lfloor \frac{c_C + 1}{g}\,m^2 + 3m + g \Bigr\rfloor + 1.$$
For all sufficiently large $Q$, we have $1 \le m < Q$ and $r \le \frac{c_C + 1}{4(c_C + 2)} Q + O_C(Q^{1/2}) < Q$.
Hence $\ker\mathcal T \neq \{0\}$: there exists $(s_1, \dots, s_B) \neq 0$ with $\Theta_0 = \dots = \Theta_{m-1} = 0$
identically in $\mathbb F_Q(C)$. Because $r < Q$, Lemma 6.2 guarantees **$\Phi \neq 0$**! At every point
$P \in C(\mathbb F_Q) \setminus (\{P_\infty\} \cup S_{\mathrm{ram}})$ where $R_1(P) \neq 0$ (all but at
most $c_1$ points), $(D_t^{(k)}\Phi)(P) = \Theta_k(P) = 0$ for all $0 \le k < m$, so Lemma 6.1(4) gives
$\operatorname{ord}_P(\Phi) \ge m$. Comparing total zeros with $\deg(\Phi)_\infty \le r + Q\ell$ yields
$$m\bigl(\#C(\mathbb F_Q) - 1 - 4g - c_1\bigr) \le r + Q(m + 2g - 1),$$
and dividing by $m \asymp Q^{1/2}$ balances $\frac{(2g-1)Q}{m}$ against $\frac{r}{m} \asymp m$ to prove
$$\#C(\mathbb F_Q) \le Q + \frac{(2g - 1)Q}{m} + \frac{r}{m} + 1 + 4g + c_1 \le Q + C_0\,Q^{1/2}$$
for every sufficiently large $n \ge n_0$, with a constant $C_0$ depending only on $(C, P_\infty, t)$!

**Step 2: From an upper bound $\#C(\mathbb F_{q^n}) \le q^n + C_0 q^{n/2}$ to the two-sided bound
$\lvert \#C(\mathbb F_{q^n}) - (q^n + 1) \rvert \le C_1 q^{n/2}$.**
How does a *one-sided* upper bound on points imply a *lower* bound too (`[Stepanov1969]`,
`[Bombieri1973]`, p. 239; `[Schmidt1976]`)? Let $t : C \to \mathbb P^1$ be our finite separable
morphism of degree $d_t := [\mathbb F_q(C) : \mathbb F_q(t)] \le 2g + 1$, and let $\widetilde{C} / \mathbb F_{q'}$
be the smooth projective curve corresponding to the Galois closure $M$ of $\mathbb F_{\bar q}(C) / \mathbb F_{\bar q}(t)$
(defined over some finite extension $\mathbb F_{q'} = \mathbb F_{q^{n_1}}$, with Galois group
$G = \operatorname{Gal}(M / \mathbb F_{q'}(t))$ and subgroup $H = \operatorname{Gal}(M / \mathbb F_{q'}(C))$
of index $[G : H] = d_t$). Above any point $x_0 \in \mathbb P^1(\mathbb F_{q^n})$ ($n_1 \mid n$) unramified
in $\widetilde{C} \to \mathbb P^1$ (all but $O_C(1)$ points of $\mathbb P^1$), Frobenius at $x_0$ defines
a conjugacy class $\mathrm{Frob}_{x_0} \subset G$:
- the number of $\mathbb F_{q^n}$-rational points of $C$ above $x_0$ equals the number of fixed cosets
  $\#\{g H \in G/H : \sigma g H = g H\}$ ($\sigma \in \mathrm{Frob}_{x_0}$);
- summing over the twists $\widetilde{C}^{(\tau)}$ of $\widetilde{C}$ by elements $\tau \in G$ (as in
  Bombieri `[Bombieri1973]`, p. 239, where $\tau$-twisted Frobenius fixes $y \in \widetilde{C}(\overline{\mathbb F}_q)$
  iff $y^{q^n} = \tau(y)$, so every $x_0 \in \mathbb P^1(\mathbb F_{q^n})$ unramified in $\widetilde{C}$
  lifts to **exactly $\lvert G \rvert$ points in total** across the $\lvert G \rvert$ twisted curves
  $\{\widetilde{C}^{(\tau)}\}_{\tau \in G}$: $\sum_{\tau \in G} \#\widetilde{C}^{(\tau)}(\mathbb F_{q^n}) = \lvert G \rvert(q^n + 1) + O_C(1)$!).
Applying Step 1's upper bound $\#\widetilde{C}^{(\tau)}(\mathbb F_{q^n}) \le q^n + C_\tau q^{n/2}$ to the
$\lvert G \rvert - 1$ twists $\tau' \neq \tau$ immediately forces the **matching lower bound** on the
remaining twist:
$$\#\widetilde{C}^{(\tau)}(\mathbb F_{q^n})
= \lvert G \rvert(q^n + 1) + O_C(1) - \sum_{\tau' \neq \tau} \#\widetilde{C}^{(\tau')}(\mathbb F_{q^n})
\ge q^n + 1 - \Bigl(\sum_{\tau' \neq \tau} C_{\tau'}\Bigr) q^{n/2} - O_C(1)!$$
And since each point of $C(\mathbb F_{q^n})$ outside ramification lifts to $\lvert H \rvert$ points
spread across the twists $\widetilde{C}^{(h)}$ ($h \in H$), summing over $h \in H$ gives the **two-sided
square-root estimate**
$$\bigl\lvert \#C(\mathbb F_{q^n}) - (q^n + 1) \bigr\rvert \le C_1\,q^{n/2} \qquad \text{for all } n_1 \mid n \text{ sufficiently large!}$$
(Note how effortlessly this goes on a hyperelliptic curve $y^2 = f(x)$: for any nonsquare $c \in \mathbb F_{q^n}^\times$,
every $x_0 \in \mathbb F_{q^n}$ with $f(x_0) \neq 0$ gives $2$ points either on $C : y^2 = f(x)$ or on
its quadratic twist $C_c : c y^2 = f(x)$, so $\#C(\mathbb F_{q^n}) + \#C_c(\mathbb F_{q^n}) = 2(q^n + 1)$
identically! An upper bound $q^n + C_0 q^{n/2}$ on $C_c$ IS the lower bound $q^n + 2 - C_0 q^{n/2}$ on $C$!)

**Step 3: Tensor-power amplification from $O_C(q^{n/2})$ to the exact constant $2g\sqrt{q}$.**
By Riemann–Roch (elementary divisor class finiteness on $C / \mathbb F_q$, `[Schmidt1976]`, Ch. IV),
the zeta function
$$Z(C/\mathbb F_q, T) := \exp\Biggl(\sum_{n = 1}^{\infty} \#C(\mathbb F_{q^n})\,\frac{T^n}{n}\Biggr)
= \frac{P_1(T)}{(1 - T)(1 - qT)}$$
is a rational function whose numerator $P_1(T) = \prod_{j = 1}^{2g} (1 - \alpha_j T) \in \mathbb Z[T]$
has degree $2g$, meaning $\#C(\mathbb F_{q^n}) = q^n + 1 - \sum_{j=1}^{2g} \alpha_j^n$ for all $n \ge 1$!
Also, by Serre/Riemann–Roch duality $\deg(K_C) = 2g - 2$, $Z(C, 1/(qT)) = q^{1-g} T^{2-2g} Z(C, T)$,
so the multiset of inverse roots $\{\alpha_1, \dots, \alpha_{2g}\}$ is closed under $\alpha_j \mapsto q / \alpha_j$.
Now confront $\sum_{j=1}^{2g} \alpha_j^n$ with Step 2's bound $\lvert \sum_{j=1}^{2g} \alpha_j^n \rvert \le C_1 q^{n/2}$
along all large multiples $n = k n_1$ ($k = 1, 2, \dots$): the radius of convergence of the rational
function
$$\sum_{k = 1}^{\infty} \Biggl(\sum_{j = 1}^{2g} (\alpha_j^{n_1})^k\Biggr) U^k
= \sum_{j = 1}^{2g} \frac{\alpha_j^{n_1} U}{1 - \alpha_j^{n_1} U}$$
is at least $q^{-n_1/2}$ because its coefficients are bounded by $C_1 (q^{n_1/2})^k$! Since nonzero
equal roots $\alpha_j^{n_1}$ merge with positive integer multiplicities (never cancelling!), no pole
$U = \alpha_j^{-n_1}$ can lie inside the open disk $\lvert U \rvert < q^{-n_1/2}$! Hence
$\lvert \alpha_j \rvert^{n_1} \le q^{n_1/2}$, i.e. $\lvert \alpha_j \rvert \le \sqrt{q}$, for every $j$!
Applying symmetry $\alpha_j \mapsto q/\alpha_j$ gives $\lvert q / \alpha_j \rvert \le \sqrt{q}$, so
**$\lvert \alpha_j \rvert = \sqrt{q}$ for every $1 \le j \le 2g$** — and at $n = 1$,
$$\bigl\lvert \#C(\mathbb F_q) - (q + 1) \bigr\rvert = \Bigl\lvert \sum_{j = 1}^{2g} \alpha_j \Bigr\rvert
\le \sum_{j = 1}^{2g} \lvert \alpha_j \rvert = 2g\sqrt{q}. \quad \square$$

### 6.4.3 Bridge to multiplicative and additive character sums over finite fields

In analytic number theory (`[IwaniecKowalski2004]`, Ch. 11), the immediate payoff of Theorem 6.3 is
square-root cancellation for complete character and exponential sums along curves.

**Corollary 6.4 (Weil bounds for quadratic character sums and Artin–Schreier exponential sums).**
*Let $\mathbb F_q$ be a finite field of characteristic $p$* `[Weil1948]`, `[Schmidt1976]`,
`[IwaniecKowalski2004]` [Expository]:

1. *(Multiplicative character sums)* *Suppose $p \neq 2$, let $\chi_2 : \mathbb F_q \to \{-1, 0, +1\}$
   be the quadratic character, and let $f(x) \in \mathbb F_q[x]$ be a monic squarefree polynomial of
   degree $d \ge 1$ (or more generally not a constant times a square in $\overline{\mathbb F}_q[x]$,
   with $d_0$ distinct roots in $\overline{\mathbb F}_q$). Then*
   $$\Bigl\lvert \sum_{x \in \mathbb F_q} \chi_2(f(x)) \Bigr\rvert \le (d_0 - 1)\sqrt{q} \le (\deg f - 1)\sqrt{q}.$$
2. *(Additive exponential sums)* *Let $\psi : \mathbb F_q \to \mathbb C^\times$ be a nontrivial additive
   character ($\psi(a) = e^{2\pi i \operatorname{Tr}_{\mathbb F_q/\mathbb F_p}(a)/p}$), and let
   $f(x) \in \mathbb F_q[x]$ have degree $d \ge 1$ with **$p \nmid d$**. Then*
   $$\Bigl\lvert \sum_{x \in \mathbb F_q} \psi(f(x)) \Bigr\rvert \le (d - 1)\sqrt{q}.$$

*Proof.*
(1) Write $f(x) = c\,g(x)^2 h(x)$ in $\mathbb F_q[x]$ with $c \in \mathbb F_q^\times$ and $h$ monic
squarefree of degree $d_1 := \deg h \ge 1$ (since $f$ is not a constant times a square in
$\overline{\mathbb F}_q[x]$). Because every root of $h$ in $\overline{\mathbb F}_q$ is a root of $f$
and any root of $g$ in $\mathbb F_q$ with $h(x) \neq 0$ is an additional distinct root of $f$, the set
$Z_1 := \{x \in \mathbb F_q : g(x) = 0,\ h(x) \neq 0\}$ has cardinality $m_1 := \lvert Z_1 \rvert \le d_0 - d_1$.
For $x \in \mathbb F_q \setminus Z_1$ we have $\chi_2(f(x)) = \chi_2(c)\,\chi_2(h(x))$ (both sides
vanish when $h(x) = 0$), whereas on $Z_1$ we have $\chi_2(f(x)) = 0$ and $\lvert \chi_2(c)\chi_2(h(x)) \rvert = 1$,
so $\lvert \sum_{x \in \mathbb F_q} \chi_2(f(x)) \rvert \le \lvert \sum_{x \in \mathbb F_q} \chi_2(h(x)) \rvert + m_1$.
Now let $C_h$ be the smooth projective model of $y^2 = c\,h(x)$: it has genus $g_h = \lfloor (d_1 - 1)/2 \rfloor$
and $1$ point at infinity when $d_1$ is odd ($2g_h = d_1 - 1$, $\delta_\infty = 0$) or
$1 + \chi_2(c) \in \{0, 2\}$ rational points at infinity when $d_1 \ge 2$ is even ($2g_h = d_1 - 2$,
$\lvert \delta_\infty \rvert = 1$). In both parities,
$\#C_h(\mathbb F_q) = q + 1 + \chi_2(c)\sum_{x \in \mathbb F_q} \chi_2(h(x)) + \delta_\infty$, so
Theorem 6.3 gives $\lvert \sum_{x \in \mathbb F_q} \chi_2(h(x)) \rvert \le 2g_h\sqrt{q} + \lvert \delta_\infty \rvert \le (d_1 - 1)\sqrt{q}$
(using $1 \le \sqrt{q}$ when $d_1$ is even). Adding $m_1 \le d_0 - d_1 \le (d_0 - d_1)\sqrt{q}$ yields
$$\Bigl\lvert \sum_{x \in \mathbb F_q} \chi_2(f(x)) \Bigr\rvert
\le (d_1 - 1)\sqrt{q} + (d_0 - d_1) \le (d_0 - 1)\sqrt{q} \le (\deg f - 1)\sqrt{q}.$$

(2) Consider the Artin–Schreier curve $C / \mathbb F_q$ with affine model $y^p - y = f(x)$ (`[Schmidt1976]`,
Ch. II, §2). Because $p \nmid d = \deg f$, $C$ is geometrically irreducible with a single totally
ramified point $P_\infty$ at infinity and Hurwitz genus $g = \frac{(p - 1)(d - 1)}{2}$, using the wild different term. See the [characteristic boundary](06-riemann-hurwitz.md#function-fields-and-the-characteristic-boundary) for the distinction between that exponent and the local degree.
The [finite-field trace test](06-artin-schreier.md#finite-field-trace-test) proves the fibre criterion used here. For each
$x_0 \in \mathbb F_q$ and each nontrivial character $\psi_a(z) := \psi(a z)$ ($a \in \mathbb F_p^\times$)
of $\mathbb F_p$, Hilbert's Theorem 90 on $\mathbb F_q / \mathbb F_p$ says $y^p - y = f(x_0)$ has $p$
solutions $y_0 \in \mathbb F_q$ if $\operatorname{Tr}_{\mathbb F_q/\mathbb F_p}(f(x_0)) = 0$ and $0$
solutions otherwise, so orthogonality on $\mathbb F_p$ gives
$$\#C(\mathbb F_q) = 1 + \sum_{x_0 \in \mathbb F_q} \sum_{a \in \mathbb F_p} \psi\bigl(a f(x_0)\bigr)
= q + 1 + \sum_{a \in \mathbb F_p^\times} S(a f), \qquad S(a f) := \sum_{x \in \mathbb F_q} \psi(a f(x)).$$
Replacing $\mathbb F_q$ by $\mathbb F_{q^n}$, the Dedekind/Artin factorization of $Z(C/\mathbb F_q, T)$
under the cyclic group $\mathbb F_p$ splits its $2g = (p-1)(d-1)$ Frobenius inverse roots into $p - 1$
Artin $L$-polynomials $L(T, \psi_a)$ ($a \in \mathbb F_p^\times$) of degree $d - 1$ each! By Theorem 6.3,
every inverse root of $Z(C/\mathbb F_q, T)$ — and hence every inverse root of $L(T, \psi_1)$ — has
modulus $\sqrt{q}$, yielding $\lvert S(f) \rvert \le (d - 1)\sqrt{q}$. $\square$

### 6.4.4 The Lean archive's algebraic Arakelov–Stepanov deduction (`each_unit_bound_statement`)

Now turn directly to node `P7` of the Lean archive and watch the **exact same logical skeleton** run
in characteristic zero! In Chapter 5 (Theorem 5.5, Step 1, `src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/ChTop.lean:37`), `core_gm` unpacked a
single theorem from `P7` — `each_unit_bound_statement`
(`src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:175`) [Lean, read]. We
have read `MeanBoundSecondForm.lean`, `WeightedMeanData.lean`, `QuotientSlopeBoundsWith.lean`, and
`src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean` line by line (`R3`). Every step in these four files is genuine, `sorry`-free
real algebra and convexity (`[Lean, read]`).

First we isolate the two elementary analytic/algebraic lemmas inside `WeightedMeanData.lean` (`:81, 170`):

**Lemma 6.5 (Concave logarithm linearization `phi_bound` and cancellation identity `key_identity`).**
*Let `D : Data U0 W Top m f` and `C : Consts`* [Lean, read]:

1. *(`phi_bound`, `src/Formalism/RankGapBounds/RankGapProofs/WeightedMeanData.lean:81`)* *For any reals $u \ge 0$, $H > 0$, $b > 0$, $X > 0$, and
   $U$ satisfying $H \le X b$ and $u \le U$,*
   $$u\,\log\Bigl(1 + \frac{H}{u}\Bigr) \le \log(1 + X)\cdot (U + b)$$
   *(with $0 \cdot \log(1 + H/0) := 0$ at $u = 0$).*
2. *(`key_identity5`, `src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:105`, via `Data.key_identity`, `src/Formalism/RankGapBounds/RankGapProofs/WeightedMeanData.lean:170`)*
   *Suppose $D.v > 0$, $f > 0$, and $D.w(u_0, j, \rho) > 0$ for all $(j, \rho)$. Put
   $\mathrm{Lam}_5(u_0) := \sum_{j=0}^{m-1} \frac{1}{f}\sum_{\rho=1}^f \log\bigl(D.w(u_0,j,\rho) D.v / \pi\bigr) + m\cdot D.\mathrm{lg} - C.c_{\mathrm{Count}}(D.L_a + m^2 D.L_a / D.k)$. Then*
   $$D.\mathrm{SDiv} - D.\mathrm{sum}_A\cdot \mathrm{Lam}_5(u_0) + m\cdot D.\mathrm{sum}_A\cdot D.\mathrm{lg}
   = D.\mathrm{Main}(u_0) + D.\mathrm{sum}_A\cdot C.c_{\mathrm{Count}}\Bigl(D.L_a + \frac{m^2 D.L_a}{D.k}\Bigr).$$

*Proof.*
(1) If $u = 0$, the left-hand side is $0 \le \log(1 + X)(U + b)$ since $X > 0$ and $U + b \ge u + b > 0$.
Suppose $u > 0$. Applying $\log y \le y - 1$ (`Real.log_le_sub_one_of_pos`, `src/Formalism/RankGapBounds/RankGapProofs/WeightedMeanData.lean:99`)
to $y := \frac{1 + H/u}{1 + X} > 0$ gives
$$\log\Bigl(1 + \frac{H}{u}\Bigr) \le \log(1 + X) + \frac{1 + H/u}{1 + X} - 1.$$
Multiply by $u > 0$:
$$u\log\Bigl(1 + \frac{H}{u}\Bigr) \le u\log(1 + X) + \frac{H}{1 + X} - u\Bigl(1 - \frac{1}{1 + X}\Bigr)
\le U\log(1 + X) + \frac{X b}{1 + X}$$
since $u \le U$, $\log(1 + X) > 0$, $1 - (1 + X)^{-1} > 0$, and $H \le X b$. Finally, applying
$\log z \le z - 1$ to $z = (1 + X)^{-1}$ gives $-\log(1 + X) \le (1 + X)^{-1} - 1$, i.e.
$\frac{X}{1 + X} = 1 - \frac{1}{1 + X} \le \log(1 + X)$ (`hb0`, `:91`). Multiplying by $b > 0$ gives
$\frac{X b}{1 + X} \le b\log(1 + X)$, completing (1)!

(2) Expand $\log(w v / \pi) = \log w + \log v - \log\pi$ across all $m$ lifts and $f$ places:
$$\sum_{j=0}^{m-1} \frac{1}{f}\sum_{\rho=1}^f \log\Bigl(\frac{w_{u_0,j,\rho} v}{\pi}\Bigr)
= \sum_{j=0}^{m-1} \frac{1}{f}\sum_{\rho=1}^f \log w_{u_0,j,\rho} + m\,(\log v - \log\pi).$$
On the other hand, by definition of $\mathrm{SDiv}$ (`src/Formalism/RankGapBounds/RankGapProofs/WeightedMeanData.lean:129`), $\mathrm{ph}(a_t) = a_t\log a_t - a_t$
(`src/Formalism/RankGapBounds/MeanBoundSecondForm.lean:9`), and $\log\Omega = \gamma + \log(\pi / v) - \mathrm{LpL}$ (`src/Formalism/RankGapBounds/MeanBoundSecondForm.lean:88`),
$$\mathrm{SDiv} = m \sum_t a_t\bigl(\log a_t - 1 - \gamma + \mathrm{LpL}\bigr) - m\,(\log\pi - \log v)\,\mathrm{sum}_A.$$
When we compute $\mathrm{SDiv} - \mathrm{sum}_A\cdot\mathrm{Lam}_5(u_0) + m\cdot\mathrm{sum}_A\cdot\mathrm{lg}$,
**both** archimedean covolume/period constants $m\,(\log v - \log\pi)\,\mathrm{sum}_A$ and
$m\cdot\mathrm{sum}_A\cdot\mathrm{lg}$ cancel identically (`linear_combination`, `src/Formalism/RankGapBounds/RankGapProofs/WeightedMeanData.lean:216`), leaving
$D.\mathrm{Main}(u_0) + \mathrm{sum}_A\cdot C.c_{\mathrm{Count}}(D.L_a + m^2 D.L_a / D.k)$! $\square$

**Theorem 6.6 (Pointwise Arakelov–Stepanov chain bound: `each_unit_bound_statement`).** *Let
`D : Data U0 W Top m f`, `C : Consts`, and $X'' \in \mathbb R$ satisfy the 11-clause conjunction
`SizeData₂ D C Xpp` (`src/Formalism/SizeWindowBrackets/SChain.lean:17`). Then for every coset shift $u_0 \in U_0$,*
$$D.\mathrm{ASK}(u_0) \le D.\mathrm{Main}(u_0) + \mathrm{ErrX5at}(D, C, X'', u_0),$$
*where $\mathrm{ErrX5at}(D, C, X'', u_0)$ (`src/Formalism/SizeWindowBrackets/QuotientSlopeBoundsWith.lean:45`) is bounded under
`ErrWindows` and `LargeX` by $D.x^{\mathrm{CErr}(C) D.\varepsilon}\,\mathrm{ErrText}(D)$ (`errX5at_le`,
`src/Formalism/SizeWindowBrackets/ChainSlopeWindows/PChain.lean:613`), and together with `BNBounds`
yields the window bound in terms of $D.x^{\mathrm{CErr}(C) D.\varepsilon}\,\mathcal E_{\mathrm{win}}$
(`top_each_bound_sized`, `src/Formalism/SizeWindowBrackets/ChainSlopeWindows/PChain.lean:674`, feeding Chapter 5's `ch_top`).*
*(Lean: `each_unit_bound_statement`, `src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:175`.)* [Lean, read]

*Proof.* Fix $u_0 \in U_0$. Watch how the proof in `src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:50–197` mirrors Stepanov's
argument step for step:

1. **Slope lower bound from $m$-lift divisibility (`s_lower5`, `src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:50–66` — the
   analogue of $\deg(\text{zeros}) \ge m N$):** For each word $u \in W(u_0)$, combine the lower
   quotient-slope inequality of Clause 7 (`QuotientSlopeBoundsWith`:
   $\mu_N(u) \ge \mu_M(u) + \mathrm{Ga}(u_0) + \mathrm{Fo}(u_0) - \mathrm{Ee}(u) - \mathrm{Lo}_5(u)$)
   with the global divisibility inequality of Clause 2 (`DIV`:
   $-h(u) \ge \mu_{CC}(u_0) - \mathrm{Fo}(u_0) - \mathrm{SDiv} + \mathrm{sum}_A\log T(u) - \mathrm{EDiv}$):
   the Fourier shift $\mathrm{Fo}(u_0)$ cancels out, giving
   $$\mu_N(u) - h(u) \ge \mathrm{Ga}(u_0) + \mu_{CC}(u_0) + \mu_M(u) + \mathrm{sum}_A\log T(u) - \mathrm{Ee}(u) - \mathrm{SDiv} - \mathrm{EDiv} - \mathrm{Lo}_5(u).$$
   Bound $\mu_M(u) \ge -c_{\mathrm{Slope}} n_T a L_a (1 + m/k)$ (Clause 6), $\log T(u) \ge \mathrm{Lam}_5(u_0)$
   (Clause 5, multiplied by $\mathrm{sum}_A \ge 0$), and $-\mathrm{Ee}(u) \ge -m(\mathrm{sum}_A\cdot\mathrm{lg} + c_E B_0)$
   (Clause 3, `exponent_le_upper`, `:32`). Taking the $d(u_0, u)$-weighted average over $u \in W(u_0)$
   (`sub_wmean_le`, `src/Formalism/RankGapBounds/RankGapProofs/WeightedMeanData.lean:40`) yields
   $$D.s(u_0) \ge \mathrm{Ga}(u_0) + \mu_{CC}(u_0) - K_{5,\mathrm{v5}}(u_0) - \mathrm{wmean}_{d}(\mathrm{Lo}_5).$$
2. **Bounding the slope spread across words (`u_function_le_mean`, `src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:81–103`):**
   For any pair of words $u, u' \in W(u_0)$, comparing the upper quotient-slope bound on $\mu_{\max, N}(u) - h(u)$
   with the lower bound on $\mu_N(u') - h(u')$ cancels $\mathrm{Ga}(u_0) + \mathrm{Fo}(u_0)$, while
   Clauses 3, 4, and 5 bound the variation of $(-\mathrm{Ee}(u) - h(u))$ across $u, u'$ by $D.\mathrm{Vvar}(C)$
   (`Vvar_bound5`, `:68`). Taking the supremum over $u$ and weighted mean over $u'$ bounds the slope
   spread:
   $$0 \le D.u_F(u_0) \le D.K_3(C) + \mathrm{wmean}_d(\mathrm{Lo}_5).$$
3. **Confronting the slope lower bound with Bost's slope inequality (`Ga_bound5`, `:113–160` — the
   analogue of $\deg(\text{zeros}) \le \deg(\text{poles})$):** Clause 9 (`SlopeIneq`) says
   $$D.s(u_0) - \mu_{CC}(u_0) \le \log\lvert W(u_0) \rvert
   + (1 - \delta)^{-1}\Bigl(4 u_F \log\Bigl(1 + \frac{\mathrm{HH}}{u_F}\Bigr) + (\eta + 4\sqrt{e})\,\mathrm{HH}\Bigr).$$
   Notice how **$\mu_{CC}(u_0)$ cancels identically** between Step 1 and Step 3! Applying Lemma 6.5(1)
   (`phi_bound`) with $H = \mathrm{HH}(u_0) \le x^{c_{\mathrm{HH}}} b$ (Clause 10) and
   $U = K_3 + \mathrm{wmean}_d(\mathrm{Lo}_5)$ (Step 2), bounding $\delta \le \bar\delta < 1$,
   $\eta \le \bar\eta$, $e \le \bar e$ (Clause 11), and substituting Lemma 6.5(2) (`key_identity5`)
   turns $\mathrm{SDiv} - \mathrm{sum}_A\cdot\mathrm{Lam}_5 + m\,\mathrm{sum}_A\cdot\mathrm{lg}$ into
   $D.\mathrm{Main}(u_0)$ plus error $K_{0,\mathrm{v5}}$!
4. **Replacing $\mathrm{Ga}(u_0)$ by $\mathrm{ASK}(u_0)$ (`each_unit_bound_statement`, `:175–198`):**
   Clause 5 (`\log T \le c_{\mathrm{Count}} m L`) bounds $\mathrm{wmean}_d(\mathrm{Lo}_5) \le c_{\mathrm{Sl1}}\,\mathrm{IO}(u_0) + K_{7,\mathrm{v5}}$
   (`weighted_mean_lower_bound_le`, `:162`), and Clause 8 (`LossBounds`) bounds both
   $\mathrm{IO}(u_0) \le \mathrm{Lo}_P$ and $\mathrm{ASK}(u_0) - \mathrm{Ga}(u_0) \le \mathrm{Lo}_P$.
   Adding $\mathrm{ASK}(u_0) - \mathrm{Ga}(u_0) \le \mathrm{Lo}_P$ to Step 3 gives
   $D.\mathrm{ASK}(u_0) \le D.\mathrm{Main}(u_0) + \mathrm{ErrX5at}(D, C, X'', u_0)$. $\square$

### 6.4.5 From lattice slopes to the weighted mean: the main-path instance of Clause 7

Theorem 6.6, Step 1 used Clause 7 (`QuotientSlopeBoundsWith`) with $\mu_N(u)$, $\mu_M(u)$ and the
weights $d(u_0, u)$ as abstract real fields of `Data`. This subsection follows one direct
dependency that the chapter has not yet opened. On the path to `riemannHypothesis` these three
fields are slopes and ranks of hermitian $\mathcal O_K$-lattices. Clause 7 for them is produced by
`Mod.model_slopes_five` and consumed by `s_lower5`, and the weighted mean inside `Data.s` is the
rank-weighted frame average `sFrame`. We read the producer, the identification `Mod.s_eq` and the
consumer line by line. We do not return to the Stepanov–Bombieri warm-up (§6.2, §6.4.2) or to the
assembly of `SizeData₂` and `ChainTied` (§6.3.2, Theorem 6.6). All line numbers refer to the fixed
archive `lean.tar.gz` (sha256 `9631b4f0…49c7fc`, toolchain `leanprover/lean4:v4.33.1`).
Reachability statements use the main-theorem export recorded in `sources/SOURCES.md` (compressed
sha256 `d5fad832…89fb`).

**Motivation.** Stepanov counts vanishing at each point and then sums over points. Here each word
$u \in W(u_0)$ carries a lattice $N_u$. Clause 7 bounds the slope of $N_u$ from below one word at a
time, and `sub_wmean_le` averages these bounds. Two questions decide what the averaged bound
means:

- *Which average?* The weights are the ranks of the $N_u$ over $K$. A rank-weighted mean of slopes
  is the slope of an orthogonal direct sum (Lemma 6.9(3)), so `Data.s` is a slope in its own right.
- *Which slope?* The field `muN` is `HLat.mu`. This is a normalized slope of an
  $\mathcal O_K$-lattice, computed on its $\mathbb Z$-realization. Reading a slope bound correctly
  requires keeping three things apart: torsion in a quotient, saturation of a sublattice, and the
  base ring ($\mathcal O_K$ or $\mathbb Z$) over which sublattices are allowed.

The file `MeanBoundSecondForm.lean` supplies the vocabulary used below (`Data`, `wmean`, `Data.s`,
`HidaSetting`, `DIV`, `Slopes`). The averaged propositions named after that file, the term
`Data.MeanBoundSecondForm` (`src/Formalism/RankGapBounds/MeanBoundSecondForm.lean:187–190`) and the
term `MeanBoundWith` (`src/Formalism/SizeWindowBrackets/QuotientSlopeBoundsWith.lean:67–70`), are not
in the export, so they are not on the main path. The consumption traced here is the pointwise one
(Remark 6.12).

**Example 6.8 (one rank-two lattice read three ways)** [Expository]. Let $K = \mathbb Q(\sqrt{-5})$.
Then $[K:\mathbb Q] = 2$, $K$ has one complex place, and $\lvert d_K \rvert = 20$. Realize the ideal
$\mathfrak a = 2\mathbb Z + (1+\sqrt{-5})\mathbb Z$ in $\mathbb C = \mathbb R^2$ by real and imaginary
parts, with the standard inner product. This follows the pattern of `realize`
(`src/Formalism/HermitianLattices/StatementMaj.lean:78–81`). With this choice the archive's
normalized slope of $\mathcal O_K$ (Definition 6.7(1)) is $0$. Then $e_1 = 2 \mapsto (2, 0)$ and
$e_2 = 1 + \sqrt{-5} \mapsto (1, \sqrt 5)$. The Gram
matrix is $G = \begin{pmatrix} 4 & 2 \\ 2 & 6 \end{pmatrix}$, so $\mathrm{covol}(\mathfrak a)^2 = 20$.
Multiplication by $\sqrt{-5}$ has matrix $A = \begin{pmatrix} -1 & -3 \\ 2 & 1 \end{pmatrix}$ in the
basis $(e_1, e_2)$, with $A^2 = -5$ and $A^{\mathsf T} G A = 5G$. Hence $L = \mathfrak a$ is a rank-two
integral lattice and also an $\mathcal O_K$-module of rank one.

(a) *Index and torsion.* Take $N = \mathbb Z \cdot 2e_1$, with $\lVert 2e_1 \rVert^2 = 16$. Its
saturation is $N^{\mathrm{sat}} = L \cap \mathbb R N = \mathbb Z e_1$, and
$[N^{\mathrm{sat}} : N] = 2$. Hence $L/N \cong \mathbb Z/2 \oplus \mathbb Z$, and the torsion subgroup
$N^{\mathrm{sat}}/N$ has order $2$.

(b) *The archive's quotient.* `F.quot L N` is the image of $L$ under orthogonal projection onto
$(\mathbb R N)^{\perp}$ (`src/Formalism/LatticeSlopes/Statement.lean:35–36`) [Lean, read]. Here
$\pi(e_1) = 0$ and $\pi(e_2) = e_2 - \tfrac12 e_1 = (0, \sqrt 5)$, so
$\mathrm{covol}(\pi L)^2 = 6 - 2^2/4 = 5$. The projection depends only on
$\mathbb R N = \mathbb R N^{\mathrm{sat}}$. So `F.quot L N` equals `F.quot L N^sat` and does not see
the torsion.

(c) *Covolumes, degrees, slopes over $\mathbb Z$.* With $\deg = -\log \mathrm{covol}$ and
$\mathrm{slope} = \deg / \mathrm{rk}$ (`src/Formalism/LatticeSlopes/Statement.lean:15–25`):

| lattice | rank | $\mathrm{covol}^2$ | $\deg$ | slope |
|---|---|---|---|---|
| $L = \mathfrak a$ | 2 | 20 | $-\tfrac12 \log 20$ | $-\tfrac14 \log 20$ |
| $N^{\mathrm{sat}} = \mathbb Z e_1$ | 1 | 4 | $-\log 2$ | $-\log 2$ |
| $N = \mathbb Z \cdot 2e_1$ | 1 | 16 | $-2\log 2$ | $-2\log 2$ |
| $\pi L$ (`F.quot`) | 1 | 5 | $-\tfrac12 \log 5$ | $-\tfrac12 \log 5$ |

For the saturated sublattice, $20 = 4 \cdot 5$, that is
$\deg L = \deg N^{\mathrm{sat}} + \deg \pi L$. For $N$ itself,
$\deg N + \deg \pi L = -\tfrac12 \log 80 = \deg L - \log 2$. The defect is exactly
$\log \# (L/N)_{\mathrm{tors}}$.

(d) *Harder–Narasimhan over $\mathbb Z$.* The norm form is
$4x^2 + 4xy + 6y^2 = (2x + y)^2 + 5y^2$. Its minimum on $L \setminus 0$ is $4$, attained only at
$\pm e_1$. A rank-two sublattice has slope at most $\mathrm{slope}(L)$ (Lemma 6.9(1)), so the
largest slope of a $\mathbb Z$-sublattice is $-\log 2$. This exceeds
$\mathrm{slope}(L) = -\tfrac14 \log 20$ because $2^4 = 16 < 20$. So $L$ is
unstable as a $\mathbb Z$-lattice. Its filtration is $0 \subset \mathbb Z e_1 \subset L$, with
quotient slope $-\tfrac12 \log 5$.

(e) *Base ring $\mathcal O_K$.* The line $\mathbb Z e_1$ is not an $\mathcal O_K$-submodule, since
$\sqrt{-5}\, e_1 = -e_1 + 2e_2$. Every nonzero $\mathcal O_K$-submodule of the rank-one module $L$
has finite index, so its slope is at most $\mathrm{slope}(L)$. Over $\mathcal O_K$, therefore, $L$ is
semistable. In the archive's normalization (Definition 6.7(1)),
$\mathrm{mu}(\mathfrak a) = 2\cdot(-\tfrac14 \log 20) - \log 2 + \tfrac12 \log 20 = -\log 2$,
and `muMax` of $\mathfrak a$, a supremum over $\mathcal O_K$-submodules, is also $-\log 2$.
Taking the supremum over $\mathbb Z$-sublattices instead would give
$2\cdot(-\log 2) - \log 2 + \tfrac12 \log 20 = \tfrac12 \log \tfrac{5}{16}$, an overshoot of
$\tfrac12 \log \tfrac54$. As a cross-check against Bost's normalization, the Arakelov degree is
$\widehat{\deg}\, \mathfrak a = \log \#(\mathfrak a / 2\mathcal O_K) - 2\log 2 = -\log 2$, so
$\hat\mu(\mathfrak a) = -\tfrac12 \log 2$ [Bost1996, App. A.2, pp. 146–147]. In this example
$\mathrm{mu} = 2\hat\mu$.

(f) *Index and weighted mean.* The square $\mathfrak a^2 = 2\mathcal O_K$, with basis
$e_1, -e_1 + 2e_2$, is an $\mathcal O_K$-submodule of index $2$ in $\mathfrak a$, with
$\mathrm{covol}^2 = 80$ and $\mathrm{mu}(2\mathcal O_K) = -2\log 2$. The drop is
$\log 2 = 2 \log 2 / ([K:\mathbb Q] \cdot 1)$. This equals `sizeOfVal` at the prime $\mathfrak a$ of
norm $2$ with exponent $1$, that is $2 \cdot \tfrac{\log 2}{2} \cdot 1$
(`src/Formalism/LocalRingCardinality/DataArith.lean:39–46`). The orthogonal sum
$\mathfrak a \oplus 2\mathcal O_K$ has $\mathbb Z$-rank $4$ and $\mathrm{covol}^2 = 1600$. Its
normalized slope is $-\tfrac32 \log 2$, the rank-weighted mean of $-\log 2$ and $-2\log 2$. With
heights $h = (0, \log 2)$, the frame average of Definition 6.7(2) is
$\tfrac12\bigl((-\log 2 - 0) + (-2\log 2 - \log 2)\bigr) = -2\log 2$.

Every number in (a)–(f) is checked exactly by `verify_lattice_example.py` (6044 integer and rational
assertions). Real logarithms are handled as exact vectors of rational exponents over primes. The
example illustrates the definitions. It is not evidence for any general statement.

**Definition 6.7 (the objects behind the fields of `Data` on the main path)** [Lean, read].

1. *Hermitian $\mathcal O_K$-lattices.* `HLat K` (`src/Formalism/LocalRingCardinality/DataArith.lean:61–72`)
   is a $K$-space $V$ with basis $b$, matrices $X_v$ at the infinite places, and an
   $\mathcal O_K$-submodule $L$. Its `rank` is $\mathrm{rk}_K L$ (`:82`, via
   `src/Formalism/HarderNarasimhan/StatementPl.lean:27`). Its `mu` and `muMax` (`:84, 86`) are
   `muDef` and `muMaxDef` (`StatementPl.lean:64–68`):
   $$\mathrm{mu}(L) = 2\,\mathrm{slope}_{\mathbb Z}\bigl(\rho(L)\bigr) - \log 2 + \frac{\log \lvert d_K \rvert}{[K:\mathbb Q]},$$
   where $\rho$ = `realize b X`. The maximal slope `HN.muMax` is a supremum over nonzero
   **$\mathcal O_K$-submodules** $N \le L$ (`src/Formalism/HarderNarasimhan/Statement.lean:29–30`).
   The minimal slope `HN.muMin` is an infimum, over $N \ne L$ with `IsSat`, of the slope of
   `F.quot` (`:32–34`). Here `IsSat` means $N \le L$ together with $\mathbb Z$-saturation of the
   realized lattices (`:26–27`, `src/Formalism/LatticeSlopes/Statement.lean:32–33`).
2. *Frame averages.* For words $u$ with lattices $N_u$ and heights $h_u$:
   `dU Nu u` is the rank of $N_u$, `Rsum` $= \sum_u$ `dU`, and
   $$\mathrm{sFrame}(N, h) = \frac{\sum_u \mathrm{rk}(N_u)\,\bigl(\mathrm{mu}(N_u) - h_u\bigr)}{\sum_u \mathrm{rk}(N_u)}$$
   (`DataArith.lean:127–132`). `DivData` (`:139–159`) bundles a target `RR`, the family `Nu`, maps
   `Bk u` into the dual of `RR`, and the heights `h`.
3. *The per-member bound.* `SlopesN_at L C` (`src/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean:181–183`)
   asserts, for every word $u$,
   $$\mathrm{muMax}(N_u) \le \mathrm{muMax}(M_u) + \mathrm{Ga} + \mathrm{Fo} - \mathrm{Ee}(u) + C m B_0,
   \qquad \mathrm{mu}(M_u) + \mathrm{Ga} + \mathrm{Fo} - \mathrm{Ee}(u) - \mathrm{LoU}(u) \le \mathrm{mu}(N_u),$$
   with $N_u$ = `D.div.Nu u`, $M_u$ = `(D.fm u).lat 0`, and `LoU` as in `:177–179`.
4. *The model record.* `Mod.data` (`QuadraticLogDerivCongr.lean:464–504`) fills `Data` from a
   family member. In particular: `d u0 u` is the rank of $N_u$ (`:483`); `muN` and `muMaxN` are
   `mu` and `muMax` of $N_u$ (`:485–486`); `h` is `div.h` (`:487`); `muM` and `muMaxM` are those of
   $M_u$ (`:488–489`); `muCC` is `div.RR.muDual` (`:491`); `IO` is `IOsum` (`:497`).

**Lemma 6.9 (three classical lattice facts)** [Expository]. Let $L$ be a lattice in a euclidean
space and $N \le L$ a sublattice.

1. *(Index.)* If $L' \le L$ has the same rank $r$, then $\mathrm{covol}(L') = [L:L']\,\mathrm{covol}(L)$,
   so $\mathrm{slope}(L') = \mathrm{slope}(L) - \log[L:L']/r$.
2. *(Quotients and torsion.)* Let $\pi$ be the orthogonal projection onto $(\mathbb R N)^{\perp}$.
   Then $\deg L = \deg N^{\mathrm{sat}} + \deg \pi L$. In general
   $\deg L = \deg N + \deg \pi L + \log \# (L/N)_{\mathrm{tors}}$.
3. *(Direct sums.)* For an orthogonal sum, $\deg(L_1 \oplus L_2) = \deg L_1 + \deg L_2$. Hence the
   slope of the sum is the rank-weighted mean of the slopes.

*Proof.* (1) A basis of $L'$ is a basis of $L$ multiplied by an integer matrix of determinant
$\pm[L:L']$, and Gram determinants change by its square. (2) $N^{\mathrm{sat}}$ is a direct summand
of $L$. Choose a basis $f_1, \dots, f_s, g_1, \dots, g_t$ of $L$ whose first $s$ vectors span
$N^{\mathrm{sat}}$. The Gram matrix of $f_1, \dots, f_s, \pi g_1, \dots, \pi g_t$ is block diagonal,
and replacing each $\pi g_j$ by $g_j$ adds a real combination of the $f_i$. This is a unipotent
change of the real basis, so the Gram determinant does not change. This gives the first identity. For the second, $L/N^{\mathrm{sat}}$ is torsion-free, so
$(L/N)_{\mathrm{tors}} = N^{\mathrm{sat}}/N$, and (1) gives
$\deg N = \deg N^{\mathrm{sat}} - \log [N^{\mathrm{sat}} : N]$. (3) The Gram matrix of a union of
bases is block diagonal. $\square$

The saturated case of (2) is the archive input `DegQuot`
(`src/Formalism/LatticeSlopes/Statement.lean:83–86`). It is supplied as `degQuot`
(`src/Formalism/LatticeSlopes/ExistsSaturatedSlopeEqMuMax.lean:26`)
and used through `deg_eq_deg_add_deg_quot` (`:45–47`). The proof body
`LatticeSlopesProofs/DegQuot.lean:76–298` constructs a basis from the kernel and quotient lifts,
proves discreteness of the projection, and factors the Gram determinant [Lean, read]. The companion
follows the same quotient construction through maximal-slope attainment and the canonical filtration.
[The Harder–Narasimhan filtration](09-harder-narasimhan-slope-filtration.md#degree-additivity-and-the-seesaw)

The torsion-free quotients of the canonical filtration appear in [Bost1996, Prop. A.1, p. 148].
Example 6.8(c) shows what changes when `IsSaturated` fails.

**Proposition 6.10 (`s_lower5`, with its full hypotheses).** *Let `D : Data U0 W Top m f`,
`C : Consts` and $X'' \in \mathbb R$, with every $W(u_0)$ finite and nonempty. Assume*
`D.HidaSetting C` *(`MeanBoundSecondForm.lean:111–116`)*, `D.DIV C` *(`:118–121`)*, `EComp5 D C`
*(`src/Formalism/SizeWindowBrackets/QuotientSlopeBoundsWith.lean:24–25`)*, `Count5 D C` *(`:27–32`)*,
`D.Slopes C` *(`MeanBoundSecondForm.lean:139–141`)* *and* `QuotientSlopeBoundsWith D C Xpp`
*(`QuotientSlopeBoundsWith.lean:19–22`). Then for every $u_0$,*
$$\mathrm{Ga}(u_0) + \mu_{CC}(u_0) - K_{5,\mathrm{v5}}(u_0) - \mathrm{wmean}_{d(u_0)}\bigl(\mathrm{Lo}_5(u_0, \cdot)\bigr) \le D.s(u_0),$$
*with $K_{5,\mathrm{v5}} = c_{\mathrm{Slope}} n_T a L_a (1 + m/k) + m(\mathrm{sum}_A\,\mathrm{lg} + c_E B_0) + \mathrm{SDiv} - \mathrm{sum}_A\,\mathrm{Lam}_5(u_0) + \mathrm{EDiv}$*
(`src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:21–23`).
*(Lean: `s_lower5`, `LevelOfCongruence.lean:50–66`.)* [Lean, read]

*Proof (the archive's proof, line by line).* Line `:53` records $\mathrm{sum}_A \ge 0$
(`sumA_nonneg`, `src/Formalism/RankGapBounds/RankGapProofs/WeightedMeanData.lean:152–154`, from the
eighth conjunct $a_t \ge 0$ of `HidaSetting`). Line `:54` extracts the tenth conjunct
$d(u_0, u) > 0$ (`MeanBoundSecondForm.lean:114`). Line `:55` unfolds `Data.s` to
$\mathrm{wmean}_{d(u_0)}(\mu_N - h)$ (`:92`). Line `:56` applies `sub_wmean_le`
(`WeightedMeanData.lean:40–46`): if $c - Y_u \le X_u$ for every $u$ and all $d_u > 0$, then
$c - \mathrm{wmean}_d Y \le \mathrm{wmean}_d X$. This follows from `wmean_mono`, `wmean_add` and
`wmean_const` (`:16–32`), because $\mathrm{wmean}_d X + \mathrm{wmean}_d Y - c$ is the
$d$-weighted mean of $X_u + Y_u - c \ge 0$. It remains to prove, for each word $u$,
$$\bigl(\mathrm{Ga} + \mu_{CC} - K_{5,\mathrm{v5}}\bigr) - \mathrm{Lo}_5(u) \le \mu_N(u) - h(u). \tag{G}$$
Lines `:57–63` collect five inequalities at $(u_0, u)$:

| name | source | inequality |
|---|---|---|
| $h_1$ | `(hSN u0 u).2`, Clause 7 | $\mu_M + \mathrm{Ga} + \mathrm{Fo} - \mathrm{Ee} - \mathrm{Lo}_5 \le \mu_N$ |
| $h_2$ | `hDIV u0 u`, rewritten | $\mu_{CC} + h - \mathrm{Fo} \le \mathrm{SDiv} - \mathrm{sum}_A \log T + \mathrm{EDiv}$ |
| $h_4$ | $\mathrm{sum}_A \ge 0$ times `(hCount u0 u).1` | $\mathrm{sum}_A\,\mathrm{Lam}_5 \le \mathrm{sum}_A \log T$ |
| $h_5$ | `exponent_le_upper` (`:32–35`) | $\mathrm{Ee} \le m(\mathrm{sum}_A\,\mathrm{lg} + c_E B_0)$ |
| $h_6$ | `(hSl u0 u).1`, Clause 6 | $-c_{\mathrm{Slope}} n_T a L_a (1 + m/k) \le \mu_M$ |

The rewrite of $h_2$ at `:59` splits the sum in `DIV` (`Finset.sum_sub_distrib`). It identifies
$\sum_t m(\mathrm{ph}(a_t) - a_t \log\Omega)$ with `SDiv` (`WeightedMeanData.lean:129`) and
$\sum_t a_t \log T$ with $\mathrm{sum}_A \log T$ (`sum_aT_mul`, `:156–157`). The constant terms of
`DIV` are `EDiv` (`:131–132`). Here $h_3$ is $\mathrm{Lam}_5(u_0) \le \log T(u_0, u)$, which is the
first conjunct of `Count5` because `Lam5` (`LevelOfCongruence.lean:17–19`) is that conjunct's
left-hand side. After `unfold K5v5 Data.SDiv Data.EDiv` (`:64`), `linarith` closes (G).

A certificate is $h_1 + h_2 + h_4 + h_5 + h_6$, each with multiplier $1$. Adding the five
inequalities, the terms $\mu_M$, $\mathrm{Fo}$, $\mathrm{Ee}$ and $\mathrm{sum}_A \log T$ cancel, and
what is left is (G). Each of the five is needed. For each $i$ there is a rational point, in the
atoms as `linarith` sees them, where the other four hold with equality and both $h_i$ and (G) fail.
Both facts are checked by `verify_s_lower5_certificate.py` (668 exact assertions). $\square$

**Proposition 6.11 (production and identification on the main path).** *Let `M : Mod Fm x` with
`hx : Fm.x1 < x`, and suppose `∀ u0, SlopesN_at (Fm.L x (M.pt u0)) C.cSl1`. Then:*

1. *`QuotientSlopeBoundsWith (M.data N CH etaB eB ηv ev) C X''` holds, with
   $X'' = $ `(Fm.L x M.i0).sc.X'' (Fm.D x M.i0).R.n` (`model_slopes_five`,
   `QuadraticLogDerivCongr.lean:677–685`)*;
2. *`(M.data …).s u0 = sFrame (div.Nu) (div.h)` at the member `M.pt u0` (`s_eq`, `:687–691`)*;
3. *consequently, Proposition 6.10 applied to `M.data` reads*
   $$\mathrm{sFrame}(N, h) \ge \mathrm{Ga}(u_0) + \mathrm{mu}^{\vee}(\mathrm{RR}) - K_{5,\mathrm{v5}}(u_0) - \mathrm{wmean}_{\mathrm{rk}(N_\cdot)}\bigl(\mathrm{Lo}_5(u_0, \cdot)\bigr),$$
   *where $\mathrm{mu}^{\vee}(\mathrm{RR})$ is `div.RR.muDual`, the slope of the dual lattice
   (`src/Formalism/LocalRingCardinality/DataArith.lean:98`).*

[Lean, read]

*Proof.* (1) After `intro u0 u` and splitting the hypothesis at `M.pt u0` (`:680–681`), the proof
unfolds `LoU` (`:682`) and rewrites with transport lemmas only: `Ee_eq` (`:671–675`), `s_m` (`:530`),
`point_base_constants_eq` (`:538`), `s_card` (`:546–547`), `s_sc` (`:526`), `s_k` (`:532–533`) and
`s_n` (`:534`). These move the member's own $\mathrm{Ee}$, $m$, $B_0$, $\# T$, scale, $k$ and $n$ to
those of the base index `M.i0` used by `M.data`. Then `exact ⟨h1, h2⟩` (`:685`). No lattice theory
happens in this step. Note that `IOsum` becomes the field `IO` (`:497`), and the term
`C * L.sc.X'' D.R.n + 1` of `LoU` becomes $c_{\mathrm{Sl1}} X'' + 1$ in `Lo5`. (2) Unfolding
`Data.s`, `wmean`, `sFrame`, `Rsum` and `dU`, the two sides differ only by the cast
$\sum_u (\mathrm{rk}\,N_u : \mathbb R) = (\sum_u \mathrm{rk}\,N_u : \mathbb N)$, which `Nat.cast_sum`
removes before `rfl` (`:689–691`). (3) Substitute Definition 6.7(4) into Proposition 6.10. $\square$

On the main path the hypothesis of Proposition 6.11 comes from `SlopesNF Fm`
(`QuadraticLogDerivCongr.lean:254`), a hypothesis of `linkCore`
(`src/Formalism/SharpRestriction/GlobalSchurBounds/LossesSmallShares.lean:38–42`). It is destructured
at `:47` and turned into clause `L7` by `model_slopes_five` at `:198–200`. `SlopesNF` is in turn
produced by `slopesNF_of` and `slopesN_at_of`
(`src/Formalism/SharpRestriction/GlobalSchurBounds/TopDensityNGeSixteen.lean:1529–1546`) from
`Places_at` (`:1516–1525`). There the place-by-place hypotheses `HypLow`, `HypLow2` and `HypHigh`
carry the actual comparison of $\mathrm{mu}(N_u)$ with $\mathrm{mu}(M_u)$; we have not read them
[Lean]. On the consumer side, `s_lower5` is called by `Ga_bound5` (`LevelOfCongruence.lean:121`),
which is called by `each_unit_bound_statement` (`:187`), which `Deduction.ch_top` applies to the
seventh component of `SizeData₂` (`src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/ChTop.lean:53–54`).

**Remark 6.12 (what is and is not consumed).** Three points.

- *The pointwise form carries the main path.* `PointwiseBoundVariant`
  (`QuotientSlopeBoundsWith.lean:72–75`) is in the export, together with
  `QuotientSlopeBoundsWith`, `s_lower5`, `sub_wmean_le`, `Data.s`, `sFrame`, `Mod.data`,
  `model_slopes_five` and `s_eq`. Outside the export are the following: `Data.MeanBoundSecondForm`;
  its slope clause `Data.SlopesN` (`MeanBoundSecondForm.lean:143–146`, which uses the older error
  term `Lo`, `:101–103`, rather than `Lo5`); `MeanBoundWith` and `MeanBoundOfLossBounds`
  (`QuotientSlopeBoundsWith.lean:67–80`); and their provers `weighted_mean_bound_statement` and
  `uniform_bound_statement` (`LevelOfCongruence.lean:199–242`). So `MeanBoundSecondForm.lean`
  enters the main path through its definitions, not through its namesake proposition. The cone
  status of `SlopesN`, `QuotientSlopeBoundsWith`, `MeanBoundOfLossBounds` and
  `PointwiseBoundVariant`, and the reading of $s$ as a rank-weighted average, were already published
  by JoseClaudioSJr [Community; `leanprover-community/riemann-hypothesis` issue #5]. M. Jaswal's
  exposition describes Clause 7 as a comparison of slopes "shifted by the gains" [Community;
  Jaswal2026, §3]. Our export check reproduces the cone status independently.
- *Why torsion and saturation must be kept apart.* Clause 7 compares full slopes, so no quotient is
  formed inside `s_lower5`. In the mean bound, quotient slopes enter through `muMinCC`. In
  `Mod.data` this field is `div.RR.muMinDual` (`QuadraticLogDerivCongr.lean:492`), a `muMinDef`,
  that is an infimum of `F.quot` slopes over saturated sublattices (Definition 6.7(1)). It appears
  in Clauses 9 and 10 (`SlopeIneq`, `HHBound`). `F.quot` is torsion-free (Example 6.8(b)), and both
  `HN.muMin` and `DegQuot` require saturation. Without saturation the degree bookkeeping is off by
  $\log \#(L/N)_{\mathrm{tors}}$ (Example 6.8(c)).
- *Why the base ring matters.* The extremal slopes `muMax` and `muMin` range over
  $\mathcal O_K$-submodules, while the weights $d$ are $K$-ranks. Restricting scalars to $\mathbb Z$
  admits more sublattices and can raise $\mu_{\max}$ (Example 6.8(d)–(e)). Extension of scalars is
  different: Bost's canonical filtration and normalized slopes are invariant under
  $f^{\ast}$ for a finite extension $L/K$ [Bost1996, App. A.2 and Prop. A.2, pp. 147–149]. Inside
  `sFrame` all $N_u$ live over the same $K$ (`DivData K Words`), so the factor $[K:\mathbb Q]$ in the
  normalization is common to every term. The weighted mean is therefore the normalized slope of the
  orthogonal sum (Lemma 6.9(3), Example 6.8(f)), with each $h_u$ absorbed by rescaling the metric of
  $N_u$; compare the input `Twist`, `StatementPl.lean:133–146` [Lean].

**Scope and open items.** Proposition 6.10 is the archive's lemma, with its hypotheses copied
verbatim. Proposition 6.11 adds only transport and an unfolding. The relation $\mathrm{mu} = 2\hat\mu$
is checked in Example 6.8 only; a general comparison would need the archive inputs `SizeMu` and
`PlLat` (`StatementPl.lean:75–106`). These are supplied by `sizeMu` and `plLat`
(`src/Formalism/HarderNarasimhan/ShiftInvariance.lean:49–50`), whose proofs we have not read, and
they are used in `bridge_hn_mu_holds` (`src/Formalism/LocalRingCardinality/RankBoundMonotoneInDimension.lean:975–991`)
[Lean]. Three questions remain [Open] here: whether `Ga`, `Fo` and `Ee` are literally sums of
`sizeOfVal` terms; how `HypLow` and `HypHigh` produce Clause 7; and how $N_u$ is built from $M_u$.
The clause is named after quotients, but as stated it only compares slopes.

---

### 6.4.6 From local lengths to Clause 7: the weight partition

The two inequalities of Clause 7 have different sources. The ordinary slope records the total
length lost by passing to a sublattice, divided by its rank. A bound for the maximal slope instead
uses local containment in a scalar ideal multiple. The same rounded shifts enter both estimates.
The finite-sum argument splits the places above the level prime from the rest, where a different
length estimate is available. This is the split used by the calls at
`TopDensityNGeSixteen.lean:1516–1539`.

**Example 6.13 (two places) [Expository].** Take $W=\{t,v\}$, $W_T=\{t\}$ and one lift. Use
$d_M=4$, $d_u=3$, $\delta=1/4$, $f=1$, $T=8$ and $b=1$. The rows are the local inputs for
Proposition 6.14.

| Place | $\ell$ | $g$ | $F$ | $E$ | $\tau$ | $i$ | $n$ | $s'$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $t$ | $1$ | $3/2$ | $1$ | $1/4$ | $0$ | $0$ | $2$ | $2$ |
| $v$ | $1/2$ | $2$ | $1$ | $1/4$ | $1$ | $1$ | $8$ | $5/2$ |

The second row saturates $n_v\le 4(\tau_v+i_v)=8$. The gain, $F$ and $E$ sums are $4$, $3$ and
$3/4$. The weighted shift therefore equals $25/4$, while its rounded version equals $11/2$.
The first row contributes $4/3$ to the normalized length sum. The second contributes
$(8-3)/3=5/3$, for a total of $3$. Set
$P=L_T=4/3$, $R=R_X=3/4$, $Q=1/2$, $m_0=0$ and $m_*=-c$, where $c=\log(7)/6$.
The ordinary slope identity gives $m_N=5/2-c$. The global checks are
$\delta=2f/T=1/4\le 1/2$, $A=1=b^2$, $I=1=2Q$ and $4fb^2/T+c=1/2+c<1$ since $\log 7<3$.
Here $s'$ lies $1/4$ below $s$ in each row. Taking $h_M=h_*=1$ and $h_N=13/2$ makes the two
maximal-slope input inequalities equalities. The conclusions give $m_N\ge 7/6$ and
$h_N\le 29/4$. The two rows are abstract real data for the finite-sum proposition.

**Definition (local sums).** Let $W,J$ be finite sets of places and lifts, respectively,
with a distinguished finite set $W_T$. Let $\ell,\tau,i,n,s'$ be real functions of the place, and
$g,F,E$ real functions of lift and place. With `sgw`, `Sg`, `Ta`, `IO` and `BeSum`
as in `src/Formalism/SizeWindowBrackets/ClaimGaFree.lean:11–40`, write
$$
\begin{aligned}
s_w &= \sum_{j\in J}(g_{jw}+F_{jw}-E_{jw}),&
S(z)&=\sum_{w\in W}2\ell_w(z_w-\tau_w),\\
G &= 2\sum_{w\in W}\ell_w\Bigl(\sum_{j\in J}g_{jw}-\tau_w\Bigr),&
F_0&=2\sum_{j\in J}\sum_{w\in W}\ell_w F_{jw},\\
E_0 &= 2\sum_{j\in J}\sum_{w\in W}\ell_w E_{jw},&
A&=2\sum_{w\in W}\ell_w\tau_w,\\
I&=\sum_{w\in W}2\ell_w i_w,&
B&=\sum_{w\in W}2\ell_w\frac{n_w-d_u\tau_w}{d_u}.
\end{aligned}
$$
Here $G,F_0,E_0$ stand for `Ga`, `Fo`, `Ee`. The identity $S(s)=G+F_0-E_0$
follows by interchanging the two finite sums for $F,E$ and distributing the place weights.
This is `weightedSlopeExcess_decomposition` in
`src/Formalism/SizeWindowBrackets/ChainSlopeWindows/WeightedSlopeExcessDecomposition.lean:9–18`.

**Proposition 6.14 (ordinary and maximal slope bounds) [Lean, read].**
Take real parameters $d_M,d_u,\delta,f,T,b,P,R,Q,L_T,R_X$ and the six slopes below. Denote the ordinary slope inputs
`muM`, `muMu`, `muN` by $m_0,m_*,m_N$, and the maximal slope inputs by $h_M,h_*,h_N$.
The hypotheses are exactly the following three bundles in `ClaimGaFree.lean:65–102`.

- **`HypLow`.** $\ell_w\ge0$ on $W$, $d_M>0$, $0\le\delta<1$,
  $d_u=(1-\delta)d_M$, $W_T\subseteq W$, $\tau_w=0$ on $W_T$, $i_w\ge0$ on $W$,
  and $n_w\le d_M(\tau_w+i_w)$ on $W\setminus W_T$. In addition,
  $$
  \sum_{w\in W_T}2\ell_w n_w/d_u\le P,\qquad
  \sum_{w\in W}2\ell_w(s_w-s'_w)\le R,\qquad
  m_N=m_*+S(s')-B .
  $$
- **`HypLow2`.** With $c=f\log(T-1)/(T-2)$, assume
  $$
  m_*=m_0-c,\qquad \delta\le 2f/T\le 1/2,\qquad
  \tau_w\ge0\ (w\in W),\qquad A\le b^2,\qquad
  4fb^2/T+c\le1,\qquad I=2Q,\qquad P\le L_T,\qquad R\le R_X.
  $$
  Here $Q$ is the parameter named `IOp`.
- **`HypHigh`.** $\ell_w\ge0$ and $s'_w\le s_w$ on $W$,
  $h_N\le h_*+S(s')$, and $h_*\le h_M$.

Under `HypLow` and `HypLow2` the ordinary slope satisfies
$$
m_N\ge m_0+G+F_0-E_0-(4Q+L_T+R_X+1).
$$
Independently, under `HypHigh` the maximal slope satisfies
$h_N\le h_M+G+F_0-E_0$.

*Proof.* The source is `WeightedSlopeExcessDecomposition.lean:81–204`.

1. **Split the length sum** (`:87–121`). The rank equation makes $d_u>0$. On $W_T$,
   $\tau=0$ leaves exactly the sum bounded by $P$. On its complement, for each $w$ the
   difference between the proposed upper bound and the summand of $B$ is
   $$
   \frac{2\ell_w i_w}{1-\delta}
   +\frac{\delta}{1-\delta}\,2\ell_w\tau_w
   -2\ell_w\frac{n_w-d_u\tau_w}{d_u}
   =\frac{2\ell_w[d_M(\tau_w+i_w)-n_w]}{d_u}\ge0 .
   $$
   This uses the rank equation and the local length bound.
2. **Restore the full place sums** (`:95–105,122–143`). The $i$-sum over the complement
   is bounded by $I$ because $\ell_w i_w\ge0$. The $\tau$-sum over the complement already
   equals $A$ because the omitted terms vanish. Thus
   $B\le P+I/(1-\delta)+\delta A/(1-\delta)$.
   The inequality for $R$ gives $S(s')\ge S(s)-R$. Substitution into the ordinary
   slope identity gives
   $$
   m_N\ge m_*+G+F_0-E_0-R-P-\frac{I}{1-\delta}
         -\frac{\delta}{1-\delta}A .
   $$
3. **Simplify the losses** (`:145–189`). The wrapper reads $I=2Q$ from `HypLow2`
   and factors the $2$ out of the sum. Nonnegative $\ell,i,\tau$ imply $Q,A\ge0$.
   Since $1-\delta\ge 1/2$, we have $I/(1-\delta)\le 4Q$ and
   $\delta/(1-\delta)\le 2\delta$. Hence
   $\delta A/(1-\delta)\le 2\delta A\le (4f/T)A\le 4fb^2/T$.
   The last multiplier is nonnegative by $0\le\delta\le2f/T$.
   Combining this cost with $c$ uses the single budget $4fb^2/T+c\le1$.
   Replace $P,R$ by $L_T,R_X$ to obtain the stated lower bound.
4. **Compare maximal slopes** (`:191–204`). Multiply $s'_w-\tau_w\le s_w-\tau_w$
   by $2\ell_w\ge0$ and sum. Then $h_N\le h_*+S(s')\le h_M+S(s)$, and the same
   sum identity gives the upper bound. $\square$

**The lattices and the local inputs.** Fix a member $D$ with its size record $L$ and a word $u$.
Here $K=D.\mathrm{what}_2.\mathrm{LL}$ and $M_u$ is `(D.fm u).lat 0`. The final Hermitian
lattice $N_u$ is `D.div.Nu u`. Write $N_u^0$ for the submodule `L.NuLat u` before the
fractional-ideal shift. The relevant relations are the following.

- `D.nuIn u` is a norm-preserving injection from the ambient $K$-space of $N_u$ to that of
  $M_u$, with image `(D.fm u).ramSub`. The reference module $M_u^{\rm ram}$ is the preimage of the module of $M_u$ under
  this injection. `LocalQuadraticParts.MuH D u` uses that preimage with the ambient space,
  basis and metric of $N_u$. Its slopes are $m_*$ and $h_*$, while those of $M_u$ are $m_0$
  and $h_M$. See `src/Formalism/LocalRingCardinality/RhoDetPrimeEqMuTildeMulChiPow.lean:291–298`,
  `DataDIVDefs.lean:12–13` in the same directory and
  `src/Formalism/SharpRestriction/Divisibility/LocalQuadraticParts.lean:445,621–630`.
- `NuDef` away from $T$ and the containment clause of `adm26` at $T$ give
  $N_u^0\subseteq M_u^{\rm ram}$ via `nu_le_mram`. The local-to-global step considers
  the ideal of scalars sending a vector into the reference module. A proper such ideal
  would lie in a maximal ideal, contradicting containment at that place.
  Under `NuCommens` a nonzero scalar sends all of $M_u^{\rm ram}$ into $N_u^0$.
  Both span the ambient space of $N_u$ and have rank $d_u$. The quotient in the length
  calculation is the localization of $M_u^{\rm ram}/N_u^0$. In `NuDef` its finite
  length at $w$ is $e_w\,L.\mathrm{lenMN}(u,w)$, where $e_w$ is `ramIdx w`.
  See `DataDIVDefs.lean:31–54`,
  `src/Formalism/SharpRestriction/GlobalSchurBounds/LinkPk.lean:23–35,65–71,104–105,121–130`,
  `TopDensityNGeSixteen.lean:1579–1599` and
  `src/Formalism/LocalToGlobal/GlobalTheory/PlacesP.lean:110–127`.
- `NprimeDef` identifies the module of $N_u$ with $I_uN_u^0$, where
  $I_u=\prod_{w\in W}\mathfrak p_w^{-\lfloor e_ws_w\rfloor}$ and
  $\mathfrak p_w$ is the prime ideal at `D.plEq w` (`DataDIVDefs.lean:15–24`).
  Thus the source uses a pullback, a commensurable sublattice and a fractional-ideal
  multiple. The rank deficit compares the original rank parameter `D.duS u` with
  the rank $d_u$ of $N_u$. Here `duS` is the complex dimension of `(D.mem u).A.Mu0` (`RhoDetPrimeEqMuTildeMulChiPow.lean:345–346`). The relative-index computation takes place between the
  two rank-$d_u$ lattices in the ambient space of $N_u$.

**The three size sums.** With $\bar w=D.\mathrm{plEq}(w)$,
$\ell_w=e_w\,\mathrm{lw}(K,\bar w)$ and
$\mathrm{lw}(K,\bar w)=\log\mathrm N\mathfrak p_w/[K:\mathbb Q]$.
By definition, for every real $y$,
$\mathrm{sz}(w,y)=\mathrm{sizeOfVal}(\bar w,e_w y)=2\ell_w y$.
The record identifies $e_w$ with the ramification index at $\bar w$ (`ram_eq`).
The three equalities `Ga_eq`, `Fo_eq` and `Ee_eq'` distribute the factor $2$ and give
$$
\begin{aligned}
L.\mathrm{Ga}
 &=\sum_{w\in W}\mathrm{sizeOfVal}\Bigl(\bar w,
         e_w\Bigl[\sum_{j\in J}L.\mathrm{gainD}(j,w)-L.\tau(w)\Bigr]\Bigr),\\
L.\mathrm{Fo}
 &=\sum_{j\in J}\sum_{w\in W}\mathrm{sizeOfVal}(\bar w,e_w L.F(j,w)),\\
L.\mathrm{Ee}(u)
 &=\sum_{j\in J}\sum_{w\in W}\mathrm{sizeOfVal}(\bar w,e_w L.E(u,j,w)).
\end{aligned}
$$
Here $W=L.\mathrm{supp}$ and $J=\{1,\ldots,D.R.m\}$. Gains use `gainD`, which zeroes the
gain at dropped residue characteristics. Only the $E$ sum depends explicitly on $u$.
These identities use the real-valued size function on the given inputs. The actual integer
ideal exponent occurs at the separate rounding step in $I_u$.
See `DataArith.lean:39–46`, `DataParams₂.lean:203–222`,
`RhoDetPrimeEqMuTildeMulChiPow.lean:134–138` and `TopDensityNGeSixteen.lean:1482–1512`.

**How the archive fills the hypotheses.** In `PlacesP.lean:297–435`, `places_at_of`
takes `NprimeDef`, `NuDef`, `NuCommens`, positive rank, `adm26` with constant $C_{26}$,
and `NprimeMuR` with constant $C_\mu$. Both constants are bounded by $C$. Its remaining
inputs are the local containment and length bound away from $T$, natural-valued $\tau$,
nonnegative $i$, zero $\tau$ above $T$, vanishing local length or `lenMN` off support,
the budget $A\le b^2$, and the three numerical bounds $T>2$, $2f/T\le1/2$ and
$4fb^2/T+c\le1$. Here $T=(D.\mathrm{mem}\,u).A.T$, $f=D.R.f$, $b=L.\mathrm{sc}.b$,
$W_T$ is the subset of $W$ with residue characteristic $T$, and $Q=\mathrm{IOsum}(L)$.
The local functions are $g=L.\mathrm{gainD}$, $F=L.F$, $E=L.E(u,\cdot,\cdot)$,
$\tau=L.\tau$, $i=L.\mathrm{io}$ and $n=L.\mathrm{lenMN}(u,\cdot)$.
Away from $T$, containment is in the local ideal power with exponent
$\lfloor e_w\tau_w\rfloor$ (natural floor in Lean). Off support the containment
uses exponent zero. See `QuadraticLogDerivCongr.lean:163` for `IOsum`.
The proof assembles the witnesses as follows.

1. **Rank and truncation** (`:313–333,359–370,405–420`). With $d_M=D.\mathrm{duS}(u)$,
   `adm26` gives $d_u/d_M=(1-1/(T-1))^f$. Positivity of $d_u$ forces $d_M>0$.
   `deficit_bounds` (`WeightedSlopeExcessDecomposition.lean:35–62`) uses
   $0<1-1/(T-1)<1$ and Bernoulli's inequality, giving
   $0\le\delta=1-d_u/d_M<1$ and $\delta\le f/(T-1)\le 2f/T$.
   The proof takes $P=L_T$ equal to the exact truncated sum above $T$.
   The last clause of `adm26` supplies its bound
   $L_T\le C\,\#D.\mathrm{host}.\mathrm{TT}\,m(a/k+b')\log T$.
2. **Ordinary slope** (`:129–169,334,371–380`). The conditional theorem `mu_index_sum`
   first gets a finite relative index for the same-rank inclusion. It factors that
   index into prime norms to local length powers, takes logarithms and divides the
   normalized log cost by rank (`:61–102`). In `mu_eq` the off-support input and
   `NuDef` restrict the sum to $W$, and the latter converts length to $e_w n_w$.
   The fractional-ideal shift `J.mu_diff` adds
   $\sum_w 2\,\mathrm{lw}(K,\bar w)\lfloor e_ws_w\rfloor$.
   It applies the fractional-ideal slope formula to $I_u$, then expands the norm
   of $I_u$ as a product of powers of prime norms
   (`src/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean:352–397`).
   Set $s'_w=\lfloor e_ws_w\rfloor/e_w$. Then the resulting slope identity is
   $m_N=m_*+S(s')-B$ because the $\tau$ terms cancel.
3. **Maximal slope** (`:171–237,335–351,393–404`). Set $k_w$ equal to the natural floor
   of $e_w\tau_w$, which is exactly $e_w\tau_w$ by the natural-valued input. At $T$ it
   is zero. To glue the local containment bounds, at each place multiply by a
   scalar in the product of the other prime powers and outside that place's prime.
   A prime containing that product would contain one of its factors, forcing equality
   with one of the other maximal ideals. The local membership criterion then gives an
   inclusion of $N_u^0$ in
   $(\prod_w\mathfrak p_w^{k_w})M_u^{\rm ram}$. After multiplying by $I_u$, monotonicity
   of maximal slope and the fractional-ideal norm bound yield $h_N\le h_*+S(s')$.
   The other comparison $h_*\le h_M$ is a clause of `adm26`. Integer floor gives
   $s'_w\le s_w$.
4. **Remaining losses** (`:381–392,421–435`). Take $R=R_X$ equal to
   $\sum_w2\ell_w(s_w-s'_w)$. Rewriting it as the negative of the difference
   between the rounded and unrounded weighted shifts allows the absolute bound
   in `NprimeMuR` (`src/Formalism/SharpRestriction/GlobalTheoremInputs.lean:69–70`) to give $R_X\le C\,L.\mathrm{sc}.X''(D.R.n)$.
   The input `adm26` also gives $m_*=m_0-c$, and unfolding `IOsum` gives $I=2Q$.

**Remark (connection to Proposition 6.11).** In `slopesN_at_of`, `Places_at L C`
supplies the three bundles and both bounds on $L_T,R_X$. The two calls in Proposition
6.14 are followed by the three size-sum rewrites. The upper bound is weakened by
$C m B_0\ge0$ via `loss_bound_nonneg`. For the lower bound, $C\ge4$ and $Q\ge0$
give $4Q\le CQ$, so $4Q+L_T+R_X+1\le\mathrm{LoU}(L,C,u)$.
This proves `SlopesN_at` (`TopDensityNGeSixteen.lean:1529–1539`).
The family wrapper `slopesNF_of` applies it at every member beyond the threshold
(`:1541–1546`). On the main path, the family inputs enter through `placesF_min'`
(`src/Formalism/LocalToGlobal/GlobalTheory/PlacesMin.lean:23–116`). It takes a common
threshold and passes the level-prime summary, ranks, commensurability, and the
`LinkG` and `LinkMu` estimates to `places_at_of` at lines 101–105.
The rank and slope suppliers for this application are traced in §6.4.7.
The call is explicit in `src/Formalism/SharpRestriction/GlobalSchurBounds/LossesSmallShares.lean:505,510`.
Proposition 6.11(1) transports this input into Clause 7. The conditional use of
Proposition 6.10 is precisely item (3).

For comparison, Bost's canonical filtration uses torsion-free quotients with
quotient Hermitian metrics [Paper; Bost1996, Appendix A.3, pp. 147–148].
Here the local length of the finite-index quotient measures a slope loss.
Issue #5 identifies the pointwise consumer and Jaswal describes the comparison
as a shift by the gains [Community; G2 and Jaswal2026, §4, printed p. 21].

The finite-sum and assembly proofs above are [Lean, read]. The underlying level-prime
facts `adm26`, `LinkG` for the local containment and length estimates, `LinkMu` for
the rounding bound, and the index and Hermitian fractional-ideal theorems used in
`PlacesP` are named inputs [Lean]. Their deeper arithmetic proofs and the upstream
construction of the lattice data are outside this reading [Open].

---

### 6.4.7 The rank and slope at the level prime

**Motivation.** In the pointwise slope comparison the reference lattice is the ramified part of the level-zero lattice, transported to the division space. Its rank determines the denominator of the local length loss. Its average slope determines the starting point for adding gains. Both quantities come from the same level-prime operation: take the kernel of each coordinate sum over the residue-field units. Each sum eliminates one coordinate in its own direction. The remaining integral directions have a different Gram determinant, even when the original unit action is isometric.

**Example 6.15 (two blocks).** Take $T=7$, two level places with residue field $\mathbb F_7$, and the product of their unit groups. Each factor has six elements. In one factor the five vectors $e_a-e_1$, indexed by $a\ne1$, have Gram matrix $I_5+J_5$, where every entry of $J_5$ is one. Its eigenvalues are $6,1,1,1,1$. In two factors, their tensor products give $25$ directions from the original $36$. The tensor Gram determinant is $6^{10}$, since each factor contributes its determinant to the fifth power. Take the coefficient field $\mathbb Q(i)$ with the standard Hermitian metric, and take a slice with the standard lattice $\mathbb Z[i]^r$. The two blocks below use $r=1$ and $r=2$. The reference slope before imposing the sums is zero in both examples. The determinant column is the ramified Gram determinant at the one complex place.

| Slice rank $r$ | Level-zero rank | Ramified rank | Gram determinant | Ramified slope |
|---:|---:|---:|---:|---:|
| 1 | 36 | 25 | $6^{10}$ | $-10\log(6)/25$ |
| 2 | 72 | 50 | $6^{20}$ | $-20\log(6)/50$ |

The deficit is $11/36$ in each block. A weighted length numerator $A$ in the division formula would be divided by $25$ or by $50$, respectively. The average slope shift stays equal to $-(2/5)\log 6$ because the determinant exponent and the rank double together. These are examples of the finite Hermitian calculation.

**Definitions and hypotheses.** Fix a prime $T>2$, a finite index set $I$ with $f$ elements, and a group $G_i$ of order $T-1$ for each $i\in I$. In the archive $G_i=\mathbb F_i^\times$ with $\lvert\mathbb F_i\rvert=T$. Write $G=\prod_iG_i$, and use $a_i$ for the element with entry $a$ at $i$ and identities elsewhere. For a function $F$ on $G$ set $S_i F(h)=\sum_{a\in G_i} F(a_i h)$. Put $U=\bigcap_i\ker S_i$. The archive uses the unaveraged sums. Inversion of the summation variable leaves the sum unchanged.

Let $K$ be a totally complex number field and let $W$ be a finite-dimensional $K$-space of positive dimension $r$. Give $W$ a Hermitian metric at each complex place and a finitely generated $\mathcal O_K$-lattice $P$ spanning $W$. The induced model has an injective $K$-linear map from $W^G$ into the level-zero ambient space. On this image the metric is the orthogonal sum of the metrics on $W$. The level-zero lattice $M_0$ is exactly the image of $P^G$, and its rational ramified subspace is the image of $U$. Let $M_{\mathrm{ram}}=M_0\cap U$ under this identification. The slope convention is $\mu(M)=-\log\operatorname{ht}(M)/(n_\infty\operatorname{rk}_K M)$, where $n_\infty$ is the number of complex places and the height uses Hermitian Gram determinants and the finite-index correction. This is the convention of the archive's $\mu$, with the complex Gram determinant itself in the height calculation. Bost gives the classical definition of normalized Hermitian slope and the canonical polygon in Appendix A.2–A.3, pp. 146–148. [Bost1996](https://www.numdam.org/item/SB_1994-1995__37__115_0/)

**Lemma 6.16 (rank and average slope of the ramified block).** Under these hypotheses, write $d_0=\operatorname{rk}_K M_0$ and $d=\operatorname{rk}_K M_{\mathrm{ram}}$. Then
$d=d_0(1-1/(T-1))^f$
and
$\mu(M_{\mathrm{ram}})=\mu(M_0)-f\log(T-1)/(T-2)$.
The rank identity also holds for a finite free $G$-set $X$ in place of $G$, with $d_0=\dim_{\mathbb C}\mathbb C^X$ and $d$ the dimension of the joint kernel on $\mathbb C^X$. Here free means that a group element fixing any point is the identity.

**Proof.** Write $s=T-1$ and $m=s-1$. For each $i$ and $a\ne1$ let $b_a=e_a-e_1$. The products $b_{\alpha}=\bigotimes_i b_{\alpha_i}$, indexed by tuples $\alpha$ with every entry different from the identity, lie in the joint kernel because each $b_a$ sums to zero. Their values on such tuples form the identity matrix. A function in the kernel is determined by those values: whenever a coordinate equals $1$, express that value as the negative sum of values obtained by replacing the coordinate by a nonidentity element, and induct on the number of identity coordinates. Thus $F=\sum_\alpha b_\alpha F(\alpha)$. The same reconstruction holds for functions valued in $P$, since its coefficients are integers. It identifies $M_{\mathrm{ram}}$ with $P^{m^f}$ through this particular integral map. The ambient rank is $rs^f$, and the ramified rank is $rm^f$. On a free finite $G$-set, a choice of representative gives a bijection from $G$ to each orbit, and the argument applies on every orbit with scalar coefficients. This gives the same rank fraction. If $f=0$, the empty product is one and the joint kernel is the entire ambient space.

For the metric, $\langle b_a,b_b\rangle=\mathbf 1_{a=b}+1$. The Gram matrix in each factor has determinant $s$. The full Gram matrix $Q$ is their tensor product and for $f\ge1$ has determinant $s^{f m^{f-1}}$. For $f=0$ it is the identity of size one. To see precisely how its determinant enters the slope, take a $K$-basis of $W$ from $P$ with $\mathcal O_K$-span $E$ of finite index $J$ in $P$. For a product of $b$ copies of $P$ injected with Gram factor $Q_b$, the basis formed from $b$ copies of this basis has index $J^b$. At each complex place, its Gram matrix is $Q_b\otimes H_v$ where $H_v$ is the basis Gram matrix of $W$. Its determinant is $(\det Q_b)^r(\det H_v)^b$. Consequently the height is $\operatorname{ht}(P)^b(\det Q_b)^{r n_\infty}$, since the finite-index correction is also raised to the $b$-th power. Dividing its negative logarithm by $br n_\infty$ gives $\mu(P)-\log(\det Q_b)/b$. Apply this first with $b=s^f$ and $Q_b$ the identity, then with $b=m^f$ and $Q_b=Q$. The loss is $f\log(s)/m$. The positivity assumptions ensure positive ranks, positive Gram determinants and a nonzero denominator. $\square$

**How level zero supplies the hypotheses.** For a word $u$, set $T=(D.mem\,u).A.T$ and $f=D.R.f$. On the rank side the input is the finite equivariant model `FreeT`. Its equivalence $\Theta$ identifies the zero-level complex forms with scalar functions on $X$. Equivariance carries each local diamond operator to translation in one coordinate, so summing the operators carries its kernel to the zero-sum kernel. This identifies $D.duS\,u$ with $\lvert X\rvert$ and $(D.mem\,u).A.du$ with the joint-kernel dimension. The archive first proves the integer identity $d(T-1)^f=d_0(T-2)^f$, then divides in $\mathbb Q$ using $T-1\ne0$.

For the metric side the archive constructs the slice from forms supported on representatives of the free diamond orbits of classes. Restrict a rational form to the classes belonging to one translated support, then translate back. Summing these translates recovers the original form. The supports partition the classes, so the decomposition is unique. The integral membership test is pointwise on classes and local bases, and the diamonds and their inverses preserve the lattice. Hence membership in the full lattice is equivalent to membership in the slice lattice in every coordinate. Disjoint class supports are orthogonal at every infinite place. Each diamond acts isometrically, so the inner product on a translated copy is the slice inner product. Finally the coordinate norm sums correspond to the sums $S_i$ by reindexing the translates. This yields the induced model in Lemma 6.16. The archive proves that the level-zero lattice is nonzero using a nonzero polynomial value supported on a class and the full rational span of the lattice. Projection onto the identity summand sends the full lattice into the slice lattice and is the identity on the slice. The slice therefore spans over $K$. It is finitely generated by the Noetherian property of the ring of integers and nonzero because a zero slice would give a zero full lattice. With $T>2$ and $r>0$ the ramified lattice is also nonzero.

The tied level-zero forms supply the split diamond action and the stabilizer condition `admS` (`StabZero`). The finite-character hypothesis `ChiFin0` gives a common positive exponent annihilating the level-zero character and requires its values to lie in the embedded coefficient field. In particular every conjugate of such a value has modulus one. The isometry proof uses the corresponding equality of diagonal norms and polarization. The archive's `HidaSetting` asks for $2fN(m)+1<T$, $4a_{\max}<T$, $2(w_{j,\tau,a}-w_{j,\tau,b}+N(j))<T$ for all $j\le m$, $\tau,a,b$ and nonnegative $b_{\rm Top}$ at the top places. With $N(m)\ge1$ this ensures $T>2f+1$, as well as $T>2$ in the archive's ranks. The finite group proof concerns an average Hermitian slope. Any deeper assertion about the construction of a Hida ordinary summand, for example via a unit-root projector for a $U$-operator, remains an upstream question [Open]. `HidaSetting`, the tied arithmetic data and the deeper suppliers of their geometric identities are named inputs [Lean].

**The call in PlacesP.** `transposed_slope_of_form_tie` takes the actual family pair `Nonempty FreeT` and `SlopeLine` delivered by `slope_free_branch_family` and invokes `division_side_conditions_at_sizeData`. This supplies the rational rank equation, the average slope equation and the maximal-slope inequality. The maximal inequality uses the sublattice inclusion with the restricted metric (with equality in the zero-dimensional branch). `RamifiedRankLines` casts the rank identity to $\mathbb R$ and transports both slopes using `ram_slopes`, an isometry along `nuIn` carrying `MramL` to the level-zero ramified lattice. In `division_rank_slopes_of_lines` these become the first three fields of `adm26`. Its last two fields use separate local length inputs. In the positive-rank branch of the length estimate, Bernoulli's inequality applied with $1/(T-1)$ and $T>2f+1$ gives $d/d_0\ge1/2$. This permits replacing $d_0$ by $2d$ when normalizing the length bound.

The family call `LvlWire.slope_lemma_division_side` passes `J.lemma_five_one_of_theorem_two Fm hTu hE` as the `LevelTFamily` argument of `placesF_min'`. Here `hE` is the `LvlF` obtained from the tied forms, and the level summary uses $C_{26}=4\cdot9$. At the selected scale and index `placesF_min'` passes `h26 x e3 i` to `places_at_of`. In that body `nuFull_of` uses the commensurability witness and the nonzero fractional ideal to give a full division lattice. `NuFull.rank` then identifies its rank with $d$. The separate positive-rank input `hrank` and `c1` force $d_0>0$. The argument `hform` to `deficit_bounds` is now the actual identity $d=d_0(1-1/(T-1))^f$. The deficit witness is $1-d/d_0$, and the average length terms use $d$ in their denominator. The second field `c2` supplies the reference average slope shift, while `c3` supplies the maximal-slope comparison. This is the application within the previously traced pointwise comparison.

**Proof references.** All paths below lie in the fixed `lean.tar.gz`, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The detailed source map records the arithmetic suppliers, consumed projections and reading boundaries.

- [Lean, read] Finite rank and rational cast: `src/Formalism/LogVandermondeBounds/LogVandermondeProofs/MulSingleMulApplySelf.lean:10–210` and `src/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean:751–857`.
- [Lean, read] Integral fibre kernel and determinant normalization: `src/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeRamifiedInducedPrimeField.lean:18–107,149–259,299–355` and `src/Formalism/LocalToGlobal/Columns/SliceIntegralDeltaNeBot.lean:127–303,421–556,681–710`.
- [Lean] Arithmetic model and its finite-character assembly: `src/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeRamifiedInducedPrimeField.lean:547–850`, `src/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeLineRamifiedFormula.lean:24–69` and `src/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeFormulaOfCharacterFinite.lean:12–20`.
- [Lean, read] Consumption of the rank and slopes: `src/Formalism/SharpRestriction/GlobalSchurBounds/LinkMin.lean:463–608,638–650`, `src/Formalism/LocalRingCardinality/Lemmas.lean:59–67,101–113`, `src/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/NoColumnCase/LvlWire.lean:17–43`, `src/Formalism/LocalToGlobal/GlobalTheory/PlacesMin.lean:97–105` and `src/Formalism/LocalToGlobal/GlobalTheory/PlacesP.lean:309–420`.

---

### 6.4.8 From residue-field units to the level-zero forms

A congruence condition at the level prime starts with reduction of a lattice. To impose a condition on an automorphic form, one also needs to know which operator on forms corresponds to a unit in the residue field. At level zero this correspondence comes from the diamond actions on classes and on their value spaces. The class action identifies which blocks can be moved to one another. The value action tells us what to transport. Together they turn a zero-sum function into a form with the required local vanishing.

**Examples [Expository].** Take one residue coordinate and one scalar value on one free orbit. At $T=5$, in $\mathbb Z[i]$ take $\pi=2+i$. It has norm $5$. Reduction at $(\pi)$ sends $i$ to $-2$ in $\mathbb F_5$, so $\pi$ reduces to zero and $\bar\pi$ to $4$. In unit order $1,2,3,4$, the function $(1,-1,0,0)$ sums to zero. The fibre sum at $2$, for example, reads the entries at $2,4,1,3$ and gives zero. At $T=7$ use $\mathbb Z[\omega]$, where $\omega^2+\omega+1=0$, and take $\pi=3+\omega$. Its norm is $9-3+1=7$. Reduction sends $\omega$ to $4$, and $\bar\pi=2-\omega$ reduces to $5$. In unit order $1,2,3,4,5,6$, take $(1,0,-1,0,0,0)$. The fibre sum at $3$ reads the entries at $3,6,2,5,1,4$ and again gives zero. In the scalar orbit model with pullback by multiplication, these are the actual form values in the chosen trivialization. With nontrivial value transport, the same lists specify values of the *translated* forms at the orbit representative. These examples isolate the quotient and orbit constructions. The host congruence, valuation, chart and size hypotheses below are additional arithmetic inputs.

**Definition (the two level-zero records).** Fix a member $u$ of the family and write $T=T(u)$. The archive calls the CM field $E$ and its real field $F$. The index $v$ runs over the selected primes $P$ of $E$ dividing the integral element $\pi$ with $\pi\bar\pi=T$. Write $k_v=\mathcal O_E/P$. The record `AtTTied` identifies $v$ with the prime $P\cap\mathcal O_F$ above $T$, supplies reduction to $k_v$, and ties the two sides to valuations in the coefficient field. It includes the original host congruence on $\pi$ and its membership in the specified subfield. The flag `seenP` chooses whether $\pi$ or $\bar\pi$ has positive valuation under the specified embeddings. This is information at coefficient-field places.

The record `Forms0` keeps this prime data, a class and level description, an evaluation and value-space description, and a common auxiliary-prime localization with its level condition. For the lattice $L_c$ of a class $c$, let $L_c^\vee$ be its Hermitian dual and $K_{v,c}=L_c+P L_c^\vee$. The reduction maps in `lv0` are surjective, semilinear via reduction, and have kernels $P L_c^\vee$ and $P K_{v,c}$, respectively. The distinguished functional on the first quotient has preimage of zero equal to $K_{v,c}$. If $z$ maps to a vector of functional value $1$, the image of $Tz$ in the second quotient is the distinguished vector. The additive comparison `fMe0` identifies the chart functional with the prescribed residue functional after transporting into chart coordinates. The up and down comparisons describe the chart moves, their local lattice equalities and their action on values with the inverse level-character factor. The norm and `bw0` fields retain the prescribed metric and weight comparison. Here level zero is the index $i=0$ of the chain. The residue prime $T$ still occurs in the level-zero data. See `src/Formalism/LocalToGlobal/HermitianForms/PrkSmul.lean:25–93,134–166` and `src/Formalism/LocalToGlobal/GroupLattices/DownNaturalLevelZero.lean:12–30`.

**Lemma (conditional construction of the level-zero ramified forms) [Lean, read].** Fix a word of a standard column record $D=I.\mathrm{rec7}(l,Z)$ with its supplied laws and pins. Use the chart, value, lattice and level comparisons for $I$, and assume the level-zero stabilizer condition `admS`. In the finite action step, write $C$ for the class set, $M$ for the complex space `Mu0`, $G=\prod_v k_v^\times$, and $V=\mathbb C^d$ for the common coordinate space supplied by the level-zero evaluation theorem. The supplied comparison is a linear isomorphism $\Phi:M\to V^C$. The class action is free, the operators give a representation $\rho$ of $G$, and $\Phi(\rho(g)\phi)(c)=0$ implies $\Phi(\phi)(gc)=0$. The action of a single unit $a$ in coordinate $v$ agrees with the prescribed $\rho_T(v,a)$.

Choose representatives $c_q$ of the class orbits. For every complex function $b$ on $G\times(C/G)\times\{1,\ldots,d\}$ with zero sum in each unit coordinate separately, there is a unique $\phi\in M$ with
$$
\Phi(\rho(g)\phi)(c_q)_j=b(g,q,j).
$$
It belongs to the archive's `Mram`, and every form in `Mram` is obtained this way. The prime and chart hypotheses used to obtain the action are those of the standard comparison producer, with the split-prime and stabilizer comparisons specified below.

**Proof.** First construct the prime record. The map `underT` contracts a prime dividing $\pi$ to $\mathcal O_F$. The norm identity puts $T$ in the contraction. Two selected primes above the same real prime are equal or conjugate by the split-prime comparison. The conjugate case would put $\bar\pi$ in a selected prime, contrary to `conj_piT_notMem`. Conversely, take a prime above a real prime containing $T$ by integral lying-over. It is nonzero since it contains the nonzero integer $T$. Primality and $T=\pi\bar\pi$ put either $\pi$ or $\bar\pi$ in it. In the second case take the conjugate prime, which has the same contraction. This proves bijectivity.

Use the quotient maps for `res`. They are surjective, kill $\pi$, and send its conjugate to a nonzero element by the preceding exclusion. Extension followed by reduction kills an integer of $F$ exactly when it belongs to the contraction. At a coefficient-field prime $w$ of residual characteristic $T$, first put $T$ in its prime ideal. The supplied `tauAt_mem_iff` then matches ideal membership at the selected real prime with membership of the transported integer at $w$. Positive valuation is equivalent to this membership. For `seenP`, when the flag is true the required membership is the defining `seenC` condition. When false, use primality at $w$ and the norm identity under each embedding. The equality of the embedded copies of $\pi$ in the prime law makes membership for one embedding imply membership for all. Thus in the false case every embedded conjugate belongs to $w$. Identify the integral conjugate with the host conjugate by compatibility of the embeddings. The stated norm, subfield and congruence conditions are inherited from $X$. This is the complete assembly in `src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnderTBijective.lean:11–98`. The field and prime laws, including `tauAt_mem_iff`, enter as supplied comparisons [Lean].

The standard form comparison chooses the common auxiliary-prime data and finite charts. At the two endpoints the chart type has a unique element. Use its default element as representative, and use uniqueness to rewrite the chart of each class to this representative. The geometric comparison at the base endpoint then has a single chart for all classes. The producer takes $A(u)=\mathrm{atTTied}(I,l,Z,u)$, uses the chosen projections and their identity witnesses, and views the compatible quotient maps as `LvTied` by copying their maps and laws. The chart representative gives `cls0`. The chart evaluation, determinant, inner-product and dilation comparisons give `val0`. The common auxiliary-prime data and the endpoint chart supply `glev0`. Specializing the local functional and up/down comparisons to the unique chart supplies `fv0` and the natural transport fields. The metric and weight comparisons supply the final two fields. For the determinant comparison the producer takes the change-of-basis matrix to be the identity, using the standard-coordinate Gram and lattice identities. There is no transport across chart types at this endpoint because the representative equals every chart label.

The reduction supplier `exists_level_projections` identifies the coordinate dual with the decorated shifted lattice and identifies the kernel of reduction with the selected prime ideal. Consequently the sum defining $K_{v,c}$ agrees with the decorated kernel lattice. It uses the two localization equalities, one for the shifted lattice and one for this kernel lattice, to take their reduction maps. The projection laws supply surjectivity, scalar compatibility and the two kernels. On the first reduction the chart functional agrees with the decorated functional, so the decorated zero criterion supplies the required kernel of the composite. On a lift with functional value $1$, `reductionModPrime_levelPrime_smul_eq` identifies the image of $Tz$ with the decorated distinguished vector. Finally the maps agree on local representatives by `proj_mk`, giving the identity witnesses used in the standard comparison. See `src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReductionModPrimeLevelPrimeSmulEq.lean:197–231`.

In the source the preceding specialization occurs inside the construction of `FormsTiedSym`, before packaging the family as `ColsTiedSym`. The actual `FormsTiedSym.to0` projection then copies `atT`, the auxiliary localization and `glev0`, and evaluates every indexed field at $0$ using the proof $0\le m$ and, where required, the left endpoint witness. This proves each field of `Forms0`; the transport compares the data of the same word and the same chart. The chart and value suppliers `exists_charts`, `charts_funKilled`, `val_tied`, `dilTied`, `fvTieG`, `upNatTie`, `dnNatTieG_cols`, `ipV_norm_tie` and `bw_tie` enter through their specified comparison properties [Lean]. See `src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStandardFormComparisonSymmetricLevelMember.lean:52–108,127–140,160–178,224–243`, `src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemFiCComp.lean:82–111`, and `src/Formalism/LocalToGlobal/GroupLattices/Joint0.lean:13–30`.

Now pass from the record to coordinates. The split comparison and the diamond-existence theorem supply single-coordinate diamond elements. Each $k_v$ has $T$ elements, so its prime-field identification transports $k_v^\times$ to $(\mathbb Z/T\mathbb Z)^\times$. Products of the individual diamonds give the commuting action used by the coordinate map. To check freeness, represent a group element fixing $c$ by a multi-diamond. Each component of its residue multiplier is nonzero. The stabilizer comparison forces every component to equal $1$. The diamond transport gives the zero-implication of the lemma, and the single-coordinate comparison identifies the operator with $\rho_T(v,a)$. These are the inputs used in `free_rank_model_of_diamonds`. See `src/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/GroupActionMulSingleEqDilation.lean:195–247,253–304`.

Define $E(\phi)(g,q,j)=\Phi(\rho(g)\phi)(c_q)_j$. If $E(\phi)=0$, all the value blocks of $\rho(g)\phi$ vanish at the representatives. The zero-implication makes $\Phi(\phi)$ vanish at every $gc_q$, hence $\phi=0$. The map $(g,q)\mapsto gc_q$ is bijective: surjectivity follows from the choice of representatives, and equality first forces the same orbit and then the same group element by freeness. Therefore domain and codomain of $E$ have the same finite dimension and $E$ is surjective. Since $G$ is abelian and $\rho$ is multiplicative, $E(\rho(a)\phi)(g,q,j)=E(\phi)(ag,q,j)$. Applying this to a single-coordinate unit and summing proves that $E$ takes the unaveraged operator `Nm v` to the fibre sum. By definition, $\mathrm{Mram}=M\cap\bigcap_v\ker(\mathrm{Nm}_v)$ in the ambient value space. Thus the unique inverse image of $b$ is the claimed form, and conversely any form in that subspace gives such a $b$. This reproduces the coordinate-map proof and the single-coordinate transport, without requiring the numerical rank or slope formula. See `src/Formalism/LocalToGlobal/GlobalTheory/GL6/CoordMapInjective.lean:23–99`, `src/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeLineRamifiedFormula.lean:18–45`, and `src/Formalism/LocalRingCardinality/DataKernels.lean:146–152`.

**Remark (what “ordinary” means here).** The local condition actually proved is the vanishing of each diamond sum. Over $\mathbb C$, dividing that sum by $T-1$ gives the projector onto the invariants of that residue-unit coordinate. Its kernel is the sum of the nontrivial character spaces in that coordinate. The common kernel requires nontrivial character in every coordinate. The coefficient-place flag used in the prime record has the separate job of selecting the positive-valuation side of the split prime.

For this application, `HidaSetting` is precisely the size and weight hypothesis $2fN(m)+1<T$, $4a_{\max}<T$, the alcove inequalities $2(w_{j,\tau,a}-w_{j,\tau,b}+N(j))<T$ for all indicated weights at $j\le m$, and nonnegative $b_{\mathrm{Top}}$ at the top embeddings. The proof of the free coordinate model takes the forms and stabilizer data independently of this setting. See `src/Formalism/SharpRestriction/GlobalSchurBounds/ProductFirstZerothParts.lean:131–141`. The slope wrapper additionally takes `HidaSetting` and `ChiFin0`. The latter supplies a common positive exponent for the level character and membership of its values in the embedded coefficient field. In classical Hida terminology an ordinary part is the part selected by the unit eigenvalues of the relevant normalized $p$-adic Hecke operator. The definition of `adm26` uses the ramified lattice, the Hermitian slope comparisons and the local length bounds. An identification of these finite diamond conditions with a Hida ordinary summand requires further arithmetic input [Open]. For the invertible summand and its projector see Hida, *$p$-adic ordinary Hecke algebras for $\mathrm{GL}(2)$*, p. 1298. [Original article](https://www.numdam.org/item/AIF_1994__44_5_1289_0.pdf)

**Remark (the argument passed to the division proof).** At a point of the family the real-place second-layer hypothesis supplies $C$ and the finite-character proof for $S=C.\mathrm{forms}(u)$. The family bridge pairs them with the stabilizer hypothesis. `freeTT_holds` passes $S.\mathrm{to0}$ to `freeT_0`. `slopeLineT_holds` passes the same projection together with the pointwise `HidaSetting` and `chiFin0_to0S S hC` to `slopeLine_0`. The other branch of `level_lines_of_form_tie` supplies the length comparison. The resulting `hE : J.LvlF Fm` is the argument of `J.lemma_five_one_of_theorem_two Fm hTu hE`. Its pointwise specialization is the `h26 x e3 i` passed to `places_at_of` by `placesF_min'`. Thus it is the conditions proved *using* the forms that reach `adm26`; the record itself serves upstream. See `src/Formalism/SharpRestriction/GlobalSchurBounds/LinkTied.lean:31–67`, `src/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/NoColumnCase/LvlWire.lean:15–43`, `src/Formalism/SharpRestriction/GlobalSchurBounds/LinkMin.lean:584–622`, and `src/Formalism/LocalToGlobal/GlobalTheory/PlacesMin.lean:101–105`.

Lean citations in this subsection refer to the pinned [Alpöge archive](../sources/SOURCES.md#a2), joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`.

### 6.4.9 Why the split diamonds act freely

The inverse in §6.4.8 needs two facts about the same projected form $F=(C.\mathrm{forms}(u)).\mathrm{to0}$. First, prescribed value blocks extend from class representatives to adelic forms. The obstruction is a rational stabilizer that could impose an extra relation on a block. Second, changing a residue-unit coordinate moves the class freely. The second assertion requires a separate argument: a diamond can fix a double coset through a rational element even when the rational stabilizer of the original representative is trivial.

**Two local calculations [Expository].** In each example the two components of the integral split algebra are interchanged by conjugation. Let $Q$ be the first component reduced modulo $T$. The functional on the standard localized dual lattice in rank one is $f(x_+,x_-)=x_+\bmod T$. The examples verify the split local hypotheses at $T$. Global host and auxiliary congruences are additional inputs.

- At $T=5$, take $E=\mathbb Q(i)$ and $\pi=2+i$. The selected root is $i=3\bmod5$, so $\pi=0$ and $\bar\pi=4$ in the selected residue field. For $\alpha=2i$ one gets $\alpha^2=-4$ and $\alpha=1\bmod5$. The lift $r=11\bmod25$ has $r^2=21=-4\bmod25$, and $2r$ is a unit. In the two evaluations $\alpha\mapsto r,-r$, the expression $e=(1+\alpha/r)/2$ has components $(1,0)$. For $k=2$, the local scalar is $(1/2,2)$, or $(13,2)\bmod25$. Its norm is one and $2f(\delta x)=2\cdot3 f(x)=f(x)$ in $\mathbb F_5$. The fourth power has first coordinate $13^4=11\bmod25$, which is $1\bmod5$. It therefore fixes $f$. A diamond with multiplier $2$ itself cannot fix $f$, since $f(1,0)=1$.
- At $T=7$, use $\omega^2+\omega+1=0$ and $\pi=3+\omega$ in $\mathbb Q(\omega)$. The selected evaluation $\omega=4\bmod7$ gives $\pi=0$ and $\bar\pi=5$. Here $\alpha=1+2\omega$ has square $-3$ and residue $2$. The lift $r=37\bmod49$ satisfies $r^2=46=-3\bmod49$, and $2r$ is again a unit. The same formula gives $(1,0)$ in the evaluations at $r,-r$. For $k=3$, the scalar $(1/3,3)$ reduces to $(33,3)\bmod49$. In the quotient $3f(\delta x)=3\cdot5 f(x)=f(x)$, while $33^6=8\bmod49$ gives the identity on $Q$. The multiplier $3$ itself acts nontrivially on $f$.

**Level and stabilizer.** Write $H$ for the finite adelic unitary group, $\Gamma$ for the rational unitary group embedded in it, $U$ for the projected level subgroup, and $[y]$ for the double coset of $y$. The class space is the double quotient by $\Gamma$ on the left and $U$ on the right. The class chart gives representatives $y_c$ indexed bijectively by $c$. Its map $\mathrm{stabI}_c$ identifies the abstract stabilizer with the rational matrices in $y_c U y_c^{-1}$. At a selected place over $T$, the level condition consists of preserving the base and dual lattices, being unitary, and fixing the linear map $f_v$ from the localized dual lattice to its quotient $Q_v$ of order $T$. In particular $f_v$ is nonzero and $TQ_v=0$. At the two auxiliary type primes $g_0,g_1$, the level is described in local frames with split projections. In degree zero the rank fits in the first block, so the entire matrix reduces to an upper unitriangular matrix.

**Lemma 1 (extension from a class chart) [Lean, read].** Under the class and value chart hypotheses of $F$, the rational stabilizers vanish, and each family of allowed value blocks extends uniquely to a covariant adelic form.

*Proof.* In a type-prime frame, a matrix stabilizing the base lattice maps each integral basis vector to another integral vector. Apply the same argument to the inverse. This gives an invertible matrix over the valuation ring. The first-block conditions of $\mathrm{glev0}$ give the unitriangular reduction just described. These are the integrality and Iwahori steps of the level-zero stabilizer producer.

An integral invertible local matrix with unitriangular reduction in residue characteristic $p$ has no nonidentity torsion of order prime to $p$. Indeed its reduction lies in a finite $p$-group, so an element of order dividing an integer coprime to $p$ reduces to the identity. If $M=I+B$ and the least entry valuation of $B$ is $s>0$, the term $nB$ in $(I+B)^n-I$ has least entry valuation $s$ for $p\nmid n$, while all higher terms have valuations at least $2s$. Thus $(I+B)^n=I$ implies $B=0$. Conjugating back and using the injective composite on rational matrices transfers this criterion to rational elements.

The finiteness input is $\mathrm{finite\_stabAt\_of\_local}$ [Lean], for the totally definite nondegenerate Hermitian form and the finite spanning lattice in $F$ with its local stabilizers. For a rational element $\gamma$ in $y_c U y_c^{-1}$, all its powers are in that finite stabilizer, so $\gamma^N=1$ for some $N>0$. Write $N=g_0^a m$ with $g_0\nmid m$. Apply the local criterion at $g_0$ to $\gamma^{g_0^a}$ to obtain $\gamma^{g_0^a}=1$, and at $g_1$ to $\gamma$ to obtain $\gamma=1$. By the range and injectivity of $\mathrm{stabI}_c$, this also proves the abstract condition $\mathrm{admS}$.

Every $x\in H$ can now be written uniquely as $x=\gamma y_c\kappa$ with $\gamma\in\Gamma$ and $\kappa\in U$. Existence is surjectivity of the class chart. For uniqueness two expressions first give the same $c$, and then $\gamma_2^{-1}\gamma_1=y_c\kappa_2\kappa_1^{-1}y_c^{-1}$ is in the trivial intersection. Cancellation gives equality of the two level factors as well. Write $z$ for an archimedean frame and $\chi$ for the level character. For prescribed allowed blocks $b_c$, put $\mathcal F(\gamma y_c\kappa,z)=\chi(\kappa)b_c(\gamma^{-1}z)$.
The value space is stable under rational frame translation, the input to this step from the polynomial value chart. The formula is covariant: replacing $x$ by $\eta x\lambda$ and $z$ by $\eta z$ replaces $\gamma$ by $\eta\gamma$ and $\kappa$ by $\kappa\lambda$, so the value is multiplied by $\chi(\lambda)$. At $y_c$ the two factors are identities and the value is $b_c$. Conversely this same covariance forces the displayed formula at every point. If one replaces the chart representative by $y'_c=\gamma_0 y_c\kappa_0$, the new datum is $b'_c(z)=\chi(\kappa_0)b_c(\gamma_0^{-1}z)$. Substituting the factors $\gamma\gamma_0^{-1}$ and $\kappa_0^{-1}\kappa$ in the formula gives the original form. The extension and restriction are linear inverses, including with the change of frame labels prescribed by the chart. This is the block evaluation used in §6.4.8. $\square$

**Lemma 2 (split diamond comparison) [Lean, read].** Suppose the $\mathrm{AtTTied}$ prime record, the level and value charts of $F$, and the type-prime conditions above are supplied. For every tuple of residue units $a=(a_v)_v$, the chart dilation is induced by an adelic diamond $\delta$. Right translation by $\delta$ descends to classes. A class fixed by this translation forces every $a_v=1$.

*Proof.* Fix a selected place $v$. Put $\alpha=\pi-\bar\pi$, so $\bar\alpha=-\alpha$ and $A=\alpha^2$ belongs to the real field and is integral. Reduction at the selected prime sends $\pi$ to zero and $\bar\pi$ to a unit. Restriction of reduction to the real integers has kernel $v$ and image the entire prime field: the additive image contains $1$ in a group of prime order. Lift the nonzero residue of $\alpha$ to a real integer $b$. Then $b^2\equiv A\bmod v$ and $2b$ is a unit since $T$ is odd. The complete valuation ring lifts the simple root $b$ of $X^2-A$ to a unit $r$ with $r^2=A$. Consequently $e=(1+\alpha/r)/2$ is in the integral local tensor algebra, $e^2=e$, and $\bar e=1-e$. The simple-root version of Hensel's lemma applies to the actual real completed ring. [Stacks Project, §59.32](https://stacks.math.columbia.edu/tag/03QD)

On the additive group of $Q_v$ an idempotent has either zero image or full image, since the group has prime order. In the latter case it is the identity by idempotence. Exchange $e$ with $1-e$ in the zero case. Lift $a_v$ to an integer $k_v$ prime to $T$, so $k_v$ and its inverse are integral at $v$. The scalar $\mu_v=k_v^{-1}e+k_v(1-e)$ has inverse $\bar\mu_v$, by $e(1-e)=0$. Its scalar matrix is unitary and preserves both lattices because it and its inverse are integral. On $Q_v$ it acts by $k_v^{-1}$, so $k_v f_v(\mu_v x)=f_v(x)$. Extend the scalar matrix by the identity at all other places. The adelic extension is unitary by the local identities and has the stipulated support. The product of these extensions over the distinct selected places gives $\delta$ with local equations $f_v(\delta x)=a_v^{-1}f_v(x)$. The chart's dilation comparison identifies $[y_c\delta]$ with the chart dilation of $c$. This argument also works with any diamond witnesses satisfying the same local equations and support. Composition multiplies the residue multipliers, with reversal of the order for successive right translations written as left actions on classes. The residue group is abelian.

Conjugating an element $\kappa\in U$ by $\delta$ preserves the lattice conditions. At a selected place one has $f_v\delta^{-1}=a_v f_v$, so $f_v(\delta^{-1}\kappa\delta x)=a_v f_v(\kappa\delta x)=f_v(x)$. The other places see the identity. Applying the same functional calculation to $\delta^{-1}$ with multiplier $a_v^{-1}$ gives the converse inclusion. In the scalar construction, centrality at each place also gives this conclusion. In particular if $y'=\eta y\kappa$, then $y'\delta=\eta(y\delta)(\delta^{-1}\kappa\delta)$. Hence the action is independent of the representative of each double coset. Two witnesses for the same multipliers differ by a level element: their quotient preserves the two lattices and the functional at every selected place, and is the identity elsewhere. More generally, for a diamond, membership in $U$ is equivalent to $a_v=1$ at all selected places. The forward direction evaluates $a_v f_v(\delta x)=f_v(x)$ at an $x$ with $f_v(x)\ne0$ using that $U$ fixes $f_v$. The reverse direction follows from the local characterization of $U$.

Assume now $[y_c\delta]=[y_c]$. Write the quotient equality as $y_c=\gamma y_c\delta\kappa$ for $\gamma\in\Gamma$ and $\kappa\in U$. Put $z=\delta\kappa=y_c^{-1}\gamma^{-1}y_c$. Fermat's theorem gives $a_v^{T-1}=1$ for all $v$, so $\delta^{T-1}\in U$. For every $j\ge0$, $z^j=\delta^j\kappa_j$ with $\kappa_j\in U$: start at $\kappa_0=1$ and take $\kappa_{j+1}=(\delta^{-1}\kappa_j\delta)\kappa$. Thus $z^{T-1}\in U$ and $\gamma^{T-1}=1$ by Lemma 1.

The prime-record congruence makes $T$ distinct from each type prime $g_i$. Indeed, $\pi\equiv1$ modulo an integer divisible by $g_i$, so $\pi\bar\pi\equiv1$ modulo $g_i$ in the integer ring. If $T=g_i$, the norm equality would give $1\equiv0$. Bézout then excludes any selected place over $T$ from the places over $g_i$. At either type prime the local component of $z^j$ is therefore that of $\kappa^j$ and lies in the local level. Whenever $(\gamma^{-j})^n=1$ with $n$ prime to $g_i$, the corresponding projection of $z^j$ is trivial by the local criterion of Lemma 1, and rational injectivity gives $\gamma^{-j}=1$. Apply the two-prime factorization argument to $N=T-1$ as in Lemma 1. It follows that $\gamma=1$, hence $\delta=\kappa^{-1}\in U$. The multiplier comparison gives $a_v=1$ for every $v$, as required. $\square$

**Changing the orbit representative.** Let $G=\prod_v\mathbb F_T^\times$, and use the coordinate convention of §6.4.8, $B_q(g)=\Phi(\rho(g)\varphi)(c_q)$ for an orbit $q$ and a representative $c_q$. The actual single-place transport is an invertible linear change on the allowed value block, by the $\mathrm{rhoT\_dil}$ comparison; their compositions give the same statement for a tuple. Concretely, write $\Phi(\rho(h)\varphi)(c)=L_{h,c}\Phi(\varphi)(hc)$. The block map is invertible: the transport fixes the zero condition in each direction by applying the comparison for $h^{-1}$ and using the representation law. Since arbitrary allowed blocks occur by Lemma 1, the maps for $h$ and $h^{-1}$ are inverse at the respective points. If $c'_q=hc_q$, the new coordinates satisfy $B'_q(g)=L_{h,c_q}^{-1}B_q(hg)$. Freeness makes $h$ unique. The shift permutes each one-coordinate summation fibre onto another such fibre and the fixed invertible block map carries zero to zero. Thus the joint zero-sum condition is unchanged, and applying the inverse construction in the new coordinates gives the same $\varphi$. Holding the numerical coordinates fixed while changing representatives would in general change the form. This is a change of coordinates on the finite-orbit model already proved in §6.4.8.

**Symmetric projection and comparison in both directions [Lean, read].** The producer packages $C.\mathrm{forms}(u)$ as the symmetric record. In $\mathrm{FormsTiedSym.to0}$ the class and value charts, residue record and auxiliary frames in the two lemmas are exactly its fields at the left endpoint, with the equality $0=0$ supplying the endpoint alternative. Restriction and extension in Lemma 1 then go in both directions on the projected value space. The inverse on forms uses $F$ and retains the same representative and value labels. The round trip concerns the endpoint value data with the symmetric witness held fixed.

There is also a record-level comparison in the production chain. With the supplied symmetric witness $C$, the group-compatible forms satisfy $g.\mathrm{forms}(u)=(C.\mathrm{forms}(u)).\mathrm{to0}$. In the actual true-column construction, `exists_trueVolume_stage_of_any_column_choice` passes the projected family and `C.joint0` to `exists_isLocalFamily`. On reconstruction, `isRecG_of_isLocalFamily` uses the projected family after the local group update as its internal `T'` and returns the group form equality by reflexivity. The caller composes this equality with the reversed `forms0Re_setGat` and `columnFormsAlongLaterStages_stageZero_eq` identities, then uses function extensionality to obtain the symmetric projection equality for the new stage. Each identity reduces to the same endpoint fields under the indicated record update. In the other direction, `hServTwoSidesJoint0` substitutes the Hermitian and form equalities, uses the full-column compatibility on the base level, and reads `C.joint0 u`. The assembly $\mathrm{tiedDataS\_assemble}$ keeps the equality while storing both $g$ and $C$. Under the divisor replacement $\mathrm{setDiv}$ in $\mathrm{colTTr}$, applying $\mathrm{forms0S}$ to the equality gives the transported equality of level-zero forms. Indeed projecting the transported symmetric record and transporting the old projection reduce field by field to the same record, which is the reflexivity proof $\mathrm{colsRe\_to0S}$. Composing with this equality in reverse gives the required $\mathrm{forms\_eq}$ for the new column. At the endpoint $\mathrm{ColsTiedSym.joint0}$ reads $C.\mathrm{car0}(u)$ directly. These are the precise senses in which the symmetric and level-zero descriptions can be used interchangeably.

**Where the proof is consumed.** In $\mathrm{freeT\_tied}(F)$ the pointwise call to $\mathrm{admissible\_stabilisers\_of\_compatible\_forms}(F)$ supplies Lemma 1, and $\mathrm{splitAtT\_of\_tied}(F.\mathrm{atT})$ supplies the idempotent for Lemma 2. The resulting split comparison feeds $\mathrm{free\_rank\_model\_of\_diamonds}$ and hence $\mathrm{freeT\_0}(F)$. The parallel slope call uses the same $F$, adds $\mathrm{HidaSetting}$ and the transported $\mathrm{ChiFin0}$, and additionally draws on the metric and isometry supplies of §6.4.8.

The family route also supplies its own stabilizer evidence. From the scale threshold for the real-place layer and the one from $\mathrm{stabF}$, $\mathrm{family\_conditions\_of\_layer\_two}$ takes their maximum and packages $(C.\mathrm{forms}(u),h_C(u))$ with the appropriate family stabilizer witness at $(x,i,u)$. This family witness is obtained via $\mathrm{stabiliser\_family\_of\_column\_lemma}$ with the column conclusions and level-at-type-primes supply. It is distinct from the proof of pointwise admissibility reconstructed in Lemma 1. In $\mathrm{lvlF\_of\_ties}$ the freedom and slope branches use the same symmetric $\mathrm{to0}$, and the length branch adds its own supplied comparison. The two entries $(h_E(x,e_2,i)).1$ and $(h_E(x,e_2,i)).2$ reach $\mathrm{division\_rank\_slopes\_of\_lines}$ through $\mathrm{lemma\_five\_one\_of\_theorem\_two}(F_m,h_{Tu},h_E)$. This last family is the $h_{26}$ argument of $\mathrm{placesF\_min'}$, evaluated there as $h_{26}(x,e_3,i)$. The proof uses the conditions derived from the projected form at that word and scale.

**Reading boundary.** The chapter uses the pinned joined archive SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The main pointwise proofs are `src/Formalism/LocalToGlobal/GlobalTheory/GL6/ValuationClassTranslateMem.lean:28–125`, `src/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/AdmissibleStabilisersOfCompatibleForms.lean:19–195`, `src/Formalism/LocalToGlobal/GroupLattices/TrivialTransfer/GenCoprime.lean:63–124`, `src/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PSplitT.lean:276–330`, `src/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/LocalDiamondOfSplitIdempotent.lean:14–198`, and `src/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/EqOneOfCoprimeTorsionTwoPrimes.lean:571–620,630–637,670–698`. The symmetric projection and divisor comparison are `src/Formalism/LocalToGlobal/GroupLattices/Joint0.lean:13–30` and `src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColsReTo0S.lean:21–30,63–90`.

The deeper [Lean] inputs include `finite_stabAt_of_local`, `complex_span_block_action_stable`, `formsTiedSym_std`'s underlying chart constructions, and the recursive comparisons `Test.comparison_statements` and `groupCompatibilityOfRecursion`. On the family side, the inputs include `UnusedSlot33.field_lemmas_except_seven`, `GenusMassVolumes.levels_pro_g`, the deeper proof of `flipTwoThree.stabiliser_family_of_definite`, and the metric, isometry and length inputs `metric_disjoint_support_orthogonal`, `diamond_isometry_at_infinity` and `second_branch_all_members`. The Hida ordinary identification remains [Open]. Hida's ordinary and nearly ordinary projectors arise from the invertible summand of a specified Hecke operator with topologically nilpotent complementary action. The finite diamond comparison above concerns the actions of residue units. [Hida, 1994, p. 1298](https://www.numdam.org/articles/10.5802/aif.1434/)

### 6.4.10 Local torsion and the finite rational stabilizer

A rational element fixing a level-zero class has an adelic conjugate in the level subgroup. Its local components therefore preserve lattices, and its images in the two type-prime frames reduce to upper unitriangular matrices. The lattice conditions and archimedean definiteness give finite order. The two reduction tests then force that order to be one. At a single place a stronger torsion statement is available when all entries are sufficiently close to the identity.

**Two calculations [Expository].** At the odd prime $5$, take $K=\mathbb Q_5$, $B=\begin{pmatrix}5&5\\0&0\end{pmatrix}$, and $A=1+B$. Its determinant is the unit $6$. It is the identity modulo $5$ and differs from it modulo $25$. Since $B^2=5B$, we have $A^5-1=((6^5-1)/5)B=1555B$. From $1555=5\cdot311$, the upper left entry has valuation two. Here $e=1$ and the depth one satisfies $1>1/(5-1)$. This completion occurs as a split factor in the CM model $\mathbb Q(i)/\mathbb Q$: the simple root $i=2\bmod 5$ lifts, and conjugation interchanges the two factors. In the standard Hermitian lattice the pair $(A,(A^{-1})^{\mathsf T})$ is integral and unitary. Thus the first projection in the standard frame is a legal local unitriangular model.

At equality, take $K=\mathbb Q_3(\zeta)$ with $\zeta^2+\zeta+1=0$ and set $\pi=\zeta-1$. Its equation $\pi^2+3\pi+3=0$ is Eisenstein at $3$, so $\pi$ is a uniformizer and $v(3)=2$. The scalar $\zeta=1+\pi$ has exact order $3$ and depth one, with $(3-1)\cdot1=2$. In $(1+\pi)^3-1$, both $3\pi$ and $\pi^3$ have valuation three, while $3\pi^2$ has valuation four. Multiplying $\pi^2=-3(1+\pi)$ by $\pi$ shows that the three terms sum to zero. These calculations concern local fields and frames. The global proof below supplies the finite stabilizer at the given adelic point.

**Definitions.** Let $K/\mathbb Q_p$ be finite, with ring of integers $R$, uniformizer $\pi$, and valuation $v(\pi)=1$. The residue characteristic is $p$, the absolute ramification index is $e=v(p)$, and the principal group of depth $r\ge1$ is $P_r=1+\pi^r M_n(R)$, the kernel of reduction modulo $\pi^r$. Let $I^+$ be the preimage in $\mathrm{GL}_n(R)$ of the upper unitriangular group over $R/\pi R$. Embedded in $\mathrm{GL}_n(K)$ this is the archive's iwU. The rational type prime $g$ below a finite place of the base field gives $p=g$ in that completion. The place determines $e$, which can vary among places above $g$. Congruence modulo $p^b$ corresponds to principal depth $eb$.

**Lemma 1 (local torsion).** The finite-order elements of $I^+$ have $p$-power order [Lean, read]. The principal group $P_r$ is torsion-free if $(p-1)r>e$. The depth assertion is the matrix counterpart of the classical bound for scalar principal units. [Rong Zhou, notes by Leonard Tomczak, *Local Fields*, §6.3, Proposition 6.14, pp. 28–29](https://math.berkeley.edu/~ltomczak/notes/Mich2022/LF_Notes.pdf)

*Proof.* Suppose $A\in I^+$ satisfies $A^N=1$ with $p\nmid N$. Its reduction is $1+X$ for a strictly upper triangular $X$ satisfying $X^n=0$. Choose $s$ with $p^s\ge n$. In characteristic $p$ we have $(1+X)^{p^s}=1+X^{p^s}=1$, so $C=A^{p^s}$ belongs to $P_1$. If $C=1+Y\in P_j$ for $j\ge1$, then $Y^2=0$ modulo $\pi^{j+1}$ and $C^N=1$ gives $NY=0$ there. As $N$ is a unit, $C\in P_{j+1}$. Separation of the filtration gives $C=1$. Bézout applied to $p^s$ and $N$ then gives $A=1$. If the order of $A$ is $p^a m$ with $p\nmid m$, the same argument applied to $A^{p^a}$ gives $m=1$.

In $P_r$ it now suffices to exclude elements of order $p$: a nontrivial element of $p$-power order has a power of order $p$. Write $C=1+Y\ne1$ and put $t=\min_{i,j}v(Y_{ij})\ge r$, with zero entries given valuation infinity. In $C^p-1$ the term $pY$ has least entry valuation $e+t$. For $2\le j<p$, all entries of $\binom pjY^j$ have valuations at least $e+jt>e+t$. Those of $Y^p$ have valuations at least $pt>e+t$, since $(p-1)t\ge(p-1)r>e$. At an entry of least valuation of $Y$, the term $pY$ therefore survives and $C^p\ne1$. This proves the strict depth bound. $\square$

The sufficient integer depth is $\lfloor e/(p-1)\rfloor+1$. The equality example shows why a uniform statement requires a strict inequality. A unitriangular reduction can have a nonzero strictly upper triangular part, so even at an unramified odd prime, principal depth one requires an additional membership test. For example over $\mathbb Q_3$ the matrix $\begin{pmatrix}0&-1\\1&-1\end{pmatrix}$ has order three by its quadratic equation. In the ordered integral basis $(1,-1),(1,0)$ its reduction is $\begin{pmatrix}1&-1\\0&1\end{pmatrix}$. Thus in that frame it belongs to $I^+$ and has nonidentity reduction.

**Lemma 2 (finiteness from local lattices) [Lean, read].** Let $E/F$ be the CM extension, $J$ a nondegenerate Hermitian form on $E^n$ definite at every real place, and $\Lambda\subset E^n$ a finitely generated spanning $\mathcal O_E$-lattice. Set $\mathcal A=E\otimes_F\mathbb A_{F,f}$. At each finite place $v$ let $S_v$ be the subring of $E\otimes_F F_v$ generated by the images of $\mathcal O_E$ and $\mathcal O_v$, and let $\Lambda_v$ be the $S_v$-span of $\Lambda$. Suppose the projection of a subgroup $U\le\mathrm{GL}_n(\mathcal A)$ at each $v$ preserves $\Lambda_v$. For every finite adelic unitary point $x$, the rational unitary matrices $\gamma$ with $x^{-1}\gamma x\in U$ form a finite group. In expressions in $\mathcal A$, rational matrices are embedded diagonally.

*Proof.* Write $S$ for the subring of $\mathcal A$ generated by $\mathcal O_E$ and the integral finite adeles of $F$. Let $L\subset\mathcal A^n$ consist of vectors whose projection at each $v$ lies in $\Lambda_v$. Projection commutes with multiplication, so $U$ preserves $L$. Choose positive integers $a,b$ with $a\mathcal O_E^n\subset\Lambda\subset b^{-1}\mathcal O_E^n$. For the lower bound, clear denominators in expressions of the coordinate vectors as $E$-linear combinations from $\Lambda$. For the upper bound, clear the coordinates of finitely many generators. Extension gives $aS_v^n\subset\Lambda_v\subset b^{-1}S_v^n$.

Choose an $F$-basis $b_i$ consisting of algebraic integers and write $b_i^\vee$ for its trace dual. The trace of an element of $S_v$ lies in $\mathcal O_v$ because $S_v$ is the $\mathcal O_v$-span of the image of $\mathcal O_E$ and traces of algebraic integers are integral. Therefore if $z\in\mathcal A$ projects to $S_v$ everywhere, the scalar-extended trace of $b_i z$ is an integral finite adele for each $i$. The trace expansion is $z=\sum_i b_i^\vee\otimes \operatorname{Tr}_{E/F}(b_i z)$. A single positive integer $d$ clears the denominators of all $b_i^\vee$, so $dz\in S$. Applied coordinatewise, this gives $aS^n\subset L\subset (bd)^{-1}S^n$.

Now intersect $xL$ with the diagonal $E^n$ to obtain $\Lambda_x$. Choose an integer $D>0$ clearing all entries of $x$ and $x^{-1}$ into $S$. Such a $D$ exists by expanding in the integral basis over $F$ and clearing the finitely many denominators of the finite adelic coefficients. The two bounds for $L$ give $aD\mathcal O_E^n\subset\Lambda_x$ and $bdD\Lambda_x\subset S^n\cap E^n$. Rational elements of $S$ have integral trace pairings with the $b_i$ at every finite place, hence in $\mathcal O_F$. Thus $bdD\Lambda_x$ lies in the $n$-fold direct sum of $\sum_i\mathcal O_F b_i^\vee$, a finitely generated $\mathbb Z$-module. This exhibits $\Lambda_x$ as a finitely generated spanning $\mathcal O_E$-lattice.

Each stabilizer element preserves $\Lambda_x$ because its conjugate by $x^{-1}$ and the inverse of that conjugate preserve $L$. For each complex embedding of $E$, change the sign of the embedded form if needed to make it positive definite. The images $\gamma(aD e_j)$ have prescribed norms equal to those of $aD e_j$ and are bounded at every archimedean embedding. They belong to the discrete fractional lattice just constructed, so there are finitely many possible images of each basis vector. These images determine $\gamma$. The archive counts bounded integral multiples of entries of $J\gamma$, using Hermitian Cauchy–Schwarz for the archimedean bounds. [Brian Conrad, *A lattice in the adele ring*, p. 1](https://math.stanford.edu/~conrad/154Page/handouts/adelelattice.pdf) $\square$

**Proposition (the degree-zero rational stabilizer) [Lean, read].** In Lemma 2 suppose $g_0\ne g_1$ are rational primes and for each $i$ a place $v_i$ above $g_i$, a unital ring map $\rho_i:E\otimes_F F_{v_i}\to F_{v_i}$, and a frame $h_i$ are supplied. Suppose the image of $U$ under local projection, $\rho_i$ and conjugation by $h_i^{-1}$ lies in $I^+$ for each $i$. Then the rational stabilizer of Lemma 2 is trivial.

*Proof.* The composite $E\to E\otimes_F F_{v_i}\to F_{v_i}$ is an injective field map. Projecting a stabilizer element and applying the two conjugations preserves any equation $\gamma^N=1$. If $g_i\nmid N$, Lemma 1 kills the resulting matrix. Undo the conjugations and use injectivity entrywise to recover $\gamma=1$. For an arbitrary stabilizer element, Lemma 2 gives an exponent $N>0$ by repetition of powers. Write $N=g_0^a m$ with $g_0\nmid m$. The first test applied to $\gamma^{g_0^a}$ with exponent $m$ gives $\gamma^{g_0^a}=1$. The second test applied to $\gamma$ with exponent $g_0^a$ gives $\gamma=1$. A one-place variant would require both principal membership above the bound and the finite-order input. $\square$

**Remark (actual arguments).** For the projected form $T_f$ of type `Forms0` at $(D,u)$, `adms_core` sets $S=(T_f.\mathrm{cls}(0,\ldots)).\mathrm{lev}$ and passes to `gen_triv` its lattice `S.Lb` with `Lb_fin` and `Lb_span`, and its subgroup S.U. The local preservation hypothesis is obtained from `S.U_eq` followed by S.Uloc_lev. The two primes are `D.host.g` with `g_prime` and `g_ne`, the places are chosen above them, and the projections and frames are `Tf.gl.phi` and Tf.glev0.fr. The proof of `adms_iwU` uses the lattice basis for integrality of the matrix and its inverse and the first-block rank inequality for unitriangular reduction. These are the exact frame hypotheses used by `gen_coprime`, which invokes `iwU_coprime` on the projected conjugate. In `gen_triv` the finite type comes from `finite_stabAt_of_local` at the same point $x$. In that declaration `latLoc` supplies $L$, and the nonzero scalars passed to `adelstab_core` are the lower denominator m₁ and the upper clearing factor d times m₂. See ``src/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/AdmissibleStabilisersOfCompatibleForms.lean:113–127,141–168`` and ``src/Formalism/LocalToGlobal/GroupLattices/TrivialTransfer/GenCoprime.lean:15–55,63–124``.

For a class $c$, `adms_triv` takes $x=(T_f.\mathrm{cls}(0,\ldots)).y(c)$ and rewrites membership in $xUx^{-1}$ into the hypothesis of adms_core. The range and injectivity of `stabI` transfer the identity to the original abstract stabilizer in `admissible_stabilisers_of_compatible_forms`, giving the pointwise `admS` consumed in §6.4.9. See ``src/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/AdmissibleStabilisersOfCompatibleForms.lean:172–195``. The pointwise wrappers `freeT_tied` and `slopeLine_tied` pass precisely this proof to `freeT_of_tied` and `slopeLine_of_tied`, respectively. The family calls discussed in §6.4.9 instead supply their stabilizer argument through the family hypothesis. See ``src/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeLineRamifiedFormula.lean:44–57,67–69``. The family-level `stabF` remains a supplied [Lean] input. Identification with Hida's ordinary projector remains [Open].

The source is the pinned [Alpöge archive](../sources/SOURCES.md#a2), joined SHA-256 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc. The declaration ranges are in the subsection's source map.

### 6.4.11 Level-zero stabilizers in a family

A column valuation needs one symmetric column record covering every word, together with trivial stabilizers. For a local slope calculation, one word at a time suffices. The family proof supplies the first stabilizer assertion using the levels of the actual scale family. When an individual record is updated, the columns and recursive comparison must also remain tied. That compatibility comes from carrying the chosen data and their equations through the update.

**Two calculations [Expository].** Use the same rational vector space $\mathbb Q^2$ in two stages $Z_0,Z_1$. Over each stage consider divisor lattices $2\mathbb Ze_1+\mathbb Ze_2$ and $6\mathbb Ze_1+\mathbb Ze_2$, with heights $1$ and $2$. They differ since $2e_1$ belongs only to the first. Let two words have projected columns $v_1=(1,2)$ and $v_2=(3,-1)$. Take the comparison $A(a,b)=(a+b,b)$.

1. Transport the column record at every update by retaining its projected components. Both paths around each projection square give $((1,2),(3,-1))$. On the comparison side, comparing and then transporting gives $((3,2),(2,-1))$. Transporting and then comparing gives $((1+2,2),(3-1,-1))$, the same pair. These computations apply in both stages at both divisors.
2. Suppose each word allows either sign of its column. Retain the positive choices at three corners but choose $-v_1,v_2$ at $(Z_1,6\mathbb Ze_1+\mathbb Ze_2)$. Every corner has allowed columns and an invertible comparison. Along the transported path from the first divisor at $Z_1$ the first column is $(1,2)$ and its comparison is $(3,2)$. Projecting the independently chosen record at the second divisor gives $(-1,-2)$ and comparison $(-3,-2)$. The differences $(2,4)$ and $(6,4)$ show exactly which equations fail. This models pointwise existence without compatibility.

#### The family stabilizer supply

**Definition.** Write $D_{xi}=\mathrm{Fm.D}(x,i)$, $L_{xi}=\mathrm{Fm.L}(x,i)$, and $\Gamma_{u,c}$ for the abstract level-zero stabilizer of the class $c$ at word $u$ of $D_{xi}$. The consumed assertion `flipTwoThree.admF3` is
$\exists b\ \forall x\ge b,\ x_1<x\ \Longrightarrow\ \forall i\in I_x\ \forall u\ \forall c\in C_u(0),\ \mathrm{Subsingleton}(\Gamma_{u,c})$.
The fixed-word assertion `admS` retains the quantifier over $c$. The group identity belongs to each stabilizer, so being a subsingleton gives triviality.

**Lemma (the supply used by the family consumer) [Lean, read].** From the archive's definite grade-zero Gram data, its pro-$g$ levels and definite finite-order input, `stabF` gives `admF3` with $b=3$.

**Proof.** `stabF` takes the uniform constant $C_5$ from `field_lemmas_except_seven` before introducing $x,i$. At the member and its scale, it inserts `division_rational_lattice` as the omitted seventh slot of `UnusedSlot33.ConclusionOnFamily Fm 100 C₅`. Only that slot is used here. At $x\ge3$ and $x_1<x$, the level is the actual $(\mathrm{Fm.ex}(x,h,i)).\mathrm{lev}$. Its level subgroups are pro-$g_j$ at the relevant places above each auxiliary prime $g_j$, by `levels_pro_g` and the supplied split Iwahori charts. The Gram matrix is definite by the grade-zero signature supply. Using the scale equality $L_{xi}.\mathrm{sc}.x=x$, `gBig_fam` applies `gBig_of`. In that proof, $b_{\mathrm{sc}}\ge2$, $f\le k$, $k\ge3$ and $(kb_{\mathrm{sc}})^8\le g_0$ imply $2fk+1<4k^2\le(kb_{\mathrm{sc}})^2\le(kb_{\mathrm{sc}})^8\le g_0$. This gives `GBig` with index $0$ and the strict bound $2fk<g_0-1$.

Fix $u,c$. Let $J$ be the grade-zero Hermitian matrix over $E$, $U$ the compact open unitary level and $y$ the adelic representative of $c$. The involution agrees with host conjugation by injectivity of the distinguished complex embedding, applied to their equal conjugate images. Choose a finite place $v$ above the prime $g=g_0$ by lying over. An element of the rational intersection is the diagonal image of a rational unitary $\gamma$, and also equals $y a y^{-1}$ for $a\in U$. By the definite finite-order supply, $\gamma$ has finite order $n$. Localizing the two expressions gives the diagonal image of $\gamma$ in $E\otimes_F F_v$ and the conjugate of the local image of $a$. Diagonal base change is injective, and localization is a homomorphism. Thus the local image of $a$ has exact order $n$.

That image lies in the compact pro-$g$ level. Choose an open normal subgroup inside the complement of the finite set of nonidentity powers of the local element. Its cyclic subgroup injects into the quotient, which has order a power of $g$. Consequently $n=g^m$ for some $m$. Apply `hostStab` to the rational cyclic subgroup generated by $\gamma$, whose elements all have order dividing $g^m$. In its proof, if an element has order $g^s$ for $s>0$, raising to $g^{s-1}$ gives a nonidentity matrix of order $g$. The supplied host dimension inequality would give $g-1\le4\,\mathrm{ord}\, k=2fk$, contrary to the bound above. This proves the rational intersection equality with the trivial subgroup. For the topology underlying the open normal subgroup argument, see the compact totally disconnected characterization of profinite spaces. [Stacks Project, §5.22](https://stacks.math.columbia.edu/tag/08ZW)

By `stabI_range` the rational image of each abstract stabilizer element has its diagonal image in this intersection. For two such elements their diagonal images are equal to $1$. Injectivity of diagonal base change equates the rational matrices, and `stabI_inj` equates the original elements. This proves `adm3` at $(x,i)$ and gives `admS` by evaluation at $u$. The cutoff $3$ was fixed before $x,i,u,c$. The two-prime proof of §6.4.10 is used through the pointwise wrappers described below. $\square$

#### Compatibility on the fixed base and columns

**Definition.** Fix a column choice $w$, including its base $B$ and column record. Write $D_Z=w.D(Z)$ for $Z=(W,V,S,N,G)$ over those data. For symmetric columns $C$, put $F_C(u)=(C.\mathrm{forms}(u)).\mathrm{to0}$ and $L_0=C.\mathrm{herm}.\mathrm{base}.\mathrm{lev0}$. We use the projection and the `Joint0` readback of §6.4.9. A local family for $(D_Z,L_0,F_C,g)$ carries identifications $I$, away-level characters $\psi$, and embeddings $i_K,\lambda$ indexed by word $u$, coefficient place $w'$ and prime-index witness $h_g$. There is one rational basis matrix $A$ (called `B` in the Lean comparison) with the standard basis property. For every such triple and host place $v$ over the residue prime, and every proof of that condition, the local frame of $I$ equals the first split projection of the base change of $A$. For every triple and coefficient $z$, $i_K(\mathrm{embRec}(z))=\mathrm{lamV}(\lambda)(\mathrm{embLL}(z))$. Place positivity is required for the same embeddings. Each $\psi$ satisfies `PsiTied` for $L_0,F_C$, and the Galois-at-place family has the equality $g=\mathrm{gatOf}(D_Z,L_0,I,\psi,\mathrm{sc})$. The dimension witness $h_d$ compares each $g(u,w',h_g).d$ to the dimension of the fixed level-zero space.

The recursive comparison `IsRecG` gives a source $D_0$ and witnesses $L_c,I,\psi,h_d,H_0,h_L,T,A,h_{As},h_A,i_K,\lambda,h_K,h_{\rm pos},CH$. It requires $h_L(u):H_0.\mathrm{lev0}(u)=L_c(u)$ and a dependent tuple equality
$(D,G_t,c,H,F)=(\mathrm{recC},\mathrm{gatTiesC},\mathrm{latCmpC},H_0,T)$.
The right side uses the same source and witnesses, scale $\mathrm{sc}$ and recursion parameter $1$. The comparison $\mathrm{latCmpC}$ uses $CH$ completed with `pos_C`. Here $c$ denotes the comparison data. The output of `isRecG_of_isLocalFamily` includes a further ideal test. For every $u,w',h_g$, every local component $v$, every subindex $s$ at $v$ and every $z\in\mathcal O_F$, membership of $z$ in the prime ideal read from the Hermitian witness is equivalent to positive valuation at $w'$ of $\tau_{\rm LL}$ applied to the image of $z$ in $E$, with embedding index $G_t.\mathrm{gat\_pos}(u,w',h_g,v,s)$.

**Theorem (conditional family compatibility) [Lean, read].** Given the archive's standard-column, local comparison, volume and omega supplies for a fixed column choice, the construction chooses one updated Galois stage before quantifying over all admissible $(W,V,S,N)$, with a tied recursive column package at each such later stage. Given a tied package, any typed divisor update transports its recursive comparison and its Hermitian and whole-word form equalities. Projection commutes with this update. For a scale family with `RealPlaceSecondLayerConditions`, the stabilizer lemma and these column inputs supply the three conclusions of `family_conditions_of_layer_two` at the cutoffs below.

**Proof.** Take one base $Z_0$, its standard columns $C$ and the standard column and level witnesses. From the standard Hermitian data, companion, `Joint0` and rational level-zero character supply, `exists_isLocalFamily` takes `placeId`, `awayChar`, `stdBasis`, `embK` and `embAlg` for the displayed local witnesses. The frame and $g$ equations are reflexive for these choices. The character compatibility comes from the existence proof for the selected character. Insert the resulting $g,h_d$ into the true-volume Galois stage of $Z_0$ before letting $W,V,S,N$ vary. At any target stage $Z'$ carry the same $C$ by `colsRe`. Its projection satisfies $F_{\mathrm{colsRe}(Z',C)}(u)=\mathrm{forms0Re}(Z',F_C(u))$ by reflexivity. The local family proof at its transported type uses the original proof with the same $g$ and level. Function extensionality on the projection equality rewrites its forms argument. The true-volume supply gives the volume tie and the omega supply uses the same $\delta$.

In the Galois update $D'=\mathrm{setGat}(D,g,h_d)$, the recursive construction uses $H_0$ with level $L_0$ and $T(u)=\mathrm{forms0Set}(D,g,h_d,F_C(u))$. The comparison theorem supplies $CH$, the positivity tests and the group comparison. This gives a group package $G$ with $G.\mathrm{herm}.\mathrm{lev0}(u)=L_0(u)$ and $G.\mathrm{forms}(u)=T(u)$ by reflexivity, along with the ideal test. For each word, append the inverse of `forms0Re_setGat` to the latter equality, then the inverse of `columnFormsAlongLaterStages_stageZero_eq`. Function extensionality gives the equality with the full projected word family of the updated columns. Function extensionality also collects the level equalities. At the common level choose the symmetric group witness heterogeneously equal to $G.\mathrm{herm}.g$. The full Hermitian lift supplies a column equality and a heterogeneous equality to that chosen witness. Apply the level projection to the column equality and compose with the inverse of the level equality for $G$. Compose the heterogeneous equalities, substitute the identified levels, and obtain $G.\mathrm{herm}=\mathrm{Full}.\mathrm{to0}$. The same equalities let the ideal test be read on the full witness. Substituting the recursive tuple equality also gives both numerical equations in `gatNum_of_isRecG`. The existential packages at the later stages use transported seed data, with the initial choice of $g$ outside the later-stage quantifier.

For a divisor update $(N_{\rm new},h_{\rm new})$, let $C'$ be the updated columns. Expanding `colsRe` applies `formsRe` at each word. Projection reads `atT`, the grade-zero class and value data, and the grade-zero level data. On the other path `forms0S` copies exactly these entries, with `atTTS` on the level-prime component. The remaining fields reduce to the same terms. Hence $F_{C'}(u)=\mathrm{forms0S}(F_C(u))$ by `colsRe_to0S`. If $e_F$ is the old equality $G.\mathrm{forms}=F_C$, apply the wordwise operation $\mathrm{forms0S}$ to $e_F$. This equates the forms of the transported group with $u\mapsto\mathrm{forms0S}(F_C(u))$. Compose with function extensionality on the inverse component equality. The result equates the transported group's forms with $F_{C'}$ for every word. This proves the divisor projection square for the tied package. On the Hermitian side compose `fullS_cols` with `hermRe` applied to the old column equality, and compose `herm0S` applied to the old group-to-projection equality with the inverse of $(\mathrm{fullS}(X)).\mathrm{to0}=\mathrm{herm0S}(X.\mathrm{to0})$. These are the full-column, Hermitian and form equalities in `colTTr`.

For the recursive comparison square, substitute the old dependent tuple equality. Update its source by `setDiv` and carry $H_0,T$ by `herm0S` and `forms0S`. The level and local inputs $L_c,I,\psi,h_d,A,i_K,\lambda$ are reused in their updated types. Their level, basis, frame, embedding and positivity proofs are retained. The primitive comparison hypothesis keeps existence, evaluation injectivity, point existence, point universality, character and lattice membership. The completed comparison copies existence, uniqueness, positivity, character, linearity and lattice membership. With these same witnesses, `latCmpC_setDiv` identifies comparison followed by `cmpTr` with comparison of the transported inputs by reflexivity. Replacing the comparison component gives `sigma_setDiv`, the equality of the dependent tuples. Compose it with reflexivity for the rest of the updated recursive record. This constructs the new `IsRecG` equality, so `columnLocalDataTransportDivision` attaches the updated recursive proof to `colTTr` and keeps the omega witness. In the surrounding `witMv_of_positionMv` the kernel equality is transported by applying the tuple operation to the old equality, and the error equality by rewriting with the old error equality and then reflexivity.

In these updates the fixed base and columns identify the class and stabilizer types and their indexing words. In particular, the divisor update changes the lattice and height in the divisor record and recalculates its height bound. The class type and its stabilizer come from the separate word membership record. For any two members of the updated stabilizer, the old subsingleton proof applies in that same type. The recursive equations use the actual fixed levels and comparisons in addition to the common host. Equality of fields alone supplies no identification of those data. For a second divisor update apply the same square with the first updated package as input.

Finally take the scale family. The hypothesis has order $\exists a\ \forall x\ge a\ \forall i\in I_x$, real compatibility and $\exists C_{xi}\ \forall u,\ \mathrm{ChiFin0}(C_{xi}.\mathrm{forms}(u))$. A supplied tied-record selection $s$ with threshold $s_0$ and character threshold $a_\chi$ yields this hypothesis at $a=\max(\max(a_\chi,s_0),x_1+1)$, by reading real data and columns from the same selected record before applying the character proof at each word. The volume family follows at $a$ by `volTie_of_realTied` with the strict scale guard. For `tCVTies` take $\max(\max(a,b),x_1+1)$. This ensures $x_1<x$ and both cutoff inequalities, so pair the inhabitation by $C_{xi}$ with `adm3`. For `FamU ConcreteFormsLevelZero` take $\max(a,b)$ and retain the strict guard. Under the requested setting at $u$, return the chart type and class map, $C_{xi}.\mathrm{forms}(u)$ and its character witness, and `admS` by evaluating `adm3` at $u$. This construction uses no operation on the setting proof. The threshold is uniform over $x,i$, while a column witness is taken at $(x,i)$ and serves every word there. The common base and host in the transport are those of the chosen column record. $\square$

#### The actual level-prime input in `adm26`

**[Lean, read]** `LvlWire.lvlF_of_ties` takes the third conjunct of `family_conditions_of_layer_two`. `level_lines_of_form_tie` uses `slope_free_branch_family` with `freeTT_holds`, `slopeLineT_holds` and `LemB.second_branch_all_members`. The first two wrappers discard the supplied stabilizer conjunct. They project the symmetric witness and call the pointwise free action and slope results, with the character projection on the slope side. The first two branch outputs give the transposed slope conditions. The third is combined with integral base-point data and the ramified Hecke level-zero result for the no-kernel length bound. With the eventual setting from `TuSize`, `lvlF_of` evaluates both implications at every word to produce $h_E:\mathrm{J.LvlF}$.

In `lemma_five_one_of_theorem_two` the cutoff is the maximum of the numerical-weight, `TuSize`, $h_E$ and eventual $4\le x^{2/5}$ thresholds and the cutoffs $4$ and $x_1+1$. The equality of scales allows the chain-length estimate to give $4\le m$. The first two proof arguments to `division_rank_slopes_of_lines` after $D,L,9$ are $(h_E(x,e_2,i)).1$ and $(h_E(x,e_2,i)).2$, the all-word rank-line and length inputs. The remaining arguments supply the member's $\nu$ definition, `lat.atT`, local span, lengths at the level prime, fifth-level weights, the all-word setting and $0\le9$. The result gives the ramified rank identity, the mean-slope identity and maximum-slope bound, localized inclusion in $M_{\rm ram}$, and the normalized sum of lengths at places of residue characteristic $T_u$. It supplies `LocalQuadraticParts.LevelTFamily` with constant $4\cdot9$. In the division remainder bound, the caller passes the actual $h_E$ from the real place tie to `hh_of_lvl`. Its slope branch passes the level-prime family to `Places.placesF_min'`, which unpacks $(C_{26},x_{26},h_{26})$, obtains $e_3:x_{26}\le x$ and actually passes $h_{26}(x,e_3,i)$ to `places_at_of` between the rank and mean-slope proofs.

**Scope.** The host lattice, metric, pro-$g$ charts, standard-column existence and arithmetic comparison theorem supply the inputs used here. The pointwise finite stabilizers, two-prime torsion elimination, split diamond and projection round trip are as in §§6.4.8–6.4.10. The finite diamond kernel's identification with a Hida ordinary part remains [Open]. Hida's projector uses invertibility on one summand and topological nilpotence on the other, with the nearly ordinary and ordinary operators distinguished on the same page. [Hida 1994, p. 1298](https://www.numdam.org/item/AIF_1994__44_5_1289_0.pdf)

**Archive references.** See `src/Formalism/SharpRestriction/GlobalSchurBounds/LinkTied.lean:24–29,51–67`, `JointsL.lean:1098–1113,1144–1146,1169–1172` and `JointsF.lean:125–132` in the same directory, and `src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConcreteSplitPrimeAutomorphicDataDivisionLattice.lean:17–79` and `ColsReTo0S.lean:21–90` in its directory. Archive SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. [Alpöge's archive index](https://alpo.ge/)

### 6.4.12 Rational finite order on a fixed host

A level condition at one auxiliary prime can force a finite-order element to have prime-power order. For this to give a family stabilizer statement, we need to know that the rational matrix itself has finite order and that the prime in any nontrivial prime-power order is bounded by data available before choosing a word or a class. The finite adèles give the first assertion together with definiteness at infinity. The degree of a cyclotomic field gives the second.

**Example (dimension two) [Expository].** Put $A=\left(\begin{smallmatrix}0&-1\\1&-1\end{smallmatrix}\right)$ over $\mathbb Q$. Its square is $\left(\begin{smallmatrix}-1&1\\-1&0\end{smallmatrix}\right)$ and $A^2+A+I=0$, so multiplying by $A-I$ gives $A^3=I$. Since $A\ne I$, its order is $3$. Expanding $\det(TI-A)=T(T+1)+1$ gives $T^2+T+1$. The roots are the two primitive cube roots, giving $3-1=2$, the full available dimension. The matrix also preserves the rational positive form $Q(a,b)=a^2-ab+b^2$: substituting $(-b,a-b)$ gives $b^2+b(a-b)+(a-b)^2=a^2-ab+b^2$. In matrix language this is the Gram matrix with diagonal entries $2$ and off-diagonal entries $-1$, since it represents $2Q$. The matrix and its inverse are integral at every finite prime.

**Example (growing dimension) [Expository].** For each prime $p$, take $W_p=\{(x_0,\ldots,x_{p-1})\in\mathbb Q^p:\sum_j x_j=0\}$ and the cycle $P e_j=e_{j+1\bmod p}$. The basis $v_j=e_j-e_{p-1}$ for $0\le j<p-1$ shows that $\dim W_p=p-1$. For $0\le j<p-2$, $Pv_j=v_{j+1}-v_0$, and $Pv_{p-2}=-v_0$. These formulas preserve the integral span and $P^p=I$. For $p>2$ the first formula moves $v_0$. For $p=2$ the last formula sends it to $-v_0$. Thus the restriction has order $p$. Its characteristic polynomial is computed by splitting off the constant line, on which $P$ is the identity. On $\mathbb Q^p$ the vector $e_0$ is cyclic with basis $e_0,Pe_0,\ldots,P^{p-1}e_0$, so the minimal and characteristic polynomials both equal $T^p-1$. On $W_p$ the quotient is $1+T+\cdots+T^{p-1}$. The sum of squares restricts to a positive preserved form and the integral lattice is preserved in both directions. Even over the single field $\mathbb Q$, letting the rank vary permits arbitrarily large prime orders.

**Definition.** Fix a totally real field $F$, a number field $E/F$, a rank $k$ and the archive's Hermitian and definite data $(\sigma,J)$. Here $\sigma$ is an $F$-algebra endomorphism of $E$, and definiteness in `PI.IsDef` gives one strict sign on nonzero rational vectors at each real embedding of $F$. Write $A_f$ for the finite adèles of $F$. A rational stabilizing matrix is a $\gamma\in\operatorname{GL}_k(E)$ satisfying $\sigma(\gamma)^{\mathsf T}J\gamma=J$ whose diagonal image in $\operatorname{GL}_k(E\otimes_F A_f)$ lies in $yUy^{-1}$ for the compact unitary level $U$ and a unitary class representative $y$. Put $d=[E:\mathbb Q]k$. This is the rational dimension of the underlying $E$-space.

**Lemma (the definite adelic supply) [Lean, read].** Each such $\gamma$ has finite order.

**Proof.** The case $k=0$ is the trivial group. For $k>0$ the definiteness input to `PI.finOrdAd_of` gives, for every embedding $\phi:E\hookrightarrow\mathbb C$, $\phi\sigma=\overline{\phi}$ and positive definiteness of one of $\pm\phi(J)$. The host's production of the definite Gram data is the input used in §6.4.11.

To obtain these complex assertions, restrict $\phi$ to the real embedding of $F$. For $s\ne0$, take the ratio of the form on $se_i$ to its value on $e_i$. Both values have the same strict sign, so $\phi(\sigma s)\phi(s)$ is positive real. For $z=\phi(s)$ and $w=\phi(\sigma s)$, apply this test to $s+q$ for rational $q$ with $z+q\ne0$. If $z$ is nonreal, subtract the imaginary-part equations at $q=0,1$ to get $\operatorname{Im}w=-\operatorname{Im}z$, then use the equation at $0$ to get equal real parts. If $z$ is real, a single $q$ with $z+q\ne0$ gives $w$ real. If $w\ne z$, a rational $q$ between $-w$ and $-z$ would make $(w+q)(z+q)$ negative. Thus $w=\overline z$ in all cases.

It follows that $\phi(J)$ is Hermitian. Choose the sign given by definiteness on $E^k$. If $\phi(E)$ contains a nonreal $z$, the vectors with entries in $\mathbb Q+\mathbb Q z$ are dense in $\mathbb C^k$, so the signed form is nonnegative everywhere by continuity. If $\phi(E)$ is real, extend from $\mathbb Q^k$ to $\mathbb R^k$ by continuity. For a real symmetric matrix the value on $a+ib$ is the sum of its values on $a$ and $b$, giving the same nonnegativity over $\mathbb C$. The determinant of $J$ is nonzero because any nonzero vector in its kernel over $E$ would have form value zero. Its image under $\phi$ is still nonzero, so the signed semidefinite Hermitian matrix is positive definite.

Write the diagonal image of $\gamma$ as $yuy^{-1}$ with $u\in U$. For each $n\ge0$ its $n$th power is $yu^ny^{-1}$. Each entry of $yay^{-1}$ depends continuously on $a$, since it is a finite sum of fixed left and right scalar multiples of entries of $a$. The union of these $k^2$ images of $U$ is compact in $E\otimes_F A_f$ and contains the scalar base changes of all entries of every $\gamma^n$.

The compact denominator argument works first over $F$. The subgroup $\prod_v\mathcal O_v$ is open in the restricted product $A_f$. Each finite adèle has only finitely many nonintegral coordinates. At each such place a positive power of the underlying rational prime clears its denominator, so a positive integer clears all finitely many. The inverse images of the integral subgroup under these integer multiplications give an open cover of the compact set. Take a finite subcover and multiply its integers; the product still clears every denominator because integer multiplication preserves local integrality. For an element of $F$, integrality at every finite place is membership in $\mathcal O_F$. For the tensor product, choose an $F$-basis $(b_i)$ of $E$. The coordinate projections extended to $A_f$ are continuous in the module topology. Apply the preceding bound to each compact coordinate image and take the product $N_0$ of the bounds. Choose $D_0>0$ with $D_0 b_i\in\mathcal O_E$ for all $i$. For a diagonal element $z=\sum_i z_i b_i$ in the compact set, $N_0D_0z=\sum_i (N_0z_i)(D_0b_i)$ lies in $\mathcal O_E$. Thus one $N>0$ works for all the entries of all powers.

Now $\mathbb Z[\gamma]$, spanned as a $\mathbb Z$-module by the powers, lies in $N^{-1}M_k(\mathcal O_E)$, a finite free $\mathbb Z$-module. It is itself finite free. Multiplication by $\gamma$ on it has an integral matrix. Cayley–Hamilton for that operator, applied to $1$, gives a monic $P\in\mathbb Z[T]$ with $P(\gamma)=0$. Over an algebraic closure an eigenvector for $\lambda$ then gives $P(\lambda)=0$. Every eigenvalue is integral, and the coefficients of $\chi_\gamma$ are signed elementary symmetric functions of the eigenvalues counted with multiplicity. Hence they belong to $\mathcal O_E$. This is the power-bounded integrality step of the archive.

For each $\phi$, put $G=\phi(\gamma)$ and take the positive form $H=\pm\phi(J)$. The equation becomes $\overline G^{\mathsf T}HG=H$. For $Gv=\lambda v$ with $v\ne0$, this gives $|\lambda|^2 H(v,v)=H(v,v)$, so $|\lambda|=1$. Every conjugate over $\mathbb Q$ of each eigenvalue is a root of some $\phi(\chi_\gamma)$: extend the embedding of the eigenvalue field to a field containing both the eigenvalue and $E$, then restrict to $E$. Equivalently the archive uses the field formed by adjoining a root of the relevant irreducible factor over $E$. The root is an algebraic integer by transitivity of integrality for the monic polynomial with integral coefficients. Kronecker's argument now applies. If $\alpha$ is such an integer of degree $r$, each $\alpha^j$ for $j\ge1$ has degree at most $r$, and all its conjugates have modulus one. The coefficients of its monic integer minimal polynomial are bounded in absolute value by the corresponding binomial coefficients of its degree. There are finitely many such polynomials and finitely many roots in their union. Two positive powers of $\alpha$ coincide, and $\alpha\ne0$ gives a positive power equal to $1$.

Choose one embedding $\phi$ and a positive common multiple $m$ of the orders of the distinct eigenvalues of $G$ (the archive takes their product). The characteristic polynomial of $G$ divides $(T^m-1)^k$, because each of its linear factors divides $T^m-1$ and there are $k$ factors with multiplicity. Cayley–Hamilton gives $(G^m-I)^k=0$. To see the role of definiteness, write $W=G^m$. If $u=(W-I)v$ and $(W-I)u=0$, then preservation of $H$ gives $H(u,Wv)=H(Wu,Wv)=H(u,v)$, so $H(u,u)=0$ and $u=0$. Apply this implication to $(W-I)^{k-2}v$ when $k\ge2$ to lower the vanishing exponent by one, and repeat to obtain $W=I$. For $k=1$ this already follows from the exponent-one relation. Injectivity of $\phi$ on entries gives $\gamma^m=I$. $\square$

**Lemma (the prime-order dimension bound) [Lean, read].** If $g$ is prime, $M\in M_k(E)$, $M^g=I$ and $M\ne I$, then $g-1\le [E:\mathbb Q]k$.

**Proof.** Let $q$ be the monic minimal polynomial of $M$ over $E$. It divides $\chi_M$ by Cayley–Hamilton, so $\deg q\le k$. It also divides $T^g-1=(T-1)\Phi_g(T)$ by the power equation. If $q$ divided $T-1$, evaluating at $M$ would give $M=I$. There must therefore be an irreducible factor $f$ of $q$ dividing $\Phi_g$. If there were none, coprimality with $\Phi_g$ would give $q\mid T-1$. In $K=E[T]/(f)$ the residue class $\zeta$ of $T$ has order $g$, since it is a root of $\Phi_g$ and $\Phi_g(1)=g\ne0$. The power basis gives $[K:E]=\deg f\le k$. Over $\mathbb Q$, $\Phi_g$ has degree $g-1$ and is irreducible. Indeed $\Phi_g(T+1)=\sum_{j=1}^{g}\binom gj T^{j-1}$ is monic, every other coefficient is divisible by $g$, and its constant coefficient is $g$. Eisenstein and translation give irreducibility. Thus the two towers inside $K$ give
$g-1=[\mathbb Q(\zeta):\mathbb Q]\le[K:\mathbb Q]=[E:\mathbb Q]\deg f\le [E:\mathbb Q]k$.
The factor over $E$ can have smaller degree than $\Phi_g$. The factor $[E:\mathbb Q]$ accounts for this. $\square$ [Conrad, §5, Theorem 5.3](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf)

**Theorem (uniform order control and the family stabilizer) [Lean, read].** With the definite data above, every rational stabilizing element has finite order. Any prime $g$ dividing its order satisfies $g-1\le d$. In particular, under the archive's actual level hypotheses, a pro-$g$ component above a prime with $g-1>d$ gives a trivial rational intersection and a trivial abstract level-zero stabilizer. The family construction supplies the numerical threshold $3$ with the guard $x_1<x$.

**Proof.** If $n$ is the order and $g\mid n$, then $M=\gamma^{n/g}$ has order exactly $g$. Indeed $M^g=I$, and $M=I$ would contradict the minimality of $n$. The preceding lemma supplies the bound. For the archive host $d=4\,\mathrm{ord}\,k=2fk$. The actual intersection argument applies this reasoning to the cyclic subgroup through `hostStab`.

To apply the bound the exact order must survive passage to the local level. Localize the identity between the diagonal image of $\gamma$ and $yuy^{-1}$ at $v\mid g$. The composite on rational entries is $E\to E\otimes_F F_v$, which is injective by extension of scalars over a field. Entrywise base change on invertible matrices is therefore injective and preserves exact order: equality of a power to the identity after base change implies the same equality before base change. Localization commutes with conjugation, which also preserves exact order. Consequently the image of $u$ in the local pro-$g$ subgroup has exact order $n$. The finite cyclic subgroup injects into a finite $g$-group quotient by the open normal subgroup argument of §6.4.11. Thus $n=g^s$. If $s>0$, $\gamma^{g^{s-1}}$ contradicts $g-1>d$, so the rational intersection is trivial.

There are now two injections in the abstract readback. The range condition for `stabI` places the adelic images of the rational matrices of any two abstract stabilizer elements in the intersection just proved trivial. The first injection, `InclInj`, equates the rational matrices from equality of their diagonal adelic images. The second, `stabI_inj`, equates the abstract stabilizer elements. The earlier local injection serves a different step, namely transferring the exact order. This argument uses injectivity only on the rational matrices at the local step.

For the actual family, `LinkTied.stabF` first selects the family constant from `field_lemmas_except_seven` and fills slot seven with `division_rational_lattice`. The supplied size inequalities of §6.4.11 give $2fk+1<4k^2\le(kb_{\rm sc})^8\le g_0$ at $x\ge3$ with $x_1<x$, so $g_0-1>d$. The cutoff $3$ precedes the member index, word and class, as required by `admF3`. Across the scale family the individual values of $d$ can vary: the size inequalities supply the same cutoff for beating the member's bound with its own prime. For later stages over the fixed base and columns of §6.4.11, it is the same host and rank, with the typed identification of the stabilizers already established there. A divisor update requires no new cutoff. The later column and level-prime consumers and their guard remain as traced in §6.4.11. $\square$

**Remark.** The archive needs the prime-order test for a pro-$g$ level. An elementary consequence for the full finite order at a fixed $d\ge1$ follows by viewing $\gamma$ on the underlying $d$-dimensional $\mathbb Q$-space. For each maximal prime power $p^a$ dividing $n$, the power $\gamma^{n/p^a}$ has order $p^a$. It is diagonalizable over $\mathbb C$ since its minimal polynomial divides the square-free polynomial $T^{p^a}-1$. The least common multiple of the eigenvalue orders is $p^a$, so at least one eigenvalue is primitive of order $p^a$. Its rational minimal polynomial $\Phi_{p^a}$ divides the characteristic polynomial of that rational operator. Its degree is $p^{a-1}(p-1)$, by the prime-power cyclotomic formula and Eisenstein after translation. Therefore $p\le d+1$ and $p^{a-1}(p-1)\le d$. The product of all prime powers satisfying the latter inequality is a finite common multiple for all possible orders. This explains the full uniform bound as a textbook consequence of the same degree argument. [Conrad, §5, Theorem 5.3](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf)

**Reading boundary.** The two-prime detorsion, pointwise finiteness, split diamond and family comparison are quoted from §§6.4.8–6.4.11. Host Gram and metric production, the construction of the split pro-$g$ charts and the arithmetic comparison remain named inputs. The ordinary-projector identification remains [Open]. The proof-body reading is specified by the archive references below.

**Archive references.** The pinned SHA-256 is `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The direct proofs are `src/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/FinOrdAd.lean:9–10`, `src/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdicFiniteOrder/Assembly.lean:10–78` and `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/Orbits.lean:24–91`. The consumption is in `src/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LemmaOneSevenOfFiniteOrder.lean:168–226`, `src/Formalism/SharpRestriction/GlobalSchurBounds/Joints.lean:707–750` and `src/Formalism/SharpRestriction/GlobalSchurBounds/LinkTied.lean:24–29,51–67`. [Alpöge's archive index](https://alpo.ge/)


### 6.4.13 Split local groups and the pro-$g$ transport

The family stabilizer proof of §6.4.11 and the finite-order argument of §6.4.12 both use one local hypothesis: at a place $v$ of the host field $F$ above an auxiliary prime $g$, the local level subgroup $U_v$ of the unitary group is a pro-$g$ group. That is, $U_v$ is compact and every open normal subgroup has index a power of $g$. This is what turns a finite-order rational element into one of $g$-power order, which the host dimension bound then kills. In the archive this hypothesis is the field `ProG` of a level record, and it is proved rather than assumed. The proof has three parts. An explicit Iwahori-type subgroup of $\mathrm{GL}_k(F_v)$ is pro-$g$. A ring isomorphism $s:E\otimes_F F_v\cong F_v\times F_v$ identifies the local unitary group with a copy of $\mathrm{GL}_k(F_v)$, and the identification transports the pro-$g$ property provided $s$ and its inverse are continuous. The continuity is itself a theorem: every ring endomorphism of a nonarchimedean local field of characteristic zero is a homeomorphism onto its image, and in fact an automorphism. This subsection reads these three proofs and the single theorem `colProG` that assembles them, and then returns the conclusion to the stabilizer consumer. The finite-order supply, the Kronecker step and the host dimension bound keep the readings of §6.4.12. The level record itself, in particular the existence of the split isomorphisms `splitG` and of the frames `frG`, remains a named input, as does the Hida ordinary identification.

**Example (a pro-$3$ subgroup of $\mathrm{GL}_2(\mathbb Q_3)$) [Expository].** Take $g=3$, $k=2$ and the completed ring $\mathbb Z_3$ with maximal ideal $3\mathbb Z_3$. Let $S$ be the group of matrices in $\mathrm{GL}_2(\mathbb Z_3)$ whose lower-left entry lies in $3\mathbb Z_3$ and whose diagonal entries lie in $1+3\mathbb Z_3$. Modulo $3$ these are exactly the upper unitriangular matrices, so $S$ is the preimage of the unipotent upper triangular group of $\mathrm{GL}_2(\mathbb F_3)$. Consider $a=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)\in S$. By induction $a^{n}=\left(\begin{smallmatrix}1&n\\0&1\end{smallmatrix}\right)$, so $a^{3^m}-1$ has its only nonzero entry equal to $3^m$. The $3^m$-th powers converge to the identity in the $3$-adic topology, and $a^{3^m}\equiv1$ modulo $3^{m}$ exactly, never modulo $3^{m+1}$. For a matrix in the full principal congruence subgroup, take $A=1+3X$ with $X=\left(\begin{smallmatrix}1&2\\2&1\end{smallmatrix}\right)$, so $A=\left(\begin{smallmatrix}4&6\\6&4\end{smallmatrix}\right)$. Exact computation gives $A^{3}\equiv\left(\begin{smallmatrix}10&18\\18&10\end{smallmatrix}\right)$ modulo $27$ and $A^{9}\equiv\left(\begin{smallmatrix}28&54\\54&28\end{smallmatrix}\right)$ modulo $81$. In both cases $A^{3^m}-1$ is divisible by exactly $3^{m+1}$, which is the congruence $A^{g^m}\equiv1\pmod{\mathfrak m^{m+1}}$ proved below for every element congruent to $1$ modulo $\mathfrak m$. For a finite quotient, reduce $S$ modulo $9$. The image consists of the matrices over $\mathbb Z/9$ with lower-left entry in $\lbrace0,3,6\rbrace$ and diagonal entries in $\lbrace1,4,7\rbrace$, with the upper-right entry free. There are $3\cdot3\cdot3\cdot9=243=3^5$ of them. Each has determinant congruent to $1$ modulo $3$, hence is invertible modulo $9$, and the set is closed under multiplication since products preserve the two congruence conditions. So the open normal subgroup $S\cap(1+9M_2(\mathbb Z_3))$ has index $3^5$ in $S$, a power of $3$. The matrix $a$ has order exactly $9$ in this quotient. The full group $1+3M_2(\mathbb Z_3)$ has $3^4=81$ classes modulo $9$, so $S$ is strictly larger than the first principal congruence subgroup and still pro-$3$. These integers were checked by exact computation.

**Example (what fails without the hypotheses) [Expository].** Keep $g=3$. The matrix $d=\mathrm{diag}(-1,1)$ is not in $S$, since its first diagonal entry is $-1\equiv2$ modulo $3$. Its $3^m$-th powers are all equal to $d$ itself, because $(-1)^{3^m}=-1$, so they do not converge to $1$. The compact group generated by $d$ and $1+3M_2(\mathbb Z_3)$ has the open normal subgroup $1+3M_2(\mathbb Z_3)$ of index $2$, which is not a power of $3$. In one dimension, $\mathbb Z_3^\times=\lbrace\pm1\rbrace\times(1+3\mathbb Z_3)$ and the open subgroup $1+3\mathbb Z_3$ has index $2$. The condition that every element has $g$-power iterates tending to $1$ is therefore not a formality. It is exactly what the diagonal congruence $a_{ii}\equiv1\pmod{\mathfrak m}$ in the definition of $S$ secures, and the sublemma below reduces it to the nilpotence of the strictly upper triangular part modulo $\mathfrak m$ together with $g\in\mathfrak m$. For the transport lemma, the continuity hypotheses are also necessary. Let $G_1$ be the group $1+3\mathbb Z_3$ with the discrete topology and $G_2$ the same group with its $3$-adic topology. The identity map $\theta:G_1\to G_2$ is a continuous isomorphism, since every map out of a discrete space is continuous, and $G_2$ is pro-$3$. Its inverse $\psi$ is not continuous. The conclusion fails for $G_1$: an infinite discrete group is not compact. The transport lemma therefore needs the inverse map to be continuous, and the archive supplies that continuity through the homeomorphism theorem for local endomorphisms.

**Definition (pro-$g$ subgroups).** Let $G$ be a topological group, $g$ a natural number and $H\le G$ a subgroup. `IsProGrp g H` asserts that $H$ is compact as a subset of $G$ and that for every subgroup $N$ of $H$ that is open in $H$ and normal in $H$ there is $m$ with $[H:N]=g^m$. The archive's `IsProG` in `CMFieldLemmas.lean` is the same condition, used in §6.4.11 for the rational intersection.

**Definition (the Iwahori-type level).** For a number field $F$, a finite place $v$ and $k\ge0$, write $\mathcal O_v$ for the completed valuation ring, $\mathfrak m$ for its maximal ideal and $K_v$ for the completion. The set `upperUni` consists of the elements of $\mathrm{GL}_k$ of a ring whose entries below the diagonal vanish and whose diagonal entries equal $1$. The subgroup `iwU F k v` of $\mathrm{GL}_k(K_v)$ is the image under the inclusion $\mathcal O_v\to K_v$ of the preimage, under reduction modulo $\mathfrak m$, of the subgroup of $\mathrm{GL}_k(\mathcal O_v/\mathfrak m)$ generated by `upperUni`. By `closure_upperUni` that generated subgroup equals `upperUni` itself, so membership is the entry condition $a_{ij}\in\mathfrak m$ for $j<i$ and $a_{ii}-1\in\mathfrak m$ used in the example. The predicate `IwProG` states that `iwU F k v` is pro-$g$ whenever $g$ is a prime number with $g\in v$.

**Definition (the split unitary identification).** Let $E/F$ be an extension of number fields, $\sigma$ an $F$-algebra endomorphism of $E$ and $J\in M_k(E)$ with $\sigma(J)^{\mathsf T}=J$ and $\det J$ a unit. For an $F$-algebra $R$, `UPts σ J R` is the unitary group of $J$ over $E\otimes_F R$, the group of $x\in\mathrm{GL}_k(E\otimes_F R)$ with $\sigma_R(x)^{\mathsf T}Jx=J$, where $\sigma_R=\sigma\otimes\mathrm{id}$. Over the split ring $R\times R$ with the coordinate swap $\mathrm{sw}$ in the role of $\sigma$ and the matrix $\mathrm{split}(J_1)_{ij}=(J_{1,ij},J_{1,ji})$, the unitary group `UJ sw (splitJ J₁)` consists of pairs $(X,Y)$ of matrices with $Y^{\mathsf T}J_1X=J_1$. Its first projection to $\mathrm{GL}_k(R)$ is a group isomorphism, with inverse $u\mapsto(u,(J_1u^{-1}J_1^{-1})^{\mathsf T})$. The topology on $E\otimes_F K_v$ is the module topology `tensTopL` for the right $K_v$-module structure.

**Definition (the local homeomorphism assertion).** `LocalEndHomeo` states that for every number field $F$, finite place $v$ and ring homomorphism $\tau:K_v\to K_v$, the map $\tau$ is continuous and there is a continuous ring homomorphism $\tau'$ with $\tau\circ\tau'=\mathrm{id}$. The version `PI.LocalEndHomeo` in the period-integral layer and the version `ProGW.LocalEndHomeo` in the $\mathrm{GL}_5$ layer have the same statement, and `local_endomorphism_continuous` passes one to the other.

**Lemma (local endomorphisms are homeomorphisms) [Lean, read].** `LocalEndHomeo` holds. More precisely, every ring homomorphism $\tau:K_v\to K_v$ preserves the valuation, is a uniform embedding, and is surjective, and its inverse is again valuation preserving and continuous.

**Proof.** The proof is `localEndHomeo_of_three`, which combines five named steps. Each is proved in the archive and read here.

The coefficient ring and the value-one test used below come from [§6.4.40](#discrete-valuation-ring-production).

Hensel roots (`henselRoot`). Let $\ell$ be a natural number with $|\ell|_v=1$ and $u\in K_v$ with $|u-1|_v<1$. Then $u$ has an $\ell$-th root in $K_v$. The proof picks a uniformizer $\varpi$ of $\mathcal O_v$, shows that $\mathcal O_v$ is adically complete for $(\varpi)$ using the geometric Cauchy criterion in the complete normed field, and applies Mathlib's Henselian property to $X^\ell-u$ with approximate root $1$: the value at $1$ is $1-u\in(\varpi)$ and the derivative $\ell$ is a unit modulo $(\varpi)$ because $|\ell|_v=1$. Note $u\in\mathcal O_v$ since $|u|_v\le\max(|u-1|_v,1)$.

Integrality (`intOfHensel`). Let $N$ be the absolute norm of $v$. It lies in the prime $v$, so $|N|_v=\exp(-m)$ for some integer $m>0$ in the archive's multiplicative notation for $\mathbb Z^{\mathrm{m}0}$-valued valuations, and every prime $\ell>N$ has $|\ell|_v=1$ because $\ell$ and $N$ are coprime and $v$ is a prime ideal. Fix a prime $\ell>N+m$ and let $|x|_v\le1$. Then $u=1+Nx^\ell$ satisfies $|u-1|_v\le\exp(-m)<1$, so $u=z^\ell$ for some $z$. Apply $\tau$, which fixes natural numbers: $\tau(z)^\ell=1+N\tau(x)^\ell$. Suppose $|\tau(x)|_v=\exp(a)$ with $a>0$. Then $|N\tau(x)^\ell|_v=\exp(\ell a-m)>1=|1|_v$, so the strict triangle inequality gives $|\tau(z)|_v^\ell=\exp(\ell a-m)$. Writing $|\tau(z)|_v=\exp(c)$ gives $\ell c=\ell a-m$, so $\ell\mid m$, contradicting $0<m<\ell$. Hence $|\tau(x)|_v\le1$.

Valuation preservation (`valOfInt`). If $|y|_v=1$ then $|\tau(y)|_v\le1$ and $|\tau(y)^{-1}|_v=|\tau(y^{-1})|_v\le1$, so $|\tau(y)|_v=1$. For $x\ne0$ with $|x|_v=\exp(a)$ and $|\tau(x)|_v=\exp(b)$, the element $y=x^mN^{a}$ has $|y|_v=\exp(ma-ma)=1$, where a negative $a$ uses the inverse of $N$. Since $\tau(N)=N$, applying $\tau$ gives $\exp(mb-ma)=1$, so $m(b-a)=0$ and $b=a$.

Continuity (`valContinuous`). The uniformity of a valued field has the basis of entourages $\lbrace(p,q):|p-q|_v<\gamma\rbrace$. Since $|\tau(p)-\tau(q)|_v=|\tau(p-q)|_v=|p-q|_v$, the preimage of each basic entourage is itself, so $\tau$ is a uniform embedding (`isUniformInducing_of_val`) and in particular uniformly continuous.

Surjectivity (`valSurjective`). The range of a uniform embedding of a complete space is complete, hence closed. The range contains the image of $F$: for $a\in F$, the roots in $K_v$ of the minimal polynomial of $a$ over $\mathbb Q$ form a finite set, $\tau$ maps that set into itself because $\tau$ fixes $\mathbb Q$, and an injective self-map of a finite set is surjective, so $a$ is in the range. The image of $F$ is dense in $K_v$, so the closed range is everything.

Assembly (`localEndHomeo_of`). From the first three steps $\tau$ preserves the valuation. From the last two it is a continuous bijection. Let $\tau'$ be its inverse ring homomorphism. For any $x$, $|\tau(\tau'x)|_v=|\tau'x|_v$, so $|\tau'x|_v=|x|_v$, and the continuity step applies to $\tau'$. $\square$

Conrad's exposition of this result for finite extensions of $\mathbb Q_p$ runs the same way. His Step 1 uses Hensel's lemma to make elements of $1+\mathfrak m$ into $n$-th powers for infinitely many $n$, Step 5 derives the isometry, and continuity follows. Surjectivity there comes from $\mathbb Q_p$-linearity and finite dimension, whereas the archive uses the dense image of $F$ and the closed range. The archive also avoids Teichmüller representatives by choosing one large prime $\ell$ relative to the explicit integer $N$. [Conrad, Theorem 6.1 and Corollary 6.3, pp. 5–6](https://kconrad.math.uconn.edu/blurbs/gradnumthy/autRandQp.pdf)

**Lemma (a compact group with $g$-power convergence is pro-$g$) [Lean, read].** Let $H$ be a compact subgroup of a topological group $G$ and $g$ a prime. Suppose that for every $x\in H$ the sequence $x^{g^m}$ tends to $1$. Then $H$ is pro-$g$. The image of such an $H$ under a continuous homomorphism into another topological group is again pro-$g$.

**Proof.** This is `isProGrp_of_pow`. Compactness is assumed. Let $N$ be an open normal subgroup of $H$. Since $H$ is compact and $N$ is open, the quotient $H/N$ is finite. For a class $xN$, the open set $N$ is a neighborhood of $1$ in $H$, so $x^{g^m}\in N$ for some $m$, and $(xN)^{g^m}=1$. Every element of the finite group $H/N$ has $g$-power order, so $H/N$ is a $g$-group and $[H:N]=|H/N|$ is a power of $g$. For the image statement (`isProGrp_map`), the image of a compact set under a continuous map is compact, and for $y=f(x)$ the sequence $y^{g^m}=f(x^{g^m})$ tends to $f(1)=1$ by continuity. $\square$

The topological background is the characterization of profinite spaces as compact, Hausdorff and totally disconnected spaces. The quotient argument above does not need that characterization; it uses only that open subgroups of compact groups have finite index. [Stacks Project, Lemma 5.22.2](https://stacks.math.columbia.edu/tag/08ZW)

**Lemma (convergence from ideal powers) [Lean, read].** Let $R$ be a compact Hausdorff Noetherian topological ring and $I$ an ideal with $\bigcap_n I^n=0$. Every neighborhood of $0$ contains some $I^n$. If $x_m-c\in I^{m+1}$ for all $m$ then $x_m\to c$.

**Proof.** This is `pow_subset_nhds` and `tendsto_of_mem_pow`. Each ideal $J$ is finitely generated, so it is the image of the compact space $R^{s}$ under the continuous map $(c_i)\mapsto\sum c_i j_i$, hence closed. Let $V$ be a neighborhood of $0$ and $W\subseteq V$ open with $0\in W$. The complement $W^{\mathsf c}$ is closed in the compact space $R$, hence compact. The closed sets $W^{\mathsf c}\cap I^n$ are directed downward, since $I^{\max(a,b)}\subseteq I^a\cap I^b$, and their intersection is $W^{\mathsf c}\cap\bigcap_nI^n=W^{\mathsf c}\cap\lbrace0\rbrace=\varnothing$ because $0\in W$. A directed family of closed subsets of a compact set with empty intersection has an empty member, so $I^n\subseteq W\subseteq V$ for some $n$. The second claim follows: given a neighborhood $U$ of $0$ pick $n$ with $I^n\subseteq U$; then for $m\ge n$ we have $x_m-c\in I^{m+1}\subseteq I^n\subseteq U$. $\square$

**Sublemma (the congruence $A^{g^m}\equiv1\pmod{I^{m+1}}$) [Lean, read].** Let $R$ be a commutative ring, $I$ an ideal, $g$ a natural number with $g\in I$, and $A\in M_k(R)$ with $A\equiv1$ entrywise modulo $I$. Then $A^{g^m}\equiv1$ modulo $I^{m+1}$ for all $m$.

**Proof.** This is `congPow`, by induction on $m$; the case $m=0$ is the hypothesis. Put $B=A^{g^m}$, so $B-1$ has entries in $I^{m+1}$. The geometric sum identity gives
$B^{g}-1=\Big(\sum_{t<g}B^t\Big)(B-1)=\Big(\sum_{t<g}(B^t-1)\Big)(B-1)+g\,(B-1).$
Each $B^t-1=(\sum_{r<t}B^r)(B-1)$ has entries in $I^{m+1}$, so the first product has entries in $I^{m+1}I^{m+1}\subseteq I^{m+2}$. The second term has entries in $gI^{m+1}\subseteq I\cdot I^{m+1}=I^{m+2}$. Since $A^{g^{m+1}}=B^g$, the induction closes. $\square$

**Sublemma (killing the unipotent part) [Lean, read].** Let $g$ be prime with $g\in I$, and let $A\in M_k(R)$ have $A_{ij}\in I$ for $j<i$ and $A_{ii}-1\in I$. If $k\le g^s$ then $A^{g^s}\equiv1$ modulo $I$.

**Proof.** This is `unip_pow`. Reduce modulo $I$ and write the image as $1+N$ with $N$ strictly upper triangular over $R/I$. By induction $(N^m)_{ij}=0$ whenever $j<i+m$, so $N^k=0$, and then $N^m=0$ for all $m\ge k$. Expand $(1+N)^{g^s}=\sum_m\binom{g^s}{m}N^m$. For $0<m<g^s$ the binomial coefficient is divisible by the prime $g$, hence zero in $R/I$. For $m=g^s\ge k$ the power $N^m$ vanishes. Only the term $m=0$ survives. $\square$

For odd $p$, the congruence sublemma is the matrix form of the classical computation $(1+pX)^p\equiv1+p^2X$ modulo $p^3$ that shows $1+pM_d(\mathbb Z_p)$ is a pro-$p$ group; Klopsch's lectures record that $G_1=1+p\,\mathrm{Mat}_d(\mathbb Z_p)$ is the kernel of reduction, is pro-$p$, and is uniform for odd $p$. The archive's $S$ is larger than $G_1$, which is why the unipotent sublemma is needed first. [Klopsch, Section 8 and Proposition 8.1, p. 32](https://www.math.uni-duesseldorf.de/~klopsch/mathematics/Manuskripte/analytic_groups.pdf)

**Theorem (the Iwahori-type level is pro-$g$) [Lean, read].** `IwProG` holds: for a prime $g\in v$, the subgroup `iwU F k v` of $\mathrm{GL}_k(K_v)$ is pro-$g$.

**Proof.** This is `iwProG`. First, $\mathcal O_v$ is compact (`compactOv`). It is a complete discrete valuation ring, closed in $K_v$, and its residue field is finite by the supplied `glint_finite_residueField`; Mathlib's characterization of compact valuation rings gives compactness. Hence $M_k(\mathcal O_v)$ is compact as a finite product. By `natCast_mem_max` the image of $g$ lies in $\mathfrak m$: otherwise $g$ would be a unit in $\mathcal O_v$, while $|g|_v<1$ because $g\in v$. By Krull's intersection theorem for local rings, $\bigcap_n\mathfrak m^n=0$.

Let $S\le\mathrm{GL}_k(\mathcal O_v)$ be the preimage of the closure of `upperUni` under reduction. Using `closure_upperUni`, $a\in S$ if and only if $a_{ij}\in\mathfrak m$ for $j<i$ and $a_{ii}-1\in\mathfrak m$. Each entry map $a\mapsto a_{ij}$ is continuous on $\mathrm{GL}_k(\mathcal O_v)$, and $\mathfrak m$ is closed, being finitely generated in the compact Hausdorff ring. So $S$ is a finite intersection of closed sets, hence closed, hence compact since $\mathrm{GL}_k(\mathcal O_v)$ embeds in the compact $M_k(\mathcal O_v)\times M_k(\mathcal O_v)$ via $A\mapsto(A,A^{-1})$, whose image is closed by the equations $AB=BA=1$.

For $a\in S$, choose $s$ with $k\le g^s$. The unipotent sublemma gives $B=a^{g^s}\equiv1$ modulo $\mathfrak m$, and the congruence sublemma gives $B^{g^m}\equiv1$ modulo $\mathfrak m^{m+1}$. The inverse satisfies $B^{-g^m}-1=-B^{-g^m}(B^{g^m}-1)$, whose entries are $\mathcal O_v$-combinations of entries of $B^{g^m}-1$, hence also lie in $\mathfrak m^{m+1}$. The convergence lemma, applied entrywise, shows that both $B^{g^m}$ and its inverse tend to $1$ in $M_k(\mathcal O_v)$. The topology on units is the embedding $u\mapsto(u,u^{-1})$, so $B^{g^m}\to1$ in $\mathrm{GL}_k(\mathcal O_v)$ (`units_tendsto_one`). Since $a^{g^{m+s}}=B^{g^m}$, the shifted sequence converges and so does $a^{g^m}$. The compact-group lemma shows that $S$ is pro-$g$. Finally `iwU F k v` is the image of $S$ under the continuous homomorphism $\mathrm{GL}_k(\mathcal O_v)\to\mathrm{GL}_k(K_v)$ induced by the inclusion, so the image statement finishes the proof. $\square$

**Lemma (continuity of the split isomorphism from the homeomorphism theorem) [Lean, read].** Assume `LocalEndHomeo`. Let $s:E\otimes_FK_v\cong K_v\times K_v$ be a ring isomorphism such that $s\circ\sigma_{K_v}=\mathrm{sw}\circ s$. Then $s$ and $s^{-1}$ are continuous for the module topology on $E\otimes_FK_v$.

**Proof.** This is `split_cont_of_homeo`. Define $\tau:K_v\to K_v$ as the first coordinate of $s(1\otimes a)$. Since $\sigma_{K_v}$ fixes $1\otimes a$, the swap hypothesis gives $s(1\otimes a)=\mathrm{sw}(s(1\otimes a))$, so both coordinates agree and $s(1\otimes a)=(\tau a,\tau a)$. The homeomorphism theorem gives $\tau$ continuous with a continuous right inverse $\tau'$. A ring homomorphism out of a module-topology algebra is continuous as soon as its restriction to the scalars is continuous, so $s$ is continuous because $a\mapsto(\tau a,\tau a)$ is. For $s^{-1}$, compute $s^{-1}(c,c)=1\otimes\tau'(c)$: indeed $s(1\otimes\tau'c)=(\tau\tau'c,\tau\tau'c)=(c,c)$. Hence $s^{-1}$ is $\tau'$-semilinear, $s^{-1}(c\cdot p)=\tau'(c)\cdot s^{-1}(p)$, and a semilinear map into a module topology with continuous scalar twist is continuous. $\square$

Without the homeomorphism theorem the archive has a second route, `split_cont`, which assumes that $s(1\otimes a)=(a,a)$. That makes $s$ a $K_v$-linear isomorphism of finite free modules, continuous in both directions for the module topology. The actual level record only carries the swap compatibility `splitG_sig`, not this $K_v$-linearity, so the main-path theorem `levels_pro_g` uses the homeomorphism route. The alternative predicate `SplitGAlg` and `levels_pro_g_of_split_algebra` package the other route and are not on the path to `stabF`.

For the actual matrix group $S$, the kernels of reduction modulo $\mathfrak m^n$ form a neighborhood basis at the identity and have trivial intersection. If the residue field has size $q=g^f$, the first quotient is upper unitriangular of order $q^{k(k-1)/2}$. Each subsequent layer has order $q^{k^2}$, since $1+\varpi^n X$ at layer $n$ is determined by $X$ modulo $\mathfrak m$. Reduction onto these finite images and compactness identify $S$ with their inverse limit.

**Lemma (transport of the pro-$g$ property) [Lean, read].** Let $\theta:G_1\to G_2$ be a continuous homomorphism of topological groups and $\psi:G_2\to G_1$ a continuous map. Let $U\le G_1$ and $P\le G_2$ satisfy $\theta(U)\subseteq P$, $\psi(P)\subseteq U$ with $\theta\psi=\mathrm{id}$ on $P$, and $\psi\theta=\mathrm{id}$ on $U$. If $P$ is pro-$g$ then $U$ is pro-$g$.

**Proof.** This is `isProGrp_transfer`. The restrictions give a group isomorphism $e:U\to P$ with inverse induced by $\psi$, and $e^{-1}$ is continuous. Compactness: $U=\psi(P)$, since $x=\psi(\theta x)$ for $x\in U$, and this is the continuous image of a compact set. Index: for $N$ open normal in $U$, the preimage $e^{-1\,*}N$ under the continuous surjective homomorphism $e^{-1}:P\to U$ is open and normal in $P$ and has the same index, which is a power of $g$. $\square$

**Theorem (transport from $\mathrm{GL}_k(K_v)$ to the local unitary group) [Lean, read].** Let $E/F$, $\sigma$, $J$ be as above with $J$ $\sigma$-Hermitian and $\det J$ a unit. Let $s:E\otimes_FK_v\cong K_v\times K_v$ be a ring isomorphism with $s\circ\sigma_{K_v}=\mathrm{sw}\circ s$, continuous in both directions. Let $h\in\mathrm{GL}_k(K_v)$, $P\le\mathrm{GL}_k(K_v)$, and $U\le$ `UPts σ J K_v` such that for all $x$ in the unitary group, $x\in U$ if and only if $h^{-1}\,\pi_1(s(x))\,h\in P$, where $\pi_1(s(x))$ is the entrywise first coordinate of $s$ applied to $x$. If $P$ is pro-$g$ then $U$ is pro-$g$.

**Proof.** This is `proGTransfer_of_cont`. Let $J_1\in M_k(K_v)$ be the first coordinate of $s(1\otimes J)$ entrywise. The Hermitian condition $J_{ij}=\sigma(J_{ji})$ and the swap compatibility give that the second coordinate of $s(1\otimes J_{ij})$ equals the first coordinate of $s(1\otimes J_{ji})$, so $s(1\otimes J)=\mathrm{split}(J_1)$. The determinant of $J_1$ is the image of $\det J$ under a ring homomorphism, hence a unit. Put $\varphi=\pi_1\circ s$, $\theta(x)=h^{-1}\varphi(x)h$, and
$\psi(a)=s^{-1}\big(\mathrm{lift}_{J_1}(hah^{-1})\big),\qquad \mathrm{lift}_{J_1}(u)=\big(u,(J_1u^{-1}J_1^{-1})^{\mathsf T}\big),$
with $s^{-1}$ applied entrywise. The lift lies in the split unitary group `UJ sw (splitJ J₁)`: with $Y=(J_1u^{-1}J_1^{-1})^{\mathsf T}$ one has $Y^{\mathsf T}J_1u=J_1u^{-1}J_1^{-1}J_1u=J_1$. Transporting along $s^{-1}$ turns the split unitary group for $\mathrm{split}(J_1)$ into the unitary group of $J$ over $E\otimes_FK_v$, because $s^{-1}\circ\mathrm{sw}=\sigma_{K_v}\circ s^{-1}$ (`transport_symm_comp`, `transport_bc_mem`) and $s^{-1}(\mathrm{split}(J_1))=1\otimes J$. So $\psi(a)$ is unitary. Its $\theta$-image is $h^{-1}\pi_1(\mathrm{lift}_{J_1}(hah^{-1}))h=h^{-1}(hah^{-1})h=a$, since the first coordinate of the lift is its argument. Conversely, for unitary $x$, both $\psi(\theta x)$ and $x$ are unitary and have the same $\varphi$-image, so their images under $s$ lie in the split unitary group with the same first coordinate. In the split unitary group the second coordinate is determined by the first: from $Y^{\mathsf T}J_1X=J_1$ one gets $Y^{\mathsf T}=J_1X^{-1}J_1^{-1}$ (`split_injective`). Hence $\psi(\theta x)=x$.

Continuity: $\theta$ is conjugation by a fixed element composed with the entrywise map $\varphi$, and $\varphi$ is continuous because $s$ is. The map $\psi$ is the composite of conjugation by $h$, the lift $u\mapsto(u,(J_1u^{-1}J_1^{-1})^{\mathsf T})$, which is continuous because inversion is continuous on units and the remaining operations are fixed matrix multiplications and transposition (`continuous_splitLift`), and the entrywise $s^{-1}$, which is continuous by hypothesis. The membership equivalence says exactly that $\theta(U)\subseteq P$ and that $\psi(p)\in U$ for $p\in P$, using $\theta(\psi p)=p$. The transport lemma applies. $\square$

**Theorem (the level record is pro-$g$) [Lean, read].** Assume `LocalEndHomeo`. Let $L$ be a level record `ColLevel` for ranks $R$, fields $E/F$, Hermitian data `sp` and two primes $g_0,g_1$. Then $L$ satisfies `ProG`: for $i\in\lbrace0,1\rbrace$ and every finite place $v$ with $g_i\in v$, the local subgroup $L.\mathrm{Uloc}(v)\le\mathrm{GL}_k(E\otimes_FK_v)$ is pro-$g_i$.

**Proof.** This is `colProG`, and the whole proof is the application of the preceding results to the fields of $L$. The record supplies, for each $i$ and $v\mid g_i$, a ring isomorphism $L.\mathrm{splitG}(i,v):E\otimes_FK_v\cong K_v\times K_v$ with the swap compatibility `splitG_sig` for the involution `sp.cm.sig`, a frame $L.\mathrm{frG}(i,v)\in\mathrm{GL}_k(K_v)$, the inclusion `Uloc_le` of the local subgroup in the unitary group of `sp.gram0`, and the chart equation `Uloc_g`: for unitary $x$, $x\in L.\mathrm{Uloc}(v)$ if and only if $\mathrm{frG}^{-1}\,\pi_1(\mathrm{splitG}(x))\,\mathrm{frG}\in$ `iwU F k v`. The Gram matrix `sp.gram0` is Hermitian by `baseGram_isHermitian`, and its determinant is a unit by the supplied `isUnit_det_gram0`. The continuity lemma gives continuity of $\mathrm{splitG}(i,v)$ and its inverse from `LocalEndHomeo`. The Iwahori theorem gives that `iwU F k v` is pro-$g_i$ since $g_i$ is prime and $g_i\in v$. The transport theorem with $P=$ `iwU F k v`, $h=\mathrm{frG}(i,v)$, $U=L.\mathrm{Uloc}(v)$ concludes. $\square$

**Corollary (the actual main-path supply) [Lean, read].** `levels_pro_g` proves `Link4p`: for every data record $D$ and level family `Lv`, `StandardLattice.Conclusion4p D Lv` holds, that is, `(Lv u).ProG` for every word $u$.

**Proof.** `local_endomorphism_continuous` restates `local_endomorphism_homeomorph` for the $\mathrm{GL}_5$-layer predicate, `levels_pro_g_of_continuity` applies `colProG` to `Lv u` with the primality `D.host.g_prime`, and `levels_pro_g` composes the two. $\square$

**Returning to the stabilizer input.** In §6.4.11 the family theorem `stabF` passes `(fun _ _ _ => GenusMassVolumes.levels_pro_g _ _)` as the pro-$g$ argument `hP` of `stabiliser_family_of_column_lemma`. Following that argument down, `stabiliser_family_of_definite` evaluates `hP x hx1 i` to `Conclusion4p (Fm.D x i) (Fm.ex x hx1 i).lev`, and `stabiliser_condition_of_level` passes `hP u : (Lv u).ProG` to `stabZero_of_level`. There, `column_lemma_of_definite_form` chooses a place $v$ above $g_i$ by lying over and feeds `(Lv u).Uloc v` together with `hP i v hv : IsProGrp (g i) ((Lv u).Uloc v)` into `division_rows_rational_lattice` as the local group $U_w$ with the hypothesis $\mathrm{IsProG}\,g\,U_w$. This is the compact pro-$g$ level in which the open normal subgroup argument of §6.4.11 forces the exact order of the localized stabilizer element to be a power of $g$, after which the host dimension bound of §6.4.12 and the two injections `InclInj` and `stabI_inj` give the trivial abstract stabilizer. The chart equation `Uloc_g` is therefore the precise point where the explicit group $S$ of the first example enters the proof: the local level is the conjugate, by the frame, of the Iwahori-type group, read back through the split isomorphism.

**Remark (which hypotheses do what).** The primality of $g$ is used twice: in the binomial divisibility $g\mid\binom{g^s}{m}$ for the unipotent sublemma and in the conclusion that a finite group all of whose elements have $g$-power order has $g$-power order. The membership $g\in v$ is used only to put $g$ into $\mathfrak m$. The compactness of $\mathcal O_v$ is where finiteness of the residue field enters, through the named input `glint_finite_residueField`. The Hermitian condition and the unit determinant of the Gram matrix are used only to show that the split form is $\mathrm{split}(J_1)$ with $J_1$ invertible, which makes the first projection of the split unitary group injective. The $K_v$-linearity of the split isomorphism is not needed; the swap compatibility and the homeomorphism theorem replace it.

**Remark (limits of the reading).** The level record is a structure. This subsection proves the pro-$g$ property of its local subgroups from its fields and from the four theorems named above, and does not prove that level records exist. The existence of `splitG`, `frG` and the groups `Uloc` with the chart equation is part of the family data `Fm.ex` of §6.4.11, which remains a named input here. The finite residue field, the unit determinant of the Gram matrix, Mathlib's Henselian property and Krull intersection theorem, and the compactness criterion for valuation rings are used as library inputs. The finite-order and host dimension bounds are quoted from §6.4.12 and not re-audited. The Hida ordinary identification remains [Open].

**Archive references.** The pinned SHA-256 is `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The consumer and the three transport proofs are in `src/Formalism/LocalToGlobal/GlobalTheory/GL5/LevelsProGOfSplitAlgebra.lean`: `isProGrp_of_pow`, `isProGrp_map` (:20–50), `pow_subset_nhds`, `tendsto_of_mem_pow` (:56–99), `congPow` (:120–143), `units_tendsto_one` (:145–151), `compactOv`, `iwProG` (:157–253), `isProGrp_transfer` (:259–290), `splitLift`, `splitLift_mem`, `splitLift_fst`, `continuous_splitLift` (:295–345), `proGTransfer_of_cont` (:349–436), `split_cont` (:438–456), `LocalEndHomeo`, `split_cont_of_homeo`, `colProG`, `levels_pro_g_of_continuity` (:466–524). The homeomorphism theorem is `src/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/LocalEnd.lean:7–8` with proof bodies in `src/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalEndomorphisms/` (`HenselRoot.lean:21–48,50–87`, `IntVal.lean:12–71,74–119`, `IsUniformInducingOfVal.lean:8–25`, `AlgebraMapMemRange.lean:12–51`, `LocalEndHomeoOf.lean:9–22`, `Assembly.lean:8–10`), with the predicates in `ValSurjective.lean:8–35`. The unipotent sublemma is `src/Formalism/LocalToGlobal/GroupLattices/TrivialTransfer/OneAddPowOfSq.lean:32–82`, with `natCast_mem_max` at `:152–175`. The definitions are in `src/Formalism/LocalRingCardinality/DataLevel.lean:17–39,94–191,193–195`, `src/Formalism/LocalToGlobal/GroupLattices/TrivialTransfer/ProGTransfer.lean:11–26` and `src/Formalism/SatakeDualWeyl/Statement.lean:13–49,73–78,88–96,118–120`. The wiring is `src/Formalism/LocalToGlobal/GlobalTheory/GL5/LocalEndomorphismContinuous.lean:6–8`, `src/Formalism/SharpRestriction/GlobalSchurBounds/LinkTied.lean:24–29`, `JointsF.lean:125–132` and `Joints.lean:707–750` in that directory. [Alpöge's archive index](https://alpo.ge/)

### 6.4.14 Definiteness of the host Gram matrix at real embeddings

**Motivation.** The rational unitary intersection in §6.4.11 uses the definiteness hypothesis of §6.4.12. The host record gives signatures for complex matrices, while the intersection lemma asks for inequalities on elements of the fixed real subfield. The bridge is the diagonal value of the Hermitian form on a rational vector, meaning a vector defined over the host field $E$. That value descends to $F$, where it can be evaluated at a real embedding.

**Worked examples [Expository].** Take $E=\mathbb Q(i)$ and $F=\mathbb Q$. For $z=(u,v)^{\mathsf T}$ write $z^\dagger$ for its conjugate transpose. Write $u=a+bi$ and $v=c+di$.

1. For $J_+=\begin{pmatrix}1&i\\-i&2\end{pmatrix}$, direct multiplication gives
   $z^\dagger J_+z=\bar u u+i\bar u v-i\bar v u+2\bar v v=|u+iv|^2+|v|^2=(a-d)^2+(b+c)^2+c^2+d^2$.
   The value is rational. Equality to zero forces $c=d=0$ and then $a=b=0$. The coordinate map $(u,v)\mapsto(u+iv,v)$ has inverse $(s,t)\mapsto(s-it,t)$, exhibiting signature $(2,0)$. At $(1+i,2-i)$ the value is $2^2+3^2+2^2+(-1)^2=18$.
2. For $J_-=\begin{pmatrix}-2&1+i\\1-i&-2\end{pmatrix}$,
   $z^\dagger J_-z=-2\bar u u+(1+i)\bar u v+(1-i)\bar v u-2\bar v v=-2|u-(1+i)v/2|^2-|v|^2$.
   The first squared modulus is $(a-(c-d)/2)^2+(b-(c+d)/2)^2$. Thus the value is rational, and it is strictly negative unless $v=0$ and $u=0$. The invertible coordinate map $(u,v)\mapsto(\sqrt{2}(u-(1+i)v/2),v)$ exhibits signature $(0,2)$. At $(1+i,2-i)$ the value is $-2((-1/2)^2+(1/2)^2)-5=-6$.
3. The mixed matrix $\mathrm{diag}(1,-1)$ gives $1$ at $(1,0)$, $-1$ at $(0,1)$ and $0$ at the nonzero vector $(1,1)$. Hermitian symmetry and invertibility alone allow all three values at a single real embedding.

The other embedding of $\mathbb Q(i)$ conjugates both the matrix and the vector, leaving the rational value fixed in each calculation.

**Definitions.** Let $E/F$ be a field extension with an involutive $F$-algebra automorphism $\sigma$. Write $\iota:F\hookrightarrow E$ for the structure map. For a finite coordinate set $I$, Hermitian symmetry means $\sigma(J_{ji})=J_{ij}$. Put $H_J(x,y)=\sum_{i,j\in I}\sigma(x_i)J_{ij}y_j$. The archive's `IsDef` requires that for each $\rho:F\hookrightarrow\mathbb R$ there be a sign $\epsilon_\rho\in\{1,-1\}$ such that every nonzero $x\in E^I$ has a witness $a\in F$ with $\iota(a)=H_J(x,x)$ and $\epsilon_\rho\rho(a)>0$. The witness is unique by injectivity of $\iota$. The sign is chosen before the vector.

For a complex matrix $M$ on $I$, `HasSignature` of type $(p,q)$ supplies a bijection $e:I\to B$, with $B$ the disjoint union of $p$ positive and $q$ negative indices, and an invertible matrix $P$ on $B$ with $P^\dagger M_e P=\mathrm{diag}(I_p,-I_q)$. Here $(M_e)_{ab}=M_{e^{-1}(a),e^{-1}(b)}$.

**Lemma (signature, strict signs and relabeling) [Lean, read].** For $z\ne0$, the real part of $z^\dagger Mz$ is strictly positive at signature $(p,0)$ and strictly negative at signature $(0,q)$. Any relabeling $M_f$ along a bijection $f:I\to I'$ has the same signature.

**Proof.** Transport $z$ to $z'=z\circ e^{-1}$ and put $y=P^{-1}z'$. The inverse transport is $z=(Py)\circ e$, so $y\ne0$. Indexing the two sums in the matrix product by $B$ gives
$z^\dagger Mz=(Py)^\dagger M_e(Py)=y^\dagger\mathrm{diag}(I_p,-I_q)y=\sum_{a\in B_+}|y_a|^2-\sum_{b\in B_-}|y_b|^2$,
where $B_+$ and $B_-$ are the positive and negative index sets. Each sum is real. A block containing a nonzero coordinate has strictly positive sum. For $(p,0)$ the negative block is empty, so the nonzero coordinate lies in the positive block. For $(0,q)$ the positive block is empty and the nonzero coordinate lies in the negative block. For relabeling, use $e\circ f^{-1}:I'\to B$ with the same $P$. Relabeling $M_f$ by this bijection gives $M_e$ entrywise, since $f^{-1}\circ f\circ e^{-1}=e^{-1}$. Equalities of the numerical parameters in `sig_reindex` simply substitute $p$ and $q$ in this witness. $\square$

**Theorem (descent of definiteness and the host supply) [Lean, read].** Let $E/F$ be algebraic and let $\sigma$ be an involutive $F$-algebra automorphism with fixed field $\iota(F)$. Assume $\tau(\sigma b)=\overline{\tau(b)}$ for every complex embedding $\tau:E\hookrightarrow\mathbb C$ and $b\in E$. Let $J$ be $\sigma$-Hermitian of size $k$. If for every $\tau$ the matrix $\tau(J)$ has signature $(k,0)$ or $(0,k)$, then $J$ satisfies `IsDef`. For every archive datum $D$ of type `D7`, the hypotheses hold for its base Gram matrix with $k=D.R.k$ and $\sigma=D.\mathrm{sp}.\mathrm{cm}.\mathrm{sig}$, giving `Gram0Def`.

**Proof.** Fix $\rho:F\hookrightarrow\mathbb R$ and compose it with the inclusion into $\mathbb C$. Order embeddings of intermediate fields into $\mathbb C$ extending this map by restriction. The union along a chain defines an embedding on the union field. A maximal embedding exists by Zorn's lemma. If its domain $L$ omits $b\in E$, transport the minimal polynomial $m_b$ of $b$ over $L$ to the image field. It is irreducible there and has a root in $\mathbb C$. Evaluating at that root induces a unital map from the field $L[T]/(m_b)$ and hence an embedding of $L(b)$. This contradicts maximality. In the quadratic host case a single adjunction suffices. Lean uses the algebraically closed lift with the $F$-algebra structure on $\mathbb C$ given by $\rho$. Denote the extension by $\tau$. [Milne, *Fields and Galois Theory*, Theorem 6.6, p. 90](https://www.jmilne.org/math/CourseNotes/FT.pdf)

For any $x\in E^k$, involutivity and Hermitian symmetry give
$\sigma(H_J(x,x))=\sum_{i,j}x_iJ_{ji}\sigma(x_j)=\sum_{i,j}\sigma(x_i)J_{ij}x_j=H_J(x,x)$.
The middle step interchanges indices and commutes factors. Thus the fixed-field hypothesis supplies $\iota(a)=H_J(x,x)$. With $z_i=\tau(x_i)$ the ring map laws and conjugation compatibility give
$z^\dagger\tau(J)z=\tau(H_J(x,x))=\tau(\iota(a))=\rho(a)$
in $\mathbb C$. If $x\ne0$, a nonzero coordinate of $x$ has nonzero image by injectivity of $\tau$.

Apply the signature hypothesis to the fixed $\tau$. In the $(k,0)$ branch the lemma gives $\rho(a)>0$ for every nonzero $x$. In the $(0,k)$ branch it gives $\rho(a)<0$ for every nonzero $x$. Taking real parts in the displayed identity gives the required inequalities in $F$ under $\rho$. For $k=0$ the only vector is zero and both universal sign branches hold vacuously. The common signature $(0,0)$ has the empty bijection and the identity on the zero space as witnesses. The general descent theorem includes this endpoint. The actual host ranks satisfy $2\le R.m$ and $R.m+3\le R.k$.

For the host specialization, take the fields of `D.host` and the star installed by `D.host.cmStar`. The record `D.sp` uses that star. Its `cm.deg2` supplies finite dimensionality and hence algebraicity. The map `cm.sig` acts by star and fixes the image of $F$ by `cm.fixed`. The same field supplies descent for every fixed element. Involutivity is `star_star` and compatibility with every $\tau$ is the conjugation clause `cm.cmUnram.2.1`.

Set $X_0=D.\mathrm{sp}.X(0)$ and $r=\mathrm{rank}(X_0)$. Evaluating `X_rank` at $0\le D.R.m$ gives `rank0`, because $R.N(0)=R.k+0(R.t+1)=k$. The map `finCongr rank0` gives the bijection $f:\mathrm{Fin}(r)\to\mathrm{Fin}(k)$. The matrix `gram0` is the frame Gram of $X_0$ relabeled by $f$. Its Hermitian proof `baseGram_isHermitian` evaluates the symmetry of $X_0$ on the two frame vectors indexed by the inverse relabeling. Mapping entries by $\tau$ commutes with relabeling since both entries at $(a,b)$ are $\tau((X_0.\mathrm{gram})_{f^{-1}(a),f^{-1}(b)})$.

For each $\tau$, `D.sp.X_sig` at grade $0$ and embedding $\tau$ gives a signature witness at the pair $X_0.\mathrm{sig}(\tau)$. `D.sp.X_def` at grade $0$ with the proof of $0\le D.R.m$, evaluated at $\tau$, gives $(r,0)$ or $(0,r)$ for that pair. Substitute the pair into the witness and use the relabeling lemma with $r=k$ in the corresponding slot. This proves the signature hypothesis for $\tau(J)$ and completes `gram0Def`. $\square$

**Remark (the sign belongs to the real place).** Any two complex extensions of the same $\rho$ give the same value $\rho(a)$. In positive dimension a nonzero vector therefore forces the same branch for both extensions. Across real places either sign may occur. On $\mathbb Q(\sqrt{2},i)/\mathbb Q(\sqrt{2})$, the rank-one Gram $[\sqrt{2}]$ gives $a=\sqrt{2}\,x\sigma(x)$. Under either real embedding the norm factor of a nonzero $x$ becomes $|\tau(x)|^2>0$, while the first factor has opposite signs at the two embeddings.

**Remark (use in the family).** At each member $D=\mathrm{Fm.D}(x,i)$, the family wrappers supply `gram0Def` at that member. The column wrapper `column_lemma_family_holds` passes it to `column_lemma_family_of_definite`, which uses the seventh lemma of `ConclusionOnFamily` and the actual level to give the pointwise intersection assertion `adm17`. The pointwise call passes the same $J$, its Hermitian proof and `IsDef` separately to `division_rows_rational_lattice`. The wrapper `stabiliser_family_of_column_lemma` supplies `Gram0Def` to `stabiliser_family_of_definite` alongside the pro-$g$ levels and the eventual `GBig` input at cutoff $3$. The latter gives `admF3` by evaluating `stabiliser_condition_of_level` at the family member. The main family call `stabF` invokes this wrapper with `levels_pro_g`. The pointwise theorem uses `adm17` via `stabZero_of_level`. The finite-order and prime-order arguments are in §6.4.12, and the local pro-$g$ transport is in §6.4.13.

**Remark (source boundaries).** The proof-body reading is pinned to A2, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. It covers the signature, descent, host Gram and wiring proofs identified in the source register. The signature geometry enters by the fields `X_sig` and `X_def` [Lean]. Standard-column existence, the host metric and the level charts retain their named supplies. The ordinary projection identification remains [Open]. [Source register](../sources/SOURCES.md#host-gram-definiteness)

### 6.4.15 Extending a real embedding to the host field: the algebraically closed lift

**Motivation.** The descent theorem of §6.4.14 begins by fixing a real embedding $\rho:F\hookrightarrow\mathbb R$ and choosing a complex embedding $\tau:E\hookrightarrow\mathbb C$ of the host field that restricts to $\rho$. In the archive this is the two-line theorem `exists_ext` (`JointsL.lean:489–492`), whose whole content is a call to Mathlib's `IsAlgClosed.lift`. §6.4.14 recorded the library implementation as unread. This subsection reads it at the pinned Mathlib commit `0df444a` and explains three things the consumer silently relies on: where the hypotheses of the lift come from in `gram0Def`, why the lifted map is injective, and why it restricts to $\rho$ on $F$. Nothing here reproves the Gram definiteness; the signature transport and the sign branches are cited from §6.4.14 and not reread.

**Worked examples [Expository].**

1. *Two conjugate choices.* Let $F=\mathbb Q(\sqrt2)$ with the real embedding $\rho(\sqrt2)=\sqrt2$, and let $E=F(i)=\mathbb Q(\sqrt2,i)$. Since $F\subset\mathbb R$, the polynomial $X^2+1$ has no root in $F$, so it is the minimal polynomial of $i$ over $F$. Transport it by $\rho$ to $\mathbb R[X]\subset\mathbb C[X]$: it is still $X^2+1$, with the two roots $\pm i$. Each root gives one extension of $\rho$,
   $\tau_{\pm}(u+vi)=\rho(u)\pm\rho(v)\,i\qquad(u,v\in F).$
   Both maps are ring homomorphisms, since $\rho$ is one and $(\pm i)^2=-1$; both restrict to $\rho$ on $F$ because $v=0$ there; and they differ, since $\tau_+(i)=i\ne-i=\tau_-(i)$. Any extension $\tau$ of $\rho$ satisfies $\tau(i)^2=\tau(i^2)=-1$, so $\tau(i)\in\{i,-i\}$ and $\tau$ is one of $\tau_\pm$. Existence holds, uniqueness fails, and the failure is exactly the set of roots of the transported minimal polynomial. For the Gram link of §6.4.14 take $J=[\sqrt2]$, $\sigma$ the complex conjugation of $E$ (so $\sigma(i)=-i$, $\sigma$ fixes $F$), and $x=u+vi$ with $u=1+2\sqrt2$, $v=-1+3\sqrt2$. Then $x\sigma(x)=u^2+v^2=(9+4\sqrt2)+(19-6\sqrt2)=28-2\sqrt2$, so the Hermitian value is
   $a=\sqrt2\,x\sigma(x)=28\sqrt2-4\in F.$
   Under $\rho$ it is $28\sqrt2-4\approx35.6>0$, and this is the real number $\overline{\tau_\pm(x)}\,\sqrt2\,\tau_\pm(x)=\sqrt2\,|\tau_\pm(x)|^2$ for either choice of sign. Under the other real embedding $\rho'(\sqrt2)=-\sqrt2$ the same $a$ becomes $-28\sqrt2-4<0$. The sign depends on $\rho$ and not on which of the two lifts of $\rho$ is used. Both $\tau_\pm$ satisfy $\tau_\pm(\sigma(y))=\overline{\tau_\pm(y)}$ for all $y\in E$; this is a property of the chosen $\sigma$ and is checked by hand on $y=i$, not supplied by the lift.

2. *Three complex embeddings, one real.* Let $F=\mathbb Q$ with $\rho$ the inclusion, and $E=\mathbb Q(\sqrt[3]2)$. The polynomial $X^3-2$ is irreducible over $\mathbb Q$ by Eisenstein's criterion at $2$, so it is the minimal polynomial of $\sqrt[3]2$ and $[E:\mathbb Q]=3$. In $\mathbb C$ it has the three roots $r_k=\omega^k\sqrt[3]2$ for $k=0,1,2$, where $\omega=(-1+\sqrt{-3})/2$. Each root gives one extension
   $\tau_k(a+b\sqrt[3]2+c\sqrt[3]4)=a+br_k+cr_k^2\qquad(a,b,c\in\mathbb Q),$
   and these are all of them, since a ring homomorphism is the identity on $\mathbb Q$ and is determined on $E$ by the image of the generator. Only $\tau_0$ has real image; $\tau_1$ and $\tau_2$ send $\sqrt[3]2$ to non-real numbers of modulus $\sqrt[3]2$. Here the real inclusion has one real extension and two nonreal extensions. For $\mathbb Q(i)/\mathbb Q$ the rational inclusion has no real extension because $X^2+1$ has no real root. The archive asks for $\tau:E\hookrightarrow\mathbb C$, never for $E\hookrightarrow\mathbb R$. The restriction identity $\tau_k|_{\mathbb Q}=\rho$ is automatic here because every ring homomorphism out of $\mathbb Q$ is the inclusion.

A pure Python script in the run directory checks the arithmetic of both examples numerically (34 assertions); it is a sanity check of the examples, not a certificate for the theorem below.

**Definitions.** Let $F$ and $E$ be fields with a ring homomorphism $\iota:F\to E$, written as an $F$-algebra structure on $E$. An element $b\in E$ is *algebraic* over $F$ if it is a root of a nonzero polynomial in $F[X]$, equivalently *integral*, that is a root of a monic polynomial; for fields the two notions agree. The extension $E/F$ is algebraic (`Algebra.IsAlgebraic F E`) if every element is. A field $K$ is *algebraically closed* (`IsAlgClosed K`, `Basic.lean:62–63`) if every polynomial over $K$ splits into linear factors; Mathlib derives from this that every polynomial of nonzero degree has a root (`exists_root`, `:78–79`) and that every polynomial mapped into $K$ splits by applying `IsAlgClosed.splits` to the mapped polynomial.

Given a second $F$-algebra $K$, a *lift* (`IntermediateField.Lifts F E K`, `Extension.lean:35–39`) is a pair $(L,\varphi)$ of an intermediate field $F\subseteq L\subseteq E$ and an $F$-algebra homomorphism $\varphi:L\to K$. Lifts are partially ordered by $(L_1,\varphi_1)\le(L_2,\varphi_2)$ if $L_1\subseteq L_2$ and $\varphi_2$ restricts to $\varphi_1$ on $L_1$ (`:45–56`). The least lift is $(F,\mathrm{algebraMap})$ (`:58–63`).

A real embedding $\rho:F\hookrightarrow\mathbb R$ makes $\mathbb C$ an $F$-algebra through the composite $F\to\mathbb R\to\mathbb C$. In Lean this is `(Complex.ofRealHom.comp ι').toAlgebra` (`JointsL.lean:491`), and the structure map of the resulting algebra is literally this composite (`RingHom.algebraMap_toAlgebra`, `Defs.lean:205–207`, proved by `rfl`).

**Theorem (extension of a real embedding to an algebraic extension) [Lean, read].** Let $E/F$ be an algebraic extension of fields and $\rho:F\hookrightarrow\mathbb R$ a ring homomorphism. There is a ring homomorphism $\tau:E\to\mathbb C$ with $\tau(\iota(a))=\rho(a)$ for every $a\in F$. Every such $\tau$ is injective. If $E=F(\beta)$ is generated by one element with minimal polynomial $m_\beta$, the extensions of $\rho$ correspond bijectively to the roots of $\rho(m_\beta)$ in $\mathbb C$, so there are exactly $\deg m_\beta$ of them when $m_\beta$ is separable.

**Proof.** We follow the pinned Mathlib proof, which is the Zorn's lemma argument of Milne's Theorem 6.6 with the single-root step made explicit, and we indicate the Lean name of each step. Regard $\mathbb C$ as an $F$-algebra through $\rho$ as in the definitions; then an $F$-algebra homomorphism $\tau:E\to\mathbb C$ is a ring homomorphism with $\tau(\iota(a))=\mathrm{algebraMap}(a)=\rho(a)$, which is the statement `AlgHom.commutes` (`Hom.lean:203`). So it suffices to produce an $F$-algebra homomorphism.

*Step 1, one root at a time (`exists_lift_of_splits'`, `Extension.lean:208–221`).* Let $(L,\varphi)$ be a lift and let $s\in E$ be integral over $L$ with minimal polynomial $m\in L[X]$. Suppose the transported polynomial $\varphi(m)\in\mathbb C[X]$ splits. It has positive degree (`minpoly.degree_pos`), so it has a root $y\in\mathbb C$; Lean picks one with `rootOfSplits` (`Splits.lean:286–292`), which is `Classical.choose` applied to the existence statement `Splits.exists_eval_eq_zero` (`:274–283`). Make $\mathbb C$ an $L$-algebra through $\varphi$. The field $L(s)$ has the power basis $1,s,\dots,s^{d-1}$ with $d=\deg m$, and `PowerBasis.lift` (`PowerBasis.lean:287–293`) defines the $L$-linear map sending $s^j\mapsto y^j$; it is multiplicative and unital because $y$ satisfies the same monic relation $m$ as $s$ (the `constr_pow` lemmas), and it sends $s$ to $y$ (`lift_gen`, `:296–298`). Mathlib packages this as the bijection `algHomAdjoinIntegralEquiv` between $L$-algebra homomorphisms $L(s)\to\mathbb C$ and roots of $m$ in $\mathbb C$ (`Adjoin/Basic.lean:600–609`, via `liftEquiv'`, `PowerBasis.lean:326–331`). The resulting $\psi:L(s)\to\mathbb C$ is $L$-linear for the structure given by $\varphi$, which means $\psi(z)=\varphi(z)$ for $z\in L$ (`AlgHom.commutes` again); reassembling $(\varphi,\psi)$ into one $F$-algebra homomorphism on $L(s)$ is `algHomEquivSigma`. Hence $(L(s),\psi)$ is a lift above $(L,\varphi)$ containing $s$. When $s$ is integral over $F$ and its minimal polynomial over $F$ splits after transport by $\mathrm{algebraMap}:F\to\mathbb C$, the minimal polynomial over $L$ divides it and also splits after transport by $\varphi$ (`exists_lift_of_splits`, `:225–228`, using `minpoly_splits_tower_top'`); this is the form used below. Over $\mathbb C$, apply `IsAlgClosed.splits` to the transported polynomial.

*Step 2, chains have upper bounds (`union`, `le_union`, `exists_upper_bound`, `Extension.lean:111–138`).* Let $c$ be a chain of lifts. The carriers form a directed family of intermediate fields, and their supremum $L'=\bigcup_{(L,\varphi)\in c}L$ is again an intermediate field because any two elements lie in a common member of the chain. Define $\varphi'$ on $L'$ by $\varphi'(z)=\varphi(z)$ for any member $(L,\varphi)$ with $z\in L$. This is well defined because for two members one restricts to the other. Lean builds $\varphi'$ with `Subalgebra.iSupLift`, whose compatibility obligation is discharged by the chain comparability `hc.total` (`:115–121`). The pair $(L',\varphi')$ is an upper bound of $c$ (`le_union`, `:124–130`). This is Milne's upper bound $(M',\varphi')$.

*Step 3, a maximal lift reaches everything (`exists_algHom_adjoin_of_splits`, `Extension.lean:297–303`).* Start from the least lift $(F,\mathrm{algebraMap})$. By Step 2 and Zorn's lemma in the form `zorn_le_nonempty_Ici₀`, there is a maximal lift $(L,\varphi)$ above it, and $\varphi$ restricts to the structure map on $F$ (`hfφ.2`). Let $s\in E$. Since $E/F$ is algebraic, $s$ is integral over $F$ (`Algebra.IsIntegral.isIntegral`, from `Algebra.IsAlgebraic`), and its minimal polynomial splits over $\mathbb C$. Step 1 gives a lift $(L_1,\psi)\ge(L,\varphi)$ with $s\in L_1$. Maximality gives $(L_1,\psi)\le(L,\varphi)$, hence $s\in L$. So $L=E$. Lean phrases this as $\mathrm{adjoin}\,F\,S\le L$ for the generating set $S$ and composes $\varphi$ with the inclusion; with $S$ the whole of $E$ (`adjoin_univ`, used by `nonempty_algHom_of_adjoin_splits`, `:316–317`, and `liftAux`, `Basic.lean:324–328`) the inclusion is the identity up to the canonical isomorphism $\top\cong E$. This is Milne's contradiction with maximality of $(M,\varphi)$ when $M\ne E$; the Lean proof reaches the same conclusion positively, as containment of every element.

*Step 4, the public name.* `IsAlgClosed.lift` (`Basic.lean:349–357`) is stated for an algebraic extension of domains $R\to S$ and an algebraically closed $R$-algebra $M$. For fields $R=F$, $S=E$ it routes through the fraction fields, which are copies of $F$ and $E$: it equips $\mathbb C$ and $\mathrm{FractionRing}\,E$ with $\mathrm{FractionRing}\,F$-algebra structures by `FractionRing.liftAlgebra` (`FractionRing.lean:752–760`), applies `liftAux` to the fraction fields, restricts scalars back to $F$ and composes with the canonical map $E\to\mathrm{FractionRing}\,E$. The algebraicity of the fraction fields is `FractionRing.isAlgebraic` (`Basic.lean:336–345`). The output is an element of $E\to_{\mathrm{alg}[F]}\mathbb C$ chosen by `Classical.choice`; nothing in the statement singles out one root, which is exactly the non-uniqueness of the examples.

*Injectivity.* Let $\tau:E\to\mathbb C$ be any ring homomorphism. Its kernel is a two-sided ideal of the field $E$. A field is a simple ring (`DivisionRing.isSimpleRing`), so the kernel is $0$ or all of $E$; the latter would force $\tau(1)=0$, contradicting $1\ne0$ in $\mathbb C$. Hence $\tau$ is injective. This is `RingHom.injective` (`SimpleRing/Basic.lean:67–70`), the lemma Mathlib also uses in `AlgEquiv.ofInjectiveField`. In `isDef_of_sig` injectivity enters once, as `hne`: a nonzero vector in $E^k$ has a nonzero coordinate, whose image under $\tau$ is nonzero.

*Restriction.* By construction $\tau$ is an $F$-algebra homomorphism for the structure induced by $\rho$, so `AlgHom.commutes` gives $\tau(\iota(a))=\mathrm{algebraMap}_{F\to\mathbb C}(a)$, and the right side unfolds by `rfl` to $(\rho(a):\mathbb C)$. This is the second component of `exists_ext` (`JointsL.lean:492`).

*Counting for a simple extension.* If $E=F(\beta)$, Step 1 applied to $(F,\mathrm{algebraMap})$ and $s=\beta$ shows that extensions of $\rho$ to $E$ are in bijection with roots of $\rho(m_\beta)$ in $\mathbb C$ (`algHomAdjoinIntegralEquiv`). The general statement that the images $\{\tau(x)\}$ of a fixed $x$ under all $F$-algebra homomorphisms $E\to\mathbb C$ are exactly the roots of its minimal polynomial is `Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly_of_splits` (`Extension.lean:364–373`). For $X^2+1$ and $X^3-2$ this gives the two and three embeddings of the examples. $\square$

**Corollary (the premises in `gram0Def`) [Lean, read].** For an archive datum $D$ of type `D7`, with $F=D.\mathrm{host}.F$ and $E=D.\mathrm{host}.E$, the hypotheses of the theorem hold and `exists_ext` applies to every real embedding of $F$.

**Proof.** The field structures and the $F$-algebra structure on $E$ are fields of the host record. Algebraicity is not a stored field; it is derived in two steps at `JointsL.lean:544–545`. First, the CM datum stores the degree, `D.sp.cm.deg2 : finrank F E = 2` (`DataSpaces.lean:18`). The lemma `Module.finite_of_finrank_pos` (`Dimension/Free.lean:272–274`) turns a positive finite rank into the finiteness instance; its proof is the contrapositive of the convention that the finrank of a module that is not finitely generated is $0$, which is why a positive rank, and not merely a rank, is needed. Second, the instance `Algebra.IsAlgebraic.of_finite` (`Algebraic/Integral.lean:108–109`) gives algebraicity from finiteness: every element of a finite-dimensional algebra is integral (`IsIntegral.of_finite`, `IntegralClosure/Algebra/Basic.lean:64–66`, via the characteristic polynomial of multiplication), and integral elements are algebraic. This instance is what `isDef_of_sig` and then `exists_ext` pick up when `gram0Def` calls them. The remaining input of the lift is `IsAlgClosed ℂ`, Mathlib's fundamental theorem of algebra (`Complex.isAlgClosed`), proved in [§6.4.15.1](#complex-polynomial-roots). $\square$

**Remark (what the lift does not provide).** The descent theorem of §6.4.14 also assumes $\tau(\sigma b)=\overline{\tau(b)}$ for every complex embedding $\tau$. This is not a consequence of the lift. It is the second clause of the CM hypothesis `IsCMUnram` (`StatementMass.lean:44–48`), a universally quantified statement over all $\tau:E\to\mathbb C$ that the host record carries as an input, and `gram0Def` passes it through as `D.sp.cm.cmUnram.2.1` (`JointsL.lean:551–552`). The quantification over all $\tau$ is what makes the clause usable with the lift's arbitrary choice. The hypothesis is genuinely about $\sigma$: on $E=\mathbb Q(\sqrt2,i)$ the involution $\sigma'$ fixing $i$ and sending $\sqrt2\mapsto-\sqrt2$ is an automorphism of order two with fixed field $\mathbb Q(i)$, and for $\tau=\tau_+$ one has $\tau_+(\sigma'(\sqrt2))=-\sqrt2\ne\sqrt2=\overline{\tau_+(\sqrt2)}$. The same lift serves both involutions; only the CM one is compatible with conjugation.

**Remark (the two extensions give one sign).** Example 1 illustrates the general fact used in §6.4.14: the Hermitian value $H_J(x,x)$ lies in $\iota(F)$, so its image under any extension of $\rho$ is $\rho(a)$ and does not depend on the extension. For a quadratic CM host the two extensions of a given $\rho$ are $\tau$ and $\overline{\tau}$, and both compute the same real number. The archive never needs to compare them; it applies the signature hypothesis `hsig` at the one $\tau$ returned by `exists_ext`.

**Remark (source boundaries).** Lean readings are pinned to A2, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, and to Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, the manifest pin of the archive. Proof bodies read: `exists_ext`; the Zorn, chain-union and single-root steps `exists_algHom_adjoin_of_splits`, `union`, `le_union`, `exists_lift_of_splits'`, `exists_lift_of_splits`, `nonempty_algHom_of_adjoin_splits`, `liftAux`; `rootOfSplits` and `Splits.exists_eval_eq_zero`; `PowerBasis.lift`, `lift_gen`, `liftEquiv'`; `algHomAdjoinIntegralEquiv`; `RingHom.injective`; `Module.finite_of_finrank_pos`; `Algebra.IsAlgebraic.of_finite` and `IsIntegral.of_finite`; and the field case of `lift`. Statements read without proof bodies: `FractionRing.liftAlgebra` and `isScalarTower_liftAlgebra`, `FractionRing.isAlgebraic`, `minpoly_splits_tower_top'`, `algHomEquivSigma`, `Subalgebra.iSupLift` and `zorn_le_nonempty_Ici₀`. The proof of `Complex.isAlgClosed` is read in [§6.4.15.1](#complex-polynomial-roots). These are source-level readings of the pinned text; they are not a kernel check, and the inference of the algebraicity instance in `gram0Def` is read from the source, not replayed. The Lean proofs are by Thomas Browning, Junyan Xu and Kenny Lau and the Mathlib community; the archive wrapper is by Alpöge with Claude. The published argument is [Milne, *Fields and Galois Theory*, Theorem 6.6, p. 90](https://www.jmilne.org/math/CourseNotes/FT.pdf) and Stacks [Tag 09GU](https://stacks.math.columbia.edu/tag/09GU); Mathlib's chain formulation cites I. M. Isaacs, *Roots of polynomials in algebraic extensions of fields*, Amer. Math. Monthly 87 (1980), 543–544. [Source register](../sources/SOURCES.md#host-gram-definiteness)

<a id="complex-polynomial-roots"></a>

#### 6.4.15.1 Complex polynomial roots and the target of the host embedding

**Motivation.** In [§6.4.15](#6415-extending-a-real-embedding-to-the-host-field-the-algebraically-closed-lift), extending a real embedding $\rho:F\hookrightarrow\mathbb R$ of the base of a host $E/F$ uses the splitting of a transported minimal polynomial at each simple adjunction. The target throughout is the same $\mathbb C$, with scalars from $F$ acting through $F\xrightarrow{\rho}\mathbb R\hookrightarrow\mathbb C$. The root theorem below supplies this splitting. [Sources](../sources/SOURCES.md#complex-polynomial-roots-source)

**Example 1 [Expository].** Take $p(X)=X^2+1$ and let $\rho$ be the inclusion $\mathbb Q\hookrightarrow\mathbb R$. Transport leaves the coefficients fixed.

1. Since $i^2=-1$, $p(i)=0$. Subtracting $X(X-i)$ from $p$ leaves $iX+1=i(X-i)$, so the quotient is $X+i$ and the remainder is zero. Its root is $-i$. The two factors account for all roots.
2. Over $\mathbb Q$, $x^2+1\ge1$ for every $x\in\mathbb Q$. A reducible quadratic over a field has a linear factor, so $p$ is irreducible. If $\beta$ is the class of $X$ in the field $E=\mathbb Q[X]/(p)$, every element has a unique form $a+b\beta$.
3. Evaluation at each root $r=i,-i$ sends $a+b\beta$ to $a+br$. The product of two such images is $(ac-bd)+(ad+bc)r$, which is the image of $(a+b\beta)(c+d\beta)$ because $\beta^2=r^2=-1$. The map is additive, unital and injective since the source is a field. Taking $b=0$ gives the prescribed restriction. Every extension sends $\beta$ to one of these two roots.

**Example 2 [Expository].** Write $s=\sqrt2>0$, take $F=\mathbb Q(s)$ and choose the real embedding $\rho(a+bs)=a-bs$ for $a,b\in\mathbb Q$. It preserves the relation $s^2=2$. In $F[X]$ take the quartic $P(X)=((X-s)^2+1)^2$ and the host $E=F(i)$. With $\beta=s+i$, we have $E=F(\beta)$.

1. The coefficients of $P$ move through $\rho$. In the variable $U=X+s$, the transported polynomial is $U^4+2U^2+1$. Evaluating at $U=i$ gives $1-2+1=0$, so $r_+=-s+i$ is a root in the original variable. The first quotient in $U$ is $U^3+iU^2+U+i$ since multiplying it by $U-i$ gives $U^4+2U^2+1$.
2. That quotient is $(U+i)(U^2+1)$, which still vanishes at $i$. Removing $U-i$ again leaves $(U+i)^2=U^2+2iU-1$. Its two successive quotients by $U+i$ are $U+i$ and $1$. Thus $r_+=-s+i$ and $r_-=-s-i$ each have multiplicity two.
3. The minimal polynomial of $\beta$ over $F$ is $m(X)=(X-s)^2+1$. The field $F$ lies in $\mathbb R$, where $(x-s)^2+1\ge1$ for every real $x$, so this quadratic is irreducible. In the basis $1,i$ the two maps sending $\beta$ to $r_\pm$ are $\tau_\pm(u+vi)=\rho(u)\pm i\rho(v)$ for $u,v\in F$. For a second element $h+ki$ the product of the images is $\rho(uh-vk)\pm i\rho(uk+vh)$, the image of the product. The maps are also additive and unital, hence injective. Setting $v=0$ verifies restriction. Every extension sends $\beta$ to a root of the transported $m$, so these are all the extensions. The four factors of the transported quartic count multiplicities. The two distinct roots of the transported minimal polynomial count embeddings of the same field $E$.

**Definitions.** For a polynomial $p$ over a field $K$, write $p(z)$ for evaluation and call $z\in K$ a *root* when $p(z)=0$ (`Polynomial.IsRoot`). For $p\ne0$, its degree is the largest index with nonzero coefficient. Lean's `degree` lands in $\mathbb N\cup\{\bot\}$ with $\bot<0$ and `degree 0` equal to $\bot$. Its `natDegree` lands in $\mathbb N$ and sends the zero polynomial to $0$. Thus `0 < degree p` and `0 < natDegree p` both mean that $p$ is nonzero and nonconstant. A nonzero constant has degree and natural degree zero and has no root. Every scalar is an evaluation root of the zero polynomial, which Lean counts as split by convention. A nonzero polynomial *splits* when it is a nonzero scalar times a product of monic linear factors, allowing an empty product for constants. An *algebraically closed* field is one over which every polynomial splits (`IsAlgClosed`). [Degree, evaluation and splitting conventions](../sources/SOURCES.md#complex-polynomial-roots-source)

**Lemma (growth at infinity) [Lean, read].** Let $p(X)=\sum_{j=0}^n a_jX^j$ over $\mathbb C$, with $n\ge1$ and $a_n\ne0$. For every $M>0$ there is $R>0$ such that $|p(z)|>M$ for every $|z|>R$.

**Proof.** Put $A=\sum_{j<n}|a_j|$. For $r=|z|\ge1$, the reverse triangle inequality gives
$$
|p(z)|\ge |a_n|r^n-Ar^{n-1}=r^{n-1}(|a_n|r-A).
$$
Choose $R=\max(1,(A+M)/|a_n|)$. For $r>R$ the final parenthesis exceeds $M$, and $r^{n-1}\ge1$. This is the complex specialization of `Polynomial.tendsto_norm_atTop`. The library proves the estimate in limit form by induction for multiplicative absolute values. It starts at $aX$, multiplies a polynomial already growing by $X$, and adds constants using $|q(z)|\le |q(z)+a|+|a|$. The leading coefficient is preserved in the last step. These operations correspond to peeling off the constant and factoring out $X$ until the linear base case is reached. [Pinned growth proof](../sources/SOURCES.md#complex-polynomial-roots-source)

**Theorem (fundamental theorem of algebra, root form) [Lean, read].** For every $p\in\mathbb C[X]$ of positive degree there is $z\in\mathbb C$ with $p(z)=0$.

**Proof following `Complex.exists_root`.** Assume $p(z)\ne0$ for every $z\in\mathbb C$. Polynomial evaluation is complex differentiable everywhere, and inversion is complex differentiable at each nonzero value, so $g(z)=1/p(z)$ is entire. For every $\varepsilon>0$ the lemma with $M=1/\varepsilon$ gives $|g(z)|<\varepsilon$ outside some closed disk. In the source this is the limit of the inverse along the cobounded filter, converted to the cocompact filter since closed bounded disks in $\mathbb C$ are compact.

The exact Liouville input is `Differentiable.apply_eq_of_tendsto_cocompact` at $g$, with limit $0$. Convergence bounds $|g|$ by $1$ outside some disk and continuity bounds it on the disk by the extreme value theorem. Hence $g$ is bounded on the plane. If the global bound is $B$, Cauchy's first-derivative estimate on each circle of radius $T>0$ about any point $w$ gives $|g'(w)|\le B/T$. Taking $T$ arbitrarily large gives $g'(w)=0$ for every $w$. Restricting to a straight line segment between any two points shows that $g$ is constant. Its constant value equals its limit at infinity, which is zero. But $g(0)p(0)=1$ by the rootless assumption, a contradiction. At the corresponding final step Lean uses injectivity of totalized inversion and polynomial extensionality over the infinite field $\mathbb C$ to conclude $p=0$, contradicting positive degree. [Fixed proof and classical Liouville argument](../sources/SOURCES.md#complex-polynomial-roots-source)

**Closed-disk proof of the same root theorem.** The local decrease follows the classical argument of Jean-Robert Argand. Choose $R$ so that $|p(z)|>|p(0)|+1$ whenever $|z|>R$. The continuous function $|p|$ attains a minimum at some $z_0$ on $|z|\le R$. Since $0$ lies in the disk, the value at $z_0$ is at most $|p(0)|$. It is therefore a global minimum.

Suppose $p(z_0)\ne0$. Translate the variable and divide by $p(z_0)$. Write
$$
\frac{p(z_0+w)}{p(z_0)}=1+b_kw^k+\sum_{j=k+1}^n b_jw^j
$$
where $k\ge1$ is the first index with $b_k\ne0$. Such an index exists because translation retains the positive degree. Write $b_k=|b_k|e^{i\theta}$ and take $u=e^{i(\pi-\theta)/k}$, so $|u|=1$ and $b_ku^k=-|b_k|$. This choice uses polar form and the power identity for unit complex numbers. Set $B_1=\sum_{j>k}|b_j|$ and choose
$$
0<t<\min\!\left(1,\ |b_k|^{-1/k},\ \frac{|b_k|}{2(B_1+1)}\right).
$$
Then $1-|b_k|t^k>0$, while the higher terms at $w=tu$ have combined modulus at most $B_1t^{k+1}<\tfrac12 |b_k|t^k$. It follows that
$$
\frac{|p(z_0+tu)|}{|p(z_0)|}
\le 1-|b_k|t^k+B_1t^{k+1}<1.
$$
This contradicts the global minimum, so $p(z_0)=0$. The growth estimate and compactness give the minimum. The complex direction and the remainder bound force it to vanish. `Polynomial.exists_forall_norm_le` supplies the minimum in the library. `Complex.exists_root` uses the Liouville proof above. [Argand, pp. 204–207, and the minimum declaration](../sources/SOURCES.md#complex-polynomial-roots-source)

**Compactness of the disk.** The search takes place in the one-dimensional complex space $\mathbb C$. [§6.4.15.2](06-riesz-compactness-boundary.md#riesz-compactness-boundary) proves that compactness of a positive-radius closed ball forces finite dimension in any real or complex normed space, and gives a continuous polynomial whose modulus fails to attain its infimum on an infinite-dimensional closed unit ball.

**Corollary (the algebraically closed instance) [Lean, read].** The field $\mathbb C$ is algebraically closed.

**Proof.** Every monic irreducible $m\in\mathbb C[X]$ has positive degree, since nonzero constants are units and zero is excluded by irreducibility. Thus the theorem gives $m(r)=0$ for some $r\in\mathbb C$. Division by $X-r$ has constant remainder $m(r)$, so $m=(X-r)q$. The linear factor is a nonunit. Irreducibility forces $q$ to be a nonzero constant, hence $m$ has degree one. Every irreducible is a nonzero constant multiple of a monic one by division by its leading coefficient. Every nonzero polynomial over a field factors into a unit and irreducibles. This follows by induction on degree, factoring a reducible nonunit into two factors of smaller positive degree. Hence every nonzero polynomial splits, including multiplicities. Together with the zero case this gives `IsAlgClosed`. The fixed instance calls `IsAlgClosed.of_exists_root` on the monic irreducibles, using `degree_pos_of_irreducible`. The constructor normalizes arbitrary irreducibles and assembles their linear factors using unique factorization. [Pinned instance and splitting criterion](../sources/SOURCES.md#complex-polynomial-roots-source)

**Return to the same host [Lean, read].** Let $E/F$ be any algebraic extension and $\rho:F\hookrightarrow\mathbb R$ any real embedding. The map $F\to\mathbb C$ is the composition of $\rho$ with the inclusion of the reals. The instance proved above supplies splitting in $\mathbb C$ for each polynomial after transport along this map. In the fixed library, the field auxiliary `liftAux` applies `IsAlgClosed.splits` to the mapped minimal polynomial. Apply the extension theorem of [§6.4.15](#6415-extending-a-real-embedding-to-the-host-field-the-algebraically-closed-lift) to these fields and this scalar structure. It gives an embedding $\tau:E\hookrightarrow\mathbb C$ with $\tau(\iota(a))=\rho(a)$ in $\mathbb C$ for every $a\in F$, where $\iota:F\to E$ is the original field inclusion. In A2 `exists_ext`, the scalar structure is `(Complex.ofRealHom.comp ι').toAlgebra` and the original `IsAlgClosed.lift` call returns the ring map and its `commutes` equation. For `gram0Def`, the call through `isDef_of_sig` uses $F=D.\mathrm{host}.F$, $E=D.\mathrm{host}.E$ and the algebraicity furnished by the stored degree two. The returned map is the one used to evaluate the signature at that real embedding. [A2 consumer lines](../sources/SOURCES.md#complex-polynomial-roots-source)

**Failure over a real target.** In $\mathbb R[X]$, $X^2+1$ has positive degree and its value at every real $x$ is $x^2+1\ge1$. Its global modulus minimum is $1$, attained at $0$. This witnesses the failure of algebraic closedness over $\mathbb R$. For the same finite extension in Example 1, a unital extension $\mathbb Q(i)\to\mathbb R$ of the specified inclusion would give $\tau(i)^2=\tau(-1)=-1$, which contradicts nonnegativity of a real square. The classification of real finite field extensions used for the real tensor norm is supplied by [§5.3.1.18](05-the-square-root-barrier-core-gm.md#53118-the-same-tensor-norm-witness-at-a-real-place).

**Reading scope.** The root and algebraic-closure production claims carry local author-level R3 at Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. A2 is identified by SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The closed-disk argument and hand calculations are expository. The Cauchy integral formula, properness of the complex plane, polynomial extensionality and the preceding embedding theorem are named supplies. Lean replay and independent review of this subsection are open. [Declaration and print references](../sources/SOURCES.md#complex-polynomial-roots-source)

#### 6.4.15.2 Riesz’s lemma and the finite-dimensional compactness boundary

[Read §6.4.15.2](06-riesz-compactness-boundary.md#riesz-compactness-boundary) for the reverse compactness theorem and its relation to the complex target and finite-dimensional chart.

### 6.4.16 Producing pure signatures from the host spaces

**Motivation.** In `gram0Def` the host space and its frame have already been chosen. Its stored signature must both be witnessed by the Gram matrix and be pure at each embedding. The constructor `hostSpacesOfNorm` produces these two certificates from the standard positive Hermitian form with an integral coordinate lattice. Its inclusion into the appropriate $Y_j$ is an isometry onto positive coordinate directions. The choice of this geometry comes before the extension of any real embedding. [Source register](../sources/SOURCES.md#production-of-pure-host-signatures)

#### Worked examples

For both examples let $F=\mathbb Q(a)$ with $a=\sqrt3$, $E=F(i)$ and $\sigma(u+iv)=u-iv$ for $u,v\in  F$. The two real embeddings are $\rho_s(a)=s\sqrt3$ for $s\in \{1,-1\}$. Over each, the embeddings $\tau_{s,d}(u+iv)=\rho_s(u)+di\rho_s(v)$ for $d\in \{1,-1\}$ exhaust the extensions, since the image of $i$ must square to $-1$. This checks total reality of $F$, total complexity of $E$, degree two, the fixed field $F$, and $\tau_{s,d}\sigma=\tau_{s,-d}=\overline{\tau_{s,d}}$. For the finite-prime clause in `CMData.cmUnram`, take $\theta=(a+i)/2$ and $t=\sigma(\theta)$. Their sum is $a$, their product is $1$, so both are integral by the monic equation $X^2-aX+1=0$ and transitivity of integrality. Their difference $i$ is a unit, hence outside every maximal ideal of $\mathcal O_E$. Conjugation preserves integrality by transporting a monic integer equation.

1. **Opposite signs at the two real places [Expository].** Start with $E^2$, coordinate frame $(e_1,e_2)$, and $h(x,y)=a(\sigma(x_1)y_1+\sigma(x_2)y_2)$. The form is Hermitian since $\sigma(a)=a$. Testing the coordinates gives nondegeneracy, and the dimension and recorded rank are both two. Take the lattice with $\mathcal O_E$-basis $b_1=(e_1+(1+i)e_2)/a$, $b_2=e_2$. The basis spans over $E$ since its coordinate determinant is $1/a$. Its Gram has entries $h(b_1,b_1)=3/a=a$, $h(b_1,b_2)=1-i$, $h(b_2,b_1)=1+i$, $h(b_2,b_2)=a$. The determinant is $3-2=1$, so the integral Gram has integral inverse and this finitely generated spanning lattice is its own Hermitian dual. The space frame remains $(e_1,e_2)$, where the Gram is $aI_2$. At each $\tau_{s,d}$, scale both coordinates by $1/\sqrt{\sqrt3}$ and relabel into the all-positive block for $s=1$ or the all-negative block for $s=-1$. This produces the two witnesses for each real place and checks `SigOK` and `IsDefinite` for this space. For the base rank $k=8$ of the next example take four orthogonal copies of this plane and its lattice. The four integral blocks still have determinant one. The rank relabeling preserves $J=aI_8$, with witnesses $(8,0)$ and $(0,8)$ at the two real places. For $x=(1+i,2,0,0,0,0,0,0)$ its descended value is $6a$, giving $6\sqrt3$ and $-6\sqrt3$. The full sign check follows from $\rho_s(h(x,x))=s\sqrt3\sum_\ell|\tau_{s,d}(x_\ell)|^2$ for every nonzero $x$. Thus the matrix meets the signature premise and the real-place sign conclusion of the base-Gram step. Both family proof inputs would use $aI_8$ and the same sign branch at each $\rho_s$ if these base data came from a family member. For the rank schedule in Example 2 the prescribed $Y_0$ has only one negative direction. At $\rho_{-1}$ an eight-dimensional negative space cannot embed isometrically into it. This example tests the base-signature interface only. A full `Spaces` record additionally requires the rank schedule and the $Y$-side comparisons.

2. **A positive-rank instance of the diagonal constructor [Expository].** Keep these fields and take the actual archive rank record `Examples₂.R0`, with $k=8$, $m=2$ and $t=15$ (here $t$ is the rank increment parameter). For the prime $T=5$ choose $p_z=2+i$. The norm is $(2-i)(2+i)=5$. The relative order $\mathcal O_F[\theta]$ has discriminant $(\theta-\sigma(\theta))^2=-1$. Its integral trace matrix on $(1,\theta)$ has determinant $-1$, so its trace dual is the order itself. Every integral element of $E$ lies in that trace dual, since its products with elements of the order have integral trace. Hence $(1,\theta)$ is an integral basis with unit discriminant. At each finite place the quadratic algebra is split or unramified by the discriminant criterion. [Milne, *Algebraic Number Theory*, Theorem 3.35](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

    In the split case the conjugation swaps factors and $(-1,1)$ has norm $-1$. In the field case the unit norm is surjective. In Milne's proof one lifts a residue norm preimage, then corrects modulo successive powers of the uniformizer using the surjective residue trace and takes the convergent product. Unit solutions at every place give an element of the finite adelic tensor algebra, with norm $-1$. This checks the remaining input of `spacesOfRanks` independently for this example. [Milne, *Class Field Theory*, III, Proposition 1.2 and its proof, p. 98](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

   | Grade $j$ | $N(j)=8+16j$ | $Y_j$ rank | $X_j$ signature at every $\tau_{s,d}$ | $Y_j$ signature at every $\tau_{s,d}$ |
   |---|---:|---:|---|---|
   | $0$ | $8$ | $9$ | $(8,0)$ | $(8,1)$ |
   | $1$ | $24$ | $24$ | $(24,0)$ | $(24,0)$ |
   | $2$ | $40$ | $39$ | $(40,0)$ | $(39,0)$ |

   The $X_j$ form is the sum of coordinate pairings in every grade, including grades above $m$. Coordinate tests give nondegeneracy, the coordinate frame gives the rank, and $\mathcal O_E^{N(j)}$ is self-dual because its Gram is the identity. `X_sig` uses the identity congruence and the positive-block index map at every embedding. The left equality witnesses `X_def` for $j\le 2$, and the rank column checks `X_rank`. At grade zero the first eight coordinates embed isometrically into $Y_0$ and $(2+i)e_9$ is orthogonal to them with norm $-5$. At grade one the isometry is the identity. At grade two $X'$ is the first $39$ coordinates and the remaining unit vector has norm one and is orthogonal to $X'$. The isometry $X'\to Y_2$ is the identity on the $39$ coordinates. There are zero hyperbolic pairs because $r_S=2/2-1=0$. The comparison spaces $W_1,W_2$ have rank $9$ with signatures $(8,1),(9,0)$. The finite adelic comparison from $Y_0$ to $W_1$ is the identity, and the comparison to $W_2$ multiplies the last coordinate by the norm-$-1$ element. The $V$ spaces have rank $24$ with their positive coordinate frames.

   The rank relabeling at grade zero gives $J=I_8$. For $x=(1+i,2,0,0,0,0,0,0)$ the descended value is $2+4=6$ at both real places and for either conjugate lift. For every nonzero $x$ the sum of coordinate squared moduli is strictly positive. In a family record using these spaces, both calls in the table below use $I_8$ and the positive-branch proof for that member. The calculation constructs the space data from the stated fields and prime. A full `Host R`, `D7` or `FamP` includes further arithmetic and comparison data. In particular the synthetic rank record's $R.f$ is $8$, whereas this illustrative field has degree two. The space constructor itself has no equation between those two quantities.

#### Definitions and conditional existence theorem

An `HSpace E` stores a finite-dimensional $E$-space, a nondegenerate Hermitian form (conjugate-linear first), a rank and its dimension equality, a frame indexed by that rank, a signature function on complex embeddings, and a spanning finitely generated unimodular $\mathcal O_E$-lattice. For a frame Gram $G$ of rank $r$, a signature witness at $\tau$ for $(p,q)$ consists of an index bijection to $\mathrm{Fin}(p)\sqcup\mathrm{Fin}(q)$ and an invertible complex congruence matrix $P$ taking the relabeled $\tau(G)$ to $\operatorname{diag}(I_p,-I_q)$ by conjugate transpose on the left. In particular $p+q=r$. The rank count, complex congruence and choice of sign are distinct pieces of information. [A2, `DataSpaces.lean:29–69` and `SatakeDualWeyl/Statement.lean:483–486`](../sources/SOURCES.md#production-of-pure-host-signatures)

For a supplied `Spaces R F E`, the exact order of quantifiers is

- `X_sig` for every natural grade $j$ and every complex embedding $\tau$, with a signature witness for the stored pair.
- `X_rank` for each $j\le  m$, with rank $N(j)=k+j(t+1)$.
- `X_def` for each $j\le  m$ and each $\tau$, with stored pair $(N(j),0)$ or $(0,N(j))$ by the preceding rank equality. The disjunction is inside the embedding quantifier.
- `cmUnram.2.1` for every $\tau$ and every $b\in  E$, with $\tau(\sigma b)=\overline{\tau(b)}$. The extension used by a consumer may be chosen after $\rho$ is fixed.

**Theorem (conditional space construction and signature supply) [Lean, read].** Fix a rank record $R$ and a quadratic CM datum $E/F$ as in `CMData`. Assume conjugation preserves $\mathcal O_E$, a rational prime $T$ and $p_z\in  E$ with $\sigma(p_z)p_z=T$ are given, and in $E\otimes_F\mathbb A_{F,f}$ there is an element $y$ of norm $\sigma(y)y=-1$, with $\sigma$ acting on the $E$ factor. Then the diagonal construction `spacesOfRanks` gives a `Spaces R F E` with every $X_j$ equal to the positive standard Hermitian space of dimension $N(j)$ with its coordinate lattice. For every $j$ and every $\tau:E\hookrightarrow\mathbb C$, its Gram image has witnessed signature $(N(j),0)$. In particular the three $X$ conditions above hold. For a supplied `Host R` and level norm element, `hostSpacesOfNorm` invokes this construction, obtaining the CM datum and the [finite adelic norm witness](#6417-producing-the-finite-adelic-element-of-norm-minus-one) from the host.

For any $D:\mathrm{D7}$ carrying these spaces, the grade-zero conclusion `Gram0Def D` holds on the matrix $J=D.\mathrm{sp}.\mathrm{gram0}$, called the base Gram. More generally for a supplied $D$ with the three $X$ fields, for every real embedding $\rho:F\hookrightarrow\mathbb R$ there is a sign $\epsilon_\rho\in \{1,-1\}$ such that for every nonzero $x\in  E^k$ there is $b\in  F$ with $h_J(x,x)=\iota(b)$ and $\epsilon_\rho\rho(b)>0$. The sign is positive for the diagonal construction and can vary with $\rho$ for the general signature interface. For $k>0$ the sign at a real place is unique. The signature and the conclusion use the same base frame and form. [A2, `BaseFormAnisotropicOrthogonalSingle.lean:325–386`, `RankRecordRowDimensionZero.lean:137–142`, `JointsL.lean:542–565`](../sources/SOURCES.md#production-of-pure-host-signatures)

#### Proof

**Produce the space and its integral lattice.** Choose each coordinate space and form before choosing any embedding. In the proof term `stdSpace`, a Boolean function selects the diagonal entries $d_i=\pm1$. The form is $h(x,y)=\sum_i\sigma(x_i)d_i y_i$. Each $d_i$ is fixed by conjugation. Swapping the arguments and conjugating verifies symmetry. Testing against a coordinate vector on either side isolates a coordinate times a unit and proves nondegeneracy. The frame vectors generate a finite lattice and span over $E$. For any vector in the Hermitian dual, testing against each frame vector gives integral coordinates because conjugation preserves integrality and $d_i$ is a unit. The reverse inclusion follows by summing integral products. In Lean `stdLat_unimod` uses `hermDual` with diagonal determinant a product of signs, whose inverse is the same product. [A2, `SpanPowerMembership/Spaces.lean:18–148`](../sources/SOURCES.md#production-of-pure-host-signatures)

**Place $X$ inside the host geometry.** Set all $d_i=1$ for each $X_j$. For $Y_j$ use the last $q_j=\lfloor(m-j)/2\rfloor$ coordinates as negative, with natural subtraction. The rank inequality in `rk_XY` puts the $N(j)$ coordinates within the positive block for $j<m$. In `extLE_isom`, split the pairing sum into the original coordinates and the appended ones. The latter are zero by the zero extension. The first sum is unchanged by agreement of the diagonal signs. In $X_m$, $X'$ has codimension one, so the complementary last coordinate has norm one. At $j=m$ there is no negative tail in $Y_m$, whose rank is that of $X'$. At grade zero, put $p_z$ in the first negative coordinate. This gives norm $-T$ and orthogonality to the positive initial block. Pair each remaining negative vector $f$ with a disjoint positive vector $e$ outside $X_0$. The vectors $e+f$ and $(e-f)/2$ have self-pairings zero and mutual pairing one. Disjoint supports give the required cross-pairings and orthogonality to the image of $X_0$ and to the norm-$-T$ vector. This is the geometric calculation in `hyperbolic_basis_dual_pairing` and its neighboring lemmas. The resulting $Y_0$ has $k+r_S$ positive and $1+r_S$ negative coordinates, where $r_S=m/2-1$. [A2, `BaseFormAnisotropicOrthogonalSingle.lean:69–108,167–195,207–323,333–367`](../sources/SOURCES.md#production-of-pure-host-signatures)

For $1\le  j\le  m$ take $W_j$ of rank $k+m-1$ with $m-j$ negative coordinates. The local comparison is the explicit diagonal congruence `dSpace_congr`. On a matching coordinate use multiplier $1$. Where a sign must change use $y$, with inverse $-\sigma(y)$ from the norm equation. The conjugate diagonal entries then multiply the source diagonal coefficient by $-1$ exactly where required. The $V$ spaces have the positive standard frame of rank $R.nV$. These choices fill out the space record, including its finite adelic comparison. In the host wrapper `cmData H` packages total reality, quadraticity, the fixed field and compatible conjugation using the host. The wrapper installs the host star and rewrites the supplied $p_z H.\mathrm{conj}(p_z)=T$ as the norm equation above. It calls [`exists_adelic_neg_one`](#6417-producing-the-finite-adelic-element-of-norm-minus-one) before passing the finite adelic witness to the constructor. [A2, `BaseFormAnisotropicOrthogonalSingle.lean:117–164,368–386`, `ExampleLayerExistsGenerators.lean:126–145`, `RankRecordRowDimensionZero.lean:137–142`](../sources/SOURCES.md#production-of-pure-host-signatures)

**Produce the signature witness.** The calculation of the frame Gram in `stdSpace_gram_apply` leaves only the matching coordinate term. In `posSpace_sigOK`, introduce an arbitrary $\tau$ and map the entries. A ring homomorphism preserves $0$ and $1$, so the image is the identity. In `stdform_sig_one`, enumerate the coordinates as the positive block with an empty negative block and take $P=I$. The diagonal and off-diagonal entries are then those of $I$. For the signed-tail spaces the same argument identifies the two blocks with the positive prefix and negative tail, again with $P=I$. Hence the chosen signature function on $X_j$ is certified for all $\tau$ and $j$. The left branch of `X_def` and the equality `X_rank` are by definition. The proof also works with an empty index set in the positive-space lemma. The actual $R$ has $k\ge  m+3$ and $m\ge 2$. [A2, `Spaces.lean:144–164`, `Stdform.lean:229–233`, `BaseFormAnisotropicOrthogonalSingle.lean:25–67,325–332`](../sources/SOURCES.md#production-of-pure-host-signatures)

**Use the fixed base Gram.** The order in the proof term is to construct the spaces from the supplied host and norm data, use grade $0$ and the stored frame, and relabel via $N(0)=k$. When `gram0Def` discharges the signature premise it takes an arbitrary $\tau$, obtains the witness `X_sig 0 τ`, selects the branch from `X_def 0` at that $\tau$, and relabels the corresponding occupied block. The inherited deduction of §§6.4.14–15 then fixes any $\rho$, chooses an extension $\tau$, selects the sign once for the entire place, and applies the fixed-field and sign conclusions to each nonzero $x$. At a fixed $\rho$, the descended $b$ is independent of the extension. Evaluating it on any one nonzero vector shows that two conjugate lifts force the same branch when $k>0$. This proves the quantified conclusion. [A2, `DataLevel.lean:48–52,77–80`, `JointsL.lean:542–565`](../sources/SOURCES.md#production-of-pure-host-signatures)

| Call on a family member $D=\mathrm{Fm.D}(x,i)$ | Base-form input | Consumer |
|---|---|---|
| `column_lemma_family_holds` | `gram0Def D` on `D.sp.gram0` | `column_lemma_family_of_definite`, using the column hypotheses to obtain `adm17` |
| `stabiliser_family_of_column_lemma` | `gram0Def D` on that same `D.sp.gram0` | `stabiliser_family_of_definite`, with the pro-$g$ levels and eventual `GBig`, to obtain `admF3` |

Both wrappers pass the proof pointwise. There is no change of Gram or choice of a new space in either wrapper. $\square$ [A2, `JointsF.lean:16–18`, `JointsL.lean:571–573,1169–1172`](../sources/SOURCES.md#production-of-pure-host-signatures)

**Remarks on scope.** The archive also has a diagonal geometric variant `spL`. Its record update replaces the second vector in each hyperbolic pair by the corresponding trace-one construction and changes the related pairing proofs. It inherits the $X$ fields directly from `spacesOfRanks`. For a general $D$ the family wrappers take its `Spaces` as supplied and use the two signature fields without requiring this diagonal presentation. The construction theorem begins with a rank record, CM host data and the indicated norms. In particular, availability of the level norm element for an arbitrary prime and the other arithmetic hypotheses for a full family are separate inputs. The ordinary projection identification remains [Open]. The source register gives the proof-body boundary and the fixed archive hash. [Source register](../sources/SOURCES.md#production-of-pure-host-signatures)

### 6.4.17 Producing the finite adelic element of norm minus one

**Motivation.** §6.4.16 showed that the diagonal constructor `spacesOfRanks` builds the host spaces once it is given, besides the CM datum and the level norm element, one more input: an element $y$ of $E\otimes_F\mathbb A_{F,f}$ with $(\sigma\otimes\mathrm{id})(y)\,y=-1$. The constructor spends $y$ only in the finite adelic comparison `dSpace_congr`, where scaling a coordinate by $y$ changes the sign of its diagonal entry. The host wrapper `hostSpacesOfNorm` obtains $y$ from `exists_adelic_neg_one`, which [§6.4.16](#6416-producing-pure-signatures-from-the-host-spaces) uses as an input. At first sight the input looks impossible. If $x\in E^\times$ and $\tau$ extends a real embedding $\rho$ of $F$, the CM clause $\tau\circ\sigma=\overline{\tau}$ gives $\rho(\sigma(x)x)=\overline{\tau(x)}\,\tau(x)=|\tau(x)|^2>0$, so $-1$ is never of the form $\sigma(x)x$. The finite adeles have no real component, so there is no contradiction, but the statement is genuinely about the finite places, and it fails for some CM extensions (Example C below). This subsection reads the archive's proof. It does not invoke local class field theory. A host field contains square roots of $-q$ and $-d$ for two distinct primes $q\equiv d\equiv3\pmod4$, so it carries two integral binary norm forms, of discriminants $-d$ and $-q$. At every finite place at least one of them is unimodular, and a unimodular binary form over the valuation ring of a local field represents every unit, in particular $-1$. The proof chooses such local solutions, checks that they are integral at almost all places, and assembles them into one element of the tensor product. [Source register](../sources/SOURCES.md#finite-adelic-norm-minus-one)

#### Worked examples

In this subsection $q$ and $d$ always denote the two host primes, not the signature index of §6.4.14 or the sign $d$ of §6.4.16. For the examples take $q=571$ and $d=599$, the primes of the archive's example host `H0` (`ExampleLayerExistsGenerators.lean:172–174,207–217`). They satisfy every clause of `HostHyp`: both are prime, $571\equiv3\pmod8$, $599\equiv7\pmod{16}$, and $(-599/571)=1$, as Example A shows by exhibiting the square root. Let $E_0=\mathbb Q(\omega_q,\omega_d)$ with $\omega_q^2=-571$ and $\omega_d^2=-599$, and let $\sigma$ be complex conjugation, which negates both roots. Its fixed field is $F_0=\mathbb Q(\omega_q\omega_d)$, and $(\omega_q\omega_d)^2=571\cdot599=342029$. So $E_0/F_0$ is a CM extension with the three properties (U1)–(U3) that the proof uses, listed in the definitions below. $E_0$ has degree $4$ and is not itself a host record: a host field is Galois over $\mathbb Q$ with group isomorphic to the record's `GG`, of order $4\cdot2^e$ with $e\ge2$ (`ConjEMemHostFIff.lean:18,26–27`, `FrobeniusOrbits/Statement.lean:24–29`). The archive's `H0` has the same $q$ and $d$, and its fields `sqq` and `sqd` satisfy the same two equations (`exampleSqrt_sq`, `:276–280`, records $\omega_d^2=-599$), so it contains a copy of $E_0$.

Put $N_d=(d+1)/4=150$, $N_q=(q+1)/4=143$, $\vartheta=(1+\omega_d)/2$, $\vartheta_q=(1+\omega_q)/2$, $\beta=\omega_q/\omega_d$ and $\alpha=(1-\beta)/2$. Since $\sigma(\vartheta)=1-\vartheta$ and $\vartheta(1-\vartheta)=N_d$, the norm of $s+\vartheta t$, for $s,t$ in any commutative $F_0$-algebra, is $Q_d(s,t)=s^2+st+150t^2$. Likewise the norm of $s+\vartheta_qt$ is $Q_q(s,t)=s^2+st+143t^2$. Both $571$ and $599$ divide the discriminant $342029\equiv1\pmod4$ of $F_0$, so each has a single place of $F_0$ above it, $v_{571}$ and $v_{599}$, with residue fields $\mathbb F_{571}$ and $\mathbb F_{599}$.

**Example A (a split place, $v_{571}$) [Expository].** Here $599\notin v_{571}$, so the proof uses $Q_d$, whose discriminant $1-4\cdot150=-599$ is a unit at $v_{571}$. Its residue polynomial $X^2+X+150$ has the root $31$ in $\mathbb F_{571}$, because $31^2+31+150=1142=2\cdot571$. The derivative $2\cdot31+1=63$ is a unit, so Hensel's lemma lifts $31$ to a root $r\in\mathbb Z_{571}\subset\mathcal O_{v_{571}}$ of $X^2+X+150$, and $v_{571}$ splits in $E_0$. Put $\delta=1+2r$. Then $\delta^2=1+4(r^2+r)=-599$ and $\delta\equiv63\pmod{571}$, which shows $(-599/571)=1$. One Newton step can be done by hand. From $63^2+599=4568=8\cdot571$, the lift $\delta\equiv63+571k$ needs $8+126k\equiv0\pmod{571}$, and $k=9$ works because $8+126\cdot9=1142=2\cdot571$. So $\delta\equiv5202\pmod{571^2}$. The archive's split formula, with target $-1$, takes $t=(-1-1)/\delta$ and $s=1+rt$, that is, $s=1/\delta$ and $t=-2/\delta$. Then $Q_d(s,t)=(1-2+600)/\delta^2=599/(-599)=-1$. Modulo $571$ one has $63^{-1}\equiv426$, since $63\cdot426=26838=47\cdot571+1$, so $(s,t)\equiv(426,290)\pmod{571}$. Both coordinates lie in $\mathcal O_{v_{571}}$, as the theorem requires at a place not dividing $d$. The local component of $y$ is $s+\vartheta t=(1-2\vartheta)/\delta=-\omega_d/\delta$. Under $E_0\otimes_{F_0}F_{0,v_{571}}\cong F_{0,v_{571}}\times F_{0,v_{571}}$, $\omega_d\mapsto(\delta,-\delta)$, this element becomes $(-1,1)$. The map $\sigma\otimes\mathrm{id}$ swaps the two factors, so $(\sigma\otimes\mathrm{id})(y_v)\,y_v=(1,-1)(-1,1)=-1$. This is the split-place element $(-1,1)$ that §6.4.16, Example 2, used by hand; here the archive's formula produces it.

**Example B (a non-split permitted place, $v_{599}$) [Expository].** Here $599\in v_{599}$, so $Q_d$ is not unimodular and the proof switches to $Q_q$, whose discriminant $-571$ is a unit at $v_{599}$. The residue polynomial $X^2+X+143$ has discriminant $-571$. By quadratic reciprocity for $7\equiv599\equiv3\pmod4$, $(-571/599)=(28/599)=(7/599)=-(599/7)=-(4/7)=-1$. So the polynomial has no root in $\mathbb F_{599}$, the place $v_{599}$ is inert in $E_0$, and the proof takes the no-root branch. That branch first solves $a^2+ab+143b^2\equiv-1\pmod{599}$ in the residue field. One solution is $(a,b)=(34,2)$, since $34^2+34\cdot2+143\cdot4=1796=3\cdot599-1$. In the archive's odd-characteristic route this pair corresponds to $x=2a+b=70$ and $y=b=2$, with $x^2+571y^2=7184=12\cdot599-4$. The partial derivative $2a+b=70$ is a unit, so the proof keeps $t=2$ and lifts $s$ from $34$ as a root of $f(X)=X^2+2X+573$. Indeed $f(34)=1797=3\cdot599$ and $f'(34)=70$. Since $-572=4\cdot(-143)$, the roots of $f$ are $-1\pm2\lambda$ with $\lambda^2=-143$. The square root exists in $\mathbb Z_{599}$ with $\lambda\equiv317\pmod{599}$, because $317^2=100489=167\cdot599+456$ and $456\equiv-143$, and the root congruent to $34$ is $-1+2\lambda$, since $2\cdot317-1=633\equiv34$. A Newton step uses $317^2+143=168\cdot599$, $2\cdot317\equiv35\pmod{599}$ and $168+35\cdot115=4193=7\cdot599$, so $\lambda\equiv69202\pmod{599^2}$. Thus $(s,t)=(2\lambda-1,2)$ and $Q_q(s,t)=4\lambda^2+571=-1$. The proof then converts to the coordinates of $Q_d$ by $(s_v,t_v)=(s+\alpha t,\beta t)=(2\lambda-\beta,2\beta)$, and $Q_d(s_v,t_v)=4\lambda^2+599\beta^2=4\lambda^2+571=-1$. Here $\beta=\omega_q\omega_d/\omega_d^2=-\varpi/599$ with $\varpi=\omega_q\omega_d$. Since $599$ ramifies in $F_0$, $\varpi$ is a uniformizer of $F_{0,v_{599}}$ and $599$ has valuation $2$, so $\beta$ has valuation $-1$. Hence $s_v$ and $t_v$ are not integral at $v_{599}$, and the theorem asserts integrality only at places not dividing $d$. The local component of $y$ is still integral: $s_v+\vartheta t_v=2\lambda+\beta\omega_d=2\lambda+\omega_q$, a unit of norm $4\lambda^2+571=-1$.

The numbers $r$, $\delta$ and $\lambda$ are $p$-adic integers and $\alpha,\beta$ lie in $F_0$. So the same pairs solve the local equations at every place above $571$ or $599$ of any field satisfying (U1)–(U3) with these primes, for instance the real subfield of `H0`, which contains $\beta$. Which branch the archive's proof takes at such a place depends on the residue field there.

**Example C (outside the hypotheses: $\mathbb Q(\omega_d)/\mathbb Q$) [Expository].** Let $F=\mathbb Q$ and $E=\mathbb Q(\omega_d)$ with $\omega_d^2=-599$, a CM extension with the root $\omega_d$ but no second root $\omega_q$ for a prime $q\ne599$, so (U2) fails. At every prime $p\ne599$, including $p=2$ because $-599$ is odd, $Q_d$ is unimodular and Lemma 2 below gives a local solution. At $p=599$ there is none. Suppose $s^2+st+150t^2=-1$ with $s,t\in\mathbb Q_{599}$, and put $u=2s+t$, so that $u^2+599t^2=-4$. If $u=0$, the left side has odd valuation and $-4$ has valuation $0$, which is impossible. If $t\ne0$ and $u\ne0$, the valuations $2v(u)$ and $1+2v(t)$ have different parity, so the valuation $0$ of the sum is the smaller one, forcing $v(u)=0$ and $v(t)\ge0$. If $t=0$, then $v(u)=0$ directly. In every case $u$ is a unit with $u^2\equiv-4\pmod{599}$, so $-1\equiv(u/2)^2$ would be a square in $\mathbb F_{599}$, which is false because $599\equiv3\pmod4$. Hence $\mathbb Q(\omega_d)/\mathbb Q$ has no finite adelic element of norm $-1$. In Hilbert-symbol terms $(-1,-599)_{599}=(-1/599)=-1$ ([Serre, *A Course in Arithmetic*, III, Proposition 1, p. 19 and Theorem 1, p. 20](https://doi.org/10.1007/978-1-4684-9884-4)). The obstruction sits exactly where the proof below switches from $Q_d$ to $Q_q$; without $\omega_q$ there is no second form.

A pure-Python script in the run directory checks the integer arithmetic of the three examples (residues, Newton steps, Legendre symbols and the displayed products). It is a check of the examples, not a certificate for the theorem.

#### Definitions

**Places and completions.** Let $F$ be a number field with ring of integers $\mathcal O_F$. A finite place $v$ is a nonzero prime ideal $\mathfrak p_v$ of $\mathcal O_F$, an element of Mathlib's `HeightOneSpectrum (𝓞 F)`. Write $F_v$ for the completion (`v.adicCompletion F`), $\mathcal O_v$ for its valuation ring (`v.adicCompletionIntegers F`), $\mathfrak m_v$ for the maximal ideal and $k_v$ for the residue field. For an integer $n$ write $v\mid n$ when $n\in\mathfrak p_v$.

**Finite adeles.** The finite adele ring is
$\mathbb A_{F,f}=\{(x_v)_v\in\prod_vF_v : x_v\in\mathcal O_v\text{ for all but finitely many }v\}$
with componentwise operations. In Mathlib it is `FiniteAdeleRing (𝓞 F) F`, the restricted product of the $F_v$ with respect to the $\mathcal O_v$ along the cofinite filter, and two elements are equal when all their components are (`RestrictedProduct.ext`). Only finite places occur. [Mathlib, `FiniteAdeleRing.lean:86–95`, `RestrictedProduct/Basic.lean:79,112–114`](../sources/SOURCES.md#finite-adelic-norm-minus-one)

**The base change of $\sigma$.** For an $F$-algebra $E$ and an $F$-algebra homomorphism $\sigma:E\to E$, the archive's `sigR σ` is $\sigma\otimes\mathrm{id}$ on $E\otimes_F\mathbb A_{F,f}$. It fixes every $1\otimes a$ and sends $x\otimes1$ to $\sigma(x)\otimes1$. The norm equation of §6.4.16 is $(\sigma\otimes\mathrm{id})(y)\,y=-1$. [A2, `SatakeDualWeyl/Statement.lean:88–89`](../sources/SOURCES.md#finite-adelic-norm-minus-one)

**The host data used.** A host record `H : Host R` contains a CM number field $E$ with the involution $c=$ `H.conj` and the subfield $F=$ `maximalRealSubfield E`. It contains two primes $q=$ `H.q` and $d=$ `H.d` with `HostHyp q d`: $q$ and $d$ are prime, $q\equiv3\pmod8$, $d\equiv7\pmod{16}$ and $(-d/q)=1$. It contains elements $\omega_q=$ `H.sqq` and $\omega_d=$ `H.sqd` with $\omega_q^2=-q$ and $\omega_d^2=-d$. An automorphism $g$ of $E$ multiplies $\omega_q$ and $\omega_d$ by the two signs in the first component of its image in the record's group (`gal_sqq`, `gal_sqd`), and $c$ is the automorphism with image $((-1,-1),1)$ (`Frame.cc`), so $c(\omega_q)=-\omega_q$ and $c(\omega_d)=-\omega_d$ (`adel_conj_aE`, `adel_conj_bE`). [A2, `ConjEMemHostFIff.lean:13–31,58,64`, `DataHost.lean:39–44`, `FrobeniusOrbits/Statement.lean:13–14,35`, `ZsmulGeneratorEqZeroOfProjection.lean:102`](../sources/SOURCES.md#finite-adelic-norm-minus-one)

**The three facts the proof uses.**

- (U1) $q$ and $d$ are distinct primes with $q\equiv3\pmod8$ and $d\equiv7\pmod{16}$. This is part of `HostHyp`, and only $4\mid q+1$, $4\mid d+1$, $q\ne d$, the resulting coprimality and $d\ne0$ are used.
- (U2) $\omega_q^2=-q$, $\omega_d^2=-d$, $c(\omega_q)=-\omega_q$ and $c(\omega_d)=-\omega_d$.
- (U3) Every $c$-fixed element of $E$ lies in $F$.

**The two forms.** Put $N_d=(d+1)/4$ and $N_q=(q+1)/4$ (`adelNd`, `adelNq`), $\vartheta=(1+\omega_d)/2$ (`adelTheta`), $\beta=\omega_q/\omega_d$ (`adelBeta`) and $\alpha=(1-\beta)/2$ (`adelAlpha`). For elements $T,N$ of a commutative ring $B$ define $Q_{T,N}(s,t)=s^2+Tst+Nt^2$ for $s,t\in B$, with discriminant $T^2-4N$, and write $Q_d=Q_{1,N_d}$ and $Q_q=Q_{1,N_q}$. Their discriminants are $1-4N_d=-d$ and $1-4N_q=-q$. Call $Q_{T,N}$ unimodular over a local ring when its discriminant is a unit there.

#### Lemmas

**Lemma 1 (the algebra in $E$) [Lean, read].** Assume (U1)–(U3). Then $4N_d=d+1$, $4N_q=q+1$, $c(\vartheta)=1-\vartheta$, $\vartheta(1-\vartheta)=N_d$, $\beta\in F$, $2\alpha+\beta=1$ and $\alpha^2+\alpha\beta+N_d\beta^2=N_q$. Consequently, in every commutative $F$-algebra, $Q_d(s+\alpha t,\beta t)=Q_q(s,t)$, and $(s+\alpha t)+\vartheta\beta t=s+\vartheta_qt$.

*Proof.* The congruences $q\equiv3\pmod8$ and $d\equiv7\pmod{16}$ give $4\mid q+1$ and $4\mid d+1$ (`adelNq_spec`, `adelNd_spec`). Next, $c(\vartheta)=(1-\omega_d)/2=1-\vartheta$ and $\vartheta(1-\vartheta)=(1-\omega_d^2)/4=(1+d)/4$. The quotient $\beta$ is $c$-fixed because $c(\omega_q)/c(\omega_d)=(-\omega_q)/(-\omega_d)$, so $\beta\in F$. For a host, the fixed-field step is `adel_mem_F`: if $c(x)=x$ then every complex embedding $\psi$ satisfies $\overline{\psi(x)}=\psi(c(x))=\psi(x)$ by `conjE_apply`, which is the defining condition of the maximal real subfield. The linear relation is the definition of $\alpha$. For the quadratic one, $\alpha^2+\alpha\beta+N_d\beta^2=\tfrac14+\beta^2(N_d-\tfrac14)=\tfrac14+\tfrac{d}{4}\beta^2=\tfrac{1+q}{4}$, because $\beta^2d=q$. Expanding $Q_d(s+\alpha t,\beta t)=s^2+(2\alpha+\beta)st+(\alpha^2+\alpha\beta+N_d\beta^2)t^2$ gives the first consequence. The second follows from $\alpha+\beta\vartheta=\tfrac12+\tfrac12\beta\omega_d=\tfrac12(1+\omega_q)$. $\square$ [A2, `Adelic.lean:289–324,342–396`](../sources/SOURCES.md#finite-adelic-norm-minus-one)

**Lemma 2 (a unimodular binary form represents every unit) [Lean, read].** Let $S$ be a Henselian local ring with maximal ideal $\mathfrak m$ and finite residue field $k$. Let $T,N\in S$ with $T^2-4N\in S^\times$ and let $u\in S^\times$. Then $s^2+Tst+Nt^2=u$ for some $s,t\in S$.

*Proof.* Write bars for residues and $D=T^2-4N$. *Case 1: $X^2+\bar TX+\bar N$ has a root in $k$.* Lift it to $r_0\in S$ and put $g=X^2+TX+N$. Then $g(r_0)\in\mathfrak m$, and $(2r_0+T)^2=D+4g(r_0)$ has unit residue, so $g'(r_0)=2r_0+T$ is a unit. Hensel's lemma gives a root $r$ of $g$. Since $(T+2r)^2=D$, $T+2r$ is a unit. Put $t=(u-1)/(T+2r)$ and $s=1+rt$. Then
$s^2+Tst+Nt^2=1+(T+2r)t+(r^2+Tr+N)t^2=u.$

*Case 2: no residue root.* Then $\bar N\ne0$, since otherwise $0$ is a root, so $N$ is a unit. The residue form represents $\bar u$. In characteristic $2$ every element of the finite field $k$ is a square, and $(\sqrt{\bar u},0)$ works. In odd characteristic the two quadratic polynomials $X^2$ and $-\bar DX^2-4\bar u$ have values whose sum vanishes somewhere, by counting: each takes $(|k|+1)/2$ values. This gives $x^2-\bar Dy^2=4\bar u$, and $(a,b)=((x-\bar Ty)/2,y)$ satisfies $a^2+\bar Tab+\bar Nb^2=\bar u$. Lift $(a,b)$ to $(s_0,t_0)$. The two partial derivatives $2s_0+Tt_0$ and $Ts_0+2Nt_0$ cannot both lie in $\mathfrak m$. Otherwise the residue identities $\bar D\bar t_0=\bar T(2\bar s_0+\bar T\bar t_0)-2(\bar T\bar s_0+2\bar N\bar t_0)$ and $\bar D\bar s_0=\bar T(\bar T\bar s_0+2\bar N\bar t_0)-2\bar N(2\bar s_0+\bar T\bar t_0)$ force $\bar s_0=\bar t_0=0$ and $\bar u=0$. If $2s_0+Tt_0$ is a unit, keep $t=t_0$ and apply Hensel's lemma to the monic $X^2+Tt_0X+(Nt_0^2-u)$ at $s_0$. Otherwise keep $s=s_0$, apply it to $X^2+TN^{-1}s_0X+N^{-1}(s_0^2-u)$ at $t_0$, whose derivative there is $N^{-1}(Ts_0+2Nt_0)$, and multiply the resulting identity by $N$. $\square$ [A2, `UnimodUnramUnique.lean:14–138`; Mathlib, `Henselian.lean:108–111`, `Finite/Basic.lean:81–98,764`](../sources/SOURCES.md#finite-adelic-norm-minus-one)

The classical counterparts are Hensel's lemma for simple zeros and the fact that a binary quadratic form over a finite field of odd characteristic represents every nonzero element ([Serre, *A Course in Arithmetic*, II, Theorem 1 and Corollary 1, pp. 14–15; IV, Proposition 4, p. 34](https://doi.org/10.1007/978-1-4684-9884-4)). The bracketed proof of Serre's Proposition 4 is the same counting as Mathlib's `exists_root_sum_quadratic`. Lemma 2 is the degree-two case of the surjectivity of the unit norm in unramified extensions ([Milne, *Class Field Theory*, III, Proposition 1.2, p. 98](https://www.jmilne.org/math/CourseNotes/CFT.pdf)), but the archive does not use Milne's filtration argument. It needs only the explicit form and one application of Hensel's lemma.

The simple-root proof used in Lemmas 2 and 3 is given in [§6.4.17.1](#64171-from-adic-completeness-to-a-local-norm-solution).

**Lemma 3 (the local rings) [Lean, read].** For every finite place $v$ of $F$, $\mathcal O_v$ is complete for its $\mathfrak m_v$-adic topology and is therefore a Henselian local ring. Its residue field is finite, and an element of $\mathcal O_F$ outside $\mathfrak p_v$ is a unit of $\mathcal O_v$. Hence if $T,N\in\mathbb Z$ and $v\nmid T^2-4N$, then $Q_{T,N}$ represents $-1$ over $\mathcal O_v$ (`adicInt_exists_norm`).

*Proof.* The archive proves completeness directly. An element of every $\mathfrak m_v^n$ has valuation at least $n$ for every $n$, in additive notation, so it is $0$. A sequence that is Cauchy for the $\mathfrak m_v$-adic filtration is Cauchy in $F_v$. Its limit lies in the closed subring $\mathcal O_v$ and stays in each closed ball around the terms. Mathlib's `IsAdicComplete.henselianRing` turns completeness into the Henselian property by Newton iteration. The map $\mathcal O_F\to k_v$ is onto, because $F$ is dense in $F_v$ and a $v$-integral element of $F$ is approximated by elements of $\mathcal O_F$. It kills $\mathfrak p_v$, and $\mathcal O_F/\mathfrak p_v$ is finite, so $k_v$ is finite. An element $r\in\mathcal O_F\setminus\mathfrak p_v$ has multiplicative valuation $1$, so it is a unit. The last sentence is Lemma 2 with $u=-1$. $\square$ [A2, `Adelic.lean:18–278`; Mathlib, `AdicValuation.lean:396,561–562,883`, `Henselian.lean:170`](../sources/SOURCES.md#finite-adelic-norm-minus-one)

**Lemma 4 (a local solution at every finite place) [Lean, read].** In the setting of Lemma 1, for every finite place $v$ of $F$ there are $s_v,t_v\in F_v$ with $Q_d(s_v,t_v)=-1$, and $s_v,t_v\in\mathcal O_v$ if $v\nmid d$.

*Proof.* No place divides both $q$ and $d$: they are distinct primes, since $q\equiv3$ and $d\equiv7\pmod8$, so $1=aq+bd$ for some integers $a,b$, and $1\notin\mathfrak p_v$ (`adel_not_both`). If $v\nmid d$, Lemma 3 applies to $Q_d$, whose discriminant is $-d$, and gives integral $s_v,t_v$. If $v\mid d$, then $v\nmid q$, and Lemma 3 applies to $Q_q$ instead. It gives integral $s,t$ with $Q_q(s,t)=-1$. Put $s_v=s+\alpha t$ and $t_v=\beta t$, with $\alpha,\beta\in F\subset F_v$. By Lemma 1, $Q_d(s_v,t_v)=Q_q(s,t)=-1$. Nothing is claimed about integrality here, and Example B shows that it can fail. $\square$ [A2, `Adelic.lean:407–475`](../sources/SOURCES.md#finite-adelic-norm-minus-one)

**Lemma 5 (almost all choices are integral) [Lean, read].** Choose $(s_v,t_v)$ as in Lemma 4 for every $v$. Then $\mathbf s=(s_v)_v$ and $\mathbf t=(t_v)_v$ lie in $\mathbb A_{F,f}$, and $\mathbf s^2+\mathbf s\mathbf t+N_d\mathbf t^2=-1$ there.

*Proof.* The set of places with $v\mid d$ is the set of prime factors of the nonzero ideal $d\mathcal O_F$, which is finite (`Ideal.finite_factors`). Off this set both coordinates are integral by Lemma 4. So the set of places where $s_v\notin\mathcal O_v$ is contained in a finite set, which is the cofinite condition defining the restricted product. The same holds for $t_v$. The identity holds in every component, and the image of the integer $N_d$ in $\mathbb A_{F,f}$ is $N_d$ in every component. Equality of all components is equality in $\mathbb A_{F,f}$. $\square$ [A2, `Adelic.lean:486–525`; Mathlib, `Factorization.lean:84–85`](../sources/SOURCES.md#finite-adelic-norm-minus-one)

The archive makes the choice with `Classical.choose` (`adelSv`, `adelTv`), so no particular solution is singled out. The examples above exhibit one admissible choice at two places.

**Lemma 6 (assembly in a commutative ring) [Lean, read].** Let $B$ be a commutative ring with a ring endomorphism $\tau$, and let $s,t,u\in B$ and $N\in\mathbb Z$ satisfy $\tau(s)=s$, $\tau(t)=t$, $\tau(u)=1-u$, $u(1-u)=N$ and $s^2+st+Nt^2=-1$. Then $\tau(s+ut)(s+ut)=-1$.

*Proof.* $\tau(s+ut)(s+ut)=(s+(1-u)t)(s+ut)=s^2+st+u(1-u)t^2=s^2+st+Nt^2=-1$. $\square$ [A2, `Adelic.lean:527–537`](../sources/SOURCES.md#finite-adelic-norm-minus-one)

#### The theorem

**Theorem 6.4.17 (finite adelic element of norm $-1$ for a host) [Lean, read].** Let `H : Host R` be a host record with $E$, $F$, $c$, $q$, $d$, $\omega_q$, $\omega_d$ as above, and let $\sigma:E\to E$ be an $F$-algebra homomorphism with $\sigma(x)=c(x)$ for all $x\in E$. Then there are $\mathbf s,\mathbf t\in\mathbb A_{F,f}$ with

1. $\mathbf s^2+\mathbf s\mathbf t+N_d\mathbf t^2=-1$, and $s_v,t_v\in\mathcal O_v$ at every finite place $v\nmid d$;
2. $y=1\otimes\mathbf s+\vartheta\otimes\mathbf t\in E\otimes_F\mathbb A_{F,f}$ satisfies $(\sigma\otimes\mathrm{id})(y)\,y=-1$.

In particular $y$ is a unit of $E\otimes_F\mathbb A_{F,f}$ with inverse $-(\sigma\otimes\mathrm{id})(y)$. The archive supplies the witnesses in part 1 through `adelS`, `adelT`, `adel_key` and the integrality clause of `adelSTv_spec`. The declaration `exists_adelic_neg_one` asserts the existence of an element satisfying the norm equation in part 2. [A2, `Adelic.lean:501–505,517–518,539–571`](../sources/SOURCES.md#finite-adelic-norm-minus-one) [Expository] The same proof gives the statement for any number field $E$ with a subfield $F$ and an $F$-algebra endomorphism $\sigma$ satisfying (U1)–(U3) with $c=\sigma$. That generalization is ours, not a Lean statement. The worked examples use it.

*Proof.* For a host, (U1) is `hyp`, (U2) is `sqq_sq`, `sqd_sq`, `adel_conj_aE` and `adel_conj_bE`, and (U3) is `adel_mem_F`. Lemmas 4 and 5 give $\mathbf s,\mathbf t$ with part 1. For part 2 let $B=E\otimes_F\mathbb A_{F,f}$ and $\tau=\sigma\otimes\mathrm{id}$, which is a ring endomorphism of $B$. Put $s=1\otimes\mathbf s$, $t=1\otimes\mathbf t$ and $u=\vartheta\otimes1$. The map $a\mapsto1\otimes a$ is a ring homomorphism, so part 1 gives $s^2+st+N_dt^2=-1$ in $B$, and $\tau$ fixes $s$ and $t$. The map $x\mapsto x\otimes1$ is a ring homomorphism, so Lemma 1 gives $u(1-u)=N_d\otimes1=N_d$. Finally $\tau(u)=\sigma(\vartheta)\otimes1=c(\vartheta)\otimes1=(1-\vartheta)\otimes1=1-u$, by the hypothesis on $\sigma$ and Lemma 1. Lemma 6 gives $\tau(s+ut)(s+ut)=-1$, and $s+ut=1\otimes\mathbf s+\vartheta\otimes\mathbf t=y$. Multiplying $\tau(y)y=-1$ by $-1$ shows that $-\tau(y)$ is an inverse of $y$. $\square$

The proof never decomposes $E\otimes_F\mathbb A_{F,f}$ into local factors. All local information sits in the coefficients $\mathbf s,\mathbf t$. The single global element $\vartheta$ carries the action of $\sigma$, and its norm form has integer coefficients, so it makes sense in every component at once. The same $\sigma$ acts at every place, through the identity $\sigma(\vartheta)=1-\vartheta$ in $E$.

#### The same input in `spacesOfRanks`

`hostSpacesOfNorm` calls `exists_adelic_neg_one H (cmData H).sig (fun x => star_eq_conj H x)`. Here `(cmData H).sig` is the host's star, the CM complex conjugation of Mathlib, packaged as an $F$-algebra homomorphism. `star_eq_conj` identifies it with `H.conj` pointwise by testing against the injective embedding `H.φ₀`. The output type is literally the hypothesis `hy` of `spacesOfRanks` with `cm = cmData H`, the same $\sigma$ and the same ring $E\otimes_F\mathbb A_{F,f}$. Theorem 6.4.17 therefore discharges the finite adelic hypothesis of the theorem in §6.4.16 for every host, with no further input. For a host the CM datum is `cmData H`, built from the record, and the level prime $T$ with an element $p_z$ satisfying $p_z\,c(p_z)=T$ remain the separate inputs of `hostSpacesOfNorm`.

| Step | Declaration | What happens to $y$ |
|---|---|---|
| Production | `exists_adelic_neg_one`, `Adelic.lean:539–571` | $y=1\otimes\mathbf s+\vartheta\otimes\mathbf t$ with $(\sigma\otimes\mathrm{id})(y)\,y=-1$ |
| Host call | `hostSpacesOfNorm`, `RankRecordRowDimensionZero.lean:137–142` | passed with $\sigma=$ `(cmData H).sig` |
| Hypothesis | `spacesOfRanks` variable `hy`, `BaseFormAnisotropicOrthogonalSingle.lean:204–205` | same type, unchanged |
| Consumer | `dSpace_congr`, `:128–164`, called in `baseSpace_isometric_graded`, `:376` | diagonal multiplier $y$ on sign-changing coordinates, inverse $-(\sigma\otimes\mathrm{id})(y)$ |

In `dSpace_congr` a coordinate whose sign must change is multiplied by $y$, and $(\sigma\otimes\mathrm{id})(y)\cdot(\pm1)\cdot y=\mp1$. So over $E\otimes_F\mathbb A_{F,f}$ the one-dimensional forms $\langle1\rangle$ and $\langle-1\rangle$ are isometric. Over $E$ they are not, because their signs differ at every real place. §6.4.16 reads this step, and it is inherited here.

#### Remarks

**Remark (why positivity at the real places is no counterexample) [Expository].** The computation in the motivation shows that $-1\ne\sigma(x)x$ for $x\in E^\times$. For the same reason $-1$ is not a norm from $E\otimes_F\mathbb R\cong\mathbb C$ at any real place, where $\sigma\otimes\mathrm{id}$ is complex conjugation and $\sigma(z)z=|z|^2$. The theorem is consistent with both facts because $\mathbb A_{F,f}$ omits the real places. The real places still constrain the finite ones. By Hilbert's reciprocity law the quadratic Hilbert symbols satisfy $\prod_v(-1,-d)_v=1$ over all places of $F$ ([Neukirch, *Algebraic Number Theory*, VI, Theorem 8.1, p. 414](https://doi.org/10.1007/978-3-662-03983-0)). For a host $E=F(\omega_d)$, because $[E:F]=2$ and $\omega_d\notin F$, so $(-1,-d)_v=1$ exactly when $-1$ is a norm from $E\otimes_FF_v$ (Neukirch, V, Proposition 3.2(iii), p. 334). At each of the $[F:\mathbb Q]$ real places of the totally real $F$ both entries are negative and the symbol is $-1$ (Serre, III, Theorem 1, p. 20). So the number of finite places where $-1$ is not a local norm is congruent to $[F:\mathbb Q]$ modulo $2$. The theorem makes this number $0$, so $[F:\mathbb Q]$ must be even. It is: $\beta^2=q/d$ with $q\ne d$ primes, so $F$ contains the real quadratic field $\mathbb Q(\beta)$. For $F=\mathbb Q$ the number is odd, and Example C finds the single failing place, $599$. In Examples A and B the two real places of $F_0$ give $(-1)^2=1$, and no finite place fails.

**Remark (no general surjectivity is claimed) [Expository].** The theorem is not the statement that local norms of a CM extension are onto, and that statement is false at ramified places: in Example C, $-1$ is a unit of $\mathbb Z_{599}$ and not a norm. The correct general statement is Milne's: the unit norm is surjective for finite unramified extensions of local fields. Lemma 2 proves only its degree-two case for an explicit unimodular form. A host extension $E/F$ is unramified at every finite place, because at each place one of the orders $\mathcal O_v[\vartheta]$ and $\mathcal O_v[\vartheta_q]$ has unit discriminant. The archive's proof never states this; the record carries unramifiedness as the separate field `unramEF`, which this proof does not use. It uses the two forms directly. The example $\mathbb Q(\sqrt3,i)/\mathbb Q(\sqrt3)$ of §6.4.16 is also unramified at every finite place, so Milne's theorem supplies its finite adelic input. It is not of the two-root form: its quadratic subfields are $\mathbb Q(i)$, $\mathbb Q(\sqrt3)$ and $\mathbb Q(\sqrt{-3})$, so it contains $\sqrt{-p}$ for only one prime, $p=3$, while (U2) needs two. Theorem 6.4.17 does not apply to it.

**Remark (hypotheses not used) [Expository].** The Jacobi clause $(-d/q)=1$ of `HostHyp`, the record's `q_ne_three`, its degree and Galois data, and the field `unramEF` play no role in this proof. Neither does the CM clause beyond (U3). The congruences mod $8$ and $16$ are used only through $4\mid q+1$, $4\mid d+1$ and $q\ne d$. For instance $q=3$ and $d=7$ violate the Jacobi clause, since $(-7/3)=-1$, and `q_ne_three`, yet $\mathbb Q(\sqrt{-3},\sqrt{-7})$ over $\mathbb Q(\sqrt{21})$ satisfies (U1)–(U3), and the proof applies verbatim. Where the archive needs those other clauses lies outside this subsection.

**Remark (comparison with Chapter 11) [Expository].** §§11.4.3.5–11.4.3.6 read a different producer in the same archive, `normIntegerUnits_surjective` for arbitrary unramified local extensions and the restricted-product description `mem_range_ideleNorm_iff` of idelic norms. Here the archive uses neither. It fixes one global basis $1,\vartheta$, solves one explicit equation per place and glues coefficients, not norms. [§11.4.3.5](11-the-window-bound-vwin.md#11435-norms-of-local-units-in-unramified-extensions) · [§11.4.3.6](11-the-window-bound-vwin.md#11436-the-idelic-norm-as-a-restricted-product-from-local-norms-to-one-idele)

**Remark (source boundaries).** Readings are pinned to A2, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, and to Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Proof bodies read for the first time here: all of `Adelic.lean` (lines 18–571), comprising the local completeness, Henselian, residue-field and unit lemmas, `adicInt_exists_norm`, the host identities, `adel_not_both`, `adel_local`, `adel_finite_d`, the choices `adelSv`/`adelTv`, `adelS`/`adelT`, `adel_key`, `adel_hom_key`, `adel_alg` and `exists_adelic_neg_one`; the quadratic section of `UnimodUnramUnique.lean` (lines 10–140); `star_eq_conj` and `emb_star` (`ExampleLayerExistsGenerators.lean:40–53`); and Mathlib's counting proof of `exists_root_sum_quadratic`. Mathlib statements read without proof bodies: `HenselianLocalRing`, `IsAdicComplete.henselianRing`, `FiniteAdeleRing`, `RestrictedProduct` with its one-line `ext`, `Ideal.finite_factors`, `maximalRealSubfield` with `mem_maximalRealSubfield_iff`, `IsCMField.complexEmbedding_complexConj`, `valuation_exists_uniformizer`, `exists_valuation_sub_lt_of_integer`, `denseRange_algebraMap`, `valuedAdicCompletion_eq_valuation'` and `isSquare_of_char_two`. Named but not read: the finiteness of $\mathcal O_F/\mathfrak p_v$ (`Ideal.finiteQuotientOfFreeOfNeBot` or an instance, tried inside `first`) and the tensor-product maps `Algebra.TensorProduct.map`, `includeLeftRingHom` and `includeRight`. The host fields `hyp`, `sqq_sq`, `sqd_sq`, `gal_sqq`, `gal_sqd`, `der.conj_iff` and `Frame.cc` enter as record inputs, read by statement. The construction of the example host `H0` (`D7.hostAx`, `layerExists`) is covered in [§19.3.11](19-published-layer-case-studies-ii.md#19311-the-layer-host-of-the-second-constructor). `hostSpacesOfNorm`, `spacesOfRanks` and `dSpace_congr` are inherited from §6.4.16, with the call and the type of `hy` rechecked here. Several archive proofs try alternative tactic scripts with `first`. Reading the source does not decide which alternative elaborates, and none of this is a Lean kernel check. The ordinary projection identification remains [Open]. [Source register](../sources/SOURCES.md#finite-adelic-norm-minus-one)

#### 6.4.17.1 From adic completeness to a local norm solution

**Motivation.** Lemma 2 of [§6.4.17](#6417-producing-the-finite-adelic-element-of-norm-minus-one) uses a simple-root lift both to factor a split quadratic and to correct one coordinate of a residue norm solution. Lemma 3 supplies the complete local ring $\mathcal O_v$. Between them is the Newton argument in Mathlib's `IsAdicComplete.henselianRing`. Its job is to turn a residue solution and a unit derivative into an exact root. In residue characteristic two the mixed term in the norm can provide the unit derivative even when the derivatives of both square terms vanish in the residue field. [Source register](../sources/SOURCES.md#adic-completeness-and-simple-root-lifting)

The [complete-DVR companion](COMPLETE_DVR_COPRIME_FACTOR_HENSEL_TEXTBOOK_EN.md) lifts two coprime monic residue factors by correcting their coefficients and connects the correction to the Chapter 12 parameter space.

The determinant for the bounded coefficient correction also detects common and repeated roots. [Polynomial resultants and discriminants](06-polynomial-resultants-and-discriminants.md)

**Example A (odd residue characteristic) [Expository].** Let $S=\mathbb Z_3$ and let $\theta$ satisfy $\theta^2+1=0$. The reduction of $X^2+1$ has no root among $0,1,2$, and its discriminant $-4$ is a unit. The order $S[\theta]$ is therefore the ring of integers of the unramified quadratic extension of $\mathbb Q_3$. Conjugation sends $\theta$ to $-\theta$, giving the equation $\operatorname{Nm}(s+t\theta)=s^2+t^2=-1$. The pair $(1,1)$ solves it modulo $3$. The first partial derivative is $2s$, a unit at $s=1$, so fix $t=1$ and put $f(X)=X^2+2$. At $1$, $f(1)=3$ and $f'(1)=2$. Modulo $9$ the correction $1+3k$ must satisfy $1+2k\equiv0\bmod 3$, so the corrected value is $4$. Since $f(4)=18$ and $f'(4)=8$, the next correction $4+9k$ requires $2+8k\equiv0\bmod 9$, giving $22\bmod 81$. Indeed $f(22)=486=6\cdot81$. At each stage the derivative stays congruent to $2\bmod 3$, and the lemma below produces the unique $s\equiv1\bmod 3$ satisfying $s^2+2=0$. The element $s+\theta$ then has norm $-1$.

**Example B (residue characteristic two) [Expository].** Let $S=\mathbb Z_2$, with $\theta^2-\theta+1=0$. The polynomial has value $1$ at both residue classes, and the discriminant is the unit $-3$. Thus $S[\theta]$ is the ring of integers of the unramified quadratic extension of $\mathbb Q_2$. Conjugation sends $\theta$ to $1-\theta$, so $\operatorname{Nm}(s+t\theta)=s^2+st+t^2$. At $(1,0)$ this is $-1$ modulo $2$. The partial derivatives there are $2$ and $1$. Fix $s=1$ and solve $f(t)=t^2+t+2=0$. At $0$ the value is $2$ and the derivative is $1$, giving $t\equiv2\bmod 4$. At $2$, $f(2)=8$ and $f'(2)=5$. The correction $2+4k$ must satisfy $2+5k\equiv0\bmod 4$, giving $10\bmod 16$. Indeed $f(10)=112=7\cdot16$. The derivative is odd at every subsequent iterate and the unique even root $t$ gives $\operatorname{Nm}(1+t\theta)=-1$. The choice of coordinate uses precisely the unit contributed by the mixed term.

**Definitions.** Let $S$ be a commutative ring and $I$ an ideal. In the ring case, Mathlib's `IsPrecomplete I S` says that if $c_n-c_m\in I^m$ whenever $n\ge m$, then there is $a\in S$ with $a-c_n\in I^n$ for every $n$. Its `IsHausdorff I S` says $\bigcap_{n\ge0}I^n=0$. Together these are `IsAdicComplete I S`. For a local ring $(S,\mathfrak m)$, write $k=S/\mathfrak m$ and use a bar for reduction. A simple root $\bar a_0$ of $\bar f$ satisfies $\bar f(\bar a_0)=0$ and $\bar f'(\bar a_0)\ne0$. This is equivalent to $f(a_0)\in\mathfrak m$ and $f'(a_0)\in S^\times$ for any representative $a_0$. The equivalence uses that reduction commutes with evaluation and formal differentiation and that units in a local ring are the elements outside its maximal ideal. [Source register](../sources/SOURCES.md#adic-completeness-and-simple-root-lifting)

**Lemma (simple-root lifting) [Lean, read].** Suppose $S$ is $I$-adically complete in the preceding sense. If $f(a_0)\in I$ and the image of $f'(a_0)$ in $S/I$ is a unit, there is a unique root $a$ of $f$ in $a_0+I$. In particular, a separated, $\mathfrak m$-adically complete local ring lifts every simple residue root. The existence field of Mathlib's `HenselianRing` takes $f$ monic. The Newton argument below also works for arbitrary $f\in S[X]$. The local uniqueness statement is a separate Mathlib theorem, and the same proof applies to ideals in the Jacobson radical.

*Proof.* First, $I\subseteq\operatorname{Jac}(S)$. For $x\in I$ and $y\in S$, the partial sums $u_n=\sum_{i=0}^{n-1}(xy)^i$ satisfy $u_n-u_m\in I^m$ for $n\ge m$. Precompleteness gives $u\equiv u_n\bmod I^n$. The identity $(1-xy)u_n=1-(xy)^n$ gives $(1-xy)u-1\in I^n$ for all $n$, so separation gives $(1-xy)u=1$. This is the Jacobson criterion. If an element $b$ is a unit modulo $I$, lift an inverse to $v$. Then $bv=1-i$ with $i\in I$, and $1-i$ is a unit by the criterion. Thus $b$ is a unit.

Set $c_0=a_0$ and define
$$
h_n=-f(c_n)f'(c_n)^{-1},\qquad c_{n+1}=c_n+h_n.
$$
Inductively $c_n\equiv a_0\bmod I$. Indeed, this congruence gives $f(c_n)\in I$ and gives $f'(c_n)$ the same unit residue as $f'(a_0)$, so $h_n$ is defined and lies in $I$. For every $x,h\in S$, expansion of each monomial in $f(x+h)$ gives
$$
f(x+h)=f(x)+f'(x)h+h^2B(x,h)
$$
for a polynomial $B$ over $S$. This formula requires no division by factorials. At the Newton step the first two terms cancel. If $f(c_n)\in I^{n+1}$, then $h_n\in I^{n+1}$ and $f(c_{n+1})\in I^{2n+2}\subseteq I^{n+2}$. The initial hypothesis starts the induction. This is the indexing used in Mathlib. The same calculation gives the stronger estimate $f(c_n)\in I^{2^n}$ which explains the choice to square the precision in the examples. The integer representatives there implement the same Newton correction modulo the new precision.

Summing corrections gives $c_n-c_m\in I^m$ when $n\ge m$. Precompleteness gives $a\equiv c_n\bmod I^n$ for every $n$. Evaluation respects each of these congruences, so $f(a)\equiv f(c_n)\equiv0\bmod I^n$. Separation gives $f(a)=0$, and the congruence at $n=1$ gives $a\equiv a_0\bmod I$. The argument uses existence of the adic limit and separation to turn the limiting congruences into equality.

If $b$ is another root with $w=b-a\in I$, the Taylor identity gives $0=w(f'(a)+wB(a,w))$. The second factor has the same unit image modulo $I$ as $f'(a_0)$, so it is invertible and $w=0$. In a local ring this uniqueness argument needs only that $w\in\mathfrak m$ and $f'(a)$ is a unit, even if no completeness assumption is available. $\square$ [Source register](../sources/SOURCES.md#adic-completeness-and-simple-root-lifting)

**Lemma (the two coordinates in the archive) [Lean, read].** Write $Q(s,t)=s^2+Tst+Nt^2$, $D=T^2-4N$, and let $u$ be the target unit. In a complete local ring $S$, assume $D$ is a unit. A residue root of $X^2+\bar T X+\bar N$ gives the split solution described below. In the absence of a residue root, any pair with $\bar Q(a,b)=\bar u$ gives an exact solution in its residue class by lifting one coordinate.

*Proof.* In the split case, if $r_0$ represents a residue root of $g(X)=X^2+TX+N$, then $(2r_0+T)^2=D+4g(r_0)$. Thus $g'(r_0)$ is a unit and the first lemma yields $r$ with $g(r)=0$. Put $t=(u-1)/(2r+T)$ and $s=1+rt$. Expansion gives $Q(s,t)=1+(2r+T)t+g(r)t^2=u$.

For the other case, the absence of a residue root gives $\bar N\ne0$, since a zero constant term would give the root $0$. Choose lifts $s_0,t_0$ of $a,b$. The residue gradient of $Q$ is obtained by applying the following matrix to $(a,b)^{\mathsf T}$
$$
\begin{pmatrix}2&\bar T\\ \bar T&2\bar N\end{pmatrix}.
$$
Its determinant is $-\bar D\ne0$. Therefore simultaneous vanishing would give $(a,b)=(0,0)$, impossible because $\bar Q(a,b)=\bar u\ne0$. In characteristic two this matrix has zero diagonal and unit off-diagonal entries, so the same argument applies. If $2s_0+Tt_0$ is a unit, the archive fixes $t_0$ and lifts the root $s_0$ of the monic polynomial $X^2+Tt_0 X+Nt_0^2-u$ modulo $\mathfrak m$. Otherwise $Ts_0+2Nt_0$ is a unit. Since $N$ is a unit, the archive fixes $s_0$ and applies the same monic lifting lemma to $X^2+(T/N)s_0X+(s_0^2-u)/N$ at $t_0$. Its value is $(Q(s_0,t_0)-u)/N$ and its derivative is $(Ts_0+2Nt_0)/N$. Multiplying the resulting equation by $N$ gives $Q(s_0,t)=u$. Uniqueness holds for the lifted coordinate with the other coordinate fixed and the residue class prescribed. $\square$ [Source register](../sources/SOURCES.md#adic-completeness-and-simple-root-lifting)

**Remarks.** For `adicInt_exists_norm` take $S=\mathcal O_v$ and $u=-1$. The completeness proof in §6.4.17 identifies congruence modulo $\mathfrak m_v^n$ with a valuation bound, takes a Cauchy limit in the complete field $F_v$, and uses closed valuation balls to keep the limit in the required congruence classes. The local instance maps the derivative unit to the quotient and invokes the general complete-ring instance. Finiteness of the residue field supplies the residue pair in the nonsplit branch by the preceding subsection's finite-field lemma. The hypothesis that the integral discriminant avoids the place makes $D$ a unit in $\mathcal O_v$, and $-1$ is always a unit. With $T=1$ the host uses $N=(d+1)/4$ where $d$ avoids $v$, and $N=(q+1)/4$ where $d$ lies in $v$. Thus the discriminants are $-d$ and $-q$ respectively. At the latter places §6.4.17 changes coordinates back to the $d$-form. This describes the full use of simple-root lifting before the restricted-product construction. The resulting finite adelic element supplies the norm witness `hy` of `spacesOfRanks` through `hostSpacesOfNorm`. [Norm assembly and its consumer](#6417-producing-the-finite-adelic-element-of-norm-minus-one) [Source register](../sources/SOURCES.md#adic-completeness-and-simple-root-lifting)

**Remarks on the examples.** In each quadratic example, irreducibility of the reduction implies irreducibility over $\mathbb Q_p$ by the monic factor criterion over $\mathbb Z_p$. In the resulting degree-two local extension the integral element $\theta$ generates a degree-two subfield in the residue field. The residue degree is therefore two and the ramification index is one. The order $\mathbb Z_p[\theta]$ is the full integer ring because the basis $1,\theta$ has unit discriminant, so the square of any index into a larger order must also be a unit. In the odd example the polynomial for the algebra has trace coefficient zero, while in the even example it has trace coefficient one. Both are local instances of the same quadratic norm solver.

**Failure without a unit derivative [Expository].** In $\mathbb Z_2$, the ramified quadratic $\mathbb Q_2(i)$ has norm form $s^2+t^2$. At $(1,0)$ its value is $-1$ modulo $2$, and both partial derivatives vanish modulo $2$. For all $s,t\in\mathbb Z_2$, each square is $0$ or $1$ modulo $4$, so their sum cannot be $-1\equiv3\bmod4$. Here the discriminant $-4$ is a nonunit. Even the frozen polynomial $X^2+1$ has a residue root and no integral lift. This shows why a mere residue solution cannot replace the simple-root input.

**Classical comparison [Paper].** Serre's Newton lemma over $\mathbb Z_p$ allows derivative valuation $k$ when the starting precision $n$ satisfies $2k<n$. Theorem 1 freezes all but one coordinate, and Corollary 1 takes $k=0$, $n=1$ to give simple-root lifting. Corollary 2 uses an invertible symmetric matrix in odd residue characteristic. Here the gradient matrix of the integral norm form supplies the invertibility directly, including in residue characteristic two. [Serre, *A Course in Arithmetic*, II §2.2, pp. 14–15](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Serre-Course.pdf)

**Reading boundary.** The fixed Mathlib proof bodies for the Newton iteration, the Jacobson inclusion, the Taylor formulas and local uniqueness were read at source level. The finite-field counting and the adele assembly retain their readings from §6.4.17. The deeper host construction through `D7.hostAx` and `layerExists`, including `H0`, is supplied in [§19.3.11](19-published-layer-case-studies-ii.md#19311-the-layer-host-of-the-second-constructor). The ordinary projection identification remains [Open]. The 7-adic example in [§6.4.23](#local-record-inertia-polynomial) uses simple-root lifting to construct an inertia action. [Source register](../sources/SOURCES.md#adic-completeness-and-simple-root-lifting)

---

<a id="crystalline-tensor-and-lines"></a>

### 6.4.18 Tensor injectivity and stable lines in the crystalline period ring

#### Motivation

Two facts about $B_{\mathrm{cris}}$ enter the comparison of fixed spaces built by `IsSstAtOfIsCrysAt` ([§6.4.29](#crystalline-to-semistable)). An algebraic scalar that is a ratio of crystalline periods must be unramified. A nonzero crystalline period spanning a Galois-stable rational line must be invertible in the original ring. The first fact concerns the intersection of two fields inside $B_{\mathrm{dR}}$. The second detects fixed periods by their nonzero residues after a filtration shift. [Source register](../sources/SOURCES.md#crystalline-tensor-and-lines-source)

#### Examples: two quadratic calculations

**A ramified quadratic orbit.** Let $F=\mathbb Q_5$ and $s^2=5$. The polynomial $X^2-5$ is Eisenstein. Both branches have absolute value $5^{-1/2}$, so they lie outside the maximal unramified field $U$ of $\overline F$. Write $\tau$ for the nonidentity element of $\operatorname{Gal}(F(s)/F)$. In the coefficient-field model $F(s)$ with the action of $G_F$ through this quotient, $G_{F(s)}$ fixes $b=2+s$, and the two coset representatives give
$$
P=b\,\tau(b)=(2+s)(2-s)=4-5=-1,\qquad b^{-1}=-(2-s).
$$
The $s$-terms cancel and the product is a nonzero fixed scalar. On the line $Fs$ the two branches give $s(-s)=-5$, so the individual sign disappears and the inverse recovered from the product is $s/5$.

**An inertia sign and a Frobenius twist.** Keep $F$ and $s$ as above. Let $a^2=2$ and choose $r$ with $r^2=a$. The polynomial $X^2-2$ is irreducible over $\mathbb F_5$. In $\mathbb F_{25}$ the residue $\bar a$ has order eight since $\bar a^4=-1$ and $\bar a^8=1$. A square in $\mathbb F_{25}^{\times}$ has order dividing twelve, so $X^2-\bar a$ is irreducible there. By Hensel lifting, $E_4=F(r)$ is unramified of degree four. Write $i\in F$ for the root of $i^2=-1$ with $i\equiv2\bmod 5$. Arithmetic Frobenius on $E_4$ takes $r$ to $ir$: the four roots of $X^4-2$ have distinct residues and $\bar r^5=2\bar r$. It therefore takes $a$ to $-a$.

Use $E=E_4(s)$ as the coefficient-field model with trivial filtration degree on its nonzero scalars. The ramified quadratic and the unramified quartic have trivial intersection and are linearly disjoint, since both are Galois. In the quotient on $E$, inertia is generated by $\tau$ with $\tau(s)=-s$, $\tau(r)=r$. Choose the Frobenius lift $\mathcal F$ fixing $s$ and sending $r$ to $ir$. On $b=sr$ the multipliers are $-1$ on $\tau$ and $i$ on $\mathcal F$. Taking $N=2$ gives $b^2=5a$, fixed by inertia and with Frobenius multiplier $-1$. In $W(\mathbb F_{25})$ let $w=a$ be the Hensel lift of $\bar a$ solving $X^2=2$. Witt Frobenius takes the lift to $-a$ by reduction and uniqueness. Thus the unramified unit $w$ has the inverse multiplier $-1$, and
$$
b^2w=10,\qquad b\,(ba/10)=1.
$$
The Witt unit maps into $A_{\inf}$ in the period construction. The ramified scalar $sr$ has absolute value $5^{-1/2}$. The calculation models the inertia and Frobenius cancellation, with crystalline membership governed by the intersection criterion below.

#### Definitions and statements

Fix a prime $\ell$, let $F=\mathbb Q_\ell$, $\Omega=\overline F$, and let $U=F^{\mathrm{ur}}\subset\Omega$ be the algebraic maximal unramified extension. For each finite intermediate field $K/F$ put $K_0=K\cap U$, $G_K=\operatorname{Gal}(\Omega/K)$ and $I=\operatorname{Gal}(\Omega/U)$. In the archive $U$ is generated by the roots of unity of order prime to $\ell$. Write $A=A_{\mathrm{cris}}$, $B=B_{\mathrm{cris}}$, $D^+=B_{\mathrm{dR}}^+$ and $D=B_{\mathrm{dR}}$. For a fixed `Core` record the maps used here are
$$
j:A\longrightarrow D^+,\quad d:D^+\longrightarrow D,\quad
\iota:B\longrightarrow D,\quad o:\Omega\longrightarrow D^+,\quad
o_D=d\circ o,\quad u:U\longrightarrow B.
$$
They satisfy $\iota u=o_D|_U$ and $d j=\iota j_B$ for the structural map $j_B:A\to B$. Put $q_B=u|_F$ and write $a_B:A_{\inf}\to B$, $a_D:A_{\inf}\to D^+$ for the compatible structural maps. Use $\theta:D^+\to\mathbb C_\ell$ for the residue map, $\varphi_A$ for Witt Frobenius on $A_{\inf}$, and $t_B=j_B(t)$ for the cyclotomic period. We use the period-ring action and embedding laws, including injectivity of $j,d,\iota$, and $g(t_B)=q_B(\chi(g))t_B$ for the cyclotomic character $\chi$. The residue map is equivariant and sends $o(x)$ to the image of $x$ in $\mathbb C_\ell$. The linked source register identifies the inputs.

**Theorem [Lean, read].** Fix any prime $\ell$ and any `Core` record. Then the following hold.

1. The multiplication map
   $$
   \Omega\otimes_U B\longrightarrow D,\qquad x\otimes b\longmapsto o_D(x)\iota(b)
   $$
   is injective (`Core.TensorInj`).
2. For every finite $K/F$ in $\Omega$ and every $b\in B$ with $b\ne0$, if for every $g\in G_K$ there exists $x_g\in F$ with $g(b)=q_B(x_g)b$, then $b\in B^\times$ (`Core.Regular`).

In Brinon–Conrad's terminology, regularity also includes the fixed-fraction-field identity.

#### Lemma 1. The norm of an algebraic ratio

**Lemma [Lean, read].** Normalize the absolute value on $\Omega$ by $|\ell|=\ell^{-1}$. If $a,b\in A$, $b\ne0$, $x\in\Omega^\times$, and $j(a)=o(x)j(b)$, then $|x|=\ell^k$ for some $k\in\mathbb Z$.

**Proof.** The input `exists_gauss_norm_extension_acris` [Lean] gives, for every $r\in[\ell^{-1},1)$, a multiplicative ultrametric function $N_r:A\to[0,1]$, invariant under negation, with the Gauss formula $N_r(\sum_{j\ge0}\ell^j[\xi_j])=\sup_{j\ge0}|\xi_j^\sharp|r^j$ on $A_{\inf}$. Here $[\xi_j]$ is the Teichmüller lift and $\xi_j^\sharp$ is its untilt. In ordinary Witt coordinates $c_j$, the same coefficient is $|c_j^\sharp|^{1/\ell^j}$ since $c_j=\xi_j^{\ell^j}$ over the perfect tilt. In particular $N_r(\ell)=r$ since in Witt coordinates $\ell$ has the sole nonzero coordinate $1$ at index one. Multiplicativity then gives $N_r(1)=1$ and $N_r(0)=0$. For any such family and any nonzero $f\in A$, `acris_norm_of_nonzero` [Lean] ensures the endpoint norm $N_{\ell^{-1}}(f)$ is positive. For any $f$ positive at this endpoint, `acris_gauss_norm_eventually_monomial` [Lean] gives $N_r(f)=c_f r^{k_f}$ with $c_f>0$, $k_f\in\mathbb Z$, on an open interval immediately above $\ell^{-1}$. The interval can depend on $f$. The proofs of the two estimates are in [§6.4.19](#acris-gauss-slope). The existence input is proved in [§6.4.20](#acris-gauss-extension).

Suppose $j(f)=o(y)j(h)$ and $|y|\le1$. All conjugates of $y$ over $F$ have the same absolute value by uniqueness of the extension of the absolute value. Its monic minimal polynomial has coefficients in $\mathbb Z_\ell$. If its degree is $d_0$, multiply its equation by $j(h)^{d_0}$ and use injectivity of $j$ to obtain
$$
f^{d_0}+\sum_{i<d_0}c_i f^i h^{d_0-i}=0
$$
in $A$, with $c_i$ the structural images of the integral coefficients. If $N_r(f)>N_r(h)$, every summand has norm strictly below $N_r(f)^{d_0}$ because $N_r(c_i)\le1$ and $d_0-i>0$. The ultrametric inequality contradicts the equation. Thus $N_r(f)\le N_r(h)$. For $|y|=1$, use the equation with $y^{-1}$ and the roles reversed to obtain equality.

The product of the conjugates of $x$ gives $|x|^e=\ell^s$ for $e=[F(x):F]>0$ and $s\in\mathbb Z$, since the constant minimal-polynomial coefficient is nonzero. Choose $m,n\ge0$ with $s=m-n$. Then $y=x^e\ell^m/\ell^n$ has $|y|=1$ and relates $f=a^e\ell^m$ to $h=b^e\ell^n$ as above. Both $a,b$ are nonzero by the original equation and injectivity. Choose one Gauss family and use it for both elements. On the intersection of their monomial intervals we obtain
$$
c_a^e r^{e k_a+m}=c_b^e r^{e k_b+n}.
$$
Dividing the equalities at two distinct positive radii forces $e k_a+m=e k_b+n$. Hence $s=e(k_b-k_a)$ and $|x|=\ell^{k_b-k_a}$. This proves `GaussCore.norm_eq_zpow` using the extended absolute value. The group product below is a separate norm operation.

#### Lemma 2. The pullback field and the tensor

**Lemma [Lean, read].** For a finite subextension $L/F$ of $\Omega/F$, if every $z\in L^\times$ has $|z|\in\ell^{\mathbb Z}$, then $L\subset U$.

**Proof.** Set $R=\mathcal O_L$. Every element of the maximal ideal has absolute value at most $\ell^{-1}$, so that ideal is exactly $\ell R$. If the residue field has size $q$, the derivative of $X^q-X$ is $-1$ in that field. Hensel's lemma lifts each residue class to a root in the complete ring $R$. Each nonzero root is a $(q-1)$-st root of unity, with $\ell\nmid q-1$, and belongs to $U$. The $\mathbb Z_\ell$-module $M=R\cap U$ consequently satisfies $R=M+\ell R$. The finite $\mathbb Z_\ell$-module $R/M$ equals $\ell(R/M)$ and vanishes by Nakayama's lemma. Taking fractions gives $L\subset U$. This proves `UnramValue.le_Kur_of_norm` using the finite complete DVR and residue-field facts. The hypothesis concerns every nonzero element of $L$. For example, $1+s$ has absolute value one, while its difference with $1$ has absolute value $5^{-1/2}$.

**Proof of tensor injectivity.** The localization result `bcris_eq_acris_localization_periodT_alt` [Lean] supplies $B=A[t^{-1}]$ in the concrete form $t_B^h b=j_B(a)$ for some $h\ge0$ and $a\in A$ for each $b\in B$. The denominator $d j(t^h)$ is nonzero because $t_B$ is a unit and $\iota$ is injective. Let $L_B$ be the field generated by $d j(A)$ in $D$. Fractions of a subring of a field form a field, so every element of $L_B$ is such a fraction. The denominator equation puts $\iota(B)$ inside $L_B$, and $d j(A)\subset\iota(B)$ gives $L_B=\operatorname{Frac}(\iota(B))$.

Let $L'=o_D^{-1}(L_B)$. The identity $\iota u=o_D|_U$ gives $U\subset L'$. For any $y\in L'$, the finite extension $F(y)$ is contained in $L'$. For each $0\ne z\in F(y)$ choose a fraction $o_D(z)=d j(a)/d j(b)$ with $d j(b)\ne0$. Multiplying out and using injectivity of $d$ gives $j(a)=o(z)j(b)$ in $D^+$. Lemma 1 gives $|z|\in\ell^{\mathbb Z}$. Applying the preceding lemma to $F(y)$ gives $y\in U$. We have proved $o_D(\Omega)\cap L_B=o_D(U)$.

Start with a finite $U$-linearly independent family $(x_j)$ in $\Omega$. It lies in a finite separable extension $U(\alpha)/U$ by the primitive element theorem. Identify $U,\Omega$ with their images in $D$. The minimal polynomial $P$ of $\alpha$ over $U$ splits in $\Omega$. Its monic minimal polynomial $Q$ over $L_B$ divides $P$ in $L_B[X]$. All roots of $Q$ therefore belong to $\Omega$, so its coefficients belong to $L_B\cap\Omega=U$ by the elementary symmetric formulas. Since $Q(\alpha)=0$, the degrees coincide. The power basis of $U(\alpha)$ stays independent over $L_B$. In that basis the coordinate matrix of $(x_j)$ has full column rank over $U$. A nonzero maximal minor stays nonzero over $L_B$, so $(x_j)$ stays independent there. This is the `GaloisLinearDisjoint` argument.

Given a tensor, combine its finitely many left factors in a basis $(x_j)$ of their span, writing it as $\sum_j x_j\otimes b_j$. If its image is zero, independence over $L_B$ gives $\iota(b_j)=0$ for every $j$, hence $b_j=0$. Conversely, for an independent family $(x_j)$ a zero tensor forces all $b_j=0$ by applying the coordinate functionals on its span, extended to $\Omega$. The empty family has no coefficients. This identifies the tensor assertion with the finite-sum statement of Core.TensorInj.

#### Lemma 3. Passing from finite index to the full group

**Lemma [Lean, read].** Let $S$ be a commutative domain with a group $G$ acting by $F$-algebra automorphisms. Suppose every nonzero element spanning a $G$-stable $F$-line is a unit. For every subgroup $H$ of finite index in $G$, every nonzero element $b$ spanning an $H$-stable $F$-line is also a unit.

**Proof.** For $h\in H$ write $h(b)=\lambda(h)b$ with $\lambda(h)\in F^\times$, since $h$ is an automorphism. Choose representatives $s_q$ of the left cosets $q\in G/H$. The finite product $P=\prod_q s_q(b)$ is nonzero by the domain hypothesis. For each $g\in G$ there is a unique $h(g,q)\in H$ with $g s_q=s_{gq}h(g,q)$. As the action fixes $F$,
$$
g(P)=\left(\prod_q\lambda(h(g,q))\right)\prod_q s_{gq}(b)
     =\left(\prod_q\lambda(h(g,q))\right)P.
$$
Left multiplication permutes the cosets, including when $H$ is nonnormal. By hypothesis $P$ is a unit. Multiplication of the other factors by $P^{-1}$ gives the inverse of each factor. Applying the inverse automorphism of the representative of the identity coset gives $b\in S^\times$. In `regular_of_full` the index $[G_F:G_K]=[K:F]$ is finite and $B$ is a domain via $\iota:B\hookrightarrow D$.

#### Proof of the full-group unit clause

**Normalize the period.** The filtration input `bcris_exists_tPow_mul_theta_ne_zero` [Lean] gives, for each $0\ne b\in B$, nonnegative integers $m,n$, $b'\in B$ and $y\in D^+$ with
$$
b\,t_B^m=t_B^n b',\qquad \iota(b')=d(y),\qquad \theta(y)\ne0.
$$
Geometrically, $t_B$ maps to a uniformizer of $D^+$ and the operation shifts the exact filtration degree of $\iota(b)$ to zero. If the degree is $k\in\mathbb Z$, multiplication by $t_B^{-k}$ has this effect, with $m-n=-k$. The input supplies this statement in the archive's ring interfaces. Apply $g$ to the displayed equation and use $g(b)=q_B(x_g)b$, then cancel $t_B^n$ and $\chi(g)^n$ to obtain
$$
g(b')=q_B\!\left(x_g\chi(g)^m\chi(g)^{-n}\right)b'.
$$
The normalized element spans a full-group rational line. It suffices to invert $b'$ because $t_B$ is a unit.

**Trivialize inertia and Frobenius on the residue.** Rename the normalized element $v$ and write $\rho=\theta(y)\ne0$. Whenever $g(v)=q_B(\alpha_g)v$ with $\alpha_g\in F$, equivariance of $d,\iota$, injectivity of $d$ and application of $\theta$ give $g(\rho)=\alpha_g\rho$. The stable-line character theorem `exists_unitCharacter_of_galoisStable_line_cLTate` [Lean] supplies a homomorphism $\eta:G_F\to\mathbb Z_\ell^\times$ with $g(\rho)=\eta(g)\rho$. Its multiplier is unique by cancellation. The inertia theorem `tate_character_finite_on_inertia_of_eigenvector` [Lean] supplies one $N>0$ with $\eta(h)^N=1$ for every $h\in I$. This input applies to nonzero eigenvectors in $\mathbb C_\ell$. In the classical setting continuity of the character follows from $g\mapsto g(\rho)/\rho$, and the isometric action makes its values units.

Choose an arithmetic Frobenius lift $\mathcal F\in G_F$. It extends the arithmetic Frobenius on $U$ and raises prime-to-$\ell$ roots of unity to the $\ell$-th power. Set $\mu=\eta(\mathcal F)^{-N}\in\mathbb Z_\ell^\times$. The unramified Frobenius-period input `exists_unramified_period_ainf_unit` [Lean] supplies $w\in A_{\inf}^\times$ such that
$$
h(w)=w\quad(h\in I),\qquad \mathcal F(w)=\mu w,\qquad
\varphi_A(w)=\mu w.
$$
Put $z=v^N a_B(w)$ and $y_z=y^N a_D(w)$. The structural maps give $\iota(z)=d(y_z)$. Its residue $R=\rho^N\theta(a_D(w))$ is nonzero since $\rho\ne0$ and unital ring maps send units to units. Inertia fixes $R$, and the multiplier of $\mathcal F$ on $R$ is $\eta(\mathcal F)^N\mu=1$. The input `fixed_of_fixed_inertia_of_fixed_frobenius` [Lean] gives $g(R)=R$ for all $g\in G_F$. The classical argument uses the closed stabilizer of $R$ and the density of the subgroup generated by inertia and an arithmetic Frobenius lift.

**Lift the fixed residue and descend the unit.** The input `ainf_frobenius_unit_eigenvector_galois_line` [Lean] gives, for each $g$, some $z_g\in\mathbb Z_\ell$ with $g(a_B(w))=q_B(z_g)a_B(w)$. This step uses the Witt Frobenius equation. Consequently $g(z)=q_B(\alpha_g^N z_g)z$. Applying the residue calculation again gives $R=\alpha_g^N z_g R$. Since $R\ne0$ and $F\hookrightarrow\mathbb C_\ell$ is injective, $\alpha_g^N z_g=1$ in $F$. Thus $g(z)=z$ in $B$.

The crystalline fixed-ring input `galoisInvariants_Bcris_eq_maxUnramified` [Lean] gives $B^{G_K}=u(K\cap U)$, with the inclusion of fixed scalars from equivariance of $u$. Here $K=F$, so $z=q_B(c)$ for some $c\in F$. Nonzero residue gives $c\ne0$. Thus $z$ is a unit with inverse $q_B(c^{-1})$, and $v^{N-1}a_B(w)q_B(c^{-1})$ is an inverse of $v$. Undoing the shift gives $b\in B^\times$. Lemma 3 gives the result for all finite $K/F$. This proves core_regular.

#### Remarks, witnesses and sharp hypotheses

**Actual objects.** For each prime $\ell$ the archive supplies a `Core` record by `nonempty_core` [Lean]. A genuine crystalline line is $F t_B^{-2}$ with multiplier $\chi^{-2}$. Its normalization takes $(m,n)=(2,0)$ with normalized element $1$ and residue $1$. At $\ell=5$ the actual cyclotomic action also realizes a sign in the quadratic coset product. The action on fifth roots surjects onto $(\mathbb Z/5\mathbb Z)^\times$ since $\Phi_5(1+X)$ is Eisenstein. Let $K$ be the quadratic subfield of $F(\zeta_5)$ fixed by the squares in this quotient. It is totally ramified because $F(\zeta_5)/F$ is totally ramified. The full cyclotomic character surjects onto $\mathbb Z_5^\times$: for each $j\ge1$, $\Phi_{5^j}(1+X)$ is Eisenstein, and the inverse limit of these finite quotients is $\mathbb Z_5^\times$. Choose $g$ with $\chi(g)=i$. Its reduction $2$ is a nonsquare, so $1,g$ represent the two cosets of $G_K$. For $b=t_B^2$ one has $g(b)=-t_B^2$ and $b\,g(b)=-t_B^4$, so the product gives the inverse $t_B^{-2}$. At $\ell=5$, the period $u(a)t_B^{-2}$ with $a^2=2$ as above normalizes to $u(a)$, of unramified sign, and twisting by $w=a$ with $N=1$ gives the fixed scalar $2$. Its inverse is $t_B^2u(a)/2$. The unramified Witt lift maps to $u(a)$ in $B$: their images solve $X^2=2$ in $D^+$ and have the same residue $a$, so the roots agree. The other root has residue $-a$. In the latter example the inertia action before the shift comes from the cyclotomic character, and the normalized residue has trivial inertia. The quadratic inertia sign on a normalized residue was calculated above in a coefficient-field model.

For the actual ring at $\ell=5$, take the same scalar $s$ and the unramified unit $u(a)$ from the examples. The tensor $s\otimes u(a)$ is nonzero, and its image cannot coincide with the image of $1\otimes c$ for any $c\in B$. Indeed, $1,s$ are independent over $U$, and the coefficient of $s$ in the difference is the nonzero unit $u(a)$.

**Finite-base-change specialization.** Over $K/F$ the tensor assertion gives $K\otimes_{K_0}B\hookrightarrow D$. To see this, let $\alpha$ generate $K/K_0$. Its minimal polynomial over $U$ divides its minimal polynomial over $K_0$. The coefficients of the divisor lie in a finite unramified extension $U_0/F$ containing $K_0$. The extension $K/K_0$ is totally ramified and $U_0/K_0$ is unramified. Indeed a uniformizer of $K$ generates $K/K_0$, because its value generates the full value group, and its minimal polynomial is Eisenstein over $K_0$. That polynomial remains Eisenstein over $U_0$, so $[KU_0:U_0]=[K:K_0]$. This forces equality of the two minimal polynomials of $\alpha$ and proves that any $K_0$-basis of $K$ remains independent over $U$. Apply the tensor statement to that basis.

Fontaine gave the classical finite-base-change statement in Exposé II, §4.1.3. Brinon–Conrad, Theorem 9.1.5, note a gap in the cited argument when $K$ is ramified and state injectivity together with an associated-graded comparison. The proof here uses the Gauss norm of the archive. Brinon–Conrad's Proposition 9.1.6 also shifts the filtration degree and uses finite inertia from the Tate–Sen theorem, then lifts an algebraic residue and uses scalar-extension injectivity to prove invertibility. The archive proof above uses the Frobenius twist and fixed-ring input. [Classical references](../sources/SOURCES.md#crystalline-tensor-and-lines-source)

**Dropping the absolute-value condition.** Take $D=\Omega$, $o_D$ the identity and $B=U(s)$ with $s^2=5$ as above. Set $A=\mathcal O_{U(s)}$, the valuation ring for the extended absolute value, and invert $t=5$. Each element of $U(s)$ can be multiplied by a nonnegative power of $5$ to enter $A$, so $B=A[1/t]$. All embeddings and the unramified inclusion are literal. The pullback contains $s$ and fails the norm condition on the ratio $s/1$. In the tensor product over $U$, the element
$$
s\otimes 1-1\otimes s
$$
is nonzero since $(1,s)$ is $U$-independent and its two coefficients are $-s,1$. Its product image is zero. The proved intersection identity excludes $s$ and $sr$ from the genuine crystalline fraction field.

**Dropping the domain or finite-index condition.** With $S=F\times F$ and $G$ of order two swapping the factors, every nonzero $G$-eigenvector over $F$ is a nonzero multiple of $(1,1)$ or $(1,-1)$, and thus a unit. For $H=\{1\}$, $(1,0)$ lies on a stable line and is a nonunit. Its product with its conjugate is zero. For a domain counterexample at infinite index take $S=F[X_j:j\in\mathbb Z]$, $G=\mathbb Z$ shifting the indices, and $H=\{0\}$. The finite set of indices on which a polynomial depends would have to be shift-invariant for a stable line. It must be empty, so the full-group nonzero eigenvectors are constants and units. The element $X_0$ gives the strict failure for $H$.

**Consumers.** The assembly in `FontaineBcrisHolds.lean:19–22` passes the tensor proof to bcris_regular_of_tensorInj. The function in `BcrisRegularOfTensorInj.lean:136–137` ignores that argument and returns core_regular. At the next layer, `fracInv` applies tensor independence to $(1,c)$ to force the de Rham scalar ratio $c$ into $K_0$ via the `Fits` transport. The `lineUnit` proof uses `Core.Regular` and transports the unit through the tied crystalline ring equivalence. The `stRegular` proof uses the two results in its fixed-ratio and stable-line clauses respectively. The rank bound `finrank_Dst_le` in `IsSstAtOfIsCrysAt.lean:29–40` ([§6.4.29](#crystalline-to-semistable)) consumes the domain and fixed-ratio clauses. These calls concern the supplied local model. The residue character results, Frobenius-unit constructions, fixed-ring theorem, full model supply and general period comparison, including `PcRes.main`, retain their named [Lean] interfaces. [Source register](../sources/SOURCES.md#crystalline-tensor-and-lines-source)

[Chapter 6 module links](#crystalline-period-module) · [Finite adelic norm (§6.4.17)](#6417-producing-the-finite-adelic-element-of-norm-minus-one) · [Endpoint slope (§6.4.19)](#acris-gauss-slope)

---

<a id="acris-gauss-slope"></a>

### 6.4.19 Gauss norms on crystalline periods near the lower endpoint

#### Motivation

The algebraic-ratio criterion used in [§6.4.18](#crystalline-tensor-and-lines) extracts an integer from a family of real-valued functions on the integral crystalline ring. The parameter is an auxiliary radius $r$. The two inputs needed for that extraction are positivity at $r=\ell^{-1}$ and an exact monomial law just to its right. On a Witt vector the law is a statement about competing terms. On a completed crystalline period it requires an approximation and, before that approximation can be used, a proof that the endpoint value detects the element. [Sources for this section](../sources/SOURCES.md#acris-gauss-slope-source)

#### Examples

Take $\ell=2$, and choose $w$ in the integral tilt with $w^\sharp=2$ by taking compatible square roots of $2$. Brackets designate Teichmüller lifts. We write the image of a Witt vector in the crystalline ring by the same expression.

**A tie in the Witt digits.** Put
$$
a_{\mathrm{tie}}=[w^2]+2[w]+4+\sum_{j\ge3}2^j.
$$
The infinite sum here specifies the Teichmüller digits $1$ in positions $j\ge3$. The weighted terms at radius $r$ are $1/4,\ r/2,\ r^2,\ r^3,\ldots$. At $r=1/2$ the first three give $1/4$, and the tail is at most $1/8$. For $1/2<r<1$ the term $r^2$ strictly beats the first two and every term in the tail. For $0<r<1/2$ the same Witt coefficient formula as a function of $r$ gives $1/4$. Thus the right exponent is $2$ and the formal left exponent is $0$. The computation to the left uses the displayed coefficients only. The crystalline family in the theorem below is supplied on $[1/2,1)$.

**A strict winner that later changes.** Put
$$
a_{\mathrm{strict}}=[w]+\sum_{j\ge2}2^j .
$$
The terms are $1/2,\ 0,\ r^2,\ r^3,\ldots$. At $r=1/2$ the constant term wins, with gap $1/4$ above the largest competitor. At $r=3/5$ the strongest competitor gives $9/25<1/2$. The first change is at $r=2^{-1/2}$, where indices $0$ and $2$ tie. At $r=3/4$ the term $9/16$ wins. These are actual crystalline elements. The Witt formula gives positive values, which show that their images are nonzero because the same formula gives value zero at the zero element.

#### Definitions and theorem

Fix a prime $\ell$ and normalize the absolute value by $|\ell|=\rho=\ell^{-1}$. Let $V=\mathcal O_{\mathbb C_\ell^\flat}$, $W=A_{\inf}=W(V)$, $\theta:W\to\mathcal O_{\mathbb C_\ell}$ the Fontaine map, and $I=\ker\theta$. Let $P=W[1/\ell]$ and let $J$ be the kernel of the extended Fontaine map $P\to\mathbb C_\ell$. The divided-power subring $A^0=A_{\mathrm{cris}}^0$ of $P$ contains $W$ and the divided powers $x^d/d!$ for $x\in I$. Write $A=A_{\mathrm{cris}}$ for its $\ell$-adic completion and $D^+=B_{\mathrm{dR}}^+$ for the $J$-adic completion of $P$. We denote the quotient maps from $P$ and $D^+$ to $P/J^m$ by $q_m$ and $\operatorname{ev}_m$, respectively. In congruences, maps between these rings are the specified structural maps.

Write the Teichmüller expansion of $a\in W$ as $\sum_{i\ge0}\ell^i[u_i]$. If $a_i$ denotes the ordinary Witt coordinate, then $u_i$ is the inverse $i$-fold Frobenius of $a_i$ in the perfect ring $V$. Hence
$$
\gamma_i(a)=|u_i^\sharp|=|a_i^\sharp|^{1/\ell^i}\in[0,1].
$$
This conversion uses multiplicativity of the untilt and the ordinary absolute value, and includes the zero digit. The Witt truncation through index $M$ agrees with $a$ modulo $\ell^{M+1}W$.

**Gauss family [Lean].** For each $\rho\le r<1$, the archive supplies a function $N_r:A\to[0,1]$ satisfying
$$
N_r(f+g)\le\max(N_r(f),N_r(g)),\qquad
N_r(-f)=N_r(f),\qquad N_r(fg)=N_r(f)N_r(g)
$$
and, on the structural image of $W$,
$$
N_r(a)=\sup_{i\ge0}\gamma_i(a)r^i .
$$
We may choose one function for each admissible radius. The results hold for every such family. The digit of $\ell$ in position $1$ is $1$, and all its other digits are zero. Thus $N_r(\ell)=r$. Applying the formula to $0$ and $1$ gives $N_r(0)=0$ and $N_r(1)=1$. These laws initially give multiplicative ultrametric seminorms. The construction of the family by *exists_gauss_norm_extension_acris* is proved in [§6.4.20](#acris-gauss-extension). [Source register](../sources/SOURCES.md#acris-gauss-slope-source)

**Crystalline and de Rham inputs [Lean].** We use the following supplies in the pinned model.

1. The completion and $\ell$-torsion-freeness package *acris_basic* gives, in particular, for every $b\in A$ and $d\ge0$ a decomposition $b=s+\ell^d z$ with $s\in A^0$ and $z\in A$. The two proofs here use this approximation clause directly.
2. There is an injective map $j:A\to D^+$ satisfying *IsCrisP*. It agrees on $A^0$ with the map through $P$. For each $m$ there exists $L\ge0$ such that for **every** $x\in A$ there is an $a\in W$ with $\operatorname{ev}_m(\ell^L j(x))=q_m(a)$. Equality of the evaluations at every $m$ implies equality in $D^+$.
3. For each $m$, the additive subgroup $E_m=q_m(W)\subseteq P/J^m$ is $\ell$-adically separated in its own filtration, so $\bigcap_{k\ge0}\ell^k E_m=0$. This is *image_kerP_pow_separated*. The ambient ring $P/J^m$ has $\ell$ invertible, so the filtration used here is specifically the one on $E_m$. For this input, the archive identifies the pullback of $J^m$ to $W$ with $(\xi^m)$ for a Fontaine generator $\xi$. It clears a power of $\ell$ and uses $\ell$-torsion-freeness of $W/(\xi^m)$ to descend membership, then applies $\ell$-adic separation of that quotient.

**Theorem [Lean, read].** For each prime $\ell$ and each family as above, the endpoint value $N_\rho(b)$ is positive for every $0\ne b\in A$. For every $b\in A$ with $N_\rho(b)\ne0$ there are $r_1,c\in\mathbb R$ and $h\in\mathbb Z$ such that
$$
\rho<r_1<1,\qquad c>0,\qquad
N_r(b)=c r^h\quad(\rho<r<r_1).
$$
The positivity result and the slope result are the production theorems *gauss_ne_zero* and *gauss_slope* respectively. The right interval is chosen after $b$.

#### Lemma 1. Turning a small Witt vector into a prime power modulo a kernel power

Suppose $a\in W$, $M,m\ge0$, and $\gamma_i(a)\rho^i\le \rho^M$ for every $i$. Then for some $c\in W$,
$$
a-\ell^{(M-m)_+}c\in I^m,\qquad (M-m)_+=\max(M-m,0).
$$

**Proof.** Choose $w\in V$ with $w^\sharp=\ell$ from a compatible system of roots of $\ell$. Then $X=[w]-\ell$ belongs to $I$. For $i\le M$, the bound gives $|u_i^\sharp|\le|\ell|^{M-i}$. The valuation-ring test implies that $(w^{M-i})^\sharp$ divides $u_i^\sharp$ in $\mathcal O_{\mathbb C_\ell}$. Divisibility lifts to $V$, so $u_i=w^{M-i}v_i$ for some $v_i\in V$. The lift can be seen on compatible roots: divide the components of $u_i$ by the corresponding components of $w^{M-i}$, which are nonzero. The norm inequality on the initial components persists after taking roots, so each quotient is integral. The quotients form a compatible sequence and give $v_i$.

Split the binomial expansion of $(X+\ell)^{M-i}$ at degree $m$ in $X$. Terms of degree at least $m$ contain $X^m$. In the remaining terms, the exponent of $\ell$ after multiplying by $\ell^i$ is $M-j$ for the term of degree $j<m$. It is at least $(M-m)_+$. By multiplicativity of Teichmüller lifts this proves $\ell^i[u_i]\in I^m+\ell^{(M-m)_+}W$. The truncation error belongs to $\ell^{M+1}W$, also inside $\ell^{(M-m)_+}W$. Summing gives the assertion. For $m=0$, $I^0=W$, as required. This is *split_of_small*. The auxiliary *add_pow_split* in the source groups the binomial terms into $X^m$ times one coefficient and $\ell^{(M-i-m)_+}$ times another. [Source register](../sources/SOURCES.md#acris-gauss-slope-source)

#### Lemma 2. Clearing a denominator in the divided-power subring

Suppose $s\in A^0$ and $N_\rho(s)\le\rho^{k+m}$ with $k,m\ge0$. There is $c\in W$ such that $s-\ell^k c\in J^m$ in $P$.

**Proof.** Since $s\in P$, there exist $K\ge0$ and $a\in W$ with $\ell^K s=a$ in $P$. Both sides belong to the subring $A^0$. Thus the equality holds after mapping to $A$, giving
$$
N_\rho(a)=\rho^K N_\rho(s)\le\rho^{K+k+m}.
$$
Every Witt term at $\rho$ is bounded by this supremum. Lemma 1 with $M=K+k+m$ yields $a-\ell^{K+k}c\in I^m$. The map $W\to P$ carries $I^m$ into $J^m$. In $P$, multiplication by $\ell^K$ is invertible and hence preserves the ideal membership in both directions. This gives the result. The source *envelope_split* uses only nonnegativity, multiplicativity and the endpoint Witt formula, with the upper bound $N_\rho(\ell^K)\le\rho^K$ obtained directly from the Witt coordinates of $\ell^K$. The denominator clearing used here is also the equality transported to $A$ in *exists_pow_mul_eq*. [Source register](../sources/SOURCES.md#acris-gauss-slope-source)

#### Proof of nondegeneracy

Suppose $N_\rho(b)=0$. Fix $m$ and choose $L$ from the bounded quotient property of $j$. In this quotient let $B_m=\operatorname{ev}_m(\ell^L j(b))\in E_m$. For each $k\ge0$ choose $b=s+\ell^{k+m}z$ by approximation. The ultrametric inequality, negation invariance and boundedness give
$$
N_\rho(s)\le\max\{0,\rho^{k+m}N_\rho(z)\}\le\rho^{k+m}.
$$
By Lemma 2, $q_m(s)=\ell^k q_m(c)$ for some $c\in W$. Choose $a'\in W$ with $\operatorname{ev}_m(\ell^L j(z))=q_m(a')$, using the same $L$ as for $b$. Compatibility on $A^0$ gives the identity
$$
B_m=\ell^L q_m(s)+\ell^{k+m}q_m(a')
   =\ell^k q_m(\ell^L c+\ell^m a').
$$
For fixed $m$ this puts the same $B_m$ in $\ell^k E_m$ for every $k$. Separation of $E_m$ forces $B_m=0$. The image of $\ell^L$ is a unit in $P/J^m$, so $\operatorname{ev}_m(j(b))=0$. This holds for every $m$. Equality by evaluations and injectivity of $j$ give $b=0$. Thus nonnegativity yields $N_\rho(b)>0$ for every nonzero $b$. This argument uses the filtration of the integral image and the evaluations of the de Rham ring. Topological boundedness of a seminorm by itself supplies neither step. [Source register](../sources/SOURCES.md#acris-gauss-slope-source)

#### Lemma 3. Finite competition at a radius below one

Let $0<\rho<1$, $0\le c_i\le1$, and $G(\rho)>0$ for $G(r)=\sup_{i\ge0} c_i r^i$. There is an index $i$ and a right neighborhood $[\rho,u)$ on which $G(r)=c_i r^i$. At the endpoint $i$ may be taken to be the largest maximizing index.

**Proof.** Choose $j$ with $c_j>0$. Choose $\rho<\sigma<1$, then an integer $M$ with $\sigma^M<c_j\rho^j$. On $[\rho,\sigma)$, every index $n\ge M$ has
$$
c_n r^n\le\sigma^n\le\sigma^M<c_j\rho^j\le c_jr^j.
$$
The same finite set $\{0,\dots,M-1\}\cup\{j\}$ therefore controls the supremum at all these radii. The upper bound on each digit controls the entire tail. For the tied example, taking $\sigma=3/4$ and $j=0$ permits $M=5$, since $(3/4)^5=243/1024<1/4$. In this finite set choose the lexicographically maximal pair $(c_i\rho^i,i)$. Any strict inequality at $\rho$ persists in a neighborhood by continuity. Intersect those finitely many neighborhoods. If $n$ ties with $i$ at $\rho$, then $n\le i$ and
$$
c_n r^n=(c_i\rho^i)(r/\rho)^n\le(c_i\rho^i)(r/\rho)^i=c_i r^i\qquad(r\ge\rho).
$$
For a distinct tied index and $r>\rho$ this comparison is strict. For $0<r<\rho$, the power comparison reverses. Thus a genuine tie can produce a different branch on the left. The tail bound, the strict comparisons and the tie comparisons cover every index. Taking the supremum gives the claimed equality, including at $\rho$. This proves *eventually_iSup_eq_monomial* in the right-neighborhood formulation. [Source register](../sources/SOURCES.md#acris-gauss-slope-source)

#### Lemma 4. Transport of a strict leading term

In a commutative ring $R$, suppose the functions $N_r$ for $\rho\le r<1$ satisfy the ultrametric, negation and multiplicative laws, $N_r(x)\le1$ for all $x$, and $N_r(p)=r$ for some $p\in R$. Let $N_\rho(b)>0$. Assume that for every $d\ge0$ there are $K\ge0$ and $a,z\in R$ such that
$$
p^K b=a+p^{K+d}z,\qquad
N_r(a)=\sup_{i\ge0}c_i r^i\quad(\rho\le r<1)
$$
for one sequence $0\le c_i\le1$ attached to this approximation. Then on some interval $\rho<r<r_1<1$, $N_r(b)=c_i r^{i-K}$ with $c_i>0$.

**Proof.** The strict ultrametric rule is $N(x+y)=N(x)$ if $N(y)<N(x)$. The upper bound follows from the triangle inequality. Applying that inequality to $x=(x+y)-y$ forces $N(x)\le N(x+y)$. Multiplicativity gives $N_r(p^K b)=r^K N_r(b)$ by induction, with the identity at $K=0$. It also gives $N_r(p^{K+d}z)\le r^{K+d}$.

First choose $d$ with $\rho^d<N_\rho(b)$, then take the stated approximation at that $d$. Writing $a=p^Kb-p^{K+d}z$ and applying the strict rule at $\rho$ gives
$$
N_\rho(a)=\rho^K N_\rho(b)>\rho^{K+d}.
$$
By Lemma 3, $N_r(a)=c_i r^i$ on a right neighborhood including $\rho$, and $c_i>0$. Two ordinary monomials are now being compared. By continuity of these monomials, $r^{K+d}<c_i r^i$ persists on a possibly smaller right neighborhood. The strict rule, this time applied to $p^K b=a+p^{K+d}z$, gives $r^K N_r(b)=c_i r^i$. Divide by $r^K>0$. The exponent is the difference of two natural numbers, viewed in $\mathbb Z$. Shrinking the interval if needed gives the stated $r_1<1$. The proof uses no continuity assumption on $r\mapsto N_r(b)$ or on the choice of family. This is *slope_abstract*, with *add_eq_of_lt* and *map_pow_mul* proved by the two elementary arguments above. [Source register](../sources/SOURCES.md#acris-gauss-slope-source)

**Proof of the crystalline slope law.** For each $d$ choose $b=s+\ell^d z$ by the completion supply. Clear a denominator of $s\in A^0$ as in Lemma 2, obtaining $\ell^K s=a$ in $A$ with $a$ the image of a Witt vector. Multiplication by $\ell^K$ gives exactly the approximation in Lemma 4. Its coefficient sequence is $\gamma_i(a)$, independent of $r$. Each entry is at most $1$ because the tilted coordinates are integral. The prime-value computation supplies $N_r(\ell)=r$. Apply Lemma 4 with $p=\ell$. In the source the prime-value computation is *gauss_l*, and the two steps assembling the approximation and applying the lemma are *gauss_slope*. The public wrappers forward *gauss_ne_zero* and *gauss_slope*. [Source register](../sources/SOURCES.md#acris-gauss-slope-source)

#### Remarks and use in the algebraic-ratio criterion

**An actual divided power.** With $\ell=2$ and $w^\sharp=2$ set $X=[w]-2\in I$. In $W(\mathbb F_2)=\mathbb Z_2$, the Teichmüller digits of $-2$ are $0,1,1,\ldots$. Thus $X$ has constant digit $w$ and all higher digits $1$. The formula gives $N_r(X)=\max(1/2,r)=r$ for $1/2\le r<1$. The genuine element $y=X^2/2\in A^0$ is the second divided power. Its image in $A$ satisfies $2y=X^2$ and hence $rN_r(y)=r^2$, giving $N_r(y)=r$. This calculation divides values by $r$. The ring equality already holds in $A^0$ and no inverse to $2$ in $A$ is required.

**A negative exponent in an abstract model.** Give $\mathbb Q_2((T))$ its formal Laurent series convention, with finitely many negative indices, and let $R$ consist of the series $\sum a_i T^i$ with $|a_i|_2\le1$ for $i\ge0$ and $|a_i|_2\le 2^i$ for $i<0$. For $1/2\le r<1$ let $N_r=\max_i |a_i|_2 r^i$, with value zero on the zero series. These bounds are equivalent to the joint bounds $|a_i|_2\le1$ and $|a_i|_2(1/2)^i\le1$. They are closed under addition and multiplication by the coefficientwise ultrametric estimate. At fixed $r$, the terms tend to zero along the positive tail. To prove multiplicativity for two nonzero series, choose the smallest maximizing index in each. In the coefficient at the sum of those indices their product is the unique contribution of maximal weighted size. Any other pair with that sum has one index smaller than its first maximizing index. This gives equality in the multiplicative upper bound. Also $N_r(T)=r$.

For $b=4T^{-1}+T^2/(1-T)\in R$ the exact equality $Tb=4+T^3/(1-T)$ realizes $K=1,d=2$ and $N_r(4)=1/4$. The approximation interface for all $d$ holds as well: $Tb$ itself has only nonnegative indices and all coefficients bounded by one, so we can use $a=Tb$ and $z=0$ at any depth. At $\rho=1/2$, the value of $b$ is $1/2$ and $\rho^2=1/4$. For $1/2<r<4^{-1/3}$ the remainder in $Tb$ has value $r^3<1/4$, hence $N_r(b)=(1/4)r^{-1}$. At $r=3/5$, $N_r(b)=5/12>9/25$ and at $r=3/4$, $N_r(b)=9/16>1/3$. This is a Laurent series model. The division by $T$ models the subtraction of the clearing exponent and does not assert a negative slope for a specified crystalline element.

**Failure at the upper endpoint.** Take $c_n=(n+1)/(n+2)$ and try $\rho=1$. The supremum equals $1$ there and no term attains it. At each $0<r<1$ it is attained, since the positive terms tend to zero, and it tends to $1$ as $r$ approaches $1$ from below: each fixed term tends to $c_n$, and $\sup c_n=1$. If a monomial $C r^h$ held on a left interval ending at $1$, the limit would force $C=1$. For every integer $h$, the terms with $n\ge h$ satisfy $c_n r^n<r^h$. The finitely many nonnegative indices $n<h$ also satisfy this inequality near $1$, by continuity and $c_n<1$. Since the maximum is attained at every $r<1$, this contradicts $G(r)=r^h$. For $r>1$ the terms are unbounded. In the lemma the strict gap below one is essential. Boundedness of digits can also be tested separately: fix $0<\rho<1$ and take $c_n=\rho^{-n}(n+1)/(n+2)$. Then the supremum at $\rho$ is again $1$ and at every $r>\rho$ the terms are unbounded. Endpoint finiteness alone therefore does not supply a real-valued monomial neighborhood after removing the coefficient bound.

**Dependence of the interval on the period.** Already at $\ell=2$, choose positive rational numbers $q<1$ approaching $1$, and choose $v\in V$ with $|v^\sharp|=2^{-q}$ using compatible roots of an algebraic element of that value. For $[v]+2$, the value is $\max(2^{-q},r)$, with an interior break at $2^{-q}$. These breaks approach $1/2$ from above, so no common interval can have a single monomial for each of these elements. For a fixed nonzero $b$, the theorem supplies its own interval. For a finite list one can intersect the individual intervals.

**The two-radii calculation in §6.4.18.** The original consumer is *GaussCore.norm_eq_zpow* in *ExistsPowNorm.lean*. Given its same *Core* record, let $a,b\in A$ and $x\in\overline{\mathbb Q}_\ell$ satisfy $j(a)=o(x)j(b)$, $b\ne0$ and $x\ne0$. Since $o(x)$ is invertible and $j$ is injective, $a\ne0$. The consumer chooses a family of Gauss functions once, applies the endpoint result to both $a$ and $b$, and obtains the monomials $c_a r^{h_a}$ and $c_b r^{h_b}$ on their two right intervals.

The starting algebraic bound *exists_pow_norm* gives $|x|^e=\ell^s$ for $e>0$, $s\in\mathbb Z$. Indeed, if $e$ is the degree of the monic minimal polynomial, then its nonzero constant term has absolute value $|x|^e$ because all conjugates have the same absolute value. The value of that coefficient in $\mathbb Q_\ell^\times$ is an integral power of $\ell$. Write $s=m-n$ with $m,n\ge0$. Set $y=x^e\ell^m/\ell^n$. Its value is $\ell^{s-m+n}=1$. In $D^+$ the relation becomes $j(a^e\ell^m)=o(y)j(b^e\ell^n)$, and the inverse relation uses $y^{-1}$.

By the homogeneous monic comparison of §6.4.18, each relation gives an inequality for the Gauss values of its two arguments. The comparison uses a monic equation with integral coefficients for each of $y,y^{-1}$, homogenizes it using the compatibility of integral scalars and injectivity of $j$, and excludes a strictly larger leading power by the ultrametric inequality. Together the inequalities give equality. On the intersection of the right intervals this reads
$$
c_a^e r^{e h_a+m}=c_b^e r^{e h_b+n}.
$$
The interval has positive length because the smaller of its two upper endpoints still exceeds $\rho$. Taking the ratio of the equalities at two distinct positive radii cancels the positive constants. Since a real number greater than one has distinct integer powers, $e h_a+m=e h_b+n$. Thus $s=e(h_b-h_a)$ and $|x|=\ell^{h_b-h_a}$. The power bound supplies the initial rescaling and the slopes remove its denominator.

The later tensor and stable-line conclusions retain the hypotheses of [§6.4.18](#crystalline-tensor-and-lines). The semistable consumer is `IsSstAtOfIsCrysAt` ([§6.4.29](#crystalline-to-semistable)) on the same local model and within its finite coefficient-field hypotheses.

For a concrete ratio in the same model at $\ell=2$, take $a=1$, $b=2$ and $x=1/2$. The unital maps give $j(1)=o(1/2)j(2)$, and $N_r(2)=r>0$. The absolute value of $x$ is $2$, so $(e,s,m,n)=(1,1,1,0)$ makes $y=1$. Here $h_a=0$ and $h_b=1$, giving the same sign in the final exponent. [Source register](../sources/SOURCES.md#acris-gauss-slope-source)

**Classical context.** Fontaine's construction via a completed divided-power envelope and the classical map to $B_{\mathrm{dR}}^+$ are described in the sources below. Kedlaya's Witt Gauss construction and Newton polygons explain the coefficient and weighted-maximum viewpoint. The smallness-to-kernel congruence, the separation argument in the integral quotient image, and the use of the two radii in the algebraic-ratio criterion here follow the cited A2 proof bodies. The concrete calculations are expository. [Primary references and reading status](../sources/SOURCES.md#acris-gauss-slope-source)

For the finite polynomial proof of what the right endpoint counts, see [Last dominant coefficients and roots in a closed ball](NONARCHIMEDEAN_CLOSED_BALL_ROOT_COUNT_TEXTBOOK_EN.md).

[Chapter 6 module links](#crystalline-period-module) · [Tensor injectivity and stable lines (§6.4.18)](#crystalline-tensor-and-lines) · [Existence (§6.4.20)](#acris-gauss-extension)

---

<a id="acris-gauss-extension"></a>

### 6.4.20 Extending the crystalline Gauss seminorm through localization and completion

#### Motivation

The family used in [§6.4.19](#acris-gauss-slope) starts with a formula for Witt vectors. Its arguments in the algebraic-ratio proof are elements of the completed crystalline ring. To move between these rings, first invert the prime, then take the subalgebra generated by divided powers of the Fontaine kernel, and finally complete that subalgebra at the prime. Inverting the prime gives a simple fraction formula. For completion, the uniform bound on the divided-power subalgebra makes the value of an error divisible by a high prime power small. The bound would already fail on the inverse of the prime.

#### Two calculations in the crystalline rings

Write $W=A_{\mathrm{inf}}$, $P=W[1/\ell]$, $A^0=A_{\mathrm{cris}}^0\subset P$, and $A=A_{\mathrm{cris}}$. Map $A^0$ into $A$ by $f$. Let $w$ in the integral tilt have $w^\sharp=\ell$, where $\sharp$ denotes untilting. Such a $w$ is obtained by choosing integral successive $\ell$-th roots of $\ell$ in $\mathbb C_\ell$. Their reductions form a Frobenius-compatible sequence whose untilt is $\ell$. Put $X=[w]-\ell$, with brackets denoting the Teichmüller lift. Fontaine's map sends $[w]$ to $\ell$, so $X$ belongs to its kernel. The zeroth ordinary Witt coordinate of $X$ is $w$. Modulo $\ell^2$ one has $X=[w]+\ell[-1]$, since $-1$ and $[-1]$ agree modulo $\ell$. Thus the first ordinary coordinate is $(-1)^\ell$ in the tilt, of absolute value one. The zeroth weighted term is $\ell^{-1}$, the first is $r$, and the later ones are at most $r^2$. At every $\ell^{-1}\le r<1$ the Witt formula therefore gives $G_r(X)=r$. The calculations use the Witt laws and the extension theorem proved below. All equalities of fractions below take place in $P$.

**At $\ell=2$, $r=3/4$ [Expository].** Take the third divided power
$$
y=\frac{X^3}{6}=\frac{3^{-1}X^3}{2}=\frac{2\cdot3^{-1}X^3}{4}.
$$
The integer $3$ is a unit in $\mathbb Z_2$, whose unital map into $W$ supplies $3^{-1}$; both it and its inverse have value at most one, so both have value one. The two presentations give the same localized value $r^3/r=r^4/r^2=r^2=9/16$. The defining factorial identity puts $y$ in $A^0$. In $A$ take $b=3^{-1}f(y)$. For $k\ge0$ put $u_k=\sum_{j=0}^{k-1}(-2)^j$ (empty sum zero), $s_k=u_k y$ and $t_k=(u_k+2^k)y$. The exact identities
$$
b-f(s_k)=(-2)^k b,\qquad b-f(t_k)=2^k\bigl((-1)^k b-f(y)\bigr)
$$
give both approximations at depth $k$. For $k\ge1$ the scalar factors of $y$ in the two sequences are odd, hence units via the same map from $\mathbb Z_2$, with value one. Both sequences of values are $9/16$ from depth one onward. For example the depth-two factors are $-1$ and $3$. The limit gives $N_r(b)=9/16$.

**At $\ell=3$, $r=1/3$ [Expository].** Take the sixth divided power
$$
y=\frac{X^6}{720}=\frac{80^{-1}X^6}{9}=\frac{3\cdot80^{-1}X^6}{27}.
$$
Here $720=9\cdot80$ and $80$ is a unit in $\mathbb Z_3$ with inverse of value one. The two localized values are $r^6/r^2=r^7/r^3=r^4=1/81$. Again $y\in A^0$ by the factorial identity. Set $b=(-2)^{-1}f(y)$ using the scalar unit $1-3=-2$ in $\mathbb Z_3$. For $v_k=\sum_{j=0}^{k-1}3^j$ use $s_k=v_k y$ and $t_k=(v_k-3^k)y$. Then $b-f(s_k)=3^k b$ and $b-f(t_k)=3^k(b+f(y))$. For $k\ge1$ both scalar factors are congruent to $1$ modulo $3$. Their values are one, so both limiting values are $1/81$. At depth two the two factors are $4$ and $-5$. In both examples $N_r(0)=0$ by the Witt formula. Thus the computed positive values certify nonzero elements of the actual completed rings.

#### Definitions and extension theorem

A multiplicative ultrametric seminorm $N$ takes nonnegative real values, satisfies $N(0)=0$, $N(1)=1$, $N(-x)=N(x)$ and $N(xy)=N(x)N(y)$, and satisfies $N(x+y)\le \max\{N(x),N(y)\}$. Its kernel may contain nonzero elements. Write $p^k\mid z$ to mean $z=p^k u$ for some element of the ring in which $z$ lies. In the completion statement the symbol $p$ means the image of the same natural number in each ring.

**Extension theorem [Lean, read].** Let all rings be commutative with unit and all ring maps preserve the unit.

1. If $D$ is a multiplicative subset of a ring $R$ with $N(d)\ne 0$ for all $d\in D$, then the localization carries an extending seminorm $L(a/d)=N(a)/N(d)$. The source assumes the four laws of nonnegativity, the strong triangle inequality, negation invariance and multiplication. It derives normalization at one from $1\in D$. The localized values may exceed one.
2. Let $f:R\to B$, let $p\in \mathbb N$, and assume $0\le N(s)\le1$ for every $s\in R$, with $q=N(p)<1$. Assume
   $$
   \begin{aligned}
   &\forall x\in B \forall k\ge0 \exists s\in R\ \exists z\in B,\qquad x=f(s)+p^k z,\\
   &\forall s\in R \forall k\ge0,\qquad p^k\mid f(s)\text{ in }B \Longrightarrow p^k\mid s\text{ in }R.
   \end{aligned}
   $$
   Then there is an extending multiplicative ultrametric seminorm $\widehat N:B\to[0,1]$. Its value at $x$ is the limit of $N(s_k)$ for **every** sequence with $p^k\mid x-f(s_k)$ at each $k$. The source gives this result for the four laws in part 1 without separately assuming normalization. The two displayed clauses are the entire adic interface used in the proof. The limits are taken in $\mathbb R$.

These are the two extension lemmas *GaussExt.exists_ext_loc* and *GaussExt.exists_ext_compl*. For a normalized input, the zero and one values on either target follow by extension. [Source register](../sources/SOURCES.md#acris-gauss-extension-source)

#### Proof of the fraction formula

Equality $a/d=b/e$ in $D^{-1}R$ means that some $c\in D$ satisfies $cea=cdb$ in $R$. This includes the case where $R\to D^{-1}R$ identifies distinct elements. Multiplicativity gives $N(c)N(e)N(a)=N(c)N(d)N(b)$; cancel $N(c)>0$ and divide by $N(d)N(e)>0$. This proves independence of the representative. In Lean the same cancellation is first used for equality of two base-ring images. A chosen section then gives the quotient value for **any** presentation, expressed as $x\,f(d)=f(a)$ for the localization map $f$.

Multiplication of fractions multiplies numerators and denominators, so the quotient formula and multiplicativity give $L((a/d)(b/e))=L(a/d)L(b/e)$. Negating the numerator proves the law for negatives. For sums use the common denominator $de$ and the inequality
$$
L(a/d+b/e)=\frac{N(ae+bd)}{N(de)}
\le\frac{\max\{N(ae),N(bd)\}}{N(de)}
=\max\{L(a/d),L(b/e)\}.
$$
All values are nonnegative. Since $N(1)=N(1)^2$ and $N(1)>0$, $N(1)=1$ even under the weaker source hypotheses. The fraction $a/1$ therefore gives the extension identity. [Source register](../sources/SOURCES.md#acris-gauss-extension-source)

#### Proof of the completion extension

For all $k\ge0$ and $u\in R$, multiplicativity and the unit bound give $N(p^k u)\le q^k$. The case $k=0$ is simply $N(u)\le1$, including when $q=0$. The induction step multiplies the previous bound by $q\ge0$. If $p^k\mid f(s)-f(t)$, reflection applied to $s-t$ gives $s-t=p^k u$ in $R$. Thus
$$
N(s)\le \max\{N(t),q^k\}\le N(t)+q^k.
$$
Interchanging $s$ and $t$ gives
$$
|N(s)-N(t)|\le q^k. \tag{1}
$$
The error bound refers to the difference of the real values and comes from divisibility of a ring difference.

For each $x$ choose $s_k$ at every depth using approximation. For $m\ge k$, both $x-f(s_m)$ and $x-f(s_k)$ lie in $p^kB$, so (1) bounds the difference of the real values by $q^k$. Since $q^k\to0$, the values are Cauchy and converge in $\mathbb R$. If $t_k$ is another choice at each depth, $f(s_k)-f(t_k)$ belongs to $p^kB$ for each $k$. Inequality (1) makes the distance of the two value sequences tend to zero. They have the same limit. Define $\widehat N(x)$ to be this common limit. The interval $[0,1]$ is closed, so it contains the limit.

For $x,y\in B$, choose $s_k,t_k\in R$ approximating $x,y$ respectively. The sum $s_k+t_k$ approximates $x+y$ because
$$
(x+y)-f(s_k+t_k)=(x-f(s_k))+(y-f(t_k))\in p^kB.
$$
Apply the strong triangle inequality on $R$ to each sum. Continuity of $\max$ in its two real arguments gives convergence of the upper bound to $\max\{\widehat N(x),\widehat N(y)\}$. Real order is closed under simultaneous convergence of the two sides of an inequality. This proves the strong triangle inequality at the limit. For negation, $-s_k$ approximates $-x$ since $-x-f(-s_k)=-(x-f(s_k))\in p^kB$. Each value equals $N(s_k)$, giving $\widehat N(-x)=\widehat N(x)$.

For multiplication, the precise error decomposition is
$$
xy-f(s_kt_k)=(x-f(s_k))y+f(s_k)(y-f(t_k)).
$$
Each summand belongs to the ideal $p^kB$, so the product sequence approximates $xy$ at the same depth. By choice independence its values converge to $\widehat N(xy)$. Each value is $N(s_k)N(t_k)$, whose limit by real multiplication is $\widehat N(x)\widehat N(y)$. Finally, at $f(a)$ the constant sequence $a$ satisfies all congruences. Its limiting value is $N(a)$. This yields extension along the original ring map and finishes the proof. [Source register](../sources/SOURCES.md#acris-gauss-extension-source)

#### The Witt seminorm before localization

The actual coefficient ring $V=\mathcal O_{\mathbb C_\ell}^{\flat}$ in the archive is *Per.Fl*, a perfect ring of characteristic $\ell$. Put $\alpha(v)=|v^\sharp|$ using $|\ell|=\ell^{-1}$. The values are in $[0,1]$, with $\alpha(0)=0$, $\alpha(1)=1$, and $\alpha(vu)=\alpha(v)\alpha(u)$ by multiplicativity of untilting. To prove the triangle inequality we use the additive reduction of the untilt. Modulo $\ell$ the untilt is the zeroth reduction of the perfection, which is additive. For $n\ge0$ let $v_n=(F^{-n}(v))^\sharp$, where $F$ is Frobenius on $V$. The same reduction identity for the inverse Frobenius powers gives $(v+u)_n=v_n+u_n+\ell z_n$ with $z_n$ integral. Taking absolute values and then $\ell^n$-th powers gives
$$
\alpha(v+u)\le \max\{\alpha(v),\alpha(u),\ell^{-\ell^n}\}.
$$
The last entry tends to zero. This is the first projection of *TiltAbs.untilt_ultrametric_definite*. Its second projection follows because a vanishing untilt makes every $v_n$ zero, hence all perfection coordinates zero. The extension uses only the first projection for the triangle inequality. [Source register](../sources/SOURCES.md#acris-gauss-extension-source)

For any perfect commutative ring of prime characteristic $\ell$ with these coefficient seminorm laws and bound, write $a_n$ for the ordinary coordinates of a Witt vector $a$ and $d_n$ for its Teichmüller digits, so $d_n^{\ell^n}=a_n$. At $0<r<1$ put
$$
G_r(a)=\sup_{n\ge0}\alpha(a_n)^{1/\ell^n}r^n
      =\sup_{n\ge0}\alpha(d_n)r^n.
$$
The individual terms lie in $[0,r^n]$ and give $0\le G_r\le1$. The formulas for the zero vector and the Teichmüller lift of one give the zero and one values. We record the two direct Witt supplies used in the archive.

**Addition and submultiplication [Lean, read].** First, if the coordinates of $a,b$ up to index $n$ satisfy $\alpha(a_i),\alpha(b_i)\le c^{\ell^i}$ for some $c\ge0$, the $n$th coordinate of $a+b$ has value at most $c^{\ell^n}$. Here is the weight argument in *WittGauss.weight_add_trunc*. Polynomials in an indeterminate $T$ whose degree-$j$ coefficients have value at most $c^j$ form a subring. For products use the finite ultrametric sum bound and $c^i c^{j-i}=c^j$ in degree $j$. The finite sum bound follows by induction from the triangle inequality with the zero term as the empty sum. For negation the coefficient norm of $-1$ is one, since its square is one. Replace coordinates above $n$ by zero, which leaves the first $n+1$ coordinates of the sum unchanged by Witt truncation. Multiply each resulting vector over the polynomial ring by $[T]$. On coordinate $i$ this multiplies by $T^{\ell^i}$, putting each coordinate polynomial in the subring. To see the scaling identity, in the $n$th ghost polynomial every term is multiplied by $T^{\ell^n}$ under this coordinate scaling. Over the polynomial ring on universal variables over $\mathbb Q$ the ghost map is injective because its triangular diagonal entries are powers of $\ell$. The identity descends to the integral polynomial ring by coefficientwise injectivity, then to the given ring by evaluation. The sum of the scaled vectors has its coordinates in the subring since Witt addition is defined over it. By distributivity this sum is the scaled sum, so extraction of the coefficient of $T^{\ell^n}$ gives the claimed bound.

For $H=\max\{G_r(a),G_r(b)\}$ and $i\le n$, one has $\alpha(a_i)^{1/\ell^i}r^n\le H$, and the same for $b_i$, since $r^n\le r^i$. The preceding bound with $c=H/r^n$ gives $\alpha((a+b)_n)^{1/\ell^n}r^n\le H$. Take the supremum over $n$.

For each $n$, the truncations of the Teichmüller expansions of $a,b$ at index $n$ agree with the original vectors modulo $\ell^{n+1}$. Therefore the product of these truncations agrees with $ab$ modulo $\ell^{n+1}$: the difference is the sum of the first truncation error times $b$ and the first truncated vector times the second error. In the Witt ring of a perfect characteristic-$\ell$ ring, congruence modulo this power implies equality of ordinary coordinates through index $n$. Each term in the finite product is $\ell^{i+j}[d_i e_j]$ for the digits of the two factors. Its only possible nonzero weighted term has value $\alpha(d_i)\alpha(e_j)r^{i+j}\le G_r(a)G_r(b)$. The finite ultrametric bound bounds the entire truncated product and hence the $n$th term of the actual product. Taking the supremum proves submultiplication. Now $G_r(-a)\le G_r(-1)G_r(a)\le G_r(a)$, and replacing $a$ by $-a$ gives equality. The argument uses the pinned Witt coordinate, power and truncation identities listed in the source register. [Source register](../sources/SOURCES.md#acris-gauss-extension-source)

**Multiplication [Lean, read].** If either factor has value zero, the upper bound just proved gives the result. Otherwise the bounds $r^n\to0$ ensure each supremum is attained. Choose a tail bound strictly below the positive supremum and take the maximum of the finite head. Let $i,j$ be the *first* maximizing indices for $a,b$. Split $a=a_{<i}+\ell^i u$ at index $i$ and $b=b_{<j}+\ell^j v$ at index $j$, using the Witt head and tail, obtained by setting the ordinary coordinates outside the respective ranges to zero. Their sum recovers the original vector by the identity for addition of Witt vectors with disjoint coordinate supports. Each tail has initial coordinates zero, so it is divisible by the indicated prime power by the Witt truncation criterion. The heads have values strictly below the respective maxima and the tails have values at most those maxima. The coordinate shift for multiplication by $\ell^i$ gives $\alpha(u_0)r^i=G_r(a)$, where $u_0$ is the zeroth coordinate of $u$. Likewise $\alpha(v_0)r^j=G_r(b)$. The zeroth coordinate of $uv$ is $u_0v_0$, so the term at index $i+j$ gives
$$
G_r(\ell^{i+j}uv) \ge \alpha(u_0v_0)r^{i+j}=G_r(a)G_r(b).
$$
The remaining terms in $ab$ are $a_{<i}b+\ell^i u b_{<j}$. Each has value strictly less than $G_r(a)G_r(b)$ by submultiplication, and so does their sum. Subtracting this sum from $ab$ and using the triangle inequality and the law for negatives gives $G_r(a)G_r(b)\le G_r(ab)$. Combined with the upper bound this proves multiplication. This is the first-maximizer argument of *witt_gaussNorm_mul*. [Source register](../sources/SOURCES.md#acris-gauss-extension-source)

#### Boundedness on the divided-power ring and existence on the completion

**Crystalline existence theorem [Lean, read].** For every prime $\ell$ and every real $r$ with $\ell^{-1}\le r<1$, there exists a real-valued multiplicative ultrametric seminorm $N_r$ on $A$ with $0\le N_r(x)\le1$ for every $x\in A$ and $N_r(\operatorname{algebraMap}_{W,A}(a))=G_r(a)$ for every $a\in W$. Here the objects and maps are exactly *Per.Ainf*, *Per.AinfP*, *Per.Acris0*, *Per.Acris*, and the corresponding algebra maps.

**Proof.** The single nonzero Witt coordinate of $\ell$ is $1$ in degree $1$, so $G_r(\ell)=r$. Thus $G_r(\ell^k)=r^k>0$ for all $k\ge0$. Apply the fraction theorem with $D=\{\ell^k:k\ge0\}$ to obtain $L_r$ on $P$.

Let $\theta:W\to \mathcal O_{\mathbb C_\ell}$ denote Fontaine's map. If $\theta(x)=0$, its reduction modulo $\ell$ agrees with the reduction of $(x_0)^\sharp$. Thus $(x_0)^\sharp \in \ell \mathcal O_{\mathbb C_\ell}$ and the zeroth term in $G_r(x)$ is at most $\ell^{-1}$. For $n\ge1$ the weighted term is at most $r^n\le r$. Since $\ell^{-1}\le r$, we get $G_r(x)\le r$ for every $x\in \ker\theta$.

For a natural number $n$, write $n!=\ell^e m$ with $\ell\nmid m$. By Bézout, $a\ell+bm=1$ for integers $a,b$. Since the images of $a,b$ in $W$ have value at most one,
$$
1\le \max\{r,G_r(m)\}.
$$
It follows that $G_r(m)=1$. Also $e=\sum_{j\ge1}\lfloor n/\ell^j\rfloor \le n/(\ell-1)\le n$ by counting the factors divisible by each power. The case $n=0$ gives $e=0$ and $m=1$. Consequently $G_r(n!)=r^e\ge r^n>0$. The source *pow_le_factorial* uses the pinned library's Legendre identity for the same bound.

The subset $\{s\in P:L_r(s)\le1\}$ is a $W$-subalgebra, since the image of $W$ is bounded by one and addition, negation and multiplication preserve the bound. If $x\in \ker\theta$ and $y\in P$ satisfies $n!y=x^n$ in $P$, then
$$
G_r(n!)L_r(y)=G_r(x)^n\le r^n\le G_r(n!).
$$
Division by the positive factorial value gives $L_r(y)\le1$. Every divided-power generator of $A^0$ satisfies this factorial identity. By *RingIface.Acris0_le_of_dividedPowers* the entire $A^0$ lies in the unit-bounded subalgebra. The bound needed for the next step holds on $A^0$. In $P$ itself $L_r(1/\ell)=1/r>1$.

Now use the approximation and forward divisibility-reflection clauses of *acris_basic* [Lean] for $A^0\to A$. For every $x\in A$ and $k\ge0$ the first gives $x=f(s)+\ell^k z$ for some $s\in A^0$, $z\in A$. For every $s\in A^0$ and $k\ge0$ the second sends $\ell^k\mid f(s)$ in $A$ back to $\ell^k\mid s$ within $A^0$. Thus the bounded restriction of $L_r$ satisfies both hypotheses of the completion theorem with $p=\ell$ and $q=r<1$. We obtain $N_r$, and the algebra-map identity *RingIface.tower* identifies its values on $W$ with $G_r$. The proof uses those two projections of *acris_basic*; its other projections supply adic completeness and prime torsion-freeness. [Source register](../sources/SOURCES.md#acris-gauss-extension-source)

#### Remarks on the hypotheses

**With reflection removed [Expository].** Let $R=\mathbb Z_p\times \mathbb Z_p$, $B=\mathbb Z_p$ and $f$ the second projection. Take $N(u,v)=|u|_p$. It is multiplicative and ultrametric with bound one and $q=1/p$. Surjectivity gives every approximation. But $e=(1,0)$ maps to zero, so $p^k\mid f(e)$ for every $k$, while $p\nmid e$. The element zero of $B$ has two constant approximating sequences $0$ and $e$ with values zero and one. In fact an extension would have to give $f(e)=f(0)$ both values. This is an abstract dense-map example.

**With $q<1$ removed [Expository].** Take $R=\mathbb Z[T]$ and its $p$-adic completion $B=\mathbb Z_p\langle T\rangle$, the ring of power series with coefficients in $\mathbb Z_p$ tending to zero $p$-adically. To see the completion description, an element of the inverse limit of $(\mathbb Z/p^k)[T]$ has compatible coefficients in $\mathbb Z_p$ and only finitely many nonzero coefficients at each fixed precision. Conversely such coefficients give a compatible polynomial at every precision. Every element is approximable by integer polynomials modulo $p^k$ by lifting that finite polynomial. If an integer polynomial is divisible by $p^k$ in $B$, each of its coefficients is divisible by $p^k$ in $\mathbb Z_p$ and hence in $\mathbb Z$. This proves reflection. Give $R$ the trivial seminorm, which is one on nonzero elements and zero at zero. Then $q=1$. The sequences $0$ and $p^k$ both approximate zero at depth $k$, with limits of their values zero and one.

There are also two bounded multiplicative extensions in this model. The ring $B$ is a domain as a subring of $\mathbb Z_p[[T]]$, so it has the trivial norm. Choose $c\in \mathbb Z_p$ transcendental over $\mathbb Q$, possible because digit sequences make $\mathbb Z_p$ uncountable and algebraic numbers form a countable set. Evaluation at $c$ is defined by taking evaluations of the finite reductions in $(\mathbb Z/p^k)[T]$ at $c\bmod p^k$ and forming their compatible limit. Its composite with the trivial norm on $\mathbb Z_p$ is a bounded multiplicative seminorm on $B$. Both extend the original trivial norm on $R$, since a nonzero integer polynomial has nonzero value at $c$. They differ at $T-c$, where the trivial norm is one and the evaluation seminorm is zero. This example uses a genuine $p$-adic completion.

**Kernels under the stated hypotheses [Expository].** For a legal example take $R=\mathbb Z\times \mathbb Z$, $B=\mathbb Z_p\times \mathbb Z_p$, the componentwise map and $N(u,v)=|u|_p$. Approximation and reflection hold in each coordinate. The completion theorem gives the first-coordinate seminorm, which vanishes at $(0,1)\ne 0$. This illustrates the kernel boundary of the abstract theorem. The endpoint nondegeneracy of the crystalline family is proved in [§6.4.19](#acris-gauss-slope).

#### Return to the chosen family

The public forwarding theorem *GlobalTheory.T.exists_gauss_norm_extension_acris* calls *GaussExt.exists_gauss_acris*. In *GaussCore.norm_eq_zpow*, the author uses this forwarder to choose $N_r$ once for all real $r$, choosing the constant zero function outside the admissible interval where the hypotheses are vacuous. For the same *Core*, both periods in the relation $C.j(a)=C.o(x)C.j(b)$ use this very family. The consumer retains $b\ne 0$ and $x\ne 0$ and invokes the endpoint and the right-neighborhood integer slope on each period. It then compares the two homogeneous identities at common radii of that family as in [§6.4.18](#crystalline-tensor-and-lines) and [§6.4.19](#acris-gauss-slope). The named function *gC* has its own choice in *IsGauss.lean* and is used by other consumers. The ratio proof uses the family chosen in *ExistsPowNorm.lean*.

The existence theorem gives a seminorm at each admissible radius and the construction makes the limit independent of approximants. Uniqueness among all functions with the specified Witt restriction, positive definiteness at every admissible radius, and the interior two-sided slope law have their own archive declarations. Tensor injectivity and stable-line regularity use the hypotheses in [§6.4.18](#crystalline-tensor-and-lines). The downstream declaration `IsSstAtOfIsCrysAt` ([§6.4.29](#crystalline-to-semistable)) retains its same-model and finite coefficient-field scope.

**Classical context [Paper].** Fontaine constructs the completed divided-power envelope, and Brinon–Conrad describe the integral subalgebra and its identification modulo every prime power with the corresponding quotient of the completion. Kedlaya proves the fixed-weight Witt Gauss laws, and Kedlaya–Liu extend the weighted Witt construction and explain localization and continuous extension in their Robba-ring setting. The source of the crystalline unit bound, the pair of extension proofs and their actual consumer here is the pinned A2 code. The two hand calculations and hypothesis-deletion examples are textbook contributions. [Source register](../sources/SOURCES.md#acris-gauss-extension-source)

[Chapter 6 module links](#crystalline-period-module) · [Endpoint slope (§6.4.19)](#acris-gauss-slope) · [Adapted Frobenius matrices (§6.4.21)](#6421-why-the-frobenius-matrix-in-an-adapted-basis-is-a-unit) · [First torsion group (§6.4.22)](#6422-reading-the-second-block-on-the-first-torsion-group)

---

### 6.4.21 Why the Frobenius matrix in an adapted basis is a unit

A quasi-logarithm has a Frobenius operation on both coefficients and variables. The archive writes its columns in an adapted basis as $UD$, with $D=\operatorname{diag}(pI_d,I_k)$. The factor $p$ records extra divisibility of the first $d$ columns. To form the dual Frobenius, the archive needs an inverse to $U$ over the original ring, before inverting $p$. It detects each coordinate of a hypothetical residue-field kernel vector, then lifts a determinant unit through the frame. This is a local step in the chapter's $p$-adic divisibility machinery. Its hypotheses are independent of the Gauss seminorm construction for crystalline periods. [Source register](../sources/SOURCES.md#adapted-frobenius-matrix-unit)

#### Two hand calculations [Expository]

Both calculations use the ordered basis $(e_L,e_R)$ of a split free module of rank two. The semilinear map has columns $UD$ for $D=\operatorname{diag}(2,1)$ and the endomorphism $\sigma$ specified in each example. In both examples $s$ is the extension of $\sigma$ to $Q$ that fixes $1/2$. They model the coefficient-ring calculation. The adapted basis in the theorem below is a basis of quasi-logarithms modulo integral series.

**A nonzero kernel correction.** Take $B=\mathbb Z_2[t]/(t^2-2t)$, $O=\mathbb Z_2$, $\theta(t)=0$, and $Q=B[1/2]$. Let $\sigma$ fix $\mathbb Z_2$ and send $t$ to zero. In the basis $1,t$, $B$ is complete and separated for $(2)$. Its kernel under $\theta$ is $\mathbb Z_2t$, and $(at)^2=2a^2t$. Modulo $2$, $\sigma(a+bt)=a\equiv(a+bt)^2$. Take
$$
U=\begin{pmatrix}1+t&2\\1&5\end{pmatrix},
\qquad UD=\begin{pmatrix}2+2t&2\\2&5\end{pmatrix},
\qquad M=\begin{pmatrix}1&0\\1&1\end{pmatrix}\quad\text{over }\mathbb F_2.
$$
For $w=(1+t,3)^{\mathsf T}$ we have $\sigma(w)=(1,3)^{\mathsf T}$ and $U\sigma(w)=(7+t,16)^{\mathsf T}$. The squared residues of $w$ are $(1,1)^{\mathsf T}$, with image $(1,0)^{\mathsf T}$ under $M$. The target residues $(1,1)$ lift through $O$ as $(1,1)$ with the same square roots, and $w$ is one choice of subsequent lift modulo $J$. The row $(1,0)$ applied to $M$ detects the first input coordinate. On a right-supported input, $M(0,b)^{\mathsf T}=(0,b)^{\mathsf T}$.

We have $\det U=3+5t$ and can lift the inverse of its $\theta$-image by $b'=1/3$. The error $x=(3+5t)/3-1$ is $5t/3$ and $x^2=2(25t/9)$. Thus $(1+x)(1-x)=1-50t/9$ is a unit by the $2$-adic geometric series. Direct multiplication gives $(3+5t)^{-1}=1/3-(5/39)t$. The matrix inverse is this scalar times $\begin{pmatrix}5&-2\\-1&1+t\end{pmatrix}$. The determinant of $UD$ has image $6$ in $O$, hence $UD$ is a nonunit.

**A nontrivial residue Frobenius.** Take $O=B=\mathbb Z_2[\alpha]$ with $\alpha^2+\alpha+1=0$, $\theta=\operatorname{id}$ and $Q=B[1/2]$. The ring is complete in the basis $1,\alpha$. Its reduction is the field $\mathbb F_4$ because the defining polynomial has no root modulo $2$. Elements with nonzero residue are units by lifting a residue inverse and summing a geometric series. Every nonzero element is $2^m$ times such a unit, by taking the smaller valuation of its two coefficients. Products of nonzero elements are therefore nonzero, and $B$ is a discrete valuation ring. The automorphism $\sigma(\alpha)=\alpha^2=-1-\alpha$ fixes $\mathbb Z_2$ and reduces to squaring. Take
$$
U=\begin{pmatrix}\alpha&2\\1&1\end{pmatrix},
\qquad UD=\begin{pmatrix}2\alpha&2\\2&1\end{pmatrix},
\qquad M=\begin{pmatrix}\bar\alpha&0\\1&1\end{pmatrix}\quad\text{over }\mathbb F_4.
$$
For $z=(\bar\alpha,1)^{\mathsf T}$ choose the root lift $w=(\alpha^2,1)^{\mathsf T}$. Since $\alpha^3=1$, squaring its residue gives $z$, and $\sigma(w)=(\alpha,1)^{\mathsf T}$. Then $U\sigma(w)=(\alpha^2+2,\alpha+1)^{\mathsf T}$, with residue $Mz=(\bar\alpha^2,\bar\alpha+1)^{\mathsf T}$. The row $(\bar\alpha^{-1},0)$ applied to $M$ reads off the left input coordinate. On a right-supported input the second row of $M$ reads off the right coordinate. The determinant $\alpha-2$ reduces to $\bar\alpha$. Here $\theta$ is the identity, so the frame lift of the determinant inverse has zero error. Since $(\alpha-2)(\alpha^2-2)=7$, the matrix inverse is $(\alpha^2-2)/7$ times $\begin{pmatrix}1&-2\\-1&\alpha\end{pmatrix}$.

Both examples are scalar frames with injective coefficient embedding in $Q$, denominators powers of $2$, odd integers invertible and $O$ torsion-free. The second has zero frame kernel. Both residue fields are perfect. An instance with the full BFrame record and an algebraically closed ambient field is given below.

#### Frame, adaptation and the matrix hypothesis

Fix a prime $p$, an algebraically closed field $C$ of characteristic zero with a multiplicative valuation $v:C\to\mathbb R_{\ge0}$, and a commutative ring $O$ with an $O$-algebra structure on $C$ that identifies $O$ with the valuation integers. The map $O\to C$ is injective with image the elements of value at most one. Assume $O$ is a domain, $p$ is a nonunit in $O$, and $O$ is separated and complete for $(p)$. Fix a pretilt element $\varepsilon$ with a primitive system of $p$-power roots of unity and any BFrame $F$ for it. Write $B=F.B$, $Q=F.Q$, $\iota:B\hookrightarrow Q$, $\theta=F.\theta$, $\sigma=F.\sigma$ and $s=F.s$. The full record includes $a:A_{\inf}\to B$ with $\theta a$ the Fontaine map and $\sigma a=a\varphi$ for Witt Frobenius $\varphi$. It includes $\tau\in B$ with $p\tau=a(\mu(\varepsilon))$ and $\tau^2=0$, where $\mu(\varepsilon)$ denotes the cyclotomic Witt element. Every $b\in B$ has the form $a(x)+\tau a(y)$. The remaining clauses are $\tau a(y)=0$ exactly when $\mu(\varepsilon)\mid y$, and $\tau\mid a(x)$ exactly when $\mu(\varepsilon)\mid x$.

The scalar frame gives a surjective $\theta$, an injective $\iota$, denominators in $Q$ cleared by powers of $p$, invertibility of $p$ in $Q$ and of integers prime to $p$ in $B$, and $p$-torsion freeness of $O$. It requires $B$ separated and complete for $(p)$ and
$$
x\in\ker\theta\ \Longrightarrow\ \exists y\in\ker\theta,\quad x^p=py.
$$
This last law follows in a divided-power ideal from $x^p=p!\gamma_p(x)$. Also $s\iota=\iota\sigma$ and $\sigma(b)-b^p\in pB$ for all $b\in B$.

For any $p$-divisible group $G$ over $O$, fix a QLog chart $c$ of dimension $d$ and a lift $\mu'$ of its law $\mu=c.\mu$. The condition IsLift gives zero constants, the right unit law, symmetry and a formal group law after reduction. Require also $\theta(\mu'_i)=\mu_i$ coefficientwise. For an ideal $N$ of $B$ write $f\in[N]$ if all coefficients are in $\iota(N)$. Put $\operatorname{lin}_i f=[X_i]f$ and $\delta_{\mu'} f=f(\mu'(X,Y))-f(X)-f(Y)$, extending coefficients to $Q$ as needed. A quasi-logarithm for $N$ has zero constant term, linear coefficients in $\iota(N)$, and $\delta_{\mu'} f\in[N]$.

For any $k\ge0$, let $I=L\sqcup R$ with $L=\operatorname{Fin}(d)$ and $R=\operatorname{Fin}(k)$ tagged disjointly. Fix $e_l\in Q[[X_1,\ldots,X_d]]$ for $l\in I$. The condition IsBasis requires that each $e_l$ is a quasi-logarithm for $B$ and every such $f$ admits a unique $b\in B^I$ with $f-\sum_l\iota(b_l)e_l\in[B]$. The condition IsAdapted requires $\delta_{\mu'}e_i\in[\ker\theta]$ and $\operatorname{lin}_j e_i=\delta_{ji}$ for each $i\in L$ and each variable $j$. Define $\Phi f$ by applying $s$ to the coefficients and substituting $X_j^p$ for $X_j$. For a matrix $U$ over $B$ on $I$, put
$$
E_m=\Phi e_m-\sum_l\iota((UD)_{lm})e_l,\qquad D=\operatorname{diag}(pI_d,I_k).
$$

**Theorem (adapted Frobenius matrix).** For every choice of the data above, if $E_m\in[B]$ for all $m\in I$ and $E_m\in[pB]$ for all $m\in L$, then $U$ is invertible over $B$. The proof produces the first block from coefficients and the second from a cotangent test. Lemma 4 identifies the archive results used for that test. [Lean, read] [Source register](../sources/SOURCES.md#adapted-frobenius-matrix-unit)

#### Lemma 1. Reflection of units along the frame

Suppose $\theta(b)$ is a unit. Surjectivity lifts its inverse to $b'\in B$, so $x=bb'-1$ belongs to the kernel. The frame gives $x^p=py$ with $y$ in the kernel. For any $a\in pB$, the sums $\sum_{i=0}^{n-1}a^i$ give compatible residues at increasing precision. Completeness gives a limit, and separatedness makes its product with $1-a$ equal to $1$, since the finite products equal $1-a^n$. Applying this to every multiple of $a$ proves $pB\subseteq\operatorname{Jac}(B)$. In particular $1-(-x)^p=1-(-1)^ppy$ is a unit. Now
$$
(1+x)\sum_{i=0}^{p-1}(-x)^i=1-(-x)^p.
$$
The product on the left is a unit in a commutative ring, so its first factor $bb'$ is a unit, as is $b$. The lifting uses the divisibility $x^p=py$. The extra conclusion $\theta(y)=0$ is part of the frame.

#### Lemma 2. Lifting root coordinates

The units of the valuation ring are the elements of value one, since both an element and its reciprocal must have value at most one. The elements of value strictly less than one form an ideal by the valuation laws, so they form the unique maximal ideal. Write $\mathfrak m$ for that ideal, $\kappa=O/\mathfrak m$ for the residue field, $\rho:B\to\kappa$ for the composite with $\theta$, and $J=\ker\rho$. Since $p$ is a nonunit in $O$, $pB\subseteq J$. For $a\in O$ choose a root $z$ of $T^p-a$ in $C$. Then $v(z)^p=v(a)\le1$, hence $v(z)\le1$ since $p>0$. Thus $z$ comes from $r\in O$ and injectivity gives $r^p=a$. The argument includes $a=0$. Given $x\in\kappa$, lift it to $a\in O$, choose such $r$ and lift $r$ along $\theta$ to $w\in B$. This gives $\rho(w)^p=x$. For all $b\in B$,
$$
\rho(\sigma(b))=\rho(b)^p
$$
because the error is in $pB$. Therefore $\sigma$ preserves $J$ and $\sigma(b)\in J$ implies $b\in J$, since a field has no nonzero nilpotents. This identity is in the residue field of $O$.

#### Lemma 3. Detecting the first block by coefficients of $X_i^p$

**Weighted coefficient integrality.** For a quasi-logarithm $f$ for $N$, differentiate the composite $f(\mu'(X,Y))$ with respect to $Y_i$ and set $Y=0$. Put $A_{ji}=\partial_{Y_i}\mu'_j(X,0)$. The resulting row has entries
$$
g_i=\sum_j(\partial_j f)\,\iota(A_{ji})
    =\partial_{Y_i}(\delta_{\mu'} f)(X,0)+\operatorname{lin}_i f.
$$
The first identity uses $\mu'(X,0)=X$ and the formal chain rule, which follows by differentiating monomials and comparing coefficients. The coefficient of $X^\alpha$ in the derivative of the coboundary is exactly its coefficient at $X^\alpha Y_i$. Thus $g_i\in[N]$. Symmetry gives $\mu'(0,Y)=Y$, so $A(0)=I_d$. The series $\sum_{n\ge0}(I_d-A)^n$ defines its inverse over $B$, coefficientwise, since the $n$th power contributes only in degrees at least $n$. Multiplication by this inverse preserves coefficient membership in $\iota(N)$, since each coefficient uses finite sums of products by $\iota(B)$. Therefore every coefficient of $\partial_j f$ belongs to $\iota(N)$. Reading the coefficient at $\alpha-\mathbf e_j$ when $\alpha_j>0$ proves $\alpha_j[X^\alpha]f\in\iota(N)$, and for $\alpha_j=0$ the assertion is zero. The archive solves the same row equation by a unit determinant and the constant-coefficient criterion for formal series.

**The coordinate rows.** Write $M=\rho(U)$ entrywise. For $i\in L$ choose $c_l\in B$ with $\iota(c_l)=p[X_i^p]e_l$ by weighted coefficient integrality. The coefficient of $X_i^p$ in $\Phi e_m$ is $s(\operatorname{lin}_i e_m)$. If $m\in L$ this equals $\delta_{im}$ and the column of $UD$ is $p$ times that of $U$. The stronger error condition and injectivity of $\iota$ yield
$$
\delta_{im}-\sum_lU_{lm}c_l\in pB.
$$
If $m\in R$, the linear coefficient is integral and $s$ preserves the embedded $B$ because $s\iota=\iota\sigma$. As the error lies in $[B]$, so does the indicated coefficient of the combination. Multiplying by $p$ and using injectivity gives $\sum_lU_{lm}c_l\in pB$. Consequently $(\rho(c_l))_l M$ is the $i$th coordinate row. If $U\sigma(w)\in J^I$, multiply its zero residue by this row to obtain $\rho(w_i)^p=0$, hence $w_i\in J$. This proves the first-block supplier. Both column congruences hold modulo $pB$ before passage to the residue field.

#### Lemma 4. Detecting the second block by the dual Lie coordinates

Take $b\in B^R$, write $\widetilde b=(0,b)$, and assume $W=U\sigma(\widetilde b)$ has all coordinates in $J$. Write $\delta'=\delta_{\mu'}$ and $\delta=\delta_\mu$. The integer frame and `frame_fraction_map` extend $\theta$ to $\Theta:Q\to C$. Indeed the frame identifies $Q$ with $B[1/p]$, and $\theta$ followed by $O\hookrightarrow C$ sends $p$ to a unit. The identity map of $O$ also gives a scalar frame with $C=O[1/p]$. To see denominator clearing here, use $v(p)<1$ and multiply a given element of $C$ by a sufficiently large $p$-power. Integers prime to $p$ are units in $O$ by Bézout and locality, and the identity kernel is zero. Hence the required frame clauses follow from the hypotheses on $O$ and $C$.

Coefficient transport makes each $e_l^C=\Theta(e_l)$ a quasi-logarithm for $\mu$ and gives $\delta e_i^C=0$ on $L$ by adaptation. The geometric supply `quasiLogarithm_secondBlock_tangent_basis_dual_lie` gives an $O$-basis $(\lambda_j)_{j\in R}$ of $\operatorname{Lie}(G^\vee)$ with $c.\operatorname{IsLie}(e_j^C,\lambda_j)$. The chart's `IsLie` tests an integral representative of $p^n e_j^C-e_j^C\circ[p^n]$ at every level $n$. Its value on a dual point with prescribed differential gives the pairing with $\lambda_j$ modulo $p^n$.

Set $f=\sum_{j\in R}\iota(b_j)e_j$. Semilinearity gives
$$
\Phi f-\sum_l\iota(W_l)e_l=\sum_{j\in R}\iota(\sigma(b_j))E_j\in[B].
$$
Here the right block of $D$ is the identity. There is a series $T$ over $B$ whose image is the left-hand side, and a series $F_1$ over $B$ whose image is $\delta'f$, by coefficientwise integrality. The archive gives $\delta'\Phi f-\Phi\delta'f\in[pB]$ by comparing the two substitutions with entries $(\mu'_i)^p$ and $\Phi\mu'_i$ in $s(f)$. The pure $X$ and pure $Y$ terms commute with $\Phi$ and cancel. The two substitution tuples have zero constants and agree modulo $pB$ by the coefficient Frobenius relation and characteristic-$p$ powering. The Lean proof applies `GlobalTheory.KatzCongr.subst_sub_in` with ideal $pB$. In this special case one can see the denominator control directly. For any formal series $a,h$ over $B$ and positive integer $n$, expand
$$
(a+ph)^n-a^n=n\sum_{j=1}^{n}\binom{n-1}{j-1}\frac{p^j}{j}a^{n-j}h^j.
$$
The fraction $p^j/j$ denotes an element of $pB$. Indeed write $j=p^r m$ with $m$ prime to $p$ and use $r<j$ and the unit $m$. Applying this identity to one variable at a time in a monomial difference produces a factor of its exponent in that variable, times a series over $pB$. The weighted coefficient of $s(f)$ times that exponent is integral by Lemma 3 and $s\iota=\iota\sigma$. Thus each monomial contribution to the substitution difference lies in $[pB]$. Both substitution tuples have zero constants, so each coefficient involves only finitely many monomials.

Take $t=\theta(T)$. To see the exact congruence, lift the integral series $\delta'e_l$ to series $g_l$ over $B$. Then, after bringing all integral terms back to $B$ using $\iota$,
$$
\delta_{\mu'}T=\sigma(F_1)(Z^p)+H-\sum_l W_l g_l
\qquad\text{with all coefficients of }H\text{ in }pB.
$$
Here $Z=(X,Y)$ and $\sigma(F_1)$ means coefficientwise action. Reduction along $\rho$ kills $H$ and the terms with $W_l$. Thus the coefficient of $\delta t$ at $p\beta$ is $\theta([Z^\beta]F_1)^p$ modulo $\mathfrak m$, and the remaining coefficients have zero residue. The linear coefficients of $t$ also have zero residue. Indeed $\Phi f$ has no linear terms, each $e_l$ has integral linear coefficients, and $W_l\in J$.

Write bars for reduction from $O$ to $\kappa$, and consider $\overline t$ over the reduced law $\overline\mu$. Every derivative of the reduced coboundary is zero since its support consists of exponents divisible coordinatewise by $p$. Differentiating in $Y$, setting $Y=0$ and using the vanishing linear coefficients of $\overline t$ gives the row equation $d\overline t\,A=0$ with $A(0)=I_d$, as in Lemma 3. Hence all partial derivatives of $\overline t$ vanish. Any coefficient whose exponent has a coordinate that is not divisible by $p$ occurs multiplied by a nonzero scalar in one of these partial derivatives and is zero. Therefore $\overline t$ itself has support in the exponents $p\beta$.

For every such exponent choose an integral $p$th root of the corresponding coefficient of $t$ by Lemma 2 and use it as the coefficient of an integral series $u$ at $\beta$. Then $\overline t=\overline u^p$. This equality follows by applying the finite characteristic-$p$ sum rule to the finitely many monomials relevant to each coefficient. Since composition with the zero-constant reduced law commutes with powering, $\delta_{\overline\mu}\overline t=(\delta_{\overline\mu}\overline u)^p$. Compare coefficients at $p\beta$ with the congruence for $\delta t$ and use injectivity of Frobenius in $\kappa$. This gives $\theta(F_1)-\delta u$ coefficientwise in $\mathfrak m$.

Applying $\Theta$ to $\iota(F_1)=\delta'f$ identifies the image of $\theta(F_1)$ in $C$ with the coboundary of $\sum_j\theta(b_j)e_j^C$. The second geometric supply `tangent_coords_nonunit_alt` takes this coefficientwise difference with the integral coboundary $\delta u$, the quasi-logarithms $e_l^C$, the left logarithms and the right Lie basis. It concludes $\theta(b_j)\in\mathfrak m$ for every $j\in R$. This proves the second-block implication given the two named geometric results. [Source register](../sources/SOURCES.md#adapted-frobenius-matrix-unit)

#### Proof of the theorem

If $\theta(\det U)$ is a nonunit, entrywise reduction commutes with determinant and gives $\det M=0$. A singular square matrix over $\kappa$ has a nonzero kernel vector $x$. Indeed, injectivity would imply bijectivity by finite-dimensional rank-nullity, and an inverse would give nonzero determinant. In size zero the determinant is $1$ by the empty-product convention.

Choose $w_l$ as in Lemma 2 with $\rho(w_l)^p=x_l$ for every $l\in I$. Then $\rho(U\sigma(w))=Mx=0$, since $\rho(\sigma(w_l))=x_l$. Lemma 3 forces all left coordinates of $w$ into $J$. Write $w=w_L+w_R$ by extending both blocks by zero. As $\sigma(J)\subseteq J$, all coordinates of $U\sigma(w_L)$ belong to $J$. Subtract this vector from $U\sigma(w)$ to obtain $U\sigma(w_R)\in J^I$. Lemma 4 forces all right coordinates of $w$ into $J$. Thus $x_l=\rho(w_l)^p=0$ for all $l$, contradicting the choice of $x$. This proves that $\theta(\det U)$ is a unit. Lemma 1 lifts it to a unit determinant, and $(\det U)^{-1}\operatorname{adj}(U)$ is a two-sided inverse.

#### Remarks and the original consumer

**A witness on the original objects.** Take $C=\mathbb C_p$ with its extended $p$-adic absolute value and $O$ its valuation integers. The ideals $p^nO$ are the closed balls of radii $|p|^n$, since division by $p^n$ gives the reverse inclusion. Hence $O$ is separated and complete for $(p)$. Start at $1$, choose a primitive $p$th root of unity, and recursively take a $p$th root of the last chosen root. For $n\ge1$, a root of a primitive root of order $p^n$ has order $p^{n+1}$, by the order formula for $p$th powers. All chosen roots are units of $O$. Their reductions modulo $p$ form $\varepsilon$ in the pretilt, and untilting the shifted sequence at index $n$ gives the original root there, since its exact lifts satisfy $\zeta_{n+r}^{p^r}=\zeta_n$ for every $r$. The archive's `exists_bFrame` provides the frame over this $O$.

For the height-zero group take $G.A(n)=O$ with the unit Hopf algebra and identity restrictions. The counit is the identity, so its augmentation ideal is zero. Its levels have rank $1=p^{n\cdot0}$ and the torsion ideals and restriction kernels are zero. Take $d=k=0$. The evaluations are the constant-coefficient identifications $O[[\varnothing]]\cong O$ and $O[[\varnothing]]\cong O\otimes_O O$. All variable and law conditions are vacuous. In the filtration condition for evaluation one can take degree cutoff $1$, and in the chart's kernel condition any level works since evaluation is injective. A series in zero variables with zero constant coefficient is zero. Thus the empty family is the adapted basis with unique coordinates and the empty matrix satisfies the column conditions and has determinant $1$. This witnesses the theorem's domain, including its zero-size boundary. The two rank-two calculations above exercise both blocks in coefficient frames. [Source register](../sources/SOURCES.md#adapted-frobenius-matrix-unit)

**The general matrix lemma modulo $p$.** In a separated $p$-adically complete commutative ring, a square matrix invertible modulo $pB$ is invertible over $B$. Lift an inverse to the reduced determinant and invert the resulting product in $1+pB$ by a geometric series. The converse is reduction. In the adapted argument the two smallness proofs supply invertibility over $B/J$. The quotient $B/pB$ can have nonzero nilpotents, as witnessed by $\bar t$ in the first example. The frame kernel law makes each element of $\ker\theta$ nilpotent modulo $pB$, and completeness puts $pB$ in the Jacobson radical. Lemma 1 gives the final lift and shows that $J$ is the ideal of nonunits of $B$. Hence $B$ is local with maximal ideal $J$, and $B/pB$ is local with maximal ideal $J/pB$. Over these rings, invertibility of $U$ over $B$, $B/pB$ and $\kappa$ is therefore equivalent. The general lifting lemma alone supplies no test for invertibility over either quotient.

**Deleting completeness in Lemma 1.** Take the subring $B$ of $\mathbb Q_p[T]$ generated over $\mathbb Z_p$ by $g_n=T^n/n!$ for all $n\ge1$, with $\theta$ the constant term to $\mathbb Z_p$ and $Q=B[1/p]=\mathbb Q_p[T]$. Products of generators are integer multiples of the generator of the summed degree by the multinomial formula, so kernel elements are finite $\mathbb Z_p$-linear combinations of positive-degree generators. In $g_n^p$, the coefficient of $g_{pn}$ is divisible by $p$ because $v_p((pn)!)-p v_p(n!)=s_p(n)\ge1$, where $s_p(n)$ is the sum of base-$p$ digits. The factorial identity follows by counting multiples of each power of $p$. Mixed multinomial terms of the $p$th power of any such combination have coefficients divisible by $p$, since all individual exponents are less than $p$. Thus $x^p/p\in\ker\theta$ for every kernel element. The remaining frame conditions, apart from completeness, follow from the specified embedding, localization, and target. In particular, separation follows degree by degree from $\bigcap_m p^m(1/n!)\mathbb Z_p=0$. But $1+T$ maps to $1$ and is a nonunit already in $\mathbb Q_p[T]$. The partial sums of $\sum_{n\ge0}(-T)^n$ are Cauchy since $T^n=n!g_n$ and $v_p(n!)$ tends to infinity. A limit in $B$ would invert $1+T$, proving the failure of completeness.

**Deleting the kernel law in Lemma 1.** Take $B=\mathbb Z_p\times\mathbb Z_p$, $\theta$ the first projection, and $Q=\mathbb Q_p\times\mathbb Q_p$. Every other scalar frame condition holds, including completeness and separation. The kernel element $(0,1)$ is idempotent and lies outside $pB$. The element $(1,0)$ has unit image and is a nonunit in $B$.

**Where the inverse is used.** In *HasPeriodIntegral.lean*, *GlobalTheory.QLog.WindowMat.window_matrices* starts with $G$ and $G^\vee$ connected. It chooses a chart, an adapted basis over the valuation integers and its lift, then $U$ with exactly the two column conditions of the theorem. It invokes *GlobalTheory.T.frobenius_matrix_isUnit_adapted_basis* on that same matrix. The result *hUu* goes into the window record and is passed to *isNil_dual_frobenius_alt* for $(U^{\mathsf T})^{-1}\operatorname{diag}(I_d,pI_k)$. The forward matrix is $UD$. The period equations preserve this order of factors, for example $\sigma(Y)=DU^{\mathsf T}Y$. The later *prismaticDieudonneHodge* proof passes *window_matrices* to *hasDatum_biconn_of*. That consumer forwards the same $U$ and its unit proof to *window_lift_to_fontaineAinf_matrices*, whose first step lifts a unit matrix modulo $\tau$ to $A_{\inf}$. Chart, law lift, adapted basis, normalized-column existence and the nilpotence arguments are separate inputs here.

**Classical context and reading status.** Fontaine constructs the universal completed divided-power thickening. The Jacobson radical criterion and the determinant criterion give the scalar and matrix lifting steps in this setting. Zink's normal decomposition has an invertible normalized Frobenius matrix by the display generation axiom. Scholze and Weinstein define the quasi-logarithm map and its projection to the logarithm of a lift. Here the coordinate test is proved for the archive's series and chart, and the two named geometric results supply the bridge to the dual Lie algebra. Local R3 [Lean, read] covers the unit argument, the first block, the second block through the named inputs in Lemma 4 and the indicated consumer calls. The archive is due to Levent Alpöge with Claude. This subsection records an author-level reading and uses expository examples. The static import path from Main reaches the module. Declaration-level dependence of the exported theorem, local kernel replay and peer review are separate verification questions. [Source and attribution register](../sources/SOURCES.md#adapted-frobenius-matrix-unit)

### 6.4.22 Reading the second block on the first torsion group

The second-block argument in §6.4.21 compares a linear combination of quasi-logarithms with the coboundary of a single integral series. The coboundary has two blocks of variables, whereas the chart evaluates series in one block on $G[p]$. Repeated addition converts the coboundary into the required series. On $G[p]$, multiplication by $p$ factors through the identity section, and a normalized Cartier dual functional kills the resulting constant.

For example, a height-two formal group at $p=2$ gives a quasi-logarithm whose first defect reduces to $x^2$ in $(O/2O)[x]/(x^4)$. Extracting the coefficient of $x^2$ gives $1$. The differential of this coefficient functional generates the dual cotangent module modulo $2$, so the value detects a Lie vector with unit coordinate. We will compute this example and a product example after the proof.

#### The chart, the defect, and the fixed basis

Let $p$ be prime, $C$ an algebraically closed field of characteristic zero with an $\mathbb R_{\ge 0}$-valued multiplicative valuation $v$, and $O$ its valuation integers. Assume $O$ is a domain, is $p$-adically complete and separated, and has $p$ as a nonunit. Write $\mathfrak m$ for its maximal ideal. Let $G$ be a $p$-divisible group over $O$, with level algebras $A_n$ representing $G[p^n]$, and let $c$ be its given $d$-variable chart with formal law $\mu$. Its maps $\operatorname{ev}_n$ and $\operatorname{ev}_{2,n}$ evaluate one and two blocks in $A_n$ and $A_n\otimes_O A_n$. They send sufficiently high degree tails into any prescribed $p^a$ multiple. They send the variables to the chart coordinates and identify the law with the coproduct on those coordinates. The full chart also requires the coordinates to be compatible under restriction, have augmentation zero and have powers divisible by $p$. Each one-block evaluation is surjective. For any $m,N$, some level has the property that every series in the evaluation kernel has all coefficients of total degree less than $N$ divisible by $p^m$.

Independently of the choice of $E$, the original window fixes the primitive root system and the corresponding $B$-frame $\mathcal F$ over $O$. For the local theorem take any commutative $O$-algebra $E$ satisfying the archive's $\operatorname{IsFrame}(p,E,\operatorname{id}_O)$. Its coefficient map $\iota:O\to E$ is injective, $p$ is invertible in $E$, and every element of $E$ becomes integral after multiplication by a power of $p$. The frame also requires prime-to-$p$ natural numbers to be units in $O$, $p$-torsion freeness and $p$-adic completeness of $O$, and surjectivity and the divided-power condition for the map $\operatorname{id}_O$. The latter two conditions hold for the identity map. In the consumer the original $B$-frame $\mathcal F$ stays in place and $E=C$ via the frame comparison $\Theta:\mathcal F.Q\to C$. Let $L=\operatorname{Fin}(d)$ and $R=\operatorname{Fin}(k)$. A quasi-logarithm here has zero constant, integral linear coefficients, and coefficientwise integral coboundary
$$
\delta g(X,Y)=g(\mu(X,Y))-g(X)-g(Y),
$$
with the law mapped to $E$ when appropriate. These are the conditions of $\operatorname{QL}(\mu,\top,g)$. Define $D_n g=p^n g-g\circ[p^n]_\mu$, where $[a]_\mu$ denotes the $a$-fold formal sum of $X$.

Write $M=\omega(G^\vee)$ for the inverse limit of the augmentation cotangent modules of the Cartier dual levels. Thus $\operatorname{Lie}(G^\vee)=\operatorname{Hom}_O(M,O)$. At level $n$, an element $\phi$ of the dual Hopf algebra is an $O$-linear functional on $A_n$. Its differential $d_1\phi$ is the class of $\phi-\phi(1)\epsilon_n$ in the dual augmentation ideal modulo its square, where $\epsilon_n$ is the counit of $A_n$. The map $d_1$ is surjective onto the level cotangent module. Write $w_n$ for the projection of $w\in M$. The relation $c.\operatorname{IsLie}(g,\lambda)$ requires integral coefficients for $D_n g$ at every $n$ and, for every $n,w,\phi$ and integral series $r$ with $d_1\phi=w_n$ and $\iota(r)=D_n g$, requires
$$
\lambda(w)-\phi(\operatorname{ev}_n r)\in p^n O.
$$
Here $\iota$ on series acts coefficient by coefficient. Every integral representative is covered, and injectivity makes it unique. [Source register](../sources/SOURCES.md#tangent-coordinate-nonunits)

#### An integral coboundary comparison forces nonunit coordinates

**Lemma [Lean, read].** Fix a family $(e_i)_{i\in L\sqcup R}$ of quasi-logarithms and a given $O$-basis $(\lambda_j)_{j\in R}$ of $\operatorname{Lie}(G^\vee)$. Assume that each original left logarithm has $\delta e_i=0$ and that $c.\operatorname{IsLie}(e_j,\lambda_j)$ holds for each right index. For every $b:R\to O$ and every $s\in O[[X]]$, set $f=\sum_{j\in R}\iota(b_j)e_j$, the combination with zero left support. Suppose every coefficient of $\delta f-\iota(\delta s)$ is the image of an element of $\mathfrak m$. Then every $b_j$ is in $\mathfrak m$. This is `TangentIndep.tangent_coords_nonunit` and its forwarding theorem `T.tangent_coords_nonunit_alt`. [Source register](../sources/SOURCES.md#tangent-coordinate-nonunits)

**Proof.** For $k=0$ the conclusion is empty. Defects are linear in the series. At each level, sum the integral representatives of the right defects with coefficients $b_j$. Evaluating this sum and summing the congruences for the same $n,w,\phi$ gives the Lie relation for $\lambda=\sum_j b_j\lambda_j$. Injectivity gives the relation for every representative of the summed defect. This is the finite-sum application of `LieLin.main`. The sum also satisfies the quasi-logarithm conditions by linearity of constant and linear coefficients and of the coboundary. The left logarithms retain their zero coboundaries and have coefficient zero in this computation.

Choose one series $T\in O[[X,Y]]$ with coefficients in $\mathfrak m$ satisfying $\delta f=\iota(\delta s+T)$. For a series $g$ over either ring, telescoping the identity for $\delta g$ along $[a]_\mu X$ gives
$$
g([p]_\mu X)=g(0)+p g(X)+\sum_{a=0}^{p-1}\delta g([a]_\mu X,X).
$$
The constant of $\delta g$ is $-g(0)$, hence $f(0)=\iota(s(0)-T(0,0))$. Substitution by zero-constant tuples commutes with coefficient maps and uses finitely many monomials in each coefficient. Applying the identity first to $f$ and then to $s$ gives a representative of $D_1 f$ over $O$,
$$
r=T(0,0)+p s-s\circ[p]_\mu-\sum_{a=0}^{p-1}T([a]_\mu X,X).
$$
In the archive, `s'` is first formed as the negative of the constant $s(0)-T(0,0)$ and the telescoping sum of $\delta s+T$. The second telescoping identity cancels the two occurrences of $s(0)$ in this expression. The constant of the residual series stays visible in $r$.

Evaluation after $[a]_\mu$ agrees with pullback by multiplication by $a$ on $G[p]$. For the variables, use induction on $a$, starting with the augmentation. In the induction step, compare evaluation after substituting $([a]_\mu X,X)$ with two-block evaluation followed by multiplication-by-$a$ on the first tensor factor and multiplication in $A_1$. They agree on the variables by the induction hypothesis and hence on polynomials. Truncate a series to agree with both evaluations modulo $p^m$ for each $m$. The degree cutoff survives the zero-constant substitution, and the finite projective algebra $A_1$ is separated. The coproduct identity now gives the induction step. Applying the same truncation to one-block series gives the asserted equality of evaluations. In particular $\operatorname{ev}_1(s\circ[p]_\mu)=s(0)\,1$, by the torsion condition and the augmentation of the chart coordinates.

Fix $w\in M$. Lift $w_1$ to a Cartier dual functional $\phi_0$ and set $\phi=\phi_0-\phi_0(1)\epsilon_1$. The differential stays $w_1$ and $\phi(1)=0$. Each $T([a]_\mu X,X)$ has all coefficients in $\mathfrak m$. Truncate such a series to match its evaluation modulo $pA_1$. The polynomial evaluates into $\mathfrak m A_1$ by $O$-linearity, and the error lies in $pA_1\subseteq\mathfrak m A_1$. This finite truncation works for a nondiscrete valuation. In the formula for $r$, $\phi$ kills both constants and sends $ps$ after evaluation into $pO$. Thus $\phi(\operatorname{ev}_1 r)\in\mathfrak m$, so the $n=1$ Lie congruence gives $\lambda(w)\in\mathfrak m$.

The archive's `PDiv.omega_finite_projective` applies to $G^\vee$ under the given valuation and completeness hypotheses. It uses injectivity on cotangents along multiplication by $p$ to get a $p$-torsion-free inverse limit, and lifts generators of the level-one quotient by adic completeness. Total divisibility in $O$ gives torsion freeness, hence flatness. Over the local ring $O$, $M$ is finite free. In any basis $(w_a)_a$ with dual basis $(w_a^\vee)_a$, the expansion $\lambda=\sum_a\lambda(w_a)w_a^\vee$ belongs to $\mathfrak m\,\operatorname{Hom}_O(M,O)$. Taking coordinates in the original $(\lambda_j)_j$ gives $b_j\in\mathfrak m$ for every $j$. Nonunits in a local ring form precisely its maximal ideal. [Source register](../sources/SOURCES.md#tangent-coordinate-nonunits)

#### First calculation. A nonzero tangent in dimension one [Expository]

Use $p=2$, $C=\mathbb C_2$ and $O=\mathcal O_{\mathbb C_2}$. The ideals $2^nO$ are the closed balls of radii $2^{-n}$, so $O$ is $2$-adically complete and separated. Start with $\zeta_0=1$ and $\zeta_1=-1$, and successively choose $\zeta_{n+1}^2=\zeta_n$. Each $\zeta_n$ has exact order $2^n$. Their reductions modulo $2$ give the pretilt element, whose $n$-th shifted sequence untilts to $\zeta_n$ since $\zeta_{n+r}^{2^r}=\zeta_n$. Use the archive's $B$-frame $\mathcal F$ from `exists_bFrame`. The scalar frame is $E=C$ over $O$ via $\operatorname{id}_O$. Powers of $2$ clear denominators by the valuation bound, odd integers are units, $O$ is $2$-torsion free, and the identity is surjective with zero kernel.

Over $\mathbb Z_2$ take the height-two formal law with normalized logarithm
$$
\ell(x)=\sum_{r\ge0}\frac{x^{4^r}}{2^r},
\qquad
\mu(x,y)=\ell^{-1}(\ell(x)+\ell(y)).
$$
Hazewinkel's functional equation lemma applies with base $\mathbb Z_2$, fraction field $\mathbb Q_2$, ideal $(2)$, $q=4$, coefficient endomorphism the identity, first coefficient $1/2$ and later coefficients zero. The linear term is $x$, the coefficients in $\mathbb Z_2$ equal their fourth powers modulo $2$, and $\ell(x)-\ell(x^4)/2=x$. The lemma gives integral $\mu$ and $P=[2]_\mu\equiv x^4\bmod 2$, using $\ell(P(x))-\ell(x^4)=2x$ in the comparison (2.8). Here $P$ is integral by substitution into the integral group law. [Hazewinkel, pp. 74–75](https://www.numdam.org/article/AST_1979__63__73_0.pdf#page=2)

Put $P_n=P^{\circ n}$ with $P_0(x)=x$. The algebras $\mathbb Z_2[[x]]/(P_n)$ are free on $1,x,\ldots,x^{4^n-1}$. To divide, reduce modulo $2$, divide by $x^{4^n}$, lift quotient and remainder, and repeat on the error divided by $2$. The $2$-adically convergent sums give division, and reduction at every step gives uniqueness. The same argument for $P(x)-z$ over $\mathbb Z_2[[z]]$ uses the ideal $(2,z)$ and its successive powers. On each graded piece the reduction of the divisor is $x^4$. Divide each coefficient in that graded piece by $x^4$, then lift the resulting quotient and the remainder of degree below four. Iteration gives convergent sums since $\mathbb Z_2[[z]][[x]]$ is $(2,z)$-adically complete coefficientwise with a uniform bound at each stage. Reduction and division at each graded piece also show uniqueness. Substituting $z=P(x)$ identifies the quotient by $P(x)-z$ with $\mathbb Z_2[[x]]$, using the $(2,z,x)$-adic formal series topology. Thus $[2]_\mu$ is finite free of degree $4$. Tate's construction for divisible formal Lie groups applies over $\mathbb Z_2$. Base change the resulting finite free algebras to $O$ to get $A_n$. The restriction $A_{n+1}\to A_n$ imposes $[2^n]=0$, as required by the archive's torsion ideal, and the rank is $4^n$. More explicitly, the torsion ideal on level $n+1$ is generated by the images of the augmentation ideal under multiplication by $2^n$. Here the augmentation ideal is generated by $x$, so the torsion ideal is $(P_n(x))$. These equations and the finite bases persist under base change.

Since $x^{4^n}\in2A_n$, evaluation at $x$ and at the two tensor images converges and satisfies the chart's tail bounds. It is surjective onto $A_n$ by the basis. For the kernel bound, the linear term $2x$ and absence of a constant in $P$ give $P_n\in x(2,x)^n$ by induction. For any $m,N$, take $n\ge m+N$. The polynomial truncation algebra $(O/2^m O)[x]/(x^N)$ receives a map from $A_n$ sending $x$ to $x$, since $P_n$ vanishes there. This reads all coefficients below $N$ modulo $2^m$. The counit and coproduct are those given by $0$ and $\mu$ on the torsion quotients. [Tate, §§1.2, 2.1–2.3, pp. 159, 161–163 and 166](https://math.bu.edu/people/jsweinst/AWS/Files/TatePDivisibleGroups.pdf) [Source register](../sources/SOURCES.md#tangent-coordinate-nonunits)

Keep the left logarithm $\ell$ and set $h(x)=\ell(x^2)/2$ on the right. Its constant and linear coefficients are zero, and
$$
\delta h(x,y)=\frac{\ell(\mu(x,y)^2)-\ell(\mu(x^2,y^2))}{2}.
$$
The two arguments agree modulo $2$ by squaring in characteristic two. If $U\equiv V\bmod 2^a$ with $a\ge1$, then $U+V$ is divisible by $2$ and $U^2-V^2$ by $2^{a+1}$. Thus $U^{4^r}-V^{4^r}$ is divisible by $2^{2r+1}$ for the displayed arguments. Division by $2^{r+1}$ leaves integral coefficients in each summand, and every coefficient sees finitely many summands. This proves the quasi-logarithm condition.

We check $c.\operatorname{IsLie}$ at all levels. Telescoping with $2^n$ in place of $p$ gives an integral representative $r_n$ of $D_n h$ because $h(0)=0$ and $\delta h$ is integral. Put $a_n=\operatorname{ev}_n r_n$. Since $P_n$ is a group endomorphism, $\delta r_n=2^n\delta h-(\delta h)\circ(P_n,P_n)$ over $O$. After evaluation on two tensor factors the second term vanishes, since $P_n=0$ there and $\delta h(0,0)=0$. Thus $a_n$ is primitive modulo $2^n$, meaning that its comultiplication equals $a_n\otimes1+1\otimes a_n$ modulo $2^n$, and has augmentation zero. The map $\phi\mapsto\phi(a_n)\bmod 2^n$ kills products of two dual augmentation elements by the convolution formula, and kills scalars by augmentation zero. It defines a linear map from the level cotangent module to $O/2^nO$. The identity
$$
r_{n+1}=r_n\circ P+2^n r_1
$$
gives $a_{n+1}\equiv G.\operatorname{mulP}(n)(a_n)\bmod 2^n A_{n+1}$. Here $G.\operatorname{mulP}(n):A_n\to A_{n+1}$ is pullback by multiplication by $2$ from $G[2^{n+1}]$ to $G[2^n]$, so it sends $x$ to $P(x)$ by `mulP_res`. The restriction on the Cartier dual algebras sends $\phi_{n+1}$ to $\phi_{n+1}\circ G.\operatorname{mulP}(n)$. Its map on cotangent modules sends $d_{n+1}\phi_{n+1}$ to the differential of that restriction. Hence the residues obtained from a compatible $w=(w_n)_n$ agree under reduction. Completeness produces one $O$-linear functional $\lambda_h$ with those residues. At level zero the algebra is $O$, the defect is zero and the congruence modulo $2^0$ is automatic. This proves the congruence for every $n,w,\phi$, and coefficient injectivity gives it for every integral representative. [Source register](../sources/SOURCES.md#tangent-coordinate-nonunits)

At level one, the functional equation of $\ell$ gives
$$
r_1=x^2+\frac{\ell(x^8)-\ell(P(x)^2)}{2}.
$$
Since $P(x)\equiv x^4\bmod 2$, its square agrees with $x^8$ modulo $4$. Iterating the squaring estimate shows the logarithm difference, divided by $2$, is in $2O[[x]]$. Therefore $a_1\equiv x^2\bmod 2A_1$.

Set $\bar O=O/2O$. In $\bar O[x]/(x^4)$ the tensor-square coproduct is
$$
\Delta x=x+y+x^2y^2,\quad
\Delta x^2=x^2+y^2,\quad
\Delta x^3=x^3+x^2y+xy^2+y^3 .
$$
Indeed the degrees of $\ell$, its compositional inverse, and the two-variable law are $1\bmod 3$. Only degrees $1$ and $4$ survive in this tensor square. The degree-four part of $\mu$ is $(x^4+y^4-(x+y)^4)/2$, whose surviving coefficient is $-3\equiv1\bmod2$. Squaring and cubing give the other two formulas. If $u_i$ is dual to $x^i$, convolution gives $u_2^2=u_1$, $u_2u_1=u_3$ and $u_1^2=0$. So the dual algebra modulo $2$ is $\bar O[u_2]/(u_2^4)$, with cotangent generator $d_1u_2$. Reduction commutes with the augmentation quotient because constants split off by the counit and products of augmentation elements reduce to the corresponding products. The archive identification $M/2M\simeq\omega(G^\vee[2])$ and finite freeness show that $M$ is free of rank one and any lift $w$ of this generator is a basis. In particular take $w$ projecting to the differential of the integral coefficient functional extracting $x^2$. The level-one pairing gives $\lambda_h(w)\equiv1\bmod2$. Thus $\lambda_h$ is a basis of the dual Lie module.

Take the fixed basis $(\lambda_h)$, $b=2$, and $s=2(1+x)$. Then $f=2h$ and the comparison coboundary has coefficients in $2O$. Its residual $T=2\delta h-\delta s$ has constant $T(0,0)=2$, since $f(0)=0$ and $s(0)=2$. The normalized coefficient functional gives $0\bmod2$ on $D_1 f$ evaluated at level one, and the Lie pairing is $2\lambda_h(w)\ne0$. This example has one integral comparison series and a nonzero Lie vector of nonunit coordinate.

#### Second calculation. Two coordinates in a product [Expository]

Use the same $O,\mathcal F,E$ and take the product of two copies of this group with the two original factor charts. Its torsion algebras are tensor products. The product algebra has basis $x_1^i x_2^j$ for $0\le i,j<4^n$, so evaluation is onto. In one or two blocks there are at most four coordinates, each with its $4^n$-th power in $2$ times the target. In a monomial of total degree at least $4m4^n$, some coordinate exponent is at least $m4^n$, giving the required tail bound modulo $2^m$. For $n\ge m+N$, both relations $P_n(x_i)$ vanish in $(O/2^mO)[x_1,x_2]/(x_1,x_2)^N$. Mapping the product algebra there reads the coefficients of degree below $N$ modulo $2^m$. Restriction, augmentation and the coproduct are componentwise. Pull back the left logarithms $\ell(x_1),\ell(x_2)$ and put $h_i=h(x_i)$. The all-level calculation applies to each factor: the defects evaluate as $a_n\otimes1$ and $1\otimes a_n$. Pairing with a tensor product of dual functionals gives the first factor pairing times the second augmentation, or the second pairing times the first augmentation. The dual cotangent modules split as direct sums, since the cross products of augmentation elements vanish in the quotient by the square. The same pairing therefore descends for every functional on the tensor product by linearity, since finite freeness makes the tensor products of dual basis vectors a basis of the functional module. This gives the two Lie functionals $\lambda_i$ and a factor basis $w_j$ with $\lambda_i(w_j)\equiv\delta_{ij}\bmod2$. In particular the two $\lambda_i$ form a basis.

Use right series $(h_1+h_2,h_2)$ and the fixed basis $(\lambda_1+\lambda_2,\lambda_2)$. Choose $\pi\in O$ with $\pi^2=2$. For $b=(\pi,2)$ and $s=2(1+x_1+x_2)$ the combination is $f=\pi h_1+(\pi+2)h_2$. Its comparison coboundary has coefficients in $\mathfrak m$ by integrality of both $\delta h_i$. The first defect evaluated on the first torsion algebra modulo $2$ is
$$
\pi x_1^2+(\pi+2)x_2^2 .
$$
The respective coefficient extractions give $\pi$ and $\pi+2\bmod 2O$. These reduce to zero in the residue field, and $\pi\notin2O$ since $|\pi|_2=2^{-1/2}$. In the fixed Lie basis the coordinate formula takes the first factor coordinate and subtracts it from the second. Applied to $(\pi,\pi+2)$ it gives $(\pi,2)$. The test therefore detects the maximal ideal even when the displayed vector has a coordinate outside $2O$.

#### Deleting the pairing or the integrality hypothesis [Expository]

In the first chart keep $O,\mathcal F,E,\ell$ and the basis $(\lambda_h)$. Remove the right Lie pairing and retain integral right defects at every level. Choose the right series $x$, take $b=1$, and choose $s=x$. The comparison is exactly zero, and every defect is integral since $x$ and $[2^n]_\mu$ are integral. At level one the defect evaluates to $2x$. The normalized functional extracting $x^2$ gives zero, whereas $\lambda_h(w)\equiv1\bmod2$ for the lift $w$ of its differential. The conclusion for $b$ fails with precisely the pairing clause removed.

Now retain the right series $h$ and its full Lie relation, but allow the single comparison series to belong to $C[[x]]$, forming both coboundaries over $C$. Take $b=1$ and $s=h$. The difference is zero again, and the coefficient of $x^2$ in $s$ is $1/2$, which fails the primitive's integrality. These controls use the same actual torsion tower, chart, left logarithm, frame, and basis.

#### The original consumer and the scope of the proof

In `SmallModMaximalOfFrobeniusImageSmall.lean:17–44`, `SmallSecond.small_second` retains the original $B$-frame $\mathcal F$ and comparison $\Theta:\mathcal F.Q\to C$. It uses the basis `lb` returned with `hlb` by `quasiLogarithm_secondBlock_tangent_basis_dual_lie`. The call passes the family $\Theta(e_i)$, `hQL`, `hlb`, `hlog`, the coordinates $\theta(b_j)$, and the single series $u$ supplied by `exists_integral_coboundaryOne_congr_frobenius`. The proof assigns the theorem's $s$ to that exact $u$ and may take the residual $T$ to be $\theta(F_1)-\delta u$, coefficient by coefficient. The equality `key` makes the coboundary of that right combination the image of $\theta(F_1)$. The coefficient condition `hu` supplies the nonunit witnesses after subtracting $\delta u$. The lemma gives the required conclusion for that same coordinate $\theta(b_j)$.

[Paper] Hazewinkel supplies the formal law, and Tate supplies the torsion tower and Cartier duality. Scholze and Weinstein's quasi-logarithm on the universal cover and its projection to the logarithm of a lift give the broader context. The finite-level production proof and the exact series and frame hypotheses here come from Alpöge with Claude. The worked pairings specialize classical Cartier duality and the functional equation lemma. [Scholze–Weinstein, §3.2, pp. 25–26](https://arxiv.org/pdf/1211.6357#page=25)

The local reading has author-level R3 status. In particular `LieLin.main` supplies its first conjunct here. The proof reads one pairing at level one after using the all-level relation to form the linear combination. The height-two and product calculations verify both clauses directly. Kernel replay, declaration-level reachability from Main, independent audit and peer review are separate verification records. The dual Lie basis existence for the original lifted family, the dimension–height identity, and the two nilpotence suppliers stay at the named boundaries of §6.4.21. The Gauss family and Frobenius matrix assembly are cited there. [Source and attribution register](../sources/SOURCES.md#tangent-coordinate-nonunits)

---

<a id="local-record-inertia-polynomial"></a>

### 6.4.23 From a common local record to an inertia polynomial

**Motivation.** The polynomial is supplied in a complex realization of a Weil–Deligne representation, but the vector on which it must vanish lives in a crystalline period module. A single complex quotient can forget scalar components. The proof transports the vanishing using Frobenius, then pulls it back through an injective comparison.

#### Two local calculations [Expository]

Over $K=\mathbb Q_5$, take $K'=K(\sqrt{5})$. Eisenstein gives ramification index $2$. Its Galois involution negates $\sqrt{5}$, so inertia acts on the two-dimensional permutation representation of the quotient by $S(a,b)=(b,a)$. The restriction to $G_{K'}$ is trivial. Since $(K')_0=K$, the crystalline module there has the two standard basis vectors tensored with $1$. The crystalline-to-semistable comparison sends these to constant tensors, with the same inertia action. The vectors $(1,1)$ and $(1,-1)$ give eigenvalues $1,-1$. Thus $q(Z)=Z^2-1$, and for $d=(2,3)$ the coefficient sum is $S^2d-d=(2,3)-(2,3)=0$. Over an unramified quadratic coefficient extension $L=K(u)$, $u^2=2$, the scalar extension of the permutation matrix has the same characteristic polynomial in either embedding. The arithmetic Frobenius on the corresponding unramified period scalar sends $u$ to $-u$, since $u^5\equiv-u\bmod 5$.

Over $K=\mathbb Q_7$, take $K'=K(\alpha)$ with $\alpha^3=7$. The simple root $2\bmod 7$ of $X^2+X+1$ lifts to a primitive cube root $\zeta$ in $K$ by the simple-root lemma in [§6.4.17.1](#64171-from-adic-completeness-to-a-local-norm-solution). Eisenstein gives ramification index $3$. Inertia generates the quotient through $\alpha\mapsto\zeta\alpha$. Its permutation action now has $S(a,b,c)=(c,a,b)$. Again the restricted representation is trivial and $(K')_0=K$, so the basis tensors with period $1$ compare as constants. For each $\lambda=1,\zeta,\zeta^2$, the vector $(1,\lambda^{-1},\lambda^{-2})$ has eigenvalue $\lambda$. The three vectors are independent by the Vandermonde determinant, giving $q(Z)=Z^3-1$. For $d=(1,2,4)$ the successive vectors are $(4,1,2)$, $(2,4,1)$ and $(1,2,4)$, giving $S^3d-d=0$. For the quadratic unramified extension $L=K(u)$ with $u^2=3$, Frobenius on the period scalar again sends $u$ to $-u$, since $u^7\equiv-u\bmod 7$. It fixes $\zeta$. In either example the quadratic scalar comparison can be computed in coordinates. Over $F$, the algebra $F\otimes_K L$ splits by $a\otimes b\mapsto (ab,a\bar b)$, where $\bar u=-u$. Equivalently $1\otimes u$ maps to $(u,-u)$ and the idempotents $(1\otimes1\pm u^{-1}\otimes u)/2$ map to $(1,0)$ and $(0,1)$. Period Frobenius interchanges these factors while fixing the coefficient copy of $F$. With the bases above, the inertia actions in the two components are $(S,S)$, so either comparison component gives $q$, and the other component gives the same zero upon evaluation. In both examples Frobenius acts as the identity on the original period basis and on its representation coefficients, and acts on the unramified *period* scalars by arithmetic Frobenius. The calculations use the usual period invariants for a trivial restriction. The theorem below adds the global record and localization hypotheses. [Brinon–Conrad, §9.3, pp. 146–147](https://math.stanford.edu/~conrad/papers/notes.pdf)

#### Definition and the dependent choice

For each prime $\ell$, [§12.5.1](12-galois-representations-and-local-langlands.md#1251-comparison-with-harristaylor-henniart-shin-and-caraiani) supplies a dependent triple $(P_\ell,A_\ell,T_\ell)$, where $P_\ell$ is a LocPrime, $A_\ell$ a LocAinf over $P_\ell$, and $T_\ell$ a LocTied over the pair. ExistsLocTheoryTied chooses the prime family, then chooses the family over those values, then extracts a witness from each resulting nonempty tie fibre. This is the curried form of choosing one dependent triple at each prime.

The three families form a `LocalGap` at a host $H$. Here `D7` is the unitary-chain record used in [§6.3.2](#632-formal-p7-chain-data-data-sizedata₂-evenceil-and-chaintied). Changing the host index of this gap copies all three families verbatim. With the host $H_0$ and auxiliary $T_0,\pi_0$, the example constructor sets D7.loc, D7.locA and D7.locT to those three families. Conversely a record projects to a gap at any host index. The example witnesses record nonemptiness. Its local index type is empty, so the empty elimination in the `nbr` field supplies no bridge at a pair $(i,w)$. The conditional consumer below takes an actual index $i$ and a place $w$ above its prime. [§19.3.11](19-published-layer-case-studies-ii.md#19311-the-layer-host-of-the-second-constructor)

Fix $D$, an index $i$, $\ell=D.\mathrm{nd}.l(i)$, and a place $w\mid\ell$ of $E=D.\mathrm{host}.E$. Let $B_w$ be the inducing bridge stored at $(i,w)$, with local field $K$, coefficient field $L$, and group map $e_w$ from the decomposition group to $G_K$. Write $O=D.\mathrm{nd}.O(i)$, $F=\overline{\mathbb Q}_\ell$, $\jmath:O\to L$ for the bridge coefficient map, $\eta:O\to F$ for the record coefficient map, and $\iota:F\simeq\mathbb C$ for the chosen ring isomorphism. Writing $k_L:L\to F$ for the inclusion, the first clause of the record's loc_tie gives $k_L\jmath=\eta$. The same square is used on representation entries and polynomial coefficients.

#### Conditional inertia annihilation [Lean, read]

Take a finite extension $K'/K$ inside the chosen algebraic closure, with $G_{K'}\triangleleft G_K$ of finite index, such that the period action of $G_K$ preserves the image of the maximal $\mathbb Q_\ell$-unramified subfield $(K')_0$. Let $r$ be a continuous matrix representation of the record's global group over $O$, with bridge localization $\rho$ on $V=L^m$. Assume crystallinity after restriction as in pc.IsPotCrys. For an element $\gamma$ of the decomposition group lying in inertia, let $p\in O[Z]$ have image under $\iota\eta$ equal to the inertia polynomial of wdAt for this same representation and bridge at $\gamma$. Then for every $d$ in pc.Dpcris of $\rho$,
$$
\sum_{n=0}^{\operatorname{natDegree}p}\jmath(p_n)\,a_{\rm cris}(e_w(\gamma^n))d=0.
$$
Here $a_{\rm cris}$ denotes the diagonal action on $V\otimes_{\mathbb Q_\ell}P_\ell.R.B$. The actual TieInePoly caller derives the polynomial comparison from separate compatibility premises.

**Proof of the crystalline-to-semistable step.** Put $(P,A,T)=(P_\ell,A_\ell,T_\ell)$. The coefficient square identifies the bridge model with the given representation over $F$ entrywise. The restriction criterion yields crystallinity over $K'$. In isPst_of_isCrys the tied domain, fraction-invariant and semistable regularity lemmas apply to this very triple. Here is how the tie supplies regularity.

Write $B=P.R.B$ and $e_B,e_D$ for the crystalline and de Rham comparisons. The fitted core built by exists_fits retains $A.\varepsilon$. Its inclusion $j_C=C.\iota$ and logarithmic period $t_C$ satisfy
$$
e_D(P.\iota_B b)=j_C(e_B b),\qquad e_B(P.t_B)=t_C .
$$
The first equality defines the conjugated inclusion. The second uses uniqueness of the two de Rham logarithms for the same $\varepsilon$, then injectivity of the de Rham comparison and inclusion. The Kummer coefficient $c_g$ already belongs to $\mathbb Z_\ell$. The proof applies the integral scalar comparison `T.zB` directly to `kummer P g` (`KummerNotFrac.lean:95`). Thus the concrete Kummer logarithm $u$ has defect
$$
\sigma_D(g)u-u=e_D(P.\iota_B(c_gP.t_B)),
$$
where $c_g$ is the Kummer coefficient of the chosen tower. By equivariance, $u_0=e_D^{-1}(u)$ has the same defect in the abstract ring. To exclude a crystalline fraction with that defect, the proof first reduces to the full local Galois group. If $y/x$ has the defect, $P.\iota_B(y)/P.\iota_B(x)-u_0$ is invariant and hence a scalar $a\in\mathbb Q_\ell$. Applying the comparison shows that $e_B(y-ax)/e_B(x)$ would realize $u$ under the concrete inclusion. At line 133 the call to `StLat.not_frac` receives the denominator `T.eB x` and the whole corrected numerator `T.eB (y - a • x)`. The concrete log exclusion rules out the resulting equation. Semistable regularity uses the resulting no-fraction lemma in the twisted-shift theorem, reducing the invariant ratio to a crystalline ratio, whose scalar is unramified. Its stable-line unit clause uses the separate Kummer no-coboundary lemma.

A crystalline basis over $(K')_0$ has size $\dim_{\mathbb Q_\ell}V$. Crystalline regularity makes it independent over $B$. Its constant polynomial images in $V\otimes B_{\rm st}$ are fixed over $K'$ and hence lie in $D_{\rm pst}$. A relation over $U=\mathbb Q_\ell^{\rm nr}$ among the images would pull back to a $B$-linear relation, since the constant inclusion and $U\to B$ are injective. So these images give the lower rank bound over $U$. The domain and invariant-ratio clauses of `stRegular` give the matching upper bound via `rank_DpstUr_le`, and the finite-restriction criterion gives the potentially semistable model at $K$.

**Lemma (Frobenius transport for the inertia test).** Suppose $M$ is the potentially semistable module of the resulting model after coefficient enlargement to $L'$. Set $g=e_w(\gamma)$, let $A_g$ be its period action on $M$, and let $q$ be the image of $p$ in $L'[Z]$. Then $J=q(A_g)$ vanishes on $M$.

**Proof.** The archive uses $B_{\rm st}=B[X]$. On constants the Galois and Frobenius actions are those of $P$, transported to the concrete ring by $e_B g=\sigma_B(g)e_B$ and $e_B\phi_B=\phi_{\rm cris}e_B$. On the variable,
$$
gX=X+c_gP.t_B,\qquad \phi_{\rm st}X=\ell X .
$$
Both composites give $\ell X+\ell c_gP.t_B$ since $\phi_BP.t_B=\ell P.t_B$ and $c_g\in\mathbb Q_\ell$. This gives commutation on the polynomial ring and, by the diagonal action and tensor Frobenius, on $M$. Frobenius $\Phi$ on $M$ is $L'$-linear and satisfies $\Phi m(c)=m(\varphi_U c)\Phi$ for multiplication $m(c)$ by $c\in U$. This follows on unramified roots of unity by the prime datum's residue Frobenius and then on $U$. Its injectivity and finite dimension over $U$ make it bijective.

Let $k:M\to W$ send $y$ to $[1\otimes y]$ in the complex scalar extension over $L'$ quotiented by the relations identifying $m(c)$ with $\iota(c)$ for $c\in U$. At inertia the degree in the correction to the Weil action is zero. For the complex inertia operator $R$ this gives $Rk(y)=k(A_g y)$. Iterating and applying the scalar square gives $q_{\mathbb C}(R)k(y)=k(Jy)$. The bridge model equality makes $q_{\mathbb C}$ the characteristic polynomial of $R$, so Cayley–Hamilton gives $k(Jy)=0$.

For embeddings $s:L'\to F$ and $\tau:U\to F$, use additive functionals $f$ satisfying
$$
f(ay)=s(a)f(y),\qquad f(m(c)y)=\tau(c)f(y).
$$
At the original inclusions the rule $b\otimes y\mapsto b\iota(f(y))$ vanishes on the quotient relations, so $f(Jy)=0$. Call this vanishing at $(s,\tau)$. Postcomposing $f$ with a $\mathbb Q_\ell$-automorphism $h$ of $F$ and using $h^{-1}$ gives equivalence with vanishing at $(hs,h\tau)$. Also $J\Phi=\Phi J$, term by term, since $\Phi$ commutes with $A_g$ and fixes its polynomial coefficients as an $L'$-linear operator. The functional $f\Phi$ has type $(s,\tau\varphi_U)$. Conversely, if $f$ has this latter type, then $f\Phi^{-1}$ has type $(s,\tau)$ and $(f\Phi^{-1})(J\Phi y)=f(Jy)$. The two moves give invariance of vanishing with $\tau$ the inclusion under automorphisms fixing $U$, and under those restricting to its arithmetic Frobenius. The stabilizer of the indicator of this property contains the subgroup fixing the finite normal closure of $L^{\prime}$ and is therefore open and closed. Its fixed field lies in $U$ by invariance under the group fixing $U$, and lies in $\mathbb Q_\ell$ by invariance under arithmetic Frobenius. Galois correspondence makes the stabilizer the full group, which acts transitively on the embeddings. Finally, the functionals separate: after extension along $U\to F$ the finite separable algebra action of $L'$ decomposes into embedding components, each detected by its linear dual. Faithfulness of field extension gives $Jy=0$.

**Completion of the proof.** The comparison $\Psi$ extends coefficients from $V$ to $V'$ and sends crystalline periods to constant semistable polynomials. It is injective by flatness over $\mathbb Q_\ell$ and injectivity of both component maps. It maps $d$ into $M$ because $d$ is fixed over $K'$. On pure tensors, $\Psi a_{\rm cris}(g)=a_{\rm st}(g)\Psi$ and $\Psi(bd)=b\Psi(d)$ for $b\in L$ mapped to $L'$. Thus term by term
$$
\Psi((p.\operatorname{map}\jmath)(a_{\rm cris}(g))d)
=q(a_{\rm st}(g))\Psi(d)=0 .
$$
Cancel $\Psi$. The homomorphism $e_w$ carries $\gamma^n$ to $g^n$, and the tensor action carries powers to operator powers. Expanding the polynomial gives the stated sum.

#### Remarks on the call sites and the comparison hypothesis

The arrows point from caller to callee. The existence branch and the conditional consumer branch have different starting data.

~~~text
record_nonempty
  -> localGap_nonempty -> exists_locTheory_tied -> exists_locPrime_tied
  -> record_nonempty_of_localGap -> exampleRecord -> exampleRecordOfData

locComp_of_isRc_classMapD_cenLoc
  -> tieInePoly_of_characterChoice -> TieInePolyPin.main_alt_alt
     -> inePol_eq_wdAt_alt -> wdAt_indep_bridge
     -> inertiaPolynomial_kills_potentiallyCrystalline_module -> KillLocal.main
        -> pst_of_pc -> isPst_of_isCrys -> stRegular -> kummer_not_frac
        -> charPol_upRep_of_isPstAt
        -> aeval_stRep_eq_zero -> mk_aeval / kills_frob / letterHom_eq_zero
        -> aeval_eq_zero_of_kills_Dpst -> stMap_crisIncl_aeval
~~~

**Deleting the coefficient comparison.** In the $7$-adic example take $O=L=\mathbb Q_7(u)$ with $u^2=3$ for this field calculation. Fix the inclusion $L\subset F$ and $\jmath=\mathrm{id}$. Independently choose $\eta$ by $u\mapsto-u$. The square differs by $2u\ne0$ on $u$. To see failure on the action itself, put $H=\begin{pmatrix}1&u\\0&1\end{pmatrix}$ and $S=H\operatorname{diag}(1,\zeta)H^{-1}$. The upper right entry of $S$ is $u(\zeta-1)$, negated by the other route. The identity on the coordinate vectors fails to intertwine the two actions on the second basis vector, with difference $2u(\zeta-1)$ in the first coordinate. The characteristic polynomials agree, so their agreement alone does not fill the coefficient square.

**Deleting Frobenius compatibility.** Keep the original $7$-adic period data and independently compare semistable polynomial coordinates by $f:X\mapsto X+1$. This is an algebra isomorphism fixing constants and commuting with Galois, since the action adds $c_gP.t_B$ to $X$. But with the prescribed target Frobenius, $f\phi_{\rm st}(X)=7X+7$ and $\phi_{\rm st}f(X)=7X+1$. Their difference is $6\ne0$. Thus even agreement on constants and Galois action leaves a real Frobenius condition on the prescribed comparison. Fontaine discusses the dependence of the de Rham embedding on the logarithm and of transported Frobenius on the identification. [Fontaine 1994, §4.2.4–5, pp. 86–87](https://www.numdam.org/item/AST_1994__223__59_0/)

**Reading boundary.** In `KillLocal.main` the wrapper passes `loc`, `locA` and `locT` at the same prime to `aeval_stRep_eq_zero`. The statement of that lemma takes all three. Line 164 binds `AI` without using it and discards the tie witness with `_`. The elimination uses the laws of $P$, the already supplied potentially semistable model and its polynomial comparison. Upstream, `pst_of_pc` passes `D.locT` to `isPst_of_isCrys`, which consumes the tie in the domain, fraction-invariance and semistable regularity proofs. There `locA` supplies the concrete datum and its chosen logarithmic input through that same tie. The rank argument projects the first two clauses of `stRegular`. Its stable-line unit clause has the separate Kummer no-coboundary input. The concrete log and period-ring inputs retain their previous statuses. The ordinary projection identification remains [Open]. [Pinned source map](../sources/SOURCES.md#common-local-record-and-inertia)

<a id="dpst-unramified-rank-bound"></a>

### 6.4.24 The rank of potentially semistable periods over the unramified field

#### Motivation

Two periods can require different finite extensions before they become invariant. For a finite family, their compositum supplies a single subgroup fixing every vector. The fixed-ratio clause of semistable regularity then prevents new linear relations upon extending scalars to the period ring. This is the upper bound used on the same tied local data in [§6.4.23](#local-record-inertia-polynomial). Both the stable-line input and its crystalline consumers appear in [§6.4.18](#crystalline-tensor-and-lines).

#### Two low-rank calculations

Take $F=\mathbb Q$, $U=\mathbb Q(i)$ and $B=U[X]$. Let $(\epsilon,m)\in C_2\times\mathbb Z$ act by conjugating coefficients for $\epsilon=1$ and substituting $X+m$ for $X$. In this model potential invariance means invariance under some finite-index subgroup. Each such subgroup contains $(0,m)$ for some $m>0$. A rational function fixed by that translation has no finite pole, since a pole over an algebraic closure would have infinitely many translates. It is therefore a polynomial. For degree $d>0$ and leading coefficient $a$, the difference under translation has leading term $admX^{d-1}$. Thus all fixed fractions belong to $U$. The full group fixes precisely $\mathbb Q$ in $B$, while the potentially fixed scalars form $U$.

* **Equality.** On $V=Fe_1\oplus Fe_2$ use $\operatorname{diag}(1,(-1)^\epsilon)$. Full-group invariance forces constant coordinates and then forces those coordinates into $\mathbb Q$ and $i\mathbb Q$ respectively. The invariant columns $e_1,ie_2$ have determinant $i$. Every potentially fixed column has constant coordinates by translation, and all constant columns are fixed by $\{0\}\times\mathbb Z$. Hence $D=Ue_1\oplus Ue_2$ and $\dim_U D=2=\dim_F V$.
* **Strict inequality.** Keep the first coordinate trivial and let the second transform by $2^m$. For invariance under $(0,m)$ with $m>0$, the first coordinate must be constant and the second must satisfy $2^m b(X+m)=b(X)$. If $b\ne0$, its leading coefficient $\beta$ satisfies $(2^m-1)\beta=0$, an impossibility. All first-coordinate constants are fixed by $\{0\}\times\mathbb Z$. Thus $D=Ue_1$ and $\dim_U D=1<2=\dim_F V$.

#### Definition and hypotheses

Write $F=\mathbb Q_\ell$, $U=F^{\mathrm{nr}}\subset\overline F$ for the algebraic maximal unramified extension, and $G_H=\operatorname{Gal}(\overline F/H)$ for finite $H/F$ inside $\overline F$. Fix finite $K/F$, a coefficient field extension $L/F$, and an $L$-linear representation $\rho$ of $G_K$ on $V$ with $n=\dim_F V<\infty$ under restriction of scalars. Put $A=B_{\mathrm{cris}}=P.R.B$, $B=B_{\mathrm{st}}=A[X]$, and $W=B\otimes_F V$. The diagonal action is $g(b\otimes v)=g(b)\otimes\rho(g)v$, so $g(bw)=g(b)g(w)$.

Let $D$ be the union in $W$ of the fixed spaces for $G_H$ over finite $H\supset K$. Composita give closure under addition. For $c\in U$, a vector fixed over $H$ can be multiplied by $c$ after adjoining $c$ to $H$, so $D$ is a $U$-space. This is the archive's `DpstUr`. The suffix specifies the scalar field. Dpst has the same elements and its original $L$-module structure, with toUr the additive identification. In Lean the period factor starts on the right. The map toB into $W$ undoes toUr, includes the subtype and flips tensors. On pure tensors the flip turns multiplication in the right period factor into ordinary multiplication in the left one. Thus toB is $U$-linear and injective.

Assume $B$ is a domain. For every finite $H/F$ and every $b,b'\in B$ with $b\ne0$, assume that the equations $b\,g(b')=g(b)\,b'$ for all $g\in G_H$ imply $b'=cb$ for some $c\in U\cap H$, using the embedded copy of $U$ in $B$. This is the fixed-ratio clause of regularity. The bound needs only $c\in U$ and the domain property. The tied-ring supplier `stRegular` is inherited from the Kummer and logarithm analysis. The algebraic examples in this section illustrate the conditional proof. In the supplied local model, [§6.4.26](#semilinear-coordinate-descent) gives a rank-one witness using the trivial representation.

#### Fixed-family independence lemma

Let $E$ be a field embedded in a domain $R$ acting on a torsion-free $R$-module $M$. Suppose a group acts on $R$ by automorphisms and on $M$ compatibly and semilinearly. If every fixed ratio from $\operatorname{Frac}(R)$ lies in $E$, then every finite family $w_j$ of fixed vectors independent over $E$ is independent over $R$.

**Proof.** Choose a nonzero relation $\sum_j b_j w_j=0$ of smallest support and an index $i$ with $b_i\ne0$. Apply $g$, multiply by $b_i$ and subtract $g(b_i)$ times the original relation. The coefficient at $j$ is $b_i g(b_j)-g(b_i)b_j$. It vanishes at $i$ and outside the old support, so minimality forces every coefficient to vanish. The fixed-ratio hypothesis gives $b_j=b_i c_j$ with $c_j\in E$. Cancel $b_i$ by torsion-freeness to obtain $\sum_j c_jw_j=0$. Since $c_i=1$, this is impossible. The production proof uses induction on a bound for the support, with the same elimination at the pivot. Its more general coefficient maps preserve zero because semilinearity at a nonzero fixed vector and torsion-freeness force that property. Brinon–Conrad prove the classical fraction-field version by a minimal relation in Theorem 5.2.1(1), pp. 68–70. [Author PDF](https://math.stanford.edu/~conrad/papers/notes.pdf)

#### Conditional rank theorem [Lean, read]

Under the local hypotheses above, every such $\rho$ has $\operatorname{rank}_U D\le n$. In particular $\dim_U D\le \dim_F V$. The multiplication map $B\otimes_U D\to B\otimes_F V$, $b\otimes d\mapsto b\,\mathrm{toB}(d)$, is injective.

**Proof.** Take a finite $U$-independent family $d_j$ and choose its finite witness fields $H_j$. Set $H=K\prod_j H_j$, with $H=K$ for the empty family. The compositum is finite. Since subgroup inclusion reverses field inclusion, the images $w_j$ in $W$ are fixed under $G_H$. This enlarges the field used to define the fixing subgroup and keeps the same tensor product. No normality of $H/K$ is required.

An $F$-basis $v_i$ of $V$ gives the $B$-basis $1\otimes v_i$ of $W$. Thus $W$ is torsion-free with $B$-rank $n$. The $w_j$ are $U$-independent by the canonical injection. Apply the independence lemma with $E=U$ and acting group $G_H$. Now $w_j$ are $B$-independent, so they are independent in $\operatorname{Frac}(B)^n$ by clearing a common nonzero denominator in any relation. There are at most $n$ of them. Since a larger basis of $D$ would contain $n+1$ independent vectors, the cardinal rank bound follows without assuming finite dimension over $U$ in advance. Extending a $U$-basis of $D$ gives a $B$-basis of $B\otimes_U D$. Its images are independent by the argument just given, proving injectivity of the multiplication map.

#### The crystalline consumer

For the same data take $L/F$ finite and $V$ finite-dimensional over $L$. Put $K_0=K\cap U$, $f=[K_0:F]$, $d=[L:F]$ and $r=\dim_L V$. Here $n=dr$. The consumer additionally assumes that $A$ is a domain with fixed fractions for $G_K$ descending to $K_0$. The tied crystalline input supplies these properties. Under these hypotheses, $\mathrm{IsCrys}(\rho)$ implies $\mathrm{IsPst}(\rho)$ for the same representation and period data.

Let $D_c=(A\otimes_F V)^{G_K}$ over $K_0$, and $D_c^L=(V\otimes_F A)^{G_K}$ over $L$. Tensor symmetry identifies the underlying $F$-spaces. The fixed-family lemma over $A$ makes a $K_0$-independent family in $D_c$ independent over $A$. Since the ambient $A$-module is free of rank $n$, this proves finiteness on both sides. Crystallinity in the archive means $\dim_L D_c^L=fr$. Consequently $f\dim_{K_0}D_c=\dim_F D_c^L=dfr=fn$. As $f>0$, choose a $K_0$-basis $z_1,\ldots,z_n$ of $D_c$.

The constant-polynomial inclusion $C:A\to A[X]$ is equivariant. Tensoring with $V$ over $F$ gives crisIncl after the factor flip. It is injective by flatness over $F$, or coordinatewise in an $F$-basis of $V$. Evaluation at zero gives a linear retraction. For $V\ne0$, the tensor functor on $F$-spaces is faithful because in these coordinates it sends a map to a positive number of copies of itself. Preservation of injectivity also holds for $V=0$. The deeper FontaineBcris tensorInj, which concerns the crystalline comparison with the de Rham ring, is a distinct input.

The images $y_j$ of the $z_j$ are fixed over $K$ by equivariance, hence belong to $D$. A relation $\sum_j c_jy_j=0$ over $U$ comes from $\sum_j c_jz_j$ in $A\otimes_F V$ because the scalar map $U\to B$ factors through $A$. Injectivity pulls the relation back to zero there. Independence over $A$ and injectivity of $U\to A$ give $c_j=0$ for each $j$. Thus $\operatorname{rank}_U D\ge n$, and the upper bound yields IsPst, the rank equality over $U$ and $F$ respectively. This is the contract of `isPst_of_isCrys`, used on the record of [§6.4.23](#local-record-inertia-polynomial). It projects the domain and fixed-ratio clauses of stRegular. The stable-line unit clause is used for other comparisons. In the surrounding `pst_of_pc`, the potentially crystalline restriction interface supplies crystallinity over a finite extension, and isPst_resTo_iff transports IsPst back. Normality in that outer interface belongs to the restriction step.

#### Remarks on the hypotheses

* **Deleting fixed-ratio regularity.** Take $F=U=\mathbb Q$, $B=\mathbb Q[X]$, trivial action and $V=F$. The fixed space contains $1,X$, independent over $U$, while the ambient $B$-module has rank one. Its inclusion is injective. The fixed ratio $X/1$ prevents descent and gives the relation $X\cdot 1-1\cdot X=0$ over $B$.
* **Deleting the ambient comparison injection.** Take $F=U=B=\mathbb Q$ with trivial action and replace the inclusion by the map $\mathbb Q^2\to B\otimes_F F$, $(a,b)\mapsto a$. This map is linear and its image is fixed, but the proposed bound would be $2\le1$. This tests the abstract comparison argument. The genuine invariant subtype supplies the injection by construction.
* **Deleting the crystalline comparison injection.** Take $F=U=K_0=L=\mathbb Q$, $A=\mathbb Q[t]$, $B=\mathbb Q$, with the generator of $\mathbb Z$ scaling $t$ by $2$ and acting trivially on $B$. Let it act by $1/2$ on $V=\mathbb Q e$. The equivariant map $A\to B$ is evaluation at zero. Both fixed-ratio conditions hold for every finite-index subgroup. In $A$ this follows by expanding an invariant rational function at zero as a formal Laurent series and comparing each exponent under $t\mapsto 2^m t$ for $m>0$, so only exponent zero survives. Over $A$, invariance of a polynomial column forces it to be a multiple of $te$, yielding full crystalline rank. Over $B$, every finite-index subgroup has zero fixed space since $2^{-m}\ne1$ for $m>0$. The map kills $te$, so the lower bound fails in this model.

**Reading boundary.** The rank proof is rank_DpstUr_le in FinrankDpstUnramifiedLeDimRepresentation.lean:53–79. The fixed-family proof is LinearIndepOnOfFixed.lean:5–82. The actual crystalline consumer is PotSemistableOfPotCrystallineDecompositionGroup.lean:34–77. See the [source ledger](../sources/SOURCES.md#dpst-unramified-rank-source) for the archive pin, the Mathlib proof bodies, and the classical sources. The Kummer non-coboundary, NoLog and stRegular inherit their prior reading and audit levels. FontaineBcris regular and tensorInj remain named [Lean] inputs. The Hida ordinary identification remains [Open]. Here [Lean, read] records a proof-body reading.

<a id="period-ring-full-rank-surjectivity"></a>

### 6.4.25 From full-rank periods to a comparison isomorphism: the stable-line unit clause

#### Motivation

Suppose a period ring $B$ is an integral domain and every $G$-invariant ratio in $\operatorname{Frac}(B)$ descends to the fixed subfield $K_0 = B^G$. As in the fixed-family argument of [§6.4.24](#dpst-unramified-rank-bound) (`rank_DpstUr_le` and `indepB`), those two hypotheses already lift $K_0$-linear independence of invariant vectors to $B$-linear independence in $B \otimes_F V$: the period multiplication map
$$\alpha_\rho : B \otimes_{K_0} D_{B,K_0}(\rho) \longrightarrow B \otimes_F V, \qquad b \otimes d \longmapsto b\,d,$$
is injective under these two hypotheses, the fixed module $D_{B,K_0}(\rho)$ has $K_0$-dimension at most $n = \dim_F V$, and at full rank ($\dim_{K_0} D_{B,K_0}(\rho) = n$) extending scalars from $B$ to $\operatorname{Frac}(B)$ already produces a $\operatorname{Frac}(B)$-linear isomorphism. Why do an integral domain and fixed-ratio descent **fail** to make $\alpha_\rho$ surjective over $B$ itself? Because $n$ $B$-linearly independent columns in $B^n$ have nonzero determinant $\det A \in B \setminus \{0\}$, so $A$ is invertible over $\operatorname{Frac}(B)$, whereas spanning $B^n$ over $B$ requires $\det A$ to be a **unit** in $B^\times$. Whenever $B$ contains a nonzero non-unit $t \notin B^\times$ on which $G$ acts by an $F^\times$-valued character (as the $p$-adic uniformizer $t$ does inside Fontaine's ring $B_{\mathrm{dR}}^+$), twisting by the inverse character produces a full-rank invariant space whose period matrix has determinant $t \neq 0$, leaving a proper full-rank $B$-submodule of $B \otimes_F V$. Fontaine's third axiom of $(F,G)$-regularity — the **stable-line unit clause** (`LineUnit` in `FontaineFormalismOfRegular.lean:42–43`) — closes precisely this gap: $G$-invariance of the basis columns forces $\det A \neq 0$ to transform by the $F^\times$-valued character $(\det_F \rho)^{-1}$, so $\det A$ spans a $G$-stable $F$-line in $B$ and is therefore forced into $B^\times$, allowing Cramer's adjugate formula to invert the period matrix inside $\mathrm{GL}_n(B)$.

#### Two worked rank-two calculations

Before stating the general formalism, we compute two rank-two examples by hand [Expository]. The first displays all four scalar rings ($F$, $K_0$, $L$, and $B$) simultaneously on a non-diagonal representation whose individual matrix entries are non-units in $B$ while their determinant cancels to a unit; the second exhibits the unipotent Kummer–Tate period matrix over $B_{\mathrm{st}} = A[X]$, where a non-unit logarithm $X$ sits off the diagonal while the determinant lands on a nontrivial Galois-character line in $B_{\mathrm{st}}^\times$.

1. **Four distinct scalar rings and a non-diagonal Laurent period matrix.** Take the base tensor field $F = \mathbb Q$, the representation coefficient field $L = \mathbb Q(\sqrt{2})$ ($d = [L:F] = 2$), the coefficient field of periods $E = \mathbb Q(i, \sqrt{2})$, and the Laurent period ring $B = E[T, T^{-1}]$ (an algebraic model of the Hodge–Tate ring $B_{\mathrm{HT}} = \bigoplus_{k \in \mathbb Z} \mathbb C_p(k)$ `[BrinonConrad2009, Example 5.1.2, pp. 66–67]`). Let the abelian group $G_K = C_2 \times \mathbb Z = \langle \tau \rangle \times \langle \gamma \rangle$ act on $B$ by ring automorphisms as follows: $\tau$ fixes $\mathbb Q(i)$, sends $\sqrt{2} \mapsto -\sqrt{2}$, and sends $T \mapsto T^{-1}$; $\gamma$ acts trivially on $E$ and sends $T \mapsto \varepsilon T$, where $\varepsilon := 3 + 2\sqrt{2} \in L^\times$ is the norm-$1$ fundamental unit ($\varepsilon^{-1} = 3 - 2\sqrt{2} = \tau(\varepsilon)$). Notice first that $\tau$ and $\gamma$ commute on $B$:
   $$\tau(\gamma(T)) = \tau(\varepsilon T) = \tau(\varepsilon)\,T^{-1} = \varepsilon^{-1} T^{-1} = (\varepsilon T)^{-1} = \gamma(\tau(T)).$$
   Let us check all three regularity clauses on $B$:
   - *Integral domain:* $B = E[T, T^{-1}]$ is a localization of $E[T]$, hence an integral domain with unit group $B^\times = \{c T^k : c \in E^\times,\ k \in \mathbb Z\}$.
   - *Fixed-ratio descent (`FracInv`):* Since $\varepsilon = 3 + 2\sqrt{2} > 1$ has $\varepsilon^k \neq 1$ for all $k \in \mathbb Z \setminus \{0\}$, expanding any $\gamma$-invariant rational function $f(T) \in \operatorname{Frac}(B) = E(T)$ as a formal Laurent series $\sum_{k \ge k_0} c_k T^k$ at $T = 0$ gives $\varepsilon^k c_k = c_k$ for all $k$, forcing $c_k = 0$ for $k \neq 0$ and hence $E(T)^{\langle \gamma \rangle} = E$. Taking $\tau$-invariants then gives
     $$\operatorname{Frac}(B)^{G_K} = E^{\langle \tau \rangle} = \mathbb Q(i) =: K_0 = B^{G_K},$$
     so $K_0 = \mathbb Q(i)$ has degree $f = [K_0:F] = 2$ and is linearly disjoint from $L = \mathbb Q(\sqrt{2})$ over $F = \mathbb Q$ ($K_0 \cap L = \mathbb Q$).
   - *Stable-line unit (`LineUnit`):* Suppose $b = \sum_{k \in \mathbb Z} c_k T^k \in B \setminus \{0\}$ satisfies $g(b) = x_g b$ with $x_g \in \mathbb Q$ for every $g \in G_K$. At $g = \gamma$, comparing the $T^k$-coefficients of $\sum_k \varepsilon^k c_k T^k = \sum_k x_\gamma c_k T^k$ yields $(\varepsilon^k - x_\gamma) c_k = 0$ for every $k$. Because the powers $\varepsilon^k$ ($k \in \mathbb Z$) are pairwise distinct, at most one index $k$ can have $c_k \neq 0$ (indeed $\varepsilon^k \in \mathbb Q$ forces $k = 0$); hence $b = c_k T^k \in B^\times$.

   Now let $V = L e_0$ be the one-dimensional $L$-vector space ($r = \dim_L V = 1$, $n = \dim_{\mathbb Q} V = d r = 2$) with $L$-linear $G_K$-action $\rho(\tau)(e_0) = e_0$ and $\rho(\gamma)(e_0) = \varepsilon^{-1} e_0 = (3 - 2\sqrt{2}) e_0$. In the ordered $\mathbb Q$-basis $v_1 = e_0$, $v_2 = \sqrt{2} e_0$ of $V$, $\rho(\tau)$ has matrix $M(\tau) = I_2$ while $\rho(\gamma)(v_1) = 3 v_1 - 2 v_2$ and $\rho(\gamma)(v_2) = -4 v_1 + 3 v_2$, giving the non-diagonal rational matrix
   $$M(\gamma) = \begin{pmatrix} 3 & -4 \\ -2 & 3 \end{pmatrix} \in \mathrm{GL}_2(\mathbb Q), \qquad \det M(\gamma) = 9 - 8 = 1 \in \mathbb Q^\times.$$
   In $B \otimes_{\mathbb Q} V$, put $w_+ := \sqrt{2} T \otimes v_1 + T \otimes v_2$ and $w_- := \tau(w_+) = -\sqrt{2} T^{-1} \otimes v_1 + T^{-1} \otimes v_2$. Using $\varepsilon(3\sqrt{2} - 4) = \sqrt{2}$ and $\varepsilon(3 - 2\sqrt{2}) = 1$, we check directly that
   $$\gamma(w_+) = \sqrt{2}\varepsilon T \otimes (3 v_1 - 2 v_2) + \varepsilon T \otimes (-4 v_1 + 3 v_2) = \varepsilon T \otimes \bigl((3\sqrt{2} - 4) v_1 + (3 - 2\sqrt{2}) v_2\bigr) = w_+,$$
   and hence $\gamma(w_-) = \gamma(\tau(w_+)) = \tau(\gamma(w_+)) = w_-$. Conversely, comparing $T^k$-modes shows $(B \otimes_{\mathbb Q} V)^{\langle \gamma \rangle} = E w_+ \oplus E w_-$. Imposing $\tau(\alpha w_+ + \beta w_-) = \tau(\beta) w_+ + \tau(\alpha) w_- = \alpha w_+ + \beta w_-$ forces $\beta = \tau(\alpha)$ ($\alpha \in E = K_0 \oplus K_0 \sqrt{2}$). Setting $\alpha = 1$ and $\alpha = \sqrt{2}$ produces a $K_0$-basis $(d_1, d_2)$ of $D_{B,K_0}(\rho) = (B \otimes_{\mathbb Q} V)^{G_K}$:
   $$d_1 = \sqrt{2}(T - T^{-1}) \otimes v_1 + (T + T^{-1}) \otimes v_2, \qquad d_2 = 2(T + T^{-1}) \otimes v_1 + \sqrt{2}(T - T^{-1}) \otimes v_2.$$
   Observe the dimension balance across the two coefficient fields: $\dim_{K_0} D_{B,K_0}(\rho) = 2 = \dim_{\mathbb Q} V$, while under the tensor-flip map $\mathrm{swapD} : B \otimes_{\mathbb Q} V \xrightarrow{\sim} V \otimes_{\mathbb Q} B$ the same invariants form an $L$-vector space $D_B^L(\rho) = (V \otimes_{\mathbb Q} B)^{G_K}$ with $L$-basis $d_1^L := \mathrm{swapD}(d_1)$ and $i\,d_1^L = \mathrm{swapD}(i\,d_1)$ (since $\sqrt{2} \cdot d_1^L = \mathrm{swapD}(d_2)$ for the $L$-action on $V$!), verifying $\dim_L D_B^L(\rho) = 2 = f r$ and $f \dim_{K_0} D_{B,K_0}(\rho) = 4 = d \dim_L D_B^L(\rho)$.

   Write the coordinate matrix $A \in M_2(B)$ of $(d_1, d_2)$ in the extended $B$-basis $(1 \otimes v_1, 1 \otimes v_2)$:
   $$A = \begin{pmatrix} \sqrt{2}(T - T^{-1}) & 2(T + T^{-1}) \\ T + T^{-1} & \sqrt{2}(T - T^{-1}) \end{pmatrix}.$$
   Every single entry of $A$ is a **non-unit** in $B$ ($T - T^{-1} = T^{-1}(T - 1)(T + 1)$ vanishes at $T = \pm 1$, and $T + T^{-1} = T^{-1}(T - i)(T + i)$ vanishes at $T = \pm i \in K_0$). Yet $G_K$-invariance yields $A = M(\gamma)\,\gamma(A)$ and $A = M(\tau)\,\tau(A)$, and taking the determinant cancels all $T^2$ and $T^{-2}$ terms identically:
   $$\det A = 2(T - T^{-1})^2 - 2(T + T^{-1})^2 = 2(T^2 - 2 + T^{-2}) - 2(T^2 + 2 + T^{-2}) = -8 \in \mathbb Q^\times \subset B^\times!$$
   Cramer's adjugate formula $A^{-1} = (\det A)^{-1}\operatorname{adj}(A)$ therefore stays entirely inside $M_2(B)$,
   $$A^{-1} = -\frac{1}{8}\begin{pmatrix} \sqrt{2}(T - T^{-1}) & -2(T + T^{-1}) \\ -(T + T^{-1}) & \sqrt{2}(T - T^{-1}) \end{pmatrix} \in \mathrm{GL}_2(B),$$
   and explicitly reconstructs the ambient basis inside $\operatorname{im}(\alpha_\rho)$:
   $$1 \otimes v_1 = -\frac{\sqrt{2}}{8}(T - T^{-1})\,d_1 + \frac{1}{8}(T + T^{-1})\,d_2, \qquad 1 \otimes v_2 = \frac{1}{4}(T + T^{-1})\,d_1 - \frac{\sqrt{2}}{8}(T - T^{-1})\,d_2.$$

2. **A unipotent Kummer–Tate semistable period matrix with a non-unit logarithm entry.** Over $F = \mathbb Q_\ell$, let $A$ be a domain equipped with a $G_K$-action fixing $K_0 = A^{G_K}$ and containing a unit $t_B \in A^\times$ on which $G_K$ acts by a character $\chi : G_K \to \mathbb Q_\ell^\times$, $g(t_B) = \chi(g)\,t_B$ (the cyclotomic period in $B_{\mathrm{cris}}^\times$). Form the polynomial period ring $B_{\mathrm{st}} = A[X]$, where $g \in G_K$ acts on $A$ as given and shifts the logarithm indeterminate by $g(X) = X + c_g\,t_B$ along a twisted $1$-cocycle $c : G_K \to \mathbb Q_\ell$ satisfying $c_{gh} = c_g + \chi(g)\,c_h$ (compare the Kummer logarithm shift in `KummerNotFrac.lean`). On $V = \mathbb Q_\ell e_1 \oplus \mathbb Q_\ell e_2$, consider the $2$-dimensional upper-triangular representation
   $$R(g) = \begin{pmatrix} \chi(g) & c_g \\ 0 & 1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb Q_\ell), \qquad \det R(g) = \chi(g) \in \mathbb Q_\ell^\times.$$
   Define two columns in $V \otimes_{\mathbb Q_\ell} B_{\mathrm{st}}$:
   $$q_1 := e_1 \otimes t_B^{-1}, \qquad q_2 := e_1 \otimes (-t_B^{-1} X) + e_2 \otimes 1, \qquad Q := \begin{pmatrix} t_B^{-1} & -t_B^{-1} X \\ 0 & 1 \end{pmatrix} \in M_2(B_{\mathrm{st}}).$$
   Check the matrix equivariance identity $R(g)\,g(Q) = Q$ (matching line `76` of `ExistsPeriodMatrixOfFinrank.lean`): since $g(t_B^{-1}) = \chi(g)^{-1} t_B^{-1}$ and $g(-t_B^{-1} X) = -\chi(g)^{-1} t_B^{-1}(X + c_g t_B) = -\chi(g)^{-1} t_B^{-1} X - \chi(g)^{-1} c_g$,
   $$R(g)\,g(Q) = \begin{pmatrix} \chi(g) & c_g \\ 0 & 1 \end{pmatrix} \begin{pmatrix} \chi(g)^{-1} t_B^{-1} & -\chi(g)^{-1} t_B^{-1} X - \chi(g)^{-1} c_g \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} t_B^{-1} & -t_B^{-1} X - c_g + c_g \\ 0 & 1 \end{pmatrix} = Q.$$
   Thus $(q_1, q_2)$ are $G_K$-invariant periods in $D_{\mathrm{st}}(\rho)$. Although the off-diagonal entry $-t_B^{-1} X$ has positive $X$-degree and is **not** a unit in $A[X]$ (whose unit group is $A^\times$), taking determinants eliminates $X$ and exhibits $\det Q = t_B^{-1}$ as a generator of the $G_K$-stable $\mathbb Q_\ell$-line with character $\chi(g)^{-1}$:
   $$g(\det Q) = g(t_B^{-1}) = \chi(g)^{-1}\,\det Q, \qquad \det Q = t_B^{-1} \in A^\times = B_{\mathrm{st}}^\times.$$
   Inverting $\det Q$ in $B_{\mathrm{st}}^\times$ yields the polynomial inverse matrix
   $$Q^{-1} = t_B \begin{pmatrix} 1 & t_B^{-1} X \\ 0 & t_B^{-1} \end{pmatrix} = \begin{pmatrix} t_B & X \\ 0 & 1 \end{pmatrix} \in \mathrm{GL}_2(B_{\mathrm{st}}),$$
   recovering the canonical basis as $e_1 \otimes 1 = t_B\,q_1$ and $e_2 \otimes 1 = X\,q_1 + q_2$ inside the $B_{\mathrm{st}}$-span of $D_{\mathrm{st}}(\rho)$.

#### Definitions, scalar levels, and the two premise tables

To align the abstract period-ring proof with its concrete callers in the archive without conflating base fields, fix the following data (`src/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/CrystallineSubrepresentation.lean:52–75`, `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontaineFormalismOfRegular.lean:15–105`, and `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPeriodMatrixOfFinrank.lean:9–25`) [Lean, read]:

**Definition (Admissible period datum and the four scalar levels).** Let $F$ be a base field of characteristic zero ($F = \mathbb Q_p$ in `FontaineFormalismOfRegular.lean`; $F = \mathbb Q_\ell$ in `ExistsPeriodMatrixOfFinrank.lean`), $G$ a group ($G = G_K$ for a finite extension $K / F$), and $B$ a commutative $F$-algebra equipped with a left action of $G$ by $F$-algebra automorphisms (`g • b`). Fix an $F$-subfield $K_0 \subset B$ pointwise fixed by $G$ ($\forall g \in G,\ \forall c \in K_0,\ g(c) = c$, modeled by `PD.invB` at `WeaklyAdmissibleFiltrations/Statement.lean:87`), and let $L / F$ (`LL`) be a finite field extension acting linearly on an $L$-vector space $V$ with an $L$-linear representation $\rho : G \to \mathrm{Aut}_L(V)$ of finite dimension over $L$ (hence finite $F$-dimension $n := \dim_F V = [L:F]\dim_L V$ by `Module.Finite.trans`). We distinguish four scalar structures:

1. **The base tensor field $F$:** the tensor base of $B \otimes_F V$ and $V \otimes_F B$, the coefficient field of the restricted representation matrices $M(g) \in \mathrm{GL}_n(F)$ in an $F$-basis of $V$, and the field in which the character scalars $x_g \in F$ of a $G$-stable line are required to lie.
2. **The representation coefficient field $L$ (`LL`):** acts linearly through the left factor of $V \otimes_F B$, making the right-period invariant module
   $$D_B^L(\rho) := \bigl(V \otimes_F B\bigr)^G = \bigl\{z \in V \otimes_F B : \forall g \in G,\ (\rho(g) \otimes g)(z) = z\bigr\}$$
   an $L$-vector space (`Dcris PD ρ` at `WeaklyAdmissibleFiltrations/Statement.lean:131`; when $L = F = \mathbb Q_\ell$ and $B = B_{\mathrm{st}}$, this is `Dst P ρ` at `EqOfPowEqOneOfNormSubLt.lean:237`).
3. **The fixed period field $K_0 = B^G$ (contrasted with $U = F^{\mathrm{nr}}$ on `DpstUr`):** acts through the left factor of $B \otimes_F V$, making the left-period invariant module
   $$D_{B,K_0}(\rho) := \bigl(B \otimes_F V\bigr)^G = \bigl\{w \in B \otimes_F V : \forall g \in G,\ (g \otimes \rho(g))(w) = w\bigr\}$$
   a $K_0$-vector space (`DcrisK₀ PD ρ` at `CrystallineSubrepresentation.lean:52–63`). Because $G$ fixes $K_0$ pointwise, multiplication in the left factor induces a well-defined $B$-linear **comparison map** (`comparison`, `CrystallineSubrepresentation.lean:65–71`, defined as `LinearMap.liftBaseChange B D.subtype`)
   $$\alpha_\rho : B \otimes_{K_0} D_{B,K_0}(\rho) \longrightarrow B \otimes_F V, \qquad b \otimes d \longmapsto b \cdot d.$$
   (By contrast, on the potentially semistable union `DpstUr` of `FinrankDpstUnramifiedLeDimRepresentation.lean:41–79`, the coefficient field $U = \mathbb Q_\ell^{\mathrm{nr}}$ is *not* fixed by $G_K$: $G_K$ acts semilinearly on $U$ and the fixed scalars of each $G_H$ form $H\cap U$. The finite compositum fixes the chosen period columns, and the proof of [§6.4.26](#semilinear-coordinate-descent) describes their fixed coordinates.)
4. **The integral domain $B$ versus its fraction field $\operatorname{Frac}(B)$:** the two regularity clauses isolated in `FontaineFormalismOfRegular.lean:39–43` (`Regular` at `:15–28`) are:
   - **Cross-multiplied fixed-ratio descent (`FracInv`):** $B$ is an integral domain and for all $b, b' \in B$ with $b \neq 0$,
     $$\bigl(\forall g \in G,\ b \cdot g(b') = g(b) \cdot b'\bigr) \implies \exists c \in K_0,\ b' = \iota_{K_0 \to B}(c)\,b,$$
     equivalently $\operatorname{Frac}(B)^G = \iota_{K_0 \to \operatorname{Frac}(B)}(K_0)$;
   - **Stable-line unit (`LineUnit`):** for every nonzero $b \in B \setminus \{0\}$,
     $$\bigl(\forall g \in G,\ \exists x_g \in F,\ g(b) = \iota_{F \to B}(x_g)\,b\bigr) \implies \mathrm{IsUnit}(b)\ \text{(i.e. } b \in B^\times\text{)},$$
     matching Fontaine's axiom $(\mathrm{G\text{-}R}_3)$ (`[Fontaine1994III, §1.4.1, p. 122]`) and Brinon–Conrad's Definition 5.1.1 (`[BrinonConrad2009, p. 66]`: every $1$-dimensional $F$-subspace of $B$ stable under $G$ is generated by a unit of $B$).

For the local applications we keep $F$, $U$, $K_0$, $L$ and the representation of §6.4.24. The crystalline datum uses $B=B_{\mathrm{cris}}$, while the fixed semistable matrix uses $B=B_{\mathrm{st}}$ over $K_0$. The two tensor orders are identified by the same flip used in §6.4.24. With restriction to $G_H$, the fixed period field is $H\cap U$. The degree formulas below concern those fixed spaces.

The tensor-factor symmetry $\mathrm{swapD} : D_{B,K_0}(\rho) \xrightarrow{\sim} D_B^L(\rho)$ (`FontaineFormalismOfRegular.lean:76–85`) is an $F$-linear isomorphism. When $f := [K_0 : F] < \infty$ (`FiniteDimensional F K₀`) and $d := [L : F] < \infty$, Mathlib's tower formula `Module.finrank_mul_finrank` gives (`finrank_swap`, `:86–89`)
$$f \cdot \dim_{K_0} D_{B,K_0}(\rho) = \dim_F D_{B,K_0}(\rho) = \dim_F D_B^L(\rho) = d \cdot \dim_L D_B^L(\rho),$$
and since $f > 0$ (`Module.finrank_pos`), admissibility in the $L$-convention $\dim_L D_B^L(\rho) = f \dim_L V$ (`IsCrys PD ρ`, `WeaklyAdmissibleFiltrations/Statement.lean:169`) is equivalent to full rank in the $K_0$-convention (`isCrys_iff_finrank`, `:90–105`):
$$\dim_L D_B^L(\rho) = [K_0 : F]\dim_L V \iff \dim_{K_0} D_{B,K_0}(\rho) = \dim_F V.$$

The following tables give the hypotheses used by the rank and comparison proofs [Lean, read].

**Table 1. Premises for rank bounds, comparison injectivity, and the full-rank isomorphism over $\operatorname{Frac}(B)$.**

| Premise | Formal counterpart (`file:line`) | Exact role in the proof | Conclusions paid by Table 1 alone |
|---|---|---|---|
| Integral domain $B$ (`[IsDomain B]`) | `[IsDomain PD.B]` (`FontaineFormalismOfRegular.lean:45`); `hdom : IsDomain (Bst P)` (`FinrankDpstUnramifiedLeDimRepresentation.lean:53`) | Makes $B \otimes_F V \cong B^n$ torsion-free so nonzero pivot factors $b_i \neq 0$ cancel after cross-multiplication, and embeds $B \hookrightarrow \operatorname{Frac}(B)$ to clear finite denominators. | Cancellation step in minimal-relation descent (`LinearIndepOnOfFixed.lean:68`) and fraction-field rank bound $\le n$. |
| Fixed-ratio descent (`FracInv`) | `FracInv PD` (`:39–40`); per-field ratio descent into $U \cap H$ (`FinrankDpstUnramifiedLeDimRepresentation.lean:53–55`) | Forces all cross-multiplied ratios $b_j / b_i$ of a minimal $B$-relation among $G$-fixed vectors to lie in $K_0$ (or $U$). | `indepB` (`:108–115`), `finite_le₀` / `finite_le` ($\dim_{K_0} D_{B,K_0}(\rho) \le \dim_F V$, `:117–139`), `comparison_injective` ($\alpha_\rho$ injective, `:140–148`). |
| Finite compositum & flat inclusion (for `DpstUr`) | $H = K \prod_j H_j$ (`FinrankDpstUnramifiedLeDimRepresentation.lean:57`); `crisIncl_injective` (`EqOfPowEqOneOfNormSubLt.lean:167–180`) | Places finitely many potentially fixed vectors into one fixed space $(B_{\mathrm{st}} \otimes V)^{G_H}$, and includes the underlying crystalline periods among the potentially fixed tensors. The independence proof lifts a chosen $K_0$-basis to a $U$-independent family as in §6.4.24. | `rank_DpstUr_le` ($\operatorname{rank}_U D_{\mathrm{pst}}^{\mathrm{ur}} \le \dim_{\mathbb Q_\ell} V$), `isPst_of_isCrys` (`PotSemistableOfPotCrystallineDecompositionGroup.lean:34–77`), `isPst_of_isSst_resTo` (`IsPotentiallySemistableOfSemistableRestrict.lean:75–85`), and `exists_dmap_ne_zero` (`DpstRankLeDimension.lean:36–90`). |
| Left-exactness & reverse span bound | `subCrys` (`:430–448`), `dcrisExact` (`:450–465`), `letterDim` (`:622–655`), and `←` of `isCrys_iff_span` (`:213–217`) | Intersects $(B \otimes V)^G$ with $B \otimes S$ via flatness over $F$; uses `StrongRankCondition B` (`finrank_le_finrank_of_surjective`) to deduce $n \le \dim_{K_0} D$ from $\operatorname{span}_B(D) = \top$. | Subobject admissibility, left-exactness of $D_B$, Weil/Frobenius generalized-eigenspace dimension bounds, $\operatorname{span}_B(D) = \top \implies \dim_{K_0} D = n$, and $\det A \neq 0$ (isomorphism over $\operatorname{Frac}(B)$) at full rank. **Missing:** cannot rule out $\det A \in (B \setminus \{0\}) \setminus B^\times$. |

**Table 2. Additional premises for comparison surjectivity, $B$-isomorphism, and $\mathrm{GL}_n(B)$ period matrices.**

| Premise | Formal counterpart (`file:line`) | Exact role in the proof | Conclusions unlocked once Table 2 is added |
|---|---|---|---|
| Full invariant rank $\dim_{K_0} D_{B,K_0}(\rho) = \dim_F V$ | `h : IsCrys PD ρ` rewritten by `isCrys_iff_finrank` (`:90–105,204`); `hdim : finrank F W = finrank F E * card n` (`ExistsPeriodMatrixOfFinrank.lean:17,40–46`) | Supplies $n = \dim_F V$ $K_0$-linearly independent invariant vectors $d_1, \dots, d_n$, making their coordinate matrix $A \in M_n(B)$ square ($n \times n$) with $B$-independent columns, hence $\det A \neq 0$. | Nonzero square determinant `hA : A.det ≠ 0` (`FontaineFormalismOfRegular.lean:157–170`); `hdet0 : Q.det ≠ 0` (`ExistsPeriodMatrixOfFinrank.lean:82–90`). |
| Invertible $F$-linear $G$-action on $V$ | `ρ : Representation LL G V` restricted to $F$, matrix `M k j = v.repr (ρ g (v j)) k` (`:183–192`); `hA : ∀ g, (A g).det ≠ 0` (`ExistsPeriodMatrixOfFinrank.lean:12`, supplied via `ρ g * ρ g⁻¹ = 1` at `ExistsSemistablePeriodMatrixOfIsSemistable.lean:32–34`) | Rewrites $G$-invariance $(g \otimes \rho(g))(d_j) = d_j$ as $A = \iota_{F \to B}(M(g))\,g(A)$, so `det_mul` and `map_det` give $\det A = \iota(\det M(g))\,g(\det A)$ with $\det M(g) \in F^\times$. | Exhibits $\det A \in B \setminus \{0\}$ as spanning a $G$-stable $1$-dimensional $F$-subspace $g(\det A) = \iota((\det M(g))^{-1})\,\det A$ (`:184–196`; `ExistsPeriodMatrixOfFinrank.lean:76–100`). |
| Stable-line unit clause (`LineUnit`) | `hu : LineUnit PD` (`:42–43,150,182`); `hu` (`ExistsPeriodMatrixOfFinrank.lean:14,92`); `hline` (`ExistsInvertibleDPstPotSemistableCharacter.lean:111,163`) | Promotes the nonzero $G$-eigen-determinant $\det A \in B \setminus \{0\}$ (or the $L/F$-algebra norm of a rank-one `Dpst` period) from $\operatorname{Frac}(B)^\times \cap B$ into the unit group $B^\times$. | Forces $\mathrm{IsUnit}(\det A)$ in $B$ (`:181–196`; `ExistsPeriodMatrixOfFinrank.lean:91–100`), closing the gap between $\operatorname{Frac}(B)$ and $B$. |
| Adjugate / Cramer basis inversion over $B$ | `Basis.is_basis_iff_det` (`Determinant.lean:634–650`), `range_liftBaseChange` (`RingTheory/TensorProduct/Basic.lean:75–88`), `isUnit_iff_isUnit_det` & `GL.mk''` (`NonsingularInverse.lean:125–133`, `GeneralLinearGroup/Defs.lean:124`) | Multiplies by $(\det A)^{-1}\operatorname{adj}(A) \in M_n(B)$ to express every extended basis vector $1 \otimes v_k$ as a $B$-linear combination of $(d_1, \dots, d_n)$. | `span_eq_top_of_invariant` (`:150–198`), `isCrys_iff_span` (`:199–217`), `comparison_bijective` (`:219–225`), `quotCrys`/`sumCrys`/`tensorCrys`/`dualCrys` (`:262–386`), `exists_periodMatrix_of_finrank` ($Q \in \mathrm{GL}_n(B)$), `exists_periodMatrix_of_isSst`, `Dst_spans_tensor_Bst`, and rank-one `exists_unit_Dpst`. |

#### Minimal-relation, nonvanishing-determinant, and top-exterior-power lemmas

We isolate the three algebraic steps through which the archive passes from $K_0$-independence to a unit determinant in $B^\times$, citing the predecessor's minimal-relation step without re-proving its support induction and expanding the determinant and basis-inversion suppliers in full [Lean, read].

**Lemma 1 (Minimal-relation independence lift, cited from `LinearIndepOnOfFixed.lean:71–82` and `FontaineFormalismOfRegular.lean:108–115,140–148`) [Lean, read].** Assume `[IsDomain B]` and `FracInv`. For every family $(d_i)_{i \in I}$ in $D_{B,K_0}(\rho)$ that is $K_0$-linearly independent, $(d_i)_{i \in I}$ is $B$-linearly independent in $B \otimes_F V$ (`indepB`). In particular, $\dim_{K_0} D_{B,K_0}(\rho) \le \dim_F V$ (`finite_le₀`), and the comparison map $\alpha_\rho : B \otimes_{K_0} D_{B,K_0}(\rho) \to B \otimes_F V$ is injective (`comparison_injective`).

*(Cited summary.)* In `FontaineFormalismOfRegular.lean:108–115`, `indepB` applies `linearIndepOn_of_fixed` (`LinearIndepOnOfFixed.lean:71–82`), which eliminates a pivot from any hypothetical minimal-support $B$-relation, uses `FracInv` to descend the cross-multiplied ratios to $K_0$, and cancels the pivot in the torsion-free $B$-module $B \otimes_F V$. Extending a $K_0$-basis of $D_{B,K_0}(\rho)$ to the $B$-basis $1 \otimes d_i$ of $B \otimes_{K_0} D_{B,K_0}(\rho)$ (`Algebra.TensorProduct.basis`, `LinearAlgebra/TensorProduct/Basis.lean:62–76`) sends that basis to $(d_i)$ under $\alpha_\rho$, so `indepB` immediately gives `comparison_injective` (`:140–148`).

**Lemma 2 (From $B$-linear independence at full rank to $\det A \neq 0$ via $\operatorname{Frac}(B)$, `FontaineFormalismOfRegular.lean:162–172` and `Mathlib/LinearAlgebra/Matrix/ToLinearEquiv.lean:111–164`) [Lean, read].** Let $B$ be an integral domain, let $e = (e_1, \dots, e_n)$ be a $B$-basis of a free $B$-module $W$ of rank $n$, and let $d = (d_1, \dots, d_n)$ be an $n$-tuple of elements of $W$ with coordinate matrix $A := e.\mathrm{toMatrix}(d) \in M_n(B)$, defined by $d_j = \sum_{k=1}^n A_{kj}\,e_k$ (`Basis.toMatrix_apply`, `LinearAlgebra/Matrix/Basis.lean:51–65`).

1. If $(d_1, \dots, d_n)$ is $B$-linearly independent in $W$, then $\det A \neq 0$ in $B$, and $A$ is invertible in $M_n(\operatorname{Frac}(B))$.
2. The tuple $(d_1, \dots, d_n)$ is a $B$-basis of $W$ (equivalently $\operatorname{span}_B\{d_1, \dots, d_n\} = W$ given $B$-independence) if and only if $\det A \in B^\times$ (`Basis.is_basis_iff_det`, `LinearAlgebra/Determinant.lean:634–650`).

**Proof.**
1. Suppose for contradiction that $\det A = 0$ in $B$. Let $K_{\mathrm{frac}} := \operatorname{Frac}(B)$ (`FractionRing B`) with canonical injection $\eta : B \hookrightarrow K_{\mathrm{frac}}$ (`IsFractionRing.injective`). Because $\eta$ is a ring homomorphism, $\det(\eta(A)) = \eta(\det A) = 0$ in the field $K_{\mathrm{frac}}$ (`RingHom.map_det`, `ToLinearEquiv.lean:146`). Over a field, a square matrix of determinant zero has a nontrivial kernel (`exists_mulVec_eq_zero_iff_aux`, `:111–133`): if the columns of $\eta(A)$ were $K_{\mathrm{frac}}$-linearly independent they would form a basis of $K_{\mathrm{frac}}^n$ (`Basis.mk` + `finrank_fin_fun`) and `LinearEquiv.det` would force $\det(\eta(A)) \in K_{\mathrm{frac}}^\times$, a contradiction. Thus there exists a nonzero vector $w \in K_{\mathrm{frac}}^n \setminus \{0\}$ such that $\eta(A)\,w = 0$. Clearing denominators across the finitely many coordinates $w_1, \dots, w_n \in K_{\mathrm{frac}}$ (`IsLocalization.exist_integer_multiples_of_finset`, `ToLinearEquiv.lean:152–163`), choose $r \in B \setminus \{0\}$ and $c = (c_1, \dots, c_n) \in B^n$ with $\eta(c_j) = r \cdot w_j$ for all $j$. Since $w \neq 0$ and $K_{\mathrm{frac}}$ is torsion-free over $B$, $c \neq 0$; since $\eta$ is injective, $\eta(A c) = r\,\eta(A)w = 0$ implies $A c = 0$ in $B^n$ (`Matrix.exists_mulVec_eq_zero_iff`, `:160–164`). Expanding $\sum_{j=1}^n c_j d_j$ in the basis $e$ gives
   $$\sum_{j=1}^n c_j d_j = \sum_{j=1}^n c_j \sum_{k=1}^n A_{kj} e_k = \sum_{k=1}^n (A c)_k\,e_k = 0,$$
   contradicting the $B$-linear independence of $(d_1, \dots, d_n)$ (`FontaineFormalismOfRegular.lean:165–172`). Hence $\det A \neq 0$, and in $M_n(K_{\mathrm{frac}})$ the matrix $\eta(A)$ has unit determinant $\eta(\det A) \in K_{\mathrm{frac}}^\times$, so $\eta(A)^{-1} = \eta(\det A)^{-1}\operatorname{adj}(\eta(A))$ exists.
2. Recall Mathlib's adjugate identities (`Matrix.mul_adjugate` and `Matrix.adjugate_mul`, `LinearAlgebra/Matrix/Adjugate.lean:243–264`): for every commutative ring $B$ and every $A \in M_n(B)$,
   $$A \cdot \operatorname{adj}(A) = (\det A)\,I_n = \operatorname{adj}(A) \cdot A.$$
   If $\det A \in B^\times$ with inverse $u := (\det A)^{-1} \in B$, setting $B_{\mathrm{inv}} := u \cdot \operatorname{adj}(A) \in M_n(B)$ gives $A B_{\mathrm{inv}} = B_{\mathrm{inv}} A = I_n$ (`Matrix.isUnit_iff_isUnit_det`, `NonsingularInverse.lean:125–133`). Therefore the $B$-linear endomorphism $T_A : W \to W$ sending $e_j \mapsto d_j$ (`Matrix.toLin e e A`) has two-sided $B$-linear inverse `Matrix.toLin e e B_inv` (`LinearEquiv.ofIsUnitDet`, `Determinant.lean:514–536`), mapping the $B$-basis $e$ isomorphically onto $d$; in particular $e_m = \sum_{j=1}^n (B_{\mathrm{inv}})_{jm} d_j \in \operatorname{span}_B\{d_1, \dots, d_n\}$ for every $m$, so $d$ is a $B$-basis of $W$. Conversely, if $d$ is a $B$-basis of $W$, then $(e.\mathrm{toMatrix}(d))\cdot(d.\mathrm{toMatrix}(e)) = I_n$ (`Basis.toMatrix_mul_toMatrix_flip`, `Matrix/Basis.lean:248–252`), and `Matrix.det_mul` gives $\det(A)\,\det(d.\mathrm{toMatrix}(e)) = 1$, so $\det A \in B^\times$. $\square$

**Lemma 3 (Equivariant determinant / top-exterior-power transformation, `FontaineFormalismOfRegular.lean:173–195` and `ExistsPeriodMatrixOfFinrank.lean:58–90`) [Lean, read].** Let $v = (v_1, \dots, v_n)$ be an $F$-basis of $V$ and $e = (1 \otimes v_1, \dots, 1 \otimes v_n)$ the induced $B$-basis of $W = B \otimes_F V$. For each $g \in G$, let $M(g) \in M_n(F)$ be the matrix of $\rho(g)$ in the basis $v$, defined by $\rho(g)(v_l) = \sum_{k=1}^n M(g)_{kl}\,v_k$. If $d = (d_1, \dots, d_n)$ is an $n$-tuple of $G$-invariant elements of $W$ with coordinate matrix $A = e.\mathrm{toMatrix}(d) \in M_n(B)$, where $g(A)$ denotes entrywise application of $g$ (`A.map (g • ·)`), then for every $g \in G$:
$$A = \iota_{F \to B}(M(g)) \cdot g(A) \qquad\text{in } M_n(B), \qquad\text{and}\qquad \det A = \iota_{F \to B}\bigl(\det M(g)\bigr) \cdot g(\det A) \qquad\text{in } B.$$
Consequently, if $\det A \neq 0$, then $\det M(g) \neq 0$ in $F$ and $g(\det A) = \iota_{F \to B}\bigl((\det M(g))^{-1}\bigr)\,\det A$ for every $g \in G$.

*(Geometric interpretation via $\bigwedge^n_B$.)* In Fontaine's and Brinon–Conrad's coordinate-free presentation (`[Fontaine1994III, §1.4.2–1.4.3, pp. 122–123]`, `[BrinonConrad2009, Theorem 5.2.1(1), pp. 68–70]`), applying the $n$-th exterior power $\bigwedge^n_B(\alpha_\rho)$ to the image of the generator $d_1 \wedge \dots \wedge d_n$ of $\bigwedge^n_{K_0} D_{B,K_0}(\rho)$ under base change to $B$ produces $(\det A)\,(e_1 \wedge \dots \wedge e_n)$ inside $\bigwedge^n_B(B \otimes_F V) \cong B \otimes_F \bigwedge^n_F V$ (realized in pinned Mathlib by the alternating multilinear form `e.det : W [⋀^Fin n]→ₗ[B] B`, which satisfies `e.det d = det (e.toMatrix d)`, `Determinant.lean:600–626`). Since $d_1 \wedge \dots \wedge d_n$ is $G$-invariant while $g$ acts on $1 \otimes (v_1 \wedge \dots \wedge v_n)$ by $1 \otimes (\det M(g))(v_1 \wedge \dots \wedge v_n)$, invariance of $(\det A) \otimes (v_1 \wedge \dots \wedge v_n)$ says precisely $g(\det A)\,\iota(\det M(g)) = \det A$.

**Proof.** Fix $g \in G$ and a column index $j \in \{1, \dots, n\}$. Expanding $d_j = \sum_{l=1}^n A_{lj}(1 \otimes v_l)$ (`Basis.sum_repr`) and applying the diagonal action $\sigma_g = g \otimes \rho(g)$ (`sig`, `:53–64`) yields
$$\begin{aligned}
d_j = \sigma_g(d_j) &= \sum_{l=1}^n g(A_{lj}) \otimes \rho(g)(v_l)
= \sum_{l=1}^n g(A_{lj}) \otimes \Bigl(\sum_{k=1}^n M(g)_{kl}\,v_k\Bigr) \\
&= \sum_{l=1}^n \sum_{k=1}^n \bigl(g(A_{lj})\,\iota_{F \to B}(M(g)_{kl})\bigr) \cdot (1 \otimes v_k)
= \sum_{k=1}^n \Bigl(\sum_{l=1}^n \iota_{F \to B}(M(g)_{kl})\,g(A_{lj})\Bigr)(1 \otimes v_k),
\end{aligned}$$
where we moved the $F$-scalar $M(g)_{kl}$ across $\otimes_F$ via $g(A_{lj}) \otimes (M(g)_{kl} v_k) = (M(g)_{kl} \cdot g(A_{lj})) \otimes v_k = (\iota_{F \to B}(M(g)_{kl})\,g(A_{lj}))(1 \otimes v_k)$ (`FontaineFormalismOfRegular.lean:177–183`). Taking coordinates in the $B$-basis $e$ (`e.repr_sum_self`) gives $A_{kj} = \sum_{l=1}^n \iota_{F \to B}(M(g)_{kl})\,g(A_{lj})$ for all $k, j$, which is the matrix equation $A = \iota_{F \to B}(M(g)) \cdot g(A)$ (`:184–189`).

Now apply $\det : M_n(B) \to B$ to both sides. By multiplicativity `Matrix.det_mul` (`Matrix/Determinant/Basic.lean:138–167`) and functoriality of the Leibniz determinant sum under ring homomorphisms (`RingHom.map_det`, `:318–332`, applied both to $\iota_{F \to B} : F \to+* B$ and to the ring endomorphism $b \mapsto g(b)$ of $B$),
$$\det A = \det\bigl(\iota_{F \to B}(M(g))\bigr)\cdot \det\bigl(g(A)\bigr) = \iota_{F \to B}\bigl(\det M(g)\bigr)\cdot g(\det A)$$
(`FontaineFormalismOfRegular.lean:190–191`). If $\det A \neq 0$, then $\det M(g) \neq 0$ in $F$ (otherwise $\iota_{F \to B}(0) = 0$ would force $\det A = 0$, `:192`; equivalently $M(g)$ is invertible with inverse $M(g^{-1})$ because $\rho$ is a group homomorphism). Multiplying both sides by $\iota_{F \to B}((\det M(g))^{-1})$ in $B$ gives $g(\det A) = \iota_{F \to B}((\det M(g))^{-1})\,\det A$ (`:193–195`). $\square$

*(Right-tensor coordinate variant in `ExistsPeriodMatrixOfFinrank.lean`.)* In `ExistsPeriodMatrixOfFinrank.lean:9–102` (applied to $V \otimes_{\mathbb Q_\ell} B_{\mathrm{st}}$ via `tensorProduct_basis_coordinates` in `ExistsSemistablePeriodMatrixOfIsSemistable.lean:18–34`), passing an $F$-submodule $W \le (n \to B)$ of vectors fixed by $x \mapsto \iota(R(g))\,g(x)$ with $\dim_F W = [E:F]\,\lvert n\rvert$ and $\det R(g) \neq 0$ (proved from $R(g) R(g^{-1}) = I_n$ at `ExistsSemistablePeriodMatrixOfIsSemistable.lean:32–34`) builds $Q_{ij} = v_j(i)$ for an $E$-basis $v$ of $W$ (`:48–75`), verifies $\iota(R(g))\,g(Q) = Q$ (`:76–81`), and deduces $\iota(\det R(g))\,g(\det Q) = \det Q$ (`:93–100`), the exact form verified in Worked Calculation 2.

#### Conditional comparison isomorphism and invertible period-matrix theorem

Combining Lemmas 1–3 with `LineUnit` yields the complete conditional theorem proved in `FontaineFormalismOfRegular.lean:150–225` and `ExistsPeriodMatrixOfFinrank.lean:9–103` [Lean, read].

**Theorem (Full-rank period comparison is an isomorphism under `LineUnit`, `span_eq_top_of_invariant`, `isCrys_iff_span`, `comparison_bijective`, and `exists_periodMatrix_of_finrank`) [Lean, read].** Let $F$ be a field of characteristic zero, $K_0 \subset B$ an $F$-subfield with $[K_0 : F] < \infty$ fixed pointwise by $G$, $L / F$ a finite field extension, and $\rho : G \to \mathrm{Aut}_L(V)$ an $L$-linear representation on a finite-dimensional $L$-vector space $V$ of $F$-dimension $n = \dim_F V = [L:F]\dim_L V$.

1. **Spanning and comparison bijection (`FontaineFormalismOfRegular.lean:150–225`):** Suppose `[IsDomain B]`, `FracInv`, and `LineUnit` all hold. If $\rho$ has full invariant rank $\dim_{K_0} D_{B,K_0}(\rho) = n$ (equivalently $\dim_L D_B^L(\rho) = [K_0 : F]\dim_L V$), then:
   - for every $K_0$-basis $(d_1, \dots, d_n)$ of $D_{B,K_0}(\rho)$, $(d_1, \dots, d_n)$ is a $B$-basis of $B \otimes_F V$, and $\operatorname{span}_B\bigl(D_{B,K_0}(\rho)\bigr) = B \otimes_F V$ (`span_eq_top_of_invariant`, `:150–198`);
   - the multiplication comparison map $\alpha_\rho : B \otimes_{K_0} D_{B,K_0}(\rho) \to B \otimes_F V$ is **bijective**, hence a $G$-equivariant $B$-linear isomorphism (`comparison_bijective`, `:219–225`).
2. **Reverse implication without `LineUnit` (`←` of `isCrys_iff_span`, `:213–217`):** Conversely, assuming **only** `[IsDomain B]` and `FracInv` (without `LineUnit`), if $\operatorname{span}_B\bigl(D_{B,K_0}(\rho)\bigr) = B \otimes_F V$, then $\alpha_\rho$ is surjective and $\dim_{K_0} D_{B,K_0}(\rho) = n$.
3. **Invertible period matrix in $\mathrm{GL}_n(B)$ (`ExistsPeriodMatrixOfFinrank.lean:9–103`):** In the right-tensor setting $D = (V \otimes_F B)^G$ ($L = F$), under `[IsDomain B]`, `FracInv`, `LineUnit`, and $\dim_{K_0} D = n$, for every $F$-basis $(v_1, \dots, v_n)$ of $V$ and every $K_0$-basis $(q_1, \dots, q_n)$ of $D$, the coordinate matrix $Q \in M_n(B)$ defined by $q_j = \sum_{i=1}^n v_i \otimes Q_{ij}$ satisfies $\det Q \in B^\times$, defines a unit $Q \in \mathrm{GL}_n(B)$, and expresses both $q_j = \sum_{i=1}^n v_i \otimes Q_{ij} \in D$ and every canonical generator $v_i \otimes 1 = \sum_{j=1}^n (Q^{-1})_{ji}\,q_j \in \operatorname{span}_B(D)$.

**Proof.**
1. Assume `[IsDomain B]`, `FracInv`, `LineUnit`, and $\dim_{K_0} D_{B,K_0}(\rho) = n$. By Lemma 1, $D_{B,K_0}(\rho)$ is finite-dimensional over $K_0$ (`finite_le`, `:126–139`), so we may choose a $K_0$-basis $d = (d_1, \dots, d_n)$ of $D_{B,K_0}(\rho)$ indexed by $\mathrm{Fin}\,n$ (`finBasisOfFinrankEq`, `:206`) and an $F$-basis $v = (v_1, \dots, v_n)$ of $V$, inducing the $B$-basis $e = (1 \otimes v_1, \dots, 1 \otimes v_n)$ of $W := B \otimes_F V$ (`:156–157`). Let $A := e.\mathrm{toMatrix}(d) \in M_n(B)$. Since $d$ is $K_0$-linearly independent in $D_{B,K_0}(\rho)$, Lemma 1 (`indepB`) shows that $d$ is $B$-linearly independent in $W$ (`:162,208`). Lemma 2(1) therefore yields $\det A \neq 0$ in $B$ (`:164–172`). Because each $d_j \in D_{B,K_0}(\rho)$ is $G$-invariant, Lemma 3 applies to give $\det M(g) \neq 0$ and
   $$g(\det A) = \iota_{F \to B}\bigl((\det M(g))^{-1}\bigr)\,\det A \qquad \text{for every } g \in G$$
   (`:184–195`). Putting $x_g := (\det M(g))^{-1} \in F$, the element $b := \det A \in B \setminus \{0\}$ satisfies the premise $\forall g \in G,\ \exists x_g \in F,\ g(b) = \iota_{F \to B}(x_g)\,b$ of `LineUnit`. Applying `LineUnit` therefore forces $\det A \in B^\times$ (`:196`)! By Lemma 2(2) (`Basis.is_basis_iff_det`), $d = (d_1, \dots, d_n)$ is a $B$-basis of $W$, so $\operatorname{span}_B\{d_1, \dots, d_n\} = W$, and a fortiori $\operatorname{span}_B\bigl(D_{B,K_0}(\rho)\bigr) = W$ (`span_eq_top_of_invariant`, `:197–198`).

   Now pass to $\alpha_\rho = \mathrm{liftBaseChange}\,B\,(D_{B,K_0}(\rho).\mathrm{subtype})$. Mathlib's base-change range identity `LinearMap.range_liftBaseChange` (`RingTheory/TensorProduct/Basic.lean:75–88`) states that for any $K_0$-linear map $l : M \to N$ into a $B$-module $N$ with `[IsScalarTower K₀ B N]`,
   $$\operatorname{im}\bigl(\mathrm{liftBaseChange}\,B\,l\bigr) = \operatorname{span}_B\bigl(\operatorname{im} l\bigr).$$
   Applying this to $l = D_{B,K_0}(\rho).\mathrm{subtype}$ (whose image is $D_{B,K_0}(\rho)$) gives $\operatorname{im}(\alpha_\rho) = \operatorname{span}_B\bigl(D_{B,K_0}(\rho)\bigr) = W$, so $\alpha_\rho$ is **surjective** (`LinearMap.range_eq_top`, `:223–225`). Combining surjectivity with `comparison_injective` from Lemma 1 proves that $\alpha_\rho$ is bijective (`comparison_bijective`, `:225`).

2. Conversely, assume `[IsDomain B]`, `FracInv`, and $\operatorname{span}_B\bigl(D_{B,K_0}(\rho)\bigr) = W$. By `LinearMap.range_liftBaseChange`, $\alpha_\rho : B \otimes_{K_0} D_{B,K_0}(\rho) \to W$ has range $W$ and is therefore a surjective $B$-linear map between finitely generated free $B$-modules (`:214`). Because $B$ is a nontrivial commutative ring (`IsDomain B`), $B$ satisfies `StrongRankCondition B` (via invariant basis number for commutative rings), so Mathlib's `LinearMap.finrank_le_finrank_of_surjective` (`LinearAlgebra/Dimension/StrongRankCondition.lean:557–559`) gives
   $$\operatorname{finrank}_B W \le \operatorname{finrank}_B\bigl(B \otimes_{K_0} D_{B,K_0}(\rho)\bigr).$$
   Using `Algebra.TensorProduct.basis` (`LinearAlgebra/TensorProduct/Basis.lean:62–76`) and `Module.finrank_eq_card_basis` on both sides rewrites $\operatorname{finrank}_B W = \dim_F V = n$ and $\operatorname{finrank}_B(B \otimes_{K_0} D_{B,K_0}(\rho)) = \dim_{K_0} D_{B,K_0}(\rho)$ (`:215–216`). Combining $n \le \dim_{K_0} D_{B,K_0}(\rho)$ with the upper bound $\dim_{K_0} D_{B,K_0}(\rho) \le n$ of Lemma 1 (`finite_le₀`) yields $\dim_{K_0} D_{B,K_0}(\rho) = n$ without ever invoking `LineUnit` (`:217`).

3. In the coordinate setting of `ExistsPeriodMatrixOfFinrank.lean:25–102` (bridged to $V \otimes_{\mathbb Q_\ell} B$ by `ExistsSemistablePeriodMatrixOfIsSemistable.lean:18–47`), $E$-independence of $v = (q_1, \dots, q_n)$ lifts by `linearIndepOn_of_invariant` (`:71–74`) to $B$-independence of the columns of $Q$, giving $\det Q \neq 0$ (`:82–90`). The coordinate form of Lemma 3 gives $g(\det Q) = \iota((\det A(g))^{-1})\,\det Q$ (`:93–100`), so `LineUnit` (`hu`) yields $\mathrm{IsUnit}(\det Q)$ (`:91–100`). By `Matrix.isUnit_iff_isUnit_det` (`NonsingularInverse.lean:125–133`, wrapped inside `Matrix.GeneralLinearGroup.mk''` at `GeneralLinearGroup/Defs.lean:124–127`), $Q$ packages directly into $Q_{\mathrm{GL}} := \mathrm{Matrix.GeneralLinearGroup.mk''}\,Q\,h_{\det U} \in \mathrm{GL}_n(B)$ (`:101`). For each $i$, writing $Q^{-1}$ for $(Q_{\mathrm{GL}}^{-1} : M_n(B))$ gives $Q \cdot Q^{-1} = I_n$, hence
   $$\sum_{j=1}^n (Q^{-1})_{ji}\,q_j = \sum_{j=1}^n (Q^{-1})_{ji} \sum_{k=1}^n v_k \otimes Q_{kj} = \sum_{k=1}^n v_k \otimes \Bigl(\sum_{j=1}^n Q_{kj}(Q^{-1})_{ji}\Bigr) = v_i \otimes 1$$
   (as carried out immediately in the consumer `SemistableDieudonneModuleSpansTensorPeriodRing.lean:24–55`). $\square$

#### Remarks on the `IsCrys`, `IsSst`, and `IsPst` consumers

1. **The crystalline interface (`IsCrys` and `FontaineFormalism`).** In `FontaineFormalismOfRegular.lean:228–664`, `comparison_bijective` (`:219`) and `isCrys_iff_span` (`:199`) are the exact gateway separating functorial properties that need only Table 1 from those that require Table 2 (`LineUnit`):
   - `subCrys` (subrepresentations of crystalline representations are crystalline, `:430–448`), `dcrisExact` (exactness of $D_{\mathrm{cris}}$ on short exact sequences of crystalline representations via `left_exact`, `:399–465`), and `letterDim` (generalized Frobenius-eigenspace dimension bounds, `:622–655`) carry **only** `[IsDomain PD.B]` and `FracInv PD`;
   - by contrast, **quotients** `quotCrys` (`:262–268`, pushing $\operatorname{span}_B D_{\mathrm{cris},K_0}(\rho) = \top$ forward along a surjection $V \twoheadrightarrow V'$ via `tmul_mem_span` and pulling back via the reverse direction of `isCrys_iff_span`!), **direct sums** `sumCrys` (`:269–280`), **tensor products** `tensorCrys` (`:281–316`, inducting along `cmp_ind` from `comparison_bijective`), and **duals** `dualCrys` (`:341–386`, evaluating dual coordinates against the $B$-basis `d.dualBasis` formed from `comparison_bijective`) all explicitly assume `LineUnit PD` and route through `isCrys_iff_span` / `comparison_bijective`!
   At the end of the file (`:670–743`), `fontaineFormalism_of_regular` (`:724–733`) and `fontaineFormalism` (`:735–737`) unpack the named `[Lean]` input `FontaineBcris` (`FontaineBcrisHolds.lean:19–23`) to supply `[IsDomain P.R.B]` (`isDomain_of_tied`, `:673`), `FracInv (P.PD K)` (`fracInv`, `:677–710`), and `LineUnit (P.PD K)` (`lineUnit`, `:712–720`), assembling `FontaineFormalism` (`CrystallineSubrepresentation.lean:243`). Downstream:
   - `FontaineFormalismTensorEquiv.lean:45–176,650–677` transports `ComparisonBij` along the tensor swap to give the $(L \otimes_{\mathbb Q_p} B_{\mathrm{cris}})$-linear equivalence between $V \otimes_{\mathbb Q_p} B_{\mathrm{cris}}$ and $D_{\mathrm{cris}}(PD,\rho) \otimes_{K_0} B_{\mathrm{cris}}$ (`fontaineFormalismTensor`, `:739–741`);
   - `ExistsSumOfIsCrys.lean:24–57` (`exists_sum_of_isCrys` / `tied_crisSpan`) calls `isCrys_iff_span` directly to express every $v \in V$ as $1 \otimes v = \sum_i b_i \cdot d_i$ with $d_i \in D_{\mathrm{cris},K_0}(\rho)$;
   - The crystalline matrix consumer gives an inverse pair over $B_{\mathrm{cris}}$ and a Frobenius matrix over $K_0$. See [§6.4.25.3](#crystalline-period-matrix-and-frobenius).

2. **The fixed-field semistable interface (`IsSst`).** For $\mathbb Q_\ell$-linear representations of $G_K$ (`L = ℚ_[l]`) over $B_{\mathrm{st}} = P.R.B[X]$, `IsSst P ρ` (`EqOfPowEqOneOfNormSubLt.lean:242`) means $\dim_{\mathbb Q_\ell} D_{\mathrm{st}}(P,\rho) = [K_0 : \mathbb Q_\ell]\dim_{\mathbb Q_\ell} V$. The producer `exists_periodMatrix_of_isSst` (`ExistsSemistablePeriodMatrixOfIsSemistable.lean:15–48`) unpacks **all three** conjuncts `⟨hdom, hreg, hu⟩` of the inherited theorem `stRegular` (`:17`, from `KummerNotFrac.lean:138–171`), maps $V \otimes_{\mathbb Q_\ell} B_{\mathrm{st}} \xrightarrow{\sim} (n \to B_{\mathrm{st}})$ via `tensorProduct_basis_coordinates` (`:18`), proves $\det R(g) \neq 0$ from $R(g) R(g^{-1}) = 1$ (`:32–34`), and invokes `exists_periodMatrix_of_finrank_alt` (`:28–47`) to produce a period matrix $Q \in \mathrm{GL}_n(B_{\mathrm{st}})$. Two immediate consumers read this $Q \in \mathrm{GL}_n(B_{\mathrm{st}})$:
   - `Dst_spans_tensor_Bst` (`SemistableDieudonneModuleSpansTensorPeriodRing.lean:11–56`) multiplies by $Q^{-1}$ (`:24–55`) to express every $v \otimes 1 \in V \otimes_{\mathbb Q_\ell} B_{\mathrm{st}}$ as a $B_{\mathrm{st}}$-linear combination of elements of $D_{\mathrm{st}}(P,\rho)$;
   - `period_matrix_at_zero` (`SemistablePeriodMatrixAtLogZero.lean:186–213`) takes the matrix and its inverse at the zero of the shifted logarithm $X+b$. It applies `Polynomial.evalRingHom (-b)` entrywise and maps $QQ^{-1}=I$ to the corresponding identity over the crystalline coefficient ring (`:207–213`). Its Frobenius and monodromy identities also use the supplied shift, Frobenius equation and `Fits` data in the theorem statement.

3. **The potentially semistable interface (`IsPst`).** Recall from `EqOfPowEqOneOfNormSubLt.lean:358–380` that `DpstUr P ρ` is the union $\bigcup_{K' \supset K} (V \otimes_{\mathbb Q_\ell} B_{\mathrm{st}})^{G_{K'}}$ equipped with its $U$-vector-space structure over $U = \mathbb Q_\ell^{\mathrm{nr}}$, and `IsPst P ρ` means $\operatorname{rank}_U(\mathrm{DpstUr}\,P\,\rho) = \operatorname{rank}_{\mathbb Q_\ell} V$. The comparison over $U$ in §6.4.24 is the multiplication injection. The production routes from `IsPst` to spanning and to units use the finite-field restriction and the rank-one norm described below.
   - *Rank-comparison producers without `LineUnit`:* Both `isPst_of_isCrys` (`PotSemistableOfPotCrystallineDecompositionGroup.lean:41`) and `isPst_of_isSst_resTo` (`IsPotentiallySemistableOfSemistableRestrict.lean:77`) unpack `stRegular` as `obtain ⟨hdom, hreg, -⟩`, discarding the third `LineUnit` conjunct entirely! Similarly, `exists_dmap_ne_zero` (`DpstRankLeDimension.lean:36–90` — proving that a nonzero $L$-equivariant map $f : V \to V'$ from a potentially semistable $\rho$ induces a nonzero map on `Dpst`) uses only the rank upper bound `hb` (`rank_DpstUr_le`) on $\ker f$ plus flatness of $B_{\mathrm{st}}$ over $\mathbb Q_\ell$.
   - *Restriction to a common finite fixing extension (`isSst_resTo_of_isPst`, `IsSstResToOfIsPst.lean:116–133`):* For the original $L$-linear representation $\rho$, `isSst_resTo_of_isPst` chooses a $U$-basis $b_1, \dots, b_n$ of `DpstUr P ρ`, takes a finite extension $K_1 \supset K$ fixing every $b_j$ (the finite supremum at `:124–130`), and proves `IsSst P (resTo ρ h)` for every finite $K' \supset K_1$ (`finrank_dst`, `:64–114`). For the $F$-linear specialization, `exists_periodMatrix_of_isSst` and `Dst_spans_tensor_Bst` then use the same fixed-period tensors over $K'$. The scalar restriction interfaces `dpstUrEquiv` and `isPst_resQ_iff` identify the underlying potentially fixed modules and preserve `IsPst` (`DeRhamPotSemistable.lean:28–78`).
   - *Invertible rank-one periods in `Dpst` via `Algebra.norm` + `LineUnit` (`exists_unit_Dpst`, `ExistsInvertibleDPstPotSemistableCharacter.lean:108–178`):* When $\rho_m$ is a $1$-dimensional $L$-representation ($d = [L : \mathbb Q_\ell]$, $\dim_{\mathbb Q_\ell} V = d$) satisfying `IsPst P ρm`, `exists_unit_Dpst` unpacks **all three** clauses `⟨hdom, hfrac, hline⟩` of `stRegular` (`:111`). Choosing a $U$-linear combination $y_s \in \mathrm{Dpst}\,P\,\rho_m$ of a `DpstUr` basis fixed over $K_2 \supset K$ whose image $z := \mathrm{toA}\,P\,L\,y_s \in B_{\mathrm{st}} \otimes_{\mathbb Q_\ell} L$ has nonzero relative algebra norm $N(z) := \mathrm{Algebra.norm}\,(B_{\mathrm{st}})\,z \neq 0$ (`:116–156`), invariance of $y_s$ under $g_0 \in G_{\mathrm{supExt}\,K\,K_2}$ (`:164–168`) and multiplicativity of the norm give
     $$g\bigl(N(z)\bigr) = \iota_{\mathbb Q_\ell \to B_{\mathrm{st}}}\!\bigl((\mathrm{Algebra.norm}\,\mathbb Q_\ell\,(\chi(g_0)))^{-1}\bigr)\,N(z)$$
     for every $g \in G_{\mathrm{supExt}\,K\,K_2}$ (`:168–173`)! Applying `hline` (`LineUnit` over $\mathrm{supExt}\,K\,K_2$) forces $\mathrm{IsUnit}(N(z))$ in $B_{\mathrm{st}}$ (`:162–173`), and `isUnit_of_isUnit_norm` lifts unithood back to $z \in (B_{\mathrm{st}} \otimes_{\mathbb Q_\ell} L)^\times$ (`:174`), producing a period in `Dpst` with an inverse in the ambient tensor algebra, consumed directly by the Weil–Deligne character-twist equivalence `wdSpace_twist_equiv` (`DpstLetterTwistTensorEquiv.lean:44`). [§6.4.25.1](#determinant-norm-units) reads the finite-free norm-to-unit step.

#### Strict failure example: deleting `LineUnit` yields a nonzero non-unit determinant and non-surjectivity

To certify that `[IsDomain B]` and `FracInv` cannot by themselves force surjectivity of $\alpha_\rho$ even at full rank $\dim_{K_0} D_{B,K_0}(\rho) = \dim_F V$, we replace the Laurent ring of Worked Calculation 1 by a **polynomial** period ring — the exact algebraic prototype of passing from $B_{\mathrm{dR}}$ to its valuation subring $B_{\mathrm{dR}}^+$ (`[BrinonConrad2009, Example 5.1.3, p. 67]`) [Expository].

**Proposition (Strict counterexample with `[IsDomain B]`, `FracInv`, full rank, $\det A \neq 0$, and $\alpha_\rho$ non-surjective).** Set $F = L = \mathbb Q$, $K_0 = \mathbb Q(i)$, and $B = \mathbb Q(i)[T]$ (polynomials in one variable $T$, **without** $T^{-1}$). Let $G = \mathbb Z$ act on $B$ by $K_0$-algebra automorphisms via $m \cdot p(T) := p(2^m T)$ for $m \in \mathbb Z$.

1. $B = \mathbb Q(i)[T]$ is an integral domain with unit group $B^\times = \mathbb Q(i)^\times = K_0^\times$, and $B$ satisfies **`FracInv`**: $\operatorname{Frac}(B)^G = \mathbb Q(i)(T)^G = \mathbb Q(i) = K_0$.
2. $B$ **violates `LineUnit`**: the nonzero polynomial $T \in B \setminus \{0\}$ satisfies $m \cdot T = 2^m T$ with $2^m \in \mathbb Q = F$ for every $m \in \mathbb Z$, yet $T \notin B^\times$.
3. Define a $2$-dimensional $\mathbb Q$-linear representation $\rho : \mathbb Z \to \mathrm{GL}_2(\mathbb Q)$ on $V = \mathbb Q e_1 \oplus \mathbb Q e_2$ by
   $$\rho(m) := \begin{pmatrix} 2^{-m} & 2^{-m} - 1 \\ 0 & 1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb Q) \qquad (m \in \mathbb Z).$$
   Then:
   - $D_{B,K_0}(\rho) = (B \otimes_{\mathbb Q} V)^G$ has **full invariant rank** $\dim_{K_0} D_{B,K_0}(\rho) = 2 = \dim_{\mathbb Q} V$, with $K_0$-basis $d_1 = T \otimes e_1$ and $d_2 = -1 \otimes e_1 + 1 \otimes e_2$;
   - the comparison map $\alpha_\rho : B \otimes_{K_0} D_{B,K_0}(\rho) \to B \otimes_{\mathbb Q} V$ is **injective**, and in the extended basis $(1 \otimes e_1, 1 \otimes e_2)$ its matrix is $A = \begin{pmatrix} T & -1 \\ 0 & 1 \end{pmatrix}$ with **nonzero determinant** $\det A = T \neq 0$, so $\alpha_\rho \otimes_B \operatorname{Frac}(B)$ is an isomorphism over $\mathbb Q(i)(T)$;
   - yet $\det A = T \notin B^\times$, $1 \otimes e_1 \notin \operatorname{im}(\alpha_\rho)$, $\operatorname{coker}(\alpha_\rho) \cong \mathbb Q(i)[T]/(T) \cong \mathbb Q(i) \neq 0$ (**$\alpha_\rho$ is NOT surjective**), and on the contragredient $\rho^\vee(m) = \rho(-m)^{\mathsf T} = \begin{pmatrix} 2^m & 0 \\ 2^m - 1 & 1 \end{pmatrix}$ the invariant dimension drops strictly to $\dim_{K_0} D_{B,K_0}(\rho^\vee) = 1 < 2$ (**`dualCrys` fails**).

**Proof.**
1. $\mathbb Q(i)[T]$ is a polynomial ring over a field, hence a unique factorization domain with $B^\times = \mathbb Q(i)^\times$. Suppose $f \in \mathbb Q(i)(T)^\times$ is fixed by $1 \in \mathbb Z$, and write $f = p(T)/q(T)$ in lowest terms with $p, q \in \mathbb Q(i)[T] \setminus \{0\}$, $\gcd(p, q) = 1$, and $q$ monic. Invariance $f(2T) = f(T)$ means $p(2T)\,q(T) = p(T)\,q(2T)$ in $\mathbb Q(i)[T]$. Since $T \mapsto 2T$ is a ring automorphism of $\mathbb Q(i)[T]$, $\gcd(p(2T), q(2T)) = 1$, so $q(T)$ divides $q(2T)$ and comparing degrees gives $q(2T) = 2^{\deg q} q(T)$ by monicity of $q$. Writing $q(T) = \sum_{k=0}^r q_k T^k$ ($q_r = 1$) yields $(2^k - 2^r) q_k = 0$ for all $0 \le k \le r$, hence $q_k = 0$ for $k < r$, i.e. $q(T) = T^r$. Substituting back gives $p(2T) = 2^r p(T)$, which by the same coefficient comparison forces $p(T) = c T^r$ for some $c \in \mathbb Q(i)^\times$. Coprimality $\gcd(c T^r, T^r) = 1$ forces $r = 0$, so $f = c \in \mathbb Q(i) = K_0$. Thus `FracInv` holds.
2. Immediate from $m \cdot T = 2^m T$ ($2^m \in \mathbb Q^\times$) and $\deg T = 1 > 0$.
3. First check the group law: $\rho(m_1)\rho(m_2) = \begin{pmatrix} 2^{-m_1} & 2^{-m_1}-1 \\ 0 & 1 \end{pmatrix}\begin{pmatrix} 2^{-m_2} & 2^{-m_2}-1 \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} 2^{-(m_1+m_2)} & 2^{-(m_1+m_2)} - 1 \\ 0 & 1 \end{pmatrix} = \rho(m_1 + m_2)$. Next let $w = b_1(T) \otimes e_1 + b_2(T) \otimes e_2 \in B \otimes_{\mathbb Q} V$. Invariance under the generator $1 \in \mathbb Z$ (where $\rho(1) = \begin{pmatrix} 1/2 & -1/2 \\ 0 & 1 \end{pmatrix}$) reads
   $$\tfrac{1}{2} b_1(2T) - \tfrac{1}{2} b_2(2T) = b_1(T), \qquad b_2(2T) = b_2(T).$$
   From $b_2(2T) = b_2(T)$ we get $b_2(T) = c_2 \in K_0$. Writing $b_1(T) = \sum_{k \ge 0} a_k T^k$ in $2^{-1}(b_1(2T) - c_2) = b_1(T)$ gives $a_0 - c_2 = 2 a_0$ (so $a_0 = -c_2$), $2 a_1 = 2 a_1$ ($a_1 = c_1 \in K_0$ arbitrary), and $2^k a_k = 2 a_k$ for all $k \ge 2$ (so $a_k = 0$ for $k \ge 2$). Conversely any $b_1(T) = c_1 T - c_2$, $b_2(T) = c_2$ satisfies $2^{-m}(c_1 \cdot 2^m T - c_2) + (2^{-m} - 1)c_2 = c_1 T - c_2$ for all $m \in \mathbb Z$. Hence
   $$D_{B,K_0}(\rho) = K_0(T \otimes e_1) \oplus K_0(-1 \otimes e_1 + 1 \otimes e_2)$$
   has $\dim_{K_0} D_{B,K_0}(\rho) = 2 = \dim_{\mathbb Q} V$. Its coordinate matrix $A = \begin{pmatrix} T & -1 \\ 0 & 1 \end{pmatrix}$ has $\det A = T \neq 0$, verifying Lemma 2(1) and Lemma 3 ($\det A = \det\rho(1)\cdot(1\cdot\det A) = \frac{1}{2}\cdot 2T$). Yet every element of $\operatorname{im}(\alpha_\rho) = B d_1 \oplus B d_2$ has the form $\bigl(T p_1(T) - p_2(T)\bigr) \otimes e_1 + p_2(T) \otimes e_2$ ($p_1, p_2 \in \mathbb Q(i)[T]$), on which the $\mathbb Q(i)$-linear functional $q_1(T) \otimes e_1 + q_2(T) \otimes e_2 \mapsto q_1(0) + q_2(0) \in \mathbb Q(i)$ vanishes identically! Since $1 \otimes e_1$ maps to $1 + 0 = 1 \neq 0$, $1 \otimes e_1 \notin \operatorname{im}(\alpha_\rho)$ and $\operatorname{coker}(\alpha_\rho) \cong \mathbb Q(i)$ via $(q_1, q_2) \mapsto q_1(0) + q_2(0)$. Finally, for $\rho^\vee(1) = \begin{pmatrix} 2 & 0 \\ 1 & 1 \end{pmatrix}$, invariance of $b_1^\vee(T) \otimes e_1^\vee + b_2^\vee(T) \otimes e_2^\vee$ requires $2 b_1^\vee(2T) = b_1^\vee(T)$ (forcing $b_1^\vee = 0$ in $\mathbb Q(i)[T]$ because $2^{k+1} \neq 1$ for all $k \ge 0$!) and then $b_2^\vee(2T) = b_2^\vee(T)$ ($b_2^\vee \in K_0$), so $D_{B,K_0}(\rho^\vee) = K_0(1 \otimes e_2^\vee)$ has dimension $1 < 2$: without `LineUnit`, $B$-admissibility is no longer closed under duals (`dualCrys` fails here just as over $B_{\mathrm{dR}}^+$ the negative Tate twist $\mathbb Q_p(-1)$ is $B_{\mathrm{dR}}^+$-admissible while its dual $\mathbb Q_p(1)$ has $(B_{\mathrm{dR}}^+ \otimes_{\mathbb Q_p} \mathbb Q_p(1))^{G_K} = 0$). $\square$

**Reading boundary.** The full-rank spanning and bijection proofs read at R3 `[Lean, read]` here are `span_eq_top_of_invariant`, `isCrys_iff_span`, and `comparison_bijective` in `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontaineFormalismOfRegular.lean:150–225` (with their functorial and top-level consumers in `:228–664,724–743`, `CrystallineSubrepresentation.lean:52–75`, `FontaineFormalismTensorEquiv.lean:45–176,650–677`, `ExistsSumOfIsCrys.lean:24–57`, and `ExistsCrystallinePeriodMatrixBcrisOfIsCrys.lean:18–111`), the coordinate period-matrix producer `exists_periodMatrix_of_finrank` in `ExistsPeriodMatrixOfFinrank.lean:9–103` (`TensorProductBasisCoordinates.lean:4–40`, `TensorProductBasisCoordinatesStatement.lean:6–7`) and its semistable callers `ExistsSemistablePeriodMatrixOfIsSemistable.lean:15–48`, `SemistableDieudonneModuleSpansTensorPeriodRing.lean:11–56`, and `SemistablePeriodMatrixAtLogZero.lean:186–213`, and the actual `IsPst` bridges `IsPotentiallySemistableOfSemistableRestrict.lean:14–85`, `DpstRankLeDimension.lean:15–90`, `DeRhamPotSemistable.lean:28–78`, `IsSstResToOfIsPst.lean:58–133`, and `ExistsInvertibleDPstPotSemistableCharacter.lean:41–178` (`DpstLetterTwistTensorEquiv.lean:30–46`), together with the pinned Mathlib determinant, fraction-ring kernel, adjugate, base-change range, and strong-rank-condition bodies in the [source ledger](../sources/SOURCES.md#regular-fullrank-comparison-source). The potentially semistable rank bound `rank_DpstUr_le`, compositum step, `LinearIndepOnOfFixed.lean`, and `isPst_of_isCrys` are inherited at their existing review status; Kummer non-coboundary, `StLat.not_frac`, `NoLog.kummer_not_coboundary`, and `stRegular` are inherited at their existing audit scope. Deep period-ring suppliers `FontaineBcris.regular` and `FontaineBcris.tensorInj` (`FontaineBcrisHolds.lean:19–23`) remain named `[Lean]` inputs, and the Hida ordinary identification earlier in the chapter remains `[Open]`. All `[Lean, read]` tags record source-level proof-body reading against the pinned archive, not a Lean kernel replay.

<a id="determinant-norm-units"></a>

#### 6.4.25.1 Recovering an algebra inverse from the determinant norm

**Motivation.** The [rank-one period argument](#period-ring-full-rank-surjectivity) supplies a unit in the coefficient ring $B_{\mathrm{st}}$ by taking the norm of a period in $B_{\mathrm{st}}\otimes_{\mathbb Q_\ell}L$. How can that scalar tell us the inverse of the period, an element of the larger algebra? Multiplication by the period is a linear operator on a finite free module. Its determinant tells us whether the linear equation $zy=1$ can be solved over the coefficient ring. The right-hand side for this equation is the coordinate vector of the **algebra identity**.

**Example over $\mathbb Z/8\mathbb Z$.** Let $B=\mathbb Z/8\mathbb Z$ and $A=B[t]/(t^2-2)$, with $t$ also denoting the residue of the indeterminate. Division by the monic polynomial gives unique coordinates in the basis $(1,t)$. For $z=a+bt$, the columns are the coordinates of $z\cdot 1=a+bt$ and $zt=2b+at$. Thus

$$
 M_z=\begin{pmatrix}a&2b\\ b&a\end{pmatrix},\qquad
 N_{A/B}(z)=a^2-2b^2.
$$

Take $z=3+t$. Its determinant is $9-2=7$, with $7^{-1}=7$ in $B$. The adjugate and the resulting inverse matrix are

$$
 M_z=\begin{pmatrix}3&2\\1&3\end{pmatrix},\qquad
 \operatorname{adj}(M_z)=\begin{pmatrix}3&-2\\-1&3\end{pmatrix},\qquad
 M_z^{-1}=7\operatorname{adj}(M_z)=\begin{pmatrix}5&2\\1&5\end{pmatrix}.
$$

The two matrix products have diagonal entries $17$ and off-diagonal entries $16$ and $8$, hence reduce to the identity. Applying $M_z^{-1}$ to the column $(1,0)^{\mathsf T}$ gives $5+t$. Directly, $(3+t)(5+t)=17+8t=1$ in $A$. The calculation uses a base with nonzero zero divisors, for instance $2\cdot4=0$.

**Example in a split algebra.** Give $A=\mathbb Q\times\mathbb Q$ the diagonal $B=\mathbb Q$-algebra structure. In the basis $e_0=(1,1)$ and $e_1=(1,-1)$, we have $e_0=1_A$ and $e_1^2=e_0$. For $z=(2,4)=3e_0-e_1$, the columns come from $ze_0=3e_0-e_1$ and $ze_1=-e_0+3e_1$. Therefore

$$
 M_z=\begin{pmatrix}3&-1\\-1&3\end{pmatrix},\qquad
 N_{A/B}(z)=9-1=8,\qquad
 M_z^{-1}=\tfrac18\begin{pmatrix}3&1\\1&3\end{pmatrix}.
$$

Multiplying the displayed matrices yields diagonal entries $(9-1)/8=1$ and off-diagonal entries $(3-3)/8=0$ in either order. Reading the first column gives $y=\frac38e_0+\frac18e_1=(1/2,1/4)$, and $(2,4)y=(1,1)$. In the coordinate idempotent basis $((1,0),(0,1))$ the multiplication matrix is $\operatorname{diag}(2,4)$, with the same norm $2\cdot4=8$. In that basis the identity has column $(1,1)^{\mathsf T}$, and the inverse diagonal matrix sends it to $(1/2,1/4)^{\mathsf T}$.

**Definition.** Let $B$ be a commutative ring and $A$ a commutative unital $B$-algebra that is finite free as a $B$-module. Write $m_z(x)=zx$. For an ordered $B$-basis $e$ write $[x]_e$ for the coordinate column of $x$ and $M_z$ for the matrix of $m_z$. Thus its $j$-th column is $[ze_j]_e$. Define $N_{A/B}(z)=\det_B(m_z)=\det M_z$. A change of basis conjugates $M_z$ by an invertible matrix over $B$. By multiplicativity, the determinants of the change-of-basis matrix and its inverse cancel, so the result is independent of the basis. The identities $m_1=\mathrm{id}$ and $m_{zz'}=m_z\circ m_{z'}$ make the norm multiplicative and unital. This is the classical determinant definition. [Milne, *Algebraic Number Theory*, v3.08, p. 31](https://www.jmilne.org/math/CourseNotes/ANT.pdf) · [Stacks Project, Lemma 31.18.6](https://stacks.math.columbia.edu/tag/0BD2)

**Lemma (matrix units).** A square matrix $M$ of finite size over $B$ is invertible if and only if $d=\det M$ belongs to $B^\times$. In that case $M^{-1}=d^{-1}\operatorname{adj}(M)$.

*Proof.* An inverse $P$ gives $\det M\det P=1$. For the converse, the entry $(i,j)$ of $M\operatorname{adj}(M)$ is the cofactor expansion along row $j$ after replacing that row by row $i$. When $i=j$, this gives $d$. When $i\ne j$, two rows agree and the determinant is zero. Transposing gives the other product identity. Thus both products with the adjugate are $dI$, and multiplying by the inverse scalar gives a two-sided matrix inverse. This uses the multilinear alternating determinant over a commutative ring, including rings where $2$ is a zero divisor.

**Theorem (unit reflection and recovery).** Under the hypotheses of the definition,

$$
 \operatorname{IsUnit}(N_{A/B}(z))\quad\Longleftrightarrow\quad\operatorname{IsUnit}(z).
$$

If $d=N_{A/B}(z)$ is a unit, the inverse element $y=z^{-1}$ has coordinates

$$
 [y]_e=d^{-1}\operatorname{adj}(M_z)[1_A]_e.
$$

*Proof.* A unit $z$ has $N_{A/B}(z)N_{A/B}(z^{-1})=N_{A/B}(1)=1$. Conversely, the matrix lemma provides the inverse of $m_z$ as a $B$-linear endomorphism of $A$. Apply this inverse to $1_A$. The resulting $y$ has the displayed coordinates and satisfies $zy=1_A$ in $A$. Commutativity gives $yz=1_A$. For each $x\in A$, $z(yx)=x$, so the inverse endomorphism is itself $m_y$. This also explains why the formula computed in any basis recovers the same element. Only the inverse of a unit of $B$ is used. The base may be any commutative ring.

**The proof at the Mathlib pin.** [Lean, read] `Algebra.norm_apply` is `rfl`: the norm is defined as the determinant monoid homomorphism composed with `Algebra.lmul`. The coordinate version `Algebra.norm_eq_matrix_det` rewrites the linear determinant in the chosen basis and identifies the matrix with left multiplication. `LinearMap.isUnit_iff_isUnit_det` chooses a finite basis of the free module, transports the unit test along `toMatrixAlgEquiv`, and rewrites the determinant using `LinearMap.det_toMatrix`. The matrix unit test packages two constructions as an equivalence of `Invertible` witnesses: the adjugate times the inverse scalar in one direction and the determinant of the inverse matrix in the other. Passing to the existence of those witnesses gives the `IsUnit` equivalence. The library proves the adjugate identity by linearity of the Cramer map on a row of the original matrix, using the determinant of an unchanged row replacement on the diagonal and the duplicate-row vanishing off it. Transposition gives the second identity.

`Module.End.isUnit_iff` goes from an endomorphism unit to bijectivity using both composition identities evaluated at each element. In the reverse direction it combines the given linear map with `Equiv.ofBijective` to obtain a linear equivalence, and uses its inverse in the unit. A2 uses only the surjectivity half of the forward implication, evaluated at $1_A$, followed by `IsUnit.of_mul_eq_one` in the commutative algebra. Thus the archive obtains the very element described by the adjugate formula, without evaluating coordinates in Lean. [Pinned declarations and reading levels](../sources/SOURCES.md#determinant-norm-units-source)

**Zero rank and the zero ring.** For a nonzero base, a free module of rank zero is the zero module. If it is $A$, then $0_A=1_A$, its sole element is a unit, and the empty multiplication matrix has determinant $1_B$. Both sides of the equivalence hold. If $B$ is the zero ring, the unital map forces $1_A=0_A$. Every coordinate module over $B$ has a single element, and the matrix determinant has the sole value $1_B=0_B$, which is a unit. Over this base the size of a basis need not be unique. The source proof of determinant independence for different finite index types invokes nontriviality in `Matrix.det_comm'` to identify their cardinalities in the nonzero case. The trivial-base branch follows because both determinant values belong to a singleton. The unit theorem itself carries no nontriviality hypothesis. [Pinned determinant proof](../sources/SOURCES.md#determinant-norm-units-source)

**What the hypotheses buy.** First weaken the unit hypothesis to a nonzero norm. In the first example, $z=t$ has multiplication matrix

$$
 M_t=\begin{pmatrix}0&2\\1&0\end{pmatrix},\qquad N_{A/B}(t)=-2=6\ne0.
$$

This matrix is singular, meaning noninvertible over $B$. It kills the nonzero column $(0,4)^{\mathsf T}$ because $2\cdot4=0$ in $B$. The equation $t(a+bt)=1$ would require $2b=1$ in $B$, which is impossible. In the split example a different warning is $z=(2,0)\ne0$, with diagonal matrix $\operatorname{diag}(2,0)$ and norm zero. Over an integral domain, even a nonzero determinant of an injective matrix may fail to be a unit, as the polynomial comparison example in [§6.4.25](#period-ring-full-rank-surjectivity) shows.

Next delete freeness while keeping finiteness. The $\mathbb Z$-algebra $\mathbb Z/8\mathbb Z$ is generated by $1$ as a module, but $8\cdot1=0$. Every free abelian group is torsion-free, so that generator is no basis. Multiplication by $2$ descends both from multiplication by $2$ and from multiplication by $10$ on a free module on one generator. Their one-by-one determinants in $\mathbb Z$ differ. Mathlib's `LinearMap.det` is defined with value $1$ when no finite basis exists, so its totalized `Algebra.norm` has value $1$ here even though $2$ is a nonunit of the quotient. Finite locally free algebras admit a separate construction by gluing local determinants. The argument with a single matrix over $B$ uses an actual finite $B$-basis. [Stacks Project, Lemma 31.18.6](https://stacks.math.columbia.edu/tag/0BD2)

**Back to the same period.** [Lean, read] In `ExistsInvertibleDPstPotSemistableCharacter.lean:162–178`, let $y_s$ be the period already provided by the construction in §6.4.25 and let $z=\mathrm{toA}\,P\,L\,y_s$. The coefficient ring is $B=B_{\mathrm{st}}$ and the algebra is $A=B\otimes_{\mathbb Q_\ell}L$, finite free by scalar extension of a finite $\mathbb Q_\ell$-basis of $L$. The preceding argument gives a nonzero norm and its transformation by a scalar character. The stable-line clause `hline` from `stRegular` supplies $N_{A/B}(z)\in B^\times$ at lines 162–173. This is the independent `LineUnit` input. The norm theorem takes that unit as its premise. At line 174 `GlobalTheory.NormBC.isUnit_of_isUnit_norm` gives the inverse in $A$. Lines 175–178 transport it through `toA` back to the ambient period tensor, with the product identity for the same $y_s\in\mathrm{Dpst}$. The exported statement passes the pair to `wdSpace_twist_equiv`, which uses the product identity in its surjectivity argument. The inverse is supplied in the ambient tensor; membership in the original `Dpst` is asserted for $y_s$. [A2 consumer map](../sources/SOURCES.md#determinant-norm-units-source)

**Reading boundary.** The local proof-body reading covers the named determinant, adjugate and endomorphism unit steps and the direct A2 application. The rank and period construction in §6.4.25 retains its existing evidence. Basis selection, the general matrix determinant library, generic unit transport and the tensor norm equivariance supplies are cited at the individual levels in the source register. The examples and the explicit coordinate formula are textbook calculations [Expository]. Chapter 11's spectral norm concerns absolute values and valuation topology. Here the norm is an algebraic determinant with values in the coefficient ring.

<a id="norm-selection-equivariance"></a>

#### 6.4.25.2 Choosing a period with nonzero norm and transporting its norm

**Motivation.** A rank-one representation over a coefficient field $L$ of degree $d$ gives $d$ period vectors over the unramified field. Each vector can have zero determinant norm, even when the family remains independent over the period ring. We need a combination with nonzero norm, with coefficients in the unramified field so that the combination belongs to $\mathrm{Dpst}$. Its fixed-vector equation then gives a stable line in the period ring.

**Example 1 (two singular basis vectors).** Let $R=\mathbb Q_3$, let $L=R(\theta)$ with $\theta^2=3$, and let $B$ be a copy of $L$ as an $R$-algebra. The odd valuation of $3$ makes $t^2-3$ irreducible. Write $\theta_B$ for the root in $B$ and $u=1\otimes\theta$ in $A=B\otimes_R L$. In the ordered $B$-basis $(1,u)$, multiplication by $a+bu$ sends $1$ to $a+bu$ and $u$ to $3b+au$. Hence

$$
 M_{a+bu}=\begin{pmatrix}a&3b\\ b&a\end{pmatrix},
 \qquad N_{A/B}(a+bu)=a^2-3b^2.
$$

Evaluation at $u=\theta_B$ and $u=-\theta_B$ identifies $A$ with $B\times B$, since the roots differ by the unit $2\theta_B$. Let $y_1=(1+u/\theta_B)/2$ and $y_2=(\theta_B-u)/2$. Their images are $(1,0)$ and $(0,\theta_B)$. In the basis $(1,u)$ their multiplication matrices are

$$
 M_{y_1}=\tfrac12\begin{pmatrix}1&\theta_B\\1/\theta_B&1\end{pmatrix},
 \qquad M_{y_2}=\tfrac12\begin{pmatrix}\theta_B&-3\\-1&\theta_B\end{pmatrix}.
$$

Their determinants are $(1-1)/4=0$ and $(\theta_B^2-3)/4=0$. The columns of the coordinate matrix $Y$ record the vectors themselves. We have

$$
 Y=\tfrac12\begin{pmatrix}1&\theta_B\\1/\theta_B&-1\end{pmatrix},
 \qquad \det Y=-\tfrac12,\qquad
 \operatorname{adj}Y=\tfrac12\begin{pmatrix}-1&-\theta_B\\-1/\theta_B&1\end{pmatrix}.
$$

Thus $(y_1,y_2)$ is a basis. Applying the adjugate to $(1,0)^{\mathsf T}$ gives $(-1/2,-1/(2\theta_B))^{\mathsf T}$. In this combination each constant contribution is $-1/4$ and the $u$ contributions cancel, giving $-1/2$ of norm $1/4$. For a choice over $\mathbb Q_3$, take $(1,1)$. The resulting element has coordinates $((1+\theta_B)/2,(1/\theta_B-1)/2)^{\mathsf T}$ and norm

$$
 \tfrac14\bigl((1+\theta_B)^2-3(1/\theta_B-1)^2\bigr)
 =\tfrac14\bigl((1+\theta_B)^2-(1-\theta_B)^2\bigr)=\theta_B.
$$

In split coordinates the norm of the general combination is the product $\theta_B X_1X_2$. The adjugate and the field-valued choice give two evaluations of this polynomial.

**Example 2 (a semilinear twist on a multiplication matrix).** Keep $R$, $L$ and $u$, and take $B=R[T]$ with $f(T)=-T$ and $f|_R=\mathrm{id}$. Put $w=(1+T)+u$ and $\chi=1+\theta$. With $F=f\otimes\mathrm{id}_L$, the map $\sigma(z)=F(z)(1\otimes\chi)$ is an $f$-semilinear bijection. Its inverse sends $z$ to $F^{-1}(z(1\otimes\chi)^{-1})$, since $(1+\theta)(1-\theta)=-2$. The matrices in $(1,u)$ are

$$
 M_w=\begin{pmatrix}1+T&3\\1&1+T\end{pmatrix},\qquad
 M_{F(w)}=\begin{pmatrix}1-T&3\\1&1-T\end{pmatrix},\qquad
 M_{1\otimes\chi}=\begin{pmatrix}1&3\\1&1\end{pmatrix}.
$$

The element $\sigma(w)=(1-T+u)(1+u)=(4-T)+(2-T)u$ gives the same matrix as the product of the last two matrices. The matrix and its determinant are

$$
 M_{\sigma(w)}=\begin{pmatrix}4-T&3(2-T)\\2-T&4-T\end{pmatrix},
 \qquad \det M_{\sigma(w)}=(4-T)^2-3(2-T)^2=4+4T-2T^2.
$$

This equals $f((1+T)^2-3)(-2)=f(N_{A/B}(w))N_{L/R}(\chi)$, with the field norm $1-3=-2$ viewed as a scalar in $B$. The coefficient action changes the diagonal entries of $M_w$ and changes the linear term of its determinant from $2T$ to $-2T$. The twist then multiplies the transformed determinant by $-2$.

**Definitions.** Use the determinant norm $N_{A/B}$ and the left multiplication matrix $M_z$ of [§6.4.25.1](#determinant-norm-units). For a family $y_1,\ldots,y_d$ in a finite free commutative $B$-algebra $A$, its norm polynomial is

$$
 Q_y(X)=\det\!\left(\sum_{i=1}^d X_i M_{y_i}\right)\in B[X_1,\ldots,X_d].
$$

An additive map $\sigma$ on a $B$-module is $f$-semilinear for a ring endomorphism $f$ if $\sigma(bz)=f(b)\sigma(z)$.

**Lemma 1 (an adjugate combination).** Let $B$ be an integral domain, let $A$ be finite free of rank $d$ over $B$, and let $y_1,\ldots,y_d$ be $B$-linearly independent. There is an $x\in B^d$ with $N_{A/B}(\sum_i x_i y_i)\ne0$.

*Proof.* Fix a basis $e$ and let $Y$ have columns $[y_i]_e$. Then $[\sum_i x_i y_i]_e=Yx$. If $\det Y=0$, over the fraction field there is a nonzero kernel vector. Clearing denominators gives a nonzero vector in $B^d$ in the kernel, contradicting independence. Take $x=\operatorname{adj}(Y)[1_A]_e$. The product $Yx=(\det Y)[1_A]_e$ gives $\sum_i x_i y_i=(\det Y)1_A$. Multiplication by this scalar is $(\det Y)I_d$, with norm $(\det Y)^d\ne0$. For $d=0$ the norm is $1$ by the empty determinant convention. [A2 and pinned kernel criterion](../sources/SOURCES.md#norm-selection-equivariance-source)

**Lemma 2 (restricting the coefficients).** Let $k\hookrightarrow B$ be an infinite subfield of an integral domain $B$, and let $A$ be finite free over $B$. If $Q_y$ has a nonzero value on $B^d$, then it has a nonzero value on $k^d$.

*Proof.* Evaluation at $x\in B^d$ commutes with the determinant, which is a sum of products of entries. Left multiplication by the combination has matrix $\sum_i x_i M_{y_i}$, so $Q_y(x)=N_{A/B}(\sum_i x_i y_i)$. Suppose a polynomial vanishes on a product of infinite subsets of $B$. Fix points in the first $d-1$ subsets. The resulting polynomial in the last variable is zero because a nonzero polynomial over the fraction field has at most its degree many roots. Each coefficient therefore vanishes on the grid in $d-1$ variables. Induction makes every coefficient zero, starting with constants in zero variables. Apply this argument to the image of $k$ in each variable. Vanishing on $k^d$ would make $Q_y$ the zero polynomial, contradicting its value on $B^d$. Lean uses the injectivity of `algebraMap` to give each range infinitely many points, and `MvPolynomial.funext_set` compares $Q_y$ with zero on the product of these ranges. [Classical and pinned grid arguments](../sources/SOURCES.md#norm-selection-equivariance-source)

**Lemma 3 (two tensor norm identities).** Let $L/R$ be a finite field extension, $B$ a commutative $R$-algebra with structure map $\iota_R$, and $A=B\otimes_R L$. For an $R$-algebra endomorphism $f$ of $B$, $w\in A$ and $\chi\in L$,

$$
 \begin{aligned}
 N_{A/B}((f\otimes\mathrm{id}_L)(w))&=f(N_{A/B}(w)),\\
 N_{A/B}(1\otimes\chi)&=\iota_R(N_{L/R}(\chi)).
 \end{aligned}
$$

*Proof.* An $R$-basis $e_j$ of $L$ gives the $B$-basis $b_j=1\otimes e_j$ of $A$. For $F=f\otimes\mathrm{id}_L$, each $b_j$ is fixed. The coordinates of $c\otimes v$ are $c\,\iota_R([v]_{e,i})$. Under $F$ they transform entrywise by $f$ because $f$ fixes the image of $R$. Additivity gives this for every tensor. Column $j$ of $M_{F(w)}$ is the column of $F(w)b_j=F(wb_j)$, so $M_{F(w)}$ is the entrywise image of $M_w$. Taking determinants proves the first formula, using `AlgHom.map_det` in Lean.

Left multiplication by $1\otimes\chi$ sends $c\otimes v$ to $c\otimes\chi v$. This is the base change of $m_\chi$, with matrix $\iota_R(M_\chi)$ entrywise in the corresponding bases. Taking determinants proves the second formula. The archive identifies the linear maps on pure tensors and invokes `LinearMap.det_baseChange`. By multiplicativity the twisted map $\sigma(w)=F(w)(1\otimes\chi)$ satisfies

$$
 N_{A/B}(\sigma(w))=f(N_{A/B}(w))\,\iota_R(N_{L/R}(\chi)).
$$

[Tensor basis and determinant transport](../sources/SOURCES.md#norm-selection-equivariance-source)

**Proposition (the nonzero period norm supplies a stable line).** In the tied setting of [§6.4.25](#period-ring-full-rank-surjectivity), put $R=\mathbb Q_\ell$, $k=R^{\mathrm{ur}}$ (the maximal unramified extension), $B=B_{\mathrm{st}}$ and $A=B\otimes_R L$. Suppose $\rho_m$ on the single-coordinate $L$-space $V$ acts on $G_K$ by $\chi(g)$ and is potentially semistable. Then there is a $y_s\in D_{\mathrm{pst}}(\rho_m)$ such that $n=N_{A/B}(\mathrm{toA}(y_s))$ is nonzero and its $R$-line is stable under $G_{KK_2}$ for some finite extension $K_2/R$. Here $KK_2$ denotes the compositum inside the chosen algebraic closure. The stable-line clause of `stRegular` makes $n$ a unit.

*Proof.* The three clauses of `stRegular` supply the domain property, the fixed-ratio condition and the stable-line condition. Write $d=[L:R]$. Potential semistability gives a finite $k$-basis of $D_{\mathrm{pst},\mathrm{ur}}$ of size $d$, since $V\simeq L$ over $R$. Transport the basis through the inverse of `toUr` and forget the submodule tags to obtain $y_i\in D_{\mathrm{pst}}(\rho_m)\subset V\otimes_R B$. Write $w_i=\mathrm{toA}(y_i)$, where evaluation at the unique coordinate followed by the tensor flip sends $v\otimes b$ to $b\otimes v(0)$. Independence over $k$ follows from the injective $k$-linear composite of `toB` with `toAlg`. The former puts $B$ on the left and the latter evaluates the single coordinate by a $B$-linear equivalence. The composite agrees with `toA` on the transported periods by the pure tensor identity.

By `mem_Dpst`, each $y_i$ has a finite fixed-stage witness. The proof of `exists_common_fixed` starts with $K$ for the empty family. At each insertion it takes the compositum of the current field and the new witness field. The fixing subgroup of the compositum lies in both prior fixing subgroups. Thus there is one finite $K'$ such that every $y_i$ is fixed for $g\in G_K\cap G_{K'}$. On $A$ put $f_g=\mathrm{actSt}(g)$ and $\sigma_g(w)=(f_g\otimes\mathrm{id}_L)(w)(1\otimes\chi(g))$. On a pure tensor the rank-one action multiplies $v(0)$ by $\chi(g)$ and sends $b$ to $f_g(b)$. The zero and sum cases extend this identity to all tensors, so each $w_i$ is fixed by $\sigma_g$. The tensor algebra map sends multiplication by $b$ to multiplication by $f_g(b)$, so $\sigma_g$ is $f_g$-semilinear.

Apply the invariant independence criterion from [§6.4.24](#dpst-unramified-rank-bound). If $b\ne0$ and $b f_g(b')=f_g(b)b'$ for all $g\in G_K\cap G_{K'}$, the equations hold on $G_{KK'}$ by its two subgroup inclusions. The fixed-ratio clause gives $b'=\iota_k(c)b$ for $c\in k$, with $\iota_k:k\to B$ the structure map. Thus the $k$-independent fixed family is $B$-independent. The tensor basis gives $A$ rank $d$ over $B$. Lemma 1 produces a nonzero norm with $B$-coefficients, and Lemma 2 selects $a_i\in k$ giving a nonzero norm as well. The field $k$ is infinite because it contains $R$.

Form $y_s=\sum_i\mathrm{mulV}(a_i,y_i)$. For each summand, `mulV_mem_Dpst` adjoins $a_i$ to a witness field for $y_i$. On the smaller fixing subgroup both the scalar and the vector are fixed. Closure under sums gives $y_s\in D_{\mathrm{pst}}$. On simple tensors `toA_mulV` carries the scalar into the left $B$-factor. By additivity,

$$
 z=\mathrm{toA}(y_s)=\sum_i\iota_k(a_i)w_i,\qquad n=N_{A/B}(z)\ne0.
$$

Apply `mem_Dpst` again, this time to $y_s$, to obtain a witness $K_2$. This controls the fixed stage of the combination after the coefficient choice. For $g\in G_{KK_2}$ we now have $\sigma_g(z)=z$. Also $\chi(g)\ne0$ because $\rho_m(g)\rho_m(g^{-1})$ sends the vector of coordinate $1$ to itself. Hence $\nu_g=N_{L/R}(\chi(g))\ne0$ because multiplication by a nonzero field element is an isomorphism. Taking norms and cancelling the embedded field unit gives

$$
 f_g(n)\,\iota_R(\nu_g)=n,\qquad f_g(n)=\iota_R(\nu_g^{-1})n.
$$

The witness demanded by `hline` is $\nu_g^{-1}\in R$ for each $g$. Since $n\ne0$ and the multiplier is nonzero, the $R$-line is stable. Apply `hline` at $KK_2$ to conclude $n\in B^\times$.

**Handoff.** At lines 174–178, `isUnit_of_isUnit_norm` from [§6.4.25.1](#determinant-norm-units) gives an inverse to this $z$, which is pulled back through `toA`. The interface `toA_mulB` identifies the period product with multiplication in $A$ on pure tensors and extends it by additivity in both arguments. The product identity pairs the same $y_s\in D_{\mathrm{pst}}$ with an inverse in the ambient tensor. In `wdSpace_twist_equiv` this pair supplies the factorization that puts every generating twisted period in the image of the comparison map, proving surjectivity. [A2 declaration and consumer map](../sources/SOURCES.md#norm-selection-equivariance-source)

**Remark (zero divisors and the domain hypothesis).** Lemma 1 holds over every nonzero commutative ring with the same full-size independence hypothesis. To see this, suppose $c\ne0$ annihilates $\det Y$. Choose the largest $r<d$ for which $c$ times an $r$-minor is nonzero, using the empty minor $1$ to start. Keep the rows of that minor and append an extra column to its columns. On these $r+1$ columns take the vector of signed $r$-minors of the retained rows multiplied by $c$, and extend by zero on other columns. The entry at the extra column is nonzero. The dot product with any row of $Y$ is, up to sign, $c$ times a bordered $(r+1)$-minor by cofactor expansion. It vanishes by repeated rows or maximality of $r$. This contradicts injectivity of $Y$. Thus $\det Y$ is a non-zero-divisor by the square case of McCoy's criterion. Its powers are nonzero, and the adjugate combination still works. In the zero ring the sole norm value is zero, the degenerate failure.

If independence is weakened to requiring each vector to be nonzero, genuine collapse occurs over $B=\mathbb Q[\epsilon]/(\epsilon^2)$. Take $A=B\times B$, $y_1=(\epsilon,0)$ and $y_2=(0,\epsilon)$. Both are nonzero and both are annihilated by $\epsilon$. The coordinate determinant is $\epsilon^2=0$ and the norm of any combination is $\epsilon^2x_1x_2=0$. Replacing $y_2$ by $(0,1)$ gives $\det Y=\epsilon$ and $(\det Y)^2=0$. This shows precisely how the nonzero-power step can fail if one knows only that the coordinate determinant is nonzero. The pinned archive proof uses `IsDomain B` for the fraction-field criterion and the nonzero-power step.

Lemma 2 also holds over a nonzero commutative ring containing an infinite subfield. In each variable choose more distinct $k$-points than the degree. The one-variable Vandermonde determinant is a product of nonzero differences in $k$, all units in $B$. Invert the evaluation matrix and apply the resulting coefficient test one variable at a time. [McCoy's criterion and Mathlib's domain hypotheses](../sources/SOURCES.md#norm-selection-equivariance-source)

**Remark (finite subfields).** Let $k=\mathbb F_q$, $B=k[T]$, and $A=B^{q+1}$ with pointwise multiplication and diagonal $B$-algebra structure. Index its coordinates by $\{\infty\}\cup k$. Take $y_1=(0,(1)_{a\in k})$ and $y_2=(1,(-a)_{a\in k})$. Set the remaining $y_i$ to zero to use $d=q+1$ variables. Lemma 2 assumes a nonzero value over $B$ and makes no independence assumption. In the coordinate basis the multiplication matrix is diagonal and

$$
 Q_y(X)=X_2\prod_{a\in k}(X_1-aX_2)=X_1^qX_2-X_1X_2^q.
$$

It is homogeneous of degree $q+1$ and has value $T^q-T\ne0$ at $(T,1,0,\ldots,0)$. On $k^{q+1}$ the first factor vanishes when $X_2=0$. In every other case the factor indexed by $X_1/X_2$ vanishes. Thus the coefficient-selection conclusion fails for this actual norm polynomial.

**Reading note.** The three A2 norm supplies, `norm_one_tmul`, `toAlg`, the common fixed stage and the assembly through `hline` have local proof-body readings. The examples and hypothesis analysis are textbook proofs and calculations. The three structural inputs use the previously recorded scope of `stRegular`. [Source register](../sources/SOURCES.md#norm-selection-equivariance-source)

<a id="crystalline-period-matrix-and-frobenius"></a>

#### 6.4.25.3 Crystalline period coordinates and Frobenius

**Motivation.** [Expository] Full-rank comparison supplies a basis of periods over the period ring. In those coordinates, Frobenius preserves the space of fixed periods. The change of basis and the matrix of Frobenius therefore belong to two different scalar rings.

**Example.** For the trivial one-dimensional representation over $F$, take $M=M'=1$ and $A=1$. For comparison, the nonunit determinant $T$ in the preceding $\mathbb Q(i)[T]$ example supplies independent columns of full rank but prevents their matrix from having an inverse over the ring. This is the step for which the comparison theorem uses `LineUnit`.

**Definitions.** Use the four scalar roles of §6.4.25. The base $F$ is the tensor base and the field of representation coordinates. The coefficient field $L$ acts on $V$ and on the right-tensor fixed space in the general rank convention. The fixed field $K_0$ acts on the left-tensor fixed space and supplies the entries of the Frobenius matrix below. The period ring $B$ is the ring of basis change, with $\operatorname{Frac}(B)$ used in the independence argument. In this consumer $L=F$: the generic declaration writes $F=\mathbb Q_p$ and the local specialization takes $F=\mathbb Q_\ell$, $G=G_K$ and $B=B_{\mathrm{cris}}$. Write $\iota_F$ and $\iota_0$ for the scalar maps to $B$. For a fixed $F$-basis $v$ of the same representation $\rho$ on $V$, put $d=\dim_F V$ and $R_g=\iota_F([\rho(g)]_v)$, entrywise. Write $g$ and $\varphi$ entrywise on matrices over $B$.

**Lemma.** [Lean, read] Let the period datum have domain $B$, `FracInv` and `LineUnit`, and suppose the given finite-dimensional $F$-representation $\rho$ is crystalline for that datum. There exist $M,M'\in M_d(B)$ and $A\in M_d(K_0)$ with
$$MM'=M'M=I_d,\qquad \mathrm{IsUnit}(\det A),\qquad \varphi(M)=M\iota_0(A),\qquad R_g g(M)=M\quad(g\in G).$$
The Lean statement returns $MM'=I_d$ and obtains the reverse product in the proof. The local wrapper gives these data on the same $\mathbb Q_\ell$-representation under `IsCrys ((PP l).PD K) ρ`. In that wrapper the period matrices have entries in $B_{\mathrm{cris}}$. [Declaration and call sites](../sources/SOURCES.md#crystalline-matrix-consumer-source)

**Proof.** Full crystalline rank gives a $K_0$-basis of $D_{B,K_0}(\rho)$. Scalar extend it to $B$, then transport it by `comparison_bijective`, whose surjectivity was proved by the stable determinant line and the adjugate in §6.4.25. The two change-of-basis matrices between the transported basis and $1\otimes v$ are $M,M'$. Fixedness of the transported columns gives $R_g g(M)=M$.

Let $C=M'\varphi(M)$. Frobenius fixes $\iota_F(F)$ and commutes with the group action, so $R_g g(\varphi(M))=\varphi(M)$. Inverting the original covariance equation gives $g(M')=M'R_g$. Consequently $g(C)=C$. Apply `PD.invB` to each entry to get $\iota_0(A)=C$, whence $\varphi(M)=M\iota_0(A)$. Over $B$ the product of $C$ with $\varphi(M')M$ is the identity. If $\det A$ were zero in $K_0$, its scalar image would be zero by `RingHom.map_det`, and `Matrix.det_mul` applied to that product would give $0=1$ in $B$. Since $K_0$ is a field, $\det A$ is a unit in $K_0$. The period matrix $M$ already has its inverse over $B$ by basis change.

**Remarks.** [Lean, read] In the fixed-period basis, Frobenius operates by $x\mapsto A\sigma(x)$ on $K_0$-coordinates, where $\sigma$ is the Frobenius on $K_0$ in the period datum. The call in `CrysSlopes.lean:81–84` passes $A$ and its determinant unit to the Frobenius-iteration producer and passes $M,M'$ to the crystalline period relation. The call in `WtMatFix.lean:247–253` uses the covariance and the period inverse in the weight-zero argument, with the Frobenius data supplied separately. These downstream bodies are read at their call sites (R2).

The fixed semistable comparison uses $B_{\mathrm{st}}$ and its own fixed-rank premise. Its log-zero consumer evaluates both the matrix and its inverse at $-b$ for the shifted variable $X+b$. In the audited Laurent model $b=5t+3$ and the upper-right period entry is $-t^{-1}(X+b)$. At $X=-b$ the two matrices become $\operatorname{diag}(t^{-1},1)$ and $\operatorname{diag}(t,1)$. At $X=0$ the upper-right entry is $-b/t$, and the two sides of the shifted covariance identity differ there by $(b-g(b))/t$ when $g(b)\ne b$. The potentially semistable comparison over $U=F^{\mathrm{nr}}$ gives the multiplication **injection** of §6.4.24. In §6.4.26 the finite restriction fixes the period columns and the corresponding fixed coefficients lie in $H\cap U$, as in the audited nonnormal tower $H=\mathbb Q(\sqrt[3]{2})$, $U=\mathbb Q(\omega)$ with $\omega$ a primitive cube root of unity. The fixing subgroup in the splitting field sends $\omega$ to $\omega^2$ by complex conjugation and fixes exactly $\mathbb Q$ on $U$. The two fixed columns $(1,1)$ and $(\omega,\omega^2)$ for conjugation with coordinate swap have determinant $\omega^2-\omega\ne0$, so fixedness tests each coefficient separately. This coordinate descent and the upper rank bound give the potential rank equality. The separate rank-one norm consumer gives an inverse in its ambient tensor algebra.

**Evidence boundary.** [Lean, read] The matrix construction and its local wrapper are at R3. The comparison proof and the original examples inherit the independent audit. `FontaineBcris`, `PcRes.main` and the deeper local model and filtration supplies retain their named input boundary here; `PcRes.main` is read in [§6.4.27](#potentially-crystalline-restriction). The Hida identification remains [Open]. Lean kernel replay remains pending.

<a id="semilinear-coordinate-descent"></a>

### 6.4.26 Fixed coordinates and finite-extension descent

#### Motivation

A period fixed by a local Galois group may first be written as a linear combination with coefficients in a large field. To count how many independent periods there are, we need the degree of the field that actually supplies those coefficients. Two facts accomplish this. Uniqueness of coordinates makes each coefficient fixed. A fixed-field identity then specifies the smaller field to which it belongs.

The archive applies this argument to semistable periods over a finite extension of a local field. The coefficients initially belong to the algebraic maximal unramified extension. After descent they belong to its finite intersection with the field of restriction. We use the $F$, $U$, $K$, and $V$ of [§6.4.24](#dpst-unramified-rank-bound) with $L=F$ for the restriction theorem, and the same period tensors before and after restriction. The fixed-field matrix construction of [§6.4.25](#period-ring-full-rank-surjectivity) applies when a restriction satisfies `IsSst`.

#### Two quadratic calculations

**Example 1. A sign on one tensor factor.** Let $E=\mathbb Q(i)$ and let $\sigma$ be conjugation. Since $X^2+1$ is irreducible over $\mathbb Q$ and both roots lie in $E$, this is a quadratic Galois extension. Its fixed field is $\mathbb Q$ since $\sigma(a+bi)=a-bi$ for $a,b\in\mathbb Q$. On $E^2=E\otimes_{\mathbb Q}\mathbb Q^2$, combine conjugation on the first factor with $\operatorname{diag}(1,-1)$ on the second. The resulting map is $T(z,w)=(\bar z,-\bar w)$ and $T^2=1$. Its fixed vectors are exactly $(a,bi)$ for $a,b\in\mathbb Q$. The columns $b_1=(1,0)$ and $b_2=(0,i)$ are both fixed and their determinant is $i$, so they are independent over $E$.

For $x=(2,-3i)$ the coefficients in the fixed basis are $(2,-3)$. In the original tensor basis the second entry is $-3i$. With $B=\operatorname{diag}(1,i)$ and $A=\operatorname{diag}(1,-1)$, the relation is $A\sigma(B)=B$, where $\sigma$ acts entrywise. More explicitly, $T(s,ti)=(\bar s,\bar t i)$, so for every $(s,t)\in E^2$, the vector $B(s,t)$ is fixed precisely when $s$ and $t$ are rational.

**Example 2. A swap in a nonstandard basis.** Take $E=\mathbb Q(r)$ with $r^2=2$ and $\sigma(r)=-r$. The irrationality of $r$ and the two roots $\pm r$ give a quadratic Galois extension with fixed field $\mathbb Q$. On $E^2$ set $T(z,w)=(\sigma(w),\sigma(z))$. Applying $T$ twice gives the identity. Write $A$ for the swap matrix and let $B$ have the fixed columns $(1,1)$ and $(r,-r)$.

$$
 A=\begin{pmatrix}0&1 \\ 1&0\end{pmatrix},
 \qquad B=\begin{pmatrix}1&r \\ 1&-r\end{pmatrix},
 \qquad A\sigma(B)=B,\qquad \det B=-2r.
$$

Every fixed vector is $(z,\sigma(z))$. If $z=a+br$ with $a,b\in\mathbb Q$, its coordinates relative to $B$ are $(a,b)$. In particular, for $(z,w)=(3+2r,3-2r)$ the inverse coordinate calculation gives $(z+w)/2=3$ and $(z-w)/(2r)=2$. This example changes both columns of the original tensor basis. In a general basis with column matrix $C$, the new semilinear matrix is $C^{-1}A\sigma(C)$, obtained by applying $T$ to $Cv$. The choice $C=B$ gives the identity matrix with the scalar conjugation still acting.

#### Definitions

A map $T$ on a vector space over $E$ is $\sigma$-semilinear when it is additive and $T(cx)=\sigma(c)T(x)$ for all $c\in E$ and all vectors $x$, where $\sigma$ is a field automorphism of $E$. For a group $G$ acting on $E$ and semilinearly on a vector space $D$, write $E^G$ and $D^G$ for the elements fixed by every $g\in G$. A family is pointwise fixed if each of its vectors is fixed. A subspace can be stable under every $g$ while some of its vectors move.

For the local application, put $F=\mathbb Q_\ell$, $\Omega=\overline F$, and let $U$ denote the subfield generated over $F$ by the roots of unity of order prime to $\ell$. This is the algebraic unramified coefficient field used in the archive. For a finite intermediate field $H$ of $\Omega/F$, write $G_H=\operatorname{Gal}(\Omega/H)$ and $H_0=H\cap U$. Here $H$ can be the field of restriction $K'$ in the final application. Let $P$ be the archive's local period data with semistable ring $B=B_{\mathrm{st}}(P)$. For an $F$-linear representation $\tau$ of $G_H$ on $V$, let $M=V\otimes_F B$. On pure tensors the action is
$$T_g(v\otimes b)=\tau(g)v\otimes g_B(b),$$
where $g_B$ is the period-ring automorphism. The space $S=D_{\mathrm{st}}(P,\tau)$ consists of elements of $M$ fixed by all of $G_H$. The space $D=D_{\mathrm{pstUr}}(P,\tau)$ has as its underlying additive group the tensors fixed over some finite extension of $H$. Its $U$-scalar multiplication comes from multiplying the period factor, so $c(v\otimes b)=v\otimes\iota(c)b$ for the structural map $\iota:U\to B$. Thus the same action is $F$-linear on $M$ and semilinear for the $U$-structure on $D$.

#### The coordinate lemma and the fixed-field identity

**Lemma (coordinate uniqueness).** Let $E$ be any field, $D$ an $E$-vector space, and $(b_j)_{j\in I}$ an $E$-independent family indexed by a finite set $I$. Let $\sigma:E\to E$ be any function, and let $T:D\to D$ be additive with $T(cy)=\sigma(c)T(y)$ for every $c\in E$, $y\in D$. Assume $T(b_j)=b_j$ for every $j$. For every coefficient vector $(c_j)$ for which $x=\sum_j c_j b_j$ satisfies $T(x)=x$, one has $\sigma(c_j)=c_j$ for every $j$.

**Proof.** Additivity gives $T(x)=\sum_j T(c_j b_j)$. Twisting the coefficients and using pointwise fixation gives $T(x)=\sum_j \sigma(c_j)b_j$. Equality with $x$ and independence identify the two coefficient vectors. In the group setting, repeat the argument for every $g$. Conversely, coefficients in $E^G$ give a fixed sum. Thus the intersection of $D^G$ with the $E$-span of these columns is their $E^G$-span, and their expressions there are unique. [Lean, read] `GlobalTheory.Pst.semilinear_coord_fixed` in `MemClosureMulVOfFinrankEq.lean:11–17` uses `map_sum`, the two action hypotheses, and `Fintype.linearIndependent_iffₛ`.

**Lemma (the actual fixed field).** For every finite intermediate field $H$ of $\Omega/F$, $U$ is preserved by $G_H$ and $U^{G_H}=H_0$.

**Proof.** Each automorphism takes a root with $\zeta^m=1$ to one satisfying the same equation. Since it fixes $F$ and commutes with sums, products and inverses, it preserves the generated field, and applying the same argument to its inverse gives equality. If $c\in U$ is fixed by every $g\in G_H$, then $c\in H$ by the fixed-field identity for $\Omega/H$. To see the latter algebraically, if $c\notin H$, its minimal polynomial over $H$ is separable of degree at least two. Sending $c$ to a distinct root defines an $H$-embedding of $H(c)$ in $\Omega$ that extends to an automorphism of the algebraic closure. This contradicts fixation. The reverse inclusion follows because every $g\in G_H$ fixes $H$. The archive uses `galois_mem_Kur` and `mem_of_GK_fixed` (`MemClosureMulVOfFinrankEq.lean:21–35`), with the latter invoking Mathlib's `InfiniteGalois.fixedField_fixingSubgroup`. [Lean, read]

#### Proof of the semistable rank lower bound

**Proposition.** For each prime $\ell$, each local period datum $P$ as above, every finite $H/F$ inside $\Omega$, every finite-dimensional $F$-vector space $V$, and every $F$-linear representation $\tau$ of $G_H$ on $V$, assume $D$ is finite-dimensional over $U$ and $\dim_F S=[H_0:F]\dim_F V$ (the archive's `IsSst`). Then $\dim_F V\leq\dim_U D$.

**Proof.** A period fixed over $H$ is already potentially fixed, with witness $H$. Write $s\mapsto s_D$ for this inclusion into $D$, and $\operatorname{val}:D\to M$ for the map forgetting the period subtype. The semilinearity used on $D$ comes from the multiplication law on $B$ and $g_B(\iota(c))=\iota(g(c))$. On $v\otimes b$, applying the action after multiplication gives $\tau(g)v\otimes g_B(\iota(c))g_B(b)$, equal to multiplying the transformed tensor by $g(c)$. Pure tensors generate additively, so this suffices. The coefficient identity on $B$ comes from its constant-polynomial inclusion and the local-data field `LocPrime.actQ_Kur`. To see that these maps restrict to potentially fixed tensors, a $g$-translate of a period fixed over $J$ is fixed over $gJ$ by conjugation. Multiplication by $c\in U$ preserves potential fixation by enlarging $J$ to $J F(c)$, which is finite and fixes both factors. The archive uses `actD` and `mulD` for these restrictions and `toUr` for the additive identification with $D$.

Choose an independent subset $(b_j)_{j\in I}$ **from the image of $S$ in $D$** that spans its $U$-span. Existence follows by taking a maximal independent subset: in finite-dimensional $D$ one can take an independent subset of largest cardinality. Any image vector outside its span would extend it, since a relation with a nonzero new coefficient would express that vector in the old span. This supplies a finite set of columns and covers the case $I=\varnothing$. It makes no choice of basis of $M$ and needs only pure-tensor extensionality for the action identity. For each $s\in S$ let $s_D=\sum_j c_j b_j$ with $c_j\in U$. Both $s_D$ and every $b_j$ are fixed by $G_H$. Apply the coordinate lemma for each $g\in G_H$, then the fixed-field identity, to obtain $c_j\in H_0$ for every $j$.

The map $f:H_0^{I}\to M$ sending $(a_j)$ to $\sum_j \iota(a_j)\operatorname{val}(b_j)$ is $F$-linear. Here multiplication by $\iota(a_j)$ is on the period factor. Additivity follows from distributivity, and $F$-homogeneity from the scalar tower $F\to U\to B$ and the defining balance relation on $V\otimes_F B$. The descended coefficient vector maps to $s$, so $S\subseteq\operatorname{im}(f)$. Set $d=[H_0:F]$. The inclusion $H_0\subseteq H$ makes $d$ finite and the element $1$ gives $d>0$. Consequently
$$d\dim_F V=\dim_F S\leq\dim_F\operatorname{im}(f)\leq |I|d.$$
Cancel $d$ and apply $|I|\leq\dim_U D$. This argument includes $V=0$. [Lean, read] `IsPotentiallySemistableOfSemistableRestrict.lean:28–73`, with the coordinate call at lines 56–60.

#### Remarks on restriction, scope, and failure cases

**Restriction consumer.** Given finite embedded fields $K\subseteq K'$ and an $F$-linear representation $\rho$ of $G_K$ on finite-dimensional $V$, put $\tau=\rho|_{G_{K'}}$. With the supplied data of types LocAinf and LocTied, the inherited `rank_DpstUr_le` supplies the upper bound $\operatorname{rank}_U D_{\mathrm{pstUr}}(P,\tau)\leq\dim_F V$ from the domain and fixed-ratio clauses of `stRegular`. This makes $D_{\mathrm{pstUr}}(P,\tau)$ finite-dimensional over $U$. The proposition and `IsSst` give equality. Under restriction, the potentially fixed tensors agree in the same ambient tensor product. A tensor fixed over a finite $J\supseteq K$ is fixed over $JK'$ for the restricted action, and a witness $J'\supseteq K'$ for the restricted action already witnesses potential fixation for $\rho$. Multiplication by $U$ is the same on both copies, so this identification preserves $U$-rank. Hence $\rho$ satisfies `IsPst`. This is the chain `Dpst_resTo` → `isPst_resTo_iff_padic` → `isPst_of_isSst_resTo`. Neither normality of $K'/K$ nor continuity of $\rho$ is required by these declarations. Finite fields are used for witnesses, composita and finite positive degree, and finite-dimensionality makes the chosen family finite. The group law is used for transport of witnesses. The coefficient proof uses only finite sums, pointwise equalities and the algebraic fixed-field identity.

**A nonzero period in the original setting.** For any supplied tied period data, take the trivial representation on $V=F$. Identify $M$ with $B$ by $v\otimes b\mapsto vb$. The vector $1$ is fixed and nonzero because the tied data supply a domain. The fixed-ratio clause with denominator $1$ identifies all $G_H$-fixed elements of $B$ with the image of $H_0$. Conversely, every scalar in that image is fixed by equivariance. The map from $H_0$ is injective because it is unital into a nonzero ring, so this representation is semistable over every finite $H$. The same argument over each finite witness field places all potentially fixed elements in the image of $U$. Every $c\in U$ has the finite witness $HF(c)$, so the potentially fixed module is exactly the image of $U$, of rank one. At the fixed level the generator $1$ gives the one-by-one identity period matrix of §6.4.25.

There is a second direct call at `MemClosureMulVOfFinrankEq.lean:76–86`. It starts with a subspace $S\subseteq D_{\mathrm{st}}$ and an `IsPst` hypothesis, applies the same coordinate argument to elements of $S$, and uses the prescribed rank of $S$ to make its chosen columns span all of $D_{\mathrm{pstUr}}$. It returns membership in the **additive subgroup generated** by the $U$-multiples of elements of $S$. The statement also carries stability under multiplication by scalars in $H_0$, where this call uses $H=K$. The proof takes that premise at line 49 and needs only the other hypotheses. The final proof uses a finite sum. The closure in that statement is algebraic.

**What fails.** In Example 1 take the acting subgroup to be trivial while retaining $\mathbb Q$ as the proposed field of definition. The nonzero vector $i b_1$ is fixed, but its first coefficient is outside $\mathbb Q$. The scalar field fixed by the actual acting group is $E$. For a different failure, keep $\sigma$ equal to conjugation but replace the action on $E^2$ by the $E$-linear identity, keeping the standard columns. Again $i(1,0)$ is fixed and its first coefficient is $i\neq\sigma(i)$. This action violates the required scalar rule at $i(1,0)$. With genuine conjugation on $E$, the singleton $(i)$ spans a stable line but is moved by $\sigma$, and the fixed vector $1=(-i)i$ has nonfixed coefficient. Even with pointwise fixed columns, dependence destroys uniqueness: in $E$ use $b_1=b_2=1$ and the coefficients $1+i,-i$ for the fixed vector $1$.

**Relation to Galois descent.** For a finite Galois extension $E/k$ and a genuine semilinear action of $\operatorname{Gal}(E/k)$ on an $E$-vector space $W$, the classical theorem supplies the full $k$-form $W^G$, with $E\otimes_k W^G\to W$ an isomorphism. In particular it gives a basis of fixed vectors over $E$. The coordinate lemma assumes an already fixed independent family and answers a question within its span. Its hypotheses on the family are narrower and its hypotheses on the scalar map and acting group are weaker. The archive chooses columns from a specified space of fixed periods, with precisely the span needed for the dimension inequality. See Keith Conrad, *Galois Descent*, Definition 2.1, Example 2.6 and Theorem 2.14, pp. 4–6. [Author's notes](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisdescent.pdf)

The [finite Galois descent companion](06-finite-galois-semilinear-descent.md) proves the classical theorem and gives its matrix and tensor inverse formulas.

**Reading boundary.** The additional inputs are local period data and the inherited upper bound. The comparison isomorphism and stable-line unit arguments are separate. `PcRes.main`, `FontaineBcris.regular`, and `FontaineBcris.tensorInj` remain named [Lean] interfaces here; `PcRes.main` is read in [§6.4.27](#potentially-crystalline-restriction). The proof-body readings use archive A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. [Source and declaration map](../sources/SOURCES.md#semilinear-coordinate-descent-source)

<a id="potentially-crystalline-restriction"></a>

### 6.4.27 Potentially crystalline modules after finite restriction

#### Motivation

A representation of the local Galois group $G_K$ is called potentially crystalline when it becomes crystalline after restriction to the Galois group of some finite extension $K'/K$. The archive packages this notion as data: a subgroup $H$ of $G_K$, the period datum of $K$, a second period datum on $H$, and a list of compatibilities between the two. The potentially crystalline module and the potentially crystalline predicate are then defined through the second datum. This section reads the declaration that identifies that packaged module with the ordinary crystalline module of the restricted representation over $K'$, and the packaged predicate with ordinary crystallinity over $K'$. The statement is used in the chain of [§6.4.23](#local-record-inertia-polynomial): a potentially crystalline hypothesis is first converted into crystallinity over $K'$, the rank consumer of [§6.4.24](#dpst-unramified-rank-bound) then gives potential semistability over $K'$, and the restriction identity of [§6.4.26](#semilinear-coordinate-descent) transports it back to $G_K$.

Two cautions organise the section. First, the dimension normalisation of crystallinity changes with the field: over $K'$ the count is $[K'_0:\mathbb Q_\ell]\dim V$, where $K'_0$ is the maximal unramified subfield of $K'$, not $[K_0:\mathbb Q_\ell]\dim V$. The number $[K'_0:\mathbb Q_\ell]$ is the residue degree of $K'$ over $\mathbb Q_\ell$; it is not $[K':\mathbb Q_\ell]$ merely because $K'/K$ is unramified, and Example C below is a local field where the two differ. Second, nothing in this section produces crystallinity or semistability over the original field $K$. The two polynomial illustrations show, at the level of fixed tensors, that a count over the larger field need not descend. They are not period data, and the section does not use them to exhibit a genuine potentially crystalline representation that fails to be semistable.

#### Examples

**Example C: a relatively unramified layer over a ramified base.** Let $F=\mathbb Q_3$, $K=F(\sqrt 3)$ and $K'=K(i)$ with $i^2=-1$. The polynomial $X^2-3$ is Eisenstein at $3$, so $K/F$ is totally ramified of degree $2$, with $e(K/F)=2$, $f(K/F)=1$ and residue field $\mathbb F_3$. The polynomial $X^2+1$ has no root among $0,1,2$ modulo $3$, since $0^2+1=1$, $1^2+1=2$ and $2^2+1=5\equiv 2$, and its discriminant $-4$ is a $3$-adic unit. So $X^2+1$ stays irreducible over the residue field $\mathbb F_3$ of $K$, and $K'/K$ is unramified of degree $2$. Multiplying, $[K':F]=4$, $e(K'/F)=2$ and $f(K'/F)=2$.

Now compute the two unramified fields in the archive's sense, $K_0=K\cap U$ and $K'_0=K'\cap U$, where $U$ is generated over $F$ by the roots of unity of order prime to $3$. By the classical description of unramified extensions of a local field, $U$ is the largest unramified extension of $F$ in the fixed algebraic closure, and an unramified subextension of a finite extension $M/F$ has degree at most $f(M/F)$, with equality for $M\cap U$ [Classical]. Hence $[K_0:F]=f(K/F)=1$, so $K_0=F$. The element $i$ is a root of unity of order $4$, prime to $3$, so $F(i)\subseteq K'\cap U$; as $[F(i):F]=2=f(K'/F)$, we get $K'_0=F(i)$ and $[K'_0:F]=2$. Thus $K'/K$ is unramified while $K'_0=\mathbb Q_3(i)\ne K'$, and
$$[K'_0:F]=2=[K_0:F]\,[K':K]\ne 4=[K':F].$$
For a representation $\rho$ of $G_K$ with $\dim_L V=d$, crystallinity of $\rho\circ\mathrm{incl}$ over $K'$ in the sense of the theorem below asks for $\dim_L D_{\mathrm{cris}}=2d$, not $4d$, while crystallinity over $K$ asks for $d$.

**Two fixed-space illustrations.** The next two models replace the Galois group by a small group acting on a polynomial ring, as in [§6.4.24](#dpst-unramified-rank-bound). They compute fixed tensors and compare the resulting dimensions with the two normalisations. The ring fixed by the whole group plays the role of $K_0$, and the ring fixed by the finite-index subgroup plays the role of $K'_0$.

Neither model is a period datum, and neither can be completed to one. The structure `PeriodData` (archive `Statement.lean:75–111`) requires an element $t$ of $B$ with `t_unit : IsUnit t` and a $\mathbb Q$-algebra endomorphism $\varphi$ of $B$ with `t_φ : φ t = (p : Qp) • t` for a prime $p$ (lines 105–108). In Illustration A′ below, $B=\mathbb Q[X]$; its units are the nonzero rational constants, and every $\mathbb Q$-algebra endomorphism fixes them, so $\varphi(t)=t\ne pt$. In Illustration A, $B=\mathbb Q(i)[X]$; its units are the nonzero elements of $\mathbb Q(i)$. Since $\varphi(i)^2=-1$ in the domain $B$, $\varphi(i)=\pm i$, so $\varphi$ maps $\mathbb Q(i)$ to itself and $\varphi^2$ is the identity on it. A unit $t$ with $\varphi(t)=pt$ would give $t=\varphi^2(t)=p^2t$, hence $t=0$, which is not a unit. The same argument, with the finite order of $\varphi$ on the number field $E$ in place of $\varphi^2$, excludes the ring $B=E$ of Model B. So the illustrations check fixed spaces and normalisations only. They do not instantiate the theorem below, and they say nothing about the genuine rings $B_{\mathrm{cris}}$ and $B_{\mathrm{st}}$.

**Illustration A: the toy unramified field grows (fixed spaces only).** Let $E=\mathbb Q(i)$ and $B=E[X]$. Let $G=C_2\times\mathbb Z$ act by $(\epsilon,m)$: conjugate the coefficients when $\epsilon=1$ and substitute $X+m$ for $X$. Put $H=\{0\}\times\mathbb Z$. Then $H$ is normal of index $2$. By the translation argument of §6.4.24, a polynomial fixed by all translations is constant, so $B^{H}=E$ and $B^{G}=\mathbb Q$. In the dictionary of this illustration the toy fields are $K_0=\mathbb Q$ and $K'_0=E$, with $[K'_0:K_0]=2$. Take $V=\mathbb Q e_1\oplus\mathbb Q e_2$ with $\rho(\epsilon,m)=\operatorname{diag}(1,(-1)^\epsilon)$. A tensor $c_1\otimes e_1+c_2\otimes e_2$ with $c_j\in B$ is fixed by $H$ exactly when both $c_j$ are constants, so the $H$-fixed space is $E e_1\oplus E e_2$ of $\mathbb Q$-dimension $4=[K'_0:\mathbb Q]\cdot 2$. It is fixed by all of $G$ exactly when $c_1\in\mathbb Q$ and $c_2\in i\mathbb Q$, a space of $\mathbb Q$-dimension $2=[K_0:\mathbb Q]\cdot 2$. The $G$-fixed space sits inside the $H$-fixed space, and each count equals its own normalisation. The factor between the two normalisations is $[K'_0:K_0]$, the toy analogue of $[K'_0:F]/[K_0:F]$. It is not the degree of any toy field $K'$ over $K$, because the illustration has no such fields.

**Illustration A′: the toy unramified field does not grow, and the base count drops (fixed spaces only).** Let $B=\mathbb Q[X]$ with $G=\mathbb Z$ acting by $X\mapsto X+1$ and let $H=2\mathbb Z$, normal of index $2$. Polynomials fixed by $X\mapsto X+2$ are constant, so $B^{H}=B^{G}=\mathbb Q$, and both toy fields are $\mathbb Q$. Take $V=\mathbb Q e$ with $\rho(m)=(-1)^m$. A tensor $b\otimes e$ is $G$-fixed when $-b(X+1)=b(X)$. If $b\ne 0$ has leading coefficient $a$, comparing leading coefficients gives $-a=a$, a contradiction; so $b=0$ and the $G$-fixed space is zero, strictly below the normalisation $1$. The same tensor is $H$-fixed when $b(X+2)=b(X)$, which forces $b$ constant, so the $H$-fixed space is $\mathbb Q e$ of dimension $1=[K'_0:\mathbb Q]\cdot 1$. In fixed-space terms, the count reaches its normalisation for $H$ and not for $G$. Adjoining a second variable $Y$ with trivial action does not change this: in $\mathbb Q[X,Y]$, comparing the coefficients of the top power of $X$ in $-b(X+1,Y)=b(X,Y)$ again forces $b=0$. This is a statement about fixed polynomials. Since $\mathbb Q[X]$ and $\mathbb Q[X,Y]$ carry no period datum, it is not a statement about $B_{\mathrm{st}}$, and it does not show that any genuine potentially crystalline representation fails to be semistable over $K$.

**Model B: a nonnormal layer, used only as a counter-control.** Let $E=\mathbb Q(\alpha,\omega)$ with $\alpha^3=2$ and $\omega$ a primitive cube root of unity, $G=\operatorname{Gal}(E/\mathbb Q)\cong S_3$ and $H=\operatorname{Gal}(E/\mathbb Q(\alpha))\cong C_2$, generated by complex conjugation. The layer $\mathbb Q(\alpha)/\mathbb Q$ is the nonnormal tower already used in [§6.4.25.3](#crystalline-period-matrix-and-frobenius). $H$ has index $3$ and is not normal, since conjugating it by an element of order $3$ moves the fixed cube root. With $B=E$ and the standard two-dimensional representation $V$ of $S_3$ over $\mathbb Q$, the $G$-fixed tensors form a $\mathbb Q$-space of dimension $2$ by finite Galois descent, while the $H$-fixed tensors form an $E^{H}=\mathbb Q(\alpha)$-space of dimension $2$, hence a $\mathbb Q$-space of dimension $6$. Here $E^{H}=\mathbb Q(\alpha)$ is not the toy unramified field $\mathbb Q(\omega)\cap\mathbb Q(\alpha)=\mathbb Q$, so the fixed-element axiom `invB` fails for $H$, and the count $6$ has no normalisation to compare with. This model satisfies neither the normality hypothesis nor the datum axioms. It shows what a failure of `invB` looks like; it is not evidence about what happens to the theorem when a hypothesis is deleted, and the theorem below is not asserted for it.

#### Definitions

Fix a prime $\ell$. Write $F=\mathbb Q_\ell$, $\Omega$ for the archive's algebraic closure `Om`, $G_F=\operatorname{Gal}(\Omega/F)$, and $U\subset\Omega$ for the field generated over $F$ by the roots of unity of order prime to $\ell$. A finite extension is an intermediate field $K$ of $\Omega/F$ that is finite-dimensional over $F$ (`FinExt`). For such $K$ put $G_K$ for its fixing subgroup in $G_F$ and $K_0=K\cap U$. For $K\le K'$ the fixing subgroups satisfy $G_{K'}\le G_K$ (`GK_le`). Write $H=G_{K'}$ regarded as a subgroup of $G_K$; the archive forms it as the preimage of $G_{K'}$ under the inclusion of $G_K$ into $G_F$ (`GKin`, a `subgroupOf`). The elements of $H$ and of $G_{K'}$ are the same automorphisms of $\Omega$ carried with different membership proofs, and `GKinEquiv` is the group isomorphism $e:H\to G_{K'}$ that forgets the outer membership. Both directions of $e$ are identities on the underlying automorphism.

A local prime datum $P$ (`LocPrime`) carries one period datum $\mathrm{PD}_K$ for every finite extension $K$, with group $G_K$, fields $F,K_0,K$, crystalline ring $B=P.R.B$ and de Rham ring $B_{\mathrm{dR}}$. Its uniformity fields say that the group action on $B$ and on $B_{\mathrm{dR}}$, the Frobenius $\varphi$, the embedding $\iota$, the period $t$, the character $\chi$, the prime $p=\ell$ and the filtration do not depend on $K$: for instance $\mathrm{PD}_K.\mathrm{actB}(g)=\mathrm{actQ}(g)$ for $g\in G_K$, where `actQ` is one action of $G_F$ on $B$. The field `actQ_Kur` says that this action restricted to the image of $U$ in $B$ is the Galois action on $U$. The field `invB` of each $\mathrm{PD}_K$ says that an element of $B$ fixed by $G_K$ is the image of an element of $K_0$.

For a period datum $\mathrm{PD}$ on a group $G$ and an $L$-linear representation $\rho$ of $G$ on $V$, the diagonal action on $V\otimes_F B$ is $a_g=\rho(g)\otimes\mathrm{actB}(g)$ and
$$D_{\mathrm{cris}}(\mathrm{PD},\rho)=\bigcap_{g\in G}\ker(a_g-1)\subseteq V\otimes_F B,\qquad \mathrm{IsCrys}(\mathrm{PD},\rho)\iff \dim_L D_{\mathrm{cris}}(\mathrm{PD},\rho)=[K_0:F]\dim_L V .$$
Here $K_0$ is the unramified field of the datum. These are `Dcris` and `IsCrys` of §6.4.24.

A potentially crystalline datum (`PotCrysData`) on $G$ with fields $F,K_0,K,K'_0,K'$ consists of a subgroup $H\le G$ that is normal and of finite index, a period datum $\mathrm{PD}$ on $G$ with fields $K_0,K$, a period datum $\mathrm{PD}'$ on $H$ with fields $K'_0,K'$ on the same rings $B,B_{\mathrm{dR}}$, equalities saying that $\mathrm{PD}'$ acts on $B$ and $B_{\mathrm{dR}}$ through the inclusion $H\le G$ and has the same $\varphi,\iota,\mathrm{Fil},p,t,\chi$, and a stability clause: every $g\in G$ maps the image of $K'_0$ in $B$ into itself. For a representation $\rho$ of $G$, the archive sets
$$\rho|_H=\rho\circ(H\hookrightarrow G),\qquad D_{\mathrm{pcris}}(\rho)=D_{\mathrm{cris}}(\mathrm{PD}',\rho|_H),\qquad \mathrm{IsPotCrys}(\rho)\iff\mathrm{IsCrys}(\mathrm{PD}',\rho|_H).$$
So the potentially crystalline predicate is crystallinity of the restriction with respect to the second datum, and its normalisation is $[K'_0:F]\dim_L V$.

**The restriction datum.** Given $K\le K'$ and the three hypotheses
$$\text{(N) } H\triangleleft G_K,\qquad \text{(F) } [G_K:H]<\infty,\qquad \text{(S) } \forall g\in G_K,\ \forall c\in K'_0,\ \exists c'\in K'_0:\ \mathrm{PD}_K.\mathrm{actB}(g)(\iota(c))=\iota(c'),$$
the archive builds the datum $\mathrm{pc}(P,h,\mathrm N,\mathrm F,\mathrm S)$ with $\mathrm{PD}=\mathrm{PD}_K$ and $\mathrm{PD}'=e^*\mathrm{PD}_{K'}$, the pullback of $\mathrm{PD}_{K'}$ along $e:H\to G_{K'}$ (`pullPD`). The pullback keeps every ring, map and filtration and composes the two group actions and $\chi$ with $e$; its fixed-element axioms hold because $e$ is surjective. All compatibility fields of the datum are then discharged from the uniformity fields of $P$: for $x\in H$, $\mathrm{PD}'.\mathrm{actB}(x)=\mathrm{PD}_{K'}.\mathrm{actB}(e(x))=\mathrm{actQ}(x)=\mathrm{PD}_K.\mathrm{actB}(x)$, and similarly for the de Rham action and $\chi$; the equalities for $\varphi,\iota,p,t$ and the filtration are the uniformity fields read twice. The stability clause is (S) itself.

#### Lemma (termwise agreement of the kernel families)

For $x\in H$ the operator $a'_x$ of $\mathrm{PD}'$ on $\rho|_H$ equals the operator $a_{e(x)}$ of $\mathrm{PD}_{K'}$ on $\rho\circ\mathrm{incl}$, where $\mathrm{incl}:G_{K'}\to G_K$ is the inclusion from `GK_le`.

**Proof.** The first factor of $a'_x$ is $\rho|_H(x)=\rho(x)$, where $x$ is read in $G_K$ through the subgroup inclusion. The first factor of $a_{e(x)}$ is $\rho(\mathrm{incl}(e(x)))$. The element $\mathrm{incl}(e(x))$ is the automorphism underlying $x$ with the membership proof $G_{K'}\le G_K$ attached, and $x$ itself is the same automorphism with its own membership proof. Proofs of membership are irrelevant to the group element, so the two arguments of $\rho$ coincide. The second factor of $a'_x$ is $\mathrm{PD}'.\mathrm{actB}(x)=\mathrm{PD}_{K'}.\mathrm{actB}(e(x))$ by the definition of the pullback. Both factors agree, so the operators agree. In the archive this equality is definitional and is supplied by `rfl`.

#### Lemma (reindexing an intersection along a bijection)

Let $e:I\to J$ be a surjection and $f$ a family of submodules indexed by $J$. Then $\bigcap_{i\in I}f(e(i))=\bigcap_{j\in J}f(j)$.

**Proof.** An element of the right side lies in every $f(j)$, in particular in every $f(e(i))$. Conversely, given $j$, surjectivity provides $i$ with $e(i)=j$, so an element of the left side lies in $f(j)$. Mathlib states this as `Function.Surjective.iInf_congr`, the order dual of `Function.Surjective.iSup_congr`, with the hypothesis that the two families agree termwise along $e$. [Lean, read]

#### Theorem (`PcRes.main`) [Lean, read]

Let $\ell$ be prime, $P$ a local prime datum, $K\le K'$ finite extensions, and suppose (N), (F), (S) hold. Let $L$ be a finite extension and $\rho$ an $L$-linear representation of $G_K$ on a $\mathbb Q_\ell$-vector space $V$ compatible with the scalar tower. Write $\mathrm{pc}=\mathrm{pc}(P,h,\mathrm N,\mathrm F,\mathrm S)$. Then

1. $D_{\mathrm{pcris}}^{\mathrm{pc}}(\rho)=D_{\mathrm{cris}}(\mathrm{PD}_{K'},\rho\circ\mathrm{incl})$ as $L$-submodules of $V\otimes_F B$;
2. $\mathrm{IsPotCrys}^{\mathrm{pc}}(\rho)\iff\mathrm{IsCrys}(\mathrm{PD}_{K'},\rho\circ\mathrm{incl})$.

**Proof of (1).** Unfold $D_{\mathrm{pcris}}^{\mathrm{pc}}(\rho)=\bigcap_{x\in H}\ker(a'_x-1)$ and $D_{\mathrm{cris}}(\mathrm{PD}_{K'},\rho\circ\mathrm{incl})=\bigcap_{g\in G_{K'}}\ker(a_g-1)$. By the first lemma, $\ker(a'_x-1)=\ker(a_{e(x)}-1)$ for every $x\in H$. By the second lemma applied to the surjection $e$ and the family $g\mapsto\ker(a_g-1)$, the two intersections coincide. Both inclusions are explicit. A tensor fixed by every $x\in H$ is fixed by every $g\in G_{K'}$, because $g=e(x)$ for the element $x$ of $H$ carried by the same automorphism and the operators agree. A tensor fixed by every $g\in G_{K'}$ is fixed by every $x\in H$ because $a'_x=a_{e(x)}$. The comparison map is the identity of $V\otimes_F B$ restricted to the two submodules; it is injective and surjective, so it has zero kernel and full image, and it preserves the $L$-structure, since both submodules carry the $L$-action of the ambient tensor product. In particular the two sides have the same $L$-dimension when either is finite-dimensional.

**Proof of (2).** Unfold $\mathrm{IsPotCrys}^{\mathrm{pc}}(\rho)$ to $\dim_L D_{\mathrm{cris}}(\mathrm{PD}',\rho|_H)=[K'_0:F]\dim_L V$ and the right side to $\dim_L D_{\mathrm{cris}}(\mathrm{PD}_{K'},\rho\circ\mathrm{incl})=[K'_0:F]\dim_L V$. The unramified field of $\mathrm{PD}'$ is the field $K'_0$ of $\mathrm{PD}_{K'}$, since the pullback keeps the fields. Rewriting the left dimension by (1) makes the two propositions identical, and the equivalence is reflexive. In the archive this is `rw [key']` followed by closure of the resulting `A ↔ A`.

**Descent normalisation.** Both sides of (2) use $[K'_0:F]$, and the theorem does not replace it by anything simpler. Classically $[K_0:F]=f(K/F)$, $[K'_0:F]=f(K'/F)$, and residue degrees multiply in towers, so
$$[K'_0:F]=[K_0:F]\,f(K'/K)$$
[Classical]. If $K'/K$ is unramified, then $f(K'/K)=[K':K]$ and $[K'_0:F]=[K_0:F]\,[K':K]$. This equals $[K':F]$, that is $K'_0=K'$, only when $K/F$ is itself unramified. Relative unramifiedness alone does not give $K'_0=K'$: in Example C, $K'/K$ is unramified, yet $K'_0=\mathbb Q_3(i)$ has degree $2$ over $F$ while $K'$ has degree $4$. If $K'/K$ is totally ramified, then $f(K'/K)=1$, so $[K'_0:F]=[K_0:F]$. Since $K_0=K\cap U\subseteq K'\cap U=K'_0$, the two fields coincide. Illustrations A and A′ imitate these two cases only at the level of toy fixed rings.

In no case does the theorem assert anything about $\dim_L D_{\mathrm{cris}}(\mathrm{PD}_K,\rho)$. The only relation between the two fields that follows from the definitions is the inclusion $D_{\mathrm{cris}}(\mathrm{PD}_K,\rho)\subseteq D_{\mathrm{pcris}}^{\mathrm{pc}}(\rho)$: a tensor fixed by all of $G_K$ is fixed by $H$, and $a_g$ for $\mathrm{PD}_K$ equals $a'_g$ for $g\in H$ by the compatibility field. Consequently $\dim_L D_{\mathrm{cris}}(\mathrm{PD}_K,\rho)\le\dim_L D_{\mathrm{cris}}(\mathrm{PD}_{K'},\rho\circ\mathrm{incl})$. [Expository] The upward direction, crystallinity over $K$ implying crystallinity over $K'$, needs a further comparison input and is the archive's `isCrys_up` under its hypothesis `CrystallineRestrictionToExtension`; it is a named [Lean] interface here and is read in [§6.4.28](#crystalline-up-and-unramified-action).

#### Where the hypotheses enter

The proof body of `PcRes.main` uses only the surjectivity of $e$ and the two definitional unfoldings. The hypotheses (N), (F), (S) enter through the construction of $\mathrm{pc}$: a `PotCrysData` cannot be formed without a normal finite-index subgroup and the stability clause, because these are fields of the structure. The compatibility fields of $\mathrm{pc}$ use the uniformity axioms of $P$, which do carry content: without them the action of $H$ through $\mathrm{PD}_{K'}$ could differ from its action through $\mathrm{PD}_K$, and the inclusion $D_{\mathrm{cris}}(\mathrm{PD}_K,\rho)\subseteq D_{\mathrm{pcris}}(\rho)$ above would fail. The downstream uses of (N) and (S) are the inertia subgroup, eigenspaces and Frobenius notions `Iner`, `Eig`, `InertiaThrough` and `IsFrob` defined on a `PotCrysData`, which are consumed in `LiftFMonoLoc` together with `PcRes.main`. Those definitions are read at R2 only; their proofs are outside this section.

**Supply of the three hypotheses.** In the archive's actual calls, $K'$ is taken to be a normal closure over $F$ of a finite compositum, so `Normal F K'` is available. Then (N) follows from `GKin_normal`: Galois over $F$ gives normality of $G_{K'}$ in $G_F$ by Mathlib's `InfiniteGalois.normal_iff_isGalois`, and the preimage of a normal subgroup is normal (`Subgroup.normal_subgroupOf`). (F) follows from `GKin_finiteIndex`: the fixing subgroup of a finite extension is open in the Krull topology (`IntermediateField.fixingSubgroup_isOpen`), an open subgroup of a compact group has finite quotient (`Subgroup.quotient_finite_of_isOpen`), hence finite index, and finite index passes to the preimage (`instFiniteIndex_subgroupOf`). (S) follows from `maxUnramifiedSubfield_stable_of_normal`: for $c\in K'_0$ and $g\in G_K$, the automorphism $g$ maps $K'$ into itself by normality (`mem_of_normal`, from `normal_iff_forall_map_le'`) and maps $U$ into itself because it permutes roots of unity of each order (`Kur_stable`, from `adjoin_map` and `adjoin_le_iff`); so $c'=g(c)\in K'_0$, and `actQ_Kur` identifies $\mathrm{actB}(g)(\iota(c))$ with $\iota(g(c))$. These three suppliers are read at R3; `actQ_Kur` is a field of the datum and remains a named input here; its producer in the concrete model is read in [§6.4.28](#crystalline-up-and-unramified-action). [Expository] Normality of $K'$ over $F$ is stronger than normality of $K'/K$. In the genuine local setting $K'_0/K_0$ is unramified, hence Galois, so the image of $K'_0$ is stable under $G_K$ for every finite $K'$; the archive does not take this route, and the book does not rely on it.

#### What fails without the hypotheses

* **Deleting normality.** The equality (1) is a statement about two intersections indexed by the same set of automorphisms; its proof uses only the surjectivity of $e$ and would go through without normality. What is lost is the object: `PotCrysData` requires `normal`, so $\mathrm{pc}$ cannot be formed and neither $D_{\mathrm{pcris}}$ nor $\mathrm{IsPotCrys}$ is defined. The archive's supply of (S) also uses normality. The inertia-through-$H$ notions on a `PotCrysData` quantify over conjugates and are the place where normality carries mathematical weight; they are outside this section.
* **Deleting finite index.** With $H$ of infinite index, the restricted representation is a representation of an infinite-index subgroup, the field $K'$ is no longer finite over $F$, and the normalisation $[K'_0:F]$ is not a natural number. In the archive `FinExt` already requires finite dimension, so (F) is automatic from `GKin_finiteIndex` and the clause records it on the datum.
* **Deleting the stability clause.** The equality (1) does not use (S). In the archive (S) is a field of the datum and is used by the inertia definitions. Model B only illustrates the separate failure of the fixed-element axiom `invB` for a nonnormal layer; it is not a proof that removing (S) breaks the theorem.
* **Replacing the conclusion by crystallinity over $K$.** The theorem gives crystallinity of $\rho\circ\mathrm{incl}$ over $K'$ and nothing over $K$. Illustration A′ shows, for fixed tensors in a polynomial ring, how a count can reach its normalisation for $H$ and vanish for $G$. It is not a period datum, so it is not a genuine potentially crystalline representation, and the book draws no conclusion from it about crystallinity or semistability of genuine representations over $K$.
* **Replacing $[K'_0:F]$ by $[K_0:F]$ or by $[K':F]$.** In Illustration A the $H$-fixed space has dimension $4$ while $[K_0:\mathbb Q]\dim V=2$, so the base normalisation is the wrong target for the larger group. In Example C, $[K'_0:F]=2$ while $[K':F]=4$, so the normalisation $[K':F]\dim V$ would ask for twice the correct dimension. Either replacement changes which representations the predicate calls crystalline.

#### The actual consumers

The statement wrapper `potentiallyCrystalline_module_eq_crystalline_restriction` re-exports the theorem by `exact`. The direct call in `pst_of_pc` takes `IsPotCrys` of the bridge representation, applies the forward direction of (2) to obtain `IsCrys` over $K'$, feeds it to `isPst_of_isCrys`, whose upper bound is `rank_DpstUr_le` of §6.4.24 applied to the restricted representation and the same tied datum, and transports `IsPst` back along `isPst_resTo_iff`. The two calls in `LiftFMonoLoc` use (2) in both directions: forward to make each family member crystalline over $K'$, and backward to return crystallinity of a sub-sum over $K'$ as `IsPotCrys` over $K$. The two calls in `MaxUnramifiedSubfieldStableOfNormal.main` use the backward direction after `isCrys_up`. Further wrapper calls appear in the family-field, dual, Selmer-pushout and tame-lattice files listed in the ledger. All consumer bodies are read at their call sites (R2).

| Role | Declaration and A2 locator | Reading |
|---|---|---|
| Production | `GlobalTheory.PcRes.main`, `I/PotentiallyCrystallineModuleEqCrystallineRestric.lean:8–18`; wrapper `GlobalTheory.T.potentiallyCrystalline_module_eq_crystalline_restriction`, `I/PotentiallyCrystallineModuleEqCrystallineRestricStatement.lean:7–8` | R3 [Lean, read] |
| Objects | `GKin`, `GKinEquiv`, `pc`, `GK_le`, `src/Formalism/SharpRestriction/LevelLetterCocycles/DataNLoc.lean:650–693,703`; `pullPD`, same file `:603–640`; `FinExt`, `K0`, `GK`, `LocPrime`, same file `:461–467,527–546` | R3 for `GKinEquiv`, `pc`, `pullPD`; R2 for the data fields |
| Objects | `PotCrysData`, `resH`, `Dpcris`, `IsPotCrys`, `Iner`, `Eig`, `InertiaThrough`, `IsFrob`, `src/Formalism/WeaklyAdmissibleFiltrations/StatementPC.lean:9–32,51–55,57–85`; `PeriodData`, `Dcris`, `IsCrys`, `.../Statement.lean:75–115,131,169` | R2 definitions; R3 for the unfoldings used |
| Supply of (N), (F), (S) | `GKin_normal`, `GKin_finiteIndex`, `maxUnramifiedSubfield_stable_of_normal`, with `Kur_stable`, `mem_of_normal`, `I/MaxUnramifiedSubfieldStableOfNormal.lean:111–144`; normal closure at `:184–189` | R3 [Lean, read]; `LocPrime.actQ_Kur` R1 |
| Mathlib supply | `Subgroup.subgroupOf`, `subgroupOfEquivOfLe` (`Mathlib/Algebra/Group/Subgroup/Map.lean:284–295`); `Subgroup.inclusion` (`.../Subgroup/Defs.lean:581`); `normal_subgroupOf`, `normal_comap` (`.../Subgroup/Basic.lean:966,976–979`); `instFiniteIndex_subgroupOf`, `finiteIndex_of_finite_quotient` (`Mathlib/GroupTheory/Index.lean:720,769–771`); `Function.Surjective.iSup_congr` with `to_dual` (`Mathlib/Order/CompleteLattice/Basic.lean:188–192`); `normal_iff_isGalois` (`Mathlib/FieldTheory/Galois/Infinite.lean:261`); `fixingSubgroup_isOpen` (`Mathlib/FieldTheory/KrullTopology.lean:169`); `quotient_finite_of_isOpen` (`Mathlib/Topology/Algebra/OpenSubgroup.lean:287`); `normal_iff_forall_map_le'` (`Mathlib/FieldTheory/Normal/Closure.lean:277`) | R3 [Lean, read] at the pinned commit |
| Consumers | `pst_of_pc`, `I/PotSemistableOfPotCrystallineDecompositionGroup.lean:83–95` (call at `:93`, forward); `LiftFMonoLoc.lean:88–89` (forward), `:99` (backward); `MaxUnramifiedSubfieldStableOfNormal.lean:192,194` (backward); wrapper and direct calls at `TensorLocalFieldIsCrystallineOverFamilyField.lean:36`, `IsDual1Dot.lean:77`, `IsTopRingLL.lean:41`, `PushoutsMemSpanLocalSelmerPushouts.lean:211`, `ExistsTameFieldGoodLatticePotentiallyCrystalline.lean:404`, `PotentialFamilySummandRestriction.lean:34`, `TateDualTwistedSumSummandIsDeRham.lean:39` | R2 call sites |

Paths with prefix `I/` are under `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/` in archive A2.

#### Remarks

**Classical precedent.** Fontaine defines potentially $B$-admissible representations relative to an open subgroup and shows that the notion depends only on the restriction to that subgroup (Exposé III, §1.8.3–1.8.6, pp. 134–135). For the crystalline case he sets $D_{\mathrm{cris},L}(V)=(B_{\mathrm{cris}}\otimes_{\mathbb Q_p}V)^{G_L}$ for finite $L/K$ and calls $V$ potentially crystalline when $\dim_{L_0}D_{\mathrm{cris},L}(V)=\dim_{\mathbb Q_p}V$ for some such $L$ (§5.6.8 iii), pp. 169–170). The archive's $\mathrm{IsPotCrys}$ is this definition for a fixed $L=K'$, with the dimension taken over the coefficient field $L$ of the representation and the factor $[K'_0:\mathbb Q_\ell]$ made explicit. Brinon–Conrad describe the same insensitivity to finite extensions when stating Fontaine's potential semistability conjecture, proved by Berger and André–Kedlaya–Mebkhout (Brinon–Conrad Thm 9.3.5, p. 148); this is background, not a proof of the identity here. The facts used in the descent normalisation are classical: $K_0$ is the maximal unramified subfield and $[K:K_0]=e$ (Brinon–Conrad §4.2, p. 50), and the largest unramified extension inside a given algebraic extension corresponds to its residue extension and, for finite residue field, is generated by the roots of unity of order prime to the residue characteristic (Milne, *Algebraic Number Theory*, Proposition 7.50 and Corollary 7.51, pp. 127–128). The theorem of this section is the bookkeeping identity behind these definitions and does not touch the deep comparison results.

**On what is proved.** The statement is an identity of definitions plus a reindexing. Its value is that it fixes, once and for all, which period datum and which field normalisation the archive attaches to the words "potentially crystalline", so that the chain of §6.4.23 can pass from a potentially crystalline hypothesis to the rank consumer of §6.4.24 without changing objects. The deep period-ring inputs are not expanded here: `FontaineBcris`, the full local model, the filtration suppliers and `LocPrime.actQ_Kur` retain their named boundaries (`isCrys_up` and the concrete producer of `actQ_Kur` are read in [§6.4.28](#crystalline-up-and-unramified-action)), and reading this module is not a review of $p$-adic Hodge theory.

**Corrections after independent review.** An independent second-level review confirmed the comparison of (1) and (2), the eight compatibility fields of $\mathrm{pc}$ and the consumer directions, and found two errors in the first version of this section, both corrected above. The descent paragraph had said that $K'/K$ unramified gives $K'_0=K'$; Example C is the counterexample, and the normalisation is $[K'_0:F]=[K_0:F]\,[K':K]$ in that case. The polynomial models had been described as realising the period-datum axioms and Model A′ as not semistable over the base; they are now fixed-space illustrations only, for the reason given before Illustration A. Neither correction affects the statement or the proof of the theorem. A same-source review then corrected the attribution in the classical precedent: Brinon–Conrad state Theorem 9.3.5 as Fontaine's potential semistability conjecture, proved by Berger and by André–Kedlaya–Mebkhout, not as a theorem of Fontaine.

**Reading boundary.** [Lean, read] marks local proof-body reading of `PcRes.main`, the construction `pc`, the pullback `pullPD`, the three hypothesis suppliers and the pinned Mathlib lemmas named above, in archive A2 with joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Consumers are R2. These reading levels concern the book's reading of the source; they are not kernel certification. Lean kernel replay and compiled `Main` reachability remain pending. Hida's ordinary identification remains [Open]. [Source and declaration map](../sources/SOURCES.md#potentially-crystalline-restriction-source)

<a id="crystalline-up-and-unramified-action"></a>

### 6.4.28 Crystallinity up a finite extension and the unramified Galois action

#### Motivation

[§6.4.27](#potentially-crystalline-restriction) left two named inputs on its boundary. The first is `isCrys_up`. The consumer `MaxUnramifiedSubfieldStableOfNormal.main` starts from representations that are crystalline over various finite extensions $K_1$. It must make all of them crystalline over one normal closure $K_2\supseteq K_1$ before the backward direction of `PcRes.main` can turn them into potentially crystalline representations of one packaged datum. The archive does this with `isCrys_up` under the hypothesis `CrystallineRestrictionToExtension`. The second input is the field `actQ_Kur` of a local prime datum. The stability clause (S) of §6.4.27 needs to know how $G_K$ moves the copy of $K'_0$ inside the period ring, and `actQ_Kur` is the only axiom that says so. This section reads both down to the point where the archive itself stops. The upward direction is proved from the regularity of the period ring. The unramified action is proved in a concrete model from the uniqueness of the algebraic lifting into $B_{\mathrm{dR}}^+$.

A word on names. `Kur` abbreviates the maximal unramified extension $U=\mathbb Q_\ell^{\mathrm{ur}}$ of `DataNLoc.lean:458–459`, the field generated by the roots of unity of order prime to $\ell$. It has nothing to do with Kummer theory.

Upward crystallinity is not a formal consequence of the definitions. The normalisation $[K_0:F]\dim_L V$ of §6.4.27 changes with the field, so passing from $K_1$ to $K_2$ asks the crystalline module to grow by exactly the factor $[K_{2,0}:K_{1,0}]$. Vectors fixed by $G_{K_1}$ are fixed by the smaller group $G_{K_2}$, so the module can only grow. The content of the theorem is that it grows by the full factor, and this is where the period ring enters.

#### Examples

Throughout the examples $F=\mathbb Q_3$, and $\Omega$, $U$ and $K_0=K\cap U$ are as in §6.4.27. The four fields used are listed below; every entry is checked by hand after the table.

| Field $M$ | $e(M/F)$ | $f(M/F)$ | $[M:F]$ | $M_0=M\cap U$ | $[M_0:F]$ |
|---|---|---|---|---|---|
| $F$ | $1$ | $1$ | $1$ | $F$ | $1$ |
| $F(i)$ | $1$ | $2$ | $2$ | $F(i)$ | $2$ |
| $F(\sqrt 3)$ | $2$ | $1$ | $2$ | $F$ | $1$ |
| $F(\sqrt 3,i)$ | $2$ | $2$ | $4$ | $F(i)$ | $2$ |

The polynomial $X^2+1$ has no root modulo $3$ ($0^2+1=1$, $1^2+1=2$, $2^2+1=5\equiv 2$), and its discriminant $-4$ is a $3$-adic unit. So $F(i)/F$ is unramified of degree $2$, and $i$, a root of unity of order $4$ prime to $3$, lies in $U$. The polynomial $X^2-3$ is Eisenstein, so $F(\sqrt3)/F$ is totally ramified of degree $2$. Residue fields of $F(\sqrt3)$ stay $\mathbb F_3$, and $X^2+1$ stays irreducible over them, so $F(\sqrt3,i)/F(\sqrt3)$ is unramified of degree $2$. Multiplicativity of $e$ and $f$ fills the last row. In each row $[M_0:F]=f(M/F)$ [Classical]; for example $F(i)\subseteq F(\sqrt3,i)\cap U$ and both have degree $2$. Write $K=F(\sqrt3)$, $K'=F(\sqrt3,i)$ and $K_1=F(i)$. Then $K\subset K'$ has $e=1$, $f=2$, while $K_1\subset K'$ has $e=2$, $f=1$.

In the examples, $B$ is the ring of any local prime datum, $\iota_U:U\to B$ is its structure map, and $\mathrm{PD}_M$ is the period datum of $M$. Two facts are used. The first is the axiom `invB` of $\mathrm{PD}_M$: an element of $B$ fixed by $G_M$ is $\iota_U(c)$ for some $c\in M_0$. The second is `actQ_Kur`: $g(\iota_U(c))=\iota_U(g(c))$ for $g\in G_F$ and $c\in U$. Coefficients are $L=F$ and $V$ is one-dimensional, $V=Fv$.

**Example 1: an unramified character doubles its crystalline module.** Let $\eta:G_K\to\{\pm1\}$ be the character with kernel $G_{K'}$. For $g\in G_K$, the automorphism $g$ sends $i$ to $i$ when $g$ fixes $K'$ and to $-i$ otherwise, so $g(i)=\eta(g)i$. By `actQ_Kur`, $g(\iota_U(i))=\iota_U(\eta(g)i)=\eta(g)\iota_U(i)$. Hence the diagonal action fixes $v\otimes\iota_U(i)$:
$$\eta(g)v\otimes\eta(g)\iota_U(i)=\eta(g)^2\,v\otimes\iota_U(i)=v\otimes\iota_U(i).$$
Conversely, let $v\otimes b$ be fixed, so $g(b)=\eta(g)b$ for all $g\in G_K$. The element $u=\iota_U(i)$ is a unit, because $u^4=1$. Then $g(bu^{-1})=\eta(g)b\cdot\eta(g)u^{-1}=bu^{-1}$, so by `invB` for $\mathrm{PD}_K$ we get $bu^{-1}\in\iota_U(K_0)=\iota_U(F)$. Thus
$$D_{\mathrm{cris}}(\mathrm{PD}_K,\eta)=F\cdot(v\otimes\iota_U(i)),\qquad\dim_F=1=[K_0:F]\cdot 1,$$
and $\eta$ is crystalline over $K$. Over $K'$ the restriction of $\eta$ is trivial, so the fixed tensors are $v\otimes B^{G_{K'}}=v\otimes\iota_U(F(i))$, by `invB` for $\mathrm{PD}_{K'}$ and the inclusion $\iota_U(K'_0)\subseteq B^{G_{K'}}$. This space has $F$-dimension $2=[K'_0:F]\cdot1$. The map $K'_0\otimes_{K_0}D_{\mathrm{cris},K}\to D_{\mathrm{cris},K'}$, $x\otimes d\mapsto\iota_U(x)d$, sends the $F$-basis $1\otimes(v\otimes\iota_U(i))$, $i\otimes(v\otimes\iota_U(i))$ to $v\otimes\iota_U(i)$ and $v\otimes\iota_U(-1)$. These form a basis, so the map is an isomorphism and the module grew by $2=f(K'/K)=[K'_0:K_0]$.

**Example 2: a totally ramified layer does not enlarge the module.** Over $K_1=F(i)$ the trivial character has crystalline module $v\otimes\iota_U(F(i))$ of $F$-dimension $2=[K_{1,0}:F]$, and over $K'$ the same module, again of dimension $2=[K'_0:F]$. The factor is $1=f(K'/K_1)$, although $[K':K_1]=2$.

**Example 3: going up does not reverse.** Let $\eta_1:G_{K_1}\to\{\pm1\}$ have kernel $G_{K'}$. It is a ramified character, since $K'/K_1$ is totally ramified. If $g(b)=\eta_1(g)b$ for all $g\in G_{K_1}$, then $b$ is fixed by $G_{K'}$, so $b\in\iota_U(K'_0)=\iota_U(F(i))$ by `invB`. That subring is fixed by all of $G_{K_1}$, because the action is $K_{1,0}$-linear and $K_{1,0}=F(i)$. Choosing $g$ with $\eta_1(g)=-1$ gives $b=-b$, so $b=0$. Hence $D_{\mathrm{cris}}(\mathrm{PD}_{K_1},\eta_1)=0<2$ and $\eta_1$ is not crystalline over $K_1$. Its restriction to $G_{K'}$ is trivial and is crystalline over $K'$. This is a genuine potentially crystalline character that is not crystalline. The argument uses only the axiom `invB`, which the concrete model satisfies by $B_{\mathrm{cris}}^{G_M}=M_0$ [Classical].

#### Definitions

Keep the notation of §6.4.27. For a period datum $\mathrm{PD}$ with unramified field $K_0$, let $D^{K_0}(\mathrm{PD},\rho)\subseteq B\otimes_F V$ be the same fixed tensors as $D_{\mathrm{cris}}$, with the factors swapped and regarded as a $K_0$-space through $B$ (`DcrisK₀`). Counting $F$-dimensions in $D^{K_0}\cong D_{\mathrm{cris}}$ and in $V$ gives
$$[K_0:F]\dim_{K_0}D^{K_0}=[L:F]\dim_L D_{\mathrm{cris}},\qquad \dim_F V=[L:F]\dim_L V .$$
So $\mathrm{IsCrys}(\mathrm{PD},\rho)$ is equivalent to $\dim_{K_0}D^{K_0}(\mathrm{PD},\rho)=\dim_F V$. This is `isCrys_iff_finrank` (`I/FontaineFormalismOfRegular.lean:90–104`).

A period datum satisfies the **fixed-ratio clause** (`FracInv`, same file `:39–40`) when, for $b\ne 0$ and $b'$ in $B$, the equations $b\cdot g(b')=g(b)\cdot b'$ for all $g$ imply $b'=cb$ for some $c\in K_0$. In words, every $G$-invariant fraction $b'/b$ lies in $K_0$. This is the archive's form of $\mathrm{Frac}(B)^{G}=K_0$.

**The hypothesis `CrystallineRestrictionToExtension LT`** (`Formalism/SharpRestriction/LevelLetterCocycles/ElementDenominator.lean:78–86`) says the following. For every prime $\ell$, all finite extensions $K'\le K$ (the primed field is the *smaller* one here, the reverse of §6.4.27), every inclusion $G_K\le G_{K'}$, every coefficient field $L$, and every lattice representation $T$ of $G_{K'}$ with coefficients in $L$: if $T$ is crystalline over $K'$, then

1. its restriction to $G_K$ is crystalline over $K$, and
2. for every embedding $\tau:K\to L$ and every $a\in\mathbb Z$, the Hodge–Tate multiplicity of the restriction at $(\tau,a)$ equals that of $T$ at $(\tau|_{K'},a)$.

No normality or Galois hypothesis on $K/K'$ appears. The data record `D7` carries this hypothesis as its clause `adm12` (same file `:155`).

**The theorem `isCrys_up`** (`I/MaxUnramifiedSubfieldStableOfNormal.lean:95–101`) is stated for a local bridge $B_w$. Such a bridge identifies the decomposition group of a global place with $G_{K_w}$ for a finite $K_w$ and carries a continuous representation $r$ of that group in $\mathrm{GL}_m(O)$ to an $L$-linear representation of $G_{K_w}$ on $L^m$. Given $K_w\le K_1\le K_2$ and crystallinity over $K_1$ of the restriction to $G_{K_1}$, it concludes crystallinity over $K_2$ of the restriction to $G_{K_2}$. The lattice is the standard $O_L^m$, packaged by `bridgeLat` (`:64–93`).

**The axiom `actQ_Kur`** (`DataNLoc.lean:545–546`) of a local prime datum $P$ says:
$$\forall g\in G_F,\ \forall c,c'\in U:\quad g(c)=c'\ \Longrightarrow\ \mathrm{actQ}(g)\bigl(\iota_U(c)\bigr)=\iota_U(c').$$
The quantifier runs over the whole of $G_F$, not over a single $G_K$. Since every $g$ maps $U$ into itself (`Kur_stable`, §6.4.27), the axiom says exactly $\mathrm{actQ}(g)\circ\iota_U=\iota_U\circ g|_U$: the structure map $U\to B$ is $G_F$-equivariant. It says nothing about elements of $B$ outside $\iota_U(U)$. For an arbitrary datum it is an axiom, so its content is that a model exists. The archive proves this for the concrete model.

#### Lemma 1 (fixed vectors stay independent over the period ring)

Let $\mathrm{PD}$ be a period datum on $G$ with unramified field $K_0$, suppose $B$ is a domain and `FracInv` holds. If $d_1,\dots,d_n\in D^{K_0}(\mathrm{PD},\rho)$ are linearly independent over $K_0$, then they are linearly independent over $B$ in $B\otimes_F V$. Consequently $\dim_{K_0}D^{K_0}(\mathrm{PD},\rho)\le\dim_F V$.

**Proof.** Suppose not. Among the nontrivial relations $\sum_j b_jd_j=0$ with $b_j\in B$, choose one whose set $S$ of nonzero coefficients is minimal, and fix $j_0\in S$. Let $g\in G$ act on $B\otimes_FV$ by $b\otimes v\mapsto g(b)\otimes\rho(g)v$. This action is additive and satisfies $g(bw)=g(b)\,g(w)$. Every $d_j$ is fixed, so $\sum_jg(b_j)d_j=0$. Multiply this by $b_{j_0}$, subtract $g(b_{j_0})$ times the original relation, and get
$$\sum_{j\in S}\bigl(b_{j_0}g(b_j)-g(b_{j_0})b_j\bigr)d_j=0 .$$
The coefficient at $j_0$ is zero, so this relation has smaller support. By minimality all its coefficients vanish: $b_{j_0}g(b_j)=g(b_{j_0})b_j$ for all $g$ and $j$. Since $b_{j_0}\ne0$, `FracInv` gives $b_j=c_jb_{j_0}$ with $c_j\in K_0$ and $c_{j_0}=1$. Then $b_{j_0}\sum_jc_jd_j=0$. Because $V$ is free over $F$, $B\otimes_FV$ is a free $B$-module, and a free module over a domain has no torsion, so $\sum_jc_jd_j=0$. This contradicts $K_0$-independence, since $c_{j_0}=1$. For the bound, a $B$-independent family in the free module $B\otimes_FV$ of rank $\dim_FV$ has at most $\dim_FV$ members. [Lean, read] In the archive this is `indepB` and `finite_le₀` (`:108–125`). The minimal-support argument is delegated to `linearIndepOn_of_invariant` (`FontaineFormalismOfRegular.lean:15–28`), a wrapper that forwards to `LinearIndependentFixed.linearIndepOn_of_fixed` (`LinearIndepOnOfFixed.lean:5`), whose statement is read and whose body is the argument above. Brinon–Conrad prove the same bound for $(F,G)$-regular rings (Theorem 5.2.1(1), p. 68).

#### Lemma 2 (a unique lifting is equivariant)

Let $o:\Omega\to B_{\mathrm{dR}}^+$ be a ring map with $\theta\circ o=\mathrm{id}$, and suppose it is the only such map. If $G_F$ acts on $B_{\mathrm{dR}}^+$ compatibly with $\theta$, that is $\theta\circ\sigma(g)=g\circ\theta$, then $\sigma(g)\circ o=o\circ g$ for every $g$.

**Proof.** The map $o'=\sigma(g)\circ o\circ g^{-1}$ is a ring map, and $\theta\circ o'=g\circ\theta\circ o\circ g^{-1}=\mathrm{id}$. By uniqueness $o'=o$, which is the claim after composing with $g$ on the right. [Classical] Uniqueness itself comes from Hensel's lemma: each $x\in\Omega$ is a simple root of its minimal polynomial over $F$, and $B_{\mathrm{dR}}^+$ is a complete discrete valuation ring whose residue field contains $\Omega$ (Brinon–Conrad, Lemma 4.4.10, p. 62). In the archive this is `bdRPlus_simple_roots_section_unique_equivariant`, whose third clause is the equivariance. It is a named [Lean] interface here.

#### Theorem A (crystallinity goes up) [Lean, read]

Let $P$ be a local prime datum with a tied structure $T$ (`LocTied`), let $K\le K'$ be finite extensions, and let $\rho$ be a finite-dimensional $L$-linear representation of $G_K$. If $\rho$ is crystalline over $K$, then $\rho\circ\mathrm{incl}$ is crystalline over $K'$. More precisely, a $K_0$-basis of $D^{K_0}(\mathrm{PD}_K,\rho)$ is a $K'_0$-basis of $D^{K_0}(\mathrm{PD}_{K'},\rho\circ\mathrm{incl})$. This is `isCrys_restrict` (`I/RestrictCrystallineDeRhamFiniteExt.lean:49–65`).

**Proof.** First, $B$ is a domain. The tied structure identifies $B_{\mathrm{dR}}$ with a field, and $\iota:B\to B_{\mathrm{dR}}$ is injective (`isDomain_of_tied`, `I/FontaineFormalismOfRegular.lean:673–676`). Second, `FracInv` holds for $\mathrm{PD}_K$ and for $\mathrm{PD}_{K'}$ by `fracInv_of_tied` (`I/RestrictCrystallineDeRhamFiniteExt.lean:18–24`). That lemma rewrites the actions through the uniformity field `PD_actB` and calls `ratio_invariant_in_K0`, a named interface for $\mathrm{Frac}(B_{\mathrm{cris}})^{G_K}=K_0$ (Brinon–Conrad, Proposition 9.1.6 and the line before it, p. 131).

Next, $D^{K_0}(\mathrm{PD}_K,\rho)\subseteq D^{K_0}(\mathrm{PD}_{K'},\rho\circ\mathrm{incl})$. An element $g\in G_{K'}$ acts in $\mathrm{PD}_{K'}$ by $\rho(\mathrm{incl}\,g)\otimes\mathrm{actQ}(g)$ and in $\mathrm{PD}_K$, read through $\mathrm{incl}$, by the same operator. Both ring actions are $\mathrm{actQ}(g)$ by `PD_actB`. So a tensor fixed by all of $G_K$ is fixed by $G_{K'}$ (`dcris_le`, `:29–36`).

Let $n=\dim_FV$. Crystallinity over $K$ means $\dim_{K_0}D^{K_0}(\mathrm{PD}_K,\rho)=n$, so choose a $K_0$-basis $e_1,\dots,e_n$. By Lemma 1 for $\mathrm{PD}_K$, the $e_j$ are independent over $B$. The structure map $K'_0\to B$ is an injective ring map from a field, so independence over $B$ restricts to independence over $K'_0$. The $e_j$ lie in $D^{K_0}(\mathrm{PD}_{K'},\rho\circ\mathrm{incl})$, which therefore has $K'_0$-dimension at least $n$. Lemma 1 for $\mathrm{PD}_{K'}$ gives at most $n$. So the dimension is $n$, the $e_j$ form a basis, and by the equivalence of the Definitions $\rho\circ\mathrm{incl}$ is crystalline over $K'$. In the archive the lower bound is `hd.fintype_card_le_finrank`, the upper bound is `finite_le₀`, and `le_antisymm` closes the goal.

In Example 1, $e_1=\iota_U(i)\otimes v$, and the conclusion is the isomorphism computed there.

#### Theorem B (the archive's supply of the hypothesis) [Lean, read]

For every data record $D$, the clause `adm12 D`, namely `CrystallineRestrictionToExtension D.loc`, holds. This is `GlobalTheory.Per.ResFinite.adm12_elementDenominator` (`I/CrystallineRestrictFiniteExtensionJumps.lean:13–20`).

**Proof.** Introduce $\ell$, the larger field $K$, the smaller field $K'$, the inclusion, $L$, $T$ and the crystallinity of $T$. The record supplies the tied structure `D.locT ℓ`. Clause 1 is the first component of `restrict_crys_deRham` (`I/RestrictCrystallineDeRhamFiniteExt.lean:79–84`), which is Theorem A with its two fields renamed: Theorem A's $K$ is the definition's smaller field $K'$. Clause 2 first gets the de Rham property of $T$ from `isDR_of_isCrys` and then applies `hodgeJumpMultiplicity_restrict_finite_ext`. Both are named [Lean] interfaces here and are not read.

#### Theorem C (`isCrys_up`) [Lean, read]

Under `CrystallineRestrictionToExtension LT`, for a bridge $B_w$, a continuous $r$ and $K_w\le K_1\le K_2$, crystallinity over $K_1$ of $r$ restricted to $G_{K_1}$ implies crystallinity over $K_2$ of $r$ restricted to $G_{K_2}$.

**Proof.** Apply the hypothesis with smaller field $K_1$, larger field $K_2$, the inclusion $G_{K_2}\le G_{K_1}$ from `GK_le`, coefficient field $L$ of the bridge, and the lattice $T=$ `bridgeLat` over $G_{K_1}$; keep clause 1. The representation of the restriction `resLoc` is $T.\rho\circ\mathrm{incl}$ (`LiftingTheory.lean:444–446`), that is $r$ restricted first to $G_{K_1}$ and then to $G_{K_2}$. Both inclusions are identities on the underlying automorphism and differ only in membership proofs. So this representation is definitionally $r$ restricted to $G_{K_2}$ along $K_w\le K_2$, and the term typechecks without rewriting. Clause 2 is not used.

#### Theorem D (the unramified action in the concrete model) [Lean, read]

The local prime datum `PrimeEx.prime C`, built from a crystalline core $C$, satisfies `actQ_Kur` (`src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocalPrimeAinf.lean:210–212`). Together with a tied structure it witnesses `exists_locPrime_tied` (same file `:281–285`).

**Proof.** In this model the ring is carried to $B_{\mathrm{cris}}$ by a ring isomorphism $e_B$. The action is $\mathrm{actQ}(g)=e_B^{-1}\circ\sigma_B(g)\circ e_B$ (`:129–138`), and $e_B\circ\iota_U$ is the core's map $u:U\to B_{\mathrm{cris}}$ (`algU`, `:115`). Applying the injective $e_B$, the claim becomes $\sigma_B(g)(u(c))=u(c')$ whenever $g(c)=c'$. This is `sigma_u` (`src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalPeriodRingsDataUnramifiedLaws.lean:82–86`). Its proof is the chain
$$\iota\bigl(\sigma_B(g)(u(c))\bigr)=\sigma_D(g)\bigl(\iota(u(c))\bigr)=\sigma_D(g)\bigl(o(c)\bigr)=o(g(c))=o(c')=\iota(u(c')),$$
followed by injectivity of $\iota:B_{\mathrm{cris}}\to B_{\mathrm{dR}}$ (`iota_injective`, `:47–51`). The first equality is `iota_sigma` (`:59–66`). The second and fifth are the core field `ι_u` (`Definitions/AutomorphicMembership/IsCrisP.lean:70`), which says $\iota\circ u$ is the lifting $o$ restricted to $U$, followed by $B_{\mathrm{dR}}^+\to B_{\mathrm{dR}}$; the chain suppresses this last map from the notation. The third is Lemma 2, applied after moving $\sigma_D(g)$ across $B_{\mathrm{dR}}^+\to B_{\mathrm{dR}}$ by the compatibility of the two actions. The fourth is the hypothesis $g(c)=c'$. [Lean, read] for the chain; `iota_injective`, `iota_sigma` and the section lemma rest on named period-ring interfaces.

#### What fails without the hypotheses

* **Deleting $K_1\le K_2$ in `isCrys_up`.** Let $\psi:G_F\to\{\pm1\}$ have kernel $G_{F(\sqrt3)}$, with $K_w=F$, $K_1=F(\sqrt3)$ and $K_2=F(i)$. Over $K_1$, $\psi$ is trivial, with module $v\otimes\iota_U(F)$ of dimension $1=[K_{1,0}:F]$, so it is crystalline. Over $K_2$, a fixed $v\otimes b$ satisfies $g(b)=\psi(g)b$ for $g\in G_{K_2}$. Such $b$ is fixed by $G_{K'}$, so $b\in\iota_U(F(i))$ by `invB`, and that subring is fixed by $G_{K_2}$. Since $\sqrt3\notin F(i)$, some $g\in G_{K_2}$ has $\psi(g)=-1$, and then $b=0$. So the module over $K_2$ is $0<2$. Without the inclusion, crystallinity over $K_1$ says nothing about $K_2$.
* **Deleting `actQ_Kur` (a consistency check with `invB`, not a counterexample).** Suppose a datum had $G_K$ fix $\iota_U(i)$, with $K=F(\sqrt3)$. This is consistent with the ring and group axioms alone. Then `invB` for $\mathrm{PD}_K$ gives $\iota_U(i)=\iota_U(c)$ for some $c\in K_0=F$. As $\iota_U$ is injective, $i\in\mathbb Q_3$, which is false because $-1$ is not a square modulo $3$. So the axioms of $\mathrm{PD}_K$ already exclude the trivial action on $\iota_U(i)$. `actQ_Kur` fixes the action to be $\iota_U(i)\mapsto\eta(g)\iota_U(i)$. This is what makes the period $\iota_U(i)$ of Example 1 available and what supplies (S) of §6.4.27. This item only checks that `invB` and `actQ_Kur` agree on $\iota_U(i)$; it does not exhibit a datum satisfying `invB` and the other axioms while violating `actQ_Kur`, so unlike the other items it is not a counterexample.
* **Deleting the tied structure.** Theorem A uses that $B$ is a domain and satisfies `FracInv`. Without Lemma 1, a $K_0$-basis of $D^{K_0}(\mathrm{PD}_K,\rho)$ could become dependent over $K'_0$, and the lower bound in the proof is lost. The archive gets both properties only from `LocTied`, which is why `adm12` is supplied through `D.locT`.
* **Replacing the growth factor $f(K_2/K_1)$ by $[K_2:K_1]$.** In Example 2, $[K':K_1]=2$ but the module does not grow. In Example 1 the two numbers agree only because $K'/K$ is unramified. The factor is always $[K_{2,0}:K_{1,0}]=f(K_2/K_1)$ [Classical].
* **Deleting clause 2 of the hypothesis.** `isCrys_up` keeps only clause 1. Clause 2 is consumed elsewhere through `adm12` by the Hodge–Tate jump bounds, which are outside this section.

#### The actual consumers

`isCrys_up` is called twice in `GlobalTheory.PotExt.main` (`I/MaxUnramifiedSubfieldStableOfNormal.lean:148–199`). The proof forms the normal closure $K'$ of the compositum of all the fields $K_j$ (`:181–186`). For each family member, and for the extra representation $R_0$, it lifts crystallinity from $K_j$ to $K'$ with `isCrys_up` (`:193`, `:195`) and feeds the result to the backward direction `.2.2` of `PcRes.main` (`:192`, `:194`). Its caller is `TypeFamilyPotentiallyCrystallineCommonTameExtens.lean:22`. `actQ_Kur` is consumed in §6.4.27 by `maxUnramifiedSubfield_stable_of_normal` (`:142`). It is also consumed at call sites that compare the period-ring action on unramified scalars with the Galois action. All consumer bodies are read at their call sites (R2).

| Role | Declaration and A2 locator | Reading |
|---|---|---|
| Theorem C | `GlobalTheory.PotExt.isCrys_up`, `I/MaxUnramifiedSubfieldStableOfNormal.lean:95–101`; `bridgeLat` `:64–93`; `resLoc`, `src/Formalism/SharpRestriction/LevelLetterCocycles/LiftingTheory.lean:444–446` | R3 [Lean, read] |
| Hypothesis | `ElementDenominator.CrystallineRestrictionToExtension`, `src/Formalism/SharpRestriction/LevelLetterCocycles/ElementDenominator.lean:78–86`; `adm12` `:155` | R2 definition |
| Theorem B | `GlobalTheory.Per.ResFinite.adm12_elementDenominator`, `I/CrystallineRestrictFiniteExtensionJumps.lean:13–20`; statement wrapper `GlobalTheory.T.crystalline_restrict_finite_extension_jumps`, `I/CrystallineRestrictFiniteExtensionJumpsStatement.lean:8–9` | R3 [Lean, read]; clause 2 suppliers R1 |
| Theorem A | `TiedRestrict.isCrys_restrict` `I/RestrictCrystallineDeRhamFiniteExt.lean:49–65`; `dcris_le` `:29–36`; `fracInv_of_tied` `:18–24`; `restrict_crys_deRham` `:79–84` | R3 [Lean, read] |
| Lemma 1 and counts | `FracInv` `I/FontaineFormalismOfRegular.lean:39–40`; `isCrys_iff_finrank` `:90–104`; `indepB` `:108–115`; `finite_le₀` `:117–125`; `isDomain_of_tied` `:673–676`; `DcrisK₀`, `Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/CrystallineSubrepresentation.lean:52` | R3; `linearIndepOn_of_invariant` (wrapper, `:15–28`) read; see [§6.4.30](#crystalline-ratio-descent) for the local R3 ratio producer |
| Axiom | `LocPrime.actQ_Kur`, `src/Formalism/SharpRestriction/LevelLetterCocycles/DataNLoc.lean:545–546`; `MaximalUnramifiedExtension` `:458–459`; `invB`, `src/Formalism/WeaklyAdmissibleFiltrations/Statement.lean:87` | R2 definitions |
| Theorem D | `PrimeEx.prime` field `actQ_Kur`, `.../IwasawaDecomposition/ExistsLocalPrimeAinf.lean:193–224` (`:210–212`), `actQ` `:129–138`, `algU` `:115`, `exists_locPrime_tied` `:281–285`; `ULaws.sigma_u` `.../IwasawaDecomposition/LocalPeriodRingsDataUnramifiedLaws.lean:82–86`, `iota_injective` `:47–51`, `iota_sigma` `:59–66`; `Core.ι_u`, `Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsCrisP.lean:70` | R3 [Lean, read] for the chain; `bdRPlus_simple_roots_section_unique_equivariant`, `exists_injective_bcris_to_bdR` R1 |
| Consumers | `PotExt.main` `I/MaxUnramifiedSubfieldStableOfNormal.lean:193,195`; its caller `I/TypeFamilyPotentiallyCrystallineCommonTameExtens.lean:22`; `maxUnramifiedSubfield_stable_of_normal` `:142`; further `actQ_Kur` call sites `I/InertiaQlLeInertiaOfFiniteExtension.lean:54`, `I/AevalEqOfMemDpcris.lean:21`, `I/ExistsCrystallinePeriodUnramifiedRep.lean:348`, `I/InerDecomp.lean:25` | R2 call sites |

Paths with prefix `I/` are under `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/` in archive A2. Paths beginning `.../IwasawaDecomposition/` are under `src/Development/AbelianVarietyTheory/Proofs/`.

#### Remarks

**Classical precedent.** Brinon–Conrad define $(F,G)$-regular rings (Definition 5.1.1, p. 66). They prove that for such a ring the fixed module has dimension at most $\dim V$, with equality exactly when the comparison map is an isomorphism (Theorem 5.2.1, p. 68). They prove that $B_{\mathrm{cris}}$ is $(\mathbb Q_p,G_K)$-regular with $\mathrm{Frac}(B_{\mathrm{cris}})^{G_K}=K_0$ (Proposition 9.1.6 and the line before it, p. 131). They construct the unique Galois-compatible copy of the algebraic closure in $B_{\mathrm{dR}}^+$ (Lemma 4.4.10, p. 62). Theorem A says that $L_0\otimes_{K_0}D_{\mathrm{cris},K}(V)\to D_{\mathrm{cris},L}(V)$ is an isomorphism for crystalline $V$ and finite $L/K$. The book cites no printed statement of it; it follows from the two results just named, as in the proof above [Expository]. It is what makes Fontaine's definition of potential crystallinity "for some finite $L$" stable under enlarging $L$ (Exposé III, §5.6.8 iii), pp. 169–170).

**On what is proved.** Theorem A is a genuine proof from two named properties of the tied ring, namely domain and `FracInv`. Theorems B and C are bookkeeping that route it to the consumer. Theorem D proves `actQ_Kur` in one concrete model from the uniqueness of the algebraic lifting; for the abstract data record, `actQ_Kur` remains an axiom, and Theorem D shows it is satisfiable together with the tied structure. See [§6.4.30](#crystalline-ratio-descent) for `ratio_invariant_in_K0`. Clause 2 of the hypothesis, `FontaineBcris`, the injectivity of $B_{\mathrm{cris}}\to B_{\mathrm{dR}}$ and the section lemma keep their named boundaries.

**Reading boundary.** [Lean, read] marks local proof-body reading of `isCrys_up`, `adm12_elementDenominator`, `isCrys_restrict`, `dcris_le`, `fracInv_of_tied`, `indepB`, `finite_le₀`, `isCrys_iff_finrank`, the `actQ_Kur` field of `PrimeEx.prime` and `sigma_u`, in archive A2 with joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Consumers are R2. These reading levels concern the book's reading of the source; they are not kernel certification. Lean kernel replay and compiled `Main` reachability remain pending. Hida's ordinary identification remains [Open]. [Source and declaration map](../sources/SOURCES.md#crystalline-up-and-unramified-action-source)

<a id="crystalline-to-semistable"></a>

### 6.4.29 From crystalline to semistable on the same local model

#### Motivation

A crystalline witness for a matrix representation at a place already gives semistable periods for the same model. Passing from a period ring to its polynomial extension preserves fixed tensors because the action agrees on constants. The difficult direction of the dimension comparison is the upper bound. The larger ring has many more elements, and one must show that their fixed tensors do not increase the dimension beyond the crystalline value.

#### Two calculations

**A trivial representation in the local period rings.** Take $V=F^2$, with $F=\mathbb Q_\ell$ and the trivial action, and let $K/F$ be any finite embedded local field with $d=[K_0:F]$. With tied period data, the fixed-ratio clause recalled below applied to the denominator $1$ says that every fixed element in $B_{\mathrm{st}}$ belongs to the image of $K_0$. Equivariance gives the reverse inclusion. The unramified scalar embedding has constant image in $B_{\mathrm{st}}$, and the inclusion of $B_{\mathrm{cris}}$ reflects fixation on constants. In the standard tensor basis the map on the two fixed spaces is therefore
$$(a,b)\in K_0^2\longmapsto (C(a),C(b)).$$
Here $C$ denotes the constant inclusion and $a,b$ on the right use the embedding into $B_{\mathrm{cris}}$. For an $F$-basis $(u_j)_{1\le j\le d}$ of $K_0$, the tensors $e_1\otimes u_j,e_2\otimes u_j$ give $2d$ independent periods on each side. For a numerical case, take $\ell=5$ and $K=\mathbb Q_5(u)$, $u^2=2$. The reduction of $X^2-2$ is irreducible over $\mathbb F_5$, so $K$ is unramified of degree two, with $K_0=K$. In the ordered basis $(1,u)$ on each coordinate, $2e_1\otimes 1-3e_2\otimes u$ maps to $(C(2),C(-3u))$, with the four base-field coordinates $(2,0,0,-3)$. For any $K$, $2e_1\otimes 1-3e_2\otimes 1$ has the constant pair $(2,-3)$, with monodromy zero. The archive supplies tied data at every prime through [Lean] `exists_locPrime_tied`. The rank-two example thus uses the original objects.

**A quadratic model with a moving variable.** Let $E=\mathbb Q(r)$, $r^2=2$, with involution $\sigma(r)=-r$. Use $E$ as the small ring and $E[X]$ as the large ring. Let the commuting generators $s,t$ of a group of type $C_2\times\mathbb Z$ act by $s|_E=\sigma$, $sX=X+r$, $t|_E=1$ and $tX=X+1$. The square of $s$ sends $X$ to $X+r-r$, and the two orders of applying $s,t$ send $X$ to $X+r+1$. On $\mathbb Q^2$ let $s$ act as $\operatorname{diag}(1,-1)$ and $t$ as the identity.

A polynomial of degree $m>0$ and leading coefficient $a_m$ has coefficient $m a_m$ at degree $m-1$ in $f(X+1)-f(X)$. Thus $t$-fixed pairs are constant. The remaining $s$-fixed equations on a pair $(z,w)$ are $\sigma(z)=z$ and $\sigma(w)=-w$, so both fixed spaces have the rational basis $(1,0),(0,r)$. The map on fixed spaces sends $(3,-2r)$ to the same constant pair. The two basis columns have determinant $r$ over $E$. The nonconstant pair $(X+r/2,rX+1)$ illustrates the two tests separately. Its first entry is fixed by $s$, while the second is sent by the diagonal tensor action to $rX+1$ since $r^2=2$. Applying $t$ changes the pair by $(1,r)$. The monodromy of that pair is $(-1,-r)$. This model isolates the fixed-space calculation over a quadratic field. [Expository]

#### Local data and fixed spaces

Fix a prime $\ell$ and let $F=\mathbb Q_\ell$. In the archive $U$ is the subfield of the algebraic closure $\Omega=\overline F$ generated by the prime-to-$\ell$ roots of unity. For a finite intermediate field $K$, write $G_K=\operatorname{Gal}(\Omega/K)$, $K_0=K\cap U$ and $d=[K_0:F]$. Use the archive data $P:\mathtt{LocPrime}$, $A:\mathtt{LocAinf}$ and $T:\mathtt{LocTied}$ on that prime and those same records.

The crystalline ring here is $B_{\mathrm{cris}}=P.R.B$, with the action in $P.PD(K)$ obtained by restricting $P.\mathrm{actQ}$ to $G_K$. The semistable ring is $B_{\mathrm{st}}=B_{\mathrm{cris}}[X]$. Its action applies $g$ to the coefficients and substitutes $X+\kappa(g)t_B$ for $X$, where $\kappa$ is the supplied Kummer function and $t_B$ the crystalline period. The twisted cocycle identity for $\kappa$ and $g(t_B)=\chi(g)t_B$ make successive substitutions compose by the group law. In particular, $g(C(b))=C(g(b))$. Monodromy on this ring is $-\partial_X$.

For a finite embedded coefficient field $L/F$ and an $L$-linear representation $\rho$ of $G_K$ on a finite-dimensional $L$-vector space $V$, act diagonally on the two tensor products **over $F$**. On $v\otimes b$ the formula is $\rho(g)v\otimes g(b)$. Define the $L$-linear fixed spaces
$$D_{\mathrm{cris}}=(V\otimes_F B_{\mathrm{cris}})^{G_K},
\qquad D_{\mathrm{st}}=(V\otimes_F B_{\mathrm{st}})^{G_K}.$$
The archive's predicates `IsCrys` and `IsSst` require the respective $L$-dimensions to equal $d\dim_L V$. The normalization is the $L$-dimension of $V\otimes_F K_0$. A basis of $K_0$ over $F$ gives $d$ copies of $V$, with $L$ acting on the first factor.

#### The constant tensors

**Lemma.** The map $j=1_V\otimes C$ is $L$-linear, injective and $G_K$-equivariant. For $N=1_V\otimes(-\partial_X)$ on the semistable tensor product, $j(D_{\mathrm{cris}})=D_{\mathrm{st}}\cap\ker N$.

**Proof.** The formula $j(v\otimes b)=v\otimes C(b)$ gives $L$-linearity and equivariance by the constant action identity and additivity. The constant embedding is injective, and tensoring over a field preserves injectivity. Equivalently, evaluation at $X=0$ on the period factor gives a linear left inverse. For a polynomial $\sum_i b_i X^i$, a zero derivative forces $i b_i=0$ for every $i>0$. Each such $i$ is invertible in $F$, so the kernel consists of constants. Tensoring the exact sequence at the polynomial term over $F$ gives $\ker N=\operatorname{im}j$. If $j(y)$ is fixed, $j(gy-y)=0$ for each $g$, so $y$ is fixed by injectivity. Conversely any fixed $y$ maps to a fixed constant tensor. In the archive the first tensor step uses flatness for injectivity and the second uses flatness for exactness. [Lean, read] `mem_Dst_and_monV_eq_zero_iff`

#### The dimension theorem

**Theorem.** For every $\ell,P,A,T,K,L,V,\rho$ as above, $D_{\mathrm{st}}$ is finite-dimensional over $L$ and $\dim_L D_{\mathrm{st}}\le d\dim_L V$. If $\operatorname{IsCrys}(P.PD(K),\rho)$ holds, then $\operatorname{IsSst}(P,\rho)$ holds, $j$ identifies the two fixed spaces, and $N$ vanishes on $D_{\mathrm{st}}$.

**Proof.** First regard $V$ and $\rho$ over $F$. Let $D$ be the archive's `DpstUr` for this restricted-coefficient representation. Its vectors are potentially fixed tensors, with scalar action of $U$ through multiplication on the period factor. A $G_K$-fixed tensor belongs to $D$ with witness $K$. From the domain and fixed-ratio clauses of `stRegular`, the inherited `rank_DpstUr_le` gives $\dim_U D\le \dim_F V$, including finiteness.

Choose a maximal $U$-independent subset of the image in $D$ of the $G_K$-fixed tensors, of size $m\le\dim_F V$. It spans that image over $U$. Every fixed tensor, written as a sum in those columns, has coefficients fixed by $G_K$, by the coordinate lemma for the semilinear action (MemClosureMulVOfFinrankEq.lean:11–17). The fixed-field identity gives $U^{G_K}=K_0$. Thus the image of the $F$-linear map $K_0^m\to V\otimes_F B_{\mathrm{st}}$ given by those columns contains all the fixed tensors. The map multiplies coefficients on the period factor. This proves finiteness and the bound $md\le d\dim_F V$ over $F$. This application goes from the rank of $D$ to an upper bound for the fixed space. It uses the coordinate lemma even when no semistability hypothesis is given.

For the original $L$-linear action, the underlying fixed tensors have stayed the same. In fact restriction of scalars leaves $\rho(g)v$ unchanged and both actions use the same tensor product over $F$. The identity on pure tensors extends to every tensor, as in `stRep_resQ`. Put $e=[L:F]>0$. Finiteness over $F$ gives finiteness over $L$. The two sides of the $F$-dimension bound become $e\dim_L D_{\mathrm{st}}$ and $de\dim_L V$, so cancel $e$. Finally the constant-tensor lemma gives an injective $L$-linear map from the crystalline fixed space to the finite-dimensional semistable one. Under crystallinity the source has dimension $d\dim_L V$, which is also the upper bound for the target. Equality gives semistability and surjectivity onto the fixed space. The lemma then gives vanishing monodromy. Empty column families and $V=0$ are allowed. [Lean, read] `finrank_Dst_le` and `isSst_of_isCrys`

#### Which regularity fields supply the upper bound?

The proof calls `stRegular` on the tied data. Its domain clause gives a domain $B_{\mathrm{st}}$, by embedding the coefficient ring into the tied de Rham field and forming a polynomial ring. Its fixed-ratio clause says that, for every finite $H/F$ inside $\Omega$ and all $b,b'\in B_{\mathrm{st}}$ with $b\ne0$, the equations $b\,g(b')=g(b)b'$ for all $g\in G_H$ imply $b'=\iota(c)b$ for some $c\in U\cap H$. Here $\iota$ is the unramified scalar map. When constructing the inherited rank bound, the archive takes a common finite witness field for a finite family of potentially fixed vectors. The fixed-ratio clause lets the invariant linear-independence argument promote their independence from $U$ to $B_{\mathrm{st}}$. This argument only reads the scalar equality from the clause. The later coordinate step separately uses the algebraic fixed-field identity.

| Supplier | Exact field and use |
|---|---|
| `FontaineBcris.tensorInj` | For every finite family $(x_i)$ in $\Omega$ independent over $U$, $\sum_i o_D(x_i)\iota_B(b_i)=0$ in the concrete $B_{\mathrm{dR}}$ implies all $b_i=0$ for concrete crystalline coefficients $b_i$. The fixed-ratio proof first reduces an invariant polynomial ratio to a ratio of crystalline constants, using the inherited Kummer non-coboundary in the fraction field. It takes that ratio in $B_{\mathrm{dR}}$ and uses the de Rham fixed-field law to write it as $c\in H$. If $c\notin U$, the family $(1,c)$ is $U$-independent. The fitted embeddings transport the equation $b'=cb$ to a relation with coefficients $(b',-b)$ in the concrete rings. `FontaineBcris.tensorInj` forces $b=0$, a contradiction. The scalar is therefore in $H\cap U$, and the injective de Rham embedding carries the equality back to the crystalline ring. The fit identities for $o_D$ and $\iota_B$ identify the two maps in the relation. |
| `FontaineBcris.regular` | For every finite $H/F$ and every nonzero concrete crystalline $b$, if every $g\in G_H$ satisfies $g(b)=q_g b$ for some $q_g\in F$, then $b$ is a unit. This field is passed to the stable-line branch of `stRegular` via `RegularRing.lineUnit`. That branch also invokes the Kummer non-coboundary in the ring. The call in `finrank_Dst_le` and `isSst_of_isCrys` takes the domain and fixed-ratio fields and discards the stable-line unit field. |
| `crisIncl_injective` | This is the injection on the representation tensor product proved in the constant-tensor lemma. It is consumed both when reflecting fixation and when transferring the crystalline dimension to the image. Its proof uses $C$ and flatness over $F$. |

The concrete fields `FontaineBcris.tensorInj` and `FontaineBcris.regular` are projections of the bundle assembled by `FontaineBcris_holds`. Its regularity producer itself takes the concrete tensor-injectivity theorem as input. The Frobenius-injectivity, de Rham embedding injectivity and fundamental-sequence fields of that bundle are distinct projections. This use site selects only `FontaineBcris.tensorInj` and `FontaineBcris.regular`, with the de Rham embedding and fixed-field laws in the ratio proof coming from the local period datum. [Lean] [Source record](../sources/SOURCES.md#crystalline-to-semistable-source)

#### Returning the same witness to the consumer

**Local model corollary.** For every $\ell,P,A$ with inhabited $\mathtt{LocTied}(\ell,P,A)$, fields $E_{\mathrm{glob}}\subseteq\Omega_{\mathrm{glob}}$, subgroup $G_w$ of their automorphism group $\operatorname{Aut}(\Omega_{\mathrm{glob}}/E_{\mathrm{glob}})$, topological coefficient record $O$ as in $\mathtt{LocBridge}$, bridge $B_w$ on those data, integer $a\ge0$, and homomorphism $r:G_w\to\mathrm{GL}_a(\mathrm{Om}(\ell))$, $\operatorname{IsCrysAt}(P,B_w,r)$ implies $\operatorname{IsSstAt}(P,B_w,r)$. Here $O$ is a commutative $\mathbb Z_\ell$-algebra with a topology. The fields $E_{\mathrm{glob}},\Omega_{\mathrm{glob}}$ are the fields of the bridge, and $\mathrm{Om}(\ell)$ is the local algebraic closure used in the model.

**Proof.** A crystalline witness consists of a finite coefficient field $L'$ containing the bridge's coefficient field, a homomorphism $r'$ over $L'$ whose entrywise image is $r$, and crystallinity of $B_w.\mathrm{repE}(L',r')$. That local representation acts on $(L')^a$ by sending an element of $G_{B_w.Kw}$ through the inverse bridge equivalence to $G_w$ and applying the resulting matrix. Take $K=B_w.Kw$, $L=L'$, and $V=(L')^a$ in the theorem. Use the same $L'$ and $r'$ and the original entrywise equality in the semistable witness. [Lean, read] `isSstAt_of_isCrysAt`

In `FrobeniusGoodOfSelfDual.lean:88–114,139–145` the crystalline witness `c1` belongs to the local restriction of the twisted representation. The archive produces `c1s` using the corollary on that exact representation. The twist-back call takes `c1s` along with the separate continuity, rank-one crystallinity, and de Rham-to-potentially-semistable inputs. Later the same `c1s` is passed to the semistable-to-potentially-semistable theorem for the twisted representation. These are uses of the dimension predicate on a local model. A second direct use in `BlowUpFibreSemilocal.lean:81` supplies the semistability needed for the linear approximation, alongside continuity and the de Rham jump information.

#### Failure cases and scope

**Without injectivity of the representation tensor map.** Over $F=\mathbb Q$, let the generator $g$ of $\mathbb Z$ send $Y$ to $2Y$ in $\mathbb Q[Y]$ and $X$ to $X+1$ in $\mathbb Q[X]$. The unital map $f(Y)\mapsto f(0)$ into the target ring is equivariant. Take $V=\mathbb Q e$ with $ge=e/2$. In the source the equation $f(2Y)=2f(Y)$ forces all coefficients except that of $Y$ to vanish. The source fixed space is thus $\mathbb Q(e\otimes Y)$, which maps to zero. In the target the equation $f(X+1)=2f(X)$ rules out every nonzero polynomial by comparing leading coefficients. The degree-one rank test succeeds on the source and fails on the target. Both rings are domains, and the target invariant fraction field is $\mathbb Q$ by the translation argument below. The archive's constant map has a linear left inverse, so this failure concerns the abstract transport step.

**Without the asserted fixed field.** Use the inclusion $\mathbb Q\hookrightarrow E[X]$ with ambient coefficient field $U=E=\mathbb Q(\sqrt2)$ and the group $\mathbb Z$ acting by $X\mapsto X+1$ and fixing $E$. For the trivial rank-one representation the two fixed spaces are $\mathbb Q$ and $E$, of rational dimensions $1$ and $2$. The tensor map is injective and the fixed spaces lie in the kernel of monodromy. The proposed degree $1$ omits the actual fixed scalar $\sqrt2$. In this model the invariant rational functions in $X$ over $E$ are precisely $E$: a pole over an algebraic closure would have infinitely many distinct translates, while a polynomial invariant under translation has degree zero. Thus the ratios lie in $U$, and the potentially fixed module has rank one over $U$: every finite-index subgroup still contains a nonzero translation. The further claim $U^G=\mathbb Q$ fails. For the concrete tensor-independence step there is a separate algebraic warning. If one takes $U=\mathbb Q$ and both larger coefficient rings equal to $E$, the pair $(1,r)$ is independent over $U$, but the relation with coefficients $(r,-1)$ vanishes. An inclusion into a larger field alone cannot supply `FontaineBcris.tensorInj`.

**Classical context.** Fontaine's semistable construction uses a log coordinate. The scalar-extension embeddings in his Exposé II, Théorème 4.2.4, and the logarithm dependence in Remarque 4.2.5 are properties of the classical period rings. Brinon and Conrad give the constant-ring kernel and the dimension argument in Lemma 9.2.12. Here the additional bookkeeping is the dimension over a finite model coefficient field and the use of the potentially fixed module to furnish the upper bound. [Fontaine, pp. 86–87](https://www.numdam.org/item/AST_1994__223__59_0/) · [Brinon–Conrad, §9.2](https://math.stanford.edu/~conrad/papers/notes.pdf)

**Reading boundary.** The proof-body reading above covers the fixed-space comparison. The classical filtered comparison isomorphisms, the production of the concrete `FontaineBcris.tensorInj` and `FontaineBcris.regular`, the tied de Rham invariants, and the potential-crystalline restriction theorem `PcRes.main` retain their individual boundaries. `PcRes.main` supplies the identification with the crystalline module after finite restriction when the field inclusion, normality, finite index and scalar-stability hypotheses hold. The local model corollary here starts with crystallinity at the bridge field. [Source and declaration map](../sources/SOURCES.md#crystalline-to-semistable-source)

<a id="crystalline-ratio-descent"></a>

### 6.4.30 Galois-equivariant ratios in B_cris and descent to K_0

**Motivation.** In [§6.4.29](#crystalline-to-semistable), the ratio clause of regularity controls coefficients in relations among fixed tensors. Let $a,b\in B_{\mathrm{cris}}$ with $b\ne0$. The equation $g(a)b=a g(b)$ for every $g\in G_K$ says that $a$ and $b$ transform in the same proportion. In the larger field $B_{\mathrm{dR}}$ we can divide and recover a scalar in $K$. To recover a scalar in $K_0$, we need arithmetic information about which algebraic scalars can occur as fractions of crystalline periods.

**A quadratic example.** Let $F=\mathbb Q_3$, $K=F(\pi)$ with $\pi^2=3$, and normalize $v(3)=1$. Eisenstein's criterion gives a totally ramified extension of degree two, so $K_0=F$ and $v(\pi)=1/2$. First use the finite group $\operatorname{Gal}(K/F)$ to see elimination in coordinates. Its involution $\tau$ sends $\pi$ to $-\pi$. On $W=K^2$ use $\sigma_\tau(u,v)=(\tau u,-\tau v)$. The vectors $w_1=(1,0)$ and $w_2=(0,\pi)$ are fixed and $F$-independent. In a putative minimal relation $b_1w_1+b_2w_2=0$, take a pivot $b_j=u+v\pi\ne0$ and write another coefficient as $b_i=x+y\pi$. Its eliminated coefficient is $b_j\tau(b_i)-\tau(b_j)b_i=2(vx-uy)\pi$. The new relation has smaller support, so $vx=uy$. Thus $(x,y)$ is proportional to $(u,v)$ over $F$, including when either pivot coordinate is zero. For the pivot $1+2\pi$, the trial coefficient $2+\pi$ gives $6\pi$ after elimination and is ruled out. The trial coefficient $2+4\pi$ gives zero and descends to the scalar $2$. The equation forces $y=2x$ for every coefficient. Division by the pivot gives an $F$-relation with pivot coefficient $1$, which contradicts independence.

Now use the absolute group $G_K$ on the period rings. It fixes $\pi$ in $B_{\mathrm{dR}}$, so $\pi/1$ satisfies the cross-product equation there. If $\pi$ were a fraction of crystalline periods, the norm criterion below would force $|\pi|_3=3^k$ for an integer $k$. Squaring gives $3^{2k}=1/3$, hence $2k=-1$. This uses the extended absolute value. The field norm $N_{K/F}(\pi)=-3$ is a different operation. A base-field scalar such as $3$ occurs as the ratio of the embedded $3$ and $1$ in $B_{\mathrm{cris}}$.

[Expository] The examples use the named period-ring laws of this section.

**Definitions.** Set $F=\mathbb Q_\ell$, let $\Omega=\overline F$ be the archive's algebraic closure, and let $F^{\mathrm{ur}}$ be its maximal unramified extension (the archive's `MaximalUnramifiedExtension`). For finite $K\subseteq\Omega$, write $K_0=K\cap F^{\mathrm{ur}}$, the maximal unramified subfield of $K$ over $F$. In the tied model, write $B=B_{\mathrm{cris}}$ and $D=B_{\mathrm{dR}}$ for the ring slots `P.R.B` and `P.R.BdR`. The injective map $\iota:B\to D$ respects scalar embeddings and the $G_K$-actions. Write $o:\Omega\to D$ for the scalar map, also used on its subfields. A crystalline ratio means an equality $\iota(a)=o(x)\iota(b)$ with $a,b\in B$ and $b\ne0$. The numerator may be zero.

For the linear algebra, let $E$ be a field, $B$ an $E$-algebra domain and $W$ a $B$-module with compatible $E$-scalars. Assume multiplication by each nonzero $b\in B$ is injective on $W$. For each $g$, let $g_B$ act on coefficients and let $\sigma_g$ be additive on $W$, with $\sigma_g(bw)=g_B(b)\sigma_g(w)$. The **ratio condition over $E$** says that $b\ne0$ and $b g_B(b')=g_B(b)b'$ for every $g$ imply $b'=cb$ for some $c\in E$, with the scalar mapped into $B$. This is the hypothesis `hreg`. For a group acting by $E$-algebra automorphisms it follows from $\operatorname{Frac}(B)^G=E$.

**Lemma A (independence of fixed vectors).** A finite $E$-linearly independent family of vectors fixed by every $\sigma_g$ is $B$-linearly independent.

**Proof.** Choose a nonzero relation $\sum_i b_i w_i=0$ with as few nonzero coefficients as possible. Apply $\sigma_g$, multiply by the pivot $b_j\ne0$, and subtract $g_B(b_j)$ times the original relation. The coefficient at $i$ is now $b_jg_B(b_i)-g_B(b_j)b_i$. It vanishes at $j$ and outside the original support. Minimality forces every new coefficient to vanish. The ratio condition gives $b_i=c_i b_j$ with $c_i\in E$ and we can take $c_j=1$. Thus $b_j\sum_i c_i w_i=0$. Injectivity of multiplication by $b_j$ contradicts $E$-linear independence. In Lean the wrapper delegates to `SimpStatement.main`, which uses strong induction on a finite set and erases the pivot. [Lean, read] `LinearIndepOnOfInvariant.lean:13–26`, `ImportsExtra.lean:7–64`.

**Corollary (fixed-space dimensions).** Give $B\otimes_F V$ the diagonal action for a finite-dimensional $F$-representation $V$ and let the automorphisms of $B$ fix $E$, a finite extension of $F$ in $B$. Under the ratio condition over $E$, Lemma A sends each finite independent family of fixed vectors to a $B$-independent family in a free $B$-module of rank $\dim_F V$. Passing to $\operatorname{Frac}(B)$ preserves independence by clearing denominators. The fixed space therefore has finite $E$-dimension at most $\dim_F V$.

The archive defines `invs` in the opposite tensor order $V\otimes_F B$ as the intersection of kernels of the action maps minus the identity. Tensor symmetry intertwines the actions, as checked on pure tensors and extended by additivity. The proof of `finite_finrank_le_base` injects `invs` into the $E$-space just considered and obtains an $F$-dimension bound with factor $[E:F]$. For an additional finite coefficient field $L/F$ acting on $V$, `finite_finrank_le` restricts scalars, proves finiteness over $L$, and cancels the positive factor $[L:F]$ on both sides. It obtains $\dim_L\operatorname{invs}\le [E:F]\dim_L V$. [Lean, read] `LinearIndepOnOfInvariant.lean:30–101`.

**Lemma B (the de Rham scalar).** In $D$, let $b\ne0$ and suppose $b g(b')=g(b)b'$ for all $g\in G_K$. Then $b'=o(c)b$ for some $c\in K$.

**Proof.** Each $g(b)$ is nonzero. The cross-product equation gives $g(b'/b)=g(b')/g(b)=b'/b$. Apply `PD.invdR`, the supplied fixed-field property $D^{G_K}=K$, and multiply by $b$. This gives the ratio condition over $K$, so the corollary gives $\dim_K D_{\mathrm{dR}}(V)\le\dim_F V$. With $L$-coefficients, `ddR_finite_le` gives the $L$-dimension bound with factor $[K:F]$. Division and the fixed field supply the ratio condition, and elimination uses that condition to bound dimensions. The archive transports fieldhood to the tied slot by $T.eD$ (`isField_of_tied`) and pulls back domainhood along $\iota$ (`isDomain_cris`). [Lean, read] `LinearIndepOnOfInvariant.lean:114–144`.

**Lemma C (algebraic crystalline ratios are unramified).** If $x\in\Omega$ and $\iota(a)=o(x)\iota(b)$ with $b\ne0$, then $x\in F^{\mathrm{ur}}$.

**Proof.** First propagate the fraction equation from $x$ to every $y\in F(x)$. The statement `ratio_adjoin` works over any base field whose scalars lift to $B$. A base scalar has denominator $1$. Two ratios represented by $(a,b)$ and $(a',b')$ have sum represented by $(ab'+a'b,bb')$ and product by $(aa',bb')$. Products of nonzero denominators remain nonzero by injectivity into a domain. For the inverse of a nonzero scalar use $(b,a)$, since the equation forces $a\ne0$. Lean's totalized inverse at zero is represented by $(0,1)$. These are the induction cases for adjoining one element.

Next test any nonzero $y\in F(x)$. The fit supplied by `FitsEx.exists_fits` transports the local equation to a canonical `Core` via $T.eB$ and $T.eD$. Its compatibility fields identify the period and scalar maps. The field and injection used here come from `tied_field` in `ExistsInvFilD.lean`. This theorem also supplies a separate degree-zero filtered inverse.

In the core equation, lift both periods to $A_{\mathrm{cris}}$ after multiplying them by powers $t^r$ and $t^s$ of the distinguished period $t$. Multiply the lifted numerator by $t^s$ and the lifted denominator by $t^r$. Their images give the original equation multiplied by the same $t^{r+s}$. The denominator remains nonzero because $t$ is a unit in $B_{\mathrm{cris}}$. The injection $B_{\mathrm{dR}}^+\to B_{\mathrm{dR}}$ lets `norm_of_ratio` apply the integral norm test to the lifted equation.

The proof `exists_pow_norm` gives $|y|^e=\ell^{m-n}$ with $e>0$, using the degree and constant coefficient of the minimal polynomial. The normalized scalar $y^e\ell^m/\ell^n$ has absolute value $1$. Raising the original equation to the $e$-th power gives $j(A^e\ell^m)=o(y^e\ell^m/\ell^n)j(B^e\ell^n)$, where $A,B$ are the adjusted periods and $j$ is the integral period map. The inverse equation interchanges the sides and inverts the normalized scalar. Applying the same Gauss function to both relations gives two inequalities and hence equality. The endpoint monomial formulas for the nonzero periods have integral slopes $k_a,k_b$. Evaluating at two radii forces $e k_a+m=e k_b+n$, so $|y|=\ell^{k_b-k_a}$. The integral polynomial relations come from `exists_monic` and `homog_eq` in `ExistsPowNorm`. The tied field and injection are projected from `ExistsInvFilD`, and the fit is supplied by `FitsEx.exists_fits` in `ExistsFinExt`. The Gauss functions and endpoint laws are developed in [§6.4.18](#crystalline-tensor-and-lines), [§6.4.19](#acris-gauss-slope) and [§6.4.20](#acris-gauss-extension).

Finally $F(x)/F$ is finite because $x$ is algebraic. Its value group is $\mathbb Z$, since it contains the base value group and every nonzero element now has integer valuation. The ramification index is one and the finite residue field is perfect. The archive applies `le_Kur_of_norm` to give $F(x)\subseteq F^{\mathrm{ur}}$. The test needs every nonzero element of $F(x)$. For example, the unit $1+\pi$ has integral valuation, but subtracting $1$ gives an element of valuation $1/2$. The argument also covers $x=0$. [Lean, read] `MemMaxUnramifiedOfCrystallineRatio.lean:18–50,58–75,79–94`.

**Theorem D (crystalline descent).** Let $a,b\in B_{\mathrm{cris}}$ with $b\ne0$ and $g(a)b=a g(b)$ for all $g\in G_K$. Then $a=cb$ in $B_{\mathrm{cris}}$ for a unique $c\in K_0$.

**Proof.** Rewrite the restricted action using `PD_actB`. Equivariance and injectivity of $\iota$ give the hypotheses of Lemma B at $(\iota(b),\iota(a))$. It gives $c\in K$ and $\iota(a)=o(c)\iota(b)$. Identify `PD.ι` with `P.ιB` and apply Lemma C to the same $c$ in $\Omega$. The two memberships yield $c\in K\cap F^{\mathrm{ur}}$. Compatibility of scalar maps identifies $o(c)\iota(b)$ with the image of $cb$. Injectivity returns the equality to $B_{\mathrm{cris}}$. Uniqueness follows by dividing in $D$ and using injectivity of the scalar field map. [Lean, read] `tied_frac_invariant` and `GlobalTheory.T.ratio_invariant_in_K0` prove existence. Uniqueness is the preceding textbook deduction.

**When a hypothesis is removed.**

- **Module cancellation.** Take $E=\mathbb Q$, $B=\mathbb Q[X]$, with the generator of $\mathbb Z$ acting by $X\mapsto 2X$. A nonzero invariant rational function has no finite nonzero root or pole, since each such point would have infinitely many distinct translates under scaling. It is therefore $cX^n$ with $2^n=1$, hence $n=0$. Thus `hreg` holds. On $W=B/(X)$ the induced action is semilinear and fixes the nonzero class of $1$. The singleton is $\mathbb Q$-independent, but $X$ kills it. All the other assumptions of Lemma A hold.
- **Crystalline membership of the numerator.** In the same tied period system take $K=\mathbb Q_3(\sqrt3)$, $b=1$ and $a=o(\pi)$ in $D$. Keep the embedding, the genuine $G_K$-action and the fixed-field law. The cross-product equation holds in $D$, and cancellation forces the scalar to be $\pi\notin K_0$. The preceding quadratic calculation excludes a crystalline numerator for this pair.

**Remarks.** The proof `frac_cris` gives a parallel route from an explicit `Fits` and `Core.TensorInj`. If the de Rham scalar $c$ is outside $F^{\mathrm{ur}}$, the pair $(1,c)$ is independent over $F^{\mathrm{ur}}$. The transported ratio equation has crystalline coefficients $(T.eB(b'),-T.eB(b))$. Tensor injectivity makes both vanish, contradicting $b\ne0$. The wrapper `dcris_finite_le` uses this route in `finite_finrank_le` with $E=K_0$. The ratio component `FontaineFormalismOfRegular.fracInv` discussed in [§6.4.29](#crystalline-to-semistable) uses the same tensor-injectivity mechanism in its own body. Theorem D supplies the same ratio clause via the norm route. The stable-line unit clause and the Kummer input remain separate. [Lean, read] `LinearIndepOnOfInvariant.lean:146–182`.

**Classical context [Paper].** Fontaine's Exposé II presents the crystalline embedding in §4.1 and uses the fraction field in §4.3.1. Brinon and Conrad define regularity in §5.1, prove the fixed-space dimension bound in Theorem 5.2.1(1), and deduce $\operatorname{Frac}(B_{\mathrm{cris}})^{G_K}=K_0$ in §9.1. Their regularity definition includes the stable-line unit condition. They flag a gap in the printed argument for the scalar-extended embedding at ramification index greater than one. The proof above uses the tied maps and the norm criterion of the fixed archive. [Fontaine, Exposé II, pp. 83–84, 87](https://www.numdam.org/item/AST_1994__223__59_0/) · [Brinon–Conrad, pp. 66–68, 131](https://math.stanford.edu/~conrad/papers/notes.pdf)

**Reading status.** The four direct files have local author-level R3 [Lean, read]. The inputs `BdRField.bdR_isField`, `FitsEx.exists_fits` and `PD.invdR` are treated in [§6.4.31](#bdr-field-production), [§6.4.32](#fitted-local-period-core) and [§6.4.34](#bdr-fixed-field), respectively. Independent review and Lean kernel replay remain open. [Source and declaration map](../sources/SOURCES.md#crystalline-ratio-descent-source)

<a id="bdr-field-production"></a>

### 6.4.31 Why inverting a parameter gives the de Rham field

**Motivation.** The ratio argument of [§6.4.30](#crystalline-ratio-descent) divides by a nonzero de Rham period. The integral norm test in that section also reflects an equality in $B_{\mathrm{dR}}$ back into $B_{\mathrm{dR}}^+$. Both steps depend on the algebra of the plus ring. If the maximal ideal is generated by a parameter $\pi$, a nonzero element can be divided by $\pi$ as long as it stays in that ideal. Separation makes the division stop, and at the stopping point the quotient is a unit. Regularity of $\pi$ then makes cancellation possible. The same calculation describes all the denominators in the larger ring.

**Example 1 (formal Laurent series).** Let $k$ be a field and use $R=k[[t]]$ and $\pi=t$. Multiplication by $t$ shifts coefficients, so it is injective. A series divisible by every power of $t$ has all coefficients zero. A series with nonzero constant coefficient is a unit, as its inverse coefficients are determined recursively by the equation that the product is $1$. In $k=\mathbb F_5$, consider
$$
x=\frac{t^3(1-2t)}{t^5(1+t)}
  =t^{-2}\frac{1-2t}{1+t},
\qquad
x^{-1}=t^2\frac{1+t}{1-2t}.
$$
These are exact fractions. The two unit inverses are $\sum_{j\ge0}(-t)^j$ and $\sum_{j\ge0}(2t)^j$. In particular the Laurent series for $x$ starts $t^{-2}+2t^{-1}+3$, with the terms after $3$ in $tk[[t]]$. For $z=(1+t)/t^5$ a common exponent is $5$:
$$
t^5x=t^3(1-2t)\sum_{j\ge0}(-t)^j,\qquad t^5z=1+t.
$$
The lowest terms of $x,z$ have degrees $-2,-5$, so the least clearing exponents for them are $2,5$, respectively. In general a Laurent series has a finite lower bound on its exponents, and shifting by a sufficiently large power of $t$ makes it a power series. Conversely every fraction with denominator a power of $t$ is such a Laurent series. This gives $k[[t]][1/t]=k((t))$.

**Example 2 ($p$-adic fractions).** Use $R=\mathbb Z_p$ and $\pi=p$, with $v_p(p)=1$ on $\mathbb Q_p$. Multiplication by $p$ is injective, and every nonzero element has finite valuation. Elements of valuation zero have inverses in $\mathbb Z_p$, since the inverse in $\mathbb Q_p$ has valuation zero. For $p=5$, take
$$
x=\frac{5^3\cdot7}{5^5\cdot3}=\frac{7}{75},
\qquad
x^{-1}=\frac{75}{7},
\qquad
z=\frac{11}{5^4\cdot2}.
$$
Here $7,3,11,2$ are all $5$-adic units. The valuations of $x,z$ are $-2,-4$ by the valuation formula for quotients. Their least common clearing exponent is $4$:
$$
5^4x=\frac{175}{3},\qquad 5^4z=\frac{11}{2}.
$$
For a check inside the plus ring, $3u=7$ has successive residues $u=4\bmod 5$, $u=19\bmod 25$, and $u=44\bmod 125$. Thus $7/3\equiv4+3\cdot5+5^2\pmod{5^3}$. Every nonzero $p$-adic number has an integer valuation, so multiplication by a large enough power of $p$ puts it in $\mathbb Z_p$. This gives $\mathbb Z_p[1/p]=\mathbb Q_p$.

[Expository] These are computations in two model rings.

**Definitions.** Let $R$ be a nonzero commutative ring with identity. Write $(\pi^n)$ for the ideal generated by $\pi^n$. An element $\pi$ is *regular* if $\pi y=0$ implies $y=0$. The ring is *$\pi$-adically separated* if $\bigcap_{n\ge0}(\pi^n)=0$. Call the condition $\pi\nmid y\Rightarrow y\in R^\times$ the unit condition. In a local ring with maximal ideal $(\pi)$ this is the fact that the units are exactly the elements outside that ideal. The abstract theorem below uses the unit condition directly and includes the case $\pi\in R^\times$.

**Lemma (power times a unit).** Assume separation and the unit condition. For each $y\ne0$ there are $n\ge0$ and $u\in R^\times$ with $y=\pi^n u$.

**Proof.** By separation there is an exponent for which divisibility fails. Let $d$ be the least such exponent. Since $\pi^0=1$ divides $y$, write $d=n+1$. Minimality gives $y=\pi^n u$ for some $u\in R$. If $u=\pi v$, then $y=\pi^{n+1}v$, which contradicts the choice of $d$. The unit condition applies to $u$. This is the `Nat.find` argument in `BdRField.eq_pow_mul_unit`. [Lean, read] `BdRPlusIsDomainBdRIsField.lean:15–37`.

**Theorem (localization at a parameter).** In addition assume $\pi$ is regular. Let $M\subseteq R$ be a multiplicative submonoid with $\pi\in M$ and with the property that for every $m\in M$ there exist $r\ge0$ and $c\in R$ such that $\pi^r=mc$. Put $S=M^{-1}R$ and let $i:R\to S$ be the structure map. Then $R$ is a domain, $i$ is injective, $S$ is a field, and
$$
\forall x\in S\quad \exists r\ge0\ \exists y\in R\quad x\,i(\pi)^r=i(y).
$$
In particular this applies to $M=\{\pi^r:r\ge0\}$, where the divisibility condition uses $c=1$. For any such $M$, the theorem identifies $S$ with the fraction field of $R$ via $i$.

**Proof.** First, all powers of $\pi$ are regular. For $r=0$ this is multiplication by $1$. For $r+1$, write $\pi^{r+1}b=\pi(\pi^rb)$, cancel $\pi$ from the equation with zero, then use the induction hypothesis. If $ab=0$ and $a\ne0$, write $a=\pi^n u$ by the lemma. Regularity of $\pi^n$ gives $ub=0$, and multiplication by $u^{-1}$ gives $b=0$. Together with $1\ne0$, this proves domainhood.

Each $\pi^r$ is nonzero, since otherwise $\pi^r\cdot1=0$ would force $1=0$. Thus each $m\in M$ is nonzero because $m$ divides a nonzero power. In the domain it follows that every $m$ is regular. In localization, $i(a)=i(b)$ means that $m(a-b)=0$ for some $m\in M$. Regularity of $m$ gives $a=b$. Injectivity also gives $1\ne0$ in $S$.

Write any $x\in S$ as $i(a)/i(m)$, so $x\,i(m)=i(a)$ with $i(m)$ a unit. If $x\ne0$, then $a\ne0$, since $a=0$ would imply $x=0$ after multiplication by the inverse of $i(m)$. Write $a=\pi^n u$ by the lemma. The element $i(\pi)$ is a unit because $\pi\in M$, and $i(u)$ is a unit because $u$ is a unit in $R$. Therefore $i(a)$ is a unit and
$$
x^{-1}= i(m)\, i(u^{-1})\, i(\pi)^{-n}.
$$
Multiplying by $x=i(a)/i(m)$ gives $1$. The archive uses the same calculation in terms of units, obtaining a right inverse from the fact that $x\,i(m)$ is a unit. Every nonzero element of $S$ is therefore invertible. The embedding into the fraction field sends $i(a)/i(m)$ to $a/m$, and every $a/b$ with $b\ne0$ is the image of $i(a)i(b)^{-1}$.

For the clearing assertion, use $\pi^r=mc$ for the denominator $m$ of $x$. This gives $x\,i(\pi)^r=x\,i(m)i(c)=i(ac)$, including $x=0$. In this proof separation and the unit condition give the factorization, regularity gives power cancellation, $1\ne0$ gives a nonzero domain and localization, $\pi\in M$ makes the numerator's parameter factor invertible, and denominator divisibility both keeps zero out of $M$ and supplies the clearing exponent. [Lean, read] `BdRField.general`, `BdRPlusIsDomainBdRIsField.lean:39–87`. The explicit fraction-field identification is the foregoing textbook consequence.

**A common exponent.** For a finite family $x_1,\ldots,x_s$, choose $r_j,y_j$ from the theorem and let $N=\max(0,r_1,\ldots,r_s)$. For each $j$,
$$
x_j\,i(\pi)^N=i\bigl(y_j\pi^{N-r_j}\bigr).
$$
This is the finite-family form of denominator clearing. The theorem quantifies over one element at a time. If $\pi$ is a nonunit then a common exponent for the whole localization is impossible. For any proposed $N$, clearing $i(\pi)^{-N-1}$ with $N$ would put $i(\pi)^{-1}$ in $i(R)$, and injectivity would make $\pi$ a unit in $R$. [Expository]

**Deleting separation.** Let $L=k((t))$, and use the subring $R=k[[t]]+X L[[X]]$ of $L[[X]]$. The parameter is $\pi=t$. Multiplication by $t$ is injective because $R$ is a domain. Membership in $tR$ is equivalent to the constant coefficient in $X$ belonging to $tk[[t]]$, since all positive-degree coefficients can be divided by $t$ in $L$. If the constant coefficient is a unit of $k[[t]]$, inversion in $L[[X]]$ gives a series with inverse constant coefficient in $k[[t]]$, hence an inverse in $R$. Thus $R$ is local with maximal ideal $(t)$ and the unit condition holds. But $X=t^n(t^{-n}X)$ belongs to $t^nR$ for every $n$, and $X\ne0$. The localization $R[1/t]=L[[X]]$ since multiplying by a suitable power of $t$ clears just the constant coefficient in $X$. Here $X$ is still nonzero and has no inverse, since its constant coefficient is zero. Taking $M$ to be the powers of $t$ preserves both denominator hypotheses and the map remains injective.

**Deleting regularity.** Let $R=k[\epsilon]/(\epsilon^2)$ with $\pi=\epsilon$. Every element is $a+b\epsilon$. If $a\ne0$ its inverse is $a^{-1}-a^{-2}b\epsilon$. The nonunits form the principal maximal ideal $(\epsilon)$, and separation follows from $(\epsilon^2)=0$. Taking $M$ to be all powers of $\epsilon$ still satisfies both denominator hypotheses. However, $\epsilon\ne0$ and $\epsilon^2=0$. Inverting $\epsilon$ makes $0$ invertible, so the localization is the zero ring, the map has all of $R$ as kernel, and the field conclusion fails. [Expository]

#### The Fontaine specialization

Fix a prime $\ell$. The archive uses $A_{\inf}=W(\mathcal O_{\mathbb C_\ell^\flat})$, $A_{\inf}[1/\ell]$, the ideal $J$ of the localized Fontaine map, and the $J$-adic completion $B_{\mathrm{dR}}^+$. Write $\theta_D:B_{\mathrm{dR}}^+\to\mathbb C_\ell$ for the completed residue map and $i:B_{\mathrm{dR}}^+\to B_{\mathrm{dR}}$ for the algebra map. These are the rings and evaluation maps of [§6.4.19](#acris-gauss-slope). The residue map also enters the stable-line calculation of [§6.4.18](#crystalline-tensor-and-lines).

For $e\in\mathcal O_{\mathbb C_\ell^\flat}$, `IsEps e` means that $e^\sharp=1$ and $(\varphi^{-1}e)^\sharp\ne1$, where $\varphi$ is Frobenius on the tilt and $\sharp$ is the multiplicative untilt. Put
$$
\xi_e=\sum_{j=0}^{\ell-1}[\varphi^{-1}e]^j,\qquad
\pi_e=a_D^+(\xi_e),
$$
with $a_D^+:A_{\inf}\to A_{\inf}[1/\ell]\to B_{\mathrm{dR}}^+$ the composite map and $[\cdot]$ the Teichmüller lift. The parameter in this statement is $\pi_e$. The crystalline logarithmic period used for the clearing step in §6.4.30 is supplied by its own theorem. [Lean, read] `IsCrisP.lean:13–24`.

**Existence of a qualifying tilt element.** Choose a primitive $\ell$-th root $\zeta_1$ in $\overline{\mathbb Q}_\ell$, set $\zeta_0=1$, and choose successive $\ell$-th roots in the algebraic closure. Iterating $\zeta_{m+1}^\ell=\zeta_m$ gives $\zeta_m^{\ell^m}=1$, hence the embedded roots have absolute value $1$ and belong to $\mathcal O_{\mathbb C_\ell}$. Reduce the roots modulo $\ell$ to define a compatible tilt element $e$. Inverse Frobenius shifts the tilt coordinates. The untilt of the $m$-fold shift is the original embedded $\zeta_m$, by the complete-ring lifting property for the compatible tail $(\zeta_{m+j})_{j\ge0}$. Thus the $m=0,1$ identities give `IsEps e`, using injectivity of $\overline{\mathbb Q}_\ell\to\mathbb C_\ell$ for the second identity. The source of the lifting step is `Perfection.teichmuller_spec`, applied to each tail using its exact iterated power identities. [Lean, read] `ExistsCompatibleRootsOfUnityAndTiltPadic.lean:10–74` and `BdRPlusIsDomainBdRIsField.lean:89–100`.

**The hypotheses of the theorem.** Fix any $e$ satisfying `IsEps`. The archive proof `of_isEps` makes the following substitutions.

- **Regularity and separation.** The filtration theorem `bdRPlus_filtration_eq_fontaineXi_pow` supplies regularity of $\pi_e$ and completeness for $(\pi_e)$. It identifies $\operatorname{Fil}^n B_{\mathrm{dR}}^+$ with $(\pi_e^n)$ for $n\ge0$. Internally, regularity uses the completion of the localized Witt domain with its nonzero principal kernel generator. For separation `of_isEps` takes the Hausdorff clause of the adic completeness theorem. The condition that $\pi_e^n$ divides $y$ for every $n$ is precisely zero congruence at every power of $(\pi_e)$.
- **Units and nontriviality.** The theta theorem `thetaBdRPlus_surjective_ker_units_equivariant` identifies $\theta_D(y)=0$ with membership in $\operatorname{Fil}^1$ and gives a unit whenever $\theta_D(y)\ne0$. If $\pi_e\nmid y$ then the degree-one filtration identity forces $\theta_D(y)\ne0$. The same identities show that $(\pi_e)$ is the maximal ideal. The unital map to the nonzero field $\mathbb C_\ell$ gives nontriviality of the plus ring. The application in `of_isEps` uses only these two theta clauses, together with the existence of the unital residue map.
- **The specified localization.** By `kerThetaLocalized_eq_span_fontaineXiElement`, $J$ is generated by the image $b$ of $\xi_e$ in $A_{\inf}[1/\ell]$. The map to the completion sends $b$ to $\pi_e$. The bridge `CrisLoc.bdR_away` maps the ideal identity to the completion, where the kernel of the completed Fontaine map is the image ideal of $J$. The image of a principal ideal is generated by the image of its generator, so the lower theorem `BdR.isLocalization_away` applies to $\pi_e$. The monoid in `general` is now the powers of $\pi_e$.

The last step matters for interpreting the formal proof. In the archive, the underlying type `BdR` is defined as the fraction ring of `BdRPlus`. A lower construction uses a principal kernel generator chosen from its own `PFlat` data. It proves power-times-unit factorization from finite order and the theta-unit criterion, proves domainhood by cancellation using regularity in the completion, and supplies the DVR instance. To certify `Away` for the specified $\pi_e$, `BdR.isLocalization_away` uses that instance and the completed kernel identity to get irreducibility of $\pi_e$. It starts with a fraction $a/b'$ in the existing fraction ring, writes the regular denominator $b'$ as a unit times $\pi_e^n$, and absorbs its unit into the numerator. The localization equality axiom follows from the existing fraction-ring injection with exponent zero. This is a lower route to the localization input used by `of_isEps`. The standalone theorem `general` has only the ring and localization hypotheses in its statement. [Lean, read] `CrisLoc.lean:26–28`, `MemAcris0OfFactorialMul.lean:649–654`, `TruncLogEqOfPowEqZero.lean:149–157` and `DeRham.lean:125–130,157–207,222–223,259–270,302–315`.

**The conclusion and its quantifiers.** For every prime $\ell$ the plus ring is a domain, $i$ is injective and $B_{\mathrm{dR}}$ is a field. In addition,
$$
\forall e\in\mathcal O_{\mathbb C_\ell^\flat}\quad
\operatorname{IsEps}(e)\ \Longrightarrow\
\forall x\in B_{\mathrm{dR}}\quad
\exists n\ge0\ \exists y\in B_{\mathrm{dR}}^+
\quad x\,i(\pi_e)^n=i(y).
$$
The proof at line 124 chooses one $e$ to establish the first three claims, then applies `of_isEps` afresh to the arbitrary $e$ of the last claim. For each such fixed $e$ the common-exponent argument applies to any finite family. The Statement theorem `GlobalTheory.T.bdRPlus_isDomain_bdR_isField` forwards the same result. [Lean, read] `BdRPlusIsDomainBdRIsField.lean:102–128` and `BdRPlusIsDomainBdRIsFieldStatement.lean:8–9`.

**Interface with §6.4.30.** The tied equivalence $T.eD$ transports the field assertion to the field slot in `isField_of_tied`. There `frac_dR` can divide by a nonzero period, using the separate fixed-field law `PD.invdR` to obtain a scalar in $K$. In `tied_field` the field assertion again comes through $T.eD$, while injectivity of the crystalline period map comes from the period datum. The canonical norm test `norm_of_ratio` uses the injection $i$ to reflect its equation into $B_{\mathrm{dR}}^+$ after clearing crystalline denominators via the crystalline logarithmic period. The two projections used here are fieldhood and the plus-to-field injection. The fit, the fixed-field theorem, the integral norm criterion and the TensorInj/Regular inputs retain their separate roles. [§6.4.30](#crystalline-ratio-descent) · [§6.4.18](#crystalline-tensor-and-lines)

**Classical context and reading boundary.** Fontaine constructs the completion at the localized theta kernel, states that the completed ring is a DVR, and defines its fraction field. Brinon and Conrad prove regularity in the completion by dividing compatible residues at successive quotient levels and use separation to pass to the discrete valuation ring. The geometric inputs are the algebraic closure and its embedding into the completed valued field, the tilt lift, and the Fontaine kernel calculation. The lower localization bridge also uses its own compatible lift of the prime. The adic inputs include $\ell$-adic completeness of the valuation ring used for the tilt lift and $J$-adic completeness and residue-unit lifting on the plus side. Their precise archive interfaces are recorded in the source register. The model fractions illustrate the abstract argument. [Paper] [Fontaine, Exposé II, §§1.5.1–2 and 1.5.5, pp. 71, 73](https://www.numdam.org/item/AST_1994__223__59_0/) · [Brinon–Conrad, Proposition 4.4.6 and Definition 4.4.7, p. 60](https://math.stanford.edu/~conrad/papers/notes.pdf)

Local author-level R3 [Lean, read] covers the displayed production chain and the specified direct bridges at archive SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The underlying geometry, adic machinery and independent review have the scope recorded in the source register. [Source and declaration map](../sources/SOURCES.md#bdr-field-production-source)

<a id="fitted-local-period-core"></a>

### 6.4.32 Constructing a compatible core for one local period model

**Motivation.** The crystalline ratio in §6.4.30 begins in a local model, while the norm test takes place in the explicit Fontaine rings. The two sides must use the same algebraic scalar and the same crystalline period. The Kummer argument also labels its additive term by a particular tower of roots of unity. We will construct a core for the given model and prove the equalities that allow both arguments to pass between the rings. [Ratio descent](#crystalline-ratio-descent) · [The de Rham field](#bdr-field-production)

#### Two calculations

**Example 1 (descend through an injection).** Take the inclusion $i:\mathbb Q[[s]]\hookrightarrow\mathbb Q((s))$ and send $X$ in $\mathbb Q[X]$ to $1+s$. Every polynomial value lies in the image of $i$, so its preimage defines $g:\mathbb Q[X]\to\mathbb Q[[s]]$. For $a=X+2$ and $b=X^2-X$, the preimages are $3+s$ and $s+s^2$. Their sum is $3+2s+s^2=g(X^2+2)$, and their product is $3s+4s^2+s^3=g(X^3+X^2-2X)$. Constant-term reduction gives $g(h)\bmod s=h(1)$ for every polynomial $h$, and $g(q)=q$ for every rational constant $q$. For a restriction example, send $X$ to $s$ in the map $\mathbb Q[X,X^{-1}]\to\mathbb Q((s))$. Its value on $X^{-1}$ lies outside the plus ring, while its restriction to $\mathbb Q[X]$ factors through $\mathbb Q[[s]]$.

If we delete injectivity, image containment can fail to give even one ring lift. Take $i:\mathbb Z\to\mathbb F_2$ to be reduction and $f:\mathbb F_2\to\mathbb F_2$ the identity. Every value lifts, but a unital lift would take $1+1=0$ to $1+1=2$ in $\mathbb Z$. Even when lifts exist they can differ. For the constant-term map $\mathbb Q[[s]]\to\mathbb Q$, evaluations at $1$ and $1+s$ both lift the evaluation map $\mathbb Q[X]\to\mathbb Q$ at $1$. [Expository]

**Example 2 (read exponents at successive precisions).** In the complex numbers take $\xi_n=\exp(2\pi i/3^n)$ for $n\ge0$. Thus $\xi_0=1$, $\xi_{n+1}^3=\xi_n$, and $\xi_n$ has order $3^n$. For $n\ge1$ the least nonnegative representative of $1/2$ modulo $3^n$ is $a_n=(3^n+1)/2$, since $2a_n=3^n+1$ and $0<a_n<3^n$. The exponents at levels $1,2,3,4$ are $2,5,14,41$. Since $a_{n+1}-a_n=3^n$, we have $(\xi_{n+1}^{a_{n+1}})^3=\xi_n^{a_n}$. Each exponent is prime to $3$, so each power map is an automorphism of the cyclic group.

The unit $1/2+27=55/2$ gives exponents $2,5,14,68$ at the same levels, with $2\cdot68=136\equiv55\bmod81$. At level $4$ the quotient of the two images of $\xi_4$ is $\xi_4^{27}=\xi_1\ne1$. For any $N\ge1$, the units $1/2$ and $1/2+3^N$ give the same power maps through level $N$, while their images of $\xi_{N+1}$ differ by the factor $\xi_1$. Their distance in $\mathbb Q_3$ is $3^{-N}$. Thus agreement through any prescribed finite level leaves distinct $3$-adic exponents possible. These are algebraic examples of transport and residue comparison. [Expository]

#### Definitions and exchange diagram

Fix a prime $\ell$. Write $F=\mathbb Q_\ell$, $\Omega=\overline{\mathbb Q}_\ell$, $G=\operatorname{Gal}(\Omega/F)$, and $U=F^{\mathrm{ur}}\subset\Omega$. The archive defines $U$ by adjoining the roots of unity of positive order prime to $\ell$. For a finite subextension $K$, put $K_0=K\cap U$. Fix one `LocPrime` $P$, one `LocAinf` $AI$ over $P$, and one `LocTied` $T$ over this pair. Write $B=P.R.B$, $D=P.R.BdR$, and let $e_B:B\xrightarrow{\sim}B_{\mathrm{cris}}$ and $e_D:D\xrightarrow{\sim}B_{\mathrm{dR}}$ be the ring equivalences of $T$. Denote the scalar maps by $b_U:U\to B$ and $d_\Omega:\Omega\to D$, the local inclusion by $\iota_B$, the plus-ring injection by $i:B_{\mathrm{dR}}^+\to B_{\mathrm{dR}}$, and the crystalline structure map by $\alpha:A_{\mathrm{cris}}\to B_{\mathrm{cris}}$. [Lean, read] [Definitions and scalar towers](../sources/SOURCES.md#fitted-local-period-core-source)

A `Core` carries a compatible root tower $\zeta$, a tilt element $\varepsilon$, maps $o,j,\iota,u$, a crystalline logarithm $t$, an $F$-algebra endomorphism $\sigma:U\to U$, and a cyclotomic character $\chi:G\to\mathbb Z_\ell^\times$. The map $o$ satisfies `IsSec`. Its residue is $\theta_D(o(x))=x$ via the inclusion of $\Omega$ into $\mathbb C_\ell$, and its value on $z\in\mathbb Z_\ell$ is $a_D^+(z_A(z))$, the image of the Witt integer through $A_{\inf}\to A_{\inf}[1/\ell]\to B_{\mathrm{dR}}^+$. Thus $o$ is a section over the algebraic scalars. The map $j$ satisfies `IsCrisP`. On $A_{\mathrm{cris},0}$ it is the structural map through $A_{\inf}[1/\ell]$. For each $n$ there is an $N$ independent of $x\in A_{\mathrm{cris}}$ such that $\mathrm{ev}_n(\ell^N j(x))$ comes from some element of $A_{\inf}$ in $A_{\inf}[1/\ell]/J^n$, where $J$ is the localized theta kernel `kerP`. [Lean, read] [Core and map predicates](../sources/SOURCES.md#fitted-local-period-core-source)

A fit is a proposition about the core and the fixed $T$. It equates the root tower and tilt element with $P.\zeta_Q$ and $AI.\varepsilon$. The outside squares below express the inclusion and algebraic-scalar parts of the fit. The middle square expresses the crystalline restriction within the core.

$$
\begin{array}{ccc}
 B & \xrightarrow{\iota_B} & D \\
 {\scriptstyle e_B}\downarrow & & \downarrow{\scriptstyle e_D} \\
 B_{\mathrm{cris}} & \xrightarrow{\iota} & B_{\mathrm{dR}}
\end{array}
\qquad
\begin{array}{ccc}
 A_{\mathrm{cris}} & \xrightarrow{\alpha} & B_{\mathrm{cris}} \\
 {\scriptstyle j}\downarrow & & \downarrow{\scriptstyle\iota} \\
 B_{\mathrm{dR}}^+ & \xrightarrow{i} & B_{\mathrm{dR}}
\end{array}
\qquad
\begin{array}{ccc}
 \Omega & \xrightarrow{d_\Omega} & D \\
 {\scriptstyle o}\downarrow & & \downarrow{\scriptstyle e_D} \\
 B_{\mathrm{dR}}^+ & \xrightarrow{i} & B_{\mathrm{dR}}
\end{array}
$$

The fit also identifies $u=e_B\circ b_U$. The triangle $U\xrightarrow{u}B_{\mathrm{cris}}\xrightarrow{\iota}B_{\mathrm{dR}}$ agrees with $U\hookrightarrow\Omega\xrightarrow{o}B_{\mathrm{dR}}^+\xrightarrow{i}B_{\mathrm{dR}}$. The remaining fit equations identify $e_B(P.t_B)=\alpha(t)$, the character values inside $F$, and the two Frobenius values inside $\Omega$ on a scalar from $K_0\subset U$. The archive writes `Core.oD` for $i\circ o$ and `Core.tB` for $\alpha(t)$. [Lean, read] [Core and Fits](../sources/SOURCES.md#fitted-local-period-core-source)

#### Two transport lemmas

**Lemma 1 (lift through an injective ring map).** Let $i:S\to R$ be an injective unital ring homomorphism and $f:A\to R$ a unital ring homomorphism with values in $i(S)$. There is a unique unital ring homomorphism $g:A\to S$ with $i\circ g=f$.

**Proof.** For each $a$ choose $g(a)$ above $f(a)$. Their images show that $g(0)=0$ and $g(1)=1$. Likewise
$$
i(g(a+b))=f(a)+f(b)=i(g(a)+g(b)),
\qquad i(g(ab))=f(a)f(b)=i(g(a)g(b)).
$$
Injectivity reflects the two laws and makes any other lift agree pointwise with $g$. The archive's `exists_lift` constructs the homomorphism. The uniqueness is the same cancellation applied to two choices. [Lean, read] [ExistsFinExt.lean:17–25](../sources/SOURCES.md#fitted-local-period-core-source)

**Lemma 2 (read a scalar in the common period ring).** The map $\iota_B$ is injective and $\iota_B(b_U(c))=d_\Omega(c)$ for $c\in U$. If $\sigma:U\to U$ is an $F$-algebra endomorphism acting on every prime-to-$\ell$ root of unity by the $\ell$-th power, then $P.\varphi_B(b_U(c))=b_U(\sigma(c))$. For every $K$, the map $\sigma_K=(P.PD(K)).\sigma$ and $\sigma$ give the same value in $\Omega$ on each element of $K_0$.

**Proof.** Every $x\in\Omega$ lies in the finite field $F(x)$ by algebraicity. This is `exists_finExt`. For $c\in U$ take such a $K$ containing $c$, so $c\in K_0$. The scalar-commutation law of $(P.PD(K)).\iota$, the scalar towers and `P.PD_ι` give the first equality. For injectivity take one finite extension (the code takes one containing $0$) and use `P.PD_ι` and the datum's injectivity. These arguments are `iota_alg` and `iota_inj`.

For `phi_alg` compare the two $F$-algebra maps on the generators of $U$. If $c^m=1$ with $m>0$ prime to $\ell$, choose $a$ inverse to $\ell$ modulo $m$. The roots $c^{a^k}$ stay $m$-torsion, have absolute value $1$, and taking $\ell$-th powers steps down the tower. Their reductions give the tilt lift $c^\flat$ of `exists_isTiltOf`. Its Teichmüller element maps to $b_U(c)$ by `AI.ιA_teich`. By `AI.ιA_φ` and the Witt Frobenius formula,
$$
 P.\varphi_B(b_U(c))=AI.\iota_A([(c^\flat)^\ell])=b_U(c)^\ell=b_U(\sigma(c)).
$$
Agreement on the generators gives equality on $U$.

For `sigma_eq`, let $x\in K_0$ and $c\in U$ have the same value in $\Omega$. Thus $c=x_U$, where $x_U$ is the image of $x$ in $U$. The scalar map from $K_0$ to $B$ factors through $b_U$. The laws `φ_K₀` of $P.PD(K)$ and `P.PD_φ` give
$$
 b_U((\sigma_K(x))_U)=P.\varphi_B(b_U(c))=b_U(\sigma(c)).
$$
The target $B$ is nonzero because the injection $AI.\iota_A$ sends the distinct Witt elements $0,1$ to $0,1$. A unital map from a field to a nonzero ring is injective, since its kernel is a proper ideal of the field. Cancel $b_U$ and take underlying values in $\Omega$. Both Frobenius values were read from the same element of the local crystalline ring. [Lean, read] [ExistsFinExt.lean:45–89 and direct inputs](../sources/SOURCES.md#fitted-local-period-core-source)

#### Theorem (existence of a fitted core)

For every prime $\ell$ and every fixed $P,AI,T$ above there is a core $C$ satisfying `Fits T C`. The construction uses the plus-ring injection, the crystalline restriction with its evaluation bounds, the existence and comparison of the crystalline logarithm, de Rham logarithm uniqueness, and the existence of the two scalar operators specified below.

**Proof.** Apply Lemma 1 with $f=e_D\circ d_\Omega$ and the injection $i$ from §6.4.31. For each $x$, `T.om` supplies $y\in B_{\mathrm{dR}}^+$ with $i(y)=f(x)$ and $\theta_D(y)=x$ in $\mathbb C_\ell$. The lift $o$ has $i(o(x))=f(x)$, so $o(x)=y$. For $z\in\mathbb Z_\ell$, use the scalar tower through $F$ and `T.zD` to get $i(o(z))=z_D(z)$, where $o(z)$ uses the image of $z$ in $\Omega$. The identity `RingIface.zD_eq_alg` gives $z_D(z)=i(a_D^+(z_A(z)))$. Injectivity gives the desired normalization. This proves `IsSec` and the rightmost square. [Lean, read] [ExistsFinExt.lean:140–150](../sources/SOURCES.md#fitted-local-period-core-source)

Define $\iota=e_D\circ\iota_B\circ e_B^{-1}$. The left square follows by applying this definition to $e_B(b)$. The hypothesis `T.incl` is `IsCrisDR` for exactly this $\iota$. It specifies the map on $A_{\mathrm{cris},0}$ and at every evaluation level gives plus-ring preimages of $\iota(\alpha(x))$ with the uniform $\ell^N$ bound. In particular the level-zero condition gives plus-ring preimages for all $x$. The theorem `CrisIncl.exists_restrict` factors $\iota\circ\alpha$ along $i$ by an injective-image argument. Uniqueness of the preimages gives the prescribed map on $A_{\mathrm{cris},0}$ and preserves the bound at each level, even when the witnesses in `IsCrisDR` were chosen separately. This gives $j$ with `IsCrisP` and proves the middle square. Set $u=e_B\circ b_U$. By Lemma 2,
$$
 \iota(u(c))=e_D(\iota_B(b_U(c)))=e_D(d_\Omega(c))=i(o(c)).
$$
This gives the triangle. [Lean, read] [ExistsFinExt.lean:151–158, 169–174 and the restriction bridge](../sources/SOURCES.md#fitted-local-period-core-source)

**The root tower.** Use $\zeta=P.\zeta_Q$ and $\varepsilon=AI.\varepsilon$. For every $m$, `rootT` takes the untilt after $m$ inverse Frobenius shifts. The $n$-th coordinate of the shifted tilt is the reduction of $AI.\zeta(m+n)$ by `zeta_coeff_root_iterate` and `AI.ε_coeff`. This compatible tail satisfies
$$
 AI.\zeta(m+n)^{\ell^n}=AI.\zeta(m)
$$
by induction in $n$. The [complete-ring lifting property](#perfection-teichmuller-limit) `Perfection.teichmuller_spec` identifies the untilt with $AI.\zeta(m)$. Now `AI.ζ_eq` identifies its value in $\mathbb C_\ell$ with $\zeta(m)$. This proves `eps_root`. At $m=0$ it gives $\varepsilon^\sharp=1$ since $\zeta(0)=1$ and the integral ring embeds in $\mathbb C_\ell$. The step relation and $\zeta(1)\ne1$ are properties of the given $P$. [Lean, read] [ExistsFinExt.lean:29–38, 159–162](../sources/SOURCES.md#fitted-local-period-core-source)

**Frobenius and the character.** Take $\sigma$ from `exists_frobenius_Kur` with the prime-to-$\ell$ power law of Lemma 2. The existence theorem restricts an ambient lift of arithmetic Frobenius. It preserves the field generated by prime-to-$\ell$ roots because it sends each of those roots to its $\ell$-th power. This supplies `Core.σ_root`, and Lemma 2 gives `Fits.σ` for every $K$. Take $\chi$ from `exists_cyclotomicChar`. For roots whose order divides $\ell^n$, its power law uses the least nonnegative representative of $\chi(g)\bmod\ell^n$.

Fix $g$. For each $n\ge1$, iteration gives $\zeta(n)^{\ell^n}=1$ and $\zeta(n)^{\ell^{n-1}}=\zeta(1)\ne1$. The order divides $\ell^n$ and cannot divide $\ell^{n-1}$, hence is exactly $\ell^n$. This is `zeta_prim`. Write $r_n$ for the least nonnegative representative of $\chi(g)\bmod\ell^n$. The local law `P.χQ_cyc` gives a natural number $a_n$ with
$$
 g(\zeta(n))=\zeta(n)^{a_n},
 \qquad |P.\chi_Q(g)-a_n|_\ell\le\ell^{-n}.
$$
The canonical law gives $g(\zeta(n))=\zeta(n)^{r_n}$. The exact order implies $a_n\equiv r_n\bmod\ell^n$. The kernel of reduction on $\mathbb Z_\ell$ is $\ell^n\mathbb Z_\ell$, so $|a_n-\chi(g)|_\ell\le\ell^{-n}$. By the ultrametric inequality,
$$
 |P.\chi_Q(g)-\chi(g)|_\ell\le\ell^{-n}
 \qquad\text{for every }n\ge1.
$$
Since $\ell>1$, a positive distance exceeds $\ell^{-n}$ for sufficiently large $n$. Thus the two values in $F$ are equal. The approximants $a_n$ may be chosen separately at each level. It is the bound against the same two values at all levels that gives `chi_eq`. This also identifies the local value with the image of a unit of $\mathbb Z_\ell$. [Lean, read] [ExistsFinExt.lean:76–132, 164–165, 172](../sources/SOURCES.md#fitted-local-period-core-source)

**The period.** Put $\mu=[\varepsilon]-1$. The predicate `IsLogA` means that at each precision $\ell^r$, all sufficiently long logarithm truncations $s_n$ from $A_{\mathrm{cris},0}$ represent $t$ modulo $\ell^r A_{\mathrm{cris}}$. In the definition their formula in $A_{\inf}[1/\ell]$ is
$$
 n!s_n=\sum_{k=0}^{n-1}(-1)^k\frac{n!}{k+1}\mu^{k+1}.
$$
By $\varepsilon^\sharp=1$, `exists_isLogA` supplies $t\in A_{\mathrm{cris}}$ with this predicate. The theorem also supplies a unit factor multiplying the image of $\mu$. The fit uses the existence and log predicate.

The last clause of `LogFun.log_fun` gives `Per.IsLog` for $j(t)$ in $B_{\mathrm{dR}}^+$ using `IsCrisP j`. The comparison proof uses the factorial-truncated sum, the uniform approximation theorem for $j$, and the membership of $\mu$ in the localized theta kernel $J$. The coefficients $1/(k+1)$ are available in $A_{\inf}[1/\ell]$. Modulo $J^n$, longer partial sums agree with the length-$n$ sum because the extra terms contain at least $n$ factors of $\mu$. The approximation theorem identifies this residue with $\mathrm{ev}_n(j(t))$ using the $\ell$-adic approximation in `IsLogA`. The theorem `CrisIncl.isLog_of_partial` then identifies the de Rham logarithm. These are the named supplies for passing between the two completions.

The input `T.t` gives another plus-ring logarithm $y$ for the same $\varepsilon$, with $e_D(\iota_B(P.t_B))=i(y)$. Apply `isLog_unique`, which invokes `CrisIncl.log_unique`, to get $y=j(t)$. Both log predicates identify their value with the same completed-ring log of the image of $[\varepsilon]$, which has residue $1$. Therefore
$$
 e_D(\iota_B(P.t_B))=i(y)=i(j(t))=\iota(\alpha(t))
 =e_D(\iota_B(e_B^{-1}(\alpha(t)))).
$$
Cancel $e_D$, then $\iota_B$ by Lemma 2, and apply $e_B$. This proves $e_B(P.t_B)=\alpha(t)$. The first clause of `LogFun.log_fun` gives a separate uniqueness statement in $A_{\mathrm{cris}}$. At precision $\ell^r$, take a truncation long enough for both candidates. Its factorial formula determines it uniquely in $A_{\inf}[1/\ell]$, where the factorial is invertible. The candidates therefore differ by an element of $\ell^r A_{\mathrm{cris}}$ for every $r$. The separation used by `Model.isLogA_unique` makes them equal. The period comparison uses the uniqueness in the plus ring followed by reflection back to $B$. With these maps and elements we obtain the core and all eight fit equations. [Lean, read] [ExistsFinExt.lean:40–43, 159–181 and log supplies](../sources/SOURCES.md#fitted-local-period-core-source)

#### Remarks on the consumers and the proof boundary

**The Kummer term.** In `StLat.kummer_not_frac`, the additive log identity uses `hC.ζ` to identify the root system defining the local Kummer coefficient $\kappa_P(g)\in\mathbb Z_\ell$. Its crystalline term is transported by the fitted square:
$$
 e_D(\iota_B(\kappa_P(g)\,P.t_B))
   =i\bigl(j(a_A(z_A(\kappa_P(g)))\,t)\bigr).
$$
Here $a_A:A_{\inf}\to A_{\mathrm{cris}}$ is the structure map, and the left side uses scalar multiplication via $F$. The equality uses `Fits.ι`, `T.zB`, `Fits.t`, `Core.ι_j`, and `RingIface.zB_alg`. It lets the proof pull the additive log identity back through $e_D$ using `T.actD`, then translate the local fraction equation for the obstruction `StLat.not_frac`. The additive log identity and the fraction obstruction have their own hypotheses and proofs. [Lean, read] [KummerNotFrac.lean:75–103, 129–136](../sources/SOURCES.md#fitted-local-period-core-source)

**The crystalline ratio.** In `mem_Kur_of_ratio`, the local equation $\iota_B(a')=d_\Omega(y)\iota_B(b')$ for an element $y$ of the simple extension becomes
$$
 \iota(e_B(a'))=o_D(y)\,\iota(e_B(b')),\qquad o_D=i\circ o.
$$
Apply $e_D$ and rewrite using `Fits.ι` and `Fits.o`. The equivalence $e_B$ preserves the nonzero denominator, so this is the input to `norm_of_ratio` for the same $y$. The rest of the descent uses the norm and unramified criterion of §6.4.30. [Lean, read] [MemMaxUnramifiedOfCrystallineRatio.lean:79–94](../sources/SOURCES.md#fitted-local-period-core-source) · [Ratio descent](#crystalline-ratio-descent)

**Classical context and reading scope.** Fontaine describes the compatible roots and their logarithm in Exposé II, §1.5.4, p. 72, and the crystalline embeddings in §§4.1.2–4.1.3, pp. 83–84. Brinon–Conrad describe the all-level cyclotomic character in §1.1, p. 5, the lifting of algebraic scalars in Lemma 4.4.10, pp. 62–63, and the crystalline logarithm in Proposition 9.1.3, p. 130. The direct reading of `ExistsFinExt.lean` and the specified bridges has author-level local R3 status at the archive and Mathlib pins in the source register. The underlying supplies have the individual boundaries recorded there. Independent review, compiled `Main` reachability and Lean kernel replay for this module remain open. [Paper] [Fontaine](https://www.numdam.org/item/AST_1994__223__59_0/) · [Brinon–Conrad](https://math.stanford.edu/~conrad/papers/notes.pdf) · [Pinned source map](../sources/SOURCES.md#fitted-local-period-core-source)

<a id="integral-crystalline-logarithm"></a>

### 6.4.33 Why the integral crystalline logarithm is μ times a unit

#### Motivation

The fitted core in §6.4.32 needs a crystalline logarithm of the given tilt element $e=AI.\varepsilon$. Formally the logarithm is $\mu$ times a series beginning with $1$, where $\mu=[e]-1$. Two issues arise in the crystalline ring. The coefficient of $\mu^k$ in the remaining series has denominator $k+1$, which may be divisible by $\ell$. Also, a series beginning with $1$ can sum to a nonunit. The archive first constructs the divided coefficients in the crystalline envelope. A single bound controls every later truncation at a prescribed precision, and the higher terms lie in a radical that makes the sum a unit. [Fitted core](#fitted-local-period-core) · [Pinned declarations](../sources/SOURCES.md#integral-crystalline-logarithm-source)

#### Two hand calculations

Use the model $D_\ell=\mathbb Z_\ell[\pi]$ with $\pi^E=\ell$, where $E=\ell(\ell-1)$ and $\pi$ is a root of the Eisenstein polynomial $X^E-\ell$. This is a complete DVR with $v_\pi(\pi)=1$ and $v_\pi(\ell)=E$. One can see the valuation directly in the integral basis $1,\pi,\ldots,\pi^{E-1}$. The nonzero terms $a_i\pi^i$ have distinct orders $E v_\ell(a_i)+i$. An element of smallest order $s$ factors as $\pi^s$ times an element nonzero modulo $\pi$. Such an element is a unit by the geometric series, since $D_\ell$ is finite free over $\mathbb Z_\ell$ and the $\pi$-adic and $\ell$-adic filtrations are cofinal. Take $m=\pi^{\ell+1}$ and $w=\pi^{\ell-1}$. Then $\ell w=m^{\ell-1}$ and $w^\ell=\ell$. These complete DVRs are formal models of the coefficient lemma. The period-ring specialization uses the separate divided-power input in Lemma 3. [Expository]

In either model write $k+1=\ell^v a$ with $\ell\nmid a$. The signed coefficient is $d_k=(-1)^k\pi^{(\ell+1)k-Ev}/a$ and its exact order is $(\ell+1)k-Ev$. Division by $a$ means multiplication by its inverse in $\mathbb Z_\ell$. The proofs below construct the coefficients and supply the uniform cutoff $N(r)=r\ell(\ell-1)$. Here the bound $\ell^{\lfloor k/E\rfloor}\mid d_k$ also follows directly: with $q=\lfloor k/(\ell-1)\rfloor$, $s=k\bmod(\ell-1)$ and $v\le q$, the order is
$$
E(q-v)+(\ell+1)s+(\ell-1)q\ \ge\ E\lfloor q/\ell\rfloor.
$$

**Example A ($\ell=2$, precision $2^3=\pi^6$).** Here $m=\pi^3$, $w=\pi$, and $N(3)=6$. The first six entries, including their residues, are as follows.

| $k$ | $k+1=2^v a$ | $d_k$ | $v_\pi(d_k)$ | $d_k\bmod\pi^6$ |
|---|---:|---:|---:|---:|
| 0 | $1$ | $1$ | $0$ | $1$ |
| 1 | $2$ | $-\pi$ | $1$ | $-\pi$ |
| 2 | $3$ | $\pi^6/3$ | $6$ | $0$ |
| 3 | $4$ | $-\pi^5$ | $5$ | $-\pi^5$ |
| 4 | $5$ | $\pi^{12}/5$ | $12$ | $0$ |
| 5 | $2\cdot3$ | $-\pi^{13}/3$ | $13$ | $0$ |

For each $k\ge6$, the bound gives $v_\pi(d_k)\ge2\lfloor k/2\rfloor\ge6$. Thus for **every** $n\ge6$ the remainder from length $6$ to length $n$ is $\sum_{k=6}^{n-1}\pi^6(d_k/\pi^6)$, with every parenthesized quotient in $D_2$. The sum $u$ is $1-\pi-\pi^5\bmod\pi^6$. The truncations multiplied by $m$ give $t\equiv\pi^3-\pi^4-\pi^8\bmod\pi^9$. The last nonzero coefficient modulo $2^3$ occurs at $k=3$, so the smallest stable truncation length at this precision is $4$. The noninitial term at $k=1$ survives modulo $2$ but vanishes modulo $\pi$.

**Example B ($\ell=3$, precision $3=\pi^6$).** Here $m=\pi^4$, $w=\pi^2$, and $N(1)=6$. The first six entries are as follows.

| $k$ | $k+1=3^v a$ | $d_k$ | $v_\pi(d_k)$ | $d_k\bmod\pi^6$ |
|---|---:|---:|---:|---:|
| 0 | $1$ | $1$ | $0$ | $1$ |
| 1 | $2$ | $-\pi^4/2$ | $4$ | $\pi^4$ |
| 2 | $3$ | $\pi^2$ | $2$ | $\pi^2$ |
| 3 | $4$ | $-\pi^{12}/4$ | $12$ | $0$ |
| 4 | $5$ | $\pi^{16}/5$ | $16$ | $0$ |
| 5 | $3\cdot2$ | $-\pi^{14}/2$ | $14$ | $0$ |

The residue of $-1/2$ is $1\bmod3$. For each $k\ge6$, the bound gives $v_\pi(d_k)\ge6\lfloor k/6\rfloor\ge6$. For every $n\ge6$, the remainder is $\sum_{k=6}^{n-1}\pi^6(d_k/\pi^6)$ with the quotients in $D_3$. Hence $u\equiv1+\pi^2+\pi^4\bmod\pi^6$ and $t\equiv\pi^4+\pi^6+\pi^8\bmod\pi^{10}$. The last nonzero coefficient modulo $3$ occurs at $k=2$, giving smallest stable length $3$. In both examples $u\equiv1\bmod\pi$ makes $u$ a unit. The first coefficient after $1$ can have higher order than a later one, as the indices $1$ and $2$ show at $\ell=3$. For any $r$ in either model, each $k\ge N(r)$ has order at least $Er$, so the same termwise argument controls every longer truncation modulo $\ell^r$. [Expository]

#### Rings and the predicate

Fix a prime $\ell$. Put $L=A_{\inf}[1/\ell]$, $R=A_{\mathrm{cris},0}$ and $A=A_{\mathrm{cris}}$. Here $R$ is the crystalline subalgebra of $L$, and $A$ is its $\ell$-adic completion. Write $a_0:A_{\inf}\to R$, $f:R\to A$, and $a_A=f\circ a_0$. For an element $e$ of the tilt with $e^\sharp=1$, put $\mu(e)=[e]-1\in A_{\inf}$, $m=a_0(\mu(e))$, and let $\mu_L$ be the image in $L$. The predicate `IsLogA e t` requires that for every $r\ge0$ there exists $N$ such that for every $n\ge N$ there exist $s\in R$ and $z\in A$ with
$$
n!\,s=\sum_{k=0}^{n-1}(-1)^k\left(\frac{n!}{k+1}\right)\mu_L^{k+1}\quad\text{in }L,\qquad
t-f(s)=\ell^r z\quad\text{in }A.
$$
In the first formula $s$ is viewed in $L$, and $n!/(k+1)$ is the natural-number quotient. The formula involves a witness in $R$ and a residue of one element $t$ in $A$ at every precision. [Lean, read] [IsCrisP.lean:21, 30–35 and the structural maps](../sources/SOURCES.md#integral-crystalline-logarithm-source)

#### Lemma 1. Integral coefficients and their budget

Let $R$ be any commutative ring in which every natural number prime to $\ell$ maps to a unit. Assume $m,w\in R$ satisfy $\ell w=m^{\ell-1}$ and $\ell\mid w^\ell$ in $R$. For every $k\ge0$ there is a $c_k\in R$ such that
$$
(k+1)c_k=m^k,\qquad
\ell^{\lfloor\lfloor k/(\ell-1)\rfloor/\ell\rfloor}\mid c_k,\qquad
k>0\ \Longrightarrow\ c_k\in\sqrt{\ell R}.
$$

**Proof.** First, $(\ell-1)v+1\le\ell^v$ for $\ell\ge1$ and $v\ge0$. Write $d=\ell-1$. The zeroth case is equality. Multiplying the inductive lower bound by $1+d$ gives $1+(v+1)d+vd^2$, at least $1+(v+1)d$. This is `mul_pred_lt_pow`, whose conclusion is weak inequality.

Factor $k+1=\ell^v a$, with $\ell\nmid a$ and $a\ge1$. Since $1+v(\ell-1)\le\ell^v\le k+1$, we have $v\le q$ for $q=\lfloor k/(\ell-1)\rfloor$. Set $s=k\bmod(\ell-1)$ and take $b=a^{-1}$ in $R$. Define
$$
c_k=b\,\ell^{q-v}m^s w^q.
$$
Multiplying by $k+1$ gives $\ell^q w^q m^s=m^{q(\ell-1)+s}=m^k$. Write $w^\ell=\ell h$ in $R$. If $q=\ell j+i$ with $0\le i<\ell$, then $w^q=\ell^j h^j w^i$. This gives the asserted power of $\ell$, with the unused $\ell^{q-v}$ also available. Finally, $m^{\ell-1}\in\ell R$ and $w^\ell\in\ell R$, so both $m$ and $w$ belong to $\sqrt{\ell R}$. For $k>0$, either $q>0$ and $w^q$ lies in that ideal, or $q=0$ and $s=k>0$, so $m^s$ lies in it. For $k=0$ the equation gives $c_0=1$. This construction uses products and a unit inverse in $R$ and works with zero divisors. [Lean, read] [mul_pred_lt_pow and exists_term](../sources/SOURCES.md#integral-crystalline-logarithm-source)

| Input | Budget inside the ring | Use |
|---|---|---|
| $k+1=\ell^v a$ | Invert $a$ in $R$. The inequality $v\le q$ allows $\ell^v$ to be paid by the $q$ copies of $\ell$ in $(\ell w)^q$. | Construct $c_k$ in $R$. |
| $w^\ell=\ell h$ | Even after paying the denominator, blocks of $\ell$ copies of $w$ give at least $\ell^{\lfloor q/\ell\rfloor}$ in $c_k$. | Uniform cutoff $N(r)=r\ell(\ell-1)$. |
| $\ell w=m^{\ell-1}$ and $\ell\mid w^\ell$ | For $k>0$ a positive power of $m$ or $w$ puts $c_k$ in $\sqrt{\ell R}$. | The noninitial part of a finite truncation maps into $\sqrt{\ell A}$. |
| $0\le k<n$ | $k+1\mid n!$ in $\mathbb N$. | Identify the integral truncation by a factorial equation in $L$. |

#### Lemma 2. One sum and a unit

Let $A$ be a commutative ring with $p$-adic completeness in the sense of `IsAdicComplete (Ideal.span {p}) A`, for an element $p\in A$. Suppose $N:\mathbb N\to\mathbb N$ is monotone and $p^r\mid d_k$ whenever $k\ge N(r)$. Then there is one $u\in A$ such that $p^r\mid u-\sum_{k<n}d_k$ for all $r$ and all $n\ge N(r)$. In particular, for the hypotheses of Lemma 1 and a unital ring map $f:R\to A$ with $A$ $\ell$-adically complete, take $p=\ell$ and $d_k=f((-1)^k c_k)$. The resulting $u$ is a unit.

**Proof.** Write $S_n=\sum_{k<n}d_k$. For $n\ge N(r)$ the difference $S_n-S_{N(r)}$ is a finite sum with indices $N(r)\le k<n$, so it lies in $p^r A$. The sequence $S_{N(r)}\bmod p^r$ is compatible. Indeed, if $r'\ge r$, then $N(r')\ge N(r)$ and $S_{N(r')}-S_{N(r)}\in p^r A$. The precomplete part of `IsAdicComplete` lifts these residues together to $u$ with $u-S_{N(r)}\in p^r A$ for every $r$. Subtract $S_n-S_{N(r)}$ to conclude. This is `exists_sum`. Adic separation, also part of `IsAdicComplete`, implies that any two such sums for the same sequence agree, by taking a common sufficiently long truncation at every precision. [Lean, read] [exists_sum and Mathlib's completeness interface](../sources/SOURCES.md#integral-crystalline-logarithm-source)

For the coefficients of Lemma 1, put $N(r)=r\ell(\ell-1)$. For every $k\ge N(r)$,
$$
r\le\lfloor\lfloor k/(\ell-1)\rfloor/\ell\rfloor.
$$
Thus $d_k\in\ell^r A$ because $f$ preserves products and natural-number casts. This is one cutoff for all omitted terms and all longer truncations. To test $u$, take $n=N(1)+1$ as in `exists_unit`. Then $u-S_n\in\ell A$. The initial term is $d_0=1$. For $1\le k<n$, a power of $c_k$ belongs to $\ell R$, so a power of its signed image belongs to $\ell A$. Their finite sum belongs to $\sqrt{\ell A}$. It follows that
$$
u-1=(u-S_n)+\sum_{1\le k<n}d_k\in\sqrt{\ell A}.
$$
The ideal $\ell A$ lies in the Jacobson radical $J(A)$ by adic completeness. Equivalently, for $x\in\ell A$ and $y\in A$, the geometric sum for $xy$ gives an inverse of $1-xy$. Indeed, a finite geometric sum times $1-xy$ is $1-(xy)^n$, and $(xy)^n\in\ell^n A$ forces the product of the limiting sum and $1-xy$ to be $1$ by separation. Since $J(A)$ is the intersection of maximal ideals, it is radical and $\sqrt{\ell A}\subseteq J(A)$. Therefore $u$ reduces to $1$ modulo every maximal ideal and is a unit. The radical argument only needs a finite truncation at this step. [Lean, read] [exists_unit and the Jacobson lemmas](../sources/SOURCES.md#integral-crystalline-logarithm-source)

#### The divided-power input for the actual crystalline envelope

**Lemma 3.** For every $e$ with $e^\sharp=1$, the divided-power envelope supplies a $w\in R$ with $\ell w=\mu_L^{\ell-1}$ in $L$ and $\ell\mid w^\ell$ in $R$. The first equality reflects to $\ell w=m^{\ell-1}$ in $R$ by the inclusion $R\hookrightarrow L$. This is the precise scope of `exists_teichmullerTiltMinusOne_pow_div_envelope`.

**Proof.** First suppose $(\varphi^{-1}e)^\sharp\ne1$, where $\varphi$ is the tilt Frobenius. Put $x=[\varphi^{-1}e]$ and $\eta=\sum_{i=0}^{\ell-1}x^i$. By multiplicativity $x^\ell=[e]$, and $\mu(e)=(x-1)\eta$. Fontaine evaluation sends $\mu(e)$ to zero and $x-1$ to a nonzero element of the integral domain $\mathcal O_{\mathbb C_\ell}$, so $\theta(\eta)=0$.

In $\mathbb Z[X]$, put $Y=X-1$. The binomial theorem gives $X^\ell-1=Y^\ell+\ell Y b$ for some polynomial $b$. The geometric identity and cancellation of $Y$ give $\sum_{i<\ell}X^i=Y^{\ell-1}+\ell b$. Consequently $(X^\ell-1)^{\ell-1}$ and $(\sum_{i<\ell}X^i)^\ell$ both reduce to $Y^{\ell(\ell-1)}$ modulo $\ell$. Evaluate at $x$ to obtain
$$
\mu(e)^{\ell-1}=\eta^\ell+\ell z,\qquad z\in A_{\inf}.
$$
Applying $\theta$ and cancelling $\ell$ in $\mathcal O_{\mathbb C_\ell}$ shows $\theta(z)=0$.

The divided-power interface places $\gamma_\ell(\eta)$, $\gamma_{\ell^2}(\eta)$ and $\gamma_\ell(z)$ in $R$. For any such kernel element $y$, the interface characterizes $\gamma_b(y)$ by $b!\gamma_b(y)=y^b$ after mapping to $L$. With the images understood, set
$$
a=(\ell-1)!\gamma_\ell(\eta),\qquad w=a+a_0(z).
$$
Then $\ell w=\eta^\ell+\ell z=\mu_L^{\ell-1}$ in $L$. To show $\ell\mid a^\ell$ in $R$, let $B$ count partitions of $\ell^2$ labels into $\ell$ unlabeled blocks each of size $\ell$. Ordering the labels and then forgetting the orders within blocks and among blocks gives $(\ell^2)!=B(\ell!)^\ell\ell!$. Multiplying $\gamma_\ell(\eta)^\ell$ by $(\ell!)^\ell$ gives $\eta^{\ell^2}$ in $L$. Using the factorial identity and cancelling the unit $(\ell!)^\ell$ in $L$ gives
$$
\gamma_\ell(\eta)^\ell=B\,\ell!\,\gamma_{\ell^2}(\eta).
$$
Both sides are in $R$, so this is also an equality there. It provides the needed factor $\ell$ in $a^\ell$. Likewise $a_0(z)^\ell=\ell!\gamma_\ell(z)$ in $R$ gives the factor in that power. All mixed binomial coefficients in $(a+a_0(z))^\ell$ are divisible by $\ell$, proving $\ell\mid w^\ell$ in $R$.

For the general case, if some inverse Frobenius shift has untilt different from $1$, use the first such shift. The preceding shift has untilt $1$ and satisfies the case just proved. At each step back toward $e$, the geometric identity $\mu(e')=\xi(e')\,\mu(\varphi^{-1}e')$ holds with $\xi(e')=\sum_{i<\ell}[\varphi^{-1}e']^i$. Multiply the witness for $\varphi^{-1}e'$ by $a_0(\xi(e')^{\ell-1})$. This gives the required equation at $e'$ and preserves divisibility of its $\ell$-th power. The source implements this by induction on the length of a shift with untilt different from $1$. If all inverse shifts have untilt $1$, all tilt coordinates are $1$: the zeroth coordinate is the reduction of the untilt, and the zeroth coordinate of the $j$-th shift is the $j$-th coordinate of $e$. Thus $e=1$, $\mu(e)=0$, and $w=0$ works. [Lean, read] [The envelope producer and its divided-power and tilt inputs](../sources/SOURCES.md#integral-crystalline-logarithm-source)

#### Theorem. Existence of the integral logarithm with a unit factor

For every prime $\ell$ and every $e$ in the tilt with $e^\sharp=1$, under the fixed crystalline-ring interfaces above, there exist $t,u\in A_{\mathrm{cris}}$ such that
$$
\operatorname{IsLogA}(e,t),\qquad u\in A_{\mathrm{cris}}^\times,\qquad t=a_A(\mu(e))\,u.
$$
The construction has one sequence $s_n\in A_{\mathrm{cris},0}$ witnessing the factorial identities, with $t-f(s_n)\in\ell^r A_{\mathrm{cris}}$ for all $r\ge0$ and all $n\ge r\ell(\ell-1)$.

**Proof.** The prime-to-$\ell$ integers are units in $\mathbb Z_\ell$ by the norm criterion, and the map $\mathbb Z_\ell\xrightarrow{z_A}A_{\inf}\xrightarrow{a_0}R$ carries them to units. The first projection of `acris_basic` supplies $\ell$-adic completeness of $A$. Use Lemma 3 for $w$, and Lemmas 1 and 2 for $c_k$ and the one unit $u$. Set
$$
s_n=m\sum_{k<n}(-1)^k c_k\in R,\qquad t=f(m)u.
$$
For each $k<n$ we have $k+1\mid n!$. The equality
$$
n!\,m(-1)^k c_k=(-1)^k\left(\frac{n!}{k+1}\right)m^{k+1}
$$
holds in $R$ by $(k+1)c_k=m^k$. Sum and apply the inclusion into $L$ to get the first clause of `IsLogA`. If $u-f(\sum_{k<n}(-1)^k c_k)=\ell^r z$, multiplication by $f(m)$ gives
$$
t-f(s_n)=\ell^r f(m)z.
$$
This is the second clause with witness $f(m)z$. The scalar tower identifies $f(m)=a_A(\mu(e))$. The coefficients and truncations were constructed in the envelope, and the two equalities use the very same truncations and the same sum. In the case $e=1$, the construction gives $t=0$, and the unit can be taken to be $1$. [Lean, read] [isUnit_nat_acris0, algebraMap_acris, factorial_mul_sum and exists_isLogA](../sources/SOURCES.md#integral-crystalline-logarithm-source)

#### Remarks, failure cases and consumers

**Convergence alone allows a nonunit.** In $R=A=\mathbb Z_2$ with $m=-2$, the equation $2w=m$ holds for $w=-1$. The condition $2\mid w^2$ fails. The signed coefficients are $d_k=2^k/(k+1)$, where the odd part of the denominator is inverted after cancelling its power of $2$. For $k\ge2$, $k+1<2^k$ by induction, so $v_2(k+1)<k$ and each $d_k$ lies in $2\mathbb Z_2$. More generally $v_2(k+1)\le(k+1)/2$ when the valuation is positive, since $2^v\ge2v$ for $v\ge1$. Thus $v_2(d_k)\ge(k-1)/2$ and every term with $k\ge2r+1$ vanishes modulo $2^r$. But $d_0=d_1=1$, so $u\equiv0\bmod2$. This deletes the $w^\ell$ condition while retaining integrality and convergence. [Expository]

**Radical membership alone gives no sum.** For the abstract sum lemma take the complete ring $\mathbb Z_\ell[\delta]/(\delta^2)$ and set $d_0=1$, $d_k=\delta$ for $k\ge1$. Every higher term belongs to $\sqrt{\ell A}$, with square zero. Yet $\delta$ is nonzero modulo $\ell$, and the difference between any two consecutive positive-length truncations is $\delta$. No common residue modulo $\ell$ can agree with every sufficiently long truncation. This example tests the uniform tail input to `exists_sum`. [Expository]

**The same local model.** In §6.4.32 fix the original $P,AI,T$. At `ExistsFinExt.lean:159–163` the inherited root comparison gives $(AI.\varepsilon)^\sharp=1$. The actual call takes $e=AI.\varepsilon$ and records the returned `IsLogA` as the field `Core.t_log` for exactly this $t$. The symbol $u$ above is a crystalline unit. The separately named `Core.u` is the scalar map from the unramified extension. The existing fit compares this $t$ via $j$ with the logarithm of the same tilt in `T.t`, and identifies its crystalline image with $T.e_B(P.t_B)$. [Lean, read] [The inherited fit](#fitted-local-period-core) · [Calls and fields](../sources/SOURCES.md#integral-crystalline-logarithm-source)

| Actual consumer | Data it uses |
|---|---|
| `FitsEx.exists_fits` | This $t$ and `IsLogA` for $AI.\varepsilon$. The call discards the unit and the factorization. |
| `core_t_unit_fil` | The public statement wrapper gives $t$, its logarithm predicate and the unit factor. Crystalline log uniqueness identifies $t=C.t$. The factorization is then used in the separate crystalline unit and de Rham filtration arguments. |
| `BcrisEqAcrisLocalizationPeriodT.lean`, `l_dvd` and `mu_dvd_pt` | `l_dvd` uses the factorization and the envelope equation to show $\ell\mid C.t^{\ell-1}$. `mu_dvd_pt` uses the logarithm witness and the unit factor along with the named eigenline and localization inputs. |

**Classical sources and scope.** Fontaine treats the compatible-root logarithm in Exposé II, §1.5.4, p. 72, gives the completed divided-power description and the integral logarithm in §§2.3.3–2.3.4, pp. 78–79, and discusses the crystalline expansions in §4.1.2, p. 83. Brinon–Conrad, §9.1, Proposition 9.1.3, p. 130, prove crystalline integrality for the compatible-root period by rewriting the logarithm in the divided-power expansion and using the coefficients $(n-1)!$. The integer-coefficient construction, uniform cutoff and unit argument here follow the cited A2 production bodies. The underlying period-ring instances, the Mathlib construction of adic completion, and the downstream de Rham comparison retain the boundaries in the source register. The local R3 records reading of the listed proof bodies. Independent review of this subsection, compiled `Main` reachability and Lean kernel replay remain open. [Paper] [Fontaine](https://www.numdam.org/item/AST_1994__223__59_0/) · [Brinon–Conrad](https://math.stanford.edu/~conrad/papers/notes.pdf) · [Source register](../sources/SOURCES.md#integral-crystalline-logarithm-source)

<a id="bdr-fixed-field"></a>

### 6.4.34 From residue invariants and Tate-twist vanishing to the fixed field of B_dR

#### Motivation

The ratio argument of [§6.4.30](#crystalline-ratio-descent) divides two periods in $B_{\mathrm{dR}}$ and finds that the quotient is fixed by $G_K$. To turn that quotient into a scalar in $K$, we need information about the action on every filtration layer. The construction of the field in [§6.4.31](#bdr-field-production) supplies the domain, the injection of the plus ring, and power denominators. The cyclotomic period lets us use those denominators without losing track of the action: multiplying a fixed fraction by $t^n$ makes a plus-ring element of weight $n$.

#### Two hand calculations

**Example 1. Conjugating coefficients and scaling a parameter.** Let $F=\mathbb Q(\sqrt 2)$, $R=F[[T]]$, $D=F((T))$, and let $\theta$ take the constant term on $R$. Take $G=\mathbb Z\times\{1,\iota\}$, with the integer generator $s$ sending $T$ to $2T$ and fixing $F$, and $\iota$ conjugating $\sqrt 2$ and fixing $T$. These actions commute and extend to $D$ with inverses given by $T\mapsto T/2$ and conjugation, respectively. Use $t=T$, $\xi=T(1+T)$, and the constant inclusion $\mathbb Q\to R$. Both parameters generate $\ker\theta$ because $1+T$ is a unit. The $t$-adic filtration is separated since an element in every $(T^j)$ has every coefficient zero. The residue action of $s$ is the identity, so at any nonzero integer weight $i$ the equation $2^i a=a$ forces $a=0$. Weight zero imposes conjugation invariance, hence gives $\mathbb Q$.

Suppose a fixed $b$ has a denominator cleared by $\xi^2$. This means $y_0=b\xi^2$ is a power series. Set $y=y_0/(1+T)^2=bT^2$, using an inverse of a power-series unit. Then $s(y)=4y$ and $\iota(y)=y$. On reducing the first equation, $\theta(y)=4\theta(y)$, so write $y=T v$. Cancelling $2T$ in $2T s(v)=4T v$ gives $s(v)=2v$, and cancelling $T$ in the conjugation equation shows $\iota(v)=v$. Reduction gives $\theta(v)=2\theta(v)$, so write $v=T w$. The same cancellations now give $s(w)=\iota(w)=w$. Write $\theta(w)=A+B\sqrt 2$. Conjugation implies $B=0$, so take $k=A$. If $z=w-k$ were nonzero, it would have a least nonzero coefficient $a_m$ in degree $m\ge 1$. The equation $s(z)=z$ gives $(2^m-1)a_m=0$, a contradiction. Thus $bT^2=kT^2$, and cancellation in $D$ yields $b=k$. For an exact numerator, $y_0=3T^2+6T^3+3T^4$ gives $y=3T^2$, $v=3T$, $w=3$, and $b=3$. The same calculation works for any denominator $\xi^n$: the scaling factors on successive quotients are $2^n,2^{n-1},\ldots,1$. Every Laurent series has some such denominator, so $D^G=\mathbb Q$.

**Example 2. Translating the residue and changing coordinates nonlinearly.** Let $F=\mathbb Q(S)$, $R=F[[X]]$, $D=F((X))$, and $\theta(a)=a(0)$ in the $X$ variable. Let $G=\mathbb Z$ act with generator $g$, given by $g(S)=S+1$ and
$$
g(X)=\frac{3X}{1+2X}.
$$
The inverse translates by $-1$ on the coefficients and substitutes $X/(3-2X)$ for $X$. The group action on $D$ is defined because the substitution sends $X$ to $X$ times a unit. Use $\xi=X$, $t=X/(1-X)$ and $u=(1-X)^{-1}$, so $t=\xi u$ and $g(t)=3t$. The inverse coordinate $X=t/(1+t)$ gives the same power-series and Laurent-series rings in $t$. The $(t^j)$ are the $(X^j)$, so their intersection is zero.

On the residue, if $a(S)\ne0$, the rational function $a(S+1)/a(S)$ has leading term $1$ at infinity. Indeed, translation preserves the degree and leading coefficient of both numerator and denominator. Thus $a(S+1)3^i=a(S)$ is impossible for every integer $i\ne0$. For weight zero, a periodic rational function has no finite pole, since a pole would generate an infinite orbit under translations by integers in characteristic zero. It is therefore a polynomial. For a polynomial of degree $d>0$ with leading coefficient $A$, the leading term of $a(S+1)-a(S)$ is $dA S^{d-1}$. The difference can vanish only for constants. The fixed residues are exactly $\mathbb Q$.

Now take a fixed $b$ with $y_0=bX^3\in R$. Multiply $y_0$ by $u^3$ to obtain $y=bt^3$, so $g(y)=27y$. For the three successive inputs $y,y/t,y/t^2$, their residues $a$ satisfy $a(S+1)=27a(S),9a(S),3a(S)$, respectively. The residue calculation makes each of these zero. At each step, writing the input as $t v$ and using $g(t)=3t$ gives $g(v)$ equal to the previous scaling factor divided by $3$, times $v$. Thus each of the three divisions takes place in $R$. The quotient $w=y/t^3$ is fixed, and $k=\theta(w)$ lies in $\mathbb Q$. If $w-k=t^m v$ has a nonzero leading residue, with $m\ge1$, its fixedness gives $3^m g(v)=v$. The residue equation again forces $\theta(v)=0$, contradicting the choice of the leading coefficient. Separation ensures that a nonzero $w-k$ would have such a coefficient. Now $bt^3=kt^3$ in $D$. For example, $y_0=-5X^3/2$ yields the successive series $-5t^3/2,-5t^2/2,-5t/2,-5/2$. The residue is $-5/2$, and cancelling $t^3$ gives $b=-5/2$. Every Laurent series has a denominator $X^n$ for some $n\ge0$. The residue factor at each division is $3^r$ with $r$ decreasing from $n$ to $1$. This proves $D^G=\mathbb Q$.

These are [Expository] models with formal power-series coefficients, explicit automorphism groups, and residue equations solved by elementary algebra. The actual residue field is $\mathbb C_\ell$, and the actual action is that of the absolute Galois group of a finite extension of $\mathbb Q_\ell$. The toy constant inclusions of all of $F$ are available because the models are built from power series. The archive uses a lift of the algebraic closure inside the residue field, and selects a constant in the finite field extension $K$.

#### Definitions and inputs for the actual rings

Fix a prime $\ell$, the algebraic closure $\Omega=\operatorname{Om}(\ell)$ of $\mathbb Q_\ell$, and a finite intermediate extension $K\subset\Omega$ (`FinExt l`). Its fixing subgroup $G_K$ consists of the automorphisms that fix every element of $K$ pointwise. Fix **one** $C:\mathrm{Core}(\ell)$ throughout. Use the following notation.

| Symbol | Meaning in A2 |
|---|---|
| $R,\ D,\ F,\ I$ | $B_{\mathrm{dR}}^+$, $B_{\mathrm{dR}}$, $\mathbb C_\ell$, and the plus-to-field map $I:R\to D$ |
| $\theta,\ \sigma_g,\ \tau_g,\ \rho_g$ | `Per.θD` on $R$, and the restricted actions of `Per.σDp`, `Per.σC`, `Per.σD` on $R,F,D$ |
| $o,\ j$ | The core's residue section $o=C.o:\Omega\to R$ and its crystalline map $j=C.j:A_{\mathrm{cris}}\to R$ |
| $t,\ \xi$ | $t=j(C.t)$ and the image $\xi=a_{\mathrm{dR}}(\xi_{\mathrm{inf}}(C.\varepsilon))\in R$, with $a_{\mathrm{dR}}=\text{aDp}$ and $\xi_{\mathrm{inf}}=\text{xi}$ in A2 |
| $c_g,\ \bar c_g$ | $\chi_C(g)$ mapped from $\mathbb Z_\ell^\times$ through $\mathbb Q_\ell$ and $\Omega$ to $R$ by $o$, and its image under $\theta$ in $F$ |

Here $\xi_{\mathrm{inf}}(C.\varepsilon)=\sum_{a=0}^{\ell-1}[\varphi^{-1}C.\varepsilon]^a$, and $a_{\mathrm{dR}}$ maps $A_{\inf}$ through $A_{\inf}[1/\ell]$ to $R$. The core's root conditions at indices $0,1$ give `core_isEps` for this very $C.\varepsilon$. The residue section satisfies $\theta(o(x))=x$ in $F$ and $o(gx)=\sigma_g o(x)$ for $x\in\Omega$. Also $\theta\sigma_g=\tau_g\theta$ and $I\sigma_g=\rho_g I$. In particular $\bar c_g$ is the nonzero image of the same cyclotomic scalar in $F$. The scalar, section and action laws use the original core of the existing local model. [A2 definitions and input declarations](../sources/SOURCES.md#bdr-fixed-field-source)

The field theorem supplies domainhood of $R$, injectivity of $I$, fieldhood of $D$, and, for every $b\in D$, some $n\ge0$ and $y_0\in R$ such that $bI(\xi)^n=I(y_0)$. The map $\theta$ is surjective. The filtration and theta laws give
$$
\operatorname{Fil}^r R=\xi^r R\quad(r\ge0),\qquad
\ker\theta=\operatorname{Fil}^1 R,\qquad
\bigcap_{r\ge0}\xi^r R=0,
$$
and elements of nonzero residue are units. The archive obtains the intersection property from the Hausdorff part of adic completeness. The period theorem gives $t\in\operatorname{Fil}^1 R$ and $t\notin\operatorname{Fil}^2 R$. These are the input projections used below. [§6.4.31](#bdr-field-production) · [Declarations](../sources/SOURCES.md#bdr-fixed-field-source)

Two arithmetic inputs concern the action on $F$.

- **Weight zero (Ax–Sen–Tate).** For every $a\in F$ with $\tau_g(a)=a$ for all $g\in G_K$, there exists $k\in K$ whose image in $F$ equals $a$. This is the direction supplied by `cLTate_invariants_finiteExtension_mem`. The other inclusion follows from the action on $\Omega$.
- **Nonzero Tate twists.** For every $i\in\mathbb Z$ with $i\ne0$ and every $a\in F$, if $\tau_g(a)\bar c_g^{\,i}=a$ for all $g\in G_K$, then $a=0$. This is `eq_zero_of_tateTwist_invariant_finiteExtension` for the same $C,K$. The convention is that $F(i)$ has action $a\mapsto\tau_g(a)\bar c_g^{\,i}$.

The two residue statements are arithmetic inputs to the fixed-field argument. [§6.4.35](#nonzero-tate-twist-vanishing) proves the nonzero-weight statement using the closure input established in [§6.4.36](#ax-nearby-fixed-points). The classical statements appear in Brinon–Conrad, Proposition 2.1.2 and Theorem 2.2.7. [Precise versions and pages](../sources/SOURCES.md#bdr-fixed-field-source)

#### Lemma 1. The period generates the same ideal and has cyclotomic weight

Write $t=\xi u$ by the degree-one filtration identity. If $\theta(u)=0$, then $u=\xi v$, giving $t=\xi^2v$, contrary to the degree-two exclusion. Hence $u$ is a unit and $t$ and $\xi$ each divide the other. Also $t\ne 0$, since $0$ belongs to the second layer. In particular $\ker\theta=tR$ and $\bigcap_{r\ge0}t^rR=0$. In the source, `hsep` uses $\xi\mid t$ to turn $t^r\mid z$ into membership in the $r$th power of the principal ideal $(\xi)$, then applies adic Hausdorffness.

For the action identity we need the map comparison `j_alg`. If $a\in A_{\inf}$, its image in $A_{\mathrm{cris}}$ factors through $A_{\mathrm{cris},0}$ by `RingIface.tower`. On this intermediate ring `C.j_cris.on0` identifies $j$ with the map from $A_{\inf}[1/\ell]$ into $R$. Thus
$$
j\bigl(\operatorname{alg}_{A_{\inf},A_{\mathrm{cris}}}(a)\bigr)=a_{\mathrm{dR}}(a).
$$
The crystalline action sends $C.t$ to the image of the integral scalar $z_A(\chi_C(g))$ times $C.t$. Equivariance of $j$, the preceding comparison and the scalar law `C.o_sec.z` send this equation to $\sigma_g(t)=c_g t$. This uses the action on the given crystalline logarithm and its scalar comparison. The construction of the logarithm and the fit are supplied by the preceding sections. [A2 proof and action inputs](../sources/SOURCES.md#bdr-fixed-field-source) · [§6.4.32](#fitted-local-period-core) · [§6.4.33](#integral-crystalline-logarithm)

#### Lemma 2. A weight-n element is a period power times a fixed element

Suppose $n\ge0$, $y\in R$, and $\sigma_g(y)=c_g^n y$ for all $g\in G_K$. Then there is a fixed $w\in R$ with $y=t^n w$.

**Proof.** At $n=0$ take $w=y$. At a positive weight $r$, use equivariance of $\theta$ to obtain $\tau_g(\theta(y))=\bar c_g^{\,r}\theta(y)$. Since $\bar c_g\ne0$, this is the fixed equation for $\theta(y)$ in twist $-r$. The nonzero-twist input makes $\theta(y)=0$, so write $y=t v$. The original action equation becomes
$$
(c_g t)\sigma_g(v)=(c_g t)c_g^{r-1}v.
$$
The domain $R$ permits cancellation since $t\ne0$ and $c_g\ne0$ (its residue is nonzero). Thus $v$ has weight $r-1$. Inducting gives $y=t^n w$ with weight-zero $w$. This is the full induction of `eigen_eq`. [A2, lines 49–71](../sources/SOURCES.md#bdr-fixed-field-source)

#### Lemma 3. A fixed element with zero residue is zero

Suppose $z\in R$ is fixed and $\theta(z)=0$. Then $z=0$.

**Proof.** The kernel identity supplies $t\mid z$. Suppose $z=t^r w_r$ for some $r\ge1$. Fixedness gives
$$
t^r c_g^r\sigma_g(w_r)=t^r w_r.
$$
Cancel the nonzero $t^r$ in $R$ and reduce. This time $\tau_g(\theta(w_r))\bar c_g^{\,r}=\theta(w_r)$ is the equation in twist $+r$. The nonzero-twist input gives $\theta(w_r)=0$, so $t\mid w_r$ and $t^{r+1}\mid z$. Hence $z$ belongs to every $t^rR$, and separation gives $z=0$. This is `inv_ker_eq_zero`. In filtration language the quotient $t^r R/t^{r+1}R$ has the action of $F(r)$ through the residue of the coefficient of $t^r$. The induction eliminates every positive layer of a fixed zero-residue element. [A2, lines 24–47](../sources/SOURCES.md#bdr-fixed-field-source)

#### Theorem. The fixed field in the same de Rham model

**[Lean, read]** For every prime $\ell$, every $C:\mathrm{Core}(\ell)$ and every $K:\mathrm{FinExt}(\ell)$, under the stated field, filtration, action, section and arithmetic inputs, every $b\in B_{\mathrm{dR}}$ fixed by all $g\in G_K$ satisfies $I(o(k))=b$ for a unique $k\in K$. Conversely every $I(o(k))$ for $k\in K$ is fixed. In particular $B_{\mathrm{dR}}^{G_K}=(I\circ o)(K)$.

**Proof.** Choose $n$ and $y_0$ as in the power-denominator assertion. With $t=\xi u$ from Lemma 1, set $y=y_0 u^n$ in $R$. Then
$$
b I(t)^n=I(y).
$$
Apply $\rho_g$ to this equation. By fixedness and the two action identities, $I(\sigma_g(y))=b I(c_g)^n I(t)^n=I(c_g^n y)$. Injectivity of $I$ yields the weight-$n$ equation inside $R$. Lemma 2 gives $y=t^n w$ with $w$ fixed.

Now $\theta(w)$ is fixed in $F$ by theta equivariance. The weight-zero input selects $k\in K$ whose image in $F$ equals $\theta(w)$. Because $o$ is a section, $z=w-o(k)$ has zero residue. Because $G_K$ fixes $k$ pointwise and $o$ is equivariant, $z$ is fixed as well. Lemma 3 gives $w=o(k)$. We obtain
$$
bI(t)^n=I(y)=I(o(k))I(t)^n.
$$
In this same $D$, $I(t)^n\ne0$ by injectivity of $I$ and domainhood of $D$, including $n=0$. Cancel it to obtain $b=I(o(k))$. The reverse inclusion follows from equivariance of $o$ and $I$. The map $\theta o$ is the inclusion of $\Omega$ in $F$, so $o$ is injective. Together with injectivity of $I$ this gives uniqueness. [A2, lines 84–152](../sources/SOURCES.md#bdr-fixed-field-source)

#### Remarks on the hypotheses and the existing consumer

**If nonzero twists survive.** Take $\mathbb Q[[T]]\subset\mathbb Q((T))$ with the involution $T\mapsto -T$, residue at $T=0$, and $t=\xi=T$. The residue fixed field is $\mathbb Q$, the filtration is separated, and the fraction ring is a field. With the sign character the weight $2$ residue $1$ survives. The fixed fraction $T^{-2}$ has numerator $1$ after clearing $T^2$, and this numerator cannot be divided by $T$ in the plus ring. The fixed element $T^2$ has zero residue, and its leading residue survives in twist $+2$. The fixed Laurent series consist exactly of the even powers, so the fixed field is $\mathbb Q((T^2))$. This calculation isolates the arithmetic input independently of fieldhood.

**If separation is dropped from the filtered-ring step.** Put $L=\mathbb Q((T))$ and $R=\mathbb Q[[T]]+X L[[X]]$ inside $L[[X]]$. Take $t=\xi=T$ and send an element to the constant term in $T$ of its $X^0$ coefficient. The kernel is $TR$: the $X^0$ coefficient must be a multiple of $T$, and every positive $X$ coefficient can be divided by $T$ in $L$. An element of nonzero residue is a unit, by inversion in $L[[X]]$, since its inverse has $X^0$ coefficient in $\mathbb Q[[T]]$. The infinite cyclic group scales $T$ by $2$ and fixes $X$, acting coefficientwise on $L[[X]]$ and preserving $R$. The residue action is trivial, so $2^i a=a$ kills every nonzero twist. Yet the fixed element $X$ has zero residue and is divisible by every $T^r$ in $R$, via $T^{-r}X$. The embedding $R\to R[1/T]=L[[X]]$ is injective, every target element has a power denominator (clear its $X^0$ coefficient), and $X$ remains fixed and nonzero there. This is a counterexample to Lemma 3 without separation and to the fixed-element implication with a domain as target. In the full field setting, separation also follows from the other conditions: if $z\ne0$ were divisible by every power, clearing a power denominator for $I(z)^{-1}$ would give $zv=t^n$ in $R$. Using $z=t^{n+1}w$ and cancelling $t^n$ would make $t$ a unit, contradicting $\theta(t)=0$. Accordingly, the nonseparated example uses a domain localization with the nonunit $X$.

**The declaration and the consumer.** The actual statement `GlobalTheory.T.bdR_galois_invariants_eq_finExt` forwards to `GlobalTheory.MemLoc.InvDR.invariants_BdR` and gives the existence direction with `∀ g ∈ GK K`. The reverse inclusion and uniqueness above are readbacks from the same maps. In the existing `PdEx.exists_realPD`, that statement is the `invD` argument passed with the same $C,K$ and action. The `invdR` field of the already assembled datum calls it by passing the subgroup element $\langle g,h_g\rangle$, then packages $k$ with its membership proof as a scalar of type $K$. Thus `frac_dR` in [§6.4.30](#crystalline-ratio-descent) can apply `PD.invdR` to the fixed quotient $b'/b$ and recover $b'=I(o(k))b$ in the concrete model. The local-prime and period-data assembly is the existing input to the Chapter 12 comparison. [Declaration and consumer map](../sources/SOURCES.md#bdr-fixed-field-source) · [Chapter 12 comparison](12-galois-representations-and-local-langlands.md#1251-comparison-with-harristaylor-henniart-shin-and-caraiani)

**Classical parallel and reading status.** Fontaine, *Le corps des périodes p-adiques* (1994), §§1.5.5 and 1.5.7, identifies the graded Tate twists and records the open-subgroup fixed-ring equality. Brinon–Conrad, *CMI Summer School Notes on p-adic Hodge Theory*, Theorem 4.4.13, proves the fixed-field equality using the injection into invariants of the associated graded. Here the two inductions and the final cancellation spell out A2's proof in terms of elementwise divisibility. The four proof bodies and their statement forwarding have local author-level source reading. Independent review, compiled `Main` reachability and Lean kernel replay remain open. [Sources and scope](../sources/SOURCES.md#bdr-fixed-field-source)

<a id="nonzero-tate-twist-vanishing"></a>

### 6.4.35 Why nonzero Tate twists of the completed residue field have no fixed vectors

The residue of a weight-$r$ numerator in [§6.4.34](#bdr-fixed-field) satisfies the fixed equation in twist $-r$. The leading residue of a fixed element of order $r$ satisfies the fixed equation in twist $+r$. Both equations ask whether Galois can act on a scalar by a nontrivial power of the cyclotomic character. A2 answers this by bounding the constant coefficient of an algebraic approximation uniformly up the cyclotomic tower. The uniform bound makes it possible to pass to the completed field.

#### Example 1. A relative cubic layer at three

Let $z$ be a primitive ninth root, $w=z^3$, $E=\mathbb Q_3(w)$ and $L=\mathbb Q_3(z)$. The polynomials $\Phi_3(X+1)$ and $\Phi_9(X+1)$ are Eisenstein at $3$. Their degrees are $2$ and $6$, so $1,z,z^2$ is a basis over $E$. The automorphism $g:z\mapsto z^4=wz$ generates $\operatorname{Gal}(L/E)$, since $4^2\equiv7$ and $4^3\equiv1\pmod 9$. It acts on $z^j$ by the eigenvalue $w^j$. For $y=2+z-z^2$,
$$
\operatorname{Tr}_{L/E}(y)=6+(1+w+w^2)z-(1+w^2+w)z^2=6,
\qquad \frac{1}{3}\operatorname{Tr}_{L/E}(y)=2.
$$
The average keeps the constant coefficient and kills both nonconstant basis vectors. Here $\lvert3\rvert_3\lvert2\rvert_3=1/3$. Also $\lvert y\rvert_3=1$, since both roots reduce to $1$ in the residue field and $y$ reduces to $2$.

Choose an absolute lift fixing $E$ with cyclotomic value $4$. Use $z_\nu\mapsto z_\nu^4$ on the compatible $3^\nu$-th roots, then extend the resulting automorphism to the algebraic closure. Each layer admits this root permutation because its cyclotomic polynomial becomes Eisenstein after translation by $1$. Modulo $9$, the scalar characters in twists $+1$ and $-1$ on this lift are $4$ and $7$, since $4\cdot7\equiv1$. A constant $a\in\mathbb Z/9\mathbb Z$ inside $\mathcal O_L/9\mathcal O_L$ is fixed under this twisted lift when $3a=0$ or $6a=0$, respectively. Each equation has solutions $0,3,6$. These constants are fixed under all of $G_E$ in the corresponding truncated twist, since $\chi$ is congruent to $1$ modulo $3$ there. In the untwisted field layer, comparing coefficients under $g$ gives fixed field $E$.

#### Example 2. A relative quartic layer at two

Let $z$ be a primitive sixteenth root, $w=z^4$, $E=\mathbb Q_2(w)$ and $L=\mathbb Q_2(z)$. Now $\Phi_4(X+1)$ and $\Phi_{16}(X+1)$ are Eisenstein at $2$, so $1,z,z^2,z^3$ is a basis. The automorphism $g:z\mapsto z^5=wz$ generates the relative group. Its successive powers have exponents $5,9,13,1$ modulo $16$. For $y=3+2z-z^2+z^3$,
$$
\begin{aligned}
\operatorname{Tr}_{L/E}(y)
 &=12+2(1+w-1-w)z-(1-1+1-1)z^2\\
 &\quad +(1-w-1+w)z^3=12,\\
\frac{1}{4}\operatorname{Tr}_{L/E}(y)&=3.
\end{aligned}
$$
The untwisted fixed field is $E$, since $w^j\ne1$ for $1\le j\le3$. The bound is $1/2\le\lvert y\rvert_2$, with $\lvert y\rvert_2=1$ since $y$ reduces to $1$.

Choose an absolute lift with cyclotomic value $5$ by the compatible root construction over $\mathbb Q_2$. In $\mathcal O_L/16\mathcal O_L$ the action on $z^j$ in twists $+1,-1$ multiplies it by $5w^j,13w^j$, since $5\cdot13\equiv1\pmod{16}$. The constant equations $4a=0$ and $12a=0$ in $\mathbb Z/16\mathbb Z$ both cut out $0,4,8,12$. These constants are fixed under all of $G_E$ in the truncated twist, since the character on $G_E$ is congruent to $1$ modulo $4$. The trace was computed over $E$, where division by $4$ is available. The truncated rings in both examples instead exhibit torsion in the twisted fixed equations. The proof over the completed field will need a bound valid at arbitrarily high levels.

#### Definitions and input

Fix the same prime $\ell$, finite intermediate field $K\subset\Omega=\overline{\mathbb Q}_\ell$, and given $C:\mathrm{Core}(\ell)$ as in §6.4.34. Set $F=\mathbb C_\ell=\widehat{\Omega}$, $G=G_{\mathbb Q_\ell}$, and let $G_K$ fix $K$ pointwise. We view $\Omega$ and $\mathbb Q_\ell$ as subfields of $F$. Write $\tau_g$ for the action on $F$ and $\chi=\chi_C:G\to\mathbb Z_\ell^\times$ for the core's character. Each $\tau_g$ is isometric, restricts to $g$ on $\Omega$, and fixes $\mathbb Q_\ell$. Isometry gives continuity in the coefficient variable. In the Krull topology, the stabilizer of an algebraic approximant $y$ to $x$ is open, and for $g$ in it we have $\lvert\tau_g(x)-x\rvert\le 2\lvert x-y\rvert$. This gives continuity of the orbit map, by translation from the identity. The reductions of $\chi$ modulo each $\ell^n$ are locally constant by the action on the finite root group, hence $\chi$ is continuous. The scalar $\chi(g)^i$ has norm one for every integer $i$. The action on $F(i)$ is $x\mapsto\tau_g(x)\chi(g)^i$, so its fixed equation is $\tau_g(x)=\chi(g)^{-i}x$. A2 uses isometry and the action laws directly, with no Sen operator. [A2 definitions and action interfaces](../sources/SOURCES.md#nonzero-tate-twist-source)

Write $z_n=C.\zeta(n)$ and $E_n=\mathbb Q_\ell(z_n)$. The core gives $z_0=1$, $z_1\ne1$ and $z_{n+1}^\ell=z_n$. For $n>0$, the $\ell^n$-th and $\ell^{n-1}$-st powers of $z_n$ are $1$ and $z_1$, so $z_n$ is primitive of order $\ell^n$. The identity $z_{n+m}^{\ell^m}=z_n$ makes $E_\infty=\bigcup_n E_n$ an increasing union. Let $H$ fix $E_\infty$ pointwise. The character describes the action on $z_n$ by reduction modulo $\ell^n$. For $h\in H$, primitivity gives $\chi(h)\equiv1\pmod{\ell^n}$ for every $n$, hence $\chi(h)=1$.

The Ax–Sen–Tate closure input applies in the same model. For a subgroup $J\subseteq G$, any $x\in F$ fixed by $J$ lies in the closure in $F$ of the image of $\Omega^J$. We use it for $J=H$, with $\Omega^H=E_\infty$ by algebraic Galois correspondence. This gives approximants within the cyclotomic tower. The subsequent estimate needs precisely this choice of algebraic approximants. [§6.4.36](#ax-nearby-fixed-points) supplies this closure theorem and its nearby-fixed-point estimate. [Closure declaration](../sources/SOURCES.md#ax-nearby-fixed-points-source)

#### Lemma 1. Uniform bound for the relative average

For $n\ge1$, $m\ge0$ and $N=\ell^m$, put $z=z_{n+m}$, $w=z^N=z_n$ and $\lambda=\lvert\ell\rvert>0$. For any $a_j\in E_n$,
$$
\lambda\lvert a_0\rvert\le\left\lvert\sum_{j=0}^{N-1}a_j z^j\right\rvert .
$$

**Proof.** For a primitive $\ell^s$-th root $\eta$ with $s\ge1$, all primitive powers $\eta^u$ have the same distance to $1$. The geometric sum gives $\lvert\eta^u-1\rvert\le\lvert\eta-1\rvert$ by the ultrametric inequality and $\lvert\eta\rvert=1$. An inverse exponent modulo $\ell^s$ gives the reverse inequality. Evaluating the primitive-root factorization of $\Phi_{\ell^s}$ at $1$ gives $\ell$. Thus $\lvert\eta-1\rvert^e=\lambda$ with $e=\varphi(\ell^s)$.

Let $P\in\mathbb Q_\ell[X]$ have degree less than $e$, put $\pi=\eta-1$ and write $Q(X)=P(X+1)=\sum_{k=0}^{e-1}q_kX^k$. With $v_\ell(\ell)=1$, nonzero terms in $Q(\pi)$ have valuations $v_\ell(q_k)+k/e$ with distinct fractional parts. By the ultrametric inequality with a unique maximal norm, $\lvert q_k\rvert\lvert\pi\rvert^k\le\lvert P(\eta)\rvert$ for every $k$. Because $k<e$, $\lvert\pi\rvert^k\ge\lambda$. The coefficients of $P(X)=Q(X-1)$ are sums of $q_k$ times signed integral binomial coefficients. Each coefficient has norm at most $\lambda^{-1}\lvert P(\eta)\rvert$.

Represent each $a_j$ by $P_j(w)$ with $\deg P_j<\varphi(\ell^n)$, using polynomial evaluation in the simple algebraic extension and reducing modulo the monic cyclotomic polynomial. Set $P(X)=\sum_{j=0}^{N-1}X^jP_j(X^N)$. Its degree is less than $N\varphi(\ell^n)=\varphi(\ell^{n+m})$. The coefficients of $P$ at exponents $hN$ are those of $P_0$. Apply the coefficient estimate at $\eta=z$, then evaluate $P_0(w)$ using $\lvert w\rvert=1$. This proves the bound. [A2 coefficient proof of the trace estimate](../sources/SOURCES.md#nonzero-tate-twist-source)

The bound also proves the degree needed to interpret the average. The minimal polynomial of $z$ over $E_n$ has degree at most $N$ by $z^N=w$. If its degree were smaller, its nonzero constant coefficient and its value zero at $z$ would contradict the bound. So $1,z,\ldots,z^{N-1}$ is a basis and the minimal polynomial is $X^N-w$. The conjugates are $\omega z$ for $\omega\in\mu_N$, all in $E_{n+m}$. Their sums on the nonconstant basis powers vanish, and the sum on $1$ is $N$. Hence $a_0$ is the relative trace divided by $N$. The coefficient proof bounds the norm of this projection by $\lambda^{-1}$, uniformly in $m$, including $m=0$.

#### Lemma 2. Estimates with one automorphism at a chosen level

Let $n\ge1$, let $g$ fix $E_n$, and take $c\in\mathbb Q_\ell$, $y_0\in E_n$ and $y\in E_\infty$. There is $b\in E_n$ with
$$
\lambda\lvert b-y_0\rvert\le\lvert y-y_0\rvert,\qquad
\lambda\lvert c-1\rvert\,\lvert b\rvert\le\lvert c\,g(y)-y\rvert .
$$

**Proof.** Choose a level $n+m$ containing $y$ and write $y=b+v$ in its relative basis with $v$ of constant coefficient zero. A2 uses the $E_n$-span of powers $z^k$ with $N\nmid k$. Writing $k=Nq+j$ identifies it with the span of $z^j$ for $1\le j<N$. If $g(z)=z^u$, then $u$ is prime to $\ell$, so $N\nmid uk$ whenever $N\nmid k$. Since $g$ fixes $E_n$, this span is stable. The constant coefficient of $y-y_0$ is $b-y_0$, and that of $c\,g(y)-y$ is $(c-1)b$ because $c\,g(v)-v$ belongs to the stable span. Apply Lemma 1 to both expressions. [A2 decomposition and defect estimate](../sources/SOURCES.md#nonzero-tate-twist-source)

At any chosen $n\ge1$ and for any nonzero integer $i$, there is such a $g$ with $\chi(g)^i\ne1$. Put $j=\lvert i\rvert$ and use $z_{n+j}$. By Lemma 1 and the degree argument there are $\ell^j$ distinct conjugates over $E_n$, each obtained by an absolute automorphism fixing $E_n$. If $\chi(g)^j=1$ for every such $g$, each conjugate would be obtained from the reduction of a root of $X^j-1$ in $\mathbb Z_\ell$. That polynomial has at most $j$ roots in this domain, while $\ell^j>j$. Choose $g$ giving $\chi(g)^j\ne1$. For $i=j$ this is the desired inequality. For $i=-j$, the inverse of a unit power different from $1$ is also different from $1$. In fact $\lvert\chi(g)^{-j}-1\rvert=\lvert\chi(g)^j-1\rvert$, by multiplication by the unit $-\chi(g)^{-j}$. [A2 degree and character choice](../sources/SOURCES.md#nonzero-tate-twist-source)

#### Lemma 3. Vanishing for the full absolute group

Suppose $i\ne0$ and $\tau_g(x)\chi(g)^i=x$ for all $g\in G$. Then $x=0$ under the closure input.

**Proof.** The equation restricts to ordinary fixedness on $H$. Thus $x\in\overline{E_\infty}$ by the closure input. Given $\varepsilon>0$, choose $y_0\in E_\infty$ with $\lvert x-y_0\rvert<\varepsilon$, and a level $n\ge1$ containing $y_0$. Choose $g$ fixing $E_n$ as above, put $c=\chi(g)^i$ and let $\delta=\lvert c-1\rvert>0$. Now choose $y\in E_\infty$ with
$$
\lvert x-y\rvert<\min(\varepsilon,\delta\varepsilon/2).
$$
The second precision depends on the actual automorphism. The norm of $c$ is one. Isometry and the twisted equation give
$$
\lvert c\,g(y)-y\rvert=\lvert c\,\tau_g(y-x)-(y-x)\rvert
\le 2\lvert y-x\rvert\le\delta\varepsilon .
$$
Also $\lvert y-y_0\rvert\le2\varepsilon$. Lemma 2 gives $\lambda\lvert b-y_0\rvert\le2\varepsilon$ and $\lambda\delta\lvert b\rvert\le\delta\varepsilon$. Divide the latter by $\delta>0$. The triangle inequality through $y_0$ and $b$ gives $\lambda\lvert x\rvert\le(\lambda+3)\varepsilon$. Since this holds for every positive $\varepsilon$, $x=0$. Uniformity in the finite layer ensures the same bound when $y$ must be taken far above $E_n$. [A2 full-group limit](../sources/SOURCES.md#nonzero-tate-twist-source)

#### Theorem. Vanishing over the same finite extension

**[Lean, read]** For every prime $\ell$, every given $C:\mathrm{Core}(\ell)$, every finite intermediate extension $K/\mathbb Q_\ell$ inside $\Omega$, every integer $i\ne0$ and every $x\in F$, under the closure input, the equations $\tau_g(x)\chi(g)^i=x$ for all $g\in G_K$ imply $x=0$. Equivalently $F(i)^{G_K}=0$.

**Proof.** Let $d=[G:G_K]=[K:\mathbb Q_\ell]$, finite and positive, including when $K$ is non-Galois. Put $a(g)=\chi(g)^i$ and $f(g)=\tau_g(x)a(g)$. Because each $a(h)$ lies in $\mathbb Q_\ell$, the action law and multiplicativity of $\chi$ give $f(gh)=a(g)\tau_g(f(h))$. When $h\in G_K$, we have $f(h)=x$, so $f(gh)=f(g)$. Thus $f$ descends to the left cosets $gG_K$.

Take the product $P=\prod_{q\in G/G_K}f(r_q)$ for representatives $r_q$. Left multiplication by $g\in G$ permutes the finite coset set even when $G_K$ is nonnormal. Consequently
$$
a(g)^d\tau_g(P)=\prod_q f(gr_q)=P .
$$
This is the full-group fixed equation in twist $id$, and $id\ne0$. Lemma 3 makes $P=0$. A factor vanishes in the field $F$. Each $a(r_q)$ is nonzero and each $\tau_{r_q}$ is injective, so $x=0$. A2 uses the multiplicative product here to preserve nonvanishing of every factor if $x\ne0$. [A2 theorem and statement forwarding](../sources/SOURCES.md#nonzero-tate-twist-source)

#### Remarks on the hypotheses and the two calls

**Weight zero.** The class of $1$ is fixed at weight zero in both finite examples. Every element of the embedded $K$ is ordinarily fixed under $G_K$. For the opposite inclusion at weight zero, the separate result $F^{G_K}=K$ uses the closure input for $G_K$ and the algebraic identity $\Omega^{G_K}=K$. The finite-dimensional field $K$ is complete over $\mathbb Q_\ell$, so its isometric image in $F$ is closed. In Lemma 3, setting $i=0$ would give $c=1$ and $\delta=0$, so division by $\delta$ would fail. [Weight-zero declaration](../sources/SOURCES.md#nonzero-tate-twist-source)

**Finite index.** If the intermediate field is $E_\infty$ itself, with fixing subgroup $H$, then $\chi$ is trivial on $H$ and $1\in F(i)^H$ for every integer $i$. The relative degrees above are unbounded, so $E_\infty/\mathbb Q_\ell$ is infinite. Removing finiteness therefore breaks the conclusion with the same core, character and completion. The truncated examples show separately what can survive if the scalar equation is tested modulo a fixed power.

**The two actual arguments.** In §6.4.34 the residue $\bar c_g=\theta(c_g)$ is exactly the image of $\chi_C(g)$ in this $F$. The source uses the equality `hθc` and passes the element $\langle g,h_g\rangle$ for $g\in G_K$ to adapt the forwarded theorem to the subgroup type. At positive order $r$, `eigen_eq` passes the residue satisfying $\tau_g(x)=\bar c_g^{\,r}x$ with exponent $-r$. At positive order $r$, `inv_ker_eq_zero` passes the residue satisfying $\tau_g(x)\bar c_g^{\,r}=x$ with exponent $+r$. This supplies their shared `tate` argument. See [§6.4.31](#bdr-field-production) for fieldhood, [§6.4.32](#fitted-local-period-core) for the fitted core, [§6.4.33](#integral-crystalline-logarithm) for the logarithm, and [§6.4.34](#bdr-fixed-field) for the two inductions and the outer `PD.invdR` assembly. [Exact calls](../sources/SOURCES.md#nonzero-tate-twist-source)

**Classical result and reading scope.** Tate bounds normalized traces and states the classical twisted vanishing under the indicated cyclotomic tower hypotheses. Brinon–Conrad state both invariant-space results in Theorem 2.2.7 and give their Tate–Sen formalism in §14. The archive route here uses the cyclotomic coefficient estimate, the Ax–Sen–Tate closure input and the finite coset product. The production and forwarding bodies have local author-level source reading. The closure proof is given in [§6.4.36](#ax-nearby-fixed-points). Independent review, compiled `Main` reachability and Lean kernel replay remain open for this account. [Precise sources](../sources/SOURCES.md#nonzero-tate-twist-source)

<a id="ax-nearby-fixed-points"></a>

### 6.4.36 How bounded orbits approximate the fixed field

A fixed element of $\mathbb C_p$ can be approximated by elements of $\overline{\mathbb Q}_p$. These approximants may move under Galois, but their entire orbit moves by at most a uniform multiple of the approximation error. To approximate by *fixed* algebraic elements, we need to replace each small orbit by a fixed point at a controlled distance. Averaging can cost the inverse norm of the orbit size. A2 instead takes a Taylor coefficient of the orbit polynomial, finds a root of that lower-degree polynomial, and repeats with the same subgroup. [Ax production and completion descent](../sources/SOURCES.md#ax-nearby-fixed-points-source)

#### Two finite orbits

Use the $p$-adic norm with $|p|=p^{-1}$, write $\Omega=\overline{\mathbb Q}_p$, and let $G=\operatorname{Gal}(\Omega/\mathbb Q_p)$. Both examples use the full subgroup $H=G$, so the algebraic fixed field is $\mathbb Q_p$.

**At $p=2$.** Put $x=\sqrt{2}$. The polynomial $X^2-2$ is Eisenstein and splits over the quadratic field $\mathbb Q_2(x)$. The two restrictions of $G$ send $x$ to $x$ and $-x$. Thus $|x|=2^{-1/2}$ and the maximum displacement is $r=|2x|=2^{-3/2}$. The orbit polynomial is $f(X)=X^2-2$. The coefficient of $U$ in $f(X+U)$ is $P(X)=2X$. Its only root is $b=0$, already fixed. At the chosen center, $|P(x)|=r=|2|\,|x-b|$, so the first step has distance $2r$. For any $y\in\mathbb Q_2^\times$, $|y|$ is an integral power of $2$ and hence differs from $|x|$. The ultrametric equality for unequal norms gives $|x-y|=\max(|x|,|y|)\ge |x|$. The point $0$ attains the minimum.

**At $p=3$.** Put $x=\sqrt[3]{3}$ and let $\zeta$ be a primitive cube root of unity in $\Omega$. The polynomial $X^3-3$ is Eisenstein, and its splitting field is $\mathbb Q_3(x,\zeta)$. The element $u=\zeta-1$ satisfies $u^2+3u+3=0$, an Eisenstein equation of degree two. Hence $\zeta\notin\mathbb Q_3(x)$ by the tower degree formula and the splitting field has degree six. The orbit of $x$ consists of $x,\zeta x,\zeta^2 x$, since each conjugate embedding extends to $\Omega$. Now $|x|=3^{-1/3}$ and $(\zeta-1)^2=-3\zeta$ gives $|\zeta-1|=3^{-1/2}$. Also $\zeta+1=-\zeta^2$ has norm one, so $|\zeta^2-1|=3^{-1/2}$. Both nonidentity displacements of $x$ have norm $r=3^{-5/6}$.

Here the coefficient of $U$ in $f(X+U)$ for $f(X)=X^3-3$ is $P(X)=3X^2$. The degree drops to two, and the root set is the singleton $\{0\}$ even though the root has multiplicity two. In real norms,
$$
|P(x)|=3^{-5/3}=r^2=|3|\,|x-0|^2 .
$$
The fixed point is at distance $3^{-1/3}=\sqrt{3}\,r$. Every nonzero $y\in\mathbb Q_3$ has norm different from $3^{-1/3}$, so again $0$ attains the minimum. The binary step with degree cap $4$ budgets $2r$, which covers this distance. [Worked examples and proof locations](../sources/SOURCES.md#ax-nearby-fixed-points-source)

#### The algebraic approximation theorem

For an arbitrary subgroup $H\le G$, define
$$
\Omega^H=\{y\in\Omega : g(y)=y\text{ for every }g\in H\}.
$$
Write $D^{[q]}f(X)$ for the coefficient of $U^q$ in $f(X+U)$. This Hasse derivative is defined by the coefficients of $f$ and sends $X^j$ to $\binom{j}{q}X^{j-q}$ for $j\ge q$, and to zero for $j<q$.

**Theorem (Ax approximation in A2) [Lean, read].** For every prime $p$, every subgroup $H\le G$, every $x\in\Omega$ and every $r\in\mathbb R$, if $|g(x)-x|\le r$ for every $g\in H$, there is one $y\in\Omega^H$ such that $|x-y|\le 16r$. The identity gives $r\ge0$, and the same choice of constant $16$ works for every prime and every subgroup. A2 states existence of a positive constant for each prime and supplies $16$ as the witness. [A2 theorem and its forwarding declaration](../sources/SOURCES.md#ax-nearby-fixed-points-source)

**Three estimates.** Let $T$ be a finite set in $\Omega$ of size $n$, contained in the closed ball of radius $r\ge0$ about $x$. Put $f_T(X)=\prod_{z\in T}(X-z)$.

1. For $0\le q\le n$, expanding $f_T(x+U)=\prod_{z\in T}(U+(x-z))$ expresses $D^{[q]}f_T(x)$ as the sum over all subsets of $T$ of size $n-q$ of the product of their $x-z$ factors. Every product has norm at most $r^{n-q}$. The ultrametric inequality gives $|D^{[q]}f_T(x)|\le r^{n-q}$. An empty product is $1$.
2. If $P$ has degree $d>0$ and leading coefficient $a$, choose a root $b$ minimizing $|b-x|$. In the splitting factorization each of the $d$ distances, counted with multiplicity, is at least $|b-x|$. Hence $|a|\,|b-x|^d\le |P(x)|$. This is A2's direct root supply and uses algebraic closedness and the multiplicative norm.
3. If $n>0$ and $0\le q\le n$, then $n|\binom nq|\ge1$. To see the integer estimate underneath A2's Mathlib call, count multiples of each $p^j$ in factorials. With $v_p(p)=1$ this gives
$$
v_p\left(\binom nq\right)=\sum_{j\ge1}
\left(\left\lfloor\frac n{p^j}\right\rfloor
-\left\lfloor\frac q{p^j}\right\rfloor
-\left\lfloor\frac{n-q}{p^j}\right\rfloor\right).
$$
Each summand is $0$ or $1$ by the floor addition rule and is zero for $p^j>n$. Thus $p^{v_p(\binom nq)}\le n$. The norm of $\binom nq$ in $\Omega$ is its $\mathbb Q_p$ norm, giving the estimate. [A2 estimates and pinned library inputs](../sources/SOURCES.md#ax-nearby-fixed-points-source)

**Proof by binary size bounds.** Set
$$
C_k=2^{4-(2k+4)/2^k},\qquad L_k=2^{(k+1)/2^k}\qquad(k\ge0).
$$
Then $C_0=1$, $C_{k+1}=C_kL_k$, and $L_k^{2^k}=2^{k+1}$. The difference of the two successive exponents of $C_k$ is $(k+1)/2^k$. Thus the losses multiply to $C_k=\prod_{j=0}^{k-1}L_j$, with $1\le C_k\le16$ since each $L_j\ge1$ and the exponent of $C_k$ is at most $4$.

Fix $H$ throughout. At level $k$ suppose a finite set $S$ of size at most $2^k$ contains the $H$-orbit of $x$ and every displacement is at most $r$. We prove that some $y\in\Omega^H$ satisfies $|x-y|\le C_k r$. At level $0$, the orbit contains $x$ by the identity and has at most one element. Take $y=x$.

For the passage from $k$ to $k+1$, first filter $S$ to the actual orbit $T$. Every $g\in H$ permutes $T$, since left multiplication by $g$ on $H$ is bijective. If $|T|\le2^k$, apply level $k$ with the same $x,r,T$ and use $C_k\le C_{k+1}$. Otherwise let $n=|T|$, $d=2^k$ and $q=n-d$, so $d<n\le2d$. The coefficients of $f_T$ are fixed by $H$ because $H$ permutes its linear factors. The same holds for $P=D^{[q]}f_T$, since its coefficients are obtained by multiplying coefficients of $f_T$ by integers. Its leading coefficient is $\binom nq\ne0$ and its degree is $d$.

The three estimates give a root $b$ of $P$ with
$$
|b-x|^d\le n\,|P(x)|\le n r^d\le 2^{k+1}r^d=(L_k r)^d .
$$
Thus $|b-x|\le L_k r$. All translates $g(b)$ are roots of $P$, since $P$ has fixed coefficients. The set of distinct roots of $P$ has size at most $d$, including when some roots repeat. For each $g\in H$ the decomposition $g(b)-b=g(b-x)+(g(x)-x)+(x-b)$ gives
$$
|g(b)-b|\le\max(|b-x|,r)\le L_k r ,
$$
using the isometry of $g$ on $\Omega$. Apply level $k$ to $b$ with the distinct root set of $P$ and radius $L_k r$. It yields one $y$ fixed by every element of the original $H$ and with $|b-y|\le C_k L_k r$. The ultrametric inequality then gives $|x-y|\le C_{k+1}r$, because $|x-b|\le L_k r$ and $C_k\ge1$.

For the initial finite set, take the distinct roots in $\Omega$ of the minimal polynomial of $x$ over $\mathbb Q_p$. Every $g\in G$ fixes its coefficients, so it contains the orbit. A2 takes $k$ equal to the size of this set, using $k\le2^k$. The uniform bound $C_k\le16$ finishes the proof. The argument also covers $r=0$, when every translate equals $x$. [A2 binary induction and final witness](../sources/SOURCES.md#ax-nearby-fixed-points-source)

#### From algebraic approximation to the completed fixed field

Put $F=\mathbb C_p$, write $\iota:\Omega\to F$ for the dense isometric embedding and $\tau_g$ for the extended isometric action. These maps satisfy $\tau_g(\iota(a))=\iota(g(a))$.

**Completion theorem.** For every subgroup $H\le G$ and every $u\in F$ fixed by all $\tau_g$ with $g\in H$, for every $\varepsilon>0$ there exists $y\in\Omega^H$ with $|u-\iota(y)|<\varepsilon$. Hence $F^H=\overline{\iota(\Omega^H)}$ for every subgroup. For $H$ closed in the Krull topology one can identify $H$ with $\operatorname{Gal}(\Omega/E)$ for $E=\Omega^H$ and write $F^H=\widehat E$ inside $F$. The forward inclusion is A2's `ax_sen_tate` [Lean, read]. The reverse inclusion follows from closedness of the fixed loci [Expository]. [Completion and Galois correspondence sources](../sources/SOURCES.md#ax-nearby-fixed-points-source)

**Proof.** A2 uses ordinary triangle inequalities in the completion. With $c=16$, take $\delta=\varepsilon/(2c+2)$ and choose $a\in\Omega$ with $|u-\iota(a)|<\delta$. For every $g\in H$, fixedness of $u$ and the isometry give
$$
|g(a)-a|=|\iota(g(a))-\iota(a)|
=|(u-\iota(a))-\tau_g(u-\iota(a))|\le2|u-\iota(a)|<2\delta .
$$
Use the algebraic theorem with radius $2\delta$. Its $y$ is fixed by $H$, and $|u-\iota(y)|<\delta+2c\delta<\varepsilon$. Conversely, each map $u\mapsto\tau_g(u)-u$ is continuous in $u$, so its zero set is closed. The intersection over $H$ contains $\iota(\Omega^H)$ and therefore its closure. This closure is a complete field containing the embedded fixed field densely, which identifies it with its completion. [A2 completion argument](../sources/SOURCES.md#ax-nearby-fixed-points-source)

#### Remarks and the two closure consumers

**Testing the radius and the loss.** Keep $\Omega$, its norm and the genuine absolute action in the $2$-adic example. If the displacement premise is deleted, taking $r=0$ demands $y=\sqrt{2}$ even though the nontrivial quadratic restriction moves it. With the displacement premise restored and $r=2^{-3/2}$, replacing $16$ by $1$ still fails, since every fixed point is at distance at least $2r$. The two examples measure losses in specific orbits. The theorem uses the uniform bound obtained from the binary proof.

**Where Krull closedness enters.** Each algebraic stabilizer is open and closed in $G$, since it contains the open subgroup fixing a finite normal extension containing the point. Consequently $\Omega^H=\Omega^{\overline H}$, where $\overline H$ denotes the Krull closure in $G$. Infinite Galois correspondence recovers $\overline H$ as $\operatorname{Gal}(\Omega/\Omega^H)$. For an explicit test, take the unramified quotient $G\to\operatorname{Gal}(\mathbb Q_p^{\mathrm{nr}}/\mathbb Q_p)=\widehat{\mathbb Z}$. The residue Frobenius generates each finite cyclic layer, so the image of $\mathbb Z$ is dense in this inverse limit and proper, since the limit maps onto the uncountable $\mathbb Z_p$. The inverse image $H$ of $\mathbb Z$ is dense by openness of the quotient map, and proper by surjectivity. Here $\Omega^H=\mathbb Q_p$ and $F^H=\mathbb Q_p$. Dropping closedness breaks $H=\operatorname{Gal}(\Omega/\Omega^H)$, while the completed fixed-field equality still holds. [Finite-layer proof in §6.4.37](#krull-closure-fixed-field) · [Closed-subgroup formulation and background](../sources/SOURCES.md#ax-nearby-fixed-points-source)

**The cyclotomic call in §6.4.35.** For the given core $C$, let $E_\infty$ be the union of its cyclotomic layers and $H_\infty$ its pointwise fixing subgroup. It is closed as an intersection of algebraic stabilizers. The character is trivial on $H_\infty$, so a vector satisfying the full-group twisted fixed equation is ordinarily fixed there. `TateTwist.full` invokes `GlobalTheory.MemLoc.ax_sen_tate` with exactly this subgroup. The algebraic identity $\Omega^{H_\infty}=E_\infty$ turns the closure witness into the algebraic approximant in the tower required by the two approximation steps. [Nonzero-twist consumer](#nonzero-tate-twist-vanishing) · [Exact call and algebraic input](../sources/SOURCES.md#ax-nearby-fixed-points-source)

**The weight-zero call in §6.4.34.** For the given finite intermediate field $K$, use $H=G_K$. `invariants_finExt` invokes `GlobalTheory.T.ax_sen_tate_complex_padic_fixed_closure` and uses $\Omega^{G_K}=K$. The $p$-adic base is complete and $K$ is finite-dimensional, so the isometric image of $K$ is complete and closed in $F$. Thus the closure witness gives an actual scalar of the same $K$. This supplies `cLTate_invariants_finiteExtension_mem` for the fixed residue; the existing two signed uses of twists and the filtration argument are in §§6.4.34–35. [Fixed-field consumer](#bdr-fixed-field) · [Exact call and completeness input](../sources/SOURCES.md#ax-nearby-fixed-points-source)

**Classical antecedent and reading scope.** Ax's original paper obtains the fixed field by finding zeros of derivatives in controlled disks and using induction and completion. A2 uses the binary loss bound given here. The pinned source map records the direct root proof, the algebraic and completion bodies, and the library interfaces for the norm and Galois correspondence. Full dependency replay, compiled `Main` reachability and independent review remain [Open]. [Original pages and exact declarations](../sources/SOURCES.md#ax-nearby-fixed-points-source)

---

<a id="krull-closure-fixed-field"></a>

### 6.4.37 What the fixed field remembers about a subgroup

An automorphism of an algebraic extension can be tested on finitely many algebraic elements at a time. Suppose that on every such test an automorphism agrees with some member of a subgroup $H$. Then any element fixed by all of $H$ is also fixed by that automorphism. The Krull topology makes these finite tests into neighbourhoods. The fixed field determines precisely the Krull closure of $H$. [Pinned declarations and classical references](../sources/SOURCES.md#krull-closure-fixed-field-source)

#### A finite example by signs

Take $L=\mathbb Q(a,b)$ with $a^2=2$ and $b^2=3$. If $b=r+sa$ for rational $r,s$, squaring gives $2rs=0$ and $r^2+2s^2=3$. The resulting possibilities require $3$ or $3/2$ to be a rational square, which their odd $3$-adic valuation excludes. Thus $1,a,b,ab$ is a basis. The field $L$ splits the separable polynomial $(X^2-2)(X^2-3)$ over $\mathbb Q$. Its four automorphisms are the independent sign changes of $a$ and $b$. Write $s$ for the change of sign of $a$ and $t$ for that of $b$.

On the last three coordinates of $u+va+wb+zab$, the sign triples for $s,t,st$ are respectively $(-,+,-)$, $(+,-,-)$ and $(-,-,+)$. Equating coefficients gives all five fixed fields. The product of two different nonidentity elements gives the third, so a proper nontrivial subgroup contains just one of them. Fixing any of the three quadratic fields amounts to fixing its displayed generator.

| Subgroup $H$ | Fixed coefficients allowed | $L^H$ | Automorphisms fixing $L^H$ |
|---|---|---|---|
| $\{1\}$ | $u,v,w,z$ | $L$ | $1$ |
| $\langle s\rangle$ | $u,w$ | $\mathbb Q(b)$ | $1,s$ |
| $\langle t\rangle$ | $u,v$ | $\mathbb Q(a)$ | $1,t$ |
| $\langle st\rangle$ | $u,z$ | $\mathbb Q(ab)$ | $1,st$ |
| $\langle s,t\rangle$ | $u$ | $\mathbb Q$ | $1,s,t,st$ |

The three quadratic fields are pairwise incomparable by the basis computation. Together with the top and bottom fields they give the entire intermediate-field lattice by finite Galois correspondence. The Krull topology here is discrete, because the fixing subgroup of the finite layer $L$ is $\{1\}$. For a smaller separating layer, take $H=\langle s\rangle$, $g=t$ and $E=\mathbb Q(b)$. The restriction image of $H$ on $E$ is trivial and $g|_E$ changes the sign of $b$. The element $b$ itself witnesses the separation.

#### The Krull topology and finite restriction

Let $L/k$ be an algebraic Galois extension, so it is normal and separable, and put $G=\operatorname{Gal}(L/k)$. For an intermediate field $M$ write $G_M$ for its pointwise fixing subgroup of $G$. For a subgroup $H\le G$ write $L^H$ for the field of elements fixed by every member of $H$. These operations reverse inclusions, and $M\subseteq L^H$ if and only if $H\subseteq G_M$.

**Definition.** A neighbourhood basis at $1$ in the Krull topology consists of $G_D$ for finite intermediate extensions $D/k$. At $g$ the basis consists of the left cosets $gG_D$. The compositum of two finite intermediate fields is finite, and its fixing subgroup is the intersection of the two fixing subgroups. Each $G_D$ is open, and each is closed since its complement is a union of other open left cosets.

[§6.4.42 derives these neighbourhoods from the group filter basis axioms](#group-filter-basis-to-krull-topology).

One may refine these neighbourhoods to finite Galois layers. Choose finitely many generators of a given $D/k$, for instance a $k$-basis of $D$. Adjoin to $k$ all roots in $L$ of their minimal polynomials. Normality of $L/k$ puts these roots in $L$ and separability makes each minimal polynomial separable. The resulting splitting field $E$ is finite Galois over $k$, contains $D$, and satisfies $gG_E\subseteq gG_D$. This construction applied to $D=k(x)$ gives a finite Galois layer through any specified $x\in L$. [Krull basis and normal-closure construction](../sources/SOURCES.md#krull-closure-fixed-field-source)

**Lemma (restriction and fixed fields).** For a normal intermediate extension $E/k$, restriction gives a homomorphism $\rho_E:G\to\operatorname{Gal}(E/k)$ with kernel $G_E$. For every subgroup $H\le G$, put $H_E=\rho_E(H)$. Inside $L$ one has
$$
E^{H_E}=E\cap L^H.
$$
The coset $gG_E$ is the full fiber of $\rho_E(g)$ and meets $H$ exactly when $\rho_E(g)\in H_E$.

**Proof.** Normality makes $E$ stable under every $k$-automorphism of $L$ and its inverse. Consequently restrictions are automorphisms of $E$, composition restricts, and the kernel consists precisely of the automorphisms acting as the identity on $E$. For $x\in E$, the equations $\rho_E(h)(x)=x$ for all $h\in H$ say exactly $h(x)=x$ for all $h\in H$. Equality of the restrictions of $g$ and $h$ is equivalent to $g^{-1}h\in G_E$. This proves the assertions about the fiber and the image, using only restrictions of actual members of $H$. [Restriction and the lifted fixed field](../sources/SOURCES.md#krull-closure-fixed-field-source)

#### Recovery from the algebraic fixed field

**Theorem.** For every subgroup $H\le G$, with $\overline H$ its Krull closure in $G$,
$$
L^H=L^{\overline H},
\qquad G_{L^H}=\overline H .
$$
In particular $G_{L^H}=H$ if and only if $H$ is closed. The closed-subgroup equality is `InfiniteGalois.fixingSubgroup_fixedField` [Lean, read]. Its parameter `H : ClosedSubgroup Gal(K/k)` includes the closedness proof `H.isClosed'`, and `[IsGalois k K]` is the ambient hypothesis. The right side `H.1` is the underlying subgroup. [Exact Lean signature and proof](../sources/SOURCES.md#krull-closure-fixed-field-source)

**Proof.** The neighbourhood basis and the restriction lemma show that $g\in\overline H$ if and only if $\rho_E(g)\in H_E$ for every finite Galois layer $E/k$. The intersection of these inverse images is a subgroup, so $\overline H$ is a subgroup. For $x\in L$, choose a finite Galois layer containing $x$. Its fixing subgroup $G_E$ lies in the stabilizer of $x$, so the stabilizer and its complement are unions of open left cosets of $G_E$. Hence the stabilizer is closed. Every stabilizer containing $H$ contains $\overline H$. This proves $L^H\subseteq L^{\overline H}$, and the reverse inclusion follows from $H\subseteq\overline H$. Intersecting point stabilizers also shows that $G_M$ is closed for every intermediate field $M$, and that $\overline H\subseteq G_{L^H}$.

Now take $g\notin\overline H$. Choose a neighbourhood $gG_D$ disjoint from $H$, and then choose a finite Galois $E/k$ containing $D$ by the normal-closure construction. The refined coset $gG_E$ is still disjoint from $H$. Thus $g|_E\notin H_E$. The finite subgroup-side Galois theorem gives $\operatorname{Gal}(E/E^{H_E})=H_E$ as a subgroup of $\operatorname{Gal}(E/k)$. By definition of this fixing subgroup there exists $x\in E^{H_E}$ with $g|_E(x)\ne x$. The restriction lemma places that same $x$ in $L^H$, and $g(x)\ne x$ in $L$. Thus $g\notin G_{L^H}$.

The pinned proof starts with a closed $H$ and uses $G\setminus H$ as the neighbourhood of $g$. It chooses $D$, refines to its normal closure $E$, and argues by contradiction. If $g$ fixed $L^H$, it would fix $E^{H_E}$. Finite recovery would give $h\in H$ with $h|_E=g|_E$, hence $h=g(g^{-1}h)\in gG_E$. The proof above gives the corresponding finite field witness for each $g$ outside the closure. [Finite separation in the production body](../sources/SOURCES.md#krull-closure-fixed-field-source)

For any intermediate field $M$, the already established field-side identity is $L^{G_M}=M$. Together with closedness of $G_M$ and the theorem just proved, this gives inverse inclusion-reversing maps between intermediate fields and closed subgroups. For an open subgroup $H$, the separate finite-degree statement gives $[G:H]=[L^H:k]<\infty$. A closed subgroup can have infinite index and fix a field of infinite degree. [Both directions and the open-subgroup scope](../sources/SOURCES.md#krull-closure-fixed-field-source)

#### The Frobenius tower and the role of closedness

Let $k=\mathbb F_q$, where $q$ is a prime power, and $L=\overline{\mathbb F}_q$. For $n\ge1$ write $E_n$ for the roots of $X^{q^n}-X$ in $L$. The derivative is $-1$, so there are $q^n$ distinct roots. They form a field because the $q^n$-power map is a field endomorphism. Hence $E_n/k$ is finite Galois of degree $n$. Every element of $L$ generates a finite field over $k$. A field of cardinality $q^n$ satisfies the Frobenius equation by the order of its multiplicative group, and thus equals $E_n$ inside $L$.

Let $F:x\mapsto x^q$ be arithmetic Frobenius. On $E_n$ it has order $n$, since $F^n$ is the identity there and for $0<j<n$ the polynomial $X^{q^j}-X$ has too few roots to vanish on $E_n$. Thus $F|_{E_n}$ generates the order-$n$ Galois group. For $n\mid m$ one has $E_n\subseteq E_m$ by iteration of $F^n$. Conversely inclusion implies divisibility by the degree formula. Restriction takes the exponent of $F$ modulo $m$ to its reduction modulo $n$. Each compatible family of exponents acts on the union by the corresponding powers, with inverse given by the negative exponents. Every automorphism gives such a family. Since the $E_n$ exhaust the finite layers, this identifies $G$ with $\widehat{\mathbb Z}=\varprojlim_n\mathbb Z/n\mathbb Z$ in its inverse-limit topology.

On $E_n$, the group generated by $F^d$ has fixed field $E_{\gcd(d,n)}$. Indeed, Bézout's identity writes $F^{\gcd(d,n)}$ as a product of powers of $F^d$ and $F^n$, so any element of $E_n$ fixed by $F^d$ is fixed by $F^{\gcd(d,n)}$. Conversely $\gcd(d,n)$ divides $d$, so fixedness under $F^{\gcd(d,n)}$ implies fixedness under $F^d$. This also covers $d=0$.

**A closed subgroup of infinite index.** Let $J$ be the intersection of the kernels of reduction modulo $2^r$ for $r\ge1$, so $J$ is closed. For $n=2^e m$ with $m$ odd, its image $J_n$ in $\mathbb Z/n\mathbb Z$ consists exactly of the multiples of $2^e$. To attain any prescribed residue modulo $m$, choose an integer representing it, use that integer at every odd modulus, and impose zero at all powers of $2$. The Chinese remainder theorem gives a compatible tuple. Taking $d=2^e$ in the fixed-field calculation gives
$$
E_n^{J_n}=E_{2^e},\qquad L^J=\bigcup_{e\ge0}E_{2^e}.
$$
Fixing the union is equivalent to having zero residue modulo every $2^e$, so its fixing subgroup is precisely $J$. The union has unbounded finite degrees, and reduction modulo $2^r$ exhibits at least $2^r$ cosets of $J$ for every $r$. The element $1$ of $\widehat{\mathbb Z}$ acts as $F$ and is separated from $J$ at $n=2$. At $q=2$ a root $u$ of $X^2+X+1$ lies in $E_2$ and $F(u)=u^2=u+1$, an explicit moved element of $L^J$.

**Delete closedness.** In the same extension take $H=\mathbb Z\subset\widehat{\mathbb Z}$, the subgroup of integer powers of $F$. At every $n$, every residue is attained by an integer, so the image is the whole cyclic group and the neighbourhood test gives $\overline H=G$. The inclusion is strict. The tuple with zero residues at powers of $2$ and residues $1$ at odd moduli is compatible by the Chinese remainder theorem. An integer representing it would be divisible by every power of $2$, hence zero, and would also be $1$ modulo $3$. At every layer $E_n$, both $H$ and $G$ therefore fix exactly $\mathbb F_q$, by the calculation for $d=1$. Passing to the union gives $L^H=L^G=\mathbb F_q$ and $G_{L^H}=G\supsetneq H$. The failed conclusion is subgroup recovery. Ax–Sen–Tate concerns the completed fixed field of a $p$-adic action and remains valid for arbitrary subgroups in §6.4.36. [Finite fields and the classical infinite correspondence](../sources/SOURCES.md#krull-closure-fixed-field-source)

#### The two closures in the $p$-adic setting

Return to $\Omega=\overline{\mathbb Q}_p$, $G=\operatorname{Gal}(\Omega/\mathbb Q_p)$ and the isometric embedding $\iota:\Omega\to\mathbb C_p$. For an arbitrary subgroup $H$, §6.4.36 gives $\mathbb C_p^H=\operatorname{cl}_{\mathbb C_p}(\iota(\Omega^H))$, with closure in the $p$-adic metric. The result here says that the algebraic fixed field determines the subgroup $\operatorname{cl}_G(H)$ in the Krull topology. For a closed $H$ and $M=\Omega^H$, this gives $H=\operatorname{Gal}(\Omega/M)$.

In the existing `TateTwist.full` call, $M$ is the union of the cyclotomic layers and $H=G_M$. This subgroup is Krull closed, and the field-side identity identifies $\Omega^H$ with that same $M$. Ax–Sen–Tate then supplies the metric closure used to select an approximant from the tower. The weight-zero call `invariants_finExt` uses the same field-side identity with the given finite intermediate field $K$ and $H=G_K$. There finite-dimensional completeness makes the image of $K$ closed in $\mathbb C_p$. These calls use the field-side identity and the completion theorem. The subgroup-side result explains the algebraic recovery assertion in the Ax remark. [Ax–Sen–Tate section](#ax-nearby-fixed-points) · [Exact consumer sites](../sources/SOURCES.md#krull-closure-fixed-field-source)

<a id="perfection-teichmuller-limit"></a>

### 6.4.38 The Teichmüller lift from arbitrary representatives

**Motivation.** In §6.4.32 the cyclotomic root at position $m$ is recovered from the tail of a sequence of residues. A residue determines a lift only up to an error in the defining ideal. Why does taking a large $p$-power of a representative of a deep root determine a particular element of the original ring? The answer is that each application of the $p$-power map multiplies the ideal of the error by one more copy of the defining ideal. [The fitted-core root identification](#fitted-local-period-core)

#### Two calculations

**A unit in the five-adic integers.** Take $R=\mathbb Z_5$ and $I=5\mathbb Z_5$. This ring is separated and precomplete for $I$ since it is the inverse limit of the rings $\mathbb Z/5^r\mathbb Z$. Frobenius is the identity on $\mathbb F_5$, so $x=(2,2,\ldots)$ is a compatible sequence. Choosing the representative $2$ at each stage gives the powers $a_n=2^{5^n}$. Choosing $7$ instead gives $b_n=7^{5^n}$. The first two rows start with $2^5=32$ and $7^5=16807$. Modulo $125$, $16807\equiv57=32+25$, so $16807^5\equiv32^5\equiv57\pmod{125}$. The first congruence follows by expanding $(32+25)^5$ and the second by successive squaring. For the next row, modulo $625$ we have $32^2\equiv399$, $399^2\equiv451$ and $451\cdot32\equiv57$. Also $16807\equiv557=57+500$ modulo $625$. Its fifth power is congruent to $57^5$, which is $182$ modulo $625$ since $57^2\equiv124$ and $124^2\equiv376$.

| $n$ | Modulus $5^{n+2}$ | $a_n$ | $b_n$ | $a_{n+1}$ | $b_{n+1}$ |
|---|---:|---:|---:|---:|---:|
| 0 | 25 | 2 | 7 | 7 | 7 |
| 1 | 125 | 32 | 57 | 57 | 57 |
| 2 | 625 | 57 | 182 | 182 | 182 |

Thus both choices give the residues $2,7,57$ at precisions $5,25,125$. At the three rows the errors $a_{n+1}-a_n$ and $b_n-a_n$ are $5,25,125$ modulo the recorded modulus. The exact error $a_1-a_0$ is $30$, and $a_2-a_1=33554400$. The common limit $u=x^\sharp$ has $u^2=-1$. Indeed, $4^{5^n}$ tends to $-1$ because $4\equiv -1\pmod 5$ and the $n$-fold power congruence proved below applies to $4$ and $-1$. The coordinatewise square of $x$ is the constant residue $4$, whose lift is $-1$ using the constant representative $-1$. This gives $(x^2)^\sharp=(x^\sharp)^2=-1$. The sum $x+x$ has the same residue sequence as $x^2$, so $(x+x)^\sharp=-1\equiv24\pmod{25}$ while $2x^\sharp\equiv14\pmod{25}$.

**A moving Frobenius root over a perfect residue field.** Take $p=3$, $R=\mathbb Z_3[i]=\mathbb Z_3[T]/(T^2+1)$, where $i$ is the class of $T$, and $I=3R$. The basis $1,i$ identifies $I^r$ with $3^r\mathbb Z_3\oplus 3^r\mathbb Z_3$. Completeness and separation hold coefficientwise. The quotient $S=\mathbb F_3[T]/(T^2+1)$ is a field of nine elements because the squares in $\mathbb F_3$ are $0,1$. Writing $j$ for the residue of $i$, Frobenius sends $a+bj$ to $a-bj$ for $a,b\in\mathbb F_3$. It is an involution, so $S$ is perfect. The sequences $x_n=(-1)^n j$ and $y_n=-(-1)^n j$ both satisfy the root relation, and neither is constant.

For $x$, the exact representatives $s_n=(-1)^n i$ satisfy $s_{n+1}^3=s_n$, so $s_n^{3^n}=i$ for every $n$. Perturb them to $r_n=3+s_n$. The first three powered representatives and errors are

| $n$ | $r_n^{3^n}$ | $r_n^{3^n}-i$ |
|---|---|---|
| 0 | $3+i$ | $3$ |
| 1 | $18-26i$ | $9(2-3i)$ |
| 2 | $-30672+7696i$ | $27(-1136+285i)$ |

For the last row, $(3+i)^3=18+26i$ and cubing once more gives $18(18^2-3\cdot26^2)+26(3\cdot18^2-26^2)i$. The successive differences in these rows are $15-27i$ and $-30690+7722i$, in $3R$ and $9R$, respectively. For all $n$ the power congruence gives $r_n^{3^n}-i\in3^{n+1}R$, so both choices yield $x^\sharp=i$. For $y$, the exact representatives $-s_n$ give $y^\sharp=-i$. Their products with $s_n$ are exactly $1$ at every position, so $(xy)^\sharp=1=i(-i)$.

Write $\mathbf 1$ for the constant sequence $1$. At position $1$, the representative $1-i$ of $(\mathbf 1+x)_1$ gives $(1-i)^3=-2-2i$. Consequently $(\mathbf 1+x)^\sharp\equiv-2-2i\pmod{9R}$, while $\mathbf 1^\sharp+x^\sharp=1+i$. Their residue difference is $-3(1+i)$, which is nonzero modulo $9R$ by the basis $1,i$. Both examples exhibit multiplication and the failure of addition in the original ring. [Expository]

#### Definitions

Let $p$ be prime, $R$ a commutative ring with identity and $I$ an ideal, with $p\cdot 1_R\in I$ and $S=R/I$ of characteristic $p$. Write $q:R\to S$ for the quotient map and $a\equiv b\pmod J$ for $a-b\in J$. In the pinned Lean declaration the hypothesis `CharP (R ⧸ I) p` supplies $p\cdot1_R\in I$. A point of $\operatorname{Perfection}(S,p)$ is a sequence $x=(x_n)_{n\ge0}$ in $S$ with $x_{n+1}^p=x_n$. The ring operations are coordinatewise because Frobenius is a ring map on $S$. [Lean, read] [Pinned definitions and coefficient maps](../sources/SOURCES.md#perfection-teichmuller-limit-source)

Put $I^0=R$. A sequence $A_k$ in $R$ is adic Cauchy in the indexing used here if $A_b\equiv A_a\pmod{I^a}$ whenever $b\ge a$. Precompleteness means every such sequence admits an $L\in R$ with $A_k\equiv L\pmod{I^k}$ for all $k$. Separation means $\bigcap_{k\ge0}I^k=0$. In the pinned Mathlib API, `IsAdicComplete I R` bundles both properties. For the ring module the submodule $I^k\cdot R$ is $I^k$. [Lean, read] [Adic completion definitions](../sources/SOURCES.md#perfection-teichmuller-limit-source)

#### Lemma (gain under a power)

If $J\subseteq I$ and $u-v\in J$, then $u^p-v^p\in JI$. In particular, if $q(u)=q(v)$, then for every $n\ge0$,
$$
u^{p^n}-v^{p^n}\in I^{n+1}.
$$

**Proof.** Factor $u^p-v^p=(u-v)\sum_{j=0}^{p-1}u^{p-1-j}v^j$. Modulo $I$ the sum becomes $p\,q(v)^{p-1}=0$, since $q(u)=q(v)$ and $q(p\cdot1_R)=0$. The two factors lie in $J$ and $I$, respectively. For the iteration, $n=0$ gives $u-v\in I$ since $p^0=1$. If the difference at stage $n$ lies in $I^{n+1}$, apply the first part with $J=I^{n+1}\subseteq I$ to the two $p^n$-th powers. This gives the difference in $I^{n+2}$. The positive power $n+1$ is essential to the inclusion $J\subseteq I$. [Lean, read] [`SModEq.pow_mul_of_le`, `pow_add_one`, `pow_pow_add_one`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/SModEq/Pow.lean#L17-L42)

<a id="uniform-adic-lift-from-the-perfection"></a>

#### Theorem (uniform adic lift from the perfection)

Assume $R$ is $I$-adically precomplete. For each $x\in\operatorname{Perfection}(S,p)$ there is an element $x^\sharp\in R$ such that for every $n\ge0$ and **every** $r$ with $q(r)=x_n$,
$$
x^\sharp-r^{p^n}\in I^{n+1}.
$$
For any $b\ge a\ge0$ and any representatives $s,r$ of $x_b,x_a$, respectively, $s^{p^b}-r^{p^a}\in I^{a+1}$. In particular, at precision $I^k$ with $k\ge1$, every choice from any index $n\ge k-1$ yields the same residue of $x^\sharp$. Thus for any sequence of representatives $(r_n)$, the sequence $r_n^{p^n}$ converges $I$-adically to $x^\sharp$. When $k=0$, the quotient by $I^0=R$ has one element, so no lower bound on the index is needed.

If $R$ is also $I$-adically separated, $x^\sharp$ is unique. More generally, if $L\in R$ admits for every sufficiently large $n$ some representative $r_n$ of $x_n$ with $r_n^{p^n}\equiv L\pmod{I^{n+1}}$, then $L=x^\sharp$. The resulting map is multiplicative, carries $0$ to $0$ and $1$ to $1$, and satisfies $q(x^\sharp)=x_0$. If $v=(v_n)$ is an exact $p$-power-compatible sequence in $R$, the lift of $(q(v_n))$ is $v_0$.

**Proof.** Choose a representative $t_n$ of $x_n$ at each position. Mathlib's `teichmullerAux` uses the quotient representative `.out` for $t_n$, and puts
$$
A_0=1,\qquad A_{n+1}=t_n^{p^n}.
$$
The congruence $A_1\equiv A_0\pmod{I^0}$ holds because $I^0=R$. At a positive index $k=n+1$, the two terms are $t_n^{p^n}$ and $(t_{n+1}^p)^{p^n}$. Their bases agree modulo $I$ by the root relation. The lemma gives $A_{k+1}\equiv A_k\pmod{I^k}$. Adding successive differences gives $A_b\equiv A_a\pmod{I^a}$ for all $b\ge a$, since $I^j\subseteq I^a$ for $j\ge a$. Alternatively, for arbitrary endpoint representatives at positions $b\ge a$ in the *root sequence*, $q(s^{p^{b-a}})=x_a=q(r)$ by iterating the root relation. The lemma at exponent $p^a$ gives the asserted endpoint estimate, including $b=a$. [Lean, read] [`teichmullerAux`, `teichmullerAux_sModEq`, `teichmullerCauchy`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Teichmuller.lean#L29-L47)

Precompleteness applied to $A$ gives $L\equiv A_k\pmod{I^k}$ for all $k$. This is `exists_teichmullerFun`, and `teichmullerFun` chooses such an $L$. For an arbitrary representative $r$ of $x_n$, take the congruence at $k=n+1$. Then the lemma compares $t_n^{p^n}$ with $r^{p^n}$ modulo the very same $I^{n+1}$. Transitivity gives the uniform bound for $L$. In inverse-limit terms, for each $k\ge1$ the residue of $t_{k-1}^{p^{k-1}}$ in $R/I^k$ is fixed by the endpoint estimate. Reducing the residue at level $k+1$ to level $k$ gives this same class. Precompleteness gives a common lift of all these classes in $R$. At $n=0$ the representative occurs unpowered in $A_1$, and the congruence is modulo $I$. [Lean, read] [`exists_teichmullerFun`, `teichmullerFun`, `teichmullerFun_sModEq`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Teichmuller.lean#L49-L70)

Suppose a candidate $L'$ has witnesses for all $n\ge N$. For an arbitrary precision $I^k$, choose $n=\max(k,N)$. Compare $L$ and $L'$ with the *same* witnessed power at index $n$. Their difference lies in $I^{n+1}\subseteq I^k$. Separation forces equality. This proves `teichmullerFun_spec'`. The all-indices criterion `teichmullerFun_spec` uses $N=0$. It follows also that an ordinarily convergent adic sequence of these powers has limit $L$, since the uniform bound gives convergence to $L$ at each fixed precision and separation gives uniqueness. [Lean, read] [The two uniqueness criteria](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Teichmuller.lean#L74-L92)

At each $n$, pick representatives $r_n,s_n$ of $x_n,y_n$. The product $r_ns_n$ represents $(xy)_n$, and $(r_ns_n)^{p^n}=r_n^{p^n}s_n^{p^n}$. The two uniform congruences give
$$
(r_ns_n)^{p^n}\equiv x^\sharp y^\sharp\pmod{I^{n+1}}
$$
because reduction modulo $I^{n+1}$ preserves products. The all-indices criterion now identifies $(xy)^\sharp$ with $x^\sharp y^\sharp$. The constant representative $1$ gives the identity law and the constant representative $0$ gives the zero law since $p^n>0$, including for $n=0$. Lean first packages the map as the monoid homomorphism `teichmuller`, then as the monoid-with-zero homomorphism `teichmuller₀`. The specialized `spec` and `spec'` lemmas for each are the same uniqueness criteria. For $I=(p)$, `PreTilt.untilt` uses the monoid homomorphism presentation. [Untilting wrapper](../sources/SOURCES.md#perfection-teichmuller-limit-source) [Lean, read] [Multiplicative packaging and specifications](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Teichmuller.lean#L94-L159)

For the final coefficient identity use $n=0$ in the bound. It says $x^\sharp\equiv r\pmod I$ for a representative of $x_0$, so the quotient map composed with the lift is coefficient zero. For an exact tower $v$, $v_n^{p^n}=v_0$ by induction, and $v_n$ witnesses the all-indices criterion with equality. This is the computation behind `teichmuller₀_mapMonoidHom_idealQuotientMk`. [Lean, read] [Exact lifts and coefficient compatibility](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Teichmuller.lean#L161-L189)

#### Remarks

**Precompleteness and separation do distinct work.** Delete separation by taking $R=\mathbb Z_5\times\mathbb F_5$ and $I=5\mathbb Z_5\times\mathbb F_5$. For $k\ge1$, $I^k=5^k\mathbb Z_5\times\mathbb F_5$. The quotient is $\mathbb F_5$, and $5\cdot1_R\in I$. An adic Cauchy sequence has a first-coordinate limit in $\mathbb Z_5$ with the prescribed precisions, and any second coordinate works. Thus $R$ is precomplete. The constant sequence of representatives $(1,1)$ of the unit residue has powered terms $(1,1)$, and both $(1,1)$ and $(1,0)$ meet every congruence. Their difference survives in the intersection of all powers of $I$.

Delete precompleteness by taking $R=\mathbb Z$, $I=(5)$. This ring is separated, its quotient has characteristic $5$, and $5\in I$. For the constant residue $2$, the powered representatives $a_n=2^{5^n}$ satisfy the Cauchy estimates. If an integer $L$ met the uniform congruences then $L^2\equiv4^{5^n}\equiv-1\pmod{5^{n+1}}$ for every $n$. The second congruence uses the lemma on $4$ and $-1$. Separation would give $L^2=-1$ in $\mathbb Z$, which is impossible. The shifted auxiliary sequence therefore has no limit in $\mathbb Z$. [Expository]

**The same tail in `eps_root`.** Fix the prime $\ell$, the given $P$ and $AI:\mathrm{LocAinf}(\ell,P)$, and let $R=\mathcal O_{\mathbb C_\ell}$ and $I=(\ell)$. The archive supplies the $I$-adically complete ring of integers. In `rootT`, take $x=(\varphi^{-1})^m AI.\varepsilon$, where $\varphi$ is Frobenius on the perfection. Inverse Frobenius shifts the sequence one place to the left because taking the $\ell$-th power restores the original coordinates. Therefore $x_n=q(AI.\zeta(m+n))$, by `zeta_coeff_root_iterate` and `AI.ε_coeff`. The witnesses in `eps_root` are the representatives $AI.\zeta(m+n)$. Iterating `AI.ζ_succ` gives their $\ell^n$-th powers *equal* to $AI.\zeta(m)$, also for $n=0$. They supply the witnesses at all the required precisions for `Perfection.teichmuller_spec`. Thus $\operatorname{rootT}(AI.\varepsilon,m)=AI.\zeta(m)$ in $R$. Moreover, every other representative of that shifted coordinate has $\ell^n$-th power congruent to this same root modulo $(\ell)^{n+1}$. Finally `AI.ζ_eq` takes the equality to $\mathbb C_\ell$ and returns the image of $P.\zeta_Q(m)$ for the same $P$. The fit in §6.4.32 uses `eps_root AI` directly, including its zero-index evaluation. [Lean, read] [`ExistsFinExt.lean:29–38,159–167` and the input instances](../sources/SOURCES.md#perfection-teichmuller-limit-source)

**Classical context.** Fontaine constructs the compatible lifts by taking power limits in the $p$-adically complete setting. Brinon and Conrad prove the representative-independent shifted limit and describe its multiplication and addition. The pinned Lean construction above uses an arbitrary ideal $I$ under the stated adic hypotheses. Its source is `Mathlib/RingTheory/Teichmuller.lean`, and the map lands in $R$. The separate `WittVector.teichmuller` lands in a Witt-vector ring. [Paper] [Fontaine, *Astérisque* 223 (1994), Exposé II, §1.2.2, pp. 62–63](https://www.numdam.org/item/AST_1994__223__59_0/) · [Brinon–Conrad, CMI summer school preliminary notes (2009), Proposition 4.3.1 and Remark 4.3.2, p. 52](https://math.stanford.edu/~conrad/papers/notes.pdf) · [Pinned source record](../sources/SOURCES.md#perfection-teichmuller-limit-source)

<a id="perfection-exact-root-towers"></a>

### 6.4.39 Recovering exact root towers from their residues

For irreducibility of the polynomial equations in the square-root example, see the [Eisenstein companion](EISENSTEIN_IRREDUCIBILITY_AND_SHIFTED_POLYNOMIALS_TEXTBOOK_EN.md).

**Motivation.** The Teichmüller map of §6.4.38 takes a compatible sequence of residues and gives one element of the original ring. To recover a whole tower of roots, apply that map to each tail. The resulting elements must satisfy the power relations as equalities in the ring. We will show that they do and that every compatible sequence of residues has exactly one such lift. [The Teichmüller lift](#perfection-teichmuller-limit)

#### Two examples

**Constant residues in the three-adic integers.** Take $R=\mathbb Z_3$ and $I=3R$. The inverse-limit description by $\mathbb Z/3^k\mathbb Z$ gives completeness and separation. Frobenius on $\mathbb F_3$ fixes every element, since $0^3=0$, $1^3=1$ and $2^3\equiv2\pmod3$. Every residue tower is therefore constant. For the residues $0$ and $1$, take the same representatives at all depths. All their positive powers are unchanged, so their exact lifts are constant $0$ and constant $1$. For the residue $2$, the tail beginning at any position $m$ is again constant $2$. Using $-1$ as a representative at every depth $k$, its $3^k$-th power is $-1$ since $3^k$ is odd. Thus every recovered coordinate is $-1$, with $(-1)^3=-1$. With the representative $2$ at depths $0,1,2$, the powers $2,8,512$ reduce to $2,8,26$ modulo $3,9,27$, respectively. These are the same three residues of $-1$. At every higher depth the previously proved estimate applies to $2$ and $-1$. [Expository]

**A tower of square roots in a complete extension.** Let $K=\mathbb C_2$, the completion of an algebraic closure of $\mathbb Q_2$. Normalize the extended valuation by $v(2)=1$, with $v(0)=+\infty$. Take $R=\{a\in K:v(a)\ge0\}$ and $I=2R$. For $k\ge1$, $I^k=\{a\in R:v(a)\ge k\}$ by division by $2^k$. An $I$-adic Cauchy sequence converges in $K$, the limit belongs to the closed unit ball $R$, and the bounds at each $I^k$ pass to the limit. The intersection of the $I^k$ is zero since a nonzero element has finite valuation. The quotient has characteristic $2$ because $2$ vanishes and $1$ survives. [Expository]

Start with $a_0=2$ and choose $a_{m+1}$ in the algebraic closure with $a_{m+1}^2=a_m$. The relation $2v(a_{m+1})=v(a_m)$ gives $v(a_m)=2^{-m}$. All terms lie in $R$. The residue tower $x_m=q(a_m)$ has $x_0=0$ and $x_m\ne0$ for every $m\ge1$, since $v(a_m)<1$. In particular $x_1$ is nonzero and square-zero in $R/I$. For the coordinate at $m$, take the representatives $a_{m+k}$ at each depth $k$ of the tail. Repeated squaring gives
$$
a_{m+k}^{2^k}=a_m.
$$
The recovered tower is $(2,a_1,a_2,\ldots)$, with $a_1^2=2$, $a_2^2=a_1$ and $a_2^4=2$. The depth-one perturbed representative yields
$$
(a_{m+1}+2)^2=a_m+4(a_{m+1}+1),
$$
so it recovers $a_m$ modulo $4R$ for every $m$. At depth two, $a_{m+2}+2$ first squares to $a_{m+1}+4(a_{m+2}+1)$. Squaring again gives $a_m$ modulo $8R$, since the cross term is a multiple of $8$ and the squared error a multiple of $16$. The zero residue tower and $x$ both start at residue zero. Their recovered zeroth terms are $0$ and $2$, respectively. [Expository]

#### Definitions and the shift

Let $p$ be prime, let $R$ be any commutative ring with identity, and let $I$ be an ideal such that $S=R/I$ has characteristic $p$. Assume that $R$ is $I$-adically precomplete and separated, as bundled by `IsAdicComplete I R`. Write $q:R\to S$ for reduction. For a commutative monoid $M$ put
$$
T_M=\operatorname{Perfection}(M,p)
=\{(v_n)_{n\ge0}:v_n\in M,\ v_{n+1}^p=v_n\text{ for all }n\}.
$$
Multiplication and the identity tower are coordinatewise. Use the multiplicative monoids of $R$ and $S$ to form $T_R$ and $T_S$. The root relations in $T_R$ are equalities in $R$. In $T_S$, addition is also coordinatewise because Frobenius on $S$ preserves addition. The general hypotheses give $T_R$ the coordinatewise multiplicative structure used here. [Lean, read] [Perfection, multiplication and coefficients](../sources/SOURCES.md#perfection-exact-root-towers-source)

**Shift lemma.** For $v\in T_M$ set $(sv)_n=v_{n+1}$. The root relation at $n+1$ makes $sv$ a tower, and the shift preserves products and the identity. The coordinatewise $p$-power map on $T_M$ has $s$ as its inverse. At each $n$, both $(s(v^p))_n$ and $((sv)^p)_n$ equal $v_{n+1}^p=v_n$. Induction gives $(s^m v)_n=v_{n+m}$. On $T_S$ this is inverse Frobenius on the perfection. It exists by compatibility in the perfection without requiring Frobenius bijectivity on $S$ itself. [Lean, read] [The monoid shift and its Frobenius form](../sources/SOURCES.md#perfection-exact-root-towers-source)

#### Theorem (reduction of exact root towers)

Under the stated hypotheses, coordinatewise reduction is a multiplicative equivalence
$$
Q:T_R\xrightarrow{\sim}T_S,\qquad Q(v)_n=q(v_n).
$$
For $x\in T_S$ its inverse $L$ is given at every $m\ge0$ by
$$
L(x)_m=(s^m x)^\sharp.
$$
Equivalently, for any sequence $(r_j)_{j\ge0}$ in $R$ with $q(r_j)=x_j$,
$$
L(x)_m=\lim_{k\to\infty}r_{m+k}^{p^k},
\qquad L(x)_m-r_{m+k}^{p^k}\in I^{k+1}\quad(k\ge0).
$$
Thus there is exactly one sequence in $R$ whose successive $p$-th powers agree exactly and whose reduction is $x$. The operations in the equivalence are those of monoids, as in `Perfection.quotientMulEquiv`. [Lean, read] [The pinned equivalence and coefficient formulas](../sources/SOURCES.md#perfection-exact-root-towers-source)

**Proof.** Use the preceding Teichmüller theorem as an input. For $y\in T_S$ the sharp map is a monoid homomorphism to $R$, and for every representative $b$ of $y_k$ it gives $y^\sharp-b^{p^k}\in I^{k+1}$. The criterion `teichmuller_spec` identifies $y^\sharp$ with any scalar that agrees at those precisions with some such representative power at each depth $k$. We need the two scalar identities that follow from this input. For any $y\in T_S$ and $v\in T_R$ they are
$$
q(y^\sharp)=y_0,\qquad Q(v)^\sharp=v_0.
$$
The first is `mk_teichmuller`, whose proof uses the existing bound at depth zero, where $p^0=1$ and $I^{0+1}=I$. The theorem `mk_comp_teichmuller` packages the resulting equality of monoid homomorphisms. The second identity is `teichmuller₀_mapMonoidHom_idealQuotientMk`. Its witness in the old specification is the actual $v_k$, with $q(v_k)=Q(v)_k$ and $v_k^{p^k}=v_0$ by $k$ successive root relations, including the identity for $k=0$. The monoid and monoid-with-zero versions of the sharp map have the same values. [Lean, read] [The two scalar identities](../sources/SOURCES.md#perfection-exact-root-towers-source)

Since $q$ preserves powers, $q(v_{m+1})^p=q(v_m)$ and $Q$ is well defined. It preserves products and the identity coordinatewise. For $L$ use $(s^{m+1}x)^p=s^m x$ and the old multiplicativity of the Teichmüller map. Then
$$
L(x)_{m+1}^p
=\big((s^{m+1}x)^\sharp\big)^p
=\big((s^{m+1}x)^p\big)^\sharp
=(s^m x)^\sharp
=L(x)_m.
$$
Thus $L(x)$ is an exact tower. Each $s^m$ and the sharp map preserve products and the identity, so $L$ does too. The bound and the limit for $L(x)_m$ follow by applying the already established theorem to $s^m x$. Its coordinate at depth $k$ is $x_{m+k}$, so the exponent and precision are $p^k$ and $I^{k+1}$ at every starting index $m$. [Lean, read] [The lift constructor and the inherited precision](../sources/SOURCES.md#perfection-exact-root-towers-source)

The composite on the residue side is the identity, since $Q(L(x))_m=q((s^m x)^\sharp)=(s^m x)_0=x_m$. For the other composite, $Q$ commutes with $s$ by coordinatewise reduction. Thus
$$
L(Q(v))_m=(s^m Q(v))^\sharp=Q(s^m v)^\sharp=(s^m v)_0=v_m.
$$
Equality at every coordinate is equality of towers. Any exact $v$ reducing to $x$ must therefore be $L(Q(v))=L(x)$. This proves existence and uniqueness for every $x$. [Lean, read] [The two inverse identities](../sources/SOURCES.md#perfection-exact-root-towers-source)

**How Lean packages the inverse.** For commutative monoids $M,N$ with bijective $p$-power map on $M$, `liftMonoidHom` sends a monoid homomorphism $f:M\to N$ to the monoid homomorphism into $T_N$ whose $n$-th coordinate at $u\in M$ is $f(P_{p^n}^{-1}(u))$, where $P_d$ denotes $d$-th powering on $M$. Since $P_{p^n}=P_p^n$ by composition of power maps, its inverse is the $n$-fold iterate of $P_p^{-1}$. Consecutive coordinates satisfy the root relation by applying $f$ to $(P_{p^{n+1}}^{-1}(u))^p=P_{p^n}^{-1}(u)$. Products and the identity are preserved coordinatewise. The inverse on homomorphisms is composition with coefficient zero. In one direction, at $n=0$ the inverse power map is the identity. In the other, given a monoid homomorphism $h:M\to T_N$, set $w=P_{p^n}^{-1}(u)$. The reconstructed $n$-th coefficient is $h(w)_0=h(w)_n^{p^n}=h(w^{p^n})_n=h(u)_n$. The lift also preserves pointwise products of homomorphisms since evaluation at $P_{p^n}^{-1}(u)$ preserves them at every $n$. In particular, two such homomorphisms into $T_N$ are equal if their coefficient-zero homomorphisms agree. [Lean, read] [The complete lift body](../sources/SOURCES.md#perfection-exact-root-towers-source)

Lean uses $M=T_S$, $N=R$ and $f(y)=y^\sharp$, so the inverse power on $M$ is the shift. In `quotientMulEquiv` the identities for the two composite homomorphisms are proved by injectivity of coefficient-zero composition on the corresponding homomorphism spaces. At coefficient zero the composites reduce to the two scalar identities above. The standalone theorem `coeff_quotientMulEquiv` reads off reduction at every $n$, and `coeff_zero_symm_quotientMulEquiv` identifies inverse coefficient zero with `teichmuller₀`. The full inverse coordinate formula follows directly from the body of `liftMonoidHom`. [Lean, read] [The constructor and its two coefficient lemmas](../sources/SOURCES.md#perfection-exact-root-towers-source)

#### Remarks and application

**Addition on exact towers.** The equivalence can transport addition from $T_S$ to the set $T_R$. For exact towers $v,w$ in $R$, the transported sum at $m$ is $L(Q(v)+Q(w))_m$. The elements $v_{m+k}+w_{m+k}$ represent the required tail residues, so the theorem computes this coordinate as $\lim_{k\to\infty}(v_{m+k}+w_{m+k})^{p^k}$. In the three-adic example two constant unit towers have coordinatewise sum $(2,2,\ldots)$. This sequence fails the cubic relation since $8\ne2$ in $\mathbb Z_3$. Their sum in $T_S$ is the constant residue $2$, and its exact lift has every coordinate $-1$. Coordinatewise multiplication remains the multiplication in the theorem. [Expository] [Classical formulas for the two operations](../sources/SOURCES.md#perfection-exact-root-towers-source)

**Dropping precompleteness.** Take $R=\mathbb Z_{(5)}$, the rationals whose denominators are prime to $5$, and $I=5R$. Then $R/I=\mathbb F_5$ and $\bigcap_k5^kR=0$ by the $5$-adic valuation on nonzero rationals. Consider the constant residue tower $2$. If $v$ were an exact lift, $v_0$ would be nonzero and $v_0=v_n^{5^n}$ for every $n$. For every rational prime $\lambda$, let $v_\lambda$ denote its integer exponent in the prime factorization of a nonzero rational. Then $v_\lambda(v_0)=5^n v_\lambda(v_n)$ is divisible by $5^n$ for every $n$, so it is zero. It follows that $v_0=1$ or $v_0=-1$, neither of which reduces to $2$. Thus reduction fails to be surjective. To see precompleteness fail directly, choose the compatible residues of an element of $\mathbb Z_5\setminus\mathbb Z_{(5)}$ at all powers of $5$. The inclusion is proper since $\mathbb Z_{(5)}$ is countable and the independent base-five digit sequences make $\mathbb Z_5$ uncountable. Integer representatives of these residues form an adic Cauchy sequence in $R$ whose limit with those residues would have to be the chosen element of $\mathbb Z_5$. [Expository]

**The same cyclotomic tower in `FitsEx.eps_root`.** Fix the original prime $\ell$, $P$ and $AI:\mathrm{LocAinf}(\ell,P)$. In the ring $O=\mathcal O_{\mathbb C_\ell}$ take $I=(\ell)$ and write $\varepsilon=AI.\varepsilon$. The scoped A2 instances supply the hypotheses for `PreTilt.untilt`, which is the sharp map for this principal ideal. The fields `AI.ε_coeff` and `AI.ζ_succ` say that the complete residue tower $\varepsilon$ is the reduction of the exact tower $m\mapsto AI.\zeta(m)$. Hence for the same data the inverse equivalence gives
$$
L(\varepsilon)_m=AI.\zeta(m),\qquad
L(s^m\varepsilon)_n=AI.\zeta(m+n)
\quad(m,n\ge0).
$$
The definition `rootT` evaluates `PreTilt.untilt` on $s^m\varepsilon$, so its value is $L(s^m\varepsilon)_0=L(\varepsilon)_m$. The actual proof of `FitsEx.eps_root AI m` invokes `Perfection.teichmuller_spec` with the same tail as its witness, as shown in §6.4.38, and applies `AI.ζ_eq m` to identify the value in $\mathbb C_\ell$ with the image of $P.\zeta_Q(m)$. For fixed $m$ its *output* reads only coordinate zero of the shifted exact tower. Its input proof uses every depth of that tail. In `exists_fits`, the call at $m=0$ supplies $\varepsilon^\sharp=1$, and the field `Core.ε_root` stores the family of equalities for all $m$ using `eps_root AI`. This family reads all coordinates by evaluating coefficient zero on successive shifts. The archived consumer uses the scalar specification directly. [Lean, read] [The original consumer and call sites](../sources/SOURCES.md#perfection-exact-root-towers-source)

**Literature.** Fontaine gives the shifted limit, the bijection and the two operation laws in the $p$-adically complete setting. Brinon and Conrad give the bijection in Proposition 4.3.1 and the transported operations in Remark 4.3.2. Their ideal $\mathfrak a$ satisfies $pO\subseteq\mathfrak a$ and $\mathfrak a^N\subseteq pO$ for some $N$. The arbitrary $I$-adic statement above follows the pinned Mathlib declaration. [Paper] [Fontaine, *Astérisque* 223 (1994), Exposé II, §1.2.2, pp. 62–63](https://www.numdam.org/item/AST_1994__223__59_0/) · [Brinon–Conrad, CMI preliminary notes (24 June 2009), p. 52](https://math.stanford.edu/~conrad/papers/notes.pdf)

---

<a id="discrete-valuation-ring-production"></a>

### 6.4.40 How a discrete valuation produces a uniformizer and a DVR

The [Eisenstein companion](EISENSTEIN_IRREDUCIBILITY_AND_SHIFTED_POLYNOMIALS_TEXTBOOK_EN.md) uses this uniformizer to test irreducibility over the original fraction field.

**Motivation.** The local coefficients of §6.4.13 are integral when their values are at most one. To divide an integral coefficient by a prime parameter, we need an element of the original field that realizes the first positive order. To decide whether an integral determinant or a coefficient is invertible, we need to know whether its inverse is still integral. These are two algebraic questions about the same ring. The [valuation-to-norm and topology comparison](11-the-window-bound-vwin.md#114321-why-finite-extensions-are-local-fields-in-the-same-valuation-topology) and the [compact unit ball argument](02-functional-equations-and-primitive-characters.md#2351-finite-residue-fields-and-compact-unit-balls) give the analytic background.

**Example 1 ($\mathbb Q_5$).** [Expository] Take the usual order $\operatorname{ord}_5(5)=1$, with multiplicative value $5^{-\operatorname{ord}_5}$ and integer ring $\mathbb Z_5$. The elements
$$
x=175/2=5^2(7/2),\qquad y=250/3=5^3(2/3)
$$
have values $1/25$ and $1/125$. Their displayed factors $7/2$ and $2/3$ and the reciprocals $2/7$ and $3/2$ have order zero. Since $25=(2/7)x$ and $y/25=10/3$ is integral, $(x,y)=(25)$. Also $(y)=(125)$, properly contained in $(25)$ because $25/125=1/5$ has order $-1$. The maximum proper ideal is $(5)$ and reduction modulo it gives $\mathbb F_5$. At depth two the residue of an integer with first digits $a_0,a_1\in\{0,1,2,3,4\}$ is $a_0+5a_1\bmod 25$. Equality of these two digits is equivalent to a difference in $(25)$, giving $\mathbb Z_5/(25)\simeq\mathbb Z/25\mathbb Z$. In this quotient $7/2\equiv16$ and $2/7\equiv11$, since $2\cdot16\equiv7$, $7\cdot11\equiv2$ and $16\cdot11\equiv1\pmod{25}$. The first digit of $7/2$ is $1$. Both $x$ and $y$ reduce to zero here, and $x^{-1}=2/175$ has order $-2$, so $x$ lies in the integer ring as a nonunit. The class of $5$ in the depth-two quotient is nonzero with square zero. Finally $1/5$ is a fraction of two integers in this ring. [Sutherland, Lecture 8, Examples 8.13 and 8.15, pp. 6–7](https://math.mit.edu/classes/18.785/2021fa/LectureNotes8.pdf)

**Example 2 ($\mathbb F_3((t))$).** [Expository] Take the exponent of the first nonzero term and use multiplicative value $3^{-\operatorname{ord}_t}$. The integer ring is $\mathbb F_3[[t]]$. For
$$
x=2t^2+t^3=t^2(2+t),\qquad y=t^3+t^4=t^3(1+t)
$$
the values are $1/9$ and $1/27$. The inverse of $2+t=2(1-t)$ is $2\sum_{j\ge0}t^j$, and the inverse of $1+t$ is $\sum_{j\ge0}(-t)^j$, as multiplication confirms coefficient by coefficient. Thus $(x,y)=(t^2)$, since $t^2=(2+t)^{-1}x$ and $y/t^2=t(1+t)$ is integral. Also $(y)=(t^3)$ and $t^2/t^3=t^{-1}$ has order $-1$. The maximal ideal is $(t)$, with residue field $\mathbb F_3$ via the constant term. Modulo $(t^2)$ the first two coefficients give the quotient $\mathbb F_3[T]/(T^2)$ with nine classes. In it $(2+T)(2+2T)=1$ and both $x$ and $y$ have class zero. The class of $t$ is nonzero with square zero. In the field $x^{-1}=2t^{-2}\sum_{j\ge0}t^j$ has order $-2$, so $x$ is an integral nonunit. Each Laurent series is a power series divided by a nonnegative power of $t$. [Sutherland, Lecture 1, Example 1.15, p. 5](https://math.mit.edu/classes/18.785/2021fa/LectureNotes1.pdf) · [Lecture 8, Example 8.14, pp. 6–7](https://math.mit.edu/classes/18.785/2021fa/LectureNotes8.pdf)

**Definitions.** Let $K$ be a field and $v:K\to\Gamma_0$ a multiplicative valuation into a linearly ordered commutative group with an absorbing zero. Thus $v(0)=0$, $v(1)=1$, $v(xy)=v(x)v(y)$ and $v(x+y)\le\max(v(x),v(y))$. Write $A=\{x\in K:v(x)\le1\}$, the subtype <code>v.valuationSubring</code>, and $H$ for the subgroup of $\Gamma_0^\times$ written <code>MonoidWithZeroHom.valueGroup (.ofClass v)</code>. Mathlib takes the subgroup generated by the value monoid of realized nonzero values. Over a field the monoid is already a group because inverses in $K^\times$ realize inverses of values. The image of $H$ under coercion to $\Gamma_0$ is $v(K)\setminus\{0\}$. In particular a large ambient group can contain a discrete realized subgroup.

The actual <code>IsRankOneDiscrete</code> class asserts that some $g\in\Gamma_0^\times$ with $g<1$ generates $H$ by integer powers. Cyclicity and nontriviality of $H$ give that class, and the class gives cyclicity and the valuation predicate <code>IsNontrivial</code>. For a field this predicate says some nonzero element has value different from one, equivalently $H$ has more than one element. <code>RankOne</code> also requires nontriviality and includes a strictly increasing multiplicative map from $H$ with zero adjoined to the nonnegative reals. A rank-one image in the positive reals can be dense. Mathlib's DVR class requires a domain, a local principal ideal ring and a nonzero maximal ideal. [Pinned definitions and exact hypotheses](../sources/SOURCES.md#discrete-valuation-ring-source)

**Lemma (units with no discreteness hypothesis).** [Lean, read] Let $O$ be a commutative ring with an algebra map $i:O\to K$, and assume <code>v.Integers O</code>. This gives injectivity of $i$, the bound $v(i(a))\le1$ for every $a\in O$, and a lift of every element of value at most one. For every $a\in O$,
$$
a\in O^\times\quad\Longleftrightarrow\quad v(i(a))=1.
$$

**Proof.** If $a$ is a unit, apply $v$ to $i(a)i(a^{-1})=1$. The bound for $a^{-1}$ gives $1\le v(i(a))$, and the bound for $a$ gives equality. This is <code>one_of_isUnit'</code> followed by its wrapper <code>one_of_isUnit</code>. Conversely $v(i(a))=1$ implies $i(a)\ne0$, so $i(a)$ is a field unit. Its inverse has value one by multiplicativity. The general commutative-ring helper <code>isUnit_of_one</code> starts from that ambient unit, lifts both it and its inverse through <code>exists_of_le_one</code>, and uses injectivity to prove both inverse identities and identify the first lift with $a$. The field wrapper <code>isUnit_of_one'</code> supplies the ambient unit from nonvanishing. The target lemma pairs the two implications. For $A$ itself the algebra map is the inclusion, and the integer proof lifts $z$ by adjoining its bound. The same argument makes sense even for a trivial valuation. [Pinned unit production and integer interface](../sources/SOURCES.md#discrete-valuation-ring-source)

**Lemma (one realized generator).** [Lean, read] If $H$ is cyclic and nontrivial, there is an element $\pi\in A$ with $v(\pi)=g$, where $g$ is the largest realized value strictly below $1$. Its normalized additive order is $1$.

**Proof.** In <code>Subgroup.exists_generator_lt_one</code>, take any cyclic generator $a$. Keep $a$ when $a<1$, rule out $a=1$ by nontriviality, and use $a^{-1}$ when $a>1$. Inversion preserves the generated subgroup. <code>Subgroup.genLTOne</code> chooses this generator, and <code>IsRankOneDiscrete.mk'</code> packages it. The separate <code>IsRankOneDiscrete.generator</code> choice agrees with it by the uniqueness of the generator below one. Since $g^n$ strictly decreases as the integer $n$ increases, the values strictly below one are $0$ and $g^n$ for $n\ge1$. Their largest is $g$. Define $\operatorname{ord}(z)=n$ when $v(z)=g^n$ for $z\ne0$, and $\operatorname{ord}(0)=+\infty$. The inequalities reverse, so $1$ is the least positive **finite** additive order. If one starts with an unnormalized additive cyclic subgroup of the reals, its positive generator is the least positive realized value, and division by that value gives this normalization.

The source <code>exists_isUniformizer_of_isCyclic_of_nontrivial</code> puts $g$ in the image of <code>Units.val</code> on $H$ and rewrites this image as the nonzero actual range. Unpacking range membership chooses $\pi\in K$ with $v(\pi)=g$. The inequality $g<1$ supplies the subtype proof $\pi\in A$. The equality of the two generator choices supplies <code>IsUniformizer v</code>, and <code>Nonempty (Uniformizer v)</code> packages this same element with its proof. In the convention $\Gamma_0=\mathbb Z^{\mathrm m0}$ with <code>WithZero.exp (-1)</code> realized, $g$ is that value and the additive order is the negative of its multiplicative integer coordinate. For example, replacing $5^{-\operatorname{ord}_5}$ by $5^{-2\operatorname{ord}_5}$ inside $\mathbb R_{\ge0}$ changes $g$ to $1/25$ and the same field element $5$ realizes it. [Pinned generator and realization steps](../sources/SOURCES.md#discrete-valuation-ring-source)

**Theorem (powers, ideals and the original field).** [Lean, read] Under the cyclic and nontrivial hypotheses, fix any such $\pi$. Every nonzero $r\in A$ has a unique expression $r=\pi^m u$ with $m\ge0$ and $u\in A^\times$. Every nonzero ideal is $(\pi^m)$ for a unique $m\ge0$, the maximal ideal is $(\pi)$, and the given inclusion exhibits $K$ as the fraction field of $A$.

**Proof.** The value of $r\ne0$ belongs to $H$, so write it as $g^m$ with $m\in\mathbb Z$. Since $v(r)\le1$ and $0<g<1$, we have $m\ge0$. Set $u=\pi^{-m}r$ in $K$. Its value is one, so it lies in $A$ and is a unit. Multiplying by $\pi^m$ recovers $r$. Valuations determine $m$, and cancellation determines $u$. In <code>exists_pow_Uniformizer</code>, the source first bundles $v(r)$ as a unit of the codomain, uses membership in the group of integer powers and the inequality for $r$ to obtain a natural exponent, and constructs the integer subtype element $\pi^{-m}r$. Its field image is nonzero, and the source calls <code>Integers.isUnit_of_one</code> with that field unit and value one before cancelling. Two uniformizers differ by a unit by applying the same argument to their quotient.

For a nonzero ideal $I$, the set $\{\operatorname{ord}(r):0\ne r\in I\}$ is a nonempty subset of $\mathbb N$. Choose its least element $m$ and an actual $r_0\in I$ realizing it. Then $\pi^m=r_0u_0^{-1}$ belongs to $I$. Every nonzero $r\in I$ has $r/\pi^m\in A$ by its order, and zero is also a multiple of $\pi^m$. Consequently
$$
I=(\pi^m)=\{r\in A:\operatorname{ord}(r)\ge m\}
         =\{r\in A:v(r)\le g^m\}.
$$
The minimum gives uniqueness. The zero ideal is $(0)$ and has no finite minimum, while the unit ideal is $(\pi^0)=A$ with minimum zero. Equivalently, the general pinned principal-ideal criterion uses a greatest value in the actual image of the ideal, including value zero for the zero ideal. For a nonzero generator $a$, $a\mid b$ in $A$ exactly when $v(b)\le v(a)$, by the quotient $b/a$ in $K$.

Even before discreteness, the elements of value less than one form a proper ideal by the valuation inequalities. Every element outside it is a unit by the first lemma. Hence it is the unique maximal ideal, and the quotient is a field since each nonzero residue class is represented by a unit. In the discrete case it is $(\pi)$ by the cutoff at $m=1$. It is nonzero because $v(\pi)=g\ne0$. For the fraction field, $z=0$ is $0/1$. If $z\ne0$ and $v(z)\le1$, use $z/1$. When $v(z)>1$, we have $z^{-1}\in A$ and $z=1/(z^{-1})$. The inclusion is injective and nonzero denominators become units in $K$, so these fractions realize the same $K$. In the discrete case every $z\ne0$ is also $\pi^n u$ for some $n\in\mathbb Z$ and $u\in A^\times$, giving $K=A[1/\pi]$.

**How the DVR instance is assembled.** [Lean, read] The minimum-exponent proof above gives the generator of every ideal explicitly in terms of an attained exponent. The pinned <code>ideal_isPrincipal</code> body first handles prime ideals. For the zero prime it takes $(0)$. In a nonzero prime $P$, pick $0\ne r\in P$ and factor $r=\pi^n u$. If $n=0$, a unit belongs to $P$, contradicting properness. For $n>0$, cancel $u$ in the ideal and apply primality to $\pi^n$ to put $\pi$ in $P$. The source <code>Uniformizer.is_generator</code> identifies $(\pi)$ with the maximal ideal by a parallel factorization of every nonzero element of that ideal. It uses that $(\pi)$ is proper because $\pi$ is a nonunit, and uses maximality to conclude equality from containment. Thus $P=(\pi)$. The library step <code>IsPrincipalIdealRing.of_prime</code> then gives principality for every ideal. Its Oka argument uses that $I+(a)=(x)$ and $(I:a)=(y)$ imply $I=(xy)$. Indeed, $x=i+ba$ with $i\in I$ gives $xy=iy+b(ay)\in I$. For $j\in I$, write $j=xz$ and $a=xw$. Then $az=wj\in I$, so $z\in(I:a)$ and $xy$ divides $j$. A maximal nonprincipal ideal exists if there is any, since a principal union of a nonempty chain would have its generator in one member of the chain. If such a maximal ideal $I$ were nonprime, take $a,b\notin I$ with $ab\in I$, so both $I+(a)$ and $(I:a)$ are strictly larger and hence principal, a contradiction. The DVR instance fills the PID field with the result, takes the inherited local-ring instance and rules out a field using the nonzero nonunit $\pi$. [Pinned PID and DVR bodies](../sources/SOURCES.md#discrete-valuation-ring-source)

**Without discreteness.** [Expository] Take the nested union $K=\bigcup_{j\ge0}\mathbb F_3((t^{1/2^j}))$, where the variable at stage $j$ maps to the square of the variable at stage $j+1$. The first exponent, divided by $2^j$ when measured in the stage variable, is compatible with these embeddings. Products add the orders because leading coefficients multiply, and sums have order at least the minimum by coefficient inspection in a common stage. Hence the order is a valuation with actual group $\mathbb Z[1/2]$, realized by the monomials. With $v(z)=3^{-\operatorname{ord}(z)}$ for $z\ne0$ and $v(0)=0$, the field is nontrivially rank-one with dense nonzero values. The valuation ring is the union of the power series rings. Its maximal ideal consists of zero and all positive-order elements, and its residue field is $\mathbb F_3$ by the constant term. For every nonzero $a$ in that ideal, with order $r>0$, the element $t^{r/2}$ lies in the ideal but has order too small to be in $(a)$. Since the ideal contains $t$, zero cannot generate it either. This shows the maximal ideal is genuinely nonprincipal while the unit and fraction-field arguments still apply.

**With a trivial valuation.** [Expository] Give the same field $\mathbb F_3((t))$ the value one on every nonzero element. The realized group is cyclic of order one even if the chosen codomain is $\mathbb R_{\ge0}$. The integer ring is the whole field, its maximal ideal is $(0)$, and its nonzero elements are all units. Every ideal is principal. The $g<1$ choice among nonzero values fails, and the nonzero-maximal-ideal field of the DVR class fails. This tests the nontriviality premise separately.

**The original consumers.** [Lean, read] In Chapter 6, <code>UpperTheory.Gal.Seam.intMap</code> installs the DVR instance on the existing local coefficients <code>Ow w</code>, namely the valuation subring of the adic valuation of the finite place $w$ in $E$. It restricts the same scalar map to the target norm integers and tests an irreducible $\varpi$ of <code>Ow w</code>. The proof that $v_w(\varpi)<1$ uses the same inverse-lifting argument as the unit lemma. The finite-place coefficient ring in [§6.4.13](#6413-split-local-groups-and-the-pro-g-transport) uses the corresponding completed valuation ring. Its existing <code>henselRoot</code> uses the specialization <code>adicCompletionIntegers.isUnit_iff_valued_eq_one</code> on that same ring for the irreducible and derivative tests. The Hensel and compactness arguments are given in §6.4.13 and Chapter 2.

In [§19.6.9](19-published-layer-case-studies-ii.md#1969-why-integral-gl-equivalence-gives-integral-unitary-double-cosets), keep the original $L$, involution $\sigma$, uniformizer $\varpi$ and integral matrices. The hypothesis <code>IsUnramInv</code> gives $v(\varpi)=\mathrm{exp}(-1)$ and an $x\in\operatorname{intL}(L)$ with $v(\sigma x-x)=1$. In <code>exists_dvd_norm_sub_X</code>, the DVR instance is installed on <code>A := v.valuationSubring</code>, whose underlying subring is exactly <code>intL L</code>. The unit criterion is applied to $x-\sigma x$ in this same $A$. Swapping the subtraction preserves the value, so this is the unit witness for the norm congruence. For example, in the rank-two calculation over $\mathbb Q_3(i)$ take $x=i$, so $x-\sigma x=2i$ with inverse $-i/2$ in the same $\mathbb Z_3[i]$. The polynomial callback is used on the characteristic polynomial of the very same integral left Gram matrix in <code>exists_unitary_factors</code>, as well as on the frame matrix in <code>exists_antiJ_frame</code>. The matrix arguments are in [§§19.6.7–9](19-published-layer-case-studies-ii.md#1967-why-unitary-cartan-exponents-come-in-opposite-pairs), including the [PID lattice basis](19-published-layer-case-studies-ii.md#1968-why-a-submodule-and-its-ambient-module-have-compatible-bases). [Original call sites and reading status](../sources/SOURCES.md#discrete-valuation-ring-source)

**Reading status.** Author-level local R3 for the two pinned production bodies and the direct algebraic steps in the source ledger. The minimum-exponent calculation and the two premise tests are textbook proofs. Independent adjudication and kernel replay of this reading are [Open]. [Source ledger and classical references](../sources/SOURCES.md#discrete-valuation-ring-source)

<a id="closed-subgroup-coset-separation"></a>

### 6.4.41 When left cosets can be separated

The fixed field in §6.4.37 recovers the Krull closure of a subgroup. There is a parallel question about its cosets. Given two distinct points of the original left-coset space, can open sets tell them apart? The answer depends on whether their representatives still lie in distinct cosets after taking the closure of the subgroup. [Krull fixed-field recovery](#krull-closure-fixed-field) · [Sources and exact Lean declarations](../sources/SOURCES.md#closed-subgroup-coset-separation-source)

#### Two real quotients

**Integers.** Write $q_{\mathbb Z}(x)=x+\mathbb Z$. For distinct cosets $x+\mathbb Z$ and $y+\mathbb Z$, let $n=\lfloor y-x\rfloor$, $t=y-x-n$ and $\delta=\min(t,1-t)$. Then $0<t<1$ and $|y-x-k|\ge\delta$ for every integer $k$, since the closest candidates are $n$ and $n+1$. Set $r=\delta/3$. The images of $(x-r,x+r)$ and $(y-r,y+r)$ are open in the quotient, since their inverse images are unions of intervals translated by integers. The images are disjoint. If $a,b$ in the two intervals gave the same coset, then $k=b-a$ would be an integer with $|y-x-k|\le |y-b|+|a-x|<2r<\delta$. For the cosets of $0$ and $1/3$, the radius is $1/9$ and the two inverse images are $\bigcup_{k\in\mathbb Z}(k-1/9,k+1/9)$ and $\bigcup_{k\in\mathbb Z}(k+2/9,k+4/9)$.

Every noninteger $u$ lies in $(\lfloor u\rfloor,\lfloor u\rfloor+1)$, which misses $\mathbb Z$, so $\overline{\mathbb Z}=\mathbb Z$. The indistinguishability classes are singletons by the separation just proved. The map to the closure-coset space is the identity. A continuous $f:\mathbb R/\mathbb Z\to Y$ into a Hausdorff space therefore factors uniquely by the same function. Equivalently a continuous $1$-periodic $F:\mathbb R\to Y$ descends by $x+\mathbb Z\mapsto F(x)$. The inverse image of an open $W\subseteq Y$ under the factor pulls back to the open set $F^{-1}(W)$, and surjectivity fixes every value of the factor. For example $F(x)=e^{2\pi i x}$ descends to the unit circle, with equality of values exactly at integer differences.

**Rationals.** Write $q_{\mathbb Q}(x)=x+\mathbb Q$. If $a<b$, choose a positive integer $N$ with $N(b-a)>1$. Then $m=\lfloor Na\rfloor+1$ gives $a<m/N<b$, proving $\overline{\mathbb Q}=\mathbb R$. For any nonempty open $O$ in $\mathbb R/\mathbb Q$, its inverse image contains an interval $(a,b)$ and is invariant under addition of rationals. For each $y\in\mathbb R$, choose a rational $s\in(y-b,y-a)$. Then $y-s\in(a,b)$, hence $y\in q_{\mathbb Q}^{-1}(O)$. The entire topology is $\{\varnothing,\mathbb R/\mathbb Q\}$. The cosets of $0$ and $\sqrt{2}$ are distinct, since a reduced fraction $m/n$ with $m^2=2n^2$ would have even numerator and even denominator. Every pair of cosets has the same open neighbourhoods. Both the separation quotient and $\mathbb R/\overline{\mathbb Q}=\mathbb R/\mathbb R$ are the one-point space, and the comparison sends the unique class to $\mathbb R$. A continuous $f:\mathbb R/\mathbb Q\to Y$ with Hausdorff target is constant, since different values would give a nonempty proper open preimage of a separating neighbourhood. Its unique factor sends the unique point to $f(0+\mathbb Q)$ and is continuous because its domain is a one-point space. A continuous map on $\mathbb R$ invariant under rational translation descends by the open-preimage test and is therefore constant as well.

#### The quotient topology and the two separation criteria

Let $G$ be a group with a topology, and let $H\le G$. Write $G/H=\{xH:x\in G\}$ for the **space of left cosets**, where $xH=\{xh:h\in H\}$. The projection $q_H(x)=xH$ is onto, and $xH=yH$ exactly when $x^{-1}y\in H$. Give $G/H$ the quotient topology, in which $O$ is open exactly when $q_H^{-1}(O)$ is open. By complements the same test holds for closed sets. For $f:G/H\to Y$ into any space, applying the open-set test to $f^{-1}(W)$ for all open $W\subseteq Y$ gives continuity of $f$ exactly when $f\circ q_H$ is continuous. Recall that $T_1$ means every singleton is closed, and Hausdorff means every pair of distinct points has disjoint open neighbourhoods.

**Lemma (open projection and the $T_1$ criterion).** Suppose multiplication in $G$ is separately continuous, as in `SeparatelyContinuousMul`. Then $q_H$ is a continuous open quotient map, and $G/H$ is $T_1$ if and only if $H$ is closed.

**Proof.** Continuity follows from the topology's definition. Right translation by $h$ is a homeomorphism, with inverse right translation by $h^{-1}$. For an open set $U\subseteq G$, an element belongs to $q_H^{-1}(q_H(U))$ precisely when it has the form $uh$ with $u\in U$ and $h\in H$. This inverse image is $\bigcup_{h\in H}Uh$, which is open, so $q_H(U)$ is open.

The transitive left action of $G$ on $G/H$ sends $xH$ to $(gx)H$ under $g$. For fixed $g$ its composite with $q_H$ is left translation by $g$ followed by $q_H$, so it is continuous by the quotient test. Its inverse is the action of $g^{-1}$. Thus every singleton is a homeomorphic translate of $\{H\}$. By the closed-set test $\{H\}$ is closed exactly when its inverse image $H$ is closed. This proves both directions. [Pinned quotient, openness and homogeneous-action bodies](../sources/SOURCES.md#closed-subgroup-coset-separation-source)

**Theorem (Hausdorff criterion).** Suppose $G$ is a topological group, with jointly continuous multiplication and continuous inversion. Then $G/H$ is Hausdorff if and only if $H$ is closed.

**Proof.** Every singleton in a Hausdorff space is closed, since each other point has an open neighbourhood avoiding it. The lemma then gives closedness of $H$. Conversely suppose $H$ is closed, and take distinct cosets $xH,yH$. The map $(u,v)\mapsto u^{-1}v$ is continuous and sends $(x,y)$ into the open set $G\setminus H$. There are open sets $U\ni x$ and $V\ni y$ with $u^{-1}v\notin H$ for all $(u,v)\in U\times V$. Thus $q_H(U)$ and $q_H(V)$ are disjoint, and the lemma makes them open. The proof allows an ambient group whose topology is itself non-Hausdorff.

The topological group hypothesis matters. Give the infinite additive group $\mathbb Z$ the cofinite topology. Translations and inversion are homeomorphisms. For $H=\{0\}$ the coset projection is a homeomorphism, $H$ is closed and the space is $T_1$. Any two nonempty open sets meet because both have finite complement. Addition fails joint continuity at $(0,0)$ for the open target $\mathbb Z\setminus\{1\}$. Any two open neighbourhoods $U,V$ of $0$ satisfy $U\cap(1-V)\ne\varnothing$, hence $1\in U+V$.

#### From indistinguishable points to the closure-coset space

Two points of a space $X$ are **topologically indistinguishable** if they belong to exactly the same open subsets. Write $S(X)$ for their equivalence classes with the quotient topology and $s_X:X\to S(X)$ for the projection. Chapter 4 supplies the separation-quotient interface for a uniform space, where the intersection of entourages gives this same relation on points. [Chapter 4 separation quotient](04-auxiliary-prime-pairs-and-host-fields.md#cauchy-filters-and-separated-uniform-completion)

**Theorem (closure-coset comparison and factorization).** Let $G$ be a topological group and $H\le G$. Put $C=\overline H$ in $G$ and $X=G/H$. Then $C$ is a closed subgroup and
$$
xH \text{ and } yH \text{ are indistinguishable}
\quad\Longleftrightarrow\quad x^{-1}y\in C
\quad\Longleftrightarrow\quad xC=yC.
$$
The map $p:X\to G/C$, $p(xH)=xC$, is continuous, open and onto. The maps $s_X(xH)\mapsto xC$ and $xC\mapsto s_X(xH)$ are inverse homeomorphisms. For every Hausdorff space $Y$ and every continuous $f:X\to Y$, there is a unique continuous $\bar f:G/C\to Y$ such that $f=\bar f\circ p$.

**Proof.** For $a,b\in C$, any open neighbourhood of $a^{-1}b$ pulls back under the continuous difference map to a set containing a rectangle $U\times V$ about $(a,b)$. Both $U$ and $V$ meet $H$. For $h\in H\cap U$ and $k\in H\cap V$, the point $h^{-1}k\in H$ lies in the prescribed neighbourhood. Therefore $a^{-1}b\in C$. Along with $1\in C$ this proves the subgroup assertion, and $C$ is closed by definition.

For any continuous open map $q$ and subset $A$ of its target, inverse image commutes with closure:
$$
q^{-1}(\overline A)=\overline{q^{-1}(A)}.
$$
Continuity puts the right side in the left side. If $z$ is in the left side and $U$ is an open neighbourhood of $z$, then $q(U)$ is an open neighbourhood of $q(z)$ and meets $A$. Some point of $U$ therefore belongs to $q^{-1}(A)$. Apply the identity to $q_H$ and $A=\{xH\}$. Since left translation is a homeomorphism,
$$
q_H^{-1}\bigl(\overline{\{xH\}}\bigr)=\overline{xH}=xC .
$$
Every open neighbourhood of $yH$ thus contains $xH$ precisely when $y\in xC$. Since $C$ is a subgroup, this condition is symmetric in the two representatives. This proves the indistinguishability criterion in both directions. The entire class of $xH$ is $q_H(xC)$.

The inclusion $H\subseteq C$ makes $p$ well-defined. The identity $p\circ q_H=q_C$ gives continuity by the quotient test and surjectivity from $q_C$. If $O$ is open in $X$, then $p(O)=q_C(q_H^{-1}(O))$ is open by the lemma. In particular $p$ is a quotient map, since a subset with open inverse image is itself the open image of that inverse image. The class computation makes both displayed comparisons well-defined and inverse on every representative. The forward map composed with $s_X$ is $p$. The backward map composed with $q_C$ is $s_X\circ q_H$. Both projections are quotient maps, so both comparisons are continuous. The Hausdorff criterion applies to $G/C$.

A continuous map to a Hausdorff space sends indistinguishable points to a single value, since an open set separating different values would pull back to an open set distinguishing the points. Thus $\bar f(xC)=f(xH)$ is well-defined. It is continuous by the quotient test for $p$, and surjectivity gives uniqueness. Equivalently, for any continuous $F:G\to Y$ with $F(xh)=F(x)$ for every $x\in G$, $h\in H$, first descend along $q_H$ and apply the theorem. This yields a unique continuous map out of $G/C$ with composite $F$. The comparison commutes with the left $G$-action by the formula on representatives.

#### A finite check of the space and the group

Give $S_3$ the discrete topology and compose permutations from right to left. For $H=\{1,(12)\}$ the three left cosets are
$$
H=\{1,(12)\},\qquad (13)H=\{(13),(123)\},\qquad
(23)H=\{(23),(132)\}.
$$
They are disjoint and exhaust $S_3$. All eight subsets of the three-point coset space are open. Their inverse images are unions of the displayed pairs. Every pair of distinct points has disjoint singleton neighbourhoods. Here $C=H$, so the closure projection is the identity and every function to a Hausdorff space is continuous and factors uniquely through it. Conjugation by $(13)$ sends $(12)$ to $(23)$, which is outside $H$. The product rule $(aH)(bH)=(ab)H$ fails to descend. With $b=(13)$, the choice $a=1$ gives $(13)H$, while $a=(12)$ gives $(132)H=(23)H$, although both choices for $a$ lie in $H$. The left $S_3$-action on the cosets is well-defined. A quotient group with the projection as a homomorphism would require $H$ to be normal.

#### The Krull consumer and the scope of the library proof

In the pinned Mathlib, the coset type uses the orbit relation of the right action of $H$ on $G$ and the coinduced topology. Openness comes from saturating an open set by right translations. The $T_1$ proof uses the transitive left action on the cosets and the coinduced closed-set test at the identity coset. The Hausdorff instance in `Mathlib/Topology/Algebra/ProperAction/Basic.lean:206–208` applies the proper-action quotient theorem to the right action of the closed subgroup. The open-rectangle proof above gives the separation conclusion directly from the difference map. The comparison and its continuous-map property are textbook deductions [Expository]. [Declarations and direct supplies](../sources/SOURCES.md#closed-subgroup-coset-separation-source)

Return to $G=\operatorname{Gal}(L/k)$ for the algebraic Galois extension of §6.4.37. With its Krull topology, $G$ is a topological group. For the same subgroup $H\le G$, fixed-field recovery identifies $C$ with $\operatorname{Gal}(L/L^H)$. Thus the Hausdorff space through which all continuous maps out of $G/H$ into Hausdorff spaces factor is
$$
G/\operatorname{Gal}(L/L^H),\qquad
gH\longmapsto g\operatorname{Gal}(L/L^H).
$$
When $H=G_M$ is the pointwise fixer of an intermediate field $M$, its inherited closedness makes the original coset space Hausdorff. This includes the fixer of the cyclotomic union in `TateTwist.full` and the fixer of the finite intermediate field in `invariants_finExt`. The completion arguments in those calls use the established field-side identity and metric results. [Fixed-field recovery and consumer sites](../sources/SOURCES.md#krull-closure-fixed-field-source)

For a finite intermediate extension $E/k$, `IntermediateField.fixingSubgroup_isClosed` packages the open fixer $G_E$ and calls `OpenSubgroup.isClosed`. That proof obtains discreteness from `QuotientGroup.discreteTopology` and gets closedness from `QuotientGroup.t1Space_iff`. In A2, `compact_GK` uses this finite-fixer closedness to give its subgroup the compact-space instance. The separate `openNormalToClosed` consumer packages the original open normal subgroup with the same closedness proof before using closed-subgroup recovery in `fixingSubgroup_fixedField_openNormalSubgroup`. The proofs of openness of the fixer, finite-index results and Galois correspondence enter at their existing interfaces. [Actual closure consumers](../sources/SOURCES.md#closed-subgroup-coset-separation-source) · [Compact averaging](07-chains-of-theta-lifts.md#74328-why-compact-subgroup-averaging-needs-no-topology-on-the-representation-space) · [Compact open subgroups](07-chains-of-theta-lifts.md#74330-how-local-compactness-and-total-disconnectedness-give-compact-open-subgroups) · [Open kernels](03-landau-window-criterion.md#multiplicative-character-open-kernel)

[§6.4.42 constructs the ambient topology and proves the finite-fixer openness input](#group-filter-basis-to-krull-topology).

<a id="group-filter-basis-to-krull-topology"></a>

### 6.4.42 From a group filter basis to the Krull topology

To test whether two field automorphisms are close, prescribe a finite intermediate field and ask whether the automorphisms agree on it. At the identity the test is membership in a fixing subgroup. The tests determine a topology only once we know which sets are open and that the proposed tests really are neighbourhoods. For multiplication, an error made in the left factor must also pass a test after conjugation by the right factor. The group filter basis construction handles both issues. [Pinned declarations and classical precedents](../sources/SOURCES.md#group-filter-basis-to-krull-topology-source)

#### Two finite tests

On the additive group $\mathbb Z$, the test modulo $6$ at $1$ accepts $1+6\mathbb Z$. The test modulo $10$ at the same point accepts $1+10\mathbb Z$. Passing both tests means belonging to $1+30\mathbb Z$. The least common multiple gives a single finer test.

For a noncommutative example, let $X$ be an infinite set with distinct elements labelled $1,2,3$. In the group of all permutations of $X$, let $U_F$ fix each element of a finite set $F\subseteq X$. Take $b=(1\,2)$ and $h=(2\,3)$. Although $h$ fixes $1$, $bhb^{-1}=(1\,3)$ moves $1$. To ensure that $bhb^{-1}$ fixes $1$, the input test on $h$ should ask it to fix $b^{-1}(1)=2$. Below we check the full family of tests in each example.

#### The basis and its neighbourhoods

**Definition.** Let $G$ be a group, with identity $1$, and let $\mathcal B$ be a family of subsets of $G$. For subsets $U,V\subseteq G$, write $UV=\{uv:u\in U,\ v\in V\}$ and $U^{-1}=\{u^{-1}:u\in U\}$. The family $\mathcal B$ is a **group filter basis** if it is nonempty and has the following properties.

1. For $U_1,U_2\in\mathcal B$ there is $V\in\mathcal B$ with $V\subseteq U_1\cap U_2$.
2. Every $U\in\mathcal B$ contains $1$.
3. For every $U\in\mathcal B$ there is $V\in\mathcal B$ with $VV\subseteq U$.
4. For every $U\in\mathcal B$ there is $V\in\mathcal B$ with $V^{-1}\subseteq U$.
5. For every $a\in G$ and $U\in\mathcal B$ there is $V\in\mathcal B$ with $aVa^{-1}\subseteq U$.

Nonemptiness and (1) are the underlying filter basis axioms. Properties (2)–(5) are the fields `one'`, `mul'`, `inv'` and `conj'` of the pinned `GroupFilterBasis`. The family may have arbitrary cardinality. If $G$ is abelian, (5) holds with $V=U$. [Axioms and commutative constructor](../sources/SOURCES.md#group-filter-basis-to-krull-topology-source)

For each $x\in G$ define the candidate neighbourhood filter by
$$
N(x)=\{S\subseteq G:\ \exists U\in\mathcal B,\ xU\subseteq S\}.
$$
Each $N(x)$ contains $G$, is upward closed and is closed under finite intersections by (1). Every member contains $x$ by (2). If $f$ is a map, its image filter $\operatorname{map}(f,\mathcal F)$ consists of the sets whose inverse images lie in $\mathcal F$. Thus $N(x)=\operatorname{map}(u\mapsto xu,\mathcal F_{\mathcal B})$, where $\mathcal F_{\mathcal B}=\{S:\exists U\in\mathcal B,\ U\subseteq S\}$. This is the definition of `GroupFilterBasis.N`. [Filter and image-filter definitions](../sources/SOURCES.md#group-filter-basis-to-krull-topology-source)

**Lemma (constructing a topology from local filters).** Suppose that for each point $x$ of a set $X$ a proper filter $N(x)$ has a basis $\mathcal C_x$. Assume every member of $\mathcal C_x$ contains $x$. For $C\in\mathcal C_x$, assume $\{y:C\in N(y)\}\in N(x)$. Then the sets $O$ satisfying $O\in N(x)$ for all $x\in O$ form a topology with actual neighbourhood filter $N(x)$ at each $x$.

**Proof.** The empty set passes the open-set test vacuously and $X$ passes because $X\in N(x)$ everywhere. Finite intersections pass by the filter intersection property. Each point in a union belongs to a member of the union, so upward closure gives the union test. Now let $S\in N(x)$ and put $O_S=\{y:S\in N(y)\}$. Since each member of $N(y)$ contains $y$, one has $x\in O_S\subseteq S$. At each $y\in O_S$ choose $C\in\mathcal C_y$ contained in $S$. The set of $z$ with $C\in N(z)$ lies in $N(y)$ by hypothesis and is contained in $O_S$ by upward closure. Thus $O_S\in N(y)$ for each $y\in O_S$. It is open, proving that $S$ is a genuine neighbourhood. Conversely, if $S$ contains an open set $O$ containing $x$, openness gives $O\in N(x)$ and hence $S\in N(x)$. The open-set test and the set $O_S$ are exactly the construction and witness of `TopologicalSpace.mkOfNhds` and `TopologicalSpace.nhds_mkOfNhds_of_hasBasis` [Lean, read]. [Original proof](../sources/SOURCES.md#group-filter-basis-to-krull-topology-source)

**Theorem (the group topology).** There is a unique topological group topology on the same group $G$ with $\mathcal B$ as a neighbourhood basis at $1$. For this topology the complete neighbourhood formulas are
$$
S\in\mathcal N(1)\iff \exists U\in\mathcal B,\ U\subseteq S,\qquad
S\in\mathcal N(x)\iff \exists U\in\mathcal B,\ xU\subseteq S
                  \iff \exists U\in\mathcal B,\ Ux\subseteq S .
$$
In particular an open set is one that contains a left translate $xU$ at each of its points $x$. These formulas allow basis members that are themselves neighbourhoods containing smaller open sets.

**Proof of the neighbourhood formulas.** We apply the lemma with $\mathcal C_x=\{xU:U\in\mathcal B\}$. These sets contain $x$. Given $xU$, choose $V$ with $VV\subseteq U$. For $y=xv\in xV$ we have $yV=xvV\subseteq xU$. Hence $xU\in N(y)$ throughout $xV$, giving the local filter hypothesis. The lemma identifies $\mathcal N(x)=N(x)$ and gives the formula at $1$ by $1U=U$. This is the argument of `GroupFilterBasis.nhds_eq`. In particular, a set that contains a basis member is a neighbourhood, even though the proof of openness for the set itself would require the test at all its points. [The topology and both left-basis declarations](../sources/SOURCES.md#group-filter-basis-to-krull-topology-source)

**Proof of continuity.** At each step it suffices to send a neighbourhood of the input point into an arbitrary basic neighbourhood of the output point. The resulting pointwise test implies continuity, since the inverse image of an open set then contains a neighbourhood of each of its points.

- A left translation $L_a$ carries $xU$ onto $(ax)U$. It is a homeomorphism, with inverse $L_{a^{-1}}$.
- For a right translation $R_a$ and a target $(xa)U$, choose $V$ with $a^{-1}Va\subseteq U$. Then $(xV)a=xa(a^{-1}Va)\subseteq (xa)U$. Applying this also to $a^{-1}$ gives a homeomorphism. In particular, transporting the identity basis by $R_x$ proves the right-hand formula.
- For multiplication at $(x,y)$ and target $(xy)U$, choose $W$ with $y^{-1}Wy\subseteq U$ and then take $V$ with $VV\subseteq W$. The right- and left-basis formulas give the product neighbourhood $xV\times Vy$ of $(x,y)$. Its image $x(VV)y$ lies in $xWy=xy(y^{-1}Wy)\subseteq (xy)U$. This proves joint continuity on $G\times G$.
- For inversion at $x$ and target $x^{-1}U$, choose $W$ with $xWx^{-1}\subseteq U$, and then $V$ with $V^{-1}\subseteq W$. For $v\in V$, $(xv)^{-1}=x^{-1}(xv^{-1}x^{-1})\in x^{-1}U$. Inversion is a homeomorphism since it is its own inverse.

The pinned instance tests multiplication at $(1,1)$ on the product basis and tests inversion and each conjugation at $1$ via the respective shrinkings. It hands these tests and the left-image formula to `IsTopologicalGroup.of_nhds_one`. That lemma applies both conjugations, by $a$ and by $a^{-1}$, to get equality of the conjugation image filter at $1$. It then gets the right-image formula from $ua=a(a^{-1}ua)$ and transports the identity tests to all points. The neighbourhood calculations above give these continuity steps directly. [Group instance and transport bodies](../sources/SOURCES.md#group-filter-basis-to-krull-topology-source)

**Proof of uniqueness and necessity.** In any topological group topology on $G$, left translation is a homeomorphism. The prescribed basis at $1$ therefore forces all the left-translated neighbourhoods. A topology is determined by its neighbourhood filters, by the open-set test in the lemma. Conversely, in any topological group a neighbourhood basis at $1$ satisfies (1) and (2) by the filter properties. Continuity of multiplication at $(1,1)$ gives a product rectangle whose image is contained in the prescribed $U$. A common refinement of the two identity neighbourhoods gives (3). Continuity of inversion at $1$ gives (4), and continuity of $L_a$ followed by $R_{a^{-1}}$ gives (5). Conjugation shrinkage is thus forced if the input family is to be a basis for a group topology. [Uniqueness and classical criterion](../sources/SOURCES.md#group-filter-basis-to-krull-topology-source)

#### Separation and full calculations

**Separation criterion.** Write $I=\bigcap_{U\in\mathcal B}U$. The conditions that the space is $T_0$, that it is Hausdorff, and that $I=\{1\}$ are equivalent. If $s\in I$ and $s\ne1$, every neighbourhood of $1$ contains $s$. Also $s^{-1}\in I$, because for each $U$ an inverse shrinking $V$ contains $s$ and has $V^{-1}\subseteq U$. Hence every neighbourhood of $s$ contains $1$ by the left-translate formula. The two points have identical open-set memberships, so $T_0$ forces $I=\{1\}$. For the other direction let $x\ne y$ and choose $U$ omitting $x^{-1}y$. Choose $W$ with $WW\subseteq U$ and $Z$ with $Z^{-1}\subseteq W$. A common refinement $V\subseteq W\cap Z$ satisfies $VV^{-1}\subseteq U$. If $xv=yw$ with $v,w\in V$, then $x^{-1}y=vw^{-1}\in U$, which is impossible. Thus $xV$ and $yV$ are disjoint neighbourhoods, and their open interiors separate $x$ and $y$. Hausdorff implies $T_0$. For example, $\mathcal B=\{G\}$ satisfies every axiom and gives the indiscrete topology. [Pinned Hausdorff criterion](../sources/SOURCES.md#group-filter-basis-to-krull-topology-source)

**Divisibility on $\mathbb Z$.** Take $\mathcal B=\{n\mathbb Z:n\ge1\}$. The member for $n=1$ gives nonemptiness. For $m,n\ge1$ the intersection equals $\operatorname{lcm}(m,n)\mathbb Z$, since divisibility by both $m$ and $n$ is equivalent to divisibility by their least common multiple. Each subgroup contains $0$, and $n\mathbb Z+n\mathbb Z=n\mathbb Z$ and $-(n\mathbb Z)=n\mathbb Z$. Additive conjugation $a+v-a$ equals $v$. These check (1)–(5). A neighbourhood of $k$ contains a class $k+n\mathbb Z$, and every such class is open because at any point of the class the same modulus gives the same set. For instance the simultaneous tests in the opening give the class $1+30\mathbb Z$. Congruences modulo $n$ are preserved under addition of two inputs and under negation, giving the two continuity tests directly at any inputs. For $k\ne \ell$, take $n=|k-\ell|+1$ so that $n$ does not divide $k-\ell$. The corresponding open classes are disjoint, which also shows that the intersection of the subgroups is $\{0\}$. Every class is infinite, so the topology is nondiscrete. [Classical integer example](../sources/SOURCES.md#group-filter-basis-to-krull-topology-source)

**Finite point tests on permutations.** Write $G=\operatorname{Sym}(X)$, with products acting right to left. Use every $U_F$ with $F\subseteq X$ finite. The empty test gives $U_\varnothing=G$ and $U_F\cap U_E=U_{F\cup E}$. Each $U_F$ contains the identity and is closed under multiplication and inversion, so $U_FU_F=U_F$ and $U_F^{-1}=U_F$. For any $b\in G$,
$$
bU_{b^{-1}(F)}b^{-1}=U_F,
$$
since $bvb^{-1}$ fixes $t\in F$ exactly when $v$ fixes $b^{-1}(t)$. This verifies the last axiom and shows why a different test may be required. At $g$, $gU_F$ consists exactly of permutations agreeing with $g$ on $F$. At every point of this set the same test gives the same set, so the sets are open. In multiplying $g$ by $h$, agreement with $h$ on $F$ and with $g$ on $h(F)$ gives agreement with $gh$ on $F$. For inversion, agreement with $g$ on $g^{-1}(F)$ gives agreement with $g^{-1}$ on $F$ after taking inverses. Thus both continuity tests can be read on finite sets. Distinct permutations differ at a point, giving disjoint one-point tests and intersection of all $U_F$ equal to the identity alone. The topology is nondiscrete because for each finite $F$ a transposition outside $F$ belongs to $U_F$. If $X$ is uncountable, it has no countable neighbourhood basis at the identity. Any such basis could be refined member by member to $\{U_{F_n}\}$. Choose distinct $t,s$ outside $\bigcup_n F_n$; then the transposition $(t\,s)$ belongs to every $U_{F_n}$ and fails the test $U_{\{t\}}$. [Classical permutation example](../sources/SOURCES.md#group-filter-basis-to-krull-topology-source)

**Delete only the conjugation axiom.** In $\operatorname{Sym}(X)$ keep the single basis member $H=U_{\{1\}}$, with the same three labelled points as above. It contains the identity, refines its own intersection, and satisfies $HH=H=H^{-1}$. The construction of $N(x)$ still works and the open sets are exactly unions of left cosets $xH$. Let $b=(1\,2)$ and $h=(2\,3)$. Then $h\in H$ but $b^{-1}hb=(1\,3)\notin H$, so $hb\notin bH$. The open neighbourhood $bH$ of $R_b(1)$ pulls back to a set containing $1$ but missing $h$. Every neighbourhood of $1$ contains all of $H$, so $R_b$ is discontinuous at $1$. Joint multiplication would give continuity of this map by fixing the second input at $b$. The failure is therefore a failure of the group topology conclusion even though the neighbourhood construction still succeeds.

#### The Krull topology and its consumers

For any field extension $L/K$ let $G=\operatorname{Aut}_K(L)$ and let $G_D$ be the pointwise fixing subgroup of an intermediate field $D$. Use the family of $G_D$ for **all** finite intermediate extensions $D/K$. The base field gives $G_K=G$. For two finite layers $D,E$, the compositum $DE$ is finite. Indeed, the $K$-span of products of basis elements from $D$ and $E$ contains both fields and $1$, and is closed under multiplication. Multiplication by a nonzero element in that finite-dimensional subalgebra of $L$ is injective and hence surjective, so the subalgebra is a field and equals $DE$. An automorphism fixes $DE$ exactly when it fixes both $D$ and $E$. This supplies the common refinement. Since $G_D$ is a subgroup, it serves as its own product and inverse shrinking and contains the identity.

For $\sigma\in G$, put $D'=\sigma^{-1}(D)$. This is finite over $K$ because $\sigma$ is a $K$-linear isomorphism from $D'$ to $D$. If $\tau\in G_{D'}$ and $z\in D$, then
$$
(\sigma\tau\sigma^{-1})(z)=\sigma(\sigma^{-1}(z))=z.
$$
Applying the inverse conjugation gives $\sigma G_{D'}\sigma^{-1}=G_D$. This is the precise direction of the witness in `galGroupBasis.conj'`. The pinned `krullTopology` and its topological-group instance are the two general constructions applied to `galGroupBasis K L`. Thus at each $\sigma$ the neighbourhoods are the sets that contain some $\sigma G_D$. Equivalently they contain the full set of automorphisms that agree with $\sigma$ on $D$. [The all-finite-layer basis and its instance](../sources/SOURCES.md#group-filter-basis-to-krull-topology-source)

If $L/K$ is normal, a finite layer $D$ is contained in a finite normal layer $E$ by the normal-closure construction used in §6.4.37. In brief, choose finitely many field generators of $D/K$. Normality puts all roots of their minimal polynomials in $L$, and adjoining these finitely many algebraic roots gives a finite splitting field $E$. Since $G_E\subseteq G_D$, the finite normal layers are cofinal for the neighbourhood test. They are Galois layers when $L/K$ is also separable. In a normal layer, automorphisms of $L/K$ preserve $E$, so $G_E$ is the kernel of restriction. Separation uses a different hypothesis: if $L/K$ is algebraic, each element $z\in L$ lies in the finite layer $K(z)$. Any nonidentity automorphism moves some such $z$ and is omitted by $G_{K(z)}$. The separation criterion gives Hausdorffness. In general it is exactly the intersection of the finite fixers that decides separation. For instance, for $\mathbb Q(t)/\mathbb Q$ every nonconstant rational function $f(t)$ is transcendental over $\mathbb Q$. Writing $f(t)=P(t)/Q(t)$ makes $t$ algebraic over $\mathbb Q(f(t))$ by the nonzero polynomial $P(T)-f(t)Q(T)$. Thus the only finite layer is $\mathbb Q$, while $t\mapsto t+1$ is a nonidentity automorphism. The resulting topology is indiscrete. [Normal refinement and the algebraic separation proof](../sources/SOURCES.md#group-filter-basis-to-krull-topology-source)

**The openness call.** A subgroup $H$ that is a neighbourhood of $1$ is open. For $x\in H$, right translation by $x$ takes that neighbourhood to $Hx=H$, so $H$ is a neighbourhood of each of its points. More generally, the pinned `Subgroup.isOpen_of_mem_nhds` takes a neighbourhood $H$ of any $g$. Then $g\in H$, and right multiplication by $x^{-1}g$ takes $x\in H$ to $g$ and has inverse image of $H$ equal to $H$. This makes $H$ a neighbourhood of $x$. The pinned `IntermediateField.fixingSubgroup_isOpen` first puts $G_D$ in the basis, calls `GroupFilterBasis.mem_nhds_one`, and then calls that subgroup lemma. Its closedness is the established `OpenSubgroup.isClosed` step of §6.4.41. [Line-by-line openness and closedness calls](../sources/SOURCES.md#group-filter-basis-to-krull-topology-source)

In A2, `isOpen_of_forall_apply_eq_mem` chooses the simple finite layer $K(z)$ and uses the inclusion of its fixer in a subgroup containing every automorphism that fixes $z$. It passes openness up that inclusion, supplying the open stabilizers of the discrete additive Galois representation. The separate `fixingOpenNormalSubgroup` constructor passes the same openness lemma through `isOpen_fixingSubgroup_finiteGalois` and combines it with normality for a finite Galois layer. The earlier `compact_GK` call consumes finite-fixer closedness. The fixed-field recovery, coset separation and completion arguments use these topological inputs as established in the preceding sections. [Actual A2 calls](../sources/SOURCES.md#group-filter-basis-to-krull-topology-source) · [Fixed-field recovery](#krull-closure-fixed-field) · [Left cosets](#closed-subgroup-coset-separation)

<a id="normal-closure-from-conjugate-images"></a>

### 6.4.43 The normal closure generated by conjugate images

The Krull neighbourhood test from [§6.4.42](#group-filter-basis-to-krull-topology) can ask an automorphism to fix a finite intermediate field $E$ pointwise. To refine this test to one coming from a normal field, keep the given $E$ and work inside the given ambient field $L$. Each embedding of $E$ over the base supplies a subfield of $L$. Their compositum is the field used in the refinement. [Declaration map](../sources/SOURCES.md#normal-closure-from-conjugate-images-source)

#### Two examples to keep in view

In $\overline{\mathbb Q}\subset\mathbb C$, put $a=\sqrt[3]{2}>0$ and choose a primitive cube root of unity $\zeta$. The three possible images of $a$ are $a,\zeta a,\zeta^2a$. Starting with the real field $\mathbb Q(a)$, collecting the images adds $\zeta$, since $\zeta a/a=\zeta$. In characteristic $p$, the equation $X^p-t=0$ over $\mathbb F_p(t)$ has a single root in an algebraic closure, with multiplicity $p$. Here collecting images adds no field elements to $\mathbb F_p(t^{1/p})$. We calculate both examples below.

#### The construction and its hypotheses

Fix a tower $K\subseteq E\subseteq L$. Write $m_x\in K[X]$ for the monic minimal polynomial of an algebraic element $x$ over $K$, and $R_x(L)$ for its set of distinct roots in $L$. Splitting means factoring into linear factors with their multiplicities. An extension is **normal** if it is algebraic and the minimal polynomial of each of its elements splits in it. An algebraic extension is **separable** if each such polynomial has only simple roots in an algebraic closure.

**Definition [Lean, read].** Write $\operatorname{Emb}_K(E,L)$ for the set of field embeddings $E\to L$ fixing $K$. Define
$$
N=\bigvee_{\sigma\in\operatorname{Emb}_K(E,L)}\sigma(E)\ \subseteq L,
$$
where the join is the smallest subfield of $L$ containing $K$ and all the indicated images. This is `IntermediateField.normalClosure K E L`. The definition uses the two $K$-algebra structures alone. The specified inclusion $E\hookrightarrow L$ is one of the embeddings, so $E\subseteq N$ as actual subfields of $L$. This is `IntermediateField.le_normalClosure`. [Definition and inclusion](../sources/SOURCES.md#normal-closure-from-conjugate-images-source)

**Theorem [Lean, read].** Suppose $L/K$ is normal. Then
$$
N=K\Big(\bigcup_{x\in E}R_x(L)\Big).
$$
Every $m_x$ for $x\in E$ splits over $N$, and $N/K$ is normal. For every intermediate field $M$ of $L/K$ that is normal over $K$,
$$
N\subseteq M \quad\Longleftrightarrow\quad E\subseteq M.
$$
If $[E:K]$ is finite, so is $[N:K]$. If in addition $L/K$ is separable, this gives a finite Galois layer $N/K$.

#### From embeddings to roots and back

The polynomial $m_x$ is unchanged when $x$ is viewed under an injective $K$-map, because evaluating a polynomial and applying the embedding commute and the embedding detects zero. In particular $E/K$ is algebraic and each $m_x$ splits in $L$. Each $\sigma(x)$ is a root of $m_x$, so all the embedding images lie in the root-generated field.

For the other inclusion we use **specified-root extension** in the form `IntermediateField.exists_algHom_of_splits_of_aeval`. Its inputs are algebraicity of every element of $E$, splitting in $L$ of every minimal polynomial from $E$, and a specified root $y\in R_x(L)$. It produces $\sigma:E\to L$ with $\sigma(x)=y$. The quotient description of $K(x)$ first provides the embedding $x\mapsto y$. The split-target extension of [§6.4.15](#6415-extending-a-real-embedding-to-the-host-field-the-algebraically-closed-lift) extends that map from $K(x)$ to $E$. At a further adjunction the current minimal polynomial divides the image of the corresponding $K$-minimal polynomial, which splits in the target by hypothesis. This is the splitting check that permits extension from the prescribed starting map. It follows that each $y$ belongs to $N$. [Specified-root extension and the two inequalities](../sources/SOURCES.md#normal-closure-from-conjugate-images-source)

Now factor $m_x$ over $L$ into linear factors. Every factor has its root in $N$, so the product lies in $N[X]$. Its equality with $m_x$ descends by injectivity of $N[X]\to L[X]$. Repetitions of a root give repeated factors in the same product. The original embeddings also factor uniquely through $N$ by restricting their codomain, with the same image sets under the inclusion into $L$. Their images thus generate the whole field $N$ internally. In the pinned proof, `isNormalClosure_iff` converts this internal generation into generation by the root sets in $N$. Together with splitting this gives `Algebra.IsAlgebraic.isNormalClosure_normalClosure`. Those steps use algebraicity and splitting in the target even in the absence of an ambient normality hypothesis. The normal-ambient instance `isNormalClosure_normalClosure` obtains them by transporting $m_x$ along one embedding $E\to L$, here the inclusion. The general `normalClosure.normal` wrapper also handles an empty embedding family, whose join is the base field. [Splitting descent, codomain restriction and both wrappers](../sources/SOURCES.md#normal-closure-from-conjugate-images-source)

#### Why the whole field is normal

Splitting the polynomials of elements of $E$ and generation by their roots give the predicate `IsNormalClosure`. Normality also requires the minimal polynomial of each element of the larger field $N$ to split there. The proof of `IsNormalClosure.normal` applies the following result to the fields $K(R_x(N))$. Each is the splitting field of $m_x$, by splitting descent and generation by its roots. Splitting fields are normal by the argument already given in [§5.3.1.33](05-the-square-root-barrier-core-gm.md#normal-host-lifting). [Root-field and normality declarations](../sources/SOURCES.md#normal-closure-from-conjugate-images-source)

**Lemma (a compositum of normal extensions) [Lean, read].** A join $T=\bigvee_i T_i$ of normal intermediate fields of an extension $L/K$ is normal over $K$.

**Proof.** Each element $z\in T$ belongs to the field generated by a finite list $a_1,\ldots,a_r$ of elements of the various $T_i$. Indeed the union of the fields generated by all finite subsets of $\bigcup_i T_i$ is a field, since any two finite lists have a common larger list. Each $a_j$ is algebraic. For each $j$ use instead the field $B_j=K(R_{a_j}(L))$. Normality of the component containing $a_j$ implies that all roots in $L$ already lie in that component, by mapping its split factorization into $L$. Thus $B_j$ contains $a_j$ and is contained in $T$. The compositum $B$ of these finitely many $B_j$ is the splitting field of $\prod_j m_{a_j}$ inside $L$. The product splits in $B$, and its roots are the union of the root sets of the factors because each factor is nonzero. They generate $B$. The empty list gives $B=K$. Consequently $B/K$ is normal and the minimal polynomial of $z\in B$ splits over $B$. It is the same polynomial in $T$, so the factorization maps to $T[X]$. The argument also establishes algebraicity of each $z$. This is the finite-support step of `IntermediateField.normal_iSup`. The support is chosen separately for every $z$. [Finite support and splitting-field product](../sources/SOURCES.md#normal-closure-from-conjugate-images-source)

The root-generation equality inside $N$ makes the join of the fields $K(R_x(N))$ all of $N$. Applying the lemma proves normality, exactly the step in `IsNormalClosure.normal` that transports normality from the top intermediate field to $N$ itself.

**Minimality.** If $E\subseteq M\subseteq L$ and $M/K$ is normal, then each $m_x$ for $x\in E$ splits in $M$. Mapping that factorization into $L$ shows that every $L$-root of $m_x$ is already in $M$. Hence the root-generation formula gives $N\subseteq M$. Conversely $N\subseteq M$ implies $E\subseteq M$ by the inclusion proved above. This proves the order statement in the same ambient field. The pinned `IntermediateField.normalClosure_le_iff_of_normal` proves the forward implication by testing the inclusion embedding. In the reverse direction it uses monotonicity and the fact that the closure of a normal layer is itself. Its monotonicity route uses `AlgHom.liftNormal` and `AlgHom.liftNormal_commutes` to express the join using endomorphisms of the same normal host. That lift is the one supplied in [§5.3.1.33](05-the-square-root-barrier-core-gm.md#normal-host-lifting). [Same-host minimality and pinned order argument](../sources/SOURCES.md#normal-closure-from-conjugate-images-source)

#### Finite dimension and the extra Galois input

Suppose $[E:K]=d<\infty$, and choose a $K$-basis $b_1,\ldots,b_d$. The map
$$
\sigma\longmapsto \big(\sigma(b_1),\ldots,\sigma(b_d)\big)
$$
is injective by $K$-linearity, and each coordinate lies in the finite root set of the nonzero polynomial $m_{b_j}$. This proves finiteness of the embedding index, including for inseparable $E/K$. Every image is $K$-linearly isomorphic to $E$, so its dimension is $d$. The finite-compositum theorem from [§5.3.1.25](05-the-square-root-barrier-core-gm.md#53125-steinitzs-criterion-for-simple-extensions), `IntermediateField.finiteDimensional_iSup_of_finite`, now gives $[N:K]<\infty$. The pinned proof uses the linear ranges and the library's finite embedding instance. This dimension clause only needs $[E:K]<\infty$. [Finite index and range](../sources/SOURCES.md#normal-closure-from-conjugate-images-source)

In the source, `IsGalois.normalClosure` takes the tower $K\subseteq E\subseteq L$ and the assumption that **$L/K$ is Galois**. The normality just proved supplies one field of the Galois predicate. The other comes from separability descending along $K\subseteq N\subseteq L$. An element of $N$ has the same minimal polynomial when included in $L$, so ambient separability gives separability over $K$. Finiteness is supplied separately by finite dimension of $E$. For a finite set $S\subset L$, `FiniteGaloisIntermediateField.adjoin` first takes $E=K(S)$, invokes finite adjunction of algebraic elements, then packages precisely this $N$ with its dimension and Galois proofs. [Galois instance and finite-set constructor](../sources/SOURCES.md#normal-closure-from-conjugate-images-source)

#### The two calculations

**A cubic inside $\overline{\mathbb Q}$.** Set $E=\mathbb Q(a)$ and $L=\overline{\mathbb Q}\subset\mathbb C$ as above. The polynomial $X^3-2$ is Eisenstein at $2$. Evaluation of $\mathbb Q[X]/(X^3-2)$ at $\zeta^j a$ gives the embedding
$$
u+va+wa^2\longmapsto u+v\zeta^j a+w\zeta^{2j}a^2,\qquad j=0,1,2.
$$
These are all the embeddings since a map must send $a$ to a root. Their images are $\mathbb Q(a),\mathbb Q(\zeta a),\mathbb Q(\zeta^2a)$. Two distinct roots in one cubic image would put $\zeta$ in that field by taking their ratio, which is impossible by the tower law and $[\mathbb Q(\zeta):\mathbb Q]=2$. The join is $N=\mathbb Q(a,\zeta)$, by the ratio and the fact that this field contains all three roots. As $E$ is real, $X^2+X+1$ has no root in $E$, so $[N:E]=2$ and $[N:\mathbb Q]=6$. The factorization is $X^3-2=\prod_{j=0}^{2}(X-\zeta^ja)$. These distinct roots generate $N$, giving a finite Galois field. The root images are the same ones used for the lifting calculation in [§5.3.1.33](05-the-square-root-barrier-core-gm.md#normal-host-lifting).

For the original test in $G=\operatorname{Aut}_{\mathbb Q}(L)$, fixing $E$ amounts to fixing $a$. Fixing $N$ amounts to fixing both $a$ and $\zeta$. Complex conjugation $c$ on the chosen $L$ fixes $a$ and sends $\zeta$ to $\zeta^2$, so $G_N\subsetneq G_E$. In the finite Galois group of $N/\mathbb Q$ the same calculation gives $\operatorname{Aut}_E(N)=\{1,c|_N\}$ and $\operatorname{Aut}_N(N)=\{1\}$, with exactly the two roots of $X^2+X+1$ available for the image of $\zeta$. The strict inclusion in the original ambient group follows from the exhibited conjugation on $L$ itself. If the host is changed to the real field $E$, then only the inclusion embedding is available and its image join is $E$. The two nonreal roots are missing, so that join fails normality over $\mathbb Q$.

**A purely inseparable degree-$p$ extension.** Take $K=\mathbb F_p(t)$ for an indeterminate $t$, $L=\overline K$, and $E=K(u)$ where $u^p=t$. Eisenstein at the prime $t$ in $\mathbb F_p[t]$ gives the minimal polynomial $X^p-t$ and $[E:K]=p$. In $L[X]$ we have $X^p-t=(X-u)^p$. Hence every $K$-embedding $E\to L$ sends $u$ to $u$, and the unique image is $E$, giving $N=E$. For every $v=\sum_{j=0}^{p-1}c_j u^j$ in $E$, its $p$th power is $\sum_j c_j^p t^j\in K$. Its minimal polynomial divides $X^p-v^p=(X-v)^p$ over $E$, so it splits over $E$. Thus $E/K$ is normal, while the minimal polynomial of $u$ has a repeated root and $E/K$ is inseparable. In this case $\operatorname{Aut}_K(E)=\{1\}$ and $G_E=G_N=G$ in the ambient group, because every $K$-automorphism of $L$ fixes the unique root $u$. The ambient algebraic closure is normal, and it is inseparable over $K$.

#### Return to the given neighbourhood

Write $G_D=\{\sigma\in\operatorname{Aut}_K(L):\sigma(d)=d\text{ for all }d\in D\}$. If the test $G_E$ lies in a given identity neighbourhood $U$, use $N=\operatorname{normalClosure}_L(E/K)$ for that same $E$. The inclusion $E\subseteq N$ gives $G_N\subseteq G_E\subseteq U$. Conversely a test using a finite normal field is already a finite field test. This is the witness and the direction of the fixer inclusion in `krullTopology_mem_nhds_one_iff_of_normal`. Its hypothesis is ambient normality. The finite Galois packaging in [§6.4.37](#krull-closure-fixed-field) uses the additional separability of the ambient Galois extension. [Original Krull call and finite Galois packaging](../sources/SOURCES.md#normal-closure-from-conjugate-images-source)

In A2, `PicInf.exists_normal_level` applies the Krull equivalence to an identity neighbourhood $V$ on which right multiplication preserves a locally constant function $\phi$. The resulting finite normal field has its fixer contained in $V$, so $\phi(xu)=\phi(x)$ for every group element $x$ and every $u$ in that fixer. The separate A2 theorem `exists_finiteGalois_le` starts with a specified finite $E$ in a Galois extension and packages its normal closure together with $E\subseteq N$. Both calls use the field and inclusions just constructed. [A2 calls and classical references](../sources/SOURCES.md#normal-closure-from-conjugate-images-source)

The [local stabilizers companion](06-local-stabilizers-and-conjugate-roots.md) uses the valuation-ring and specified-root inputs above to prove the local minimal-polynomial test for a chosen prime, then traces the restriction of automorphisms in A2.

## 6.5 Remarks and formalization notes

### 6.5.1 The dictionary: Stepanov over $\mathbb F_q(x)$ versus the theta-lift chain over $\mathbb Z$

Having proved both Theorem 6.3 and Theorem 6.6 in full, we can lay the function-field prototype and
the Lean archive's number-field engine side by side [Expository]:

| Feature | Stepanov–Bombieri over $\mathbb F_q(C)$ (Theorem 6.3) | Lean archive over $\mathbb Z$ / CM host $E$ (Theorem 6.6, P7–P12) |
|---|---|---|
| **Scale parameter** | Field size $Q$ | Prime-sum cutoff $x \in [Z, Z^{3/2}]$ (`Scale.x`, `src/Formalism/LocalRingCardinality/DataParams₂.lean:10`) [Lean, read] |
| **Target sum** | Point count $\#C(\mathbb F_Q)$ or character sum $\sum_{x \in \mathbb F_Q} \chi(f(x))$ | Inert-prime Riesz sum `ASK` $\longleftrightarrow$ character sum `Level.Gm x` (`src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/ChBalance.lean:200`) [Lean, read] |
| **Multiplicity parameter $m$** | Vanishing order $m \asymp \sqrt{Q}$ at rational points | Chain length `mAt = evenCeil (sqrt (x * delta1))` $\asymp \sqrt{x}$ (`src/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EvenCeil.lean:21`) [Lean, read] |
| **Operators creating $m$ layers** | Hasse–Schmidt derivations $D_t^{(0)}, \dots, D_t^{(m-1)}$ (`[HasseSchmidt1937]`) | $m$ iterated theta lifts $U(X_0) \to U(X_1) \to \dots \to U(X_m)$ (`remark.pdf` p. 4, item 8 [Paper]; Chapter 7) |
| **Linear-algebra ambient** | Extensions $\mathbb F_{q^n}$ and Riemann–Roch space $\mathcal L((r + Q\ell)P_\infty)$ | Real $2$-cyclotomic tower $n = 2^{e} \asymp x^{2+8\varepsilon}$ (`eAt`, `nAt`) and word set $W(u_0)$ (`src/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EvenCeil.lean:15,17,86`) [Lean, read] |
| **Local vanishing / divisibility** | $\operatorname{ord}_P(\Phi) \ge m$ at each $P \in C(\mathbb F_Q) \setminus \{P_\infty\}$ | Inert-prime $p$-adic divisibility `DIV` / `Conclusion1` (`src/Formalism/RankGapBounds/MeanBoundSecondForm.lean:118` [Lean, read]; `src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:97` [Lean], Chapter 8) |
| **Global conservation law** | $\sum_P \operatorname{ord}_P(\Phi) = 0$ ($\#\text{zeros} \le \deg(\Phi)_\infty$) | Bost's Hermitian slope inequality `SlopeIneq` + `s_lower5` (`src/Formalism/RankGapBounds/MeanBoundSecondForm.lean:151`, `src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:50`) [Lean, read] |
| **Main-term extraction** | Leading pole term $Q\ell / m = Q + O(\sqrt{Q})$ | Exact cancellation `key_identity5`: $\mathrm{SDiv} - \mathrm{sum}_A\cdot\mathrm{Lam}_5 + m\,\mathrm{sum}_A\cdot\mathrm{lg} = \mathrm{Main}(u_0) + \dots$ (`src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:105`) [Lean, read] |
| **Per-step "differentiation cost"** | Pole shift $c_C m$ from $R_1^k D_t^{(k)} s_b$ ($m^2/m = m$) | Non-compounding congruence/Selmer budget $m(B_0 + N_c)$ (`BNBounds`, `src/Formalism/SizeWindowBrackets/SChain.lean:33` [Lean, read]; bounded via $Ш^1$ in Chapters 10–11) |
| **One-sided $\implies$ zeros on $\Re s = 1/2$** | Twisting + rationality of $Z(C, T)$ (Steps 2–3 of Theorem 6.3) | Positive cyclic weights $(4,3)/(3o+1)$ + Landau window criterion `formB` (Chapters 3 and 5) [Lean, read] |

### 6.5.2 Honest audit of formalization scope in node P7: `structure` packaging vs. proved algebra

It is essential not to overstate what node `P7` proves on its own [Expository]:

1. **Stepanov's function-field theorem itself is *not* in the Lean archive:** Searching all 175,187
   files confirms that the archive never formalizes curves over $\mathbb F_q$ or Theorem 6.3; Stepanov's
   method is the *informal conceptual blueprint* explained by Alpöge (`remark.pdf` pp. 1, 3–4) [Paper;
   remark pp. 1, 3–4], whereas the Lean code starts directly at the number-field data structures `D7`
   and `Data U0 W Top m f`.
2. **What is genuinely proved without `sorry` in the P7 files we read (`R3` / `[Lean, read]`):**
   - the real-analytic concavity inequality `phi_bound` (`src/Formalism/RankGapBounds/RankGapProofs/WeightedMeanData.lean:81`) and exact main-term
     cancellation `key_identity` / `key_identity5` (`src/Formalism/RankGapBounds/RankGapProofs/WeightedMeanData.lean:170`, `src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:105`);
   - the entire deduction `s_lower5` $\to$ `u_function_le_mean` $\to$ `Ga_bound5` $\to$ `each_unit_bound_statement`
     and `uniform_bound_statement` (`src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:50–242`), proving unconditionally that
     *any* `Data` record satisfying the 11 inequalities of `SizeData₂` obeys `ASK u0 ≤ Main u0 + ErrX5at`;
   - the explicit integer/rational parameter constructors `evenCeil`, `eAt`, `mAt`, `kAt`, `tAt`,
     `ranksOf`, and the rational Harish-Chandra interlacing verification `HCIn.hc` (`src/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EvenCeil.lean:11–161`),
     whose order inequalities (`u_gt_v`, `v_gt_u`, `u_last_gt`, `gap_be`, `gap_eb`) are discharged
     purely by `omega` and `linarith`;
   - the shift-covering lemmas `wt_self`, `coverS_of_cover`, `FamCore.coverS_carry` (`src/Formalism/SharpRestriction/FamCore.lean:27,47,187`)
     and the bundle projection `ChainTied.core_of` (`src/Formalism/SharpRestriction/GlobalSchurBounds/TieGlobal.lean:116`).
3. **What is packaged as `structure` fields or `Prop` hypotheses (and proved only in the deep Part II–III
   engine):** Inside `src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean` and `src/Formalism/SizeWindowBrackets/SChain.lean`, `DIV`, `QuotientSlopeBoundsWith`,
   `SlopeIneq`, `LossBounds`, and `BNBounds` are **hypotheses** (conjuncts of the `Prop` `SizeData₂`),
   and `src/Formalism/SizeWindowBrackets/SChain.lean` even contains toy `Unit`-word model propositions such as `DataCompletion` (`:126`),
   `SizesModelAt` (`:153`), and `SizesTextAt` (`:207`) used for sanity-checking the parameter inequalities
   in isolation [Lean, read]! On the actual `src/Main.lean` proof path, `ChainTied` (`src/Formalism/SharpRestriction/GlobalSchurBounds/TieGlobal.lean:97`)
   is inhabited not by a toy `Unit` model, but by the genuine automorphic chain family built in
   nodes `P17` and `P8`–`P12` (`topDesWin`, `src/Development/AutomorphicArithmetic/CharacterBoxes/DesWin.lean:11`), which we begin opening in Chapter 7.

### 6.5.3 Masullo's counterpart

Masullo's draft *The Music of the Primes* never uses Stepanov's auxiliary-polynomial method, Hasse–Schmidt
derivations, or an Arakelov chain of length $\sqrt{x}$ [Expository]. Nevertheless, **Chapter 14
("Complements", pp. 523–536)** touches two themes whose contrast with Chapter 6 is illuminating
[Paper; Masullo pp. 524–536]:

1. **Two unrelated meanings of "multiplicity" (§14.1, pp. 524–533, and §7.1, pp. 312–331):** Whenever
   Masullo writes "Multiplicity Bound" (e.g. Proposition 14.1.2.3 on p. 531, bounding $N(\rho) \le [F : \mathbb Q]$
   for non-central zeros $\rho \neq 1/2$ of a Hecke $L$-function $L(s, \chi)$, contrasted in
   Proposition 14.1.2.5 on pp. 531–532 with CM Mordell curves $Y^2 = X^3 + d$ over $F = \mathbb Q(\sqrt{-3})$
   whose central zero at $s = 1/2$ can have multiplicity $\ge 6 > [F : \mathbb Q] = 2$ conditional on
   $\operatorname{rk} E_d(F) \le \operatorname{ord}_{s=1} L(E_F/F, s)$), he means the **analytic
   vanishing order $\operatorname{ord}_{s=\rho} L(s, \chi)$ of an $L$-function at a zero** (or polar
   multiplicity of partial Euler products in §7.1) [Paper; Masullo pp. 312, 528–533]. In Alpöge's
   Stepanov strategy, "multiplicity $m \approx \sqrt{x}$" means the **divisibility / vanishing order of
   an auxiliary arithmetic object at prime ideals**, and implies nothing by itself about whether the
   critical-line zeros of $L(s, \chi)$ are simple!
2. **Why Masullo's Hardy–Sobolev trace formula fails over global function fields (§14.2, "The case of
   global function fields of positive characteristic", pp. 534–536):** At the very start of §14.2
   (p. 534), Masullo asks whether his Theorem 13.3.1.1 adapts to $F = \mathbb F_q(X)$ to give a new
   proof of the Riemann hypothesis for curves over $\mathbb F_q$, and answers bluntly: *"The short
   answer is 'no' to both parts of the question"* [Paper; Masullo p. 534]. His explanation on
   pp. 534–535 pinpoints two obstructions [Paper; Masullo pp. 534–536]:
   - Every closed point $x \in \lvert X \rvert$ has residue cardinality $\lvert k(x) \rvert = q^{\deg(x)}$,
     so **infinitely many Euler factors $(1 - q^{-\deg(x) s})^{-1}$ share the exact same vertical
     poles $s \in \frac{2\pi i}{\log q}\mathbb Z$** (unlike $\mathrm{Spec}\,\mathcal O_F$, where only
     finitely many prime ideals lie above each rational prime $p$!). Cancelling that infinite pole
     superposition in his $W^{s,2}(C_F)$ framework would force the Mellin transform of the test
     function to vanish to *infinite* order at a point, killing every nonzero holomorphic test function
     (p. 534); passing instead to a non-normable locally convex topology recovers only Weil's classical
     explicit formula with no zero-location constraint (p. 535, citing R. Meyer).
   - Moreover, **maximal curves over $\mathbb F_{q^2}$** (such as Hermitian curves, p. 535) have
     Frobenius characteristic polynomial $P_1(X) = (X + q)^{2g}$, where the eigenvalue multiplicity
     $2g$ strictly exceeds the gonality $\le g + 1$ (written "$g + 1$" on p. 535; e.g. gonality
     $q \le g + 1$ on the Hermitian curve $y^q + y = x^{q+1}$ of genus $g = q(q-1)/2$) when $g \ge 2$, violating
     the function-field analogue of his $[F : \mathbb Q]$ multiplicity bound (and over $\mathbb F_{p^2}(t)$,
     a supersingular elliptic double cover already gives a quadratic $L(s, \chi_f)$ with a double zero,
     p. 536) [Paper; Masullo pp. 535–536].

Notice the complete reversal of direction: Stepanov's method is **native to $\mathbb F_q(X)$**, and
Alpöge's 175,187-file archive is an effort to build a substitute for Frobenius/Hasse–Schmidt
multiplicity over $\mathbb Z$; Masullo's trace-formula method is designed around the prime-by-prime
incommensurability of $\log p$ over **number fields**, and breaks down over $\mathbb F_q(X)$ because
all closed-point norms are powers of a single $q$!

---

## 6.6 Lean counterpart for this chapter

Every Lean file listed below was read in full by us (`R3` / `[Lean, read]`), except that the last two
rows (Section 6.4.5) list single declarations read line by line in files not read in full. Upstream
constructions that *inhabit* `FamP` and `ChainTied` belong to Chapters 7–12 (`P17`, `P8`–`P12`). The
local period-comparison supplements in §§6.4.24–6.4.29 keep their own declaration-by-declaration
reading and review boundaries in the [local period comparison guide](./06-period-comparison-reading-guide.md)
and the [proof map](../notes/proof-map.md#chapter-6-period-comparison).

| Declaration | File:line | Mathematical content / role in Sections 6.3–6.4 | Tag |
|---|---|---|---|
| `Scale`, `Scale.L`, `b`, `a`, `X'`, `b'`, `w''`, `X''`, `delta1`, `Formalism.BasicNotions.SizeData₂`, `SizeData₂.AdmT`, `lifts`, `Fo`, `Ga`, `Ee`, `MAIN`, `VV` | `src/Formalism/LocalRingCardinality/DataParams₂.lean:9,27,29,31,33,35,37,39,45,76,186,208,218,220,222,232,238` | Concrete scale record (`L = x^ε`, `b = exp(x^ε)`, `delta1 = x^{-ε/8}`), concrete `D7`-attached `SizeData₂` structure (`:76–182`), and derived definitions `Fo`, `Ga`, `Ee`, `MAIN`, `VV` in `namespace SizeData₂`. | [Lean, read] |
| `GlobalTheory.Mem.Num.evenCeil`, `eAt`, `nAt`, `fAt`, `mAt`, `kAt`, `rAt`, `tAt`, `NAt`, `RanksOK`, `ranksOf`, `HCIn`, `HCIn.OK`, `HCIn.hc` | `src/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EvenCeil.lean:11,15,17,19,21,23,25,33,35,41,45,92,100,109` | Section 6.2.2 & 6.5.2: even ceiling `2 * ⌈y / 2⌉₊`, chain length `mAt` $\approx \sqrt{x\delta_1}$, $2$-power tower `nAt = 2^(eAt)`, rank admissibility `RanksOK`, and verified rational Harish-Chandra parameters `HCIn.hc`. | [Lean, read] |
| `ph`, `wmean`, `umean`, `Consts`, `Data`, `Data.s`, `uF`, `Main`, `HidaSetting`, `DIV`, `HComp`, `Slopes`, `SlopeIneq`, `HHBound`, `FParams` | `src/Formalism/RankGapBounds/MeanBoundSecondForm.lean:9,11,13,15,37,92,94,107,111,118,126,139,151,158,161` | Definition 6.2: abstract numerical chain record `Data U0 W Top m f`, weighted mean slope `s`, slope spread `uF`, global divisibility clause `DIV`, and Bost slope inequality clause `SlopeIneq`. | [Lean, read] |
| `wmean_le_const`, `sub_wmean_le`, `phi_bound`, `Data.SDiv`, `EDiv`, `K3`, `Data.key_identity` | `src/Formalism/RankGapBounds/RankGapProofs/WeightedMeanData.lean:34,40,81,129,131,138,170` | Lemma 6.5: weighted-mean inequalities, logarithmic concavity bound $u\log(1+H/u) \le \log(1+X)(U+b)$, and exact cancellation of $\log(\pi/v)$ and $\mathrm{lg}$ into `Main`. | [Lean, read] |
| `Lo5`, `QuotientSlopeBoundsWith`, `EComp5`, `Count5`, `LossBounds`, `MLo5`, `UBar5`, `ErrX5at`, `PointwiseBoundVariant` | `src/Formalism/SizeWindowBrackets/QuotientSlopeBoundsWith.lean:15,19,24,27,34,37,41,45,72` | Definition 6.2: remaining clauses of `SizeData₂` (`QuotientSlopeBoundsWith`, `EComp5`, `Count5`, `LossBounds`) and pointwise error bracket `ErrX5at`. | [Lean, read] |
| `s_lower5`, `Vvar_bound5`, `u_function_le_mean`, `key_identity5`, `Ga_bound5`, `weighted_mean_lower_bound_le`, `each_unit_bound_statement`, `uniform_bound_statement` | `src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:50,68,81,105,113,162,175,237` | Theorem 6.6: complete formal deduction of `ASK u0 ≤ Main u0 + ErrX5at` from the 11 clauses of `SizeData₂`. | [Lean, read] |
| `Formalism.LFunctionChainParameters.LChain.SizeData₂`, `Ident`, `BNBounds`, `CostWindows`, `RestSize`, `ChainCore` | `src/Formalism/SizeWindowBrackets/SChain.lean:17,26,33,50,53,60` | Definition 6.2: 11-clause `SizeData₂` conjunction, non-compounding budgets $B_0, N_c$ (`BNBounds`), scale windows, and `ChainCore`. | [Lean, read] |
| `wt_self`, `coverS_of_cover`, `FamCore`, `FamCore.Windows`, `FamCore.coverS_carry` | `src/Formalism/SharpRestriction/FamCore.lean:27,47,71,155,187` | Core family structure across scales $x \in \mathrm{Win}$ and shift-covering transfer across $u_0 < n$. | [Lean, read] |
| `NoGain`, `FamP`, `DFamP` | `src/Formalism/SharpRestriction/ParConsts.lean:24,31,99` | Enriched chain-family structure `FamP eps` extending `FamCore eps` with lattice ties, dropped-prime criteria, and pinned constants. | [Lean, read] |
| `TiePts`, `TieGlobal`, `TieLocal`, `TieArith`, `ChainTied`, `ChainTied.core_of` | `src/Formalism/SharpRestriction/GlobalSchurBounds/TieGlobal.lean:39,50,63,84,97,116` | Bridges a family `Fm : FamP eps` (`D7` + `BasicNotions.SizeData₂`) to `Data` + `LChain.SizeData₂` (`ChainCore` / `CoreAtH`). | [Lean, read] |
| `Mod.data`, `Mod.Ee_eq`, `Mod.model_slopes_five`, `Mod.s_eq`, `SlopesN_at`, `LoU`, `SlopesNF` | `src/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean:464,671,677,687,181,177,254` | Section 6.4.5 (Proposition 6.11): the main-path `Data` record, with ranks as weights and `HLat.mu` as slopes; Clause 7 transported from `SlopesN_at`; `Data.s = sFrame`. | [Lean, read] |
| `HLat`, `HLat.rank`, `HLat.mu`, `dU`, `Rsum`, `sFrame`, `DivData`, `sizeOfVal` | `src/Formalism/LocalRingCardinality/DataArith.lean:61,82,84,127,129,131,139,46` | Section 6.4.5 (Definition 6.7): hermitian $\mathcal O_K$-lattices, the archive-normalized slope, and the rank-weighted frame average. | [Lean, read] |

**Summary of the chapter.** Over a finite field $\mathbb F_q$, Stepanov's and Bombieri's auxiliary
polynomial $\Phi = \sum_{b=1}^B s_b u_b^Q$ combines Hasse–Schmidt divided-power derivations $D_t^{(k)}$
(Lemma 6.1, which treat $Q$-th powers as constants for $k < Q$) with distinct-valuation linear
independence (Lemma 6.2, valid for $r < Q$) to force vanishing of multiplicity $m$ at rational points,
dividing the leading pole cost by $m$ and balancing $Q/m + m$ at $m \asymp \sqrt{Q}$ to prove the
Hasse–Weil bound $\lvert \#C(\mathbb F_q) - (q + 1) \rvert \le 2g\sqrt{q}$ (Theorem 6.3) and Weil's
character-sum bounds (Corollary 6.4) `[Stepanov1969]`, `[Bombieri1973]`, `[Schmidt1976]` [Expository].
Over $\mathbb Z$, node `P7` of the Lean archive mirrors this zero-versus-pole comparison in genuine
`sorry`-free algebra (`each_unit_bound_statement`, Theorem 6.6) [Lean, read]: given the 11-clause
package `SizeData₂` at even chain length `mAt` $\approx \sqrt{x\delta_1}$ (`src/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EvenCeil.lean:21`),
$m$-step inert-prime divisibility (`DIV`) bounds the weighted mean slope $s(u_0)$ from below while
Bost's slope inequality (`SlopeIneq`) bounds $s(u_0)$ from above, cancelling $\mu_{CC}(u_0)$ and
$\log(\pi/v)$ (`key_identity5`) to bound `ASK` by `Main + ErrX5at`. On the main path the weights in
$s(u_0)$ are lattice ranks, $s(u_0)$ is the frame average `sFrame`, and Clause 7 is transported from
`SlopesN_at` by `model_slopes_five` (Section 6.4.5). How the archive actually builds
$m$ commuting "derivatives" over a CM field out of **iterated theta lifts** is the subject of Chapter 7.
