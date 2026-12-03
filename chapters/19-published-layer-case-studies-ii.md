# Chapter 19. Published layer case studies II

> **Status tags used in this chapter:** `[Lean, read]` for definitions, wrappers and local
> deductions read line by line (`R3`), including the main-path producer and consumer lines of
> Sections 19.0, 19.3, 19.4 and 19.6; `[Lean]` for declarations cited at statement level (`R2`);
> `[Paper]` for the published sources; `[Expository]` for our comparisons and worked examples;
> `[Open]` for proof cones, readers and normalizations that we have not traced.

Chapter 18 compared fourteen `Published` propositions with the theorems their names evoke. This
chapter treats six more, all from the automorphic side of the archive: two existence theorems for
Galois representations (Shin; Chenevier–Harris) and four statements from the theta and doubling
machinery (absolute convergence of theta integrals; the global doubling method; the unramified
doubling integral at a split place; the Rallis inner product formula in the convergent range).

For each proposition we ask two questions. The first is the fidelity question of Chapter 18:
does the `Prop` say what the paper says? The second is new here: where does the proof of
`src/Main.lean` actually touch the proposition? An `import` line only shows that a module is
reachable. A proposition is *used* when a proof term mentions it: a theorem that proves it (a
producer), and a theorem that takes it as a hypothesis or reads it out of a bundle (a consumer).
We follow such terms from the main theorem downwards and read the shortest producer–consumer
pairs line by line.

The answer differs sharply between the two groups. The two Galois propositions are never
mentioned by any proof term in the pinned archive. The four automorphic ones are produced in the
literature layer and handed to the main assembly, but in one case the proposition handed over is
a weakened variant of the one whose name appears in the published-theorem files.
Within the Rallis case study, [§19.6.3](#1963-unfolding-the-doubling-basic-identity) proves the convergent doubling identity from the section and cusp-form inputs.


[§19.6.4](#1964-two-ranges-for-the-fock-siegelweil-formula) assembles the Fock Siegel–Weil formula over both rank ranges. [§19.6.5](#1965-from-the-inert-spherical-sum-to-the-standard-local-factor) evaluates the inert local integral for the same adelic section and coefficient in the local far-right half-plane.
[§19.6.5.1](#19651-the-lapidrallis-denominator-at-an-inert-place) identifies the original Lapid–Rallis denominator at inert places of odd residue characteristic.
[§19.6.6](#1966-how-bounded-zonal-functions-constrain-satake-parameters) derives the Satake bound from boundedness and the inert local integral.
[§19.6.7](#1967-why-unitary-cartan-exponents-come-in-opposite-pairs) proves the symmetry of the elementary divisors used by the inert Cartan adapter.
[§19.6.8](#1968-why-a-submodule-and-its-ambient-module-have-compatible-bases) proves the compatible-basis theorem over a PID that supplies the diagonal for the Cartan calculation.
[§19.6.9](#1969-why-integral-gl-equivalence-gives-integral-unitary-double-cosets) constructs two integral unitary factors from an integral GL equivalence between matrices preserving the same Hermitian form.

## 19.0 How the main path reaches the literature layer

**Motivation.** Chapters 11–13 reached the literature layer from below, through `VWin` and the
local Langlands interfaces. Here we start at the top. The final theorem of the archive is three
lines long, and each of its lines names the next term to open.

**Definition 19.1 (the row and the literature bundle).** Write `Row0b recT` for the statement
`UpperTheory.GalStar.Row0b` with the reciprocity notion `recT`. It asserts: for every CM field
$E$ with algebraic closure $\Omega$, prime $\ell$, comparison isomorphism $\iota$, rank $a\ge1$,
cuspidal representation $\pi$ that is regular algebraic and forms a polarized pair with a Hecke
character $\chi$ of the maximal totally real subfield, there are a representation
$r : G_E\to\mathrm{GL}_a(\overline{\mathbb Q}_\ell)$, a weight and a Hodge–Tate multiset satisfying
the property bundle `PropsB` (continuity, semisimplicity, local–global compatibility away from
$\ell$, weights, and the clauses above $\ell$). See
`src/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/WeightsConjBis.lean:54–73`.
The literature bundle `OpenLiteratureStatements` has three fields: two copies of this row
(`caraianiLocalGlobalDual`, `galoisRepOfPolarizedPairLit`) and the existence statement
`localLanglandsExists`. See
`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:215–218`. [Lean, read]

**Lemma 19.1 (the top of the main path).**

1. `riemannHypothesis` is `riemannHypothesis_of_everyCharacter everyCharacter`, and
   `everyCharacter` is `everyCharacter_of_row galoisLocalGlobalStrong_recParameter`.
2. `everyCharacter_of_row h` feeds the literature assembly with the bundle
   $\langle h, \mathtt{recTExists}, h\rangle$ and with `vwin_of_row h`.
3. The row itself is produced by the archive's theta-lift construction:
   `galoisLocalGlobalStrong_recParameter` is `galoisRepresentations_of_thetaLift tLiftK`, which is
   `galoisLocalGlobalStrong_of_geometry_lift geoOne_holds tLiftK`, which applies `Row0.row0b` to
   `rest (coreAll_of …)`.
4. The literature assembly `every_character_of_literature_of_vWin O hV` passes the bundles
   `published_results_eigen O` and `published_results_first O` to
   `every_character_of_theta_integrals_local_matching`.

*Proof.* (1) and (2) are the three theorems of
`src/Development/AutomorphicArithmetic/CharacterBoxes/MainConclusion.lean:7–14`. (3) is
`src/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/RowSrc.lean:6`,
`src/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GaloisRepresentationsOfThetaLift.lean:6`
and `src/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/Development.lean:18–31`.
`Row0.row0b` only weakens the property bundle `Props` to `PropsB` field by field
(`src/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/WeightsConjBis.lean:75–86`).
(4) is `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:810–812`. $\square$ [Lean, read]

The deep lemmas named in (3), `coreAll_of_core` and
`galoisLocalGlobal_of_localGlobalCompatibility`, are cited here at statement level. [Lean]

**Remark (what the table below records).** For each proposition we list the theorem that
produces it on the main path, the place where the literature layer hands it on, and the first
line we found that reads it.

| Proposition | Producer on the main path | Handed on at (`EveryCharacterOfLiteratureOfVWin.lean`) | First reader found |
|---|---|---|---|
| `ShinGaloisRep` | none | none | none (Lemma 19.2) |
| `ChenevierHarris` | none | none | none (Lemma 19.2) |
| `WeilThetaConvergence` | `UpperTheory.Lit.weilThetaConvergence` | `:483–484` | `rallis_of_dm`, Section 19.3 |
| `DoublingMethod` | replaced by `DoublingMethodLocalZetaIntegrals` | `:371–372`, `:654`, `:678`, `:740` | `rallis_of_dm` and two bundle readers, Section 19.4 |
| `UnramifiedDoublingGL` | `GlobalTheory.UnramDoublingProof.unramifiedDoublingGL` | `:529–530`, `:655`, `:679`, `:741` | two bundle readers, Section 19.5 |
| `RallisInnerProductConvergent` | `rallis_of_dm` | `:485–486`, `:739` | not found, Section 19.6 |

## 19.1 Shin's Galois representation

**Motivation.** Local compatibility can preserve the monodromy operator or only the
characteristic polynomials of Weil elements. The distinction matters at ramified places.

**Example.** In rank two the decreasing infinity parameters $(3/2,1/2)$ have gap $1$,
which fails the strict slight-regularity test. The pair $(5/2,1/2)$ has gap $2$ and passes
the numerical test. These are tests of the guard for proposed infinity data. [Expository]

**Definition.** `ShinGaloisRep` universally quantifies over CM fields, primes and cuspidal
representations of rank $a\ge2$ that are conjugate self-dual, regular algebraic and
`OddOrSlightlyReg`. It supplies one continuous semisimple representation. Away from
$\ell$, the equality uses `algNorm` of an explicitly equivalent contragredient.
At coefficient-prime bridges it supplies potential semistability, prescribed jumps, and
crystalline or semistable assertions under the spherical or Iwahori conditions respectively.
See `src/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/ShinGaloisRep.lean:13–31`. [Lean]

| Polarity | Clause |
|---|---|
| Input | Odd rank or one strict gap at an even index |
| Output | One global representation, then local assertions for every eligible choice |
| Input to local clause | A tied period-ring system and an inducing bridge |

**Lemma (parity guard).** At even rank, `oddOrSlightlyReg_iff_of_even` removes the odd-rank
disjunct by contradiction and introduces the other disjunct directly. The auxiliary
`SlightlyRegAll.slightlyReg` takes the pair of indices $0,1$ using $a\ge2$.
See `src/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/OddOrSlightlyRegIffOfEven.lean:16–35`. [Lean, read]

**Lemma 19.2 (the two Galois propositions are never used).** In the pinned archive the names
`ShinGaloisRep` and `ChenevierHarris` each occur on exactly three lines: the definition, and an
`import` of the defining file in
`src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ClauseAtOfRepIso.lean:17–18` and in
`src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SphericalContragredientMonomial.lean:17–18`.
Hence no theorem proves either proposition, no theorem assumes it, and no structure has a field
of that type. [Lean, read]

*Proof.* A Lean term can refer to a constant only through its name, and neither definition
carries an attribute that would let a tactic find it. We searched every line of the 175,187
`.lean` files of the pinned tarball for the two names and read each of the six hits. The count is
easy to reproduce: `tar -xzOf lean.tar.gz | grep -c ShinGaloisRep` prints `3`, and likewise for
`ChenevierHarris`. $\square$

The row of Definition 19.1 is the archive's own replacement. Lemma 19.1(3) shows that the main
path obtains it from the theta-lift construction, so neither Shin's theorem nor
Chenevier–Harris enters the proof of `src/Main.lean` under these names. The local clauses that
both propositions share with the row are separate definitions (`ClauseAt` in Section 19.2).

**Comparison.** Shin's Theorem 1.2 says “$\Xi$ is slightly regular, if $m$ is even” and
“an isomorphism of Weil-Deligne representations” in (i). The parity and the full local
comparison have counterparts in the Lean interface. The paper also enumerates purity
conditions in (ii)–(iii). [Shin2011]

**Remark (status).** The earlier question whether `Row0b` consumes this proposition directly is
settled by Lemmas 19.1 and 19.2: it does not, and no archive proof of the proposition exists.
What remains is a fidelity question about a statement the main path never uses: the comparison
of Shin's normalization with `wdOf` and the contragredient in the Lean clause is [Open].

## 19.2 Chenevier–Harris and monodromy

**Motivation.** A bound on monodromy, vanishing of monodromy, and equality of Weil
characteristic polynomials are distinct outputs.

**Example.** On a two-dimensional space take Frobenius with matrix
$\operatorname{diag}(q^{-1},1)$ and trivial inertia. Both $N=0$ and $N=E_{12}$ satisfy
$FNF^{-1}=q^{-1}N$. The characteristic polynomials coincide on every Weil element
while the monodromy ranks are $0$ and $1$. [Expository]

**Definition.** `ChenevierHarris` takes a conjugate self-dual cohomological cuspidal
representation over a CM field with $a\ge2$. It produces a continuous semisimple
representation with Weil characteristic-polynomial equality away from $\ell$ and
`mono0` at spherical places away from $\ell$. At inducing period-ring bridges the
conclusions are de Rham, jumps with shift $(a-1)/2-z$, and crystallinity under a
spherical hypothesis. See
`src/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/ChenevierHarris.lean:13–31`. [Lean]

| Polarity | Clause |
|---|---|
| Input | Cohomological and conjugate self-dual |
| Output | One representation with all the local conclusions |
| Input to conditional output | Spherical local component for `mono0` or crystallinity |

**Lemma (transport of local clauses).** The related `ClauseAt` separates characteristic
polynomials, purity, de Rham with jumps, crystallinity and the Iwahori clause. Its transfer under
`RepIso` conjugates the Weil representation and the restrictions to decomposition groups.
The `ss` and `pure` clauses rewrite via `wdOf_eq_of_conj`. The de Rham and crystalline
clauses use `local_conj`; the Iwahori branch transports semistability and then `wdAt`.
This is a transport lemma for local clauses.
See `src/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsWeight.lean:25–48`
and `src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ClauseAtOfRepIso.lean:31–60`. [Lean, read]

`ClauseAtOfRepIso.lean` imports the files defining `ShinGaloisRep` and `ChenevierHarris`, but its
proofs use only `ClauseAt` and the transport lemmas. This is the import-without-use pattern of
Lemma 19.2.

**Comparison.** The published introduction refers to “the partial ordering on the
associated Weil-Deligne representations” and says the representation “is de Rham
(in Fontaine’s sense).” The former includes monodromy information beyond a
characteristic-polynomial test. The latter parallels the inducing-bridge clause.
The paper's crystalline Frobenius polynomial comparison is additional data.
[ChenevierHarris2013]

**Remark (status).** By Lemma 19.2 the archive neither proves nor uses `ChenevierHarris`, so the
question of its use by `Row0b` is closed. The comparison above describes an unused interface;
the paper's own proof is outside the archive and is not audited here.

## 19.3 Absolute theta convergence

**Motivation.** The inner product argument integrates a theta kernel along a quotient.
Absolute convergence is an input to that step.

**Example.** At target rank $6$ and Witt index $2$, theta degree $3$ passes
$3+2<6$ and degree $4$ fails $4+2<6$. The numerical equality case gives no
convergence conclusion from this interface. At Witt index zero the separate
anisotropic disjunct applies, for instance at degree $5$ and rank $6$. [Expository]

**Definition.** `WeilThetaConvergence` assumes $n\ge1$ and Witt index zero or
$n+\operatorname{wittIdx}(V)<\operatorname{rank}(V)$. For every eligible infinity
family, Haar measure and element of `schwartzA`, the output is `absThetaInt < ⊤`.
See `src/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/WeilThetaConvergence.lean:18–21`. [Lean]

| Polarity | Clause |
|---|---|
| Input | Theta degree, Witt rank guard, specified Schwartz inputs |
| Output | Finiteness of the absolute integral for every Haar measure |

**Lemma 19.3 (reduction to a Siegel set).** `weilThetaConvergence_of_siegelSet` derives
`WeilThetaConvergence` from the Siegel-set statement `SiegelSetUnitary`.

*Proof.* The proof obtains a Witt frame with $r\le\operatorname{wittIdx}(V)$ and transfers the
guard to $r$. It bounds the quotient integral by an integral on a Siegel set, then bounds that by
a torus integral with the modulus factor. The strict inequality makes the cited torus integral
finite. See
`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilThetaConvergenceOfSiegelSet.lean:23–54`. $\square$ [Lean, read]

**Lemma 19.4 (producer and consumer on the main path).**

1. The archive proves `SiegelSetUnitary` as `siegelSetUnitary_of_core`, defined as
   `siegel_of_core siegelCore_holds`, and proves `WeilThetaConvergence` as
   `weilThetaConvergence_of_siegelSet siegelSetUnitary_of_core`.
2. The literature layer supplies this theorem as `weil_theta_convergence_of_literature O` and
   passes it, with the doubling input of Section 19.4 and the convergent Siegel–Weil formula, to
   `rallis_of_dm`.
3. Inside `rallis_of_dm` the hypothesis is read twice: in the convergent Siegel–Weil evaluation of
   the theta kernel and in the $L^2$ and moderate-growth bounds for the kernel.

*Proof.* (1) is `src/Development/AutomorphicArithmetic/ThetaCorrespondence/WeilRepresentation/WeilTheta.lean:7–10`.
(2) is `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:483–486`.
(3) is `src/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/RallisDM.lean:52`
and `src/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/RallisDM.lean:63`. $\square$ [Lean, read]

**Comparison.** Gan–Qiu–Takeda Theorem 1.3 distinguishes “the second term range or the
convergent range” according to whether $m\le n+\epsilon_0+r$. In the unitary
case $\epsilon_0=0$ the strict branch of the Lean guard selects the convergent
side of this boundary. [GanQiuTakeda2014]

**Remark (status).** §§19.3.1–19.3.11 trace the Siegel-set producer through the
measure bound, rational cover, lattice majorant, arithmetic supply, Schwartz input,
adelic coordinates, weighted lattice count, CM-type place identification, the host
fields behind it, the construction of the raw host with the choice of $\varphi_0$, and the
layer host of the second constructor.

- [§19.3.11.1](#193111-complex-conjugation-the-real-fixed-field-and-the-cm-type-of-the-layer-host) Layer conjugation, real fixed field and CM type.
- [§19.3.12](#19312-the-finite-group-and-the-stable-frame-order) The finite group and the stable frame order.
- [§19.3.13](#19313-the-discriminant-of-the-second-hosts-real-subfield) Discriminants of the second host.
- [§19.3.14](#19314-integral-power-bases-and-discriminants-at-prime-power-conductor) Integral power bases at prime-power conductor.
- [§19.3.15](#19315-integral-bases-at-general-cyclotomic-conductor) Integral bases at general conductor.
- [§19.3.16](#19316-relative-trace-after-extending-the-base-field) Relative trace after extending the base field.

[§19.3.17](#19317-cyclotomic-integer-quotients-and-translated-integral-bases) explains the cyclotomic
integer-ring input used when comparing residue maps out of the ambient field.
[§19.3.18](#19318-cyclotomic-irreducibility-and-the-primitive-roots-minimal-polynomial) proves the minimal-polynomial identity used in that presentation and in the host's degree and Galois calculations.

[§19.3.19](#19319-from-conjugate-roots-to-power-basis-isomorphisms) constructs the algebra automorphism that sends the original root to a unit power.

[§19.3.20](#19320-root-discriminant-bounds-for-the-general-raw-host) develops the root discriminant bounds for the general raw host using its Artin kernel.

[§19.3.21](#19321-from-trivial-inertia-to-the-unit-relative-different) proves how trivial inertia gives the unit relative different and the signed square for the same host. [§19.3.22](#19322-constructing-the-unramified-extension-of-the-raw-host-the-decomposition-type-i-producer) constructs the finite unramifiedness input.

### 19.3.1 Siegel sets and the integrable majorant

**Motivation.** The absolute theta integral lives on the left quotient of the
adelic unitary group by its rational points. A Siegel set gives representatives
for that quotient and separates the directions that can go to infinity from
compact factors. Three estimates enter the argument: a cover bounds the
quotient integral by an integral on the group, a Haar bound reduces that
integral to the torus, and the torus density must absorb the growth of the
absolute theta sum. [Lean, read]

**Example (the smallest positive Witt rank).** Take $F=\mathbb Q$,
$E=\mathbb Q(i)$ and the hyperbolic Hermitian plane with Gram matrix
$J=\begin{pmatrix}0&1\\1&0\end{pmatrix}$. The two coordinate vectors form a
Witt frame, so the Hermitian dimension is $m=2$ and the Witt rank is $r=1$.
The torus element scales them by $u$ and $u^{-1}$ at infinity and is the
identity at finite places. For any positive cutoff $c$, the cone is
$[c,\infty)$, the modulus is $u^2$, and the cone density is $u^{-3}du$.
Thus the constant majorant has integral $1/(2c^2)$. With growth $u^\beta$
the integral is $c^{\beta-2}/(2-\beta)$ for $\beta<2$. At $\beta=2$
its integral up to $R$ is $\log(R/c)$, which tends to infinity.
This endpoint is the model majorant for theta degree $1$ in this dimension.
For a convergent theta-degree example keep $r=1$ and take a hyperbolic plane plus an anisotropic line, so $m=3$. At degree $n=1$ the majorant $u^2$ against $u^{-5}du$ has integral $1/(2c^2)$. [Expository]

**Definition.** Fix number fields $F\subset E$ with the archive's CM
extension hypothesis `IsCMExt F E σ` and conjugation $\sigma$.
Let $J$ be an $m$-by-$m$ nondegenerate $\sigma$-Hermitian matrix and put
$G=U(J)(\mathbb A_F)$ and $\Gamma=U(J)(F)$, embedded diagonally.
These are `GAd σ J` and `ratPts σ J`. A Witt frame consists of
$m$-by-$r$ matrices $X,Y$ with $X^\dagger JX=Y^\dagger JY=0$, $X^\dagger JY=I_r$ and
anisotropic common orthogonal complement. The dagger denotes conjugate
transpose. The subgroup $P$ preserves the flag of columns of $X$, acting
on them by an upper triangular matrix. Write $P^1$ for the part whose
diagonal entries each have adelic absolute value $1$.

The continuous torus homomorphism $a(s)$, for $s\in\mathbb R^r$, has
archimedean eigenvalues $e^{s_i}$ on $X_i$ and $e^{-s_i}$ on $Y_i$, fixes
the common complement, and has trivial finite component. For $u_i=e^{s_i}$
write $a(\log u)$ for the same element. Use zero-based indices. The cutoff
$c>0$ imposes $u_i>0$, $u_i\ge c u_{i+1}$ for $0\le i<r-1$, and
$u_{r-1}\ge c$ if $r>0$. Call this set $D_c$ and write $L_c=\log D_c$.
Then $S=\Omega a(L_c)K$. Here $K$ is a compact subgroup and $\Omega$
a compact subset of $P^1$. If $r=0$, the torus and cone each have one point.

Let $b=[F:\mathbb Q]$. The archive uses
$\rho_2(m,s)=\sum_{i=0}^{r-1}(m-2i-1)s_i$ and
$\rho(s)=2b\rho_2(m,s)$. Its modulus is
$\delta(u)=\prod_i u_i^{2b(m-2i-1)}$. The sign convention is that
right translation by $a(s)$ pushes left Haar measure on $P$ to
$e^{\rho(s)}$ times itself. The logarithmic density is
$e^{-\rho(s)}ds$, and its expression in positive coordinates is
$\delta(u)^{-1}\prod_i(du_i/u_i)$. The ambient Haar measure is arbitrary.
The auxiliary measure on $K$ has mass one. [Lean]

Definitions and normalization are in
`src/Development/AbelianVarietyTheory/Definitions/Foundations/OfInfProjInfMulOfFinProjFin.lean:40,349`,
`src/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsSmoothModerateOfIsAutFunSm.lean:21–53,91–109`,
`src/Development/WeilBound/ThetaLifts/FrameEstimates/SquareIntegrableWeilRange.lean:52`,
and `src/Development/WeilBound/ThetaLifts/Reductions/SiegelPar.lean:75–79`.

**Lemma (Siegel-set control).** In the setting just defined, assume
$G=PK$, $K$ is compact and in `GoodPosition`, $\Omega\subset P^1$ is
compact, and $c>0$. Good position here means each element of $P\cap K$
is a product of a frame-diagonal Levi element in $K$ and a unipotent element
in $K$ whose flag action has diagonal $1$ and whose displacement on the
orthogonal complement of $X$ takes values in the span of $X$.
Then $S$ is closed. For every Haar measure $\mu$ on $G$, it has finite
$\mu$-measure and there is a finite $C_\mu\ge0$ such that for every
$f:G\to[0,\infty]$ and measurable $H:\mathbb R^r\to[0,\infty]$ with
$f(p a(\log u)k)\le H(u)$ for all $p\in\Omega$, $u\in D_c$ and
$k\in K$, one has
$\int_S f\,d\mu\le C_\mu\int_{D_c}H(u)\delta(u)^{-1}\prod_i(du_i/u_i)$.
Use the nonnegative lower integral, defined via measurable simple
minorants. The production statement allows arbitrary $f$. [Lean, read]

**Proof.**

1. **Coordinates and closedness.** The parabolic is closed. The
   continuous additive map $\tau:P\to\mathbb R^r$ extracted from the
   diagonal absolute values satisfies $\tau(a(s))=s$,
   $\tau(P^1)=\{0\}$ and $p a(-\tau(p))\in P^1$.
   The last property also refines $G=PK$ to a decomposition with a
   $P^1$ factor and an unrestricted positive torus factor. Exponentiation
   identifies $L_c$ with $D_c$. In logarithmic coordinates the remaining
   cutoff inequalities are closed, and uniqueness of the torus element
   gives the set equality $S=\Omega a(L_c)K$. The continuous left
   inverse $\tau$ makes the section a closed embedding into $P$.
   Its closed cone image is also closed in $G$. Multiplication on
   either side by the respective compact set preserves closedness.
   See `src/Development/WeilBound/ThetaLifts/Reductions/SiegelOfCore.lean:18–76`
   and `src/Development/WeilBound/ThetaLifts/Reductions/SiegelHaar.lean:130–133`.

2. **Haar measure in logarithmic coordinates.** For any compact
   $B\subset\ker\tau$ and left Haar measure $\nu$ on $P$, put
   $T=B a(\mathbb R^r)$. This is closed by the preceding argument.
   Restrict $\nu$ to $T$, weight it by $e^{\rho(\tau(p))}$ and push it
   forward by $\tau$. The resulting measure on $\mathbb R^r$ is
   translation invariant. Indeed $T$ is stable under right translation
   by $a(s)$, $\tau(p a(s))=\tau(p)+s$, and the weight at $p a(s)$ is
   $e^{\rho(s)}$ times the weight at $p$. In the integral of a
   translated test function this factor cancels the factor in the
   pushforward of $\nu$. The weighted measure is finite on compacts:
   the preimage in $T$ of a compact $Q$ is $B a(Q)$, compact, with
   bounded weight there. Uniqueness of translation-invariant locally
   finite measure gives a finite nonnegative multiple of Lebesgue
   measure, allowing the zero measure. Testing against a measurable
   function times $e^{-\rho}$ removes the weight. Thus
   $\int_T h(\tau(p))\,d\nu(p)=C_B\int h(s)e^{-\rho(s)}ds$.
   See `src/Development/WeilBound/ThetaLifts/Reductions/SiegelHaar.lean:135–206`.

3. **Compact fibers and domination.** Set $M=P\cap K$.
   The image $\tau(M)$ is a bounded additive subgroup. For $m_0\in M$,
   $\tau(m_0^j)=j\tau(m_0)$, forcing $\tau(m_0)=0$. Good position and
   compactness give commutation of $M$ with the torus.
   Apply step 2 with $B=\Omega M$. The Haar product theorem for
   $G=PK$ writes the integral of each nonnegative measurable test
   function as a finite constant times the iterated integral over
   $P$ and $K$, using left Haar on $P$ and probability Haar on $K$.
   Use this identity on each simple minorant of $\mathbf1_S f$.
   If $pk=q a(s)k'$ is in $S$ with $p\in P$, $q\in\Omega$, $s\in L_c$
   and $k,k'\in K$, then $(q a(s))^{-1}p=k'k^{-1}\in M$. Consequently
   $p\in\Omega M a(\mathbb R^r)$ and $\tau(p)=s$.
   The minorant at $pk$ is therefore bounded by
   $\mathbf1_T(p)(\mathbf1_{L_c}(H\circ\exp))(\tau(p))$. Outside $S$
   it is zero. Integrate this bound over $K$, whose mass is one,
   then apply step 2 and take the supremum over simple minorants.
   See `src/Development/WeilBound/ThetaLifts/Reductions/SiegelHaar.lean:216–304` and the Haar product input [Lean] in `src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarProductClosedCompactHolds.lean:239–266`.

4. **Jacobian and finite volume.** The derivative of coordinatewise
   exponentiation is diagonal with determinant $\prod_i e^{s_i}$.
   It is injective on $L_c$ with inverse coordinatewise logarithm.
   In the change-of-variables formula the determinant cancels the
   denominator $\prod_i u_i$, leaving the stated logarithmic density.
   For finite volume apply the bound with $f=H=1$. Backward induction
   from the last cutoff gives $u_i\ge c^{r-i}$. On the product of
   these half-lines the density is the product of
   $u_i^{-2b(m-2i-1)-1}$. A Witt frame gives $2r\le m$, so each
   exponent is strictly below $-1$. Product integrability and
   monotonicity give finiteness. In rank zero the product has mass one.
   See `src/Development/WeilBound/ThetaLifts/Reductions/SiegelOfCore.lean:78–230`.
   $\square$

**Remark (where the reduction data enter).** The lemma takes $PK$ and
good position as inputs. The theorem `siegel_of_core` takes the
proposition `SiegelCore` as an ordinary proof parameter. In addition
to the hypotheses in the lemma, this parameter gives $G=\Gamma S$,
compact containment of $a^{-1}pa$ on the cone, the height inequality
$\operatorname{ht}(g)\le C\operatorname{ht}(\gamma g)^A$
for $g\in S$, $\gamma\in\Gamma$, and rapid decay
$|\phi(g)|\operatorname{ht}(g)^N\le C_N$ on $S$ for smooth moderate
cuspidal $\phi$ and each $N$. The proof packages these inputs with the
refined Iwasawa decomposition, closedness and the measure lemma.

The actual `siegelCore_holds` forwards to `SiegelRed.siegelCore`.
That proof assembles the archimedean and finite compact subgroups
and their good-position data into one $K$, takes $\Omega,c$ and the
rational cover from `unitary_siegel_domain_exists`, and fills the
three remaining fields with `conj_compact`, `cusp_form_siegel_bound`
and `cusp_form_rapid_decay`. These assembly steps are [Lean, read].
See `src/Development/WeilBound/ThetaLifts/Reductions/SiegelCore.lean:18–50`,
`src/Development/WeilBound/ThetaLifts/Reductions/SiegelOfCore.lean:232–236`,
`src/Development/WeilBound/CoreStatements/AbelianHeightsDuality/PublishedTheoremStatements/SiegelSetUnitaryHolds.lean:7–8`,
and `src/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SiegelSetUnitary.lean:17–30`.

**Consumption by `WeilTheta`.** In the production consumer, let $n$
be the theta degree and $m$ the dimension of $V$. The integral is of
the descended sum of absolute values
$\sum_{\xi\in E^{m\times n}}|\Phi(g^{-1}\xi)|$
on the left quotient by $\Gamma$ with `autMeasure` induced from $\mu$.
After installing the adelic topology, the proof obtains a Witt frame,
bounds $r$ by the Witt index and derives $r=0$ or $n+r<m$.
The Schwartz hypotheses give continuity. Closedness and rational
coverage then bound the quotient integral by the group integral on
$S$. For the pointwise bound, write $p a k=a(a^{-1}p a k)$.
The parenthesized factor lies in the product of the supplied compact
conjugation set and $K$. The theta estimate on that compact product
supplies $H(u)=C_\Phi\prod_i u_i^{2bn}$. The consumer applies the
Haar inequality with this $H$, pulls $C_\Phi$ out of the integral,
and uses the weighted cone estimate below. The bare finite-volume
field, height bound and rapid-decay field are discarded in this
proof. [Lean, read]

See
`src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/WeilSiegelFormulaUnitary.lean:24–31`,
`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilThetaConvergenceOfSiegelSet.lean:23–54`,
and
`src/Development/AutomorphicArithmetic/ThetaCorrespondence/WeilRepresentation/WeilTheta.lean:7–10`.

**Why the two comparison bounds apply.** The quotient measure is the
pushforward of group Haar restricted to the archive's standard measurable
fundamental domain. The absolute theta sum is rationally left invariant by
reindexing the rational matrices. Hence the quotient integral equals the
group integral over the standard domain. Intersect that domain with the
countably many translates of $S$. Their union covers the domain.
Subadditivity gives an upper bound by the sum of integrals over the pieces.
Translate the integrands back using rational invariance. The fundamental
domain formula identifies that sum with the integral on $S$.
See
`src/Development/AbelianVarietyTheory/Definitions/Foundations/AestronglyMeasurableQuotMeasureIffLift.lean:283,650`,
`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsThetaIntLeSetLIntegralOfCover.lean:13–30`
and
`src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LintegralFundamentalDomainLeOfMeetsOrbits.lean:9–31`.
[Lean, read]

For the growth bound, the Schwartz hypothesis gives a finite-adelic
support and a family of archimedean decay majorants indexed by an order
$N$. The compact-factor estimate enlarges the support and bounds the
majorant after multiplication by $y^{-1}$ uniformly for $y$ in the
compact product. The rational-point sum estimate for the enlarged support
chooses $N$ and gives the power $\prod_i u_i^{2bn}$. With that $N$,
use $(ay)^{-1}\xi=y^{-1}(a^{-1}\xi)$ to compare each absolute theta
summand with the enlarged majorant evaluated at $a^{-1}\xi$.
The proof replaces the Schwartz constant by its maximum with zero,
multiplies by the nonnegative compact-factor constant, then sums using
monotonicity of the nonnegative series. The resulting constant is the
product of these two constants and the rational-point sum constant.
See
`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsThetaSumSiegelSetLeTorusPower.lean:17–64`.
[Lean, read]

**Weighted cone estimate.** Put $A_i=2bn-2b(m-2i-1)$, so the
weighted density has powers $u_i^{A_i-1}$. For $1\le j\le r$,
$\sum_{i<j} A_i=2bj(n-m+j)$, which is negative under $n+r<m$.
Individual powers need not be integrable on independent half-lines.
The proof uses the cutoff coupling. For one variable, the integral
with exponent $A_0-1$ from $c$ is $c^{A_0}/(-A_0)$.
For two or more variables split off $u_0$. For each tail in the
smaller cone the inner integral starts at $c u_1$ and gives
$c^{A_0}u_1^{A_0}/(-A_0)$. For tails outside the smaller cone,
the indicator vanishes. The production proof uses the product
lower-integral bound and absorbs $u_1^{A_0}$ into the next power.
The new list is $(A_0+A_1,A_2,\ldots)$, with its prefix sums inherited
from the original list, so induction proves finiteness. The
general modulus lemma does this for growth exponent $bd$ and guard
$d<2(m-r)$; its consumer takes $d=2n$. The Witt wrapper treats
$r=0$ separately as the empty product with singleton measure.
This proves finiteness of the majorant consumed above. [Lean, read]

See
`src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LintegralSiegelConeInvModulusLtTopWeil.lean:8–154,160–207`,
`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralSiegelTorusConeModulusLtTop.lean:13–23`,
and
`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralSiegelTorusConeModulusLtTopStatement.lean:12–13`.

**Reading boundary.** The proof bodies cited for the assembly,
measure estimate, weighted cone calculation and consumer are read
against the joined Alpöge–Claude archive, SHA-256
`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`.
The primitives used for the parabolic and torus section, commutation
and modulus computation are inputs here [Lean]. See
`src/Development/WeilBound/ThetaLifts/Reductions/SiegelPar.lean:35–85`
and `src/Development/WeilBound/ThetaLifts/Reductions/SiegelParMod.lean:437`.
The rational cover `RedCov.cov_main` is read in §19.3.2. Deeper compact-factor construction,
conjugation, height and rapid-decay proofs are [Open] at this read level.
The quotient estimate and theta growth bound are forwarded through
`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsThetaIntLeSetLIntegralOfCoverStatement.lean:12–13`
and
`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsThetaSumSiegelSetLeTorusPowerStatement.lean:12–13`
[Lean]. The underlying measurable-domain construction and the decay and
lattice-summation estimates remain [Open] at this read level, in
particular `adelicMatrixSchwartzMajorant_inv_mul_le` and
`siegelTorus_tsum_majorant_translatedRationalPoints_le`, supplied in
`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMatrixSchwartzMajorantInvMulLeStatement.lean:12`
and
`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelTorusTsumMajorantTranslatedRationalPointsLStatement.lean:12`.
The full theta convergence dependency cone remains [Open] at this read level.

**Literature note.** Gan, Qiu and Takeda state Weil's convergent range in
§3.1 of their author preprint. For unitary pairs their parameter
$\epsilon_0$ is zero, giving the rank and degree condition used above.
The cone calculation here follows the archive's coordinates and measure.
[Paper] [GanQiuTakeda2014]

### 19.3.2 Rational reduction and the covering of the adelic quotient

**Motivation.** The quotient estimate in §19.3.1 requires every rational
orbit to meet a single Siegel set. To find a meeting point, first move a
short isotropic vector to a fixed rational line and reduce on the complement
of its hyperbolic plane. This produces a compact tail. Absorbing the tail
into the specified Iwasawa group costs a uniform change of cone cutoff.

**Example (rank one).** Over $\mathbb Q(i)/\mathbb Q$ take a hyperbolic
basis $(x,y)$ with Gram matrix $\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$.
Let $a[t]$ have matrix $\operatorname{diag}(t,t^{-1})$ at infinity and
identity finite components. The rational isometry $w$ swaps $x$ and $y$.
For $g=a[1/3]$, the inverse action at infinity gives lengths $3$ and
$1/3$ on the two vectors. Since $wa[t]w^{-1}=a[t^{-1}]$,
$w^{-1}g=a[3]w$. The parameter $3$ satisfies the rank-one cutoff $1$,
and the right factor belongs to the compact group $\{1,w\}$. Here
the rational swap has its diagonal adelic image at every place.
[Expository]

**Example (rank two).** Over the same field take two hyperbolic planes
in the order $(x_0,x_1,y_0,y_1)$, with off-diagonal identity blocks in
the Gram matrix. Let $B=\left(\begin{smallmatrix}1&2\\0&1\end{smallmatrix}\right)$.
Block multiplication shows that
$\delta=\operatorname{diag}(B,(B^{\ast})^{-1})$ preserves the form, where
$B^{\ast}$ is the conjugate transpose. The diagonal flag coefficients
are both $1$. Use $a(s)=a[\exp(s)]$ with two coordinates. For
$s=(\log4,\log2)$ and $v=(-\log2,\log2)$ one has
$g=\delta a(s)a(v)=\delta a(s+v)$. The initial $(4,2)$ satisfies both
cone inequalities with cutoff $2$ at equality. The final $(2,4)$ has
ratio $1/2$ and terminal coordinate $4$. For a tail $a(v)$ whose
parabolic part is itself, the norm-one part is $1$, and the rational
parabolic reduction can take $\delta$ out of the left factor. The
cutoff loss from the shift is $2\exp(-2\log2)=1/2$, with equality
in the first inequality. These two examples calculate individual
factorizations. [Expository]

**Definitions.** Let $E/F$ be a CM extension of number fields with
conjugation $\sigma$ and a nondegenerate Hermitian form $J$ on $E^m$.
Let $G=U(J)(\mathbb A_F)$ and $\Gamma=U(J)(F)$ embedded diagonally.
A Witt frame $(X,Y)$ has $r$ paired columns $(x_i,y_i)$, indexed from
zero. The two spans are totally isotropic, their pairing is the
identity, and their joint orthogonal complement is anisotropic.
The flag of successive initial columns of $X$ has stabilizer $P$.
Write $P^1$ for the subgroup where each diagonal flag coefficient has
adelic absolute value $1$. This is a product over places. The product
formula gives $\Gamma\cap P\subseteq P^1$.

The logarithmic torus $a:\mathbb R^r\to P$ has identity finite components.
At infinity it scales $x_i$ by $\exp(s_i)$ and $y_i$ by $\exp(-s_i)$
and fixes the orthogonal complement. Let $L_c$ consist of $s$ with
$t_i=\exp(s_i)$ satisfying $t_i\ge c t_{i+1}$ for every $0\le i\lt r-1$
and $t_{r-1}\ge c$ when $r>0$. For $r=0$ put $L_c=\mathbb R^0$.
Write $S(\Omega,c,K)=\Omega a(L_c)K$. [Lean, read]
(`src/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsSmoothModerateOfIsAutFunSm.lean:21–49`;
`src/Development/WeilBound/ThetaLifts/Reductions/SiegelOfCore.lean:43–61`)

**Theorem (conditional rational covering).** For every datum above
and every compact subgroup $K\le G$ with $G=PK$, there exist a compact
$\Omega\subseteq P^1$ and a real $c>0$ such that for every $g\in G$ there
are $\gamma\in\Gamma$, $\omega\in\Omega$, $s\in L_c$ and $k\in K$
with $g=\gamma\omega a(s)k$. Thus
$G=\bigcup_{\gamma\in\Gamma}\gamma S(\Omega,c,K)$.
The archive interface also takes `GoodPosition`, which factors every
element of $P\cap K$ into its specified Levi and unipotent pieces
inside $K$. The body of `cov_main` discards that argument. §19.3.1
uses it for the measure inequality. The following proof is conditional
on the arithmetic suppliers identified below. [Lean, read]
(`src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitarySiegelDomainExists.lean:202–265`)

**Lemma (parabolic compact slice).** There is a compact $\Omega\subseteq P^1$
with $P^1=(\Gamma\cap P)\Omega$.

*Proof.* Write $q\in P^1$ as $um$ by the Levi decomposition. The norm-one
Levi slice gives $m=\delta_M c_M$. The rational Levi element $\delta_M$
normalizes the unipotent subgroup, so apply the unipotent slice to
$\delta_M^{-1}u\delta_M=\delta_U c_U$. Then
$q=(\delta_M\delta_U)c_Uc_M$. The production slice is
$(C_U\cap P^1)C_M$, where $C_U$ and $C_M$ are the compact unipotent and
norm-one Levi slices. Closedness of $P^1$ and continuity of multiplication
give compactness. The reverse containment uses the product formula.
The Levi producer obtains $C_M$ from the compact quotient of the closed
Levi in the projection commutant, with a uniform lower bound from a
jointly anisotropic Hermitian family. $\square$ [Lean, read]
(`src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicRationalCompact.lean:22–54`)

**Lemma (reduction with a compact tail).** For each datum and each
torus as above there are compact $C\subseteq G$ and $c_0>0$, independent
of $g$, such that every $g$ is $\gamma q a(s)\kappa$, with
$\gamma\in\Gamma$, $q\in P^1$, $s\in L_{c_0}$ and $\kappa\in C$.
This is `HasRed`. [Lean, read]
(`src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RatVInjective.lean:36–39`)

*Proof.* Induct on $r$, allowing the dimension and Hermitian form to vary.
In rank zero the flag is empty, so $P^1=G$. Take $C=\{1\}$, $c_0=1$,
$\gamma=1$ and $q=g$.

For $r>0$ remove the plane spanned by $x_0,y_0$. Its orthogonal complement
has the remaining frame and group $G'$. The rank-reduction supplier
embeds $G'$ continuously by $\iota:G'\to G$ acting trivially on the
removed plane. It preserves rationality and sends $(P')^1$ into $P^1$.
The embedded torus satisfies $\iota(a'(s'))=a(0,s')$ and
$a(s_0,0)$ commutes with all of $\iota(G')$. For $p\in P$ the supplier
gives $p=q_0a(s_0,0)\iota(g')$, where
$\iota(h')^{-1}q_0\iota(h')\in P^1$ for every $h'\in G'$.
Indeed $g'$ is the induced isometry on $x_0^\perp/Ex_0$. The
normalization removes that isometry and the norm of the first flag
coefficient. The remainder acts on $x_0$ by a norm-one coefficient
and on the complement by the identity modulo the first line. These
two properties survive conjugation by the embedded group.

Choose an auxiliary compact Iwasawa subgroup $K_0$ from the supplier.
The induction hypothesis gives $C',c'$ in $G'$. Fix the compact
parabolic slice $\Omega$, and put $C=\iota(C')K_0$. This set is compact
and is chosen before $g$.

For a rational vector $v$ put $H_g(v)=\operatorname{hv}(g^{-1}v)$,
using the diagonal embedding and the archive's adelic norm in
restriction-of-scalars coordinates. A nonzero rational isotropic
$v$ is near minimal if $H_g(v)\le2H_g(u)$ for every nonzero rational
isotropic $u$. For fixed $g$ the inverse operator bound and the
product formula give a positive lower bound on nonzero rational
vector heights. The isotropic height set contains the height of $x_0$.
Choose a vector with height below twice the positive infimum.
If $\eta\in\Gamma$ sends $u$ to $v$, the identity
$H_{\eta^{-1}g}(u)=H_g(v)$ transports near minimality because rational
isometries permute the nonzero rational isotropic vectors.

For the given $g$ choose a near-minimal $v$, then a rational isometry
$\gamma_1$ sending $x_0$ to $v$. The supplier completes $v$ to a
hyperbolic pair and uses transitivity on pairs. Write
$\gamma_1^{-1}g=pk_0$ and decompose $p$ as above.
Inductively write $g'=\gamma' q' a'(s')\kappa'$. By the conjugation
property and the embedding of $(P')^1$,
$Q=\iota(\gamma')^{-1}q_0\iota(\gamma')\iota(q')\in P^1$.
Use the compact slice to write $Q=\delta\omega$. Moving the first
torus factor past the embedded factors gives
$g=(\gamma_1\iota(\gamma')\delta)\omega a(s_0,s')\iota(\kappa')k_0$.
The left product is rational. If $\delta x_0=d_0x_0$, then
$e=d_0^{-1}\in E^\times$ and the left product sends $ex_0$ to $v$.
Consequently $ex_0$ is near minimal for the reduced element
$\omega a(s_0,s')\iota(\kappa')k_0$.

The two uniform height suppliers, applied to $\Omega$ and $C$, give
$M_1,M_2>0$ with $\exp(-s_0)\le M_1$ and, if $r\ge2$,
$\exp(s_1)\le M_2\exp(s_0)$ for this reduced element, where $s_1$
is the first coordinate of $s'$ when it exists. Take
$c_0=\min(c',M_1^{-1},M_2^{-1})$. In rank one the first bound
gives the terminal inequality. In higher rank the second bound gives
the first adjacent inequality and all other inequalities follow from
the smaller cone. $\square$ [Lean, read]
(`src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitarySiegelDomainExists.lean:26–175`)

**Proof of the covering theorem.** Use the compact-tail lemma, then
factor $\kappa=pk$ using the specified $K$. Every allowed $p$ lies in
the fixed compact set $D=(CK)\cap P$, since $p=\kappa k^{-1}$ and $P$
is closed. The continuous additive coordinate map
$\tau:P\to\mathbb R^r$ has $\tau(a(s))=s$ and $\ker\tau=P^1$.
For $u=\tau(p)$ put $p_1=p a(u)^{-1}\in P^1$. Compactness gives
$B_0\ge0$ with $|\tau(p)_i|\le B_0$ uniformly on $D$ in every coordinate.
This works for any choices in the Iwasawa factorization.
Since $P^1$ is a kernel,
$q a(s)p_1a(s)^{-1}\in P^1$. Reduce it as $\delta\omega$ using the
compact slice. Reordering gives $g=(\gamma\delta)\omega a(s+u)k$.

The new adjacent ratios are
$\exp(s_i-s_{i+1})\exp(u_i-u_{i+1})\ge c_0\exp(-2B_0)$.
The new terminal coordinate is at least $c_0\exp(-B_0)$, hence at
least $c_0\exp(-2B_0)$. Thus the final cutoff is
$c=c_0\exp(-2B_0)>0$. Both requirements are vacuous for the empty frame.
The reverse inclusion of the covering equality follows because all
factors lie in $G$. $\square$ [Lean, read]
(`src/Development/WeilBound/ThetaLifts/Reductions/SiegelPar.lean:55–73`;
`src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitarySiegelDomainExists.lean:181–265`)

**Representatives and cardinality.** On the left quotient the assertion
is that $\pi(S)$ is the entire left quotient, where $\pi$ is the orbit map.
Set-theoretic choice gives one point of $S$ per coset. A measurable
choice belongs to the separate quotient measure argument.
The rational translates in $G$ form a countably indexed union
because $E^{m^2}$ is countable. The cover allows overlaps.
A finite subdivision $\Omega=\bigcup_{j=1}^h\Omega_j$ gives a
finite union of pieces $\Omega_j a(L_c)K$ before lifting by
$\Gamma$. For example, if one fixes an open subgroup of the
finite adelic group, the finite projection of $\Omega$ meets finitely
many of its open cosets by compactness. This finiteness counts pieces
of the compact parameter, while the cover in the ambient group is
indexed by rational points. [Expository]

**Return to the theta integral.** `SiegelRed.siegelCore` assembles $K$
from archimedean and finite-place suppliers. Via
`GlobalTheory.T.unitary_siegel_domain_exists` it takes $\Omega,c$
and the covering field from `cov_main`. It fills compact conjugation,
height control and rapid decay with separate suppliers.
`siegelCore_holds` forwards the bundle. `siegel_of_core` preserves
the cover and adds closedness and Haar control as in §19.3.1.
`UpperTheory.Lit.siegelSetUnitary_of_core` passes that bundle to
`weilThetaConvergence_of_siegelSet`. The consumer uses the closed
covering set in the quotient integral inequality, then applies the
compact conjugation bound, a pointwise theta majorant and the weighted
cone estimate. [Lean, read]
(`src/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SiegelSetUnitary.lean:17–30`;
`src/Development/WeilBound/CoreStatements/AbelianHeightsDuality/PublishedTheoremStatements/SiegelSetUnitaryHolds.lean:7–8`;
`src/Development/WeilBound/ThetaLifts/Reductions/SiegelOfCore.lean:232–236`;
`src/Development/AutomorphicArithmetic/ThetaCorrespondence/WeilRepresentation/WeilTheta.lean:7–10`;
`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilThetaConvergenceOfSiegelSet.lean:23–54`)

**Arithmetic suppliers.** The pin is the joined Alpöge–Claude archive,
SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`.
The two height estimates use different competitors.

- `RedCov.First.exp_neg_le` first finds a uniformly bounded isotropic
  competitor, either from a short vector or by moving $x_0$ back from
  a compact representative in the thick part. Near minimality supplies
  the upper bound and the first-line height estimate supplies the
  lower bound proportional to $\exp(-[F:\mathbb Q]s_0)$.
  The underlying supplies include `small_height_vector_isotropic`,
  `unitary_points_height_bound_finite` with `unitary_points_height_bound_compact`,
  and `torus_siegel_height_lower_bound`. [Lean, read]
  (`src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionTheoryHeightBound.lean:75–128`)
- `RedCov.Simple.simple_bound` compares with a vector $q x_1-bx_0$
  with $1\le q\le N$ and $b\in E$ supplied by
  `adelic_tensor_rational_approximation`. The approximation makes
  the first coefficient after $\omega^{-1}$ small, and bounds the
  integer multiplier in the second. With $A=\exp(-s_0)$,
  $D_1=\exp(-s_1)$ and $d=[F:\mathbb Q]$, the compact height and
  norm comparisons give $A^d\le L\max(\varepsilon A,ND_1)^d$ with
  $L\varepsilon^d\lt 1$. The maximum must be $ND_1$, giving the
  adjacent inequality. [Lean, read]
  (`src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionTheoryLowerBound.lean:199–346`)

The source map gives the read boundaries for local compact
construction, Witt extension, adelic approximation, height compactness
and the anisotropic commutant and unipotent compactness. These deeper
supplies are [Lean] with their independent readings [Open].
The modulus computation is a separate supply `PMod.map_mul_torus_of`
at `src/Development/WeilBound/ThetaLifts/Reductions/SiegelParMod.lean:437`.
The lattice majorant separately uses
`adelicMatrixSchwartzMajorant_inv_mul_le` and
`siegelTorus_tsum_majorant_translatedRationalPoints_le`, via
`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMatrixSchwartzMajorantInvMulLeStatement.lean:12`
and
`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelTorusTsumMajorantTranslatedRationalPointsLStatement.lean:12`.
Section 19.3.3 reads their direct proofs. The deeper measurable-domain construction
remains [Open].

**Literature note.** Borel's *Some finiteness properties of adele groups
over number fields*, §4.1 and Theorem 4.5 (pp. 113–114), constructs a
fundamental set using a finite union for reductive groups over
$\mathbb Q$ in a matrix-group presentation. Rational translates then
cover the ambient group. His definition uses right translations and
also requires finiteness of the set of rational translations that
meet the original set. The comparison distinguishes the two index
sets and clarifies the extra assertion in *fundamental set*. The
conditional proof here follows the archive's rational height and
parabolic suppliers. [Borel1963]

### 19.3.3 The lattice majorant for the inverse torus

**Motivation.** A theta summand decays rapidly at infinity, but as a torus coordinate grows, more rational points enter the region where the summand is large. The estimate needed in §19.3.1 counts those points with a constant uniform in the compact factors of the Siegel set. Each expanding width contributes its own power. The rational-cover step in §19.3.2 supplies the region on which we use the estimate.

**Example 1 (rank one, Poisson summation).** On a real line of width $u>0$, let $g(x)=e^{-\pi x^2}$. For any $\alpha\in\mathbb R$,
$$
\sum_{k\in\mathbb Z}g((k+\alpha)/u)
=u\sum_{\ell\in\mathbb Z}e^{-\pi u^2\ell^2}e^{2\pi i\ell\alpha}.
$$
Indeed the left side is a continuous periodic function of $\alpha$, by uniform convergence on a period. Its $\ell$-th Fourier coefficient is the integral of $g(x/u)e^{-2\pi i\ell x}$ over the real line, found by unfolding the period. The Gaussian transform is $g$ with this Fourier convention, and the resulting coefficients are absolutely summable, which proves the identity by uniqueness of Fourier coefficients. For $u\ge1$, the difference from $u$ has absolute value at most $2u e^{-\pi u^2}/(1-e^{-\pi u^2})$, by $\ell^2\ge\ell$ for positive integers. For $0<u\le1$, reduce $\alpha$ to $[-1/2,1/2]$. The $k=0$ term is at most one, and the other terms sum to at most $2\sum_{k\ge1}e^{-\pi(k-1/2)^2}$. Thus the uniform bound is a constant times $\max(1,u)$.

In one hyperbolic pair over $\mathbb Q(i)$, with one column, use the Gaussian on the four real coordinates of $\mathbb Z[i]^2$. The two real coordinates on the first line have width $u$ and the two on the second have width $u^{-1}$. The four one-dimensional bounds give growth $O(u^2)$ for $u\ge1$. At zero shift the contracted pair contributes at least one and the expanded pair has sum asymptotic to $u^2$, by the same identity. This exhibits the exponent two in the lattice estimate. [NIST DLMF, §1.8(iv), formula (1.8.14)](https://dlmf.nist.gov/1.8.E14)

**Example 2 (rank two, unequal widths).** Take two hyperbolic pairs over $\mathbb Q(i)$, one column, $t_1=8$ and $t_2=2$. In Witt coordinates on $\mathbb Z[i]^4$, take the inverse-torus box given by the half-open interval $[-1/2,1/2)$ in each scaled real coordinate. Give each of the four expanded real coordinates shift $1/3$, and leave the contracted coordinates unshifted. For the two real coordinates of the first expanded line, the admissible integers satisfy $-4\le k+1/3<4$, so each has eight choices. The second expanded line gives $-1\le k+1/3<1$, hence two choices per real coordinate. The contracted widths are $1/8$ and $1/2$, each giving only zero. The count is $8^2\cdot2^2=256$. A nonnegative smooth compactly supported function equal to one on the closure of the box gives a sum at least this large. For any positive integer widths in place of $8,2$, a half-open interval of integer length contains exactly that many points of every translate of $\mathbb Z$. Taking one width fixed and the other large already distinguishes the separate powers from a bound obtained by using the largest width in both pairs.

**Definition (width and seminorm).** [Expository] Let $\Lambda_j$ be a full lattice in a real normed space $W_j$ of dimension $d_j$, for $1\le j\le q$. Write $D_0=\sum_j d_j$. For widths $s_j>0$ set $R_s(z)=\sum_j\|z_j\|_j/s_j$. For a function on a normed space of real points, write $p_N(f)=\sup_z (1+\|z\|)^N|f(z)|$. This is the order-zero weighted Schwartz seminorm. The adelic version with finite support in a fixed compact set takes the supremum over the permitted finite components as well. A finite sum of Schwartz–Bruhat tensors has this bound for every $N$: the archimedean factors have finite Schwartz seminorms, and each locally constant finite factor is bounded on its compact support. Below we take the archive's Schwartz–Bruhat identification and its majorant as named inputs.

**Lemma (uniform translated lattice estimate).** For $N>D_0$ there is $A_N<\infty$, depending only on the lattices, norms and $N$, such that for every $s$ and every shift vector $\alpha$,
$$
\sum_{z\in\prod_j(\Lambda_j+\alpha_j)}(1+R_s(z))^{-N}
\le A_N\prod_j\max(1,s_j)^{d_j}.
$$
The same estimate applies to the image of any subset under an injective map into the displayed coset, if the weight at a point is bounded by a constant times the weight at its image.

**Proof.** In a fixed lattice basis, a norm ball of radius $v$ lies inside a coordinate cube of radius $B_jv$, with $B_j$ independent of its centre. Each coordinate interval of length $2B_jv$ contains at most $1+2B_jv$ points of a translate of $\mathbb Z$. Thus the number with $R_s(z)\le H$, for $H\ge1$, is at most a fixed constant times $H^{D_0}\prod_j\max(1,s_j)^{d_j}$. On $2^h\le1+R_s(z)<2^{h+1}$, with $h\ge0$, the weight is at most $2^{-hN}$. Apply the counting bound with $H=2^{h+1}$ and sum the geometric series. The zero-dimensional space has one point and needs no decay. For $D_0>0$ the threshold is sharp for the full product with fixed positive widths and the polynomial weight: in lattice coordinates take disjoint dyadic shells in the sup norm. Each has at least a constant times $2^{hD_0}$ points for large $h$, and norm equivalence bounds $1+R_s$ there by a constant times $2^h$. The shell contributions stay bounded below at $N=D_0$ and grow for $N<D_0$. The threshold concerns polynomial domination. A Schwartz function can use higher seminorms. $\square$

**Proposition (conditional adelic torus majorant).** Let $E/F$ be the CM extension in §19.3.1, $b=[F:\mathbb Q]$, $m=\dim_E V$, and let $n$ be the number of columns. Fix a rational Witt frame $(X,Y)$ of size $r$, a cone constant $c>0$, and a compact set $K$ of adelic $m$-by-$n$ matrices. Use the following arithmetic and archimedean inputs.

1. Rational matrices whose finite components lie in the projection of $K$ lie in $L^{-1}\mathcal O_E^{m\times n}$ for some positive integer $L$. In the chosen family of complex realizations, the diagonal realization of $\mathcal O_E$ is a full lattice in the product of the $b$ complex places. We use the archimedean entry-sum norm in these realizations.
2. For an admissible torus element $a(t)$ its finite component is the identity, and its archimedean action multiplies $X_i$ by $t_i$, $Y_i$ by $t_i^{-1}$, and fixes the orthogonal complement.

Write $M_{K,N}(x)$ for the indicator that the finite component of $x$ belongs to the finite projection of $K$, multiplied by $(1+\|x_\infty\|)^{-N}$. Then one may take an integer $N>2bn(2r+m)$ and a constant $C\ge0$, independent of $t$ and the admissible $a(t)$, such that
$$
\sum_{\xi\in E^{m\times n}} M_{K,N}(a(t)^{-1}\xi)
\le C\prod_{i=1}^r t_i^{2bn}.
$$
The same conclusion holds for a compact family of right factors $y$ and the sum of $|\Phi((a(t)y)^{-1}\xi)|$ provided that $|\Phi|\le p_N M_{K_0,N}$ for each $N$ with a common compact $K_0$, and that a compact enlarged support $K$ and a finite $B\ge1$ satisfy, uniformly in $y$,
$$
M_{K_0,N}(y^{-1}x)\le B^N M_{K,N}(x).
$$
Here $p_N$ is the corresponding weighted seminorm or any larger finite bound.

**Proof.** Write $J$ for the Hermitian Gram matrix, $X'=X^*J$, $Y'=Y^*J$, where the star denotes conjugate transpose, and put $P=I-XY'-YX'$. The frame identities are $X'X=Y'Y=0$ and $X'Y=Y'X=I_r$. The map $T$ stacks $Y'$, $X'$, and $P$. It has left inverse $S=(X,Y,I)$ since $ST=I$. In particular it preserves distinctness of rational matrices. For each $\xi$ on the support, $T\xi$ has entries in $(ML)^{-1}\mathcal O_E$ for a fixed positive integer $M$ clearing the denominators of $T$. This embeds the rational summation into a product of $n(2r+m)$ copies of a fixed real lattice of dimension $2b$. The image can lie in a proper subspace of that product.

Set the row widths to $t_i,t_i^{-1},1$ in the three blocks. Applying $T$ to $a(t)^{-1}\xi$ divides each entry of $T\xi$ by the width of its row. Indeed $Y'$ extracts the $X$ coordinates, $X'$ extracts the $Y$ coordinates, and $P$ projects onto the fixed complement. In all the complex realizations the entry-sum norm of this stacked matrix is at most $B_0\|a(t)^{-1}\xi\|$ for a fixed $B_0\ge1$ from the operator norm of $T$. Consequently
$$
(1+\|a(t)^{-1}\xi\|)^{-N}\le B_0^N(1+R_s(T\xi))^{-N}.
$$
The lemma bounds the sum by a constant times $\prod_i(\max(1,t_i)\max(1,t_i^{-1}))^{2bn}$. Each $t_i\ge\delta=(\min(1,c))^r>0$ by the adjacent inequalities and the lower bound on the final coordinate. Therefore $\max(1,t_i)\le\delta^{-1}t_i$ and $\max(1,t_i^{-1})\le\delta^{-1}$. For $r=0$ the product is one. The bound follows. An independent rational basis of the complement reduces the proof's sufficient decay threshold to $N>2bmn$, by replacing the redundant $m$ rows of $P$ with $m-2r$ coordinates on its image. At fixed torus parameters the full rank-$2bmn$ lattice has the corresponding critical polynomial divergence when all of it is allowed by the support. For an arbitrary support, the assertion above is a sufficient bound.

For the compact factors use $(a(t)y)^{-1}=y^{-1}a(t)^{-1}$ and apply the two pointwise estimates before summing. For such a family the finite support enlargement amounts to taking the compact union of the images of the original finite support under $y_f$. In the archimedean part $\|x_\infty\|\le B\|(y^{-1}x)_\infty\|$ follows from bounded operator norms of $y_\infty$ on the compact parameter set. The resulting constant is at most $p_N B^N C$. For a uniformly bounded family of seminorms with common enlarged support the same choice works for the family. $\square$

**Remark (translations and denominators).** The lattice lemma is uniform over arbitrary translates of a fixed lattice. If the summation in the proposition is over a translate of the fixed denominator lattice, the same injection lands in a translate of the enlarged product lattice, with shift $T\alpha$. If a rational translate of the full rational vector space is used in both the evaluation and the support condition, reindex by the translated variable. A finite union of cosets contributes at most the sum of their bounds. Constants depend on the base lattice or a common denominator and stay uniform in the shifts. Replacing the lattice by increasingly fine denominator lattices would change this information: even in $[-1,1]$, the count in $L^{-1}\mathbb Z$ is $2L+1$. In the archive, `InBox K` means equality of finite components with some point of $K$. The declaration `siegelTorus_tsum_majorant_translatedRationalPoints_le` sums over all rational matrices with this finite-support cut and torus inverse; it has no independent additive shift parameter. The compact group factor in its consumer acts by multiplication.

**Remark (absolute summation and integration).** Each admissible $t,y$ gives an absolutely summable series. For measurable summands on a parameter space, Tonelli's theorem for counting measure interchanges the sum of absolute values with the integral, with infinite values allowed. If the majorant is integrable there, the sum of the integrals of the absolute values is finite and Fubini permits termwise integration of the complex series. Continuity of the test function and measurability of the parameter maps give measurable summands. When passing to the adelic quotient one uses the rational invariance and representative measure control of §§19.3.1–19.3.2; rational left multiplication reindexes the sum on the group. The individual summands are functions on the group or on a chosen measurable representative domain. To integrate the series term by term over the quotient, first pull it back to that domain and use its representative measure. For the existing weighted cone estimate the hypothesis is $r=0$ or $n+r<m$. At $r>0$ and $n+r=m$ the last ratio variable in §19.3.1 has density proportional to $dv/v$ in the model majorant. Outside that dimensional range ($n+r>m$) the same model grows by a positive power in that variable. Failure of an integrable upper bound of this form leaves the actual integral undecided by this argument. Without the lower bounds on the widths, even a nonnegative Gaussian with the zero term present rules out a uniform bound by $\prod_i t_i^{2bn}$ as one coordinate tends to zero when $n>0$.

**Remark (production and consumption in Lean).** [Lean, read] In the pinned archive (joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`), the named theorem is a forwarding declaration in `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelTorusTsumMajorantTranslatedRationalPointsLStatement.lean:12–13`. Its producer `GlobalTheory.SiegelSet.tsum_maj_invPt_torus_le`, in the same directory in `SiegelTorusTsumMajorantTranslatedRationalPointsL.lean:13–41`, first obtains $L$ and the stacked bound. At a torus point it uses the finite identity to invoke the denominator bound in the supported branch of `maj`. Entrywise compatibility from `IsInfFam` and multiplicativity of the complex realizations identify the archimedean norm with that in the stacked estimate. The unsupported branch is zero. The Lean inequality uses the nonnegative extended-real sum throughout.

The stacking and enlargement steps are `TorusInverseLatticeCountStackedEigenprojections.lean:14–46` and `LatticeCountSumBoundOfRationalDiagonalising.lean:16–70` in that directory. The latter injects by $T\xi$, clears its denominators, compares the weighted size and enlarges to the entire product indexed by rows and columns. The formal bound there chooses a sufficient natural exponent through `weighted_integral_tuple_lattice_count_bound`; the dyadic argument above gives an explicit sufficient threshold. §19.3.7 reads that proof: the exponent it returns is $N=4bn(2r+m)$, twice this threshold. The rank identity used to express the weight in terms of $F$ is $[E:\mathbb Q]=2[F:\mathbb Q]$.

The direct consumer `AbsThetaSumSiegelSetLeTorusPower.lean:17–64` first obtains the finite support and all-orders decay, enlarges the support for the compact inverse action, then chooses $N$ from the lattice theorem. Only then does it take the two constants at that order. `WeilThetaConvergenceOfSiegelSet.lean:23–54` takes the compact right factors from the compact conjugation set times the compact group supplied along the SiegelCore route, using $pak=a(a^{-1}pa k)$. It feeds the product bound to the independent weighted integration and quotient estimates. Gan–Qiu–Takeda give the classical convergent range in §3.1, with $d(n)=n$ for the quadratic extension in §2.2. [Gan–Qiu–Takeda, v3](https://arxiv.org/pdf/1207.4709v3)

**Reading boundary.** §19.3.4 supplies the denominator, full-lattice and compact-factor lemmas. The archive’s weighted product counting implementation is read in §19.3.7. §19.3.5 supplies the Schwartz–Bruhat majorant.

### 19.3.4 From finite support to a fixed Minkowski lattice

**Motivation.** A bound at infinity alone leaves infinitely many points of the rational vector space in every neighbourhood of zero. The finite support of an adelic test function remedies this by giving one integer denominator. At infinity the integral points then occupy a discrete grid with one real dimension for each real place and two for each complex place. The order matters in §19.3.3: enlarge the support to handle the compact right factors, fix a denominator for that enlargement, and use the resulting grid for every torus parameter.

**Example 1 (two finite primes over $\mathbb Q$).** At all primes other than $2,3$ impose integrality. For the box $2^{-2}\mathbb Z_2\times 3^{-1}\mathbb Z_3$ at $2,3$, a reduced fraction $a/b$ has $v_2(b)\le2$, $v_3(b)\le1$, and no other prime dividing $b$. The diagonal points form $\frac1{12}\mathbb Z$. The point $1/12$ shows that any positive common denominator is divisible by $12$. In the real interval $[-1/2,1/2]$ the numerators range from $-6$ to $6$, giving thirteen points.

For a second box use the same outside conditions and take $1/4+\mathbb Z_2$ and $1/3+\mathbb Z_3$ at the two primes. These boxes lie inside the first one, so again write $x=k/12$. The two translated conditions are $k\equiv 3\pmod 4$ and $k\equiv 4\pmod 3$. Their joint solution is $k\equiv 7\pmod{12}$, giving $7/12+\mathbb Z$. In $[-1/2,1/2]$ its only point is $-5/12$. The common denominator remains $12$, as $7/12$ is reduced. Both boxes are compact in the restricted product topology.

**Example 2 (a Gaussian fractional ideal).** In $E=\mathbb Q(i)$ take $I=(1+i)^{-1}\mathbb Z[i]$. Impose valuation at least $-1$ at the prime $(1+i)$ and at least zero at every other finite prime. Factorization in $\mathbb Z[i]$ gives exactly the diagonal points of $I$. The integer $2=(1+i)(1-i)$ clears $I$, whereas $1$ fails at $(1+i)^{-1}$. Under $i\mapsto i$ its basis vectors are $(1/2,-1/2)$ and $(1/2,1/2)$ in real and imaginary coordinates. The determinant is $1/2$, so the fundamental parallelogram has area $1/2$. The coordinates of the point indexed by $(a,b)\in\mathbb Z^2$ are $((a+b)/2,(b-a)/2)$. In the square $[-1/2,1/2]^2$ the doubled coordinates are both in $\{-1,0,1\}$ and must have the same parity. This gives the origin and four corners. The larger lattice $\frac12\mathbb Z[i]$ has nine points in that square. This is the kind of enlargement used after stacking the matrix coordinates.

**Definitions.** Write $\mathbb A_{E,f}=\prod_{v<\infty}' E_v$ for the restricted product relative to the local integer rings $\mathcal O_v$. Thus each element is integral at almost all finite places, and $\widehat{\mathcal O}_E=\prod_{v<\infty}\mathcal O_v$ is a compact open subring. Put $E_\infty=\mathbb R^{r_1}\times\mathbb C^{r_2}$, taking all real embeddings and one member of each complex conjugate pair. Denote the resulting diagonal map by $\iota$. A full lattice is the integer span of a real basis. Use the sum of the real absolute values and complex moduli as the norm, summed over entries for matrices. For $E$ CM, $r_2=[F:\mathbb Q]$ for its maximal totally real subfield $F$. The tensor-product model in the archive uses finite and infinite components over $F$ with coefficients extended to $E$. The usual adelic base change identifies this with the place model. [Sutherland, Lecture 25, Definition 25.7 and Proposition 25.10](https://math.mit.edu/classes/18.785/2021fa/LectureNotes25.pdf)

**Lemma (common denominator and full lattice).** For every compact $K_f\subset\mathbb A_{E,f}^{m\times n}$ there is a positive integer $L$ such that every $\xi\in E^{m\times n}$ with $\xi_f\in K_f$ belongs to $L^{-1}\mathcal O_E^{m\times n}$. The image of $L^{-1}\mathcal O_E$ in $E_\infty$ is a full lattice of real dimension $[E:\mathbb Q]$. The same full-lattice assertion holds for every nonzero fractional ideal.

**Proof.** The factorials $h!$ converge to zero in the finite adeles: at each fixed finite place over $p$, the valuation grows without bound, and every factorial is integral at all places. A basic neighbourhood imposes extra conditions at only finitely many places. For each $z\in K_f$, continuity of multiplication gives neighbourhoods $U_z$ of zero in the scalar ring and $V_z$ of $z$ in the matrix space such that $U_zV_z\subset\widehat{\mathcal O}_E^{m\times n}$. Take a finite subcover by the $V_z$ and intersect the corresponding $U_z$. Take $L=h!$ in the intersection. For an empty set one can take $L=1$. This proves that $L K_f$ is integral everywhere at the finite end. A nonzero field element integral at all finite places has only nonnegative prime-ideal exponents in its principal fractional ideal, and its principal fractional ideal therefore lies in $\mathcal O_E$. Apply this to the entries of $L\xi$, including zero directly. In the formal proof of the matrix statement one first forms the finite union of the compact entry projections and invokes the scalar result once on that union.

For the infinite end let $d=[E:\mathbb Q]$, and take a $\mathbb Z$-basis of $\mathcal O_E$. It is a $\mathbb Q$-basis of $E$. In the power basis of a primitive element, the square matrix of all $d$ complex-valued embeddings is a Vandermonde matrix on its distinct conjugates. Its determinant is nonzero and stays nonzero after the invertible rational change of basis to the integral basis. A real linear relation between the vectors in $E_\infty$ would also hold at the omitted conjugates, by complex conjugation of the relation. The square matrix then forces all coefficients to vanish. These $d$ vectors are a real basis of the $d$-dimensional space. The basis matrix takes $\mathbb Z^d$ homeomorphically to a discrete subgroup with compact fundamental parallelepiped. Scaling by $L^{-1}$ preserves these properties. For a fractional ideal $I$, choose $a\in I$ nonzero and $D>0$ integral with $DI\subset\mathcal O_E$. Then $a\mathcal O_E\subset I\subset D^{-1}\mathcal O_E$, so $I$ is a free abelian group of rank $d$ spanning $E$ over $\mathbb Q$. The same basis proof applies. $\square$ [Milne, Proposition 4.26, pp. 79–80](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Lemma (matrix action and scaled norm).** Fix $T\in E^{q\times m}$. There is an integer $M>0$ such that for every $L>0$ integral and every $\xi\in L^{-1}\mathcal O_E^{m\times n}$, one has $T\xi\in(ML)^{-1}\mathcal O_E^{q\times n}$. If $S\in E^{m\times q}$ satisfies $ST=I$, the map $\xi\mapsto T\xi$ is injective. For positive row widths $s_k$ and matrices $B_\sigma$ at infinity such that $T_\sigma B_\sigma=\operatorname{diag}(s_k^{-1})T_\sigma$ at every chosen place, one has
$$
 R_s(\iota(T\xi))=\sum_{k,j,\sigma}\frac{|\sigma((T\xi)_{kj})|}{s_k}
 \le C_T\sum_{\sigma,i,j}|(B_\sigma\xi_\sigma)_{ij}|.
$$
Here $T_\sigma$ and $\xi_\sigma$ are entrywise realizations and $C_T\ge1$ can be chosen before $s,B,\xi$.

**Proof.** Express the entries of $T$ in an integral basis and clear their rational coefficients with one $M$. Each entry of $(ML)T\xi=(MT)(L\xi)$ is a sum of products of algebraic integers. The formal proof takes a common nonzero integer multiplier and squares its absolute value to obtain a positive natural multiplier. Apply $S$ to recover $\xi$. For the estimate the matrix identity gives $s_k^{-1}\sigma((T\xi)_{kj})=(T_\sigma B_\sigma\xi_\sigma)_{kj}$. The triangle inequality and the bound on each column sum $\sum_k|(T_\sigma)_{ki}|$ by $1+\sum_{\sigma,k,i}|(T_\sigma)_{ki}|$ give the result. The formal proof uses the coarser constant $1+q\sum_{\sigma,k,i}|(T_\sigma)_{ki}|$. $\square$

**Theorem (arithmetic and compact-factor supply for §19.3.3).** Let $E/F$ be CM and fix a Hermitian $E$-space of dimension $m$ with rational Witt frame $X,Y$ of size $r$. Fix $n$ and $c>0$. Let $t$ range over positive coordinates with $t_i\ge c t_{i+1}$ and $t_r\ge c$ when $r>0$. Assume an adelic torus action $a(t)$ whose finite component is the identity and which, at each complex place, acts by $t_i$ on $X_i$, by $t_i^{-1}$ on $Y_i$, and by the identity on the orthogonal complement. Fix a compact finite support $K_0$ and a compact subset $Q$ of the adelic matrix group acting continuously on the left. Let $\Phi$ be a function on the adelic matrix space such that for every nonnegative integer $N$,
$$
 |\Phi(x)|\le p_N\mathbf 1_{K_0}(x_f)(1+\|x_\infty\|)^{-N},\qquad p_N<\infty.
$$
Then there is a constant $C<\infty$ such that for every admissible $t$ and $y\in Q$,
$$
 \sum_{\xi\in E^{m\times n}}|\Phi((a(t)y)^{-1}\xi)|
 \le C\prod_{i=1}^r t_i^{[E:\mathbb Q]n}.
$$
With measurable summands on a parameter measure space and an integrable right side, the series may be integrated termwise there. The quotient application uses the representative-domain and measure hypotheses in §§19.3.1–19.3.3.

**Proof.** The set $K_f=\{y_f z_f:y\in Q,\ z_f\in K_0\}$ is the continuous image of a compact product. Choose $L$ for this $K_f$. When a summand is nonzero, $y_f^{-1}\xi_f\in K_0$ by the finite identity of $a(t)$, hence $\xi_f\in K_f$. This gives one $L$ simultaneously for all $t,y,\xi$ and all decay orders. For $x=a(t)^{-1}\xi$, compactness bounds the archimedean matrix operator norms of $y$ by some $H\ge1$. Thus $\|x_\infty\|\le H\|(y^{-1}x)_\infty\|$. The inverse action has left inverse $y$, with this uniform bound.

Let $J$ be the Gram matrix and write $X'=X^*J$, $Y'=Y^*J$, where the star denotes conjugate transpose. Set $P=I-XY'-YX'$, stack $T=(Y',X',P)$ vertically, and take $S=(X,Y,I)$ horizontally. Then $ST=I$. The Witt identities show that $Y'$ extracts the $X$ coordinates, $X'$ the $Y$ coordinates, and $P$ the complement. Consequently $B_\sigma=a(t)_\sigma^{-1}$ satisfies the scaled matrix identity with row widths $t_i,t_i^{-1},1$, respectively. The left inverse of the rational stack is fixed. The compact factor is controlled by the separate identity $x=y(y^{-1}x)$, so the rational injection stays $T$.

By the lemmas the supported points inject by $\iota(T\xi)$ into the fixed product of $qn$ copies of $\iota((ML)^{-1}\mathcal O_E)$, with $q=2r+m$. Their summands are bounded by $p_N(HC_T)^N(1+R_s)^{-N}$. Choose an integer $N>qn[E:\mathbb Q]$. Apply the product lattice estimate of §19.3.3 with this order and enlarge the sum to the whole product by nonnegativity. The bound is a constant times $\prod_i(\max(1,t_i)\max(1,t_i^{-1}))^{[E:\mathbb Q]n}$. The cone gives $t_i\ge\delta=(\min(1,c))^r$ by iteration, so the product is at most $\delta^{-2r[E:\mathbb Q]n}\prod_i t_i^{[E:\mathbb Q]n}$. At $r=0$ the product is empty and equals one. For measurable summands, Tonelli first gives finiteness of the sum of absolute integrals by the integrable bound. Fubini then applies to the scalar series. $\square$

**Failure of uniformity.** With the noncompact set of finite diagonal images of $2^{-j}$, $j\ge0$, every proposed positive $L$ fails for $j>v_2(L)$. The points even lie in a bounded real interval, where infinitely many carry weight at least $2^{-N}$ for any fixed order $N$. Conversely compact finite support cannot compensate for a missing archimedean place. In the CM field $\mathbb Q(\sqrt 2,i)$ keep only the place with $\sqrt2\mapsto+\sqrt2$ and $i\mapsto i$. The distinct algebraic integers $(\sqrt2-1)^j$ all pass the integral finite box and tend to zero at the retained place, while the modulus in the other complex place is $(\sqrt2+1)^j$. The partial projection has accumulation at zero, and its polynomial-weight sum at unit widths diverges. Keeping one member of each conjugate pair retains both real coordinates of that place.

**Reading the production proof.** [Lean, read] Archive A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The scalar proof uses the pullback of the open subgroup `intAE` under the continuous finite projection, and the scalar sequence with infinite component zero and finite component $h!$. Using the finite-component equality, it transfers subgroup membership to the diagonal point $h!\xi$ and reads off integrality. The theorem `exists_denominator_bound_matrix_mul` supplies $M$ before $L$, and `exists_scaledEmbeddingNorm_bound_hostField` supplies $C_T$ before the widths and matrices. The latter is a triangle-inequality estimate even for a finite list of maps. Full place coverage is needed when using that estimate for lattice counting. The formal proof enlarges the supported sum in nonnegative extended reals. The compact multiplication proof uses the compact image of the full box and the bound $\max(1,n\sup_{y\in Q}\operatorname{realSize}(y))$ for a nonempty family, then raises the bound to order $N$. Our finite projection of the image gives the same support condition.

| Role | Archive-relative source and proof lines |
|---|---|
| Scalar denominator and its public forwarding declaration | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalFinPartInCompactBoundedDenominator.lean:19–45`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalFinPartInCompactBoundedDenominatorStatement.lean:12–13` |
| Factorial transfer and compactness argument | `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/StdCharAnnihilatorOpenSubgroupFinPartCompact.lean:63–68,90–113`, `src/Development/AbelianVarietyTheory/Definitions/HeightFunctions/IntegralOfMemIntAE.lean:102–109` |
| Matrix denominator and scaled norm with forwarding declarations | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDenominatorBoundMatrixMul.lean:11–40`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsScaledEmbeddingNormBoundHostField.lean:11–77`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDenominatorBoundMatrixMulStatement.lean:12–13`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsScaledEmbeddingNormBoundHostFieldStatement.lean:12–13` |
| Compact image and operator bound | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactBoxOfUnitaryTranslateCompact.lean:12–25`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMatrixRealSizeLeConstMulOfCompactTranslate.lean:16–52`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMatrixSchwartzMajorantInvMulLe.lean:13–35` |
| Consumers giving the fixed entry denominator, injection, support cut and right-factor estimate | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundedDenominatorRationalMatricesInBox.lean:13–24`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCountSumBoundOfRationalDiagonalising.lean:16–70`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelTorusTsumMajorantTranslatedRationalPointsL.lean:13–41`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsThetaSumSiegelSetLeTorusPower.lean:17–64` |

**Reading boundary.** [Lean] The formal inputs behind these proof bodies include `GlobalTheory.AdSplit.exists_adele_equiv`, `GlobalTheory.SchwartzBruhatTensor.isOpen_intAE`, `GlobalTheory.AdelicFactorial.tendsto_factorial_finiteAdele`, `GlobalTheory.AdLat.tmul_mem_adelicCompletion_of_integral`, `GlobalTheory.AdLat.one_tmul_mem_adelicCompletion_fractionalIdeal_iff`, and Mathlib's `exists_integral_multiples`. The formal compact norm uses `continuous_realSize`, `continuous_mt'`, `compAt_mul`, and `norm_compAt_le_realSize`. The proof here supplies full-lattice and norm facts in the standard place model. The archive's integral-coordinate counting implementation `weighted_integral_tuple_lattice_count_bound` is read in §19.3.7. Its identification of the chosen embeddings with place coordinates, `GlobalTheory.CMTypePlaces.mk_tauE_bijective`, is read in §19.3.8. Its statement coincides with that of `LevelSeries.mk_tauE_bij` (`src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeCharInfinityEqCoeffMulHalfNormPow.lean:62`), which is not on this path. The torus component and eigenprojection interfaces in §19.3.3 retain their stated roles. §19.3.5 proves the Schwartz–Bruhat input. The theorem above uses their geometric and test-function conclusions as hypotheses. The Siegel-set cover and integration of the weighted cone are used as in the preceding subsections.

### 19.3.5 A common finite support for Schwartz majorants

**Motivation.** In §19.3.4, the denominator is chosen from a compact finite box and the lattice estimate then prescribes an order of decay. This requires a box that works before the order is known. It also requires, at that order, a constant that works for every adelic matrix and every right factor in the compact family. Decay on separate archimedean slices with unrestricted slice-dependent constants would leave this last step unjustified.

**Example over $\mathbb Q$.** Write $\widehat{\mathbb Z}=\prod_p\mathbb Z_p$ and take
$\Phi(x)=e^{-\pi x_\infty^2}\mathbf 1_{(1/2)\widehat{\mathbb Z}}(x_f)$ on $\mathbb A_{\mathbb Q}$. This is one Schwartz tensor. The finite factor is the indicator of a compact open additive subgroup, and each derivative of the Gaussian is a polynomial times the Gaussian. To illustrate inverse multiplication, fix the compact set of scalar ideles $y$ with $y_\infty=s\in[1,2]$ and $y_f\in\widehat{\mathbb Z}^{\times}$. Multiplication by $y_f$ preserves the box $K=(1/2)\widehat{\mathbb Z}$. On that box, $|\Phi(y^{-1}x)|=e^{-\pi(x_\infty/s)^2}$. For $u\ge0$, $N\ge1$, and $\alpha>0$,
$$(1+u)^N e^{-\alpha u^2}\le 2^N\max\{1,(N/(2\alpha e))^{N/2}\}.$$
Indeed $1+u\le2\max(1,u)$ and the logarithmic derivative of $u^N e^{-\alpha u^2}$ for $u>0$ is $N/u-2\alpha u$, so its maximum occurs at $u=\sqrt{N/(2\alpha)}$. With $\alpha=\pi/4$ this gives a single constant for all $s,x$ at each $N\ge1$. At $N=0$ the constant is $1$.

For a rational $x$, the box condition means $2x\in\mathbb Z_p$ for every $p$, hence $x=k/2$ for an integer $k$ by prime factorization of denominators. The absolute series is $1+2\sum_{k\ge1}e^{-\pi k^2/(4s^2)}$. Since $s\le2$ and $k^2\ge k$, this is bounded by $1+2q/(1-q)$ for $q=e^{-\pi/16}$. In particular the scalar series can be integrated term by term in $s$ against Lebesgue measure on $[1,2]$. This is a scalar illustration of the compact-factor estimate.

**Example over the Gaussian integers.** Let $E=\mathbb Q(i)$ and $\mathcal O=\mathbb Z[i]$. There is one complex place, with two real coordinates. Use
$\Phi(z)=e^{-\pi |z_\infty|^2}\mathbf 1_{\prod_{v<\infty}\mathcal O_v}(z_f)$.
All real partial derivatives are polynomials in the two coordinates times the Gaussian. Fix scalar ideles $y$ with $1\le |y_\infty|\le2$ and $y_v\in\mathcal O_v^\times$ for every finite $v$. The one finite box is preserved by every such $y$. The preceding one-variable inequality with $u=|z_\infty|$ and $\alpha=\pi/4$ bounds all the translates simultaneously at each order. An element of $\mathbb Q(i)$ in the box is in $\mathbb Z[i]$: in a reduced fraction of Gaussian integers, any prime dividing the denominator would give negative valuation. Thus the absolute series, for $s=|y_\infty|$, factors as
$$\sum_{a,b\in\mathbb Z} e^{-\pi(a^2+b^2)/s^2}
=\left(1+2\sum_{a\ge1}e^{-\pi a^2/s^2}\right)^2
\le\left(1+\frac{2e^{-\pi/4}}{1-e^{-\pi/4}}\right)^2.$$
The factorization follows first for rectangular partial sums and then by monotone convergence. The uniform bound works for any finite measure on the displayed compact parameter set. The two independent integer sums account for both real directions of this complex place. [Expository]

**Definition (place model).** Let $E$ be a number field, $X=\operatorname{Mat}_{m,n}$, and write $X(\mathbb A_E)=X_\infty\times X_f$ using the product of all archimedean places and the finite restricted product. Put $R(x)=\sum_{v\mid\infty,i,j}|x_{v,ij}|$, using ordinary complex modulus at a complex place. A Schwartz–Bruhat test function here is a finite sum of products $c_j f_j(x_\infty)g_j(x_f)$, with $f_j$ Schwartz on the entire real vector space $X_\infty$, and $g_j$ locally constant with compact support. The classical restricted tensor product description uses integral-lattice indicators at almost all finite places. [Gan–Qiu–Takeda, §2.1, p. 8](https://arxiv.org/pdf/1207.4709v3) · [Sutherland, Definition 25.7](https://math.mit.edu/classes/18.785/2021fa/LectureNotes25.pdf)

**Lemma (finite-level description).** In the place model the test functions are exactly the functions with a global open additive group of finite periods, a compact finite set containing the finite projection of their nonzero locus, and Schwartz restrictions along every injective real affine parametrization in the archimedean directions.

*Proof.* For a locally constant compactly supported $g$, compactness gives a finite cover of its support by cosets of compact open additive subgroups on which $g$ is constant. Their intersection is compact open. Each covering coset is invariant under the intersection, as is the complement of their union, on which $g$ vanishes. Thus the intersection consists of global periods. For a finite sum intersect these period groups and unite the finite supports. A continuous additive map from a real vector space to $X_\infty$ is real linear by rational homogeneity and continuity. An injective such map $A$ has $\|At\|\ge c\|t\|$ for a positive $c$, by the minimum on the unit sphere in positive dimension. For a fixed translate $b$ this bounds $1+\|t\|$ by a constant times $1+\|b+At\|$. By the chain rule each derivative of $f(b+At)$ is a linear combination with constant coefficients of derivatives of $f$ evaluated there. Thus all derivative-weight bounds hold along the affine slice. In dimension zero the restriction is a scalar.

Conversely take a compact open additive subgroup $W$ inside the given group of finite periods. Such subgroups form a neighborhood basis by the restricted product topology and the local integral lattices. The compact finite support meets only finitely many $W$-cosets, since these cosets form an open cover by disjoint sets. For each such coset $q$, choose its representative $z_q$. The full archimedean parametrization shows that $f_q(u)=\Phi(u,z_q)$ is Schwartz. Invariance gives
$$\Phi(u,z)=\sum_q f_q(u)\mathbf 1_{z_q+W}(z).$$
On a listed coset there is exactly one contributing coefficient, and outside their union both sides vanish. The indicators are locally constant and compactly supported. $\square$

**Theorem (common-support Schwartz majorant).** Fix a test function $\Phi$ and a compact family $Q$ of invertible adelic left multipliers, acting as in §19.3.4. Then $\Phi$ is continuous and there exists a compact $K_Q\subset X_f$ such that
$$\forall N\in\mathbb Z_{\ge0}\quad \exists C_N\ge0\quad \forall y\in Q\quad \forall x\in X(\mathbb A_E),\qquad
|\Phi(y^{-1}x)|\le C_N\mathbf 1_{K_Q}(x_f)(1+R(x))^{-N}.$$
For each order the right side is a nonnegative Borel function of $x$. In the theta application, set $x=a^{-1}\xi$ with $a$ an admissible torus element. The resulting series of majorants for the order prescribed by the lattice estimate in §19.3.3 is finite pointwise and satisfies the torus-power estimate of §19.3.4. On measurable parameter domains with that torus power integrable, the theta series may be integrated term by term.

*Proof.* Choose a finite tensor expression and let $K$ be the union of the supports of its $g_j$. Continuity follows from continuity of the two projections and of both factors. Set $K_Q=\{y_f z:y\in Q,\ z\in K\}$, a compact image. If $K$ or $Q$ is empty the bounds are immediate. Otherwise choose $H\ge1$ bounding the archimedean operator norms of $y$ on $Q$, with respect to $R$. Then $R(x)\le H R(y^{-1}x)$. These choices precede $N$.

Given $N$, set $G_j=\sup_z|g_j(z)|<\infty$ and $S_{j,N}=\sup_u (1+R(u))^N|f_j(u)|<\infty$. The second supremum is a Schwartz seminorm in an equivalent norm, since the sum of moduli over all places and entries is a norm on the finite-dimensional real space. The first is finite by compact support and continuity. The triangle inequality gives a constant $P_N=\sum_j |c_j|G_j S_{j,N}$ for the untranslated bound on $K$. A nonzero translated term forces $x_f\in K_Q$, and $1+R(x)\le H(1+R(y^{-1}x))$. Hence take $C_N=H^N P_N$. The suprema are taken across entire spaces. Equivalently, in the coset expression, take the finitely many full archimedean seminorms and sum them. Compactness of $K_Q$ makes it closed in the Hausdorff finite matrix space. Its indicator is Borel, and the inverse polynomial factor is continuous and nonnegative.

For the consumer fix the Witt frame and cone as in §19.3.4. With $K_Q$ fixed, use the common denominator and fixed rational injection of that subsection. The weighted lattice estimate then selects a sufficient order $N$, after which the proof evaluates $C_N$. For each $\xi\in X(E)$ the group map $h\mapsto h^{-1}\xi$ is continuous. This gives measurable theta summands and, on measurable parameter domains, measurable composed majorants. The rational index set is countable since $E$ has a finite basis over $\mathbb Q$. Thus the sum of nonnegative majorants and the absolute theta sum are measurable extended real functions. At the selected order the sum of majorants is bounded by $B\prod_i t_i^{[E:\mathbb Q]n}$ for a fixed finite $B\ge0$ by the preceding lattice estimate. On any measurable parameter domain where that bound is integrable, monotone convergence applied to finite partial sums gives
$$\sum_\xi\int |\Phi(h^{-1}\xi)|=\int\sum_\xi |\Phi(h^{-1}\xi)|<\infty.$$
In particular the scalar partial sums are dominated by an integrable function and dominated convergence gives $\int\sum_\xi\Phi(h^{-1}\xi)=\sum_\xi\int\Phi(h^{-1}\xi)$. For the quotient use the cover of §19.3.2 and the measure estimates of §19.3.1 in their stated range. Left rational translation reindexes the entire absolute sum by a bijection of $X(E)$. Termwise integration uses the summands on a measurable representative domain with the induced measure, as in §19.3.3. $\square$

**Failure examples.** With finite factor $\mathbf 1_{\widehat{\mathbb Z}}$ and infinite factor $(1+x_\infty^2)^{-1/2}$ over $\mathbb Q$, all integers survive. For positive integers $k$, $(1+k^2)^{-1/2}\ge 1/(\sqrt2 k)$, so even at the identity the absolute sum diverges. This smooth archimedean factor with a compact finite cutoff lacks rapid decay. Conversely let $K_j=2^{-j}+\widehat{\mathbb Z}$ for $j\ge1$. These cosets are pairwise disjoint, and their union is clopen since it is a union of cosets of an open subgroup whose complementary cosets are open as well. Take the real Gaussian times the indicator of this union. Every archimedean slice has rapid decay with constants even independent of the slice, while $x=2^{-j}$ gives distinct diagonal points of absolute value at least $e^{-\pi/4}$. No compact finite set can contain all their finite images: their images in the discrete quotient by $\widehat{\mathbb Z}$ are infinitely many distinct points. The missing common compact support allows divergence. [Expository]

**Reading the archive.** [Lean, read] The two public declarations forward to `SchwartzPure.isSchwartzBruhat_of_mem_schwartzA` and `SchwartzMaj.continuous_and_le_maj`. The first uses span induction. For a pure tensor it pulls back the open period group of the finite factor and uses its compact support. Along a real parametrization the size bounds make the coordinate map continuous and injective. Its linear lower bound makes the affine map antilipschitz, giving Schwartz pullback with a constant finite factor. The second declaration first uses the reverse implication of the Schwartz equivalence. The reverse proof intersects the finite pullback of the level with the integral finite matrix subgroup, covers the support by finitely many cosets, and uses a full real chart to obtain the Schwartz coefficients at coset representatives.

For a pure tensor the formal majorant lifts the finite support by the continuous section $z\mapsto(0,z)$, since `InBox` is defined by equality of finite projections to a point of a compact set of full matrices. The sum of all coordinate moduli `realSize` obeys $1+\operatorname{realSize}(x)\le(1+k)(1+\|x_\infty\|_{\mathrm{sup}})$ for $k$ the number of complex entries across the chosen family. The order-zero derivative seminorm at weight $N$ supplies the uniform bound for the infinite factor, and the bounded finite factor supplies the other constant. For addition the formal proof uses a compact union and sums the absolute values of the two constants via monotonicity of the box majorant. In `absTheta_le_torus`, the actual order is test function and compact family, box $K$, compact enlargement $K'$, counting order $N$, test-function constant and compact-translation constant at $N$. Nonnegativity permits termwise comparison in the extended nonnegative reals. The separate measurability proof uses continuity of inverse evaluation and countability, then descends the absolute sum by left invariance.

Archive A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`.

| Role | Archive-relative source and lines |
|---|---|
| Span and mixed conditions | `src/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ModerateGrowthSchwartz.lean:19–23`, `src/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SchwartzBruhatMixedFamilies.lean:15–27` |
| Forward direction | `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSchwartzBruhatAdelicMatrixOfMemAdelicSchwartzStatement.lean:18–19`, `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSchwartzBruhatAdelicMatrixOfMemAdelicSchwartz.lean:26–214` |
| Equivalence and coset decomposition | `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSchwartzBruhatIffMemAdelicMatrixSchwartzSpaceStatement.lean:16–17`, `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSchwartzBruhatIffMemAdelicMatrixSchwartzSpace.lean:16–21`, `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSchwartzAOfIsSchwartzBruhat.lean:19–53,61–97,107–137,145–241` |
| Majorant | `src/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RealSizeNonneg.lean:17–24,35–42`, `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SchwartzBruhatAdelicMatrixContinuousLeMajorantStatement.lean:18–19`, `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SchwartzBruhatAdelicMatrixContinuousLeMajorant.lean:20–150` |
| Theta bound and measurability consumers | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsThetaSumSiegelSetLeTorusPower.lean:17–64`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsoluteThetaIntegralLeContinuousSeminorm.lean:29–45` |

**Reading boundary.** R3 here covers the cited bodies only. The place model in the theorem is the standard adelic model. The archive's comparison and chart inputs `AdSplit.exists_adele_equiv`, `RealLineAt.exists_inverse_chart`, `Member.continuous_finPart`, `RealWeil.continuous_compAt`, and `adelicMatrixRealSize_bounds_along_real_parametrisation` are used at their interfaces in this subsection. [§19.3.6](#1936-compatible-adelic-coordinates-and-real-parameters) reads the splitting, inverse chart and real-parameter size producers. The integral subgroup wrappers use `IdeleParts.isOpen_nsmul_adelicCompletion_integers`, `IdeleParts.integralFiniteAdeles_eq_adelicCompletion_integers`, and `SmoothForms.Cover.exists_compact_denom` at statement level. The Schwartz pullback and seminorm library lemmas and the quotient helpers `leftInv_absTheta` and `measurable_from_quotient` are used at their interfaces. The earlier adelic model, weighted counting and deeper spectral boundaries retain the scope recorded in §§19.3.3–19.3.4. The two hand calculations and the Borel and termwise-integration argument are textbook exposition.

### 19.3.6 Compatible adelic coordinates and real parameters

A Schwartz tensor evaluates its finite and infinite factors on the two projections of one matrix. In the converse construction of §19.3.5, a finite coset representative is lifted with zero archimedean coordinate, and a real parameter is lifted with zero finite coordinate. To use the resulting estimate inside the theta sum, the two lifts, matrix multiplication, and the size of a matrix must all refer to the same coordinates.

**Example over $\mathbb Q$.** In the ordinary real-place model, take the two-real-parameter family and the origin of the affine slice to be
$$
 L(u,v)=\left(\begin{pmatrix}u&v\\0&0\end{pmatrix},0\right),
 \qquad
 b=\left(\begin{pmatrix}1&-1\\0&0\end{pmatrix},
                 \begin{pmatrix}1/2&0\\0&0\end{pmatrix}_{f}\right).
$$
The subscript $f$ means the diagonal finite adele of the rational entries. The finite coordinate of $b+L(u,v)$ stays equal to $b_f$, and its first real row is $(1+u,-1+v)$. Subtracting the real row of $b$ recovers $(u,v)$, and adding the zero-infinite finite lift and the zero-finite infinite lift recovers the original matrix. Here and below size is the sum of the absolute values of the archimedean entries. Thus $R(L(u,v))=|u|+|v|\le 2\|(u,v)\|_\infty$ and
$$
 \|(u,v)\|_\infty\le |u|+|v|
 \le |1+u|+|-1+v|+2
 =R(b+L(u,v))+R(b).
$$
Now take the compact right factors $g_s$ with real part $\left(\begin{smallmatrix}1&s\\0&1\end{smallmatrix}\right)$ and finite part $I_2$, for $|s|\le1$. The first row of $L(u,v)g_s$ is $(u,v+su)$. Its size is at most $2(|u|+|v|)$ since $|v+su|\le |v|+|u|$. The inverse row operation $(r,w)\mapsto(r,w-sr)$ gives the reverse bound with the same factor $2$. In particular
$$
 \tfrac12\|(u,v)\|_\infty\le R(L(u,v)g_s)\le 4\|(u,v)\|_\infty .
$$
Every product keeps its original finite coordinate. The one-place real chart is the ordinary zero-finite inclusion. This example illustrates the splitting and bounds in a real place.

**Example over $\mathbb Q(i)$.** Take $F=\mathbb Q$, $E=\mathbb Q(i)$ and the embedding sending $i$ to $i$. Put $\alpha=(1/2)_f\otimes 1$ and $\beta=1_f\otimes i$ in the finite tensor ring. Set
$$
 b=\left(\begin{pmatrix}1&i\\0&0\end{pmatrix},
          \begin{pmatrix}\alpha&\beta\\0&0\end{pmatrix}\right),
 \qquad
 L(u,v)=\left(\begin{pmatrix}u+iv&0\\0&0\end{pmatrix},0\right).
$$
Concretely the top-left entry of $b+L(u,v)$ in the unsplit ring is
$$
 (1+u,1/2_f)\otimes1+(v,0)\otimes i .
$$
The top-right entry is $(1,1_f)\otimes i$. These tensors give precisely the displayed finite matrix and the infinite row $(1+u+iv,i)$. The inverse of the parameter chart on the difference from $b$ reads the real and imaginary parts of its top-left entry. The size satisfies
$$
 \|(u,v)\|_\infty\le |u+iv|\le\sqrt2\|(u,v)\|_\infty,\qquad
 |u+iv|\le |1+u+iv|+1\le R(b+L(u,v))+R(b).
$$
For $1\le r\le2$ take $g_r$ with complex part $\left(\begin{smallmatrix}ir&1\\0&1\end{smallmatrix}\right)$ and finite part $I_2$. For any first row $(z,w)$ its image is $(irz,z+w)$, with size $r|z|+|z+w|\le 3(|z|+|w|)$. Conversely $|w|\le |z+w|+|z|$, so $|z|+|w|\le 2(r|z|+|z+w|)$. In particular $L(u,v)g_r$ has size $(r+1)|u+iv|$, between $2\|(u,v)\|_\infty$ and $3\sqrt2\|(u,v)\|_\infty$. The finite row of $b$ remains $(\alpha,\beta)$ throughout.

This example also shows what can go wrong with separately chosen coordinate identifications. Label the coordinate of the matrix $x$ supported in the top-left entry with coordinates $(i,0)$ using $i\mapsto i$, and that of the right factor with complex part $\operatorname{diag}(i,1)$ using $i\mapsto-i$. Their displayed entries would multiply to $1$ in the top left, whereas the product read in the first chart has entry $-1$. Even the affine sum can fail: reading $x$ in the first chart and $-x$ in the second gives $i+i$ in place of $0$. A single simultaneous conjugation preserves the identities and moduli. Independent chart choices can preserve individual sizes while destroying the algebraic identities that the size and support arguments use. [Expository]

**Definitions.** Let $F$ be a number field, let $E/F$ be finite, and put $A=\mathbb A_{F,\infty}$ and $B=\mathbb A_{F,f}$. Write $T=(A\times B)\otimes_F E$, $T_\infty=A\otimes_F E$, and $T_f=B\otimes_F E$, with their respective module topologies over $A\times B$, $A$, and $B$. Write $p,q$ for the ring maps induced by the two projections. We use these same letters entrywise on matrices. The classical place interpretation of adelic base change is a separate comparison. The tensor splitting below already supplies both projections in the archive's model. [Sutherland, Definition 25.7 and Proposition 25.10](https://math.mit.edu/classes/18.785/2021fa/LectureNotes25.pdf)

For the archimedean chart, assume $F$ is totally real and $E=F(\delta)$ is CM with $\delta^2=-d$ for a positive rational $d$. Fix a finite family $\theta_\tau:T_\infty\to\mathbb C$ of continuous ring maps extending embeddings $\tau:E\to\mathbb C$ with $\tau(\delta)=i\sqrt d$. Assume that the restrictions $\tau|_F$ enumerate the real places bijectively and that $\theta_\tau(a\otimes1)$ is the corresponding real place coordinate of $a\in A$, viewed in $\mathbb C$. These are the chart inputs for the host and the chosen infinite family. For $X=\operatorname{Mat}_{m,n}(T)$ put
$$
 U(x)_{\tau,ij}=\theta_\tau(p(x_{ij})),\qquad
 R(x)=\sum_{\tau,i,j}|U(x)_{\tau,ij}|.
$$
The group of square invertible matrices has its topological group topology, equivalently the topology from the pair of matrix and inverse. Use the maximum norm on $\mathbb R^k$, including the zero space for $k=0$.

**Theorem (splitting, inverse chart and uniform sizes).** Under the tensor hypotheses, $(p,q)$ is a topological ring isomorphism. Under the chart hypotheses, $(U,q)$ gives a homeomorphism on matrices, and the inverse on the zero-finite slice is additive. For every continuous additive $L:\mathbb R^k\to X$ with $qL=0$, there is $C\ge0$ with $R(Lt)\le C\|t\|_\infty$ for all $t$. If $L$ is injective, there is $D>0$ such that for every $x\in X$ and $t\in\mathbb R^k$,
$$
 \|t\|_\infty\le D\big(R(x+Lt)+R(x)\big).
$$
Fix a compact set $Q$ of right factors in $\operatorname{GL}_n(T)$. There is $H\ge1$ such that for every $g\in Q$ and $y\in X$,
$$
 H^{-1} R(y)\le R(yg)\le H R(y).
$$
Consequently the same $C,D$ and the fixed $H$ give $R((Lt)g)\le HC\|t\|_\infty$ and $\|t\|_\infty\le DH\big(R((x+Lt)g)+R(xg)\big)$ in the injective case. The pairwise version holds with $x+Lt,x$ replaced by $x+Lt,x+Ls$ on the right and $\|t-s\|_\infty$ on the left. If the base point $x$ also ranges over a fixed compact set $P$, set $M=\sup_{x\in P}R(x)$, with $M=0$ for the empty set. Then
$$
 \frac{\|t\|_\infty}{DH}-\frac{M}{H}\ \le\
 R((x+Lt)g)\ \le\ H(M+C\|t\|_\infty).
$$
In the last display $L$ is injective and the constants are chosen after fixing the compact sets and before varying $x,g,t$.

*Proof.* For the splitting, let $j_\infty:T_\infty\to T$ come from $(a,0)$ on the first tensor factor and let $j_f:T_f\to T$ come from $(0,b)$. The projection identities $p j_\infty=\mathrm{id}$, $q j_f=\mathrm{id}$, $q j_\infty=0$, $p j_f=0$ follow on pure tensors, hence on sums. On a pure tensor $(a,b)\otimes e$, the sum $j_\infty p+j_f q$ returns $(a,0)\otimes e+(0,b)\otimes e=(a,b)\otimes e$. By additivity this holds everywhere. Both projections preserve multiplication and the unit, so the inverse $j_\infty(u)+j_f(v)$ is also a ring map. For continuity, choose any $F$-basis of $E$. In basis coordinates each module topology is the ordinary finite product of copies of its base ring. Indeed the finite free module with product topology has continuous addition and scalar action, and into any topological module each linear map out of it is continuous by the finite sum of scalar multiples of fixed images of basis vectors. This is the universal property of the module topology. The projections in these coordinates are ordinary continuous projections, and the two sections are continuous zero insertions. Addition is continuous, so the displayed inverse is continuous. This is the coordinate version of the archive's continuity argument using semilinearity for the projections and equivariant additivity for the zero insertions.

To construct the inverse chart, let $\rho:\mathbb R^{\{\tau\}}\to A$ place each scalar into its indexed real completion. It is continuous and additive since it is coordinate reindexing followed by the inverse real completion identifications. If all real place coordinates of $a\in A$ vanish, then $a=0$. Define
$$
 \sigma(z)=j_\infty\left(\rho(\operatorname{Re}z)\otimes1
          +\rho(\operatorname{Im}z/\sqrt d)\otimes\delta\right).
$$
Taking real parts, taking imaginary parts, dividing by $\sqrt d$, and applying $\rho$ are continuous additive operations. The maps $a\mapsto a\otimes e$ are continuous by scalar multiplication on the fixed vector $1\otimes e$. Thus $\sigma$ is continuous additive, and $q\sigma=0$. The multiplicativity and normalization of $\theta_\tau$ give $\theta_\tau(p\sigma(z))=\operatorname{Re} z_\tau+i\sqrt d\,\operatorname{Im} z_\tau/\sqrt d=z_\tau$. Every element of $T_\infty$ is $a_0\otimes1+a_1\otimes\delta$ by expanding in the basis $1,\delta$. Its coordinate at $\tau$ is $(a_0)_\tau+i\sqrt d(a_1)_\tau$. If every coordinate vanishes then each of the two real coordinate families vanishes, and $a_0=a_1=0$. Hence $(U,q)$ determines the original matrix. Its inverse is entrywise $\sigma(u)+j_f(v)$, where $\sigma$ is applied to the family of coordinates at each entry. Both directions are continuous in the finite product topology. In particular the inverse chart is the inverse of the archimedean coordinate map restricted to the zero-finite slice.

Next let $\ell=U L$. It is continuous additive and hence real linear: the additive identities first give rational homogeneity, which extends to real scalars by continuity. With $h$ the number of complex coordinates, $\|U(y)\|_\infty\le R(y)\le h\|U(y)\|_\infty$ by the maximum and sum inequalities, also for the zero space. Thus $C=h\|\ell\|_{\mathrm{op}}$ works. When $L$ is injective, $\ell t=0$ and $q(Lt)=0$ force $Lt=0$ by the chart, then $t=0$. For $k>0$ the positive continuous function $\|\ell t\|_\infty$ on the unit sphere has a positive minimum, so its reciprocal $D$ bounds $\|t\|_\infty/\|\ell t\|_\infty$ for $t\ne0$. For $k=0$ take $D=1$. The triangle inequality and $R(-x)=R(x)$ give
$$
 \|t\|_\infty\le D R(Lt)\le D\big(R(x+Lt)+R(x)\big).
$$
This proves the translated lower bound with the same $D$ for every base point. The base term is essential because $x=-Lt$ can cancel the entire infinite part.

Finally, for each archimedean coordinate the entry-sum norm is submultiplicative: expand $(YZ)_{ij}=\sum_l Y_{il}Z_{lj}$, apply the triangle inequality, and bound the resulting sum by $(\sum_{i,l}|Y_{il}|)(\sum_{l,j}|Z_{lj}|)$. The coordinate maps are ring maps, so this bound applies to $yg$. Choose $H$ as the maximum of $1$ and the suprema of $R(g)$ and $R(g^{-1})$ over $Q$, ignoring empty suprema. They are finite by compactness and continuity of coordinates and inversion. Summing the entry bounds across places gives $R(yg)\le HR(y)$, and applying it to $(yg)g^{-1}$ gives the other inequality. Substitution proves the two translated bounds, applying the same argument at $x+Ls$ to the parameter $t-s$ proves the pairwise version, and $R(x)\le M$ gives the compact-base display. $\square$

**How the bounds enter the Schwartz and theta arguments.** [Lean, read] The audit shorthand `realParam_size_bounds` names `GlobalTheory.Unf.realParam_size_bounds`, the actual proof under `GlobalTheory.T.adelicMatrixRealSize_bounds_along_real_parametrisation`. Its upper constant comes from the operator norm of the real-linear coordinate map. Its lower constant comes from the antilipschitz estimate after the chart's extensionality field proves trivial kernel. The compact-factor estimates are a separate step. The theorem above writes a right *matrix* product $yg$. In the theta decomposition $h=ay$, the compact factor $y$ occurs on the **right of the group product** but acts by **left** inverse multiplication on the matrix: $h^{-1}\xi=y^{-1}(a^{-1}\xi)$. For left matrix multiplication the same proof compares $R(Y)$ and $R(gY)$ using the entry-sum inequality in that order and then applying $g^{-1}$.

In the forward Schwartz direction, the upper bound gives continuity of the additive coordinate map, and the lower bound at base point zero proves its injectivity. Its affine translate therefore pulls Schwartz functions back along an antilipschitz real linear part, while the finite factor is constant along the slice. In the converse, use the finite section $j_f$ to lift a coset representative and the full real chart $\sigma$ to evaluate the whole archimedean coefficient. Their sum has exactly the two prescribed projections. For the majorant, the same section lifts the compact finite support to the compact matrix box of §19.3.5.

Fix the test function and compact family first. The common finite support $K$ and its translated compact image $K'$ are then fixed, independently of the order of decay. Apply the denominator-lattice result of §19.3.4 to $K'$ and use the existing weighted count to choose a sufficient $N$. Only then use the test-function constant at $N$ and the compact-translation factor $H^N$. Indeed if $z=y^{-1}Y$ lies in the original finite box, then $Y_f=y_f z_f$ belongs to the enlarged box, and $1+R(Y)\le H(1+R(z))$. Inserting $Y=a^{-1}\xi$ yields the majorant summed by `absTheta_le_torus`. The Siegel covering and integrable torus bound give the measurable summation and integration conclusion of §19.3.5 on its stated domains. [§19.3.2](#1932-rational-reduction-and-the-covering-of-the-adelic-quotient) · [§19.3.4](#1934-from-finite-support-to-a-fixed-minkowski-lattice) · [§19.3.5](#1935-a-common-finite-support-for-schwartz-majorants) · [Gan–Qiu–Takeda, §§2.1 and 3.1](https://arxiv.org/pdf/1207.4709v3)

**Archive scope.** Archive A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. R3 [Lean, read] applies to the three producers and the direct chart and size bodies listed below. The compact two-sided formulation and the matrix examples are textbook deductions. The archive inputs `InfAdeleCM.hom_tmul`, `ext_eq_ofReal`, `conj_tmul_one`, `FockCompare.continuous_comp`, and the Mathlib module-topology lemmas for the tensor splitting are used at their interfaces. The pinned proof of `LinearMap.exists_antilipschitzWith` and its finite-dimensional continuity supply are read in [§19.3.6.1](#19361-quantitative-inverse-bounds-for-real-adelic-charts). The compact translation interfaces retain their scope in §§19.3.3–19.3.5, and the weighted count `weighted_integral_tuple_lattice_count_bound` is read in §19.3.7. The CM-type indexing of the real places is `CMTypePlaces.places_bijective`. The archive derives it in two lines from `CMTypePlaces.mk_tauE_bijective` through `IsCMField.equivInfinitePlace` (`src/Development/AbelianVarietyTheory/Proofs/HeightProofs/CmTypeRestrictRealSubfieldInfinitePlaceBijective.lean:57–60`), and the weighted count calls the same `mk_tauE_bijective`. The chart and the count therefore rest on one named input, read in §19.3.8 together with `tauE_sqrtMinusD`.

| Producer or consumer | Archive-relative source and lines |
|---|---|
| Tensor splitting | `src/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsAdeleRingTensorEquivInfiniteProdFinite.lean:9–114` |
| Real chart and lift | `src/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsRealChartInfiniteAdelesCmType.lean:15–55`, `src/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsIsArchimedeanAdeleChartOfRealChart.lean:13–171`, `src/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsInverseChart.lean:15–18` |
| Real-parameter size | `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicMatrixRealSizeBoundsAlongRealParametrisati.lean:24–123`, `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicMatrixRealSizeBoundsAlongRealParametrisatiStatement.lean:18–19` |
| Forward and reverse Schwartz use | `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSchwartzBruhatAdelicMatrixOfMemAdelicSchwartz.lean:167–203`, `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSchwartzAOfIsSchwartzBruhat.lean:19–53,145–241` |
| Majorant and theta use | `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SchwartzBruhatAdelicMatrixContinuousLeMajorant.lean:20–43,98–150`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMatrixSchwartzMajorantInvMulLe.lean:13–37`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsThetaSumSiegelSetLeTorusPower.lean:17–64` |

#### 19.3.6.1 Quantitative inverse bounds for real adelic charts

**Motivation.** In §19.3.6, a real parameter $t$ moves the archimedean coordinates of an adelic matrix along a fixed additive map $L$. Once the archimedean linear map $A$ has trivial kernel, each nonzero parameter has a nonzero archimedean image. To bound the parameters of a translated slice, we need one constant for all directions at once. The constant is the norm of the inverse of $A$ on its image. [Expository]

**Example 1 (a sheared complex coordinate).** Give $\mathbb R^2$ the maximum norm. In the one-complex-place model of §19.3.6, let $L(u,v)$ have complex coordinate $z=u+v+iv$ in one entry, zero in all other archimedean entries, and zero finite part. The real matrix of this coordinate in the basis $1,i$ has rows $(1,1)$ and $(0,1)$. Writing $z=a+ib$, the recovery formulas are $v=b$ and $u=a-b$. Since
$$
 |b|\le |z|,\qquad (a-b)^2\le 2(a^2+b^2),
$$
we have $\max(|u|,|v|)\le\sqrt{2}|z|$. At $(u,v)=(1,-1/2)$ the image has modulus $1/\sqrt{2}$, so $\sqrt{2}$ is the best constant. For a base point $x$ with that entry $1-i$ and other archimedean entries zero, the estimate reads
$$
 \max(|u|,|v|)\le\sqrt{2}\big(|1-i+u+v+iv|+\sqrt{2}\big).
$$
At $(u,v)=(-2,1)$ the translated size is zero and the base-point term gives equality. The finite coordinate of the base point can be arbitrary. [Expository]

**Definition (inverse bound).** A real linear map $A:E\to Y$ between normed spaces is *$K$-antilipschitz* if $\|v-w\|\le K\|Av-Aw\|$ for all $v,w\in E$. The inequality forces injectivity and makes the inverse on the image $K$-Lipschitz. For linear maps the same inequality is equivalent to $\|v\|\le K\|Av\|$ for all $v$. Lean writes `AntilipschitzWith K A`, with $K$ a nonnegative real. [Lean, read] [`Mathlib/Topology/MetricSpace/Antilipschitz.lean:34–38,60–66`][chart-antilip-metric]

**Theorem (the quantitative inverse bound).** Let $E$ be a finite-dimensional real normed space and $Y$ any real normed space. If $A:E\to Y$ is linear and $\ker A=\{0\}$, then there exists $K>0$ such that for all $v,w\in E$,
$$
 \|v-w\|\le K\|Av-Aw\|.
$$
If $E\ne\{0\}$ and $S=\{v:\|v\|=1\}$, the least such $K$ is $1/\min_{v\in S}\|Av\|$. For $E=\{0\}$ take $K=1$. [Expository]

*Proof.* Choose a real basis $e_1,\ldots,e_d$ and write $Jc=\sum_i c_i e_i$ for $c\in\mathbb R^d$. First suppose $d>0$. The estimates
$$
 \|Jc\|\le \Big(\sum_i\|e_i\|\Big)\|c\|_\infty,
 \qquad
 \|AJc\|\le \Big(\sum_i\|Ae_i\|\Big)\|c\|_\infty
$$
give continuity in the coordinate norm by taking differences. The coordinate sphere $\{c:\|c\|_\infty=1\}$ is closed in the compact cube $[-1,1]^d$. On this sphere $c\mapsto\|Jc\|$ is continuous and strictly positive. It attains a minimum $b>0$, so homogeneity gives $b\|c\|_\infty\le\|Jc\|$ for every $c$. Thus $c\mapsto Jc$ and its coordinate inverse are continuous, and the second estimate shows that $A$ is continuous in the given norm on $E$. Also $S$ is the image under $J$ of the closed set $\{c:\|Jc\|=1\}$ in the compact cube $[-1/b,1/b]^d$. This proves the needed compactness of $S$.

Now the continuous function $v\mapsto\|Av\|$ has an attained minimum $a$ on the nonempty sphere $S$. Its value at the minimizer is positive by the kernel condition. If $v\ne0$, apply the minimum bound to $v/\|v\|$ to get $a\|v\|\le\|Av\|$. This holds at zero as well. Apply it to $v-w$ and use linearity. Taking $w=0$ and a minimizing unit vector proves optimality. When $d=0$, all differences are zero, so the inequality with $K=1$ holds directly. $\square$ [Classical precedent: Heil, Exercise 2.3 and Theorem 2.4][chart-heil]

**The pinned production proof.** [Lean, read] `LinearMap.exists_antilipschitzWith` has finite-dimensional source over a complete nontrivially normed field. Both spaces are normed, and the target may have arbitrary dimension. The input is `LinearMap.ker f = ⊥` and the output is `∃ K > 0, AntilipschitzWith K f`. The subsingleton branch uses $K=1$. In the nontrivial branch the kernel criterion gives injectivity, and `LinearEquiv.ofInjective` gives the linear equivalence $e:E\to\operatorname{range}A$ with the inherited norm on the range. The range has the same finite dimension as $E$. Mathlib equips both directions with continuity using `LinearEquiv.toContinuousLinearEquiv`, then chooses $K=\|e^{-1}\|_{\mathrm{op}}$. The inverse's Lipschitz inequality applied to $ev$ and $ew$ supplies the two-point estimate. The distance on the range equals the distance in $Y$. Positivity follows from $1\le\|e\|_{\mathrm{op}}\|e^{-1}\|_{\mathrm{op}}$, using the norm of the identity on the nontrivial space and the operator norm of a composition. Over $\mathbb R$, $\|e^{-1}\|_{\mathrm{op}}=1/a$ by the same minimizing unit vector and the inverse bound. [`Mathlib/Analysis/Normed/Module/FiniteDimension.lean:118–121,238–244`][chart-producer] · [`Mathlib/Topology/Algebra/Module/FiniteDimension.lean:361–372`][chart-equiv] · [`Mathlib/Analysis/Normed/Operator/NormedSpace.lean:257–287`][chart-operator]

**Where finite dimension enters the pinned proof.** [Lean, read] The continuity used above comes from the coordinate theorem `continuous_equivFun_basis_aux`. The map from coordinates into a space is continuous by the finite sum of coordinate multiples of the basis vectors. For the opposite direction, the proof is by induction on dimension. In dimension zero the coordinate map is constant. At dimension $d+1$, every $d$-dimensional subspace has continuous coordinates by induction. Its synthesis map and coordinate inverse are uniformly continuous, since continuous additive maps between topological groups with their group uniformities are uniformly continuous. So the subspace is uniformly equivalent to a finite product of the complete scalar field. It is complete and hence closed in the Hausdorff ambient space. Any nonzero scalar linear form in dimension $d+1$ has a kernel of dimension $d$ by rank–nullity. It is therefore continuous by the closed-kernel criterion, and applying this to the coordinate forms proves continuity of the coordinate map. [`Mathlib/Topology/Algebra/Module/FiniteDimension.lean:212–264`][chart-basis] · [`Mathlib/Topology/Algebra/Module/Basic.lean:264–275`][chart-synthesis]

The closed-kernel criterion in that argument identifies the Hausdorff quotient by the kernel with the scalar line. To see why the transported topology is the scalar norm topology, take a neighborhood of zero in the transported topology. It contains an open neighborhood excluding a chosen $\xi\ne0$ of small norm, by Hausdorffness. Its balanced core is again a neighborhood. Indeed, for any zero neighborhood $U$, continuity of scalar multiplication gives $r>0$ and a zero neighborhood $V$ with $cV\subset U$ for $|c|<r$. Choose $0<|y|<r$. Then $yV$ is a neighborhood, and all its scalar multiples by scalars of norm at most $1$ lie in $U$. If a point $z$ in that core had $|z|>|\xi|$, multiplication by $\xi/z$ would put $\xi$ in the core. Thus the core lies inside the desired small norm ball. The reverse continuity follows from the continuous scalar action on $1$. This gives continuity of the quotient-to-scalar isomorphism. The coordinate homeomorphism then transports the finite product module topology to $E$, so all linear maps out of $E$ into topological vector spaces are continuous. In normed spaces continuity gives an operator bound by scaling vectors into a neighborhood of zero. Applying this to the two identity maps between copies of a finite-dimensional space endowed with two norms gives the two norm comparisons. The pinned route uses completeness in its induction. The real proof above uses compactness of the coordinate cube and its spheres. [`Mathlib/Topology/Algebra/Module/FiniteDimension.lean:101–149,151–193,266–285`][chart-continuity] · [`Mathlib/Analysis/LocallyConvex/BalancedCoreHull.lean:252–270`][chart-balanced] · [`Mathlib/Topology/Algebra/Module/ModuleTopology.lean:236–240,337–341,564–592`][chart-module] · [`Mathlib/Analysis/Normed/Operator/Basic.lean:110–133,195–200,236–237`][chart-bounded]

**Corollary (the translated adelic chart).** [Lean, read] Fix $D$, the archimedean family $\theta$, the sizes $m,n,k$, and an injective real parametrization $L$ as in §19.3.6. Write $R=\mathtt{realSize}\,\theta$ and let $A$ be the real-linear map with coordinates $A(t)_{\tau ij}=\operatorname{compAt}(\theta,\tau,Lt)_{ij}$. Take the supplied $\mathtt{hker}$ and the maximum norm on the nested complex coordinate product. There is a constant $K>0$ such that for **every** adelic base matrix $x$ and **every** $t\in\mathbb R^k$,
$$
 \|t\|_\infty\le K\big(R(x+Lt)+R(x)\big).
$$

*Proof.* The call at line 112 chooses $K$ for this $A$ using $\mathtt{hker}$. The source discards the strict-positivity proof for the A2 conclusion, which asks for a real constant and uses only its nonnegativity. At lines 114–116, specialize the two-point estimate to $(t,0)$ and use $A0=0$. Line 117 uses $\|At\|_\infty\le R(Lt)$, since each coordinate modulus is bounded by their sum. Lines 118–123 write $Lt=(x+Lt)+(-x)$, use subadditivity and $R(-x)=R(x)$, and multiply the resulting comparison by the same nonnegative $K$. This proves the claim. [A2, `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicMatrixRealSizeBoundsAlongRealParametrisati.lean:88–94,99–123`; supporting size inequalities at 42–57,69–77][chart-a2]

**Remark (order of choices and families).** [Expository] Choose $K$ after fixing $L$ and the chart data, before choosing $x,t$. For a fixed $x$ the estimate gives $R(x+Lt)\ge\|t\|_\infty/K-R(x)$, which forces bounded parameter sets whenever the translated size is bounded. If $x$ varies with $R(x)\le M$, the same conclusion holds uniformly with $M$ in place of $R(x)$. The triangle estimate also applies at $x+Ls$ with parameter $t-s$ and leaves $K$ unchanged.

For a family of maps into fixed normed coordinates with the same nonzero finite-dimensional domain, let $a(A)=\min_{\|v\|=1}\|Av\|$. A common inverse bound exists exactly when $\inf_A a(A)>0$. The inequality $|a(A)-a(B)|\le\|A-B\|_{\mathrm{op}}$ follows by comparing norms on each unit vector and taking minima in both directions. Thus a nonempty, operator-norm compact family of injective maps gives a positive minimum of $a$. The same applies to a continuous family on a compact parameter space provided every parameter gives an injective map, or to a relatively compact family whose closure contains only injective maps. In the adelic application the same constant works in the translated estimate via the coordinate-to-size inequality.

**Example 2 (loss of a common constant).** Take $0<\epsilon\le1$ and let $A_\epsilon(u,v)=(u+v,\epsilon v)$, the matrix whose rows are $(1,1)$ and $(0,\epsilon)$. Use maximum norms on both sides, and put the two output coordinates into two real entries of the archimedean slice. If the output is $(a,b)$ then $v=b/\epsilon$ and $u=a-b/\epsilon$. The inverse operator norm is exactly $1+1/\epsilon$. The upper bound follows from the two recovery formulas, and $(a,b)=(1,-1)$ attains it. On $\delta\le\epsilon\le1$, $1+1/\delta$ works uniformly for the maximum norm.

For the size $R(L_\epsilon(u,v))=|a|+|b|$, the sharper constant $1/\epsilon$ follows from $|v|=|b|/\epsilon$ and $|u|\le |a|+|b|/\epsilon\le (|a|+|b|)/\epsilon$. The input $(-1,1)$ has maximum norm $1$ and size $\epsilon$, so $1/\epsilon$ is optimal even for the translated bound quantified over all $x$, by testing $x=0$. Both constants tend to infinity as $\epsilon\to0$. The limit matrix kills $(-1,1)$, so adjoining the limiting parameter makes the compact family contain a singular map. [Expository]

**Examples showing the need for the hypotheses.** If injectivity is deleted, the map $(u,v)\mapsto u$ kills the unit vector $(0,1)$. If finite dimension is deleted, let $A:\ell^2(\mathbb N_{\ge1};\mathbb R)\to\ell^2(\mathbb N_{\ge1};\mathbb R)$ be $(Av)_j=v_j/j$. The norm bound $\|Av\|_2\le\|v\|_2$ and coordinatewise injectivity both hold. For the $j$th unit vector, $\|Ae_j\|_2=1/j$, so any inverse constant would have to be at least $j$ for every $j$. The unit sphere has no compactness here, as the unit vectors have mutual distance $\sqrt{2}$. [Expository]

**Reading scope.** The new production theorem and the finite-dimensional continuity chain above are local R3 readings at Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The original consumer is cited at its inherited R3 in archive A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. This is a source reading. Whole-archive kernel replay is a separate verification item. [Source ledger](../sources/SOURCES.md#chapter-19-quantitative-inverse-bounds-for-real-adelic-charts)

[chart-antilip-metric]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/MetricSpace/Antilipschitz.lean#L34-L66
[chart-producer]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Module/FiniteDimension.lean#L238-L244
[chart-equiv]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Algebra/Module/FiniteDimension.lean#L361-L372
[chart-operator]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Operator/NormedSpace.lean#L257-L287
[chart-basis]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Algebra/Module/FiniteDimension.lean#L212-L264
[chart-synthesis]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Algebra/Module/Basic.lean#L264-L275
[chart-continuity]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Algebra/Module/FiniteDimension.lean#L101-L285
[chart-balanced]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/LocallyConvex/BalancedCoreHull.lean#L252-L270
[chart-module]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Algebra/Module/ModuleTopology.lean#L236-L592
[chart-bounded]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Operator/Basic.lean#L110-L237
[chart-a2]: ../sources/SOURCES.md#chapter-19-quantitative-inverse-bounds-for-real-adelic-charts
[chart-heil]: https://heil.math.gatech.edu/handouts/finitedim.pdf

The compact unit sphere in this proof is a feature of the finite-dimensional parameter space. [§6.4.15.2](06-riesz-compactness-boundary.md#riesz-compactness-boundary) derives the reverse implication for real and complex normed spaces and explains the separation already visible in the basis example above.

### 19.3.7 Unit cells and the uniform weighted lattice count

**Motivation.** After §§19.3.3–19.3.4 the torus majorant is a weighted sum over one fixed lattice. The rational stack $T$ sends each supported matrix injectively to $n(2r+m)$ entries in $(ML)^{-1}\mathcal O_E$, and each entry carries a width $t_i$, $t_i^{-1}$ or $1$. One counting statement remains. The weighted sum over a product of copies of one integer lattice must be at most a constant times $\prod_k\max(1,s_k)^{[E:\mathbb Q]}$, with the constant independent of the widths. §19.3.3 proved an estimate of this shape by dyadic shells. The archive takes a more explicit route. It bounds the weight of a point by a product of one-dimensional weights, factors the lattice sum coordinate by coordinate, and compares each one-dimensional sum with an integral over unit cells. This subsection follows that proof and records the exponent the archive chooses. It then traces how that exponent and the constant enter the stacking threshold of §19.3.3 and the Schwartz order of §19.3.5.

**Example 1 (one dimension: on the lattice and on the half lattice).** Take $\mathbb Z\subset\mathbb R$, a width $s>0$ and the weight with exponent two. The archive uses exponent two for one block of real dimension one. For a shift $\beta$ put
$$S_\beta(s)=\sum_{z\in\mathbb Z}\Big(1+\frac{|z+\beta|}{s}\Big)^{-2}.$$
At $s=1$ the shift $\beta=0$ gives one point at the origin and two at each distance $n\ge1$. Thus $S_0(1)=1+2\sum_{n\ge1}(1+n)^{-2}=1+2(\zeta(2)-1)=\pi^2/3-1\approx2.290$. The half-lattice shift $\beta=1/2$ gives two points at each distance $k+1/2$ with $k\ge0$, so
$$S_{1/2}(1)=2\sum_{k\ge0}(k+3/2)^{-2}=2\psi'(3/2)=2(\pi^2/2-4)=\pi^2-8\approx1.870.$$
The cell bound proved below gives $1+2s=3$ for both shifts. In the archive's version the cell $[i,i+1]$ controls its right endpoint:
$$(2+i)^{-2}\le\big((1+i)(2+i)\big)^{-1}=(1+i)^{-1}-(2+i)^{-1}.$$
These differences telescope to at most $1$ on each side of the origin.

The limits in the width show which parts of the bound are forced. As $s\to0$, $S_0(s)\to1$ because the origin always contributes one. Meanwhile $S_{1/2}(s)\le s^2\sum_z(z+1/2)^{-2}=\pi^2s^2\to0$. Hence no bound of the form $Cs$ holds uniformly in the shift, and up to constants the factor must be $\max(1,s)$. As $s\to\infty$, the two-sided cell lemma gives $2s-1\le S_\beta(s)\le2s+1$ for every $\beta$. The coefficient $2=\int_{\mathbb R}(1+|x|)^{-2}\,dx$ therefore cannot be lowered. With exponent one in place of two, each $S_\beta(s)$ is infinite by comparison with the harmonic series.

Unit cells also count points: $[-H,H]$ contains at most $2H+1$ points of $\beta+\mathbb Z$. Equality holds on the lattice when $H$ is an integer and on the half lattice when $H$ is a half-integer. For instance, $H=5/2$ gives the six points $\pm1/2,\pm3/2,\pm5/2$. A denominator only changes the cell size. On $\tfrac{1}{2}\mathbb Z$ the coordinates are $2x$ and the bound becomes $1+4s$, the one-dimensional form of the $2L+1$ remark in §19.3.3. [Expository] [DLMF 25.6.1](https://dlmf.nist.gov/25.6.E1) · [DLMF 5.15.1–5.15.5](https://dlmf.nist.gov/5.15)

**Example 2 (two dimensions, unequal widths).** Two blocks of real dimension one model the two stacked rows of a hyperbolic pair, with widths $t$ and $t^{-1}$. Take $t=2$. With $|P|=2$ coordinates the archive's exponent is $N=4$, and the sum is
$$W=\sum_{(z_1,z_2)\in\mathbb Z^2}\Big(1+\frac{|z_1|}{2}+2|z_2|\Big)^{-4}.$$
Both $|z_1|/2$ and $2|z_2|$ are at most their sum, so pointwise
$$\Big(1+\frac{|z_1|}{2}+2|z_2|\Big)^{-4}\le\Big(1+\frac{|z_1|}{2}\Big)^{-2}\big(1+2|z_2|\big)^{-2}.$$
The right side is a product. Its sum over $\mathbb Z^2$ is $S_0(2)S_0(1/2)$, with
$$S_0(2)=1+8\sum_{n\ge1}(n+2)^{-2}=1+8\Big(\frac{\pi^2}{6}-\frac{5}{4}\Big)=\frac{4\pi^2}{3}-9\approx4.159\le1+2\cdot2,$$
$$S_0(1/2)=1+2\sum_{n\ge1}(2n+1)^{-2}=1+2\Big(\frac{\pi^2}{8}-1\Big)=\frac{\pi^2}{4}-1\approx1.467\le1+2\cdot\tfrac{1}{2}.$$
Thus $W\le S_0(2)S_0(1/2)\approx6.104\le5\cdot2=10$. With $C_0=L=1$ the archive's final form is $(1+2)^2\max(1,2)\max(1,\tfrac{1}{2})=18$. The line $z_2=0$ alone gives the lower bound
$$W\ge1+32\sum_{n\ge1}(n+2)^{-4}=1+32\Big(\frac{\pi^4}{90}-\frac{17}{16}\Big)=\frac{16\pi^4}{45}-33\approx1.634.$$

The separate factors matter. Using the larger width for both coordinates would give $(1+2\cdot2)^2=25$. For widths $(t,t^{-1})$ with $t\ge1$, the product bound $(1+2t)(1+2/t)\le9t$ grows linearly, while $(1+2t)^2$ grows quadratically. The contracted factor $S_0(1/2)$ exceeds $1/2$, as Example 1 predicts: a small width contributes a constant, not a small factor.

The total real dimension is $D_0=2$, and the threshold is sharp. With both widths one, the shell $\{|z_1|+|z_2|=R\}$ has exactly $4R$ points for $R\ge1$. Using $R(1+R)^{-N}=(1+R)^{1-N}-(1+R)^{-N}$,
$$\sum_{z\in\mathbb Z^2}\big(1+|z_1|+|z_2|\big)^{-N}=1+4\sum_{R\ge1}\frac{R}{(1+R)^N}=1+4\big(\zeta(N-1)-\zeta(N)\big)\qquad(N>2).$$
At $N=2$ the shell terms are $4R/(1+R)^2\ge1/R$, and the series diverges. At $N=3$ the value is $1+4(\zeta(2)-\zeta(3))\approx2.772$, and at the archive's $N=4$ it is $1+4(\zeta(3)-\zeta(4))\approx1.479$. [Expository] [DLMF 25.6.1](https://dlmf.nist.gov/25.6.E1) · [MathWorld, Apéry's constant](https://mathworld.wolfram.com/AperysConstant.html)

**Definitions.** Let $E$ be a number field of degree $d=[E:\mathbb Q]$ and $E_{\mathbb R}=E\otimes_{\mathbb Q}\mathbb R$, a real vector space of dimension $d$. Fix a $\mathbb Z$-basis $\omega_1,\dots,\omega_d$ of $\mathcal O_E$. It is also a $\mathbb Q$-basis of $E$ and an $\mathbb R$-basis of $E_{\mathbb R}$, with real-linear coordinate functions $c_1,\dots,c_d$. Let $(\tau_j)_{j\in J}$ be a finite family of field embeddings $E\to\mathbb C$, extended real-linearly to $E_{\mathbb R}$, and put $\|x\|_\tau=\sum_j|\tau_j(x)|$. The family *represents every place* if each embedding $\varphi:E\to\mathbb C$ satisfies $|\varphi(x)|=|\tau_j(x)|$ for some $j$ and all $x$, that is, $\varphi$ and $\tau_j$ define the same archimedean place. Then $\varphi=\tau_j$ or $\varphi=\overline{\tau_j}$, so the equality persists on $E_{\mathbb R}$.

For an integer $L\ge1$ the fixed lattice is $\Lambda_L=L^{-1}\mathcal O_E\subset E_{\mathbb R}$. Blocks are indexed by a finite set $\kappa$, widths are $s\in(0,\infty)^\kappa$, and for $\eta\in E_{\mathbb R}^\kappa$
$$R_s(\eta)=\sum_{k\in\kappa}\frac{\|\eta_k\|_\tau}{s_k},\qquad D_0=d\,|\kappa|,\qquad P=\kappa\times\{1,\dots,d\}.$$
This is the weight of §19.3.3 with block norms $\|\cdot\|_\tau$. Each block has real dimension $d$, $D_0$ is the total real dimension, and $|P|=D_0$.

**Lemma (coordinate domination).** If the family represents every place, there is $C_0>0$, depending only on $E$ and $\omega$, such that $\sum_l|c_l(x)|\le C_0\|x\|_\tau$ for every $x\in E_{\mathbb R}$.

*Proof.* Let $j(x)=(\varphi(x))_\varphi\in\mathbb C^{\operatorname{Hom}(E,\mathbb C)}$, with the maximum norm. The square matrix $(\varphi(\omega_l))$ has nonzero determinant, since its square is the discriminant of the basis. Hence the vectors $j(\omega_l)$ form a complex basis, with coordinate functionals $f_l$. Both $f_l\circ j$ and $c_l$ are real-linear on $E_{\mathbb R}$ and agree on the basis, so they are equal. Thus $|c_l(x)|\le\|f_l\|\,\|j(x)\|_\infty$. Every $\varphi$ has $|\varphi(x)|=|\tau_j(x)|$ for some $j$, hence $\|j(x)\|_\infty\le\|x\|_\tau$. Take $C_0=1+\sum_l\|f_l\|$. $\square$ [Milne, Propositions 2.26 and 4.26, pp. 34 and 79–80](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

For $E=\mathbb Q(i)$ with the embedding $\tau=\mathrm{id}$ and the basis $1,i$, one has $c_1=\operatorname{Re}$ and $c_2=\operatorname{Im}$, and $|\operatorname{Re}x|+|\operatorname{Im}x|\le\sqrt2|x|$ is optimal. On $\mathbb C^2$, the functionals in the proof are $(z_1+z_2)/2$ and $(z_1-z_2)/(2i)$, each of norm one, so the proof's constant is $3$. Dropping a place destroys the lemma. In the $\mathbb Q(\sqrt2,i)$ example of §19.3.4, the algebraic integers $(\sqrt2-1)^j$ tend to zero at the retained place, while their integral coordinates are not all zero.

**Lemma (unit cells on a translated line).** Let $f:\mathbb R\to[0,\infty)$ be even, nonincreasing on $[0,\infty)$ and integrable. For every $\beta\in\mathbb R$,
$$\int_{\mathbb R}f-f(0)\ \le\ \sum_{z\in\mathbb Z}f(z+\beta)\ \le\ \int_{\mathbb R}f+f(0).$$
In particular, for $b>0$ and $q>1$,
$$\sum_{z\in\mathbb Z}(1+b|z+\beta|)^{-q}\le1+\frac{2}{b(q-1)},$$
which is $1+2/b$ at $q=2$. For $0<q\le1$ the sum is infinite for every $\beta$ and $b$.

*Proof.* Replacing $\beta$ by its fractional part only reindexes the sum, so let $u=\beta\in[0,1)$. The points of $\beta+\mathbb Z$ have absolute values $u+k$ and $1-u+k$ for $k\ge0$. For $k\ge1$ the cell $[u+k-1,u+k]$ lies in $[0,\infty)$, where $f$ is nonincreasing, so $f(u+k)\le\int_{u+k-1}^{u+k}f$. Summing gives $\sum_{k\ge1}f(u+k)\le\int_u^\infty f$, and likewise $\sum_{k\ge1}f(1-u+k)\le\int_{1-u}^\infty f$. For the two points nearest the origin, $\int_0^uf\ge uf(u)$ and $\int_0^{1-u}f\ge(1-u)f(1-u)$, hence
$$f(u)+f(1-u)=uf(u)+(1-u)f(1-u)+(1-u)f(u)+uf(1-u)\le\int_0^uf+\int_0^{1-u}f+f(0).$$
Adding the three estimates and using evenness gives the upper bound. For the lower bound, $f(u+k)\ge\int_{u+k}^{u+k+1}f$ and $f(1-u+k)\ge\int_{1-u+k}^{2-u+k}f$ for $k\ge0$. The sum is therefore at least
$$\int_u^\infty f+\int_{1-u}^\infty f\ \ge\ \int_{\mathbb R}f-uf(0)-(1-u)f(0).$$
For $f(x)=(1+b|x|)^{-q}$ one has $f(0)=1$, and $\int_{\mathbb R}f=2/(b(q-1))$ when $q>1$. When $q\le1$ the integral is infinite, and the lower bound gives divergence. $\square$

The first-order Euler–Maclaurin formula gives the same comparison with an explicit remainder for smooth $f$. The cell argument needs only monotonicity. [DLMF 2.10.1](https://dlmf.nist.gov/2.10.E1)

**Theorem (uniform weighted count by unit cells).** Assume the family $(\tau_j)$ represents every place, and let $C_0$ be the constant of the coordinate lemma. Fix a finite block set $\kappa$, an integer $L\ge1$ and a real $N>D_0$. When $D_0>0$, put $q=N/D_0$. Then for all widths $s\in(0,\infty)^\kappa$ and every translation $\alpha\in E_{\mathbb R}^\kappa$,
$$\sum_{\eta\in\alpha+\Lambda_L^\kappa}\big(1+R_s(\eta)\big)^{-N}\ \le\ \prod_{k\in\kappa}\Big(1+\frac{2C_0Ls_k}{q-1}\Big)^{d}\ \le\ \Big(1+\frac{2C_0L}{q-1}\Big)^{D_0}\prod_{k\in\kappa}\max(1,s_k)^{d}.$$
For $D_0=0$ the sum consists of the single term $1$. The archive chooses $N=2D_0$, for which the constant is $(1+2C_0L)^{D_0}$. With $\alpha=0$, $N=2D_0$, the family `tauE` and Mathlib's integral basis, the theorem is exactly the archive's statement with the archive's constant.

The constants are chosen in a fixed order: first $C_0$ from $E$ and $\omega$, then $N$ from $D_0$ alone, then the constant from $C_0$, $L$, $D_0$ and $N$. None of them depends on $s$ or $\alpha$. When $D_0>0$, at the critical equality $N=D_0$ every one-dimensional factor in the proof diverges. Over the full lattice with fixed widths the sum itself also diverges, by the shell argument of §19.3.3; Example 2 shows this at $D_0=2$.

*Proof.* *Step 1 (coordinates).* For $\eta\in\alpha+\Lambda_L^\kappa$ and $p=(k,l)\in P$ put $z_p=Lc_l(\eta_k)$. If $\lambda\in\Lambda_L$, then $L\lambda\in\mathcal O_E$ has integer coordinates. Hence $z_p\in\beta_p+\mathbb Z$ with $\beta_p=Lc_l(\alpha_k)$. The map $\eta\mapsto z$ is injective because the $c_l$ are coordinates on $E_{\mathbb R}$.

*Step 2 (domination).* Put $b_k=(C_0Ls_k)^{-1}$. By the coordinate lemma, for every $l$,
$$b_k|z_{(k,l)}|=\frac{|c_l(\eta_k)|}{C_0s_k}\le\frac{\|\eta_k\|_\tau}{s_k}\le R_s(\eta).$$

*Step 3 (product weight).* Each factor $(1+b_k|z_p|)^q$ is at most $(1+R_s(\eta))^q$. Multiplying over the $|P|=D_0$ coordinates and inverting gives
$$\big(1+R_s(\eta)\big)^{-N}\le\prod_{p\in P}\big(1+b_{k(p)}|z_p|\big)^{-q}.$$

*Step 4 (enlargement and factorization).* All terms are nonnegative. By injectivity, the sum over $\eta$ is at most the sum of the product weight over the whole translated lattice $\prod_p(\beta_p+\mathbb Z)$. For a product of nonnegative functions on a finite product of countable sets, the sum is the product of the sums, by Tonelli's theorem for counting measure.

*Step 5 (unit cells).* By the cell lemma, the factor at $p=(k,l)$ is at most $1+2/(b_k(q-1))=1+2C_0Ls_k/(q-1)$, and each $k$ has $d$ such factors. Finally,
$$1+\frac{2C_0Ls_k}{q-1}\le\Big(1+\frac{2C_0L}{q-1}\Big)\max(1,s_k).$$
At $q=1$ the cell lemma makes the factors infinite. The divergence of the sum itself is the shell lower bound of §19.3.3, which is not repeated here. $\square$

**Remark (near the critical exponent).** In Example 2 with widths one, the exact sum is $1+4(\zeta(N-1)-\zeta(N))$. By the same cell comparison, $\zeta(N-1)-1$ lies between $2^{2-N}/(N-2)$ and $1/(N-2)$, so the sum grows like $4/(N-2)$ as $N\downarrow2$. Since $C_0=L=d=1$ and $q-1=(N-2)/2$, the theorem's constant is $(1+4/(N-2))^2$, which grows like the square of that rate. The product method is sharp in the threshold but not in the rate of blow-up. The archive's choice $N=2D_0$ stays far from the threshold, where the constant is simply $(1+2C_0L)^{D_0}$.

**Corollary (the stacked torus count).** Let $E$ be the CM field of §19.3.1 and $b=[F:\mathbb Q]$, so $d=2b$. In `lattice_count_diag_mul` the theorem is applied with zero translation and lattice $\Lambda_{ML}$. The block set is $(\mathrm{Fin}\,r\sqcup\mathrm{Fin}\,r\sqcup\mathrm{Fin}\,m)\times\mathrm{Fin}\,n$, that is, rows of the stack $T$ times columns. The width of a block is $t_i$, $t_i^{-1}$ or $1$ according as its row belongs to $Y'$, to $X'$ or to $P$. Hence
$$D_0=2bn(2r+m),\qquad N=2D_0=4bn(2r+m),$$
and the bound is $(1+2C_0ML)^{D_0}\prod_i\big(\max(1,t_i)\max(1,t_i^{-1})\big)^{2bn}$, since the $P$ rows contribute $1$.

For this block set, the redundant stacking threshold $N>2bn(2r+m)$ of §19.3.3 is exactly $N>D_0$. The archive's exponent is twice that threshold. The sharper threshold $N>2bmn$, from an independent basis of the complement, is not used: the archive keeps all $m$ rows of $P$. The cone conditions $t_i\ge ct_{i+1}$ and $t_r\ge c$ enter only afterwards. With $c_0=\min(c,1)^r$ they give $t_i\ge c_0$, hence $\max(1,t_i)\le c_0^{-1}t_i$ and $\max(1,t_i^{-1})\le c_0^{-1}$. The stacked constant is therefore $C_T^NC_1C'$, with
$$C_1=(1+2C_0ML)^{D_0},\qquad C'=c_0^{-4bnr}.$$
Here $C_T$ is the scaled-norm constant of §19.3.4, raised to the power $N$ because it bounds $1+R_s(T\xi)$ before the weight is raised to that power.

**Remark (order of choices and the Schwartz order).** The whole chain fixes its data in this order. First come the test function $\Phi$ and the compact family $Q$. Then come the common finite support $K$ and its enlargement $K'$ (§19.3.5). Then the denominator $L$ of $K'$ and the denominator $M$ of the stack (§19.3.4). The order $N=4bn(2r+m)$ comes next, and after it the constants $C_1$, $C_T^N$ and $C'$. Last come the Schwartz constant $C^\Phi_N$ and the compact-translation constant $C^Q_N$ at that same order.

The order $N$ depends only on $r,m,n$ and $[E:\mathbb Q]$. It does not depend on $\Phi$, $Q$, $K'$, $L$ or $M$, although it is formally chosen after $L$. Thus the all-order Schwartz bound of §19.3.5 is used at one order, fixed by the Witt frame and the column count. The test function and the compact family influence the final bound only through $L$ (in $C_1$) and through the two constants at that order. The final constant is $\max(C^\Phi_N,0)\,C^Q_N\,C_T^N\,C_1\,C'$, chosen before any of $t$, $a$, $y$.

**Remark (scale domain and translations).** The archive's count holds for all widths in $(0,\infty)^\kappa$ with no further condition. The factor $\max(1,s_k)^d$ absorbs both $s_k\to0$ and $s_k\to\infty$, as Example 1 shows in one dimension. The stacked application needs positive widths only through the cone, and the cone is used solely for the final absorption into $\prod_it_i^{2bn}$. Outside the cone the count is still valid, but $\max(1,t_i^{-1})^{2bn}$ is unbounded as $t_i\to0$. By the remark on absolute summation in §19.3.3, no bound by $\prod_it_i^{2bn}$ survives there.

The archive's declaration sums over $\Lambda_L^\kappa$ itself and has no translation parameter. In the theorem, uniformity in $\alpha$ costs nothing. Only Step 5 sees the shift, through the cell lemma, and the constant is unchanged. A fixed denominator with arbitrary cosets is therefore harmless. Refining the denominator raises the constant like $L^{D_0}$, in agreement with the $2L+1$ count of §19.3.3.

**Reading the production proof.** [Lean, read] Archive A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The public declaration `GlobalTheory.T.weighted_integral_tuple_lattice_count_bound` forwards to `GlobalTheory.WeightedCount.weighted_count`. Its statement quantifies over the host datum $D$, a finite type $\kappa$ and $L>0$, and asserts the existence of $N$ and $C\ge0$. For every positive width function $s$ it then bounds a sum in the extended nonnegative reals over all of $E^\kappa$. The summand is the indicator of the tuples with every $L\eta_k$ integral, times $(1+R_s(\eta))^{-N}$ with the block norm summed over the family `tauE`. The bound is $C\prod_k\max(1,s_k)^{[E:\mathbb Q]}$. The lattice is therefore $(L^{-1}\mathcal O_E)^\kappa$, the block norm is the sum over the CM-type family `tauE`, and the widths are arbitrary.

The proof proceeds in five steps.

1. `exists_repr_le` supplies $C_0=1+\sum_l\|f_l\|$, where $f_l$ are the coordinate functionals of Mathlib's `canonicalEmbedding.latticeBasis`. It bounds the maximum norm with `canonicalEmbedding.norm_le_iff` and replaces each embedding by a member of `tauE` at the same place, using the surjective half of the place identification.
2. The proof sets $\iota$ to be the basis index of $\mathcal O_E$ and $P=\kappa\times\iota$, and chooses $N=2|P|$ and $C=(1+2C_0L)^{|P|}$ before $s$.
3. It passes to the subtype of supported tuples, with $b_p=1/(C_0Ls_{p_1})$ and the integer vector $z_p=\lfloor c_{p_2}(L\eta_{p_1})\rfloor$. This vector is exact on the support by `repr_int` and `repr_nat_mul`.
4. The weight at order $2|P|$ is dominated pointwise by the product $\prod_p(1+b_p|z_p|)^{-2}$. The proof then checks injectivity, $|\iota|=[E:\mathbb Q]$ (from `RingOfIntegers.rank`), and $1+2/b_p\le(1+2C_0L)\max(1,s_{p_1})$.
5. A final chain of inequalities concludes. It compares termwise, enlarges by `ENNReal.tsum_comp_le_tsum_of_injective`, and factors by `tsum_pi_prod_ennreal`, which inducts on the finite index type through an `Option` decomposition. It then applies `tsum_int_le` to each factor. There `tail_term` is the cell inequality $(1+b(i+1))^{-2}\le b^{-1}\big((1+bi)^{-1}-(1+b(i+1))^{-1}\big)$, `tail_le` telescopes the partial sums to at most $1/b$, and `tsum_int_split` separates $0$, the positive integers and the negative integers.

| Call (actual arguments) | Archive-relative source and lines |
|---|---|
| `absTheta_le_torus`: $K$, then $K'$, then the torus sum at $K'$, then the two constants at the returned $N$ | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsThetaSumSiegelSetLeTorusPower.lean:19–27` |
| `tsum_maj_invPt_torus_le`: $L$ from $K'$, then the stacked count with $X'=X^{\dagger}J$, $Y'=Y^{\dagger}J$, $c$, $L$ | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelTorusTsumMajorantTranslatedRationalPointsL.lean:15–18` |
| `lattice_count_stack`: $ST=1$, block set $\mathrm{Fin}\,r\sqcup\mathrm{Fin}\,r\sqcup\mathrm{Fin}\,m$, widths $(t,t^{-1},1)$, cone exponent $[F:\mathbb Q]\cdot2n$ | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusInverseLatticeCountStackedEigenprojections.lean:16–24` |
| `lattice_count_diag_mul`: $M$ from $T$, then the weighted count at $(\kappa\times\mathrm{Fin}\,n,\,ML)$, then $C_T$; widths $s'(k,j)=s_k$; exponent conversion by $[E:\mathbb Q]=2[F:\mathbb Q]$ | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCountSumBoundOfRationalDiagonalising.lean:18–21,30–33,61–70` |
| Forwarding declaration and producer `weighted_count` | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedIntegralTupleLatticeCountBoundStatement.lean:11–13`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedIntegralTupleLatticeCountBound.lean:15–129` |
| Cells, coordinate bound, cone, exact coordinates | `src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SiegelConeIntegralMatrixLatticeCount.lean:26–101,109–131,135–168,177–190` |
| Product of sums | `src/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TsumPiProdEnnreal.lean:11–39` |
| Cone absorption and its forwarding declaration | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdMaxOnePowLeOnSiegelTorusCone.lean:13–51`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdMaxOnePowLeOnSiegelTorusConeStatement.lean:12–13` |

**Reading boundary.** R3 [Lean, read] covers `weighted_count` and its forwarding declaration, `exists_repr_le`, `repr_int`, `repr_nat_mul`, `tail_term`, `tail_nonneg`, `tail_le`, `tsum_int_split`, `tsum_int_le`, `tsum_pi_prod_ennreal`, `cone_pow_le` and `prod_max_le_prod`. The four consumer bodies keep their R3 reading from §§19.3.3–19.3.5; only their call lines were reread here, to fix the actual arguments.

Several inputs are read at statement level only [Lean]. The place identification `GlobalTheory.CMTypePlaces.mk_tauE_bijective` (`src/Development/AbelianVarietyTheory/Proofs/HeightProofs/CmTypeRestrictRealSubfieldInfinitePlaceBijective.lean:14–15`) is used only through its surjective half, at line 145 of the cell file; §19.3.8 reads its proof. The declaration `GlobalTheory.LevelSeries.mk_tauE_bij` (`src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeCharInfinityEqCoeffMulHalfNormPow.lean:62`) is named in §19.3.4 and has the same statement, but it is not called on this path; §19.3.8 compares the two proofs. The degree identity `finrank_cmField_eq_two_mul_totallyRealSubfield` is used at its interface. So are the Mathlib inputs at the pinned commit: `canonicalEmbedding.latticeBasis`, `canonicalEmbedding.integralBasis_repr_apply`, `canonicalEmbedding.norm_le_iff`, `NumberField.integralBasis_repr_apply`, `RingOfIntegers.rank` and the extended-real summation lemmas. The definition `tauE D τ = D.host.emb (D.eTau τ).1` (`src/Formalism/LocalRingCardinality/DataTheta.lean:491`) is read here, and §19.3.8 reads the host embedding and the CM-type enumeration behind it down to the host structure fields.

The coordinate lemma, the two-sided translated cell lemma, the real-exponent theorem and the two examples are textbook exposition [Expository] in the place model. The archive proves the zero-translation case at $N=2D_0$. The dyadic proof of §19.3.3, the denominator and full-lattice lemmas of §19.3.4, the Schwartz majorant of §19.3.5 and the adelic coordinates of §19.3.6 are cited, not repeated.

### 19.3.8 CM types and the place identification

**Motivation.** Two of the preceding subsections index archimedean coordinates by one finite set. In §19.3.7 the block norm $\|x\|_\tau=\sum_\tau|\tau(x)|$ runs over the family `tauE`, and the coordinate lemma needs this family to represent every archimedean place of $E$. In §19.3.6 the real chart reads one real part and one imaginary part for each member of the family and puts them at the real places of $F$. The chart therefore needs every real place of $F$ to occur exactly once, and every member to send the chosen square root of $-d$ to the same root $i\sqrt d$. In the archive both requirements come from one theorem, `GlobalTheory.CMTypePlaces.mk_tauE_bijective`. It says that sending a member of `tauE` to the infinite place it defines is a bijection. This subsection reads that proof and its direct producers.

The arithmetic is classical. The complex embeddings of a number field come in conjugate pairs, each pair is one complex place, and a CM type picks one member of each pair. The bookkeeping matters for the lattice count. A block contributes $[E:\mathbb Q]$ real dimensions, two for each complex place, and this number is the critical exponent of §§19.3.3 and 19.3.7. Treating both members of a pair as separate complex places would double it.

**Example 1 ($\mathbb Q(i)$).** Take $E=\mathbb Q(i)$, $F=\mathbb Q$, $\delta=i$ and $d=1$, so that $\delta^2=-d$. There are two embeddings, $\iota(i)=i$ and $\bar\iota(i)=-i$, and they form one conjugate pair. Both define the absolute value $x\mapsto|x|$, so $E$ has a single infinite place $w$, and it is complex. The rule "send $\delta$ to $i\sqrt d$" selects $\Phi=\{\iota\}$. The other root $\delta'=-i$ also satisfies $\delta'^2=-1$ and selects $\{\bar\iota\}$. Restricting $w$ to $\mathbb Q$ gives the real place of $\mathbb Q$. The place coordinate is $z=\iota(x)$. On $E_{\mathbb R}=E\otimes_{\mathbb Q}\mathbb R\cong\mathbb C$ the element $a+bi$ has real coordinates $(\operatorname{Re}z,\operatorname{Im}z)=(a,b)$, and the chart of §19.3.6 is $z\mapsto\operatorname{Re}z\otimes1+\operatorname{Im}z\otimes i$. The real dimension is $2=[E:\mathbb Q]$.

Recording both embeddings instead gives the vector $(z,\bar z)\in\mathbb C^2$, in a space of real dimension four. The image of $\mathbb Z[i]$ spans only the real plane $\{(z,\bar z)\}$, and the counting exponent stays two. Put $S_N=\sum_{x\in\mathbb Z[i]}(1+|x|)^{-N}$, the weighted sum of §19.3.7 for one block of width one, and write $x=a+bi$. One has $\max(|a|,|b|)\le|x|\le|a|+|b|$. For $R\ge1$ exactly $4R$ points of $\mathbb Z^2$ have $|a|+|b|=R$, and exactly $8R$ have $\max(|a|,|b|)=R$. With $R(1+R)^{-N}=(1+R)^{1-N}-(1+R)^{-N}$ this gives, for $N>2$,
$$1+4\big(\zeta(N-1)-\zeta(N)\big)\ \le\ S_N\ \le\ 1+8\big(\zeta(N-1)-\zeta(N)\big).$$
The lower bound is the exact $\ell^1$ sum of Example 2 in §19.3.7. At $N=2$ its shells contribute $4R/(1+R)^2\ge1/R$, so $S_2=\infty$. Thus $S_N$ is finite exactly for $N>2$. At $N=3$ the two bounds are approximately $2.772$ and $4.543$. At the archive's exponent for one block, $N=2D_0=4$, they are approximately $1.479$ and $1.958$. Direct summation gives $S_3\approx3.67$ and $S_4\approx1.686$. A count with two independent complex places would predict the threshold $N>4$ and declare $N=4$ critical. [Expository] [DLMF 25.6.1](https://dlmf.nist.gov/25.6.E1) · [MathWorld, Apéry's constant](https://mathworld.wolfram.com/AperysConstant.html)

**Example 2 ($\mathbb Q(\zeta_8)=\mathbb Q(\sqrt2,i)$).** Let $\zeta=e^{2\pi i/8}$. Then $i=\zeta^2$, $\sqrt2=\zeta+\zeta^{-1}$, and $\sqrt{-2}:=\zeta+\zeta^3$ satisfies $(\sqrt{-2})^2=-2$. The four embeddings are $\sigma_k(\zeta)=\zeta^k$ for $k=1,3,5,7$, with the following values.

| $k$ | $\sigma_k(\sqrt2)$ | $\sigma_k(i)$ | $\sigma_k(\sqrt{-2})$ | conjugate embedding |
|---|---|---|---|---|
| $1$ | $\sqrt2$ | $i$ | $i\sqrt2$ | $\sigma_7$ |
| $3$ | $-\sqrt2$ | $-i$ | $i\sqrt2$ | $\sigma_5$ |
| $5$ | $-\sqrt2$ | $i$ | $-i\sqrt2$ | $\sigma_3$ |
| $7$ | $\sqrt2$ | $-i$ | $-i\sqrt2$ | $\sigma_1$ |

Since $\bar\sigma_k=\sigma_{-k}$, the conjugate pairs are $\{\sigma_1,\sigma_7\}$ and $\{\sigma_3,\sigma_5\}$. They define the two complex places $w_+$ and $w_-$ of $E$, which restrict to the two real places $v_\pm(\sqrt2)=\pm\sqrt2$ of $F=\mathbb Q(\sqrt2)$. The root $\delta=i$, with $d=1$, selects $\Phi_i=\{\sigma_1,\sigma_5\}$. The root $\delta=\sqrt{-2}$, with $d=2$, selects $\Phi_{\sqrt{-2}}=\{\sigma_1,\sigma_3\}$. Each chooses one member of each pair, so each maps bijectively onto $\{w_+,w_-\}$; at $w_-$ the two choices differ by complex conjugation. These two CM types and their conjugates are all four ways of choosing one member per pair.

For $x=a+b\sqrt2+(c+e\sqrt2)i$ with real $a,b,c,e$, the coordinates of $\Phi_i$ are
$$z_+=\sigma_1(x)=(a+b\sqrt2)+i(c+e\sqrt2),\qquad z_-=\sigma_5(x)=(a-b\sqrt2)+i(c-e\sqrt2).$$
In the notation of §19.3.6, $x=a_0+a_1\delta$ with $a_0=a+b\sqrt2$ and $a_1=c+e\sqrt2$ in $F_{\mathbb R}$, and $z_\pm=(a_0)_{v_\pm}+i(a_1)_{v_\pm}$. The real-linear map $(a,b,c,e)\mapsto(\operatorname{Re}z_+,\operatorname{Im}z_+,\operatorname{Re}z_-,\operatorname{Im}z_-)$ has determinant of absolute value $(2\sqrt2)^2=8$, so $E_{\mathbb R}\cong\mathbb C^{\Phi_i}$ has real dimension $4=[E:\mathbb Q]$. With $\delta=\sqrt{-2}$ the chart writes $x=a_0+a_1'\sqrt{-2}$ with $a_1'=e+\tfrac c2\sqrt2$. At $v_-$ it reads $(a_0)_{v_-}+i\sqrt2\,(a_1')_{v_-}=(a-b\sqrt2)-i(c-e\sqrt2)=\sigma_3(x)=\overline{z_-}$. The moduli, and hence the weights, agree, but the imaginary parts read at $w_-$ have opposite signs. Using the chart of $\Phi_i$ for one factor and the chart of $\Phi_{\sqrt{-2}}$ for another is therefore an instance of the separately chosen identifications that §19.3.6 shows to break the algebraic identities over $\mathbb Q(i)$.

All four embeddings together send $E_{\mathbb R}$ onto the real subspace $\{(z_1,z_3,z_5,z_7):z_7=\bar z_1,\ z_5=\bar z_3\}$ of $\mathbb C^4$. It has real dimension four, not eight. One block therefore has $D_0=4$, and the lattice sums of §19.3.7 over $\mathbb Z[\zeta]$ converge exactly for $N>4$; four independent complex places would give $8$. Dropping a pair is fatal. §19.3.4 kept only $\sigma_1$ and found integers $(\sqrt2-1)^j$ that tend to zero at $w_+$, while $|\sigma_3((\sqrt2-1)^j)|=(\sqrt2+1)^j$. A family that represents $w_+$ twice, such as $(\sigma_1,\sigma_7,\sigma_5)$, still dominates every embedding. It breaks the norm formula, however: $|\sigma_1(x)\sigma_7(x)\sigma_5(x)|^2=|N_{E/\mathbb Q}(x)|\,|\sigma_1(x)|^2$. [Expository]

**Definitions.** In this subsection $d$ is the positive rational of §19.3.6, and the degree, written $d$ in §19.3.7, is written $[E:\mathbb Q]$. Let $E$ be a number field and let $c$ be complex conjugation. For an embedding $\psi:E\to\mathbb C$ write $\bar\psi=c\circ\psi$ and $w_\psi(x)=|\psi(x)|$. The set $V_\infty(E)$ of infinite places consists of the absolute values $w_\psi$. Each $\psi$ extends uniquely to a real-linear ring map $E_{\mathbb R}\to\mathbb C$, still written $\psi$, and $\bar\psi$ extends to $c\circ\psi$. Hence $\|x\|_w=|\psi(x)|$, for $x\in E_{\mathbb R}$ and any $\psi$ with $w_\psi=w$, does not depend on the choice of $\psi$. A *CM type* is a subset $\Phi\subset\operatorname{Hom}(E,\mathbb C)$ with $\operatorname{Hom}(E,\mathbb C)=\Phi\sqcup\bar\Phi$. For $\delta\in E$ with $\delta^2=-d$ and rational $d>0$ put
$$\Phi_\delta=\{\psi\in\operatorname{Hom}(E,\mathbb C):\psi(\delta)=i\sqrt d\}.$$
This is the archive's `HostRaw.cmType`, with $\delta$ the field `sqd`. In the archive $d$ is a prime with $d\equiv7\pmod{16}$ (`HostHyp`); only $d>0$ is used below. For a finite set $\mathcal T$ and a map $t\mapsto\tau_t$ into $\operatorname{Hom}(E,\mathbb C)$ put
$$\mathbf z_{\mathcal T}(x)=(\tau_t(x))_{t\in\mathcal T}\in\mathbb C^{\mathcal T},\qquad \|x\|_{\mathcal T}=\sum_{t\in\mathcal T}|\tau_t(x)|\qquad(x\in E_{\mathbb R}).$$
The canonical embedding $j(x)=(\psi(x))_{\psi}\in\mathbb C^{\operatorname{Hom}(E,\mathbb C)}$ carries the maximum norm, as in Mathlib's `canonicalEmbedding`. [Milne, *Complex Multiplication*, Definition 1.8, p. 11](https://www.jmilne.org/math/CourseNotes/CM.pdf)

The archive's host data enter as hypotheses [Lean]:

- (H1) $E$ is Galois over $\mathbb Q$ (the field `galois`), and $g\mapsto\sigma_g$ is a group isomorphism from a finite group $G$ onto $\operatorname{Aut}(E/\mathbb Q)$. It is `sigmaOf`, the inverse of the field `gal`, and $G$ is the group `GG`.
- (H2) $\delta^2=-d$ and $d>0$. These are `sqd_sq` and the second conjunct `4 * R.t * R.r + 1 < d` of `qd_big`, where `R.t` and `R.r` are parameters of the archive's `Ranks` (`src/Formalism/LocalRingCardinality/Params.lean:9,32`), not the torus variables $t_i$ or the Witt rank $r$ of §§19.3.1–19.3.7.
- (H3) A homomorphism $\chi:G\to\{\pm1\}$ satisfies $\sigma_g(\delta)=\chi(g)\delta$. This is `gal_sqd`, with $\chi$ the sign `chD`.
- (H4) An embedding $\varphi_0$ satisfies $\varphi_0(\delta)=i\sqrt d$. This is `φ₀_mem`.
- (H5) $\Psi=\ker\chi$, which is `Frame.Psi`, and $e:\mathcal T\to\Psi$ is an equivalence, the field `eTau`.

The archive then defines $\operatorname{emb}(g)=\varphi_0\circ\sigma_g$ (`Host.emb`) and $\tau_t=\operatorname{emb}(e(t))$ (`tauE`).

**Lemma (conjugate pairing).** Let $\delta\in E$ satisfy $\delta^2=-d$ with $d>0$. For every embedding $\psi$ one has $\psi(\delta)\in\{i\sqrt d,-i\sqrt d\}$ and $\bar\psi(\delta)=-\psi(\delta)$. Hence $\psi\ne\bar\psi$, exactly one of $\psi,\bar\psi$ lies in $\Phi_\delta$, and $\Phi_\delta$ is a CM type with $|\Phi_\delta|=[E:\mathbb Q]/2$. In particular $E$ has no real embedding.

*Proof.* We have $\psi(\delta)^2=\psi(\delta^2)=-d$. The only complex numbers with square $-d$ are $\pm i\sqrt d$, since $z^2+d=(z-i\sqrt d)(z+i\sqrt d)$. Complex conjugation fixes $\sqrt d$ and sends $i$ to $-i$, so $\bar\psi(\delta)=\overline{\psi(\delta)}=-\psi(\delta)$. As $\sqrt d\ne0$, the two values differ. So $\psi\ne\bar\psi$, and exactly one of them sends $\delta$ to $i\sqrt d$. The involution $\psi\mapsto\bar\psi$ has no fixed point and exchanges $\Phi_\delta$ with its complement. This gives the disjoint decomposition and $|\Phi_\delta|=|\operatorname{Hom}(E,\mathbb C)|/2=[E:\mathbb Q]/2$. A real embedding would satisfy $\psi=\bar\psi$. $\square$

**Lemma (place identification for a CM type).** Let $\Phi$ be a CM type of $E$. Then $\pi:\Phi\to V_\infty(E)$, $\psi\mapsto w_\psi$, is a bijection. Its inverse $\nu$ sends a place $w$ to the unique member of $\Phi$ among the embeddings that define $w$. Explicitly, if $\varphi$ is any embedding with $w_\varphi=w$, then $\nu(w)=\varphi$ when $\varphi\in\Phi$ and $\nu(w)=\bar\varphi$ otherwise.

*Proof.* We use the classical fact that $w_\varphi=w_\psi$ holds exactly when $\psi\in\{\varphi,\bar\varphi\}$; in Mathlib this is `InfinitePlace.mk_eq_iff`. The direction "if" is $|\bar z|=|z|$.

*Well defined.* For any one embedding $\varphi$ defining $w$, the embeddings defining $w$ form the set $\{\varphi,\bar\varphi\}$. A CM type contains exactly one element of each conjugate pair, so this set meets $\Phi$ in one element. The displayed rule picks that element, whichever defining embedding we start from.

*Injective.* If $w_\psi=w_{\psi'}$ with $\psi,\psi'\in\Phi$, then $\psi'\in\{\psi,\bar\psi\}$. Since $\bar\psi\notin\Phi$, we get $\psi'=\psi$.

*Surjective.* Every place is $w_\varphi$ for some $\varphi$. One of $\varphi,\bar\varphi$ lies in $\Phi$, and both define $w_\varphi$.

The two constructions are mutually inverse: $w_{\nu(w)}=w$ because $\nu(w)$ defines $w$, and $\nu(w_\psi)=\psi$ for $\psi\in\Phi$ by uniqueness. $\square$ [Sutherland, Lecture 13, Corollary 13.7 and Definition 13.8, p. 3](https://math.mit.edu/classes/18.785/2021fa/LectureNotes13.pdf)

When $E$ contains an element $\delta$ as in the pairing lemma, every place of $E$ is therefore complex and $|V_\infty(E)|=[E:\mathbb Q]/2$. The place $w$ comes with the complex coordinate $x\mapsto\nu(w)(x)$. Mathlib's `InfinitePlace.embedding w` is an arbitrary choice of defining embedding, so it equals $\nu(w)$ or $\overline{\nu(w)}$. The archive's proof below tests which case occurs.

**Lemma (the archive's enumeration of $\Phi_\delta$).** Assume (H1)–(H5). Then $g\mapsto\operatorname{emb}(g)$ is a bijection $G\to\operatorname{Hom}(E,\mathbb C)$, and $\operatorname{emb}(g)\in\Phi_\delta$ if and only if $g\in\Psi$. Consequently $t\mapsto\tau_t$ is a bijection $\mathcal T\to\Phi_\delta$.

*Proof.* If $\varphi_0\circ\sigma=\varphi_0\circ\sigma'$, then $\sigma=\sigma'$, because $\varphi_0$ is injective. A Galois extension has $|\operatorname{Aut}(E/\mathbb Q)|=[E:\mathbb Q]=|\operatorname{Hom}(E,\mathbb C)|$. So $\sigma\mapsto\varphi_0\circ\sigma$ is bijective, and so is its composite with $g\mapsto\sigma_g$. Next, $\operatorname{emb}(g)(\delta)=\varphi_0(\chi(g)\delta)=\chi(g)\,i\sqrt d$. Since $i\sqrt d\ne-i\sqrt d$, this equals $i\sqrt d$ exactly when $\chi(g)=1$, that is, when $g\in\Psi$. Hence $\operatorname{emb}$ restricts to a bijection $\Psi\to\Phi_\delta$, and composing with $e$ proves the last claim. $\square$

Under $g\mapsto\sigma_g$ the subgroup $\Psi$ is $\operatorname{Gal}(E/K)$ for the imaginary quadratic field $K=\mathbb Q(\delta)$, the archive's `HostRaw.K`, because $\sigma_g$ fixes $\delta$ exactly when $\chi(g)=1$. Hence $\Phi_\delta=\{\psi:\psi|_K=\varphi_0|_K\}$. The archive's CM type is the extension to $E$ of the CM type $\{\varphi_0|_K\}$ of $K$, in Milne's construction $\Phi=\{\varphi:\varphi|_{E_0}\in\Phi_0\}$. When $E\ne K$, the proper CM subfield $K$ witnesses that $(E,\Phi_\delta)$ is not primitive in Milne's sense. The archive's hosts have $[E:\mathbb Q]=4\,\mathrm{ord}\ge4$, by the `HostDer` field `finrank_E`, so this is always the case. Milne's Exercise 1.11, which he attributes to Shimura and Taniyama, uses the same selection $\operatorname{Im}\varphi(\alpha)>0$ for $E=F[\alpha]$ with $\alpha^2\in F$ totally negative. For $\alpha=\delta$ its primitivity condition (a), $F[\alpha]=\mathbb Q[\alpha]$, says $E=K$. [Paper] [Milne, *Complex Multiplication*, pp. 11–12](https://www.jmilne.org/math/CourseNotes/CM.pdf)

**Theorem (CM-type place identification).** Assume (H1)–(H5).

1. The map $t\mapsto w_{\tau_t}$ is a bijection $\mathcal T\to V_\infty(E)$. This is `mk_tauE_bijective`.
2. Assume moreover that $E$ is a CM field with maximal totally real subfield $F$. Then restriction $w\mapsto w|_F$ is a bijection $V_\infty(E)\to V_\infty(F)$. The map $t\mapsto v_t:=w_{\tau_t|_F}=w_{\tau_t}|_F$ is a bijection $\mathcal T\to V_\infty(F)$. This is `places_bijective`.
3. The coordinate map $\mathbf z_{\mathcal T}:E_{\mathbb R}\to\mathbb C^{\mathcal T}$ is a real-linear isomorphism, and $|\mathbf z_{\mathcal T}(x)_t|=\|x\|_{w_{\tau_t}}$. Equivalently, $x\mapsto(\nu(w)(x))_{w\in V_\infty(E)}$ identifies $E_{\mathbb R}$ with a product of one complex factor per place. Consequently $[E:\mathbb Q]=2|\mathcal T|$, and for every $x\in E_{\mathbb R}$
$$\|j(x)\|_\infty\ \le\ \|x\|_{\mathcal T}\ \le\ |\mathcal T|\,\|j(x)\|_\infty .$$
The first inequality uses only the surjectivity in (1).
4. Under (2), $E=F\oplus F\delta$ and $E_{\mathbb R}=F_{\mathbb R}\oplus F_{\mathbb R}\delta$. For $a_0,a_1\in F_{\mathbb R}$,
$$\tau_t(a_0+a_1\delta)=(a_0)_{v_t}+i\sqrt d\,(a_1)_{v_t},$$
where $a_v$ denotes the real coordinate of $a$ at $v$. Let $\rho:\mathbb R^{\mathcal T}\to F_{\mathbb R}$ put $y_t$ at the place $v_t$. Then $\sigma(z)=\rho(\operatorname{Re}z)+\rho(\operatorname{Im}z/\sqrt d)\,\delta$ is the inverse of $\mathbf z_{\mathcal T}$. At one matrix entry, with zero finite component, this is the inverse chart of §19.3.6.
5. For blocks indexed by $\kappa$ and widths $s\in(0,\infty)^\kappa$, the weight of §19.3.7 is
$$R_s(\eta)=\sum_{k\in\kappa}\frac{\|\eta_k\|_{\mathcal T}}{s_k}=\sum_{k\in\kappa}\ \sum_{w\in V_\infty(E)}\frac{\|\eta_k\|_w}{s_k},$$
with each complex place counted once. The total real dimension of $E_{\mathbb R}^\kappa$ is $D_0=[E:\mathbb Q]\,|\kappa|=2|\mathcal T|\,|\kappa|$.

*Proof.* (1) By the pairing lemma, $\Phi_\delta$ is a CM type. Compose the bijection $\mathcal T\to\Phi_\delta$ of the enumeration lemma with the bijection $\pi$ of the place lemma.

(2) For $w=w_\psi$ the restriction is $w|_F=w_{\psi|_F}$, so $w_{\tau_t}|_F=w_{\tau_t|_F}$. The field $F$ is totally real, so its places correspond one-to-one to its $[F:\mathbb Q]=[E:\mathbb Q]/2$ embeddings. By (1) and the pairing lemma, $|V_\infty(E)|=|\mathcal T|=[E:\mathbb Q]/2$ as well. Every embedding of $F$ extends to $E$, because $E/F$ is finite and separable and $\mathbb C$ is algebraically closed. So restriction is surjective, and a surjection between finite sets of equal size is bijective. Compose with (1).

(3) The map is real-linear. Suppose $\mathbf z_{\mathcal T}(x)=0$. Then also $\bar\tau_t(x)=\overline{\tau_t(x)}=0$ for every $t$. By the two lemmas, $\{\tau_t\}\cup\{\bar\tau_t\}=\Phi_\delta\sqcup\bar\Phi_\delta$ is all of $\operatorname{Hom}(E,\mathbb C)$, so $j(x)=0$. The map $j$ is injective on $E_{\mathbb R}$. Indeed, for a $\mathbb Q$-basis $(\omega_l)$ of $E$ the square matrix $(\psi(\omega_l))$ has squared determinant equal to the discriminant of the basis, so it is invertible. Hence the vectors $j(\omega_l)$ are linearly independent over $\mathbb C$, and a fortiori over $\mathbb R$. So $x=0$. Both sides have real dimension $[E:\mathbb Q]=2|\mathcal T|$, hence $\mathbf z_{\mathcal T}$ is an isomorphism. The identity $|\mathbf z_{\mathcal T}(x)_t|=\|x\|_{w_{\tau_t}}$ is the definition of $\|\cdot\|_w$, and the reformulation through $\nu$ reindexes the coordinates along (1).

For the inequalities let $\psi$ be any embedding. By the surjectivity in (1) there is $t$ with $w_{\tau_t}=w_\psi$. Then $\psi\in\{\tau_t,\bar\tau_t\}$, so $|\psi(x)|=|\tau_t(x)|\le\|x\|_{\mathcal T}$; now maximize over $\psi$. The second inequality holds termwise.

(4) If $\delta$ lay in $F$, then $\psi(\delta)$ would be real for every embedding, since $F$ is totally real. This contradicts the pairing lemma. As $[E:F]=2$, the elements $1,\delta$ form an $F$-basis of $E$, and tensoring with $\mathbb R$ over $\mathbb Q$ gives the decomposition of $E_{\mathbb R}$. The restriction of $\tau_t$ to $F$ is the real embedding defining $v_t$. Its real-linear extension to $F_{\mathbb R}\cong\mathbb R^{V_\infty(F)}$ reads the coordinate at $v_t$. Multiplicativity and $\tau_t(\delta)=i\sqrt d$ give the displayed formula. The map $\rho$ is well defined and bijective because $t\mapsto v_t$ is a bijection, by (2). Then $\tau_t(\sigma(z))=\operatorname{Re}z_t+i\sqrt d\cdot\operatorname{Im}z_t/\sqrt d=z_t$. So $\sigma$ is a right inverse of the isomorphism $\mathbf z_{\mathcal T}$, hence its inverse.

(5) Reindex the inner sum along the bijection (1) and use (3). The dimension count is (3) applied blockwise. $\square$

Item (3) is Milne's isomorphism $E\otimes_{\mathbb Q}\mathbb R\to\prod_{\rho:F\to\mathbb R}\mathbb C$ for the CM type $\Phi_\delta$, and the conjugation constraint in its proof is Sutherland's description of $K_{\mathbb R}$ inside $K_{\mathbb C}$. [Milne, *Complex Multiplication*, (3), p. 11](https://www.jmilne.org/math/CourseNotes/CM.pdf) · [Sutherland, Lecture 14, pp. 3–4](https://math.mit.edu/classes/18.785/2021fa/LectureNotes14.pdf)

In the place model, (1) and (2) are the archive's `mk_tauE_bijective` and `places_bijective`. Items (3)–(5) are the uses made of them in §§19.3.6–19.3.7. The chart of §19.3.6 has three hypotheses. The enumeration lemma gives the value $\tau(\delta)=i\sqrt d$, which the archive proves separately as `tauE_sqrtMinusD`. Item (2) gives the bijective enumeration of the real places of $F$. The third hypothesis, that $\theta_\tau(a\otimes1)$ is the real coordinate of $a$, comes from `IsInfFam` through `hom_tmul` and `ext_eq_ofReal` and stays at its interface. In the archive's proof of (1) the link between $\Psi$ and $\delta$, which (H3) and (H5) provide here, enters only through the structure field `der.cmType.2.2`, applied by `factEmb` to $\varphi_0$. The archive's lemmas `galE_mem_Psi_iff` and `tauE_sqrtMinusD` derive the same link from `gal_sqd`, as in the enumeration proof above. [Lean, read] for (1)–(2) at the cited bodies; the rest of the theorem is textbook exposition [Expository] in the place model.

**Corollary (the step of §19.3.7 that consumes the identification).** In `exists_repr_le` the archive fixes $y\in E$ and an arbitrary embedding $\varphi$. It applies the surjective half of (1) to the place $w_\varphi$ and obtains $t$ with $w_{\tau_t}=w_\varphi$, hence $|\varphi(y)|=|\tau_t(y)|\le\|y\|_{\mathcal T}$. Through `canonicalEmbedding.norm_le_iff` this is the first inequality of (3) on $E$. The coordinate functionals $f_l$ of the lattice basis then give $\sum_l|c_l(y)|\le C_0\|y\|_{\mathcal T}$ with $C_0=1+\sum_l\|f_l\|$. This is the coordinate-domination lemma of §19.3.7, and through it the unit-cell count and the stacked torus bound of §19.3.3. Injectivity is never used there. A family that represented some place twice would only enlarge the block norm, and the domination and the count would remain valid. [Lean, read]

**Remark (counting every embedding as a complex place doubles the exponent).** Mathlib's canonical embedding lands in $\mathbb C^{\operatorname{Hom}(E,\mathbb C)}$, a space of real dimension $2[E:\mathbb Q]$, and `latticeBasis` is a complex basis of that space. The lattice $\mathcal O_E$ has rank $[E:\mathbb Q]$, however. Its image lies in the real subspace $\{z:z_{\bar\psi}=\overline{z_\psi}\ \text{for all}\ \psi\}$, of real dimension $[E:\mathbb Q]$; this is Mathlib's `canonicalEmbedding.conj_apply`. If each embedding were counted as an independent complex place, a block would be assigned real dimension $2[E:\mathbb Q]$. In the theorem of §19.3.7 this replaces $D_0=[E:\mathbb Q]|\kappa|$ by $2D_0$, the threshold $N>D_0$ by $N>2D_0$, and the width factor $\max(1,s_k)^{[E:\mathbb Q]}$ by its square. In the stacked count, $D_0=2bn(2r+m)$ would become $4bn(2r+m)$. The archive's exponent $N=2D_0=4bn(2r+m)$ would then sit exactly at the new threshold, where the product bound is infinite.

The torus power would become $\prod_it_i^{4bn}$, while the modulus $\delta(u)=\prod_iu_i^{2b(m-2i-1)}$ of §19.3.1 belongs to the group and would not change. The prefix sums of the cone exponents would become $2bj(2n-m+j)$, so the cone estimate would need $2n+r<m$ in place of $n+r<m$. In the opening example of §19.3, with $m=6$ and $r=2$, this would leave only $n=1$, whereas the archive's guard admits $n=1,2,3$.

The archive avoids the doubling by construction. The exponent is $2|P|$ with $|P|=|\kappa|\cdot|\iota|$, and $|\iota|=[E:\mathbb Q]$ is the rank of $\mathcal O_E$ (`RingOfIntegers.rank`). The place identification enters only through the norm inequality in (3), where a doubled family would change constants and nothing else. [Expository]

**Remark (which half each consumer uses).** The three consumers read in this chapter use the identification differently.

| Consumer | Declaration it calls | Half used | Reason |
|---|---|---|---|
| `exists_repr_le` (§19.3.7) | `CMTypePlaces.mk_tauE_bijective` | surjective | every embedding is dominated at its own place |
| `exists_real_chart_general`, through `exists_inverse_chart` (§19.3.6) | `CMTypePlaces.places_bijective` | both | `Equiv.ofBijective` puts one coordinate at each real place of $F$; surjectivity gives the zero kernel |
| `inf_eq_mul_normPow` (Hecke character at infinity) | `LevelSeries.mk_tauE_bij` | both | the norm formula $\prod_t\lvert\tau_t(a)\rvert^2=\lvert N_{E/\mathbb Q}(a)\rvert$ needs each complex place exactly once |

The pinned tarball has further call sites, which we did not read. Outside its own file `mk_tauE_bijective` is called on 11 lines in 9 files, one of them line 145 of the cell file. `places_bijective` is called on 37 lines in 30 files besides its forwarding declaration, and `LevelSeries.mk_tauE_bij` on 4 lines in 3 files. [Lean, read] for the three rows; the counts come from a text scan.

**Remark (two proofs of one statement).** `GlobalTheory.LevelSeries.mk_tauE_bij` has the same statement as `mk_tauE_bijective` but a separate proof, and the path of §19.3.7 does not call it. Its injectivity uses `conjugate_tauE_ne_tauE`, which compares imaginary parts at `sqrtMinusD` through `tauE_sqrtMinusD` and takes $d>0$ from the primality of $d$ in `HostHyp` rather than from `qd_big`. Its surjectivity `CharInfPlace.exists_mk_tauE` works in the group. If $g\notin\Psi$, then $gc\in\Psi$ for the conjugation element $c$ (`Frame.cc`), and `conjugate_emb` identifies $\overline{\operatorname{emb}(g)}$ with $\operatorname{emb}(gc)$. The version in `CMTypePlaces` squares the value at $\delta$ instead. Both start from `factEmb`. [Lean, read]

**Reading the production proof.** [Lean, read] Archive A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The theorem `GlobalTheory.CMTypePlaces.mk_tauE_bijective` takes `factEmb D.R D.host` apart into the bijectivity `hb` of `D.host.emb` and the membership equivalence `hm`. It then records `sqd_sq`, the inequality $0\le d$, and the identity `hmem` that every `tauE D τ` sends `sqd` to $i\sqrt d$, obtained from `hm` and the membership proof carried by `D.eTau τ`. Positivity $0<d$ comes from `qd_big`, hence $\sqrt d\ne0$, and `hconj` computes $\overline{i\sqrt d}=-i\sqrt d$. The auxiliary statement `hsurj` says that an embedding sending `sqd` to $i\sqrt d$ is some `tauE D τ`. Its proof writes the embedding as `emb g` by `hb.2`, deduces $g\in\Psi$ by `hm`, and takes the preimage under `eTau`.

For injectivity, `InfinitePlace.mk_eq_iff` gives equality or conjugacy of the two embeddings. Equality returns $\tau=\tau'$ through `hb.1` and the injectivity of `eTau`. Conjugacy, evaluated at `sqd`, gives $-i\sqrt d=i\sqrt d$; `linear_combination` turns this into $i\sqrt d=0$, contradicting $i\ne0$ and $\sqrt d\ne0$. For surjectivity, the proof squares `w.embedding sqd` using `map_pow`, `sqd_sq`, $i^2=-1$ and `Real.sq_sqrt`, and splits by `sq_eq_sq_iff_eq_or_eq_neg`. The sign $+$ gives `tauE D τ = w.embedding` and closes with `mk_embedding`. The sign $-$ applies `hsurj` to the conjugate embedding and closes with `mk_conjugate_eq`.

`places_bijective` installs the instance `isCMField_hostE` and composes Mathlib's `IsCMField.equivInfinitePlace`, the restriction of places to the maximal real subfield, with `mk_tauE_bijective`. The composite agrees with the stated function by unfolding the restriction. Mathlib builds `equivInfinitePlace` by `Equiv.ofBijective` from `comap_surjective` and the equality of place counts, which is the argument of (2). `factEmb` obtains bijectivity from `HostRaw.hostEmb`, which proves injectivity from that of $\varphi_0$ and equal cardinalities from `IsGalois.card_aut_eq_finrank` and `NumberField.Embeddings.card`. It composes with the bijective `gal.symm`. Membership is `der.cmType.2.2` applied to $\varphi_0$, `φ₀_mem` and `sigmaOf g`, rewritten by `gal (sigmaOf g) = g`.

| Role | Archive-relative source and lines |
|---|---|
| Place identification and its restriction to $F$ | `src/Development/AbelianVarietyTheory/Proofs/HeightProofs/CmTypeRestrictRealSubfieldInfinitePlaceBijective.lean:14–55,57–60` |
| Public forwarding declaration of the restricted form | `src/Development/AbelianVarietyTheory/Proofs/HeightProofs/CmTypeRestrictRealSubfieldInfinitePlaceBijectiveStatement.lean:9–10` |
| Enumeration of embeddings and the host fields it uses | `src/Formalism/LocalRingCardinality/RankBoundMonotoneInDimension.lean:516–522`, `src/Formalism/LocalRingCardinality/DataHost.lean:39,54,61–62,117–122,147,186–187`, `src/Formalism/LocalRingCardinality/RhoDetPrimeEqMuTildeMulChiPow.lean:76–89` |
| Raw host, derived properties and the sign test | `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ConjEMemHostFIff.lean:12–31,58–66,87–96,172–182,198,202–224`, `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/HostFacts.lean:240,254–266`, `src/Formalism/FrobeniusOrbits/Statement.lean:13–14` |
| Sign character, conjugation element and $\Psi$ | `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ZsmulGeneratorEqZeroOfProjection.lean:102,106,112–116` |
| The family `tauE` and the value at `sqrtMinusD` | `src/Formalism/LocalRingCardinality/DataTheta.lean:491`, `src/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasSign.lean:10–26` |
| The second proof and its consumer | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeCharInfinityEqCoeffMulHalfNormPow.lean:51–70,83–87`, `src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMkTauE.lean:72–92`, `src/Formalism/LocalToGlobal/LatticeGeometry/CmTypeMeetsConjugatePair.lean:10–33`, `src/Formalism/LocalRingCardinality/DataDIV.lean:365–366` |
| Consumers in §§19.3.6–19.3.7 | `src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SiegelConeIntegralMatrixLatticeCount.lean:142–152`, `src/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsInverseChart.lean:15–18`, `src/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsRealChartInfiniteAdelesCmType.lean:15–37,45–55` |
| Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474` | `Mathlib/NumberTheory/NumberField/InfinitePlace/Basic.lean:99–110,144`, `Mathlib/NumberTheory/NumberField/InfinitePlace/Embeddings.lean:61,192,205`, `Mathlib/NumberTheory/NumberField/CMField.lean:71–73,89–104`, `Mathlib/NumberTheory/NumberField/CanonicalEmbedding/Basic.lean:65–67,80–81,112` |

**Reading boundary.** R3 [Lean, read] covers `mk_tauE_bijective`, `places_bijective` and its forwarding declaration `GlobalTheory.T.cmType_restrict_realSubfield_infinitePlace_bijective`, `factEmb`, `HostRaw.hostEmb`, `HostRaw.conj_sqd` and `HostRaw.gal_conj`. It covers the definitions of `tauE`, `Host.emb`, `sigmaOf`, `sqrtMinusD`, `HostRaw.cmType`, `HostRaw.K`, `FactEmb`, `chD`, `cc` and `Psi`, and the lemmas `galE_mem_Psi_iff`, `sqd_ne_zero`, `HostAx.conjE_apply`, `sigmaOf_sqrtMinusD` and `tauE_sqrtMinusD`. It also covers the second proof `LevelSeries.mk_tauE_bij` with `conjugate_tauE_ne_tauE` and `mk_tauE_complex`, the bodies of `CharInfPlace.exists_mk_tauE` and `conjugate_emb`, and the helpers `exists_tauEmb_iff`, `mem_Psi_iff_mul_cc_notMem` and `emb_mul_cc_comp` with the definition `DV.tauEmb`. The consumer bodies keep their reading levels from §§19.3.6–19.3.7; only their call lines were reread.

Several inputs stay at statement level [Lean]. The host properties are fields of structures, not theorems: `der : HostDer`, in particular `der.cmType`, `der.conj_iff` and `der.cm`, which gives `isCMField_hostE`, together with `φ₀_mem`, `qd_big`, `hyp`, `sqd_sq`, `gal_sqd`, `gal`, `galois` and `eTau`. The proposition `DerOfRaw`, which would derive the `HostDer` properties from the raw host, is defined but neither proved nor used under that name; its content is the theorem `HostRaw.der`, and §19.3.9 reads it together with the producers of `cm`, `conj_iff`, `finrank_E` and `cmType`. For the present subsection these fields are inputs. The lemma `IsCMField.complexEmbedding_complexConj` used by `conjugate_emb` stays at statement level. From Mathlib at the pinned commit we read the definitions of `IsCMField`, `equivInfinitePlace` and `InfinitePlace.embedding` and the short proofs of `mk_embedding`, `mk_conjugate_eq` and `canonicalEmbedding.conj_apply`. `InfinitePlace.mk_eq_iff`, proved through `Complex.uniformContinuous_ringHom_eq_id_or_conj`, is used at statement level, as are `comap_surjective`, `card_infinitePlace_eq_card_infinitePlace`, `canonicalEmbedding.norm_le_iff`, `NumberField.Embeddings.card` and `IsGalois.card_aut_eq_finrank`. The degree identity `finrank_cmField_eq_two_mul_totallyRealSubfield` is not needed here and stays at its interface in §19.3.7. The two examples are not archive hosts. They, the place-model theorem and the doubling remark are textbook exposition [Expository]. The weighted count of §19.3.7, the Schwartz supply of §19.3.5 and the adelic charts of §19.3.6 are cited, not repeated.

### 19.3.9 The host fields: raw data, derived properties and their producers

**Motivation.** §19.3.8 took the host properties as hypotheses. Its enumeration lemma used the membership rule of `der.cmType`, its chart used the CM property `der.cm`, and its conjugation computations used `der.conj_iff`. In the archive these are fields of the proposition-valued structure `HostDer`, attached to a raw host `HostRaw` through `HostAx`. The reading boundary of §19.3.8 stated that the archive defines the proposition `DerOfRaw` without proving or using it, and left the construction of the fields [Open]. This subsection locates the fields' producers. The archive proves a theorem `HostRaw.der` that yields `HostDer H` for every raw host `H`, assembles `HostAx` from it, and calls that assembly on the main host supply. The proposition `DerOfRaw` is the universally quantified form of this theorem and is indeed never mentioned again; its content is proved.

The mathematical question behind the fields is where complex conjugation comes from. A raw host records a square root $\delta$ of $-d$ and a sign character $\chi$ on the Galois group with $\sigma(\delta)=\chi(\sigma)\delta$. The sign tells which automorphisms negate $\delta$. It does not say which one of them is complex conjugation under every embedding, and in general several automorphisms negate $\delta$. The raw host answers this with a second datum: an embedding of $E$ into a cyclotomic field and an Artin map under which the residue $-1$ goes to a fixed element `cc` of the frame group. Since $-1$ acts on every root of unity as complex conjugation under every embedding, the automorphism $\sigma_{\mathrm{cc}}$ is complex conjugation under every embedding. Everything in `HostDer` that §19.3 uses follows from this one fact together with the sign relation and the degree count.

**Example 1 ($\mathbb Q(i)$ as a model instance).** Take $E=\mathbb Q(i)$, which is the cyclotomic field $\mathbb Q(\zeta_4)$. The Galois group is $\{1,\sigma_3\}$ with $\sigma_3(i)=i^3=-i$, and the Artin map $(\mathbb Z/4)^\times\to\operatorname{Gal}(E/\mathbb Q)$ sends $u$ to $\sigma_u$. Put $\delta=i$, $d=1$, so $\delta^2=-d$, and $\chi(1)=1$, $\chi(\sigma_3)=-1$. The element $-1\in(\mathbb Z/4)^\times$ is $3$, so $\sigma_{\mathrm{cc}}=\sigma_3$ and $\Psi=\ker\chi=\{1\}$. The derived fields read as follows. Under both embeddings $\iota,\bar\iota$ one has $\psi(\sigma_3x)=\overline{\psi(x)}$, which is `conj_apply`, and $\sigma_3$ is the only automorphism with this property, which is `conj_iff`. The field is totally complex and $\sigma_3$ is its unique complex conjugation, so $E$ is CM with maximal real subfield $F=\mathbb Q$, and $x\in F$ exactly when $\sigma_3x=x$. The set $\Phi_\delta=\{\psi:\psi(i)=i\}=\{\iota\}$ has complement $\{\bar\iota\}=\{\bar\psi:\psi\in\Phi_\delta\}$, has one element, which is $[E:\mathbb Q]/2$, and $\iota\circ\sigma\in\Phi_\delta$ exactly when $\sigma\in\Psi$. These are the three clauses of `cmType`. The instance is not an archive host. The archive requires $d$ prime with $d\equiv7\pmod{16}$ and $[E:\mathbb Q]=4\,\mathrm{ord}$, while here $d=1$ and $[E:\mathbb Q]=2$. [Expository]

**Example 2 ($\mathbb Q(\zeta_8)$, two raw hosts on one field).** Let $\zeta=e^{2\pi i/8}$ and $E=\mathbb Q(\zeta)$, with the embeddings $\sigma_k(\zeta)=\zeta^k$ of §19.3.8, $k\in(\mathbb Z/8)^\times=\{1,3,5,7\}$. The Artin map is $u\mapsto\sigma_u$ and $-1\equiv7$, so $\sigma_{\mathrm{cc}}=\sigma_7$. Indeed $\sigma_7(\zeta)=\zeta^{-1}=\bar\zeta$, and $\sigma_k(\sigma_7x)=\sigma_{7k}(x)=\sigma_{-k}(x)=\overline{\sigma_k(x)}$ for every $k$, which is `conj_apply`. The fixed field of $\sigma_7$ is $\mathbb Q(\zeta+\zeta^{-1})=\mathbb Q(\sqrt2)$, totally real, and $[E:F]=2$. [Milne, *Algebraic Number Theory* v3.08, pp. 101–102](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

Two different raw hosts live on this field. For $\delta=i=\zeta^2$, $d=1$, the sign character is $\chi(\sigma_k)=1$ for $k=1,5$ and $-1$ for $k=3,7$, so $\Psi=\{\sigma_1,\sigma_5\}$ and $\Phi_\delta=\{\sigma_1,\sigma_5\}$. For $\delta=\sqrt{-2}=\zeta+\zeta^3$, $d=2$, one has $\chi(\sigma_k)=1$ for $k=1,3$ and $-1$ for $k=5,7$, so $\Psi=\Phi_\delta=\{\sigma_1,\sigma_3\}$. In both cases the complement of $\Phi_\delta$ is $\{\sigma_{-k}:\sigma_k\in\Phi_\delta\}$, the count is $2=[E:\mathbb Q]/2$, and for $\sigma_k\in\Phi_\delta$ one has $\sigma_k\circ\sigma_s=\sigma_{ks}\in\Phi_\delta$ exactly when $\sigma_s\in\Psi$. The degree is $4=4\cdot1$, so the frame parameter would be $\mathrm{ord}=1$; the instance still fails the archive's congruence conditions on $d$.

The example also shows why the sign character alone cannot produce `conj_iff`. For $\delta=i$ the automorphism $\sigma_3$ has $\chi(\sigma_3)=-1$, so it negates $\delta$ just as $\sigma_7$ does. But $\sigma_1\circ\sigma_3=\sigma_3$, whereas $\overline{\sigma_1}=\sigma_7$. So $\sigma_3$ is not complex conjugation under $\sigma_1$. For $\delta=\sqrt{-2}$ the same role is played by $\sigma_5$. The raw host singles out $\sigma_7$ through `art_neg_one`, not through $\chi$. [Expository] (check_hosts.py verifies these tables numerically.)

**Definitions.** The archive's raw host `HostRaw φ` over a frame $\varphi$ is a structure with the following groups of fields (`src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ConjEMemHostFIff.lean:12–46`).

- Arithmetic parameters: primes $q,d$ with `hyp : HostHyp q d`, that is $q\equiv3\pmod 8$, $d\equiv7\pmod{16}$ and $\bigl(\tfrac{-d}{q}\bigr)=1$ (`src/Formalism/FrobeniusOrbits/Statement.lean:13–14`); a modulus `QS` with $2^{e+2}\mid QS$, coprime to $qd$, all of whose odd prime factors split in $\mathbb Q(\sqrt{-d})$. Write $N=QS\cdot q\cdot d$ (`condN`).
- The field: a number field $E$ with `galois : IsGalois ℚ E` and a group isomorphism `gal : Aut(E/ℚ) ≃* φ.GG`. The frame group `GG` is $G_0\times M_A$ with $G_0=\{\pm1\}\times\{\pm1\}$ and $|GG|=4\,\mathrm{ord}$ (`natCard_GG`). Its two sign characters `chQ`, `chD` are the two coordinates of $G_0$, and `cc` is the element $((-1,-1),1)$. Put $\Psi=\ker(\mathrm{chD})$ (`Frame.Psi`) and $\chi=\mathrm{chD}\circ\mathrm{gal}$.
- The root: `sqd` $=\delta\in E$ with `sqd_sq` $\delta^2=-d$ and `gal_sqd` $\sigma(\delta)=\chi(\sigma)\delta$ for all $\sigma$.
- The cyclotomic frame: an algebra map `cycEmb` $\iota:E\to L=\mathbb Q(\zeta_N)$, a primitive $N$-th root of unity `cycZeta`, and an Artin map `art` $:(\mathbb Z/N)^\times\to GG$ with `art_spec`: if $\tau\in\operatorname{Gal}(L/\mathbb Q)$ sends $\zeta_N$ to $\zeta_N^{u}$, then $\iota(\sigma_{\mathrm{art}(u)}x)=\tau(\iota x)$ for all $x\in E$, where $\sigma_g=\mathrm{gal}^{-1}(g)$; and `art_neg_one`: $\mathrm{art}(-1)=\mathrm{cc}$. Further compatibilities `art_h`, `art_d`, `art_q` are not used below.

Derived from these are `conj` $:=\sigma_{\mathrm{cc}}=\mathrm{gal}^{-1}(\mathrm{cc})$, the set $\Phi_\delta$ (`cmType`) of §19.3.8, the subfield `F` $=$ `maximalRealSubfield E` and `K` $=\mathbb Q(\delta)$ (`ConjEMemHostFIff.lean:58–66`). Mathlib's `maximalRealSubfield` consists of the $x$ with $\overline{\psi(x)}=\psi(x)$ for every embedding $\psi$ (`Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean:136`), and `IsCMField E` means that $E$ is totally complex and quadratic over its maximal real subfield (`Mathlib/NumberTheory/NumberField/CMField.lean:71–73`). This is condition (a) of Milne's three equivalent descriptions of a CM field; condition (b) there is the existence of a nontrivial automorphism $\iota_E$ with $\rho\circ\iota_E=\bar\rho$ for every embedding $\rho$. [Milne, *Complex Multiplication*, Proposition 1.4, p. 10](https://www.jmilne.org/math/CourseNotes/CM.pdf)

The derived host `HostDer H` (`ConjEMemHostFIff.lean:87–170`) is a proposition with thirty fields. The six used in §19.3 are

- `cm : IsCMField E`;
- `conj_iff`: for every embedding $\psi$ and automorphism $\sigma$, $\psi\circ\sigma=\bar\psi$ if and only if $\mathrm{gal}(\sigma)=\mathrm{cc}$;
- `finrank_E`: $[E:\mathbb Q]=4\,\mathrm{ord}$, and `finrank_F`: $[F:\mathbb Q]=2\,\mathrm{ord}$;
- `mem_F`: $x\in F$ if and only if $\mathrm{conj}(x)=x$;
- `cmType`: (i) $\psi\in\Phi_\delta$ if and only if $\bar\psi\notin\Phi_\delta$; (ii) $|\Phi_\delta|=2\,\mathrm{ord}$; (iii) for $\psi\in\Phi_\delta$ and every $\sigma$, $\psi\circ\sigma\in\Phi_\delta$ if and only if $\mathrm{gal}(\sigma)\in\Psi$.

The remaining fields describe Frobenius elements, inertia and decomposition groups, the different, the root discriminant and roots of unity. They belong to Chapters 4 and 17 and are not read here. `HostAx φ` extends `HostRaw φ` by one field `der : HostDer`, and the `Host R` of §19.3.8 extends `HostAx` (`src/Formalism/LocalRingCardinality/DataHost.lean:39`) by, among others, $\varphi_0$ with `φ₀_mem : φ₀ ∈ cmType`.

**Lemma 1 (lifting along the cyclotomic embedding).** Let $\iota:E\to L$ be a $\mathbb Q$-algebra map into a number field $L$ Galois over $\mathbb Q$. Every $\sigma\in\operatorname{Aut}(E/\mathbb Q)$ has a lift $\tau\in\operatorname{Aut}(L/\mathbb Q)$ with $\iota\circ\sigma=\tau\circ\iota$, and every embedding $\psi:E\to\mathbb C$ has an extension $\Psi:L\to\mathbb C$ with $\Psi\circ\iota=\psi$.

*Proof.* Make $L$ an $E$-algebra through $\iota$. Since $L/\mathbb Q$ is normal, $\sigma$ extends to an automorphism of $L$ (Mathlib's `AlgEquiv.liftNormal`). Since $L/E$ is algebraic and $\mathbb C$ is algebraically closed, $\psi$ extends to $L$ (`ComplexEmbedding.lift`). $\square$ [Lean, read] (`CycBasic.lean:17–28`)

**Lemma 2 ($-1$ is complex conjugation on $\mathbb Q(\zeta_N)$).** Let $\tau_u$ denote the automorphism of $L=\mathbb Q(\zeta_N)$ with $\tau_u(\zeta_N)=\zeta_N^{u}$ for $u\in(\mathbb Z/N)^\times$. Then for every embedding $\Psi:L\to\mathbb C$ and every $x\in L$, $\Psi(\tau_{-1}x)=\overline{\Psi(x)}$.

*Proof.* Both sides are ring homomorphisms $L\to\mathbb C$ in $x$, and $L$ is generated by $\zeta_N$, so it suffices to compare them at $\zeta_N$. Put $z=\Psi(\zeta_N)$. Then $z^N=1$, so $|z|=1$ and $\bar z=z^{-1}$. On the other hand $\tau_{-1}(\zeta_N)=\zeta_N^{\,N-1}=\zeta_N^{-1}$, so $\Psi(\tau_{-1}\zeta_N)=z^{-1}$. $\square$ [Lean, read] (`CycBasic.lean:35–64`; the generation statement is `IsCyclotomicExtension.adjoin_primitive_root_eq_top`, the Galois group identification $u\mapsto\tau_u$ is Mathlib's `galEquivZMod`). Classically this is the remark that under any embedding of $\mathbb Q[\zeta]$ into $\mathbb C$, $\zeta^{-1}$ maps to the complex conjugate of $\zeta$. [Milne, *Algebraic Number Theory* v3.08, p. 101; the identification of $\operatorname{Gal}(\mathbb Q[\zeta]/\mathbb Q)$ with $(\mathbb Z/n\mathbb Z)^\times$ is on p. 95](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Lemma 3 (the conjugation element).** For a raw host $H$ with $\iota=$ `cycEmb`:

1. $\mathrm{gal}(\sigma)=\mathrm{art}(u)$ if and only if $\iota\circ\sigma=\tau_u\circ\iota$ (`gal_eq_art_iff`).
2. For every embedding $\psi:E\to\mathbb C$ and every $x\in E$, $\psi(\mathrm{conj}\,x)=\overline{\psi(x)}$ (`conj_apply`).
3. $\delta\ne0$, $\mathrm{conj}(\delta)=-\delta$, and for every embedding $\psi$, $\psi(\delta)=\pm i\sqrt d$ (`sqd_ne_zero`, `conj_sqd`, `emb_sqd`).
4. $\mathrm{gal}(\sigma)\in\Psi$ if and only if $\sigma(\delta)=\delta$ (`gal_mem_Psi_iff`).

*Proof.* (1) The direction from left to right is `art_spec` applied to $\sigma_{\mathrm{art}(u)}=\sigma$. Conversely, if $\iota\circ\sigma=\tau_u\circ\iota$, then also $\iota\circ\sigma_{\mathrm{art}(u)}=\tau_u\circ\iota$, and $\iota$ is injective, so $\sigma=\sigma_{\mathrm{art}(u)}$.

(2) By definition $\mathrm{gal}(\mathrm{conj})=\mathrm{cc}=\mathrm{art}(-1)$, using `art_neg_one`. By (1), $\iota(\mathrm{conj}\,x)=\tau_{-1}(\iota x)$. Extend $\psi$ to $\Psi$ on $L$ by Lemma 1. Then $\psi(\mathrm{conj}\,x)=\Psi(\iota(\mathrm{conj}\,x))=\Psi(\tau_{-1}\iota x)=\overline{\Psi(\iota x)}=\overline{\psi(x)}$ by Lemma 2.

(3) If $\delta=0$ then $d=0$ in $E$, hence in $\mathbb Q$, contradicting the primality of $d$. By `gal_sqd`, $\mathrm{conj}(\delta)=\chi(\mathrm{conj})\delta$, and $\chi(\mathrm{conj})=\mathrm{chD}(\mathrm{cc})=-1$. For an embedding $\psi$, $\psi(\delta)^2=-d$, and $\sqrt d^{\,2}=d$ with $d>0$, so $\psi(\delta)^2=(i\sqrt d)^2$ and $\psi(\delta)=\pm i\sqrt d$.

(4) `gal_sqd` gives $\sigma(\delta)=\chi(\sigma)\delta$ with $\chi(\sigma)\in\{\pm1\}$. If $\chi(\sigma)=1$ both sides hold. If $\chi(\sigma)=-1$ then $\mathrm{gal}(\sigma)\notin\Psi$, and $\sigma(\delta)=\delta$ would give $2\delta=0$, contradicting (3). $\square$ [Lean, read] (`CycBasic.lean:72–100,112–121,177–187`, `CycAll.lean:14–23`)

Item (2) is the only place where the cyclotomic frame enters the fields used in §19.3. The sign relation `gal_sqd` identifies $\Psi$, and (2) identifies `conj`; Example 2 shows that neither determines the other.

**Theorem (derived host properties from the raw data).** Let $H$ be a raw host. Then the six fields listed above hold:

1. `conj_iff`: $\psi\circ\sigma=\bar\psi$ if and only if $\mathrm{gal}(\sigma)=\mathrm{cc}$.
2. `cm`: $E$ is a CM field; its complex conjugation is `conj`, and `mem_F`: $x\in F$ if and only if $\mathrm{conj}(x)=x$.
3. `finrank_E`: $[E:\mathbb Q]=4\,\mathrm{ord}$, and `finrank_F`: $[F:\mathbb Q]=2\,\mathrm{ord}$.
4. `cmType`: the three clauses (i)–(iii).

*Proof.* (1) If $\psi(\sigma x)=\overline{\psi(x)}$ for all $x$, then by Lemma 3(2) $\psi(\sigma x)=\psi(\mathrm{conj}\,x)$, so $\sigma=\mathrm{conj}$ by injectivity of $\psi$, and $\mathrm{gal}(\sigma)=\mathrm{cc}$. Conversely $\mathrm{gal}(\sigma)=\mathrm{cc}=\mathrm{gal}(\mathrm{conj})$ forces $\sigma=\mathrm{conj}$, and Lemma 3(2) applies.

(2) First, $E$ is totally complex. Let $w$ be an infinite place with defining embedding $\psi$. If $\psi$ were real, that is $\bar\psi=\psi$, then at $\delta$ Lemma 3(2) and 3(3) give $\overline{\psi(\delta)}=\psi(\mathrm{conj}\,\delta)=-\psi(\delta)$, so $2\psi(\delta)=0$ and $\delta=0$, contradicting Lemma 3(3). Second, by Lemma 3(2) the automorphism `conj` satisfies $\bar\psi=\psi\circ\mathrm{conj}$ for every $\psi$. Mathlib's `IsCMField.of_forall_isConj` concludes from these two facts, for a Galois $E$, that $E$ is CM; we use it at statement level. It is Milne's implication (b) to (a), whose proof shows that the fixed field of $\iota_E$ is totally real and that $E$ is quadratic over it. For `mem_F`, if $x\in F$ then $\overline{\psi(x)}=\psi(x)$ for one, hence any, $\psi$, and $\psi(\mathrm{conj}\,x)=\overline{\psi(x)}=\psi(x)$ gives $\mathrm{conj}(x)=x$. If $\mathrm{conj}(x)=x$ then for every $\psi$, $\overline{\psi(x)}=\psi(\mathrm{conj}\,x)=\psi(x)$, so $x\in F$.

(3) Since $E/\mathbb Q$ is Galois, $[E:\mathbb Q]=|\operatorname{Aut}(E/\mathbb Q)|=|GG|=4\,\mathrm{ord}$, by `gal` and `natCard_GG`. By (2), $[E:F]=2$, and $[E:\mathbb Q]=[E:F][F:\mathbb Q]$.

(4) (i) By Lemma 3(2) and 3(3), $\bar\psi(\delta)=\psi(\mathrm{conj}\,\delta)=-\psi(\delta)$. If both $\psi(\delta)=i\sqrt d$ and $-\psi(\delta)=i\sqrt d$, adding gives $2i\sqrt d=0$, impossible since $d>0$. If $\bar\psi\notin\Phi_\delta$, then $-\psi(\delta)\ne i\sqrt d$, and by Lemma 3(3) $\psi(\delta)=i\sqrt d$. (ii) The map $\psi\mapsto\bar\psi$ is an involution of $\operatorname{Hom}(E,\mathbb C)$, and by (i) it maps $\Phi_\delta$ onto its complement. So $|\Phi_\delta|+|\Phi_\delta^{c}|=2|\Phi_\delta|$ equals $|\operatorname{Hom}(E,\mathbb C)|=[E:\mathbb Q]=4\,\mathrm{ord}$. (iii) For $\psi\in\Phi_\delta$, $(\psi\circ\sigma)(\delta)=i\sqrt d=\psi(\delta)$ holds exactly when $\sigma(\delta)=\delta$, by injectivity of $\psi$, and this is $\mathrm{gal}(\sigma)\in\Psi$ by Lemma 3(4). $\square$ [Lean, read] (`CycBasic.lean:101–111,123–163`, `CycAll.lean:25–59`)

The fields of the proposition `HostCore` are proved one by one in `CycBasic.lean` and `CycGrp.lean` and collected by `Der.hostCore` (`CycAll.lean:90–106`). The theorem `HostRaw.der` (`InertiaGaloisSymmetry/OfRawToHostRaw.lean:9–40`) assembles `HostDer H` from `hostCore`, from `Der.cmType` and from the further producers `Der.ps_root`, `Der.splitK`, `Der.ordinary`, `Der.eta`, `Der.diffSupport`, `Der.principal`, `Der.unimodular`, `Der.discr_sq`, `Der.discr_primes`, `Der.rd_ge`, `Der.rd_le`, `Der.rd_sq_ge` and `Der.norm_mu`. [§19.3.20](#19320-root-discriminant-bounds-for-the-general-raw-host) reads the five discriminant and root discriminant producers. The definition `HostAx.ofRaw H := ⟨H, H.der⟩` follows at line 42.

**Theorem (what the consumers of §19.3 assume).** The declarations read in §§19.3.6–19.3.8 use the host fields as follows, and through the theorem above each use reduces to the raw fields named in the last column.

| Consumer | Field used | Through | Raw inputs it reduces to |
|---|---|---|---|
| `factEmb` (`RankBoundMonotoneInDimension.lean:516–522`) | `der.cmType` clause (iii), `φ₀_mem` | direct | `gal_sqd`, `sqd_sq`, `hyp` ($d\ne0$), `gal`; plus the `Host` field $\varphi_0$ |
| `factEmb`, bijectivity half | `galois`, `gal` | `HostRaw.hostEmb` | `galois`, `gal`, $\varphi_0$ |
| `factCardPsi` (`:514`) | `der.cmType` clause (ii) | direct | the above and `natCard_GG` |
| `bridge_star_holds` (`:507–513`) | `der.cm`, `der.conj_iff` | `isCMField_hostE`, `conjE_apply` | `cycEmb`, `art_spec`, `art_neg_one`, `galois`, `gal`, `sqd_sq`, `gal_sqd`, `hyp` |
| `places_bijective` (§19.3.8) | `der.cm` | `isCMField_hostE` | as for `bridge_star_holds` |
| `HostAx.finrank_EK`, `hostFiniteOrder` (`HostFacts.lean:274–277,340–344`) | `der.finrank_E` | direct | `galois`, `gal`, `natCard_GG` |

In particular the place identification of §19.3.8 and the weighted count of §19.3.7 need from the cyclotomic frame only `cycEmb`, `art_spec` and `art_neg_one`, and only through Lemma 3(2). The parameters $q$, `QS` and the splitting conditions do not enter.

*Proof.* The rows restate the call lines. `factEmb` applies `der.cmType.2.2` to $\varphi_0$, `φ₀_mem` and `sigmaOf g`, and the bijectivity half is `hostEmb`, which uses only `galois`, `gal` and the injectivity of $\varphi_0$. `factCardPsi` reads `der.cmType.2.1`. `bridge_star_holds` installs the CM instance from `der.cm` and rewrites with `conjE_apply`, which is `der.conj_iff` applied to `conj` and `galE_conjE`. `places_bijective` installs the same instance. The two `HostFacts` declarations rewrite with `der.finrank_E`. The reductions are the theorem above. $\square$ [Lean, read]

**Remark (a conditional statement and an existential one).** `HostRaw.der` is a conditional statement: for every raw host, the derived properties hold. It asserts nothing about the existence of raw hosts. That is a separate, existential claim, with analytic content, and it is the host supply of P13 (`hostOfField`, `supplyChi`; Chapters 4 and 17). On that path the raw host is built by `AnyGrp.host` (`InertiaGaloisSymmetry/AnyLevel.lean:122`) from a subgroup of Dirichlet characters, and `HostAx.ofRaw` is applied to it at `src/Development/AutomorphicArithmetic/CharacterBoxes/FieldChi.lean:54`, also at `CoprimeRanks/FieldAny.lean:39,47` and through `CharData.toHostAx` (`ExistsHostAxEven.lean:10`). The `Host R` fields beyond `HostAx`, in particular $\varphi_0$, are then added; `SecondSetNoRelation.lean:75,80` copies `φ₀` and `φ₀_mem` from an earlier structure. Clause (ii) of `cmType` shows $\Phi_\delta$ is nonempty, so some $\varphi_0$ exists, but we did not read where the archive picks it. Thus the correct status is: the derivation of the six fields from the raw data is [Lean, read]; the construction of the raw hosts and of $\varphi_0$ is [Lean], read at the call sites only. The statement in §19.3.8 that the construction of the fields is [Open] is superseded by this subsection. §19.3.10 reads both remaining steps. The raw host of `fieldChi` is built inside $\mathbb Q(\zeta_N)$ by `AnyGrp.host`, and $\varphi_0$ is picked by `exists_cmType` (`SecondSetNoRelation.lean:87–98`).

**Remark (`DerOfRaw` and a second producer).** `DerOfRaw` (`ConjEMemHostFIff.lean:172`) abbreviates $\forall\varphi\,\forall H:\mathrm{HostRaw}\,\varphi,\ \mathrm{HostDer}\,H$. A text scan finds no other occurrence of the name. The term `fun φ H => H.der` would prove it, but no file states this, and no consumer needs the quantified form; `HostAx.ofRaw` uses `H.der` directly. The archive contains a second, independent producer for an explicit cyclotomic construction: `hostDer : HostDer (hostRaw φ hinj hH he h)` (`TotientGaloisClasses/NonemptyFieldAxiomsCyclicPow.lean:537`), packaged as `hostAx` at line 651, whose `cmType` field is supplied by `Final.cmType`. We read its statement and the field list of its proof term, not the bodies. [Lean]

**Remark (why the sign character is not enough).** Mathlib's `IsCMField.of_forall_isConj` requires one automorphism that is complex conjugation under every embedding. A Galois automorphism negating $\delta$ exists as soon as $\delta\notin\mathbb Q$, but Example 2 shows that it need not be complex conjugation under any given embedding. The archive supplies the needed automorphism as $\mathrm{gal}^{-1}(\mathrm{art}(-1))$, and the identification rests on Lemma 2, that is, on $E$ being abelian over $\mathbb Q$ inside a cyclotomic field with an Artin map compatible with the Galois action. This is the one piece of class field theory used by the host fields of §19.3; it is the elementary case of $\mathbb Q(\zeta_N)$ and is proved in Mathlib (`galEquivZMod`). [Expository]

**Reading the production proof.** [Lean, read] Archive A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The theorem `Der.cmType` (`CycAll.lean:36–59`) proves the three clauses in order. The first is `cmType_iff` (lines 25–34). Its proof unfolds membership to the equation $\psi(\delta)=i\sqrt d$, rewrites $\overline{\psi(\delta)}$ as $\psi(\mathrm{conj}\,\delta)$ by `conj_apply`, then as $\psi(-\delta)=-\psi(\delta)$ by `conj_sqd` and `map_neg`. For the forward direction it assumes both equations and derives $i\sqrt d=0$ by `linear_combination` with coefficients $-\tfrac12,-\tfrac12$, against `I_sqrt_ne_zero` (lines 14–16), which is the positivity of $d$ from `hyp`. For the converse it takes the disjunction `emb_sqd` (lines 18–23), obtained from `sq_eq_sq_iff_eq_or_eq_neg` after rewriting $\psi(\delta)^2=\psi(\delta^2)=-d$ and $(i\sqrt d)^2=-d$ through `Real.sq_sqrt`, and excludes the negative sign.

The second clause introduces the involution $\psi\mapsto\bar\psi$ (`hinv`, proved by `ext` and `simp`), shows that the complement of `cmType` is the image of `cmType` under it (`h1`, both inclusions from `cmType_iff` and involutivity), and applies `Set.ncard_add_ncard_compl`. It rewrites the image's cardinality by injectivity, the total by `Embeddings.card` and `finrank_E`, and closes with `omega`: from $2|\Phi_\delta|=4\,\mathrm{ord}$ it extracts $|\Phi_\delta|=2\,\mathrm{ord}$. The third clause rewrites the target with `gal_mem_Psi_iff` (`CycBasic.lean:177–187`), unfolds the two memberships to $\psi(\sigma\delta)=i\sqrt d$ and $\psi(\delta)=i\sqrt d$, substitutes, and finishes with `ψ.injective.eq_iff`.

The proof of `conj_apply` (`CycBasic.lean:95–98`) obtains the extension $\Psi$ from `exists_emb_lift`, rewrites $\psi$ as $\Psi\circ\iota$ on both sides, applies `tauN_neg_one` to replace $\overline{\Psi(\iota x)}$ by $\Psi(\tau_{-1}\iota x)$, and then uses `gal_eq_art_iff` for $\sigma=\mathrm{conj}$, $u=-1$, whose hypothesis is `gal_conj` composed with `art_neg_one`. The proof of `cm` (lines 123–138) first builds `IsTotallyComplex` by `isComplex_iff` and `isReal_iff`: a real place would give, at $\delta$, the equation $\overline{\psi(\delta)}=\psi(\delta)$, rewritten by `conj_apply` and `conj_sqd` into $2\psi(\delta)=0$, closed by `sqd_ne_zero`. It then calls `IsCMField.of_forall_isConj` with $\sigma=\mathrm{conj}$, verifying for each $\psi$ that `conjugate ψ = ψ.comp conj` by `ext` and `conj_apply`. The proofs of `finrank_E` (lines 140–143), `finrank_F` (145–149) and `mem_F` (151–163) are as in the theorem; `mem_F` uses `mem_maximalRealSubfield_iff` and, for the forward direction, an arbitrary embedding chosen by `Classical.choice`.

| Role | Archive-relative source and lines |
|---|---|
| Raw host, derived host, `DerOfRaw`, `HostAx` | `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ConjEMemHostFIff.lean:12–48,50–66,87–175` |
| Frame group, signs, `cc`, $\Psi$, $\lvert GG\rvert$ | `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ZsmulGeneratorEqZeroOfProjection.lean:15–18,87–89,102–116,137`, `src/Formalism/FrobeniusOrbits/Statement.lean:13–14,27,35` |
| General producer and its assembly | `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/OfRawToHostRaw.lean:9–44`, `…/InertiaGaloisSymmetry/CycAll.lean:14–59,90–106`, `…/InertiaGaloisSymmetry/DecompTypeI.lean:12–60` |
| Lifting, cyclotomic conjugation, `conj_apply`, `conj_iff`, `cm`, degrees, `mem_F`, sign lemma | `…/InertiaGaloisSymmetry/CycBasic.lean:17–28,35–64,72–100,101–111,112–121,123–163,177–187` |
| Second producer for the explicit construction | `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/NonemptyFieldAxiomsCyclicPow.lean:537–…,651` |
| Call sites of `HostAx.ofRaw` | `…/InertiaGaloisSymmetry/ExistsHostAxEven.lean:10`, `src/Development/AutomorphicArithmetic/CharacterBoxes/FieldChi.lean:54`, `src/Development/AutomorphicArithmetic/CoprimeRanks/FieldAny.lean:39,47`, `…/CoprimeRanks/SecondSetNoRelation.lean:75,80` |
| Consumers | `src/Formalism/LocalRingCardinality/RankBoundMonotoneInDimension.lean:507–522`, `…/TotientGaloisClasses/HostFacts.lean:258–266,274–277,340–344`, `src/Formalism/LocalRingCardinality/DataHost.lean:39–62,120–122` |
| Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474` | `Mathlib/NumberTheory/NumberField/CMField.lean:71–73,521–522`, `Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean:136–137`, `Mathlib/NumberTheory/NumberField/InfinitePlace/Basic.lean:206–209`, `Mathlib/NumberTheory/NumberField/InfinitePlace/Embeddings.lean:205,213` |

**Reading boundary.** R3 [Lean, read] covers `Der.cmType` with `cmType_iff`, `emb_sqd` and `I_sqrt_ne_zero`; `Der.conj_apply`, `conj_iff`, `cm`, `finrank_E`, `finrank_F`, `mem_F`, `gal_mem_Psi_iff`, `sqd_ne_zero`, `conj_sqd`, `gal_conj`; the lifting lemmas `exists_lift` and `exists_emb_lift`; `tauN_neg_one`, `emb_art` and `gal_eq_art_iff`; the assemblies `Der.hostCore` and `HostRaw.der`; and the definitions of `HostRaw`, `HostDer`, `HostCore`, `HostAx`, `HostAx.ofRaw`, `DerOfRaw`, `Frame.GG`, `cc`, `chD`, `Psi` and `natCard_GG`. The consumers keep their reading levels from §19.3.8; only their call lines were reread.

Named inputs at statement level [Lean]: the other arithmetic inputs, including `C.unramEF` and the use of `C.art_surj` in the general discriminant chain. [§19.3.20](#19320-root-discriminant-bounds-for-the-general-raw-host) specifies the five additional field proofs and their direct inputs; the raw-host constructors `AnyGrp.host`, `EvenGrp.host`, `CharData` and `hostRaw`, and the choice of $\varphi_0$ (read in §19.3.10); the second producer `hostDer`; Mathlib's `IsCMField.of_forall_isConj`, `galEquivZMod`, `adjoin_primitive_root_eq_top`, `AlgEquiv.liftNormal`, `ComplexEmbedding.lift`, `Algebra.IsQuadraticExtension.finrank_eq_two`, `Set.ncard_add_ncard_compl` and `IsGalois.card_aut_eq_finrank`. The two examples are model instances, not archive hosts, and the discussion of what the sign character cannot determine is textbook exposition [Expository]. Nothing here is a Lean kernel check; the reading is of source text at the pinned hash.

### 19.3.10 Producing the raw host from a character group

**Motivation.** §19.3.9 derived the host properties used in §19.3 from the fields of a raw host. It left two questions to the host supply: how a raw host is built, and where $\varphi_0$ is chosen. On the main path both answers lie in the P13 supply. The theorem `fieldChi` (`src/Development/AutomorphicArithmetic/CharacterBoxes/FieldChi.lean:20–59`) starts from a `PChar` $\psi$, that is, a primitive Dirichlet character $\chi$ of modulus $M=\psi.N$ (`src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/PrimePairSizeCondition.lean:7–11`). It takes the cyclic group $\Xi=\langle\chi\rangle$, an exponent $e$ and an auxiliary prime pair $(q,d)$ from Chapter 4, and calls `AnyGrp.host`. Later, once the ranks are fixed, `exists_host` turns the resulting `HostAx` into a `Host` and attaches $\varphi_0$.

The construction must meet three requirements. First, the frame $\varphi$ is fixed before the pair: `fieldChi` determines the frame order $c\cdot2^e$ before it quantifies over $(q,d)$. Second, the Galois group of $E$ must be identified with $GG=G_0\times M_A$. Third, the Artin map must send $-1$ to `cc`, the one cyclotomic fact the consumers of §19.3 use (§19.3.9, Lemma 3(2)). The archive meets the first two by building $E$ inside $\mathbb Q(\zeta_N)$ as the field cut out by an explicit Artin map. It meets the third by twisting the frame coordinate of that map by the quadratic character at $q$. This subsection reads the construction and proves the conditional existence theorem it amounts to. It then follows the result to the choice of $\varphi_0$. In short, $E$ is a subfield of $\mathbb Q(\zeta_N)$ and `cycEmb` is the inclusion. The element $\varphi_0$ is some element of $\Phi_\delta$, obtained inside an existence proof and fixed by nothing else.

Throughout, $T=2^{e+2}$, $H_e=(\mathbb Z/T)^\times/\{\pm1\}$ is the archive's `HGrp e`, $[v]$ is the class of $v$ in $H_e$, and $\bigl(\tfrac{u}{p}\bigr)$ is the Legendre symbol. For a prime $p\equiv3\pmod 4$ dividing $N$, $g_p=\sum_{a\bmod p}\bigl(\tfrac ap\bigr)\zeta_p^{a}$ is the quadratic Gauss sum, with $\zeta_p=z_N^{N/p}$ for the fixed primitive root $z_N$ of $\mathbb Q(\zeta_N)$. Then $g_p^2=-p$ and $\tau_u(g_p)=\bigl(\tfrac up\bigr)g_p$, where $\tau_u(z_N)=z_N^u$. Under the embedding $\iota_k:z_N\mapsto e^{2\pi ik/N}$ one has $\iota_k(g_p)=\bigl(\tfrac kp\bigr)i\sqrt p$, by Gauss's evaluation of the sign. [Conrad, *Gauss and Jacobi sums on finite fields and $\mathbb Z/m\mathbb Z$*, Corollary 2.3, p. 2, and the evaluation $\sum_a(\tfrac ap)e^{2\pi ia/p}=i\sqrt p$ for $p\equiv3\pmod4$, p. 18](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf)

**Example 1 (the trivial character group).** Take $M=1$, $\Xi=\{1\}$, $e=2$ and $(q,d)=(59,23)$. The pair satisfies `HostHyp`: $59\equiv3\pmod8$, $23\equiv7\pmod{16}$, and $-23\equiv36=6^2\pmod{59}$, so $\bigl(\tfrac{-23}{59}\bigr)=1$. We take $d$ as small as possible and then $q$. Example 2 and the call condition of `fieldChi` at the prime $3$ need $\bigl(\tfrac{-d}{3}\bigr)=1$, which fails for $d=7$. For $d=23$, the primes $q\equiv3\pmod 8$ below $59$ are $3$, excluded by $q\ne3$ in `fieldChi` and by coprimality in Example 2, and $11$, $19$, $43$, for which $\bigl(\tfrac{-23}{q}\bigr)=-1$.

With $\Xi$ trivial the character quotient is trivial and the modulus is $Q=T=16$. The frame group is $M_A\cong H_2=(\mathbb Z/16)^\times/\{\pm1\}$, with classes $\{1,15\},\{3,13\},\{7,9\},\{5,11\}$. It is cyclic of order $4$, generated by $[3]$, since $3^2=9$, $3^3\equiv11$ and $3^4\equiv1$. So $\mathrm{ord}=4$, $n_0=4$ and $o=1$. Put $N=16\cdot59\cdot23=21712$; then $(\mathbb Z/N)^\times$ has $8\cdot58\cdot22=10208$ elements. The Artin map is
$$\mathrm{art}(u)=\Bigl(\bigl(\bigl(\tfrac{u}{59}\bigr),\bigl(\tfrac{u}{23}\bigr)\bigr),\ [u\bmod 16]\Bigr)\in\{\pm1\}^2\times H_2 .$$
By the Chinese remainder theorem it maps onto $GG$, a group of order $16$, so its kernel has $638$ elements. The kernel consists of the $u$ with $\bigl(\tfrac u{59}\bigr)=\bigl(\tfrac u{23}\bigr)=1$ and $u\equiv\pm1\pmod{16}$. This is the common stabilizer of $g_{59}$, $g_{23}$ and $\zeta_{16}+\zeta_{16}^{-1}$, so
$$E=\mathbb Q\bigl(\sqrt{-59},\sqrt{-23},\zeta_{16}+\zeta_{16}^{-1}\bigr)\subset\mathbb Q(\zeta_{21712}),\qquad[E:\mathbb Q]=16=4\,\mathrm{ord}.$$
The fields of the raw host are then the following. `cycEmb` is the inclusion of $E$, `cycZeta` is $z_N$, and `sqd` is $\delta=\varepsilon g_{23}$ for a sign $\varepsilon=\pm1$ that the archive leaves unspecified. Since $59\equiv23\equiv3\pmod4$, $\mathrm{art}(-1)=((-1,-1),[15])=((-1,-1),1)=\mathrm{cc}$, which is `art_neg_one`. Hence `conj` is $\tau_{-1}$ on $E$: it negates $\sqrt{-59}$ and $\sqrt{-23}$ and fixes $\zeta_{16}+\zeta_{16}^{-1}$. The maximal real subfield is $F=\mathbb Q(\sqrt{1357},\zeta_{16}+\zeta_{16}^{-1})$, where $1357=59\cdot23$, of degree $8$. For `art_h`, the last coordinate is $[u\bmod16]$ by definition. For `art_d`, if $u\equiv1\pmod{16\cdot59}$ then $\mathrm{art}(u)=((1,(\tfrac u{23})),1)\in\{1,\mathrm{iod}\}$. For `art_q`, if $u\equiv1\pmod{16\cdot23}$ then $\mathrm{art}(u)=(((\tfrac u{59}),1),1)$ has square $1$. The sixteen embeddings $E\to\mathbb C$ are the restrictions of $\iota_k$, one for each class of $k$ modulo the kernel. Since $\iota_k(\delta)=\varepsilon(\tfrac k{23})\,i\sqrt{23}$,
$$\Phi_\delta=\bigl\{\iota_k|_E:\ \varepsilon\bigl(\tfrac{k}{23}\bigr)=1\bigr\},\qquad|\Phi_\delta|=8=2\,\mathrm{ord}.$$
The archive's $\varphi_0$ is one of these eight embeddings. It may be $\iota_1|_E$ if $\varepsilon=1$ and $\iota_{-1}|_E$ if $\varepsilon=-1$; the archive fixes neither. [Expository]

**Example 2 (an odd quadratic character).** Take $M=3$ and $\Xi=\{1,\chi_{-3}\}$ with $\chi_{-3}(u)=\bigl(\tfrac u3\bigr)$, which is primitive and odd. Keep $e=2$ and $(q,d)=(59,23)$. The two conditions on $M$ hold: $\gcd(3,59\cdot23)=1$, and $\bigl(\tfrac{-23}{3}\bigr)=\bigl(\tfrac13\bigr)=1$. The annihilator of $\Xi$ in $(\mathbb Z/3)^\times$ is trivial, so $B=(\mathbb Z/3)^\times\cong\{\pm1\}$ through $\chi_{-3}$. The modulus is the least $m$ with $16\mid m\mid 48$ through which $\chi_{-3}$ factors. The value $m=16$ fails, because $17\equiv1\pmod{16}$ and $\chi_{-3}(17)=-1$, so $Q=48$. The map $\eta(u)=([u\bmod16],(\tfrac u3))$ sends $(\mathbb Z/48)^\times\cong(\mathbb Z/16)^\times\times(\mathbb Z/3)^\times$ onto $R=H_2\times B$. So $\mathrm{ord}=8$, and $\ker p_2=H_2\times\{1\}$ is cyclic of order $n_0=4$, generated for instance by $\eta(19)=([3],1)$. Hence $o=2=|\Xi|$.

The twist enters here. The untwisted map $u\mapsto\bigl(((\tfrac u{59}),(\tfrac u{23})),\eta(u\bmod48)\bigr)$ sends $-1$ to $((-1,-1),(1,-1))\ne\mathrm{cc}$. The archive multiplies the frame coordinate by $w\bigl((\tfrac uq)\bigr)$, where $w(-1)=\eta(-1)=(1,-1)$:
$$\mathrm{art}(u)=\Bigl(\bigl(\bigl(\tfrac{u}{59}\bigr),\bigl(\tfrac{u}{23}\bigr)\bigr),\ \bigl([u\bmod16],\ \bigl(\tfrac u3\bigr)\bigl(\tfrac u{59}\bigr)\bigr)\Bigr),\qquad N=48\cdot59\cdot23=65136 .$$
Now $\mathrm{art}(-1)=((-1,-1),(1,(-1)(-1)))=\mathrm{cc}$. The two maps agree whenever $(\tfrac u{59})=1$, so they have the same kernel, of $20416/32=638$ elements, and cut out the same field
$$E=\mathbb Q\bigl(\sqrt{-3},\sqrt{-23},\sqrt{-59},\zeta_{16}+\zeta_{16}^{-1}\bigr),\qquad[E:\mathbb Q]=32=4\,\mathrm{ord}.$$
They label its automorphisms differently. Under the untwisted map the label `cc` belongs to $\tau_{97}$, since $97\equiv1\pmod{48}$ and $(\tfrac{97}{59})=(\tfrac{97}{23})=-1$. This automorphism fixes $\sqrt{-3}$, so it is complex conjugation under no embedding. Under the twisted map the label belongs to $\tau_{-1}$, as Lemma 2 of §19.3.9 requires. The frame coordinate now carries the even character $(\tfrac u3)(\tfrac u{59})$, whose field is $\mathbb Q(\sqrt{177})$ with $177=3\cdot59$. Accordingly, the subfield of $E$ fixed by the automorphisms with trivial frame coordinate is the totally real field $\mathbb Q(\zeta_{16}+\zeta_{16}^{-1},\sqrt{177})$ of degree $\mathrm{ord}=8$. This is consistent with `conj` $=\sigma_{\mathrm{cc}}$ acting trivially on the frame coordinate. The remaining fields are as in Example 1. `cycEmb` is the inclusion and `cycZeta` is $z_N$. `sqd` is $\delta=\varepsilon g_{23}$. `conj` $=\tau_{-1}$ negates $\sqrt{-3},\sqrt{-23},\sqrt{-59}$ and fixes $g_3g_{59}$, a square root of $177$. `art_d` and `art_q` hold as before, and $\Phi_\delta=\{\iota_k|_E:\varepsilon(\tfrac k{23})=1\}$ has $16=2\,\mathrm{ord}$ elements, among them $\varphi_0$. [Expository]

The script `check_raw_hosts.py` in the run directory recomputes all numbers in both examples by finite group arithmetic. It checks $Q$ by the definition of good moduli, $\mathrm{ord}$, $n_0$ and $o$, and surjectivity and kernel size of art. It evaluates `art_neg_one`, `art_h`, `art_d` and `art_q` on all units, confirms that the stabilizer of the listed generators equals the kernel, evaluates the Gauss sums numerically, counts $|\Phi_\delta|$ for both signs $\varepsilon$, and computes the untwisted label $\tau_{97}$. It ran in 3.9 s of CPU time.

**Definitions.** Fix $M\ge1$, a subgroup $\Xi$ of the complex Dirichlet characters modulo $M$, and $e\ge0$. Put $W=\operatorname{lcm}(T,M)$.

1. *Character quotient* (`EvenGrp.ann`, `B`, `xiW`). Let $\operatorname{ann}\Xi=\{u\in(\mathbb Z/M)^\times:\chi(u)=1\text{ for all }\chi\in\Xi\}$ and $B=(\mathbb Z/M)^\times/\operatorname{ann}\Xi$. Let $\xi_W:(\mathbb Z/W)^\times\to B$ be reduction modulo $M$ followed by the quotient map.
2. *Good moduli and $Q$* (`Good`, `QS`, `xi`). A natural number $m$ is good if $m\mid W$, $T\mid m$, and $\xi_W(u)=1$ for every $u\equiv1\pmod m$. The number $Q=Q_S(\Xi,e)$ is the least good number, and $\xi:(\mathbb Z/Q)^\times\to B$ is the map through which $\xi_W$ factors.
3. *Frame* (`ModData`, `AnyGrp.data`, `AnyGrp.frame`). Let $\mathrm{cl}(u)=[u\bmod T]$ on $(\mathbb Z/Q)^\times$, $\eta=(\mathrm{cl},\xi)$, and $R=\eta\bigl((\mathbb Z/Q)^\times\bigr)\subset H_e\times B$ with projections $p_1,p_2$. Given a generator $g$ of $\ker p_2$, `Frame.ofGroup` transports $R$ along an enumeration of its elements to a frame $\varphi$. Its group is $M_A\cong R$, its projection to $H_e$ is $p_1$, and its distinguished element $a_0$ maps to $g$. Let $t:(\mathbb Z/Q)^\times\to M_A$ be $\eta$ followed by this isomorphism (`toA`), and $w(s)=t(s\bmod Q)$ for $s=\pm1$ (`w`).
4. *Twisted Artin map* (`ModData.art`). For primes $q,d$ put $N=Qqd$ and, for $u\in(\mathbb Z/N)^\times$,
$$\mathrm{art}(u)=\Bigl(\bigl(\bigl(\tfrac uq\bigr),\bigl(\tfrac ud\bigr)\bigr),\ t(u\bmod Q)\,w\bigl(\bigl(\tfrac uq\bigr)\bigr)\Bigr)\in GG=G_0\times M_A .$$
5. *Field* (`CharData`, `toHostRaw`). Let $L=\mathbb Q(\zeta_N)$ be Mathlib's `CyclotomicField N ℚ`, with its fixed primitive root $z_N$ (`Cond.z N`). Let $\mathrm{cyc}:\operatorname{Gal}(L/\mathbb Q)\to(\mathbb Z/N)^\times$ be the isomorphism with $\tau(z_N)=z_N^{\mathrm{cyc}(\tau)}$ (`galEquivZMod`), $\mathrm{res}=\mathrm{art}\circ\mathrm{cyc}$, and $E=L^{\ker\mathrm{res}}$, the fixed field.

The record `CharData φ` (`OfChar.lean:11–29`) collects $q,d,Q$, the map art and the properties of Lemma 3 below. `toHostRaw` (lines 113–139) turns it into a `HostRaw φ` with $E$ as above. `ModData.host` (`AnyFrame.lean:348`) and `AnyGrp.host` (`AnyLevel.lean:122–123`) supply the record for the modulus $Q$.

**Lemma 1 (the modulus).** $Q$ is good, and $T\mid Q\mid W$, so every odd prime factor of $Q$ divides $M$. The map $\xi$ is a surjective homomorphism with $\xi(u\bmod Q)=\xi_W(u)$, and $|B|=|\Xi|$. If $q,d$ are odd primes with $\gcd(M,qd)=1$, then $\gcd(Q,qd)=1$. If moreover $\bigl(\tfrac{-d}{\ell}\bigr)=1$ for the odd primes $\ell\mid M$, the same holds for the odd primes $\ell\mid Q$.

*Proof.* $W$ is good, since $u\equiv1\pmod W$ forces $u=1$. So the least good number exists, and it is good. Goodness contains $T\mid Q\mid W$, and $W\mid TM$, so an odd prime dividing $Q$ divides $M$. Reduction $(\mathbb Z/W)^\times\to(\mathbb Z/Q)^\times$ is surjective. Its kernel consists of the classes $\equiv1\pmod Q$, and $\xi_W$ kills them because $Q$ is good. So $\xi_W$ descends to $\xi$, which is surjective because reduction $(\mathbb Z/W)^\times\to(\mathbb Z/M)^\times$ is. For $|B|=|\Xi|$: the characters of $B$ are the characters of $(\mathbb Z/M)^\times$ trivial on $\operatorname{ann}\Xi$. By duality for finite abelian groups these form the group $\Xi$ itself, and a finite abelian group has as many characters as elements. The coprimality follows from $Q\mid TM$ with $q,d$ odd and prime to $M$, and the splitting statement from the statement on prime factors. $\square$ [Lean, read] (`OfCharLevel.lean:27–100,153–156,279–286`; the duality is Mathlib's `MulChar.subgroupOrderIsoSubgroupMulChar` with its cardinality lemma, used at statement level.) [Conrad, *Characters of finite abelian groups*, Theorems 3.13–3.14, pp. 9–10, and Exercises 3.7–3.8, p. 12](https://kconrad.math.uconn.edu/blurbs/grouptheory/charthy.pdf)

**Lemma 2 (the frame).**

1. $p_1$ is surjective.
2. $\ker p_2$ is cyclic. For a generator $g$ (`gen := exists_gen.choose`) and $k\in\mathbb Z$, $p_1(g^k)=1$ implies $g^k=1$.
3. The frame $\varphi$ has $e(\varphi)=e$, $\mathrm{ord}=|R|=2^e\,|\xi(\ker\mathrm{cl})|$, $n_0=|\ker p_2|$ and $o=\mathrm{ord}/n_0=|\Xi|$. In particular $2^e\mid\mathrm{ord}$.
4. $t$ is surjective, $t(u)=1$ if and only if $\eta(u)=1$, and the $H_e$-image of $t(u)$ is $\mathrm{cl}(u)$. The map $w$ is a homomorphism with $w(s)^2=1$ and trivial $H_e$-image.

*Proof.* (1) Since $T\mid Q$, reduction $(\mathbb Z/Q)^\times\to(\mathbb Z/T)^\times$ is onto, hence so are $\mathrm{cl}$ and $p_1$.

(2) If $x\in\ker p_2$ and $p_1(x)=1$, then $x=(1,1)$. So $p_1$ is injective on $\ker p_2$, which therefore embeds in $H_e$. The group $H_e$ is cyclic of order $2^e$ (`hostGroup`), and a group that embeds in a cyclic group is cyclic (`isCyclic_of_injective`). For a generator $g$, every power $g^k$ lies in $\ker p_2$, so $p_1(g^k)=1$ gives $g^k=1$ by the first remark. This is the hypothesis `zsmul_generator_eq_zero_of_projection` of a frame.

(3) `Frame.ofGroup` sets $\mathrm{ord}=|R|$ and $a_0\mapsto g$, so $n_0$ is the order of $g$, that is $|\ker p_2|$. By (1), $|R|=|\ker p_1|\cdot|H_e|=2^e|\ker p_1|$, and $\ker p_1=\{(1,\xi(u)):\mathrm{cl}(u)=1\}\cong\xi(\ker\mathrm{cl})$. Next, $|R|=|\ker p_2|\cdot|p_2(R)|$ and $p_2(R)=\xi\bigl((\mathbb Z/Q)^\times\bigr)=B$, so $o=|B|=|\Xi|$ by Lemma 1.

(4) The first three statements hold because $t$ is $\eta$ followed by an isomorphism. The map $w$ is $t$ composed with the homomorphism $\{\pm1\}\to(\mathbb Z/Q)^\times$, so $w(s)^2=w(s^2)=1$. Its $H_e$-image is trivial because $\mathrm{cl}(-1)=[-1]=1$. $\square$ [Lean, read] (`AnyFrame.lean:26–219`, `AnyLevel.lean:17–34`, `OrdAny.lean:6–31`, `FrameCyclicGenerator.lean:17–71`; `hostGroup` at statement level)

**Lemma 3 (the twisted Artin map).** Let $q,d$ be distinct primes with $q\equiv d\equiv3\pmod 4$. Then art is a homomorphism, and:

1. `art_neg_one`: $\mathrm{art}(-1)=\mathrm{cc}=((-1,-1),1)$;
2. `art_h`: the $H_e$-image of the frame coordinate of $\mathrm{art}(u)$ is $[u\bmod T]$;
3. `art_d`: if $u\equiv1\pmod{Qq}$ then $\mathrm{art}(u)\in\{1,\mathrm{iod}\}$, where $\mathrm{iod}=((1,-1),1)$;
4. `art_q`: if $u\equiv1\pmod{Qd}$ then $\mathrm{art}(u)^2=1$;
5. `art_ch`: the $d$-sign of $\mathrm{art}(u)$ is $\bigl(\tfrac ud\bigr)$;
6. `art_surj`: if moreover $\gcd(Q,qd)=1$, then art is surjective.

*Proof.* art is a product of homomorphisms into a commutative group; $u\mapsto w((\tfrac uq))$ is one of them.

(1) $\bigl(\tfrac{-1}{p}\bigr)=-1$ for $p\equiv3\pmod4$, so the signs are $(-1,-1)$. The frame coordinate is $t(-1)\,w(-1)=t(-1)^2=1$.

(2) By Lemma 2(4) the $H_e$-image is $\mathrm{cl}(u\bmod Q)\cdot1$.

(3) From $u\equiv1\pmod q$, $(\tfrac uq)=1$, and from $u\equiv1\pmod Q$, $t(u\bmod Q)=1$. So $\mathrm{art}(u)=((1,(\tfrac ud)),1)$.

(4) Similarly $\mathrm{art}(u)=(((\tfrac uq),1),w((\tfrac uq)))$, whose square is $1$ by Lemma 2(4).

(5) This holds by definition.

(6) Let $h=((s_1,s_2),a)\in GG$. Choose $v\in(\mathbb Z/Q)^\times$ with $t(v)=a\,w(s_1)$, by Lemma 2(4). Choose $y$ prime to $q$ with $(\tfrac yq)=s_1$ and $z$ prime to $d$ with $(\tfrac zd)=s_2$; one may take $1$ or $p-1$, because $(\tfrac{-1}p)=-1$ (`exists_sign`). The moduli $Q,q,d$ are pairwise coprime; this uses $q\ne d$. The Chinese remainder theorem therefore gives $u$ prime to $N$ with $u\equiv v\pmod Q$, $u\equiv y\pmod q$ and $u\equiv z\pmod d$ (`exists_unit_three`). Then $\mathrm{art}(u)=((s_1,s_2),\,a\,w(s_1)\,w(s_1))=h$. $\square$ [Lean, read] (`AnyFrame.lean:235–346`, `OfCharFrame.lean:11–43`, `ArtinMapSecondEqJacobiSymOfModEq.lean:24–72`)

`HostHyp` gives the hypotheses of Lemma 3. The congruences $q\equiv3\pmod 8$ and $d\equiv7\pmod{16}$ give $q\equiv d\equiv3\pmod4$, and $q\ne d$ because the residues modulo $8$ differ (`q4`, `d4`, `cop_qd`).

**Lemma 4 (the field and the cyclotomic fields).** Under the hypotheses of Lemma 3(6):

1. $E/\mathbb Q$ is Galois, and $\mathrm{gal}:\operatorname{Gal}(E/\mathbb Q)\to GG$, $\tau|_E\mapsto\mathrm{res}(\tau)$, is a well-defined isomorphism. In particular $[E:\mathbb Q]=4\,\mathrm{ord}$.
2. `art_spec`: if $\tau(z_N)=z_N^u$, then $\mathrm{gal}^{-1}(\mathrm{art}(u))(x)=\tau(x)$ for all $x\in E$.
3. $\ker\mathrm{art}=\{u:(\tfrac uq)=(\tfrac ud)=1,\ \eta(u\bmod Q)=1\}$. In particular $E$ depends neither on the generator $g$ nor on the twist.

*Proof.* (1) $\operatorname{Gal}(L/\mathbb Q)$ is abelian, so $\ker\mathrm{res}$ is normal. Hence $E/\mathbb Q$ is Galois, and $\operatorname{Gal}(E/\mathbb Q)\cong\operatorname{Gal}(L/\mathbb Q)/\ker\mathrm{res}$ by the fundamental theorem (`IsGalois.normalAutEquivQuotient`). Since cyc is bijective and art is surjective, res is surjective, and the quotient is identified with $GG$ (`quotientKerEquivOfSurjective`). By `natCard_GG`, $|GG|=4\,\mathrm{ord}$.

(2) First, $\mathrm{cyc}(\tau)=u$: both sides are units modulo $N$, and $z_N^{a}=z_N^{b}$ forces $a\equiv b\pmod N$ (`cyc_eq`). So $\mathrm{art}(u)=\mathrm{res}(\tau)=\mathrm{gal}(\tau|_E)$ (`gal_restrict`), and $\mathrm{gal}^{-1}(\mathrm{art}(u))=\tau|_E$ (`gal_symm_apply`).

(3) If $(\tfrac uq)=1$ then $w((\tfrac uq))=1$. So $\mathrm{art}(u)=1$ exactly when both signs are trivial and $t(u\bmod Q)=1$, that is, $\eta(u\bmod Q)=1$ by Lemma 2(4). $\square$ [Lean, read] (`OfChar.lean:38–82,113–139`; Mathlib's `galEquivZMod`, `IsGalois.normalAutEquivQuotient` and `QuotientGroup.quotientKerEquivOfSurjective` at statement level.) [Milne, *Algebraic Number Theory* v3.08, p. 95](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Lemma 5 (the square root of $-d$).** Let $p\equiv3\pmod4$ be a prime dividing $N$, and $s:GG\to\{\pm1\}$ a homomorphism with $s(\mathrm{art}(u))=(\tfrac up)$ for all $u$. Then some $y\in E$ satisfies $y^2=-p$ and $\sigma(y)=s(\mathrm{gal}\,\sigma)\,y$ for all $\sigma$. For $p=d$ and $s=\mathrm{chD}$ this is `exists_sqd`, and `sqd` is $\delta:=$ `exists_sqd.choose`. Thus $\delta=\varepsilon g_d$ for a sign $\varepsilon$ that the definitions do not determine.

*Proof.* The Gauss sum $g_p$ lies in $L$, with $g_p^2=-p$ and $\tau(g_p)=(\tfrac{\mathrm{cyc}\,\tau}{p})g_p$ (`gs_sq`, `sqrt_act`; [Chapter 5, §5.3.1.3](05-the-square-root-barrier-core-gm.md#5313-the-second-host-sign-from-a-quadratic-gauss-sum)). For $\tau\in\ker\mathrm{res}$ this gives $\tau(g_p)=s(\mathrm{res}\,\tau)g_p=g_p$, so $g_p\in E$. For $\sigma\in\operatorname{Gal}(E/\mathbb Q)$, choose $\tau$ with $\mathrm{res}(\tau)=\mathrm{gal}(\sigma)$. Then $\sigma=\tau|_E$ and $\sigma(g_p)=s(\mathrm{gal}\,\sigma)g_p$. The element chosen by `Classical.choose` is some root of $X^2+d$ in the field $E$, and the only roots are $\pm g_d$. $\square$ [Lean, read] (`OfChar.lean:84–111`)

**Lemma 6 (the CM type is nonempty; the choice of $\varphi_0$).** For every `HostAx` $H$, the set $\Phi_\delta=\{\psi:E\to\mathbb C:\psi(\delta)=i\sqrt d\}$ is nonempty. On the main path $\varphi_0$ is an element of it, taken by existential elimination in `exists_hostNF`.

*Proof.* Clause (ii) of `der.cmType` (§19.3.9) gives $|\Phi_\delta|=2\,\mathrm{ord}$, and $\mathrm{ord}>0$, so $\Phi_\delta\ne\varnothing$ (`exists_cmType`, via `Set.nonempty_of_ncard_ne_zero`). A direct argument also works: $\psi(\delta)=\pm i\sqrt d$ for every embedding $\psi$, and if the sign is $-$ then $\bar\psi\in\Phi_\delta$. `exists_hostNF` destructs three existence statements: a square root of $-q$ from `FieldRows`, an element $\psi$ of $\Phi_\delta$ from `exists_cmType`, and an ideal $\mathfrak b$ from `der.principal`. It packages them, with the given choice record, into a `HostNF` whose field `φ₀` is $\psi$. `exists_host` converts this to a `Host`. $\square$ [Lean, read] (`SecondSetNoRelation.lean:55–80,87–104`)

**Theorem 19.3.10 (conditional existence of the raw host).** Let $M\ge1$, let $\Xi$ be a subgroup of the complex Dirichlet characters modulo $M$, let $e\ge2$, and let $q,d$ satisfy:

- (H1) `HostHyp q d`: $q$ and $d$ are prime, $q\equiv3\pmod8$, $d\equiv7\pmod{16}$ and $\bigl(\tfrac{-d}{q}\bigr)=1$;
- (H2) $\gcd(M,qd)=1$;
- (H3) $\bigl(\tfrac{-d}{\ell}\bigr)=1$ for every odd prime $\ell\mid M$.

Let $Q$ and $\varphi$ be as in the definitions, and $N=Qqd$. Then $H=$ `AnyGrp.host Ξ e (H1) (H2) (e ≥ 2) (H3)` is a raw host over $\varphi$, with the following properties.

1. *Parameters.* $H.q=q$, $H.d=d$ and $H.\mathrm{QS}=Q$. The frame $\varphi$ depends on $(\Xi,e)$ and the choices of Lemma 2, not on $(q,d)$. One has $\mathrm{ord}=2^e|\xi(\ker\mathrm{cl})|$ and $o=|\Xi|$.
2. *Field.* $E$ is the subfield of $\mathbb Q(\zeta_N)$ fixed by $\{\tau:\mathrm{art}(\mathrm{cyc}\,\tau)=1\}$, with $[E:\mathbb Q]=4\,\mathrm{ord}$, and `gal` is induced by $\mathrm{art}\circ\mathrm{cyc}$.
3. *Cyclotomic fields.* `cycEmb` is the inclusion $E\subset\mathbb Q(\zeta_N)$, `cycZeta` is $z_N$, `art` is the twisted map, and `art_spec`, `art_neg_one`, `art_h`, `art_d` and `art_q` hold as in Lemmas 3 and 4.
4. *Root.* `sqd` is $\varepsilon g_d$ for an unspecified sign $\varepsilon$, and `gal_sqd` holds.
5. *Host.* `HostAx.ofRaw H` is a `HostAx`. Its `conj` is $\tau_{-1}|_E$, which is complex conjugation under every embedding. Its $\Phi_\delta$ has $2\,\mathrm{ord}$ elements, and the $\varphi_0$ attached by `exists_host` is one of them.

The choices come in this order:

1. $Q$, the least good number; no choice is involved.
2. The generator $g$ of $\ker p_2$ and the enumeration of $R$, which fix the frame.
3. For the given $(q,d)$: the maps art and gal and the field $E$; no choice is involved.
4. The root $z_N$, fixed once and for all by Mathlib.
5. The sign $\varepsilon$, through `Classical.choose` in `exists_sqd`.
6. Only after ranks $R$ with $R.\mathrm{toFrame}=\varphi$ and a choice record are fixed: $\varphi_0$, by existential elimination in `exists_hostNF`.

*Proof.* `AnyGrp.host` applies `ModData.host` to the data $(e,Q,T\mid Q,B,\xi)$. It converts (H2) and (H3) by Lemma 1 into $\gcd(Q,qd)=1$ (`coprime_QS`) and the splitting condition for the odd primes dividing $Q$ (`dvd_of_dvd_QS`). By the remark after Lemma 3, (H1) gives the hypotheses of that lemma. Lemma 2 gives the frame and item 1. Lemma 3 gives art with `art_surj`, which is where (H2) enters, and the fields `art_neg_one`, `art_h`, `art_d`, `art_q` and `art_ch`. Together with $Q>0$, $T\mid Q$, $e\ge2$ and `hyp`, these are the fields of `CharData φ` assembled by `charData` (`AnyFrame.lean:313–346`). `toHostRaw` then fills the remaining `HostRaw` fields from Lemmas 4 and 5. These are `E`, with the field and number-field instances it carries as an intermediate field of $\mathbb Q(\zeta_N)$; `galois` and `gal`; `sqd`, `sqd_sq` and `gal_sqd`; and `cycEmb := E.val`, `cycZeta := Cond.z _`, `cycZeta_prim := Cond.z_spec _` and `art_spec`. The fields `q`, `d`, `QS`, `hyp`, `two_le_e`, `QS_pos`, `tower_dvd`, `QS_coprime`, `QS_split`, `art`, `art_neg_one`, `art_h`, `art_d` and `art_q` are copied from `CharData`. This accounts for all twenty-six fields of `HostRaw` and proves items 2–4. Item 5 is `HostAx.ofRaw H := ⟨H, H.der⟩` with §19.3.9: Lemma 3(2) there and the clauses of `der.cmType`, and Lemma 6 above. The order of choices can be read off the definitions: `Nat.find` in `QS`, `exists_gen.choose` and `Fintype.equivFin` in `gen` and `Frame.ofGroup`, `IsCyclotomicExtension.zeta` in `Cond.z`, `exists_sqd.choose` in `toHostRaw`, and the `obtain` in `exists_hostNF`. $\square$ [Lean, read]

**Proposition (the main-path wiring).** On the main path the theorem is used as follows.

1. `fieldChi` takes $\Xi=\langle\psi.\chi\rangle$ and $M=\psi.N$. From `ordAny` it obtains $c$ and $e_1$ with $\mathrm{ord}=c\cdot2^e$ for $e\ge e_1$ (line 28). It requires $e\ge e_0=\max(e_1,2,4M,64|\Xi|)$ (line 29). It then quantifies over $q,d,b$ with `HostHyp q d`, $q\ne3$, $\gcd(M,qd)=1$, $4M\le b$, and $\bigl(\tfrac{-d}{p}\bigr)=1$ for the odd primes $p\le b$. Hypothesis (H3) follows at lines 34–37, since an odd prime factor of $M$ is at most $M\le b$. The theorem returns $\varphi=$ `AnyGrp.frame Ξ e` and $H_0=$ `HostAx.ofRaw (AnyGrp.host Ξ e hH hcop he2 hs)` (lines 53–56). The remaining hypotheses feed `FieldRows` and the bound $Q\le4M\cdot\mathrm{ord}$ (lines 38–59), not the raw host.
2. `supplyOfAdmOf` (`src/Development/AutomorphicArithmetic/ShortNorms/supplyOfAdmOf.lean:24–115`) takes $(q,d)$ from `winPairs` and `pairHyp` (lines 29, 68). It derives $q\ne3$ from the lower bound on $q$ and calls `fieldChi` at $b=\lfloor Y^{\epsilon/5}\rfloor$ (lines 93–94). At line 95 its hypothesis `hB` (line 37) gives ranks $R$ with $R.\mathrm{toFrame}=\varphi$ and `admitted R H₀`. `supplyChi` (`CharacterBoxes/SupplyChi.lean:8–16`) instantiates this hypothesis with `admissibleClassesTwistedChar` (`src/Development/AutomorphicArithmetic/CoprimeRanks/AdmChi.lean:13–20`). There `admitted` is `admissible_ranks_of_CMDatum`, which is `exists_host` (line 11; `admitted` is defined in `CharacterBoxes/Imports.lean:9–12`). Lines 110–115 pass `admitted R H₀` to the hypothesis `hA` (line 36). `supplyOfAdm` (`CharacterBoxes/HostOfField.lean:17`) instantiates `hA` with `hostOfField`, that is `hostOfFieldOf shortNorm smallOne` (lines 8–15). It returns $H:\mathrm{Host}\,R$ with $H.\mathrm{toHostAx}=H_0$.
3. Inside `hostOfFieldOf`, the lemma `hof_exists_host` (`src/Development/AutomorphicArithmetic/ShortNorms/hostOfFieldOf.lean:96–121`) applies `admitted` to an explicit choice record at line 105. Through `exists_host`, `exists_hostNF` and `exists_cmType` (`src/Development/AutomorphicArithmetic/CoprimeRanks/SecondSetNoRelation.lean:87–104`), the $\varphi_0$ of the returned host is the element obtained at line 94 there. A second application at lines 184–185, to an arbitrary record from `nonempty_choices`, serves only the size bound on $\log N$; its host is discarded.

Hence the host consumed by §§19.3.6–19.3.9 is $H_0$ extended by $\varphi_0\in\Phi_\delta$. Its $E$, `cycEmb` and `art` are those of the theorem for $\Xi=\langle\psi.\chi\rangle$ and the pair of P13.

*Proof.* The items restate the call lines cited. [Lean, read]

**Example 3 (a violated hypothesis).** Take $M=59=q$, $\Xi=\{1,(\tfrac{\cdot}{59})\}$, $e=2$ and $d=23$. Conditions (H1) and $e\ge2$ hold. So does (H3), because its only prime is $59$ and $\bigl(\tfrac{-23}{59}\bigr)=1$ by (H1). Only (H2) fails: $\gcd(59,59\cdot23)=59$. The only candidates for $Q$ are $16$ and $944=16\cdot59$. By the Chinese remainder theorem some $u\equiv1\pmod{16}$ is a non-residue modulo $59$, so $16$ is not good and $Q=944$. As in Example 2, $R=H_2\times B$, $\mathrm{ord}=8$, and $w(s)=(1,s)$. The archive's formula gives
$$\mathrm{art}(u)=\Bigl(\bigl(\bigl(\tfrac u{59}\bigr),\bigl(\tfrac u{23}\bigr)\bigr),\ \bigl([u\bmod16],\ \bigl(\tfrac u{59}\bigr)\bigl(\tfrac u{59}\bigr)\bigr)\Bigr)=\Bigl(\bigl(\bigl(\tfrac u{59}\bigr),\bigl(\tfrac u{23}\bigr)\bigr),\ ([u\bmod16],1)\Bigr).$$
Its image is the subgroup of index $2$ in $GG$ with trivial $B$-coordinate. The untwisted map does no better: its $B$-coordinate equals the $q$-sign, so its image also has index $2$. The proof of Lemma 3(6) breaks at the Chinese remainder step, because residues modulo $Q=944$ and modulo $q=59$ cannot be prescribed independently. Consequently the fixed field of the kernel has degree $16$, while $|GG|=32$, so no isomorphism `gal` can exist. In the archive, `AnyGrp.host` cannot be applied at all, since (H2) is an explicit argument, and `QS_coprime` would be false. The field $\mathbb Q(\sqrt{-59})$ is here both the field of $\Xi$ and the field of the $q$-sign. `check_raw_hosts.py` finds the image of order $16$ and a kernel twice the size required. [Expository]

**Remark (what the construction actually uses).** The steps that build $E$, gal and art use only part of the hypotheses. From (H1) they use that $q$ and $d$ are distinct primes $\equiv3\pmod4$: for `art_neg_one`, `exists_sign` and the Gauss sums, and for the Chinese remainder step. From (H2) they use only the Chinese remainder step. Beyond these two consequences, the congruences modulo $8$ and $16$, the condition $\bigl(\tfrac{-d}{q}\bigr)=1$, $e\ge2$ and (H3) are not used in building $E$, gal or art. Lemma 1 transfers (H3) to $Q$, and the three conditions are copied into `hyp`, `two_le_e` and `QS_split`. Their consumers are among the derived fields that §19.3 does not read, and we have not traced them. The size hypotheses of `fieldChi` ($q\ne3$, $4M\le b$, splitting below $b$, $e\ge e_0$) serve `FieldRows`, through `psQ`, `exists_sqq`, `exact`, `QS_le` and `muPM`, and the bound on $Q$. In particular Examples 1 and 2 satisfy every hypothesis of `AnyGrp.host`. They illustrate that constructor and are not instances of `fieldChi`, which requires $e\ge e_0\ge64$. Enlarging $e$ does not keep $Q$: for $M=1$ the least good number is $2^{e+2}$, and for Example 2 it is $3\cdot2^{e+2}$, because by the Chinese remainder theorem some $u\equiv1\pmod{2^{e+2}}$ has $\chi_{-3}(u)=-1$. The call conditions of `fieldChi` on $(q,d,b)$ also require $4M\le b$ and $\bigl(\tfrac{-d}{p}\bigr)=1$ for the odd primes $p\le b$. For Example 1 they hold with $b=4$, whose only odd prime is $3$, and $\bigl(\tfrac{-23}{3}\bigr)=1$; so the pair $(59,23)$ enters `fieldChi` at every $e\ge e_0$, with $Q=2^{e+2}$. For Example 2 they fail at every $e$. There $b\ge4M=12$, so $p=5$ must split in $\mathbb Q(\sqrt{-23})$. But $-23\equiv2\pmod5$, and the nonzero squares modulo $5$ are $1$ and $4$, so $\bigl(\tfrac{-23}{5}\bigr)=-1$ and $5$ does not split. With $d=23$ fixed, enlarging $e$ cannot connect Example 2 to `fieldChi`; that needs another $d$.

**Remark (the even branch, `EvenGrp.host`).** If every character in $\Xi$ is even, then $w$ is trivial and the twist does nothing. For this case the archive has a second record `EvenData` (`OfCharFrame.lean:45–53`) with the untwisted map (lines 242–243); there evenness gives $\mathrm{art}(-1)=\mathrm{cc}$ directly. `EvenGrp.host` (`OfCharLevel.lean:288–289`) uses this record. It is called only in the even branch of `exists_fieldRows_any_ord` (`src/Development/AutomorphicArithmetic/CoprimeRanks/FieldAny.lean:39–45`); the odd branch there calls `AnyGrp.host` (lines 46–51). The only caller of `exists_fieldRows_any_ord` is `hostExOneOf`, with $\Xi=\bot$ (`ShortNorms/hostExOneOf.lean:46`), and a text search of the archive finds no caller of `hostExOneOf`. The wrapper `CharData.toHostAx` (`ExistsHostAxEven.lean:10`) has no caller either. On the main path `AnyGrp.host` serves even and odd $\chi$ alike. By Lemma 4(3) the twist changes only the labelling of $\operatorname{Gal}(E/\mathbb Q)$, not the field.

**Remark (the second constructor `hostRaw` and the embedding `layer_emb`).** The archive has a second raw-host constructor, `D7.hostRaw` (`src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ArtinMapSecondEqJacobiSym.lean:238–288`). It starts from an abstract layer field $L$ with `IsLayer (e+2) q d ζ a b`: $\zeta$ is a primitive $2^{e+2}$-th root of unity, $a^2=-q$, $b^2=-d$ and $L=\mathbb Q(\zeta,a,b)$ (`src/Formalism/TameInertiaTowers/StatementField.lean:11–13`). It takes $Q=2^{e+2}$, so `QS_split` is vacuous, $E$ the compositum of $\mathbb Q(a,b)$ and $\mathbb Q(\zeta+\zeta^{-1})$ and `sqd` $=b$. Its `cycEmb` is `layerEmb` composed with the inclusion, where `layerEmb` (lines 177–182) is `Classical.choice` applied to `Cond.layer_emb`. The proof of `layer_emb` (`src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/EqZeroOfNegEq.lean:254–271`) runs as follows. The minimal polynomials of $\zeta$, $a$ and $b$ divide $X^{2^n}-1$, $X^2+q$ and $X^2+d$. All three split in $\mathbb Q(\zeta_N)$: the first because $\mathbb Q(\zeta_N)$ contains a primitive $2^n$-th root of unity (`prim_pow`, $2^n\mid N$), the others because $g_q,g_d$ are square roots of $-q,-d$ there (`sqrt_exists`, `splits_sq`). Since $\zeta,a,b$ generate $L$, Mathlib's `IntermediateField.nonempty_algHom_of_adjoin_splits` gives an algebra map $L\to\mathbb Q(\zeta_N)$. Unlike the inclusion of Lemma 4, this embedding is not canonical: one is picked by `Classical.choice`. The constructor feeds `exists_hostAx` (`NonemptyFieldAxiomsCyclicPow.lean`) and the archive's sample host with $(q,d)=(571,599)$, $e=2$ (`src/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleLayerExistsGenerators.lean:150–224`, with `φ₀ := hostAx0_cm_nonempty.some` at line 223). It also feeds `HostExistenceOfChoices.exists_host` (`src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HostExistenceOfChoices.lean:59–82`), which sets `φ₀ := hcm.some` with the same nonemptiness argument as Lemma 6. The call chain of the proposition above does not pass through this constructor. [Lean, read] for `layer_emb`, `layerEmb`, the field list of `hostRaw` and the two $\varphi_0$ lines; the rest at statement level [Lean] here. §19.3.11 reads the constructor itself, its Galois identification and its use on the RH path.

**Remark ($\varphi_0$ is not canonical, and need not be).** Neither the sign $\varepsilon$ nor $\varphi_0$ is determined by the data. Replacing $\delta$ by $-\delta$ replaces $\Phi_\delta$ by its complement $\{\bar\psi:\psi\in\Phi_\delta\}$. The consumers read in §§19.3.8–19.3.9 use $\varphi_0$ only through `φ₀_mem`: `factEmb` applies clause (iii) of `der.cmType` to it, and `hostEmb` uses its injectivity. Any element of $\Phi_\delta$ therefore serves, and in Example 1 any of the eight restrictions $\iota_k|_E$ with $\varepsilon(\tfrac k{23})=1$ does. [Expository]

**Reading the production proof.** [Lean, read] Archive A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The thirty-three files cited in this subsection are byte-identical in the tarball and the unpacked tree, and their SHA-256 values are recorded in [Sources](../sources/SOURCES.md#chapter-19-19310-2026-11-25).

*Modulus.* `EvenGrp.ann` is the preimage of $\Xi$ under Mathlib's order isomorphism between subgroups of $(\mathbb Z/M)^\times$ and subgroups of its character group, taken in the order dual (`OfCharLevel.lean:27`). `mem_ann` unfolds it by `simp`, and `card_B` rewrites with the cardinality lemma of that isomorphism (lines 29–44). `exists_good` (59–65) proves that $W$ is good: from $u\equiv1\pmod W$ it gets $u=1$ through `ZMod.natCast_eq_natCast_iff`. `QS` is `Nat.find` of this, with `good_QS`, `not_good` and `QS_pos` as `Nat.find_spec`, `Nat.find_min` and a contradiction with `NeZero` (67–88). `xi` is `MonoidHom.liftOfSurjective` along `ZMod.unitsMap` (90–92), with the kernel condition supplied by `good_QS` and `unitsMap_eq_one_iff` (`OfCharFrame.lean:15–21`). `coprime_QS` (279–286) combines `QS_dvd_mul` with the oddness of $q,d$ read off `HostHyp`.

*Frame.* `projection_surjective` (`AnyFrame.lean:48–55`) lifts an element of $H_e$ through `QuotientGroup.mk_surjective` and `ZMod.unitsMap_surjective`. `exists_gen` (57–75) proves injectivity of $p_1$ on $\ker p_2$ with `eq_one_of`, gets cyclicity from `isCyclic_of_injective` and the cyclicity component of `hostGroup`, and transports a generator from `IsCyclic.exists_generator` back to $R$. `hA_ker` (85–93) is the argument of Lemma 2(2), and `frame` is `Frame.ofGroup` (95). `o_eq` (162–180) computes $n_0$ by `Nat.card_zpowers` and `Frame.ofGroup_order`. It identifies the range of $p_2$ with that of $\xi$ and divides with `Subgroup.card_mul_index`. `AnyGrp.o_eq` (`AnyLevel.lean:29–34`) then uses `xi_surj` and `card_B`, and `ord_eq_mul` (`OrdAny.lean:6–31`) is the count of Lemma 2(3).

*Artin map.* `art` (`AnyFrame.lean:235–237`) is the product of `sgnN` at $q$ and $d$ with `toA ∘ unitsMap · w ∘ sgnN`. `art_surj` (298–309) is Lemma 3(6) verbatim: `toA_surj` at $h_2\,w(h_{1,1})$, two calls of `exists_sign`, `exists_unit_three` (`OfCharFrame.lean:27–43`, two applications of `Nat.chineseRemainder` and `ZMod.unitOfCoprime`), then `jac_congr` and `w_mul_self`. In `charData` (313–346), `art_neg_one` combines `sgnN_neg_one` at both primes with `D7.unitsMap_neg_one` and `w_mul_self`. `art_h` rewrites with `hH_w` and `hH_toA`; `art_d` and `art_q` use `art_ps_one` and `art_snd_one` (252–276).

*Field.* `OfChar.lean:38–82` defines $L$, `cyc`, `res`, $E$, `galE` and `gal`, and proves `cyc_eq`, `gal_restrict` and `gal_symm_apply`. `exists_root` (84–107) is the proof of Lemma 5, and `toHostRaw` (113–139) fills the fields as in the theorem.

*Choice of $\varphi_0$.* `exists_cmType` (`SecondSetNoRelation.lean:87–90`) is three lines: `H.der.cmType.2.1`, `φ.ord_pos`, and `Set.nonempty_of_ncard_ne_zero` closed by `omega`. `exists_hostNF` (92–98) destructs `h.sqq`, `exists_cmType H` and `H.der.principal`, and builds the anonymous `HostNF` record. `exists_host` (100–104) returns `N.toHost`.

| Role | Archive-relative source and lines |
|---|---|
| Character quotient, good moduli, $Q$, $\xi$, coprimality and splitting transfer, `EvenGrp.host` | `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/OfCharLevel.lean:23–100,104–117,153–156,279–289` |
| `ModData`, $\eta$, $R$, `exists_gen`, `frame`, `toA`, `o_eq`, `w`, `art`, `art_surj`, `charData`, `host` | `…/InertiaGaloisSymmetry/AnyFrame.lean:9–219,235–353` |
| `AnyGrp.data`, `frame`, `o_eq`, `host` | `…/InertiaGaloisSymmetry/AnyLevel.lean:10–34,117–127` |
| `unitsMap_eq_iff`, `exists_unit_three`, `EvenData`, untwisted `art` | `…/InertiaGaloisSymmetry/OfCharFrame.lean:11–53,242–245` |
| `CharData`, `L`, `cyc`, `E`, `gal`, `exists_root`, `exists_sqd`, `toHostRaw` | `…/InertiaGaloisSymmetry/OfChar.lean:11–144` |
| `HostRaw` fields, `cmType` | `…/TotientGaloisClasses/ConjEMemHostFIff.lean:12–46,66` |
| `Frame.ofEquiv`, `ofGroup`, $\mathrm{ord}$, $a_0$, $n_0$ | `…/TotientGaloisClasses/FrameCyclicGenerator.lean:17–71`, `…/ZsmulGeneratorEqZeroOfProjection.lean:15–23,53–70` |
| `sgnN`, `exists_sign`, `q4`, `d4`, `cop_qd`, `jac_congr` | `…/TotientGaloisClasses/ArtinMapSecondEqJacobiSym.lean:15–36,157`, `…/ArtinMapSecondEqJacobiSymOfModEq.lean:9–72` |
| `HostHyp`, $H_e$, $G_0$, `hostGroup` | `src/Formalism/FrobeniusOrbits/Statement.lean:13–14,27–35,95–101` |
| Order formula, `ordAny` | `src/Development/AutomorphicArithmetic/CharacterBoxes/OrdAny.lean:6–31,86` |
| Producer call and its hypotheses | `src/Development/AutomorphicArithmetic/CharacterBoxes/FieldChi.lean:10–59` |
| Main-path wiring | `…/ShortNorms/supplyOfAdmOf.lean:28,74–115`, `…/CoprimeRanks/AdmChi.lean:11–20`, `…/CharacterBoxes/Imports.lean:9–12`, `…/ShortNorms/hostOfFieldOf.lean:96–121,159–186` |
| Choice of $\varphi_0$ | `src/Development/AutomorphicArithmetic/CoprimeRanks/SecondSetNoRelation.lean:55–80,87–104` |
| Even branch | `src/Development/AutomorphicArithmetic/CoprimeRanks/FieldAny.lean:23–51`, `…/ShortNorms/hostExOneOf.lean:46`, `…/InertiaGaloisSymmetry/ExistsHostAxEven.lean:10` |
| Second constructor and its embedding | `…/TotientGaloisClasses/ArtinMapSecondEqJacobiSym.lean:177–182,238–288`, `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/EqZeroOfNegEq.lean:95–103,147–149,254–271`, `src/Formalism/TameInertiaTowers/StatementField.lean:11–13`, `src/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleLayerExistsGenerators.lean:172–224`, `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HostExistenceOfChoices.lean:59–82` |
| Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474` | `Mathlib/NumberTheory/MulChar/Duality.lean:123,140–144`, `Mathlib/NumberTheory/NumberField/Cyclotomic/Galois.lean:60–63`, `Mathlib/FieldTheory/Galois/Basic.lean:421,431`, `Mathlib/FieldTheory/Extension.lean:316`, `Mathlib/Data/Set/Card.lean:692`; `isCyclic_of_injective` by name |

**Reading boundary.** R3 [Lean, read] covers the following:

- `EvenGrp.ann`, `mem_ann`, `B`, `card_B`, `xiW`, `xiW_surj`, `Good`, `exists_good`, `QS`, `good_QS`, `not_good`, `QS_dvd`, `QS_dvd_mul`, `QS_pos`, `xi`, `xi_unitsMap`, `xi_surj`, `dvd_of_dvd_QS` and `coprime_QS`;
- `ModData` with `cl`, `eta`, `cl_neg_one`, `projection_surjective`, `exists_gen`, `gen`, `hA_ker`, `frame`, `iso`, `ord_eq`, `toA` and its lemmas, `xiA`, `o_eq`, `w` and its lemmas, `art` and its lemmas, `art_surj`, `charData` and `host`;
- `AnyGrp.data`, `frame`, `o_eq` and `host`, and `ord_eq_mul`;
- `unitsMap_eq_iff`, `unitsMap_eq_one_iff` and `exists_unit_three`;
- `CharData`, `cyc`, `cyc_eq`, `res`, `E`, `gal`, `gal_restrict`, `gal_symm_apply`, `exists_root`, `exists_sqd` and `toHostRaw`;
- `exists_sign`, `q4`, `d4` and `cop_qd`;
- `exists_cmType`, `exists_hostNF` and `exists_host`;
- `layer_emb` and `layerEmb`;
- the call lines of `fieldChi`, `supplyOfAdmOf`, `admissible_ranks_of_CMDatum`, `hof_exists_host`, `exists_fieldRows_any_ord` and `EvenGrp.host`;
- the definitions of `HostRaw`, `Frame.ofGroup`, `HostHyp` and `IsLayer`, and the field list of `D7.hostRaw`.

Inherited without rereading: `HostRaw.der` and the six derived fields (§19.3.9), and the Gauss sum lemmas `gs_sq`, `sqrt_exists`, `sqrt_act`, `sgnN_val` and `sgnN_neg_one` (Chapter 5, §5.3.1.3). Chapter 5 also read `OfChar.lean:38–139`, `AnyFrame.lean:235–276,313–348` and `AnyLevel.lean:119–123` for the sign coordinates. They are reread here for the field construction. New in this subsection are the modulus, the frame, `art_surj` with `exists_unit_three`, the choice of $\varphi_0$, `layer_emb` and the wiring.

Named inputs at statement level [Lean]:

- `hostGroup` (`FrobeniusOrbitsProofs/CoprimeTwoPow.lean:219`) and `UpperTheory.Top.ordAny` (`CharacterBoxes/OrdAny.lean:86–107`) are read in [§19.3.12](#19312-the-finite-group-and-the-stable-frame-order).
- the `FieldRows` producers `psQ`, `exists_sqq`, `exact`, `QS_le` and `muPM`, and `keptInXp`, `exceptional_character_condition`, `kerChiAny` and `twistAny`;
- `winPairs` and `pairHyp` (Chapter 4), and `admissibleClassesTwistedChar`'s rank producer `exists_ranks_rankVal_frame`;
- for the second constructor: `galEquiv`, `ggIso`, `art0`, `exists_hostAx` and `layerExists`, read in §19.3.11;
- `der.principal` and `FieldRows.sqq`, used only through existence in `exists_hostNF`;
- Mathlib's `MulChar.subgroupOrderIsoSubgroupMulChar`, `isCyclic_of_injective`, `IsCyclic.exists_generator`, `Nat.chineseRemainder`, `galEquivZMod`, `IsGalois.normalAutEquivQuotient`, `QuotientGroup.quotientKerEquivOfSurjective`, `IntermediateField.nonempty_algHom_of_adjoin_splits`, `Set.nonempty_of_ncard_ne_zero` and `IsCyclotomicExtension.zeta`.

The claims that `hostExOneOf` and `CharData.toHostAx` have no callers rest on a text search of the pinned source. The three examples are textbook exposition, checked by a script, not archive instances [Expository]. Nothing here is a Lean kernel check; the reading is of source text at the pinned hash.

### 19.3.11 The layer host of the second constructor

**Motivation.** §19.3.10 read the raw host of the main supply, a fixed field inside $\mathbb Q(\zeta_N)$, and closed with a remark on a second constructor, `D7.hostRaw`, of which it read only the embedding lemma `layer_emb` and the field list. This constructor starts from a different object: an abstract number field $L$ generated by a primitive $2^{e+2}$-th root of unity $\zeta$ and by square roots $a$ of $-q$ and $b$ of $-d$. The archive's `layerExists` supplies such a field for every triple of parameters, and `exists_hostAx` turns one into a `HostAx` over every frame with injective projection $h$ and $e\ge2$, for every pair satisfying `HostHyp`. For this to work, three things must hold for one and the same layer. The Galois group of $E=\mathbb Q(\zeta+\zeta^{-1},a,b)$ must be the frame group, read off the three generators. The embedding of $L$ into $\mathbb Q(\zeta_N)$, which the archive picks by `Classical.choice`, must make the explicit Artin map compatible with that Galois group. And the roles of $\zeta$, $a$ and $b$ must match the three coordinates of the Artin map: the class of $u$ modulo $2^{e+2}$, the Legendre symbol at $q$ and the Legendre symbol at $d$.

This subsection proves these facts from the archive's proofs. It reads `layerExists` and, as the one load-bearing supply expanded in full, the Galois identification `galEquiv` behind the field `gal`, with its inputs `hostGalois`, `hostFixed` and `layerGalois`. The other arithmetic fields of `HostDer` stay named inputs. The subsection ends with the place where the construction enters the RH proof. It does not enter through `exists_hostAx`, which is absent from the exported closure, but through one sample host whose only role there is to show that a record type is inhabited.

Throughout, $n=e+2$, $T=2^n$, $N=Tqd$, $H_e=(\mathbb Z/T)^\times/\{\pm1\}$ is the archive's `HGrp e`, and $[u]$ is the class of $u$ in $H_e$. Put $G_0=\{\pm1\}\times\{\pm1\}$, $GG(e)=G_0\times H_e$ (the archive's `FrobeniusOrbits.GG e`) and $\mathrm{cc}=((-1,-1),1)$. For $x$ in a field with an automorphism $\sigma$, $s_\sigma(x)=1$ if $\sigma x=x$ and $s_\sigma(x)=-1$ otherwise (the archive's `sgn`). For a prime $p\equiv3\pmod4$ dividing $N$, $g_p\in\mathbb Q(\zeta_N)$ is the quadratic Gauss sum of §19.3.10, so $g_p^2=-p$ and $\tau_u(g_p)=\bigl(\tfrac up\bigr)g_p$, where $\tau_u$ is the automorphism of $\mathbb Q(\zeta_N)$ with $\tau_u(z_N)=z_N^{u}$.

**Example 1 (the layer for $(q,d,e)=(11,7,2)$).** This is the archive's `Formalism.L2.DIV.hostEx` over the frame `R0.toFrame` $=$ `cyclicFrame 2` (`src/Formalism/LocalToGlobal/Divisibility/NumbersLemmas.lean:1022–1032`). The pair satisfies `HostHyp`: $11\equiv3\pmod8$, $7\equiv7\pmod{16}$ and $-7\equiv4=2^2\pmod{11}$, so $\bigl(\tfrac{-7}{11}\bigr)=1$. The roles cannot be exchanged, since $7\not\equiv3\pmod8$ and `HostHyp 7 11` fails.

The level is $n=4$, so $T=16$ and $N=16\cdot11\cdot7=1232$. The layer is $L=\mathbb Q(\zeta_{16},\sqrt{-11},\sqrt{-7})$ with $\zeta=\zeta_{16}$, $a=\sqrt{-11}$, $b=\sqrt{-7}$. It has degree $32$, and $\sigma\mapsto(u_\sigma,s_\sigma(a),s_\sigma(b))$, where $\sigma(\zeta)=\zeta^{u_\sigma}$, identifies $\operatorname{Gal}(L/\mathbb Q)$ with $(\mathbb Z/16)^\times\times\{\pm1\}^2$. The lower bound $32$ comes from three non-squares in $\mathbb Q(\zeta_{16})$: $a^2=11\cdot(-1)$, $b^2=7\cdot(-1)$ and $(ab)^2=11\cdot7$, while $11$ and $7$ are unramified in $\mathbb Q(\zeta_{16})$.

The host field is $E=\mathbb Q(\theta,\sqrt{-11},\sqrt{-7})$ with $\theta=\zeta+\zeta^{-1}$, which is $2\cos(\pi/8)=\sqrt{2+\sqrt2}$ under $\zeta\mapsto e^{2\pi i/16}$. It is the fixed field of $\tau_0:\zeta\mapsto\zeta^{-1}$, $a\mapsto a$, $b\mapsto b$, and has degree $16$. Its automorphisms are labelled by $\mathrm{gal}_E(\sigma)=((s_\sigma(a),s_\sigma(b)),[u])$ with $\sigma(\theta)=\zeta^{u}+\zeta^{-u}$. Here $H_2=\{[1],[3],[5],[7]\}$ is cyclic of order $4$, generated by $[5]$, since $5^2=25\equiv-7$ and $5^3\equiv13\equiv-3\pmod{16}$. In `cyclicFrame 2` the group $A$ is $\mathbb Z/4$ with $h(t)=[5]^t$ (`frameCyc_h`), and `ggIso` rewrites $((s_1,s_2),[5]^t)$ as $((s_1,s_2),t)$.

An embedding $\iota:L\to\mathbb Q(\zeta_{1232})$ is determined by $\iota(\zeta)=z_N^{77k}$ with $k$ odd modulo $16$, $\iota(a)=\varepsilon_1g_{11}$ and $\iota(b)=\varepsilon_2g_7$ with signs $\varepsilon_i$. All $8\cdot2\cdot2=32$ choices occur: one embedding exists by `layer_emb`, and composing it with the $32$ elements of $\operatorname{Gal}(L/\mathbb Q)$ runs through all triples. They have the same image, and $\iota(E)=\mathbb Q(z_N^{77}+z_N^{-77},g_{11},g_7)$ is the fixed field of the $30$ units $u\equiv\pm1\pmod{16}$ with $\bigl(\tfrac u{11}\bigr)=\bigl(\tfrac u7\bigr)=1$. The Artin map is
$$\mathrm{art}_0(u)=\Bigl(\bigl(\bigl(\tfrac u{11}\bigr),\bigl(\tfrac u7\bigr)\bigr),\ [u]\Bigr),\qquad \mathrm{art}_0(-1)=((-1,-1),[15])=((-1,-1),[1])=\mathrm{cc}.$$
Take $u=3$. Since $3\equiv5^2\pmod{11}$ and $3$ is not a square modulo $7$, $\mathrm{art}_0(3)=((1,-1),[3])$. The automorphism $\sigma$ of $E$ with this label sends $\theta\mapsto\zeta^3+\zeta^{-3}$, $a\mapsto a$, $b\mapsto-b$. On the other side, $\tau_3$ sends $\iota(\zeta)=z_N^{77k}$ to $z_N^{231k}=\iota(\zeta)^3$, $\iota(a)=\varepsilon_1g_{11}$ to $\varepsilon_1\bigl(\tfrac3{11}\bigr)g_{11}=\iota(a)$ and $\iota(b)$ to $\varepsilon_2\bigl(\tfrac37\bigr)g_7=-\iota(b)$. So $\iota(\sigma x)=\tau_3(\iota x)$ on the three generators, for each of the $32$ embeddings. This is `art_spec` at $u=3$. The conjugation $\mathrm{gal}_E^{-1}(\mathrm{cc})$ is $\tau_{-1}|_E$: it negates $a$ and $b$ and fixes $\theta$. The maximal real subfield is $F=\mathbb Q(\theta,ab)=\mathbb Q(\sqrt{2+\sqrt2},\sqrt{77})$, of degree $8$, and the CM type $\Phi_\delta$ of $\delta=b$ consists of $8$ of the $16$ embeddings of $E$.

The remaining raw fields are $QS=16$, so that `tower_dvd` is trivial, `QS_coprime` holds because $77$ is odd and `QS_split` is vacuous, and `cycZeta` $=z_{1232}$. The instance is a `HostAx`, which is all the archive defines, and not a complete `Host R0`: the field `qd_big` requires $4\cdot15\cdot9+1=541<q$ and $541<d$. It is a conditional model for Theorem 19.3.11, not a host from which the archive builds a `Host`. [Expository]

**Example 2 (the archive's sample host, $(q,d,e)=(571,599,2)$).** `src/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleLayerExistsGenerators.lean:149–331` builds a complete host over the same frame `R0.toFrame`. The pair satisfies `HostHyp`: $571=8\cdot71+3$, $599=16\cdot37+7$, and $-599\equiv543\equiv63^2\pmod{571}$. Again `HostHyp 599 571` fails, since $599\equiv7\pmod8$.

The layer is chosen in four steps from one existence statement. `layer0_ex` is `layerExists 4 571 599` (lines 149–150). `L0` is its first witness, a type (line 152); its field and number-field structures are the next two witnesses (lines 154–159). Then $\zeta_0$, $a_0$ and $b_0$ are chosen one at a time, each from the existence statement left by the previous choice (lines 161–169), which yields `layer0 : IsLayer 4 571 599 ζ0 a0 b0` (line 170). The level and degrees are those of Example 1: $T=16$, $[L_0:\mathbb Q]=32$, $E=\mathbb Q(\zeta_0+\zeta_0^{-1},\sqrt{-571},\sqrt{-599})$ of degree $16$. Now $N=16\cdot571\cdot599=5{,}472{,}464$, $(\mathbb Z/N)^\times$ has $2{,}726{,}880$ elements, and $\ker\mathrm{art}_0$ has $170{,}430$. An embedding sends $\zeta_0$ to $z_N^{342029k}$ with $342029=571\cdot599$ and $k$ odd, $a_0$ to $\pm g_{571}$ and $b_0$ to $\pm g_{599}$.

`hostAx0` is `D7.hostAx R0.toFrame exampleRanks_h_injective hostHyp0 (le_refl 2) layer0` (lines 201–202), and `H0 : Host R0` (lines 207–262) adds the remaining fields. Here `sqq` is $a_0$, `flPS` and `QS_exact` come from `D7.psQ` and `D7.exact`, and `QS_le` is $2^4\le4^2$, since `R0.n` $=4$. `qd_big` holds since $541<571$ and $541<599$. `splitBound` is $2$, so `split_small` and `small_le` are vacuous. `φ₀` is `hostAx0_cm_nonempty.some`, one of the $8$ elements of $\Phi_\delta$, and `𝔟` is `der.principal.choose`. The level primes are $751$, $991$, $413718278401$, $603339156001$ and a $116$-digit number $T_0$, which the archive proves prime by `prime_large` (a named input). The number $T_0=1+599e_0^2$ is the norm of $\pi_0=1+e_0b_0$, because $\pi_0\,\overline{\pi_0}=1-e_0^2b_0^2=1+599e_0^2$. Since $e_0=972\cdot16\cdot571\cdot599\cdot(413718278401\cdot603339156001)^2$, the element $\pi_0$ is $\equiv1$ modulo $QS\cdot q\cdot d\cdot(g_0g_1)^2$, where $(g_0,g_1)=(413718278401,603339156001)$ (lines 264–331). This is a complete archive host for the example ranks `R0`, and it is the only application of the second constructor that lies in the exported RH proof (Proposition 19.3.11 below). [Expository]

The script `check_layer_hosts.py` in the run directory recomputes both examples by finite group arithmetic: `HostHyp`, the image and fibres of the Galois labelling inside $(\mathbb Z/N)^\times$, the kernel of $\mathrm{art}_0$, `art_neg_one`, `art_d`, `art_q`, the order of $[5]$, the Gauss sums, `art_spec` on the three generators for all $32$ embeddings (all units for Example 1, $1969$ units for Example 2), the size of $\Phi_\delta$, and the arithmetic of $T_0$, $e_0$ and the modulus. It checks $T_0$ by Miller–Rabin with twelve bases. It ran in 3.8 s of CPU time.

**Definitions.** Let $n\ge1$ and let $q,d$ be natural numbers.

1. *Layer* (`IsLayer n q d ζ a b`, `src/Formalism/TameInertiaTowers/StatementField.lean:11–13`). A field $L$ over $\mathbb Q$ (a number field in every use) with $\zeta,a,b\in L$ such that $\zeta$ is a primitive $2^n$-th root of unity, $a^2=-q$, $b^2=-d$ and $L=\mathbb Q(\zeta,a,b)$. `LayerExists` (lines 32–33) is the statement that a layer which is a number field exists for all $n,q,d$.
2. *Galois labelling of the layer* (`galMap`, lines 20–22). For $\sigma\in\operatorname{Gal}(L/\mathbb Q)$ let $u_\sigma\in(\mathbb Z/2^n)^\times$ be given by $\sigma(\zeta)=\zeta^{u_\sigma}$ (Mathlib's `autToPow`), and $\mathrm{gal}_L(\sigma)=(u_\sigma,s_\sigma(a),s_\sigma(b))\in(\mathbb Z/2^n)^\times\times\{\pm1\}\times\{\pm1\}$, the archive's `GalL n` (`src/Formalism/TameInertiaTowers/StatementGroup.lean:8`). `HypOdd q d` (line 24) says that $q\ne d$ are odd primes.
3. *Host field and its labelling* (`src/Formalism/FrobeniusOrbits/Statement.lean:53–84`). For $n=e+2$ put $\theta=\zeta+\zeta^{-1}$ and $E=\mathbb Q(a,b)\vee\mathbb Q(\theta)$ (`hostE`). For $\sigma\in\operatorname{Gal}(E/\mathbb Q)$ put $\mathrm{gal}_E(\sigma)=((s_\sigma(a),s_\sigma(b)),\mathrm{hPart}(\sigma))\in GG(e)$ (`galE`). Here `hPart` $\sigma$ is $[u]$ for a unit $u$ with $\sigma(\theta)=\zeta^{u}+\zeta^{-u}$, chosen by `Classical.choose` when such $u$ exists, and $1$ otherwise.
4. *Artin map* (`art0`, `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ArtinMapSecondEqJacobiSym.lean:120–122`). For $q,d$ with `HostHyp q d`, $\mathrm{art}_0:(\mathbb Z/N)^\times\to GG(e)$, $u\mapsto\bigl(\bigl(\bigl(\tfrac uq\bigr),\bigl(\tfrac ud\bigr)\bigr),[u\bmod T]\bigr)$, a product of homomorphisms.
5. *Transport to the frame* (lines 81–106). For a frame $\varphi$ with injective $h:A\to H_e$, `hIso` is $h$ viewed as an isomorphism $A\cong H_e$ (it is onto by `h_surj`), `ggIso` $:GG(e)\cong\varphi.GG=G_0\times A$ is the identity on $G_0$ times `hIso`$^{-1}$, and `ord_eq` gives $\mathrm{ord}=|A|=|H_e|=2^e$, the last equality from `hostGroup`.
6. *The layer host* (lines 238–288; `…/NonemptyFieldAxiomsCyclicPow.lean:537–676`). For $\varphi$ as in (5) with $e=\varphi.e\ge2$, `hH : HostHyp q d` and a layer `h` at level $e+2$, `D7.hostRaw φ hinj hH he h` is the raw host whose fields are listed in Theorem 19.3.11, `D7.hostDer` proves `HostDer` for it, and `D7.hostAx` $:=\langle$`hostRaw`, `hostDer`$\rangle$. The theorem `exists_hostAx` (lines 669–676) obtains a layer from `layerExists (φ.e + 2) q d` and returns `D7.hostAx` together with the values of $q$, $d$, `QS` and six further properties.

**Lemma 1 (the layer exists).** For all $n,q,d\in\mathbb N$ there is a number field $L$ with a layer $(\zeta,a,b)$, `IsLayer n q d ζ a b`. No hypothesis on $n,q,d$ is needed.

*Proof.* Let $f=\Phi_{2^n}(X)\,(X^2+q)(X^2+d)\in\mathbb Q[X]$, where $\Phi_{2^n}$ is the cyclotomic polynomial, and let $L$ be a splitting field of $f$ over $\mathbb Q$. It has characteristic $0$ and finite degree, so it is a number field. Since $f$ splits in $L$, so does each of its three factors. $\Phi_{2^n}$ has degree $\varphi(2^n)>0$, so it has a root $\zeta$ in $L$, and in characteristic $0$ a root of $\Phi_{2^n}$ is a primitive $2^n$-th root of unity. The quadratic factors have roots $a$, $b$ with $a^2=-q$, $b^2=-d$. A splitting field is generated by the roots of $f$. Each root is a primitive $2^n$-th root of unity, hence a power of $\zeta$, or a root of $X^2+q$, hence $\pm a$, or a root of $X^2+d$, hence $\pm b$. So $L=\mathbb Q(\zeta,a,b)$. $\square$ [Lean, read] (`src/Formalism/TameInertiaTowers/CentralOrderTwo/Galois.lean:307–366`)

**Lemma 2 (square roots that ramify).** Let $M\ge1$, let $K=\mathbb Q(\zeta_M)$, let $p$ be a prime with $p\nmid M$, and let $m\in\mathbb Z$ with $p\nmid m$. Then $pm$ is not a square in $K$.

*Proof.* Suppose $x^2=pm$ with $x\in K$. Then $x$ is a root of $X^2-pm$, so it lies in $\mathcal O_K$. Let $P$ be a prime of $\mathcal O_K$ above $p$. Because $p\nmid M$, the prime $p$ is unramified in $K$, so the ramification index of $P$ over $p$ is $1$. Now $x^2=pm\in P$, and $P$ is prime, so $x\in P$ and $x^2\in P^2$. Choose integers $s,t$ with $sm+tp=1$. Then $p=s\,pm+t\,p^2=s\,x^2+t\,p^2\in P^2$, since $p\in P$. So $p\mathcal O_K\subseteq P^2$ and the ramification index is at least $2$, a contradiction. $\square$ [Lean, read] (`…/CentralOrderTwo/Galois.lean:10–62`; the unramifiedness is Mathlib's `IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd`, used at statement level) [Milne, *Algebraic Number Theory* v3.08, Theorem 6.4(c), p. 99](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Lemma 3 (the Galois group of the layer).** Let $n\ge1$, let `HypOdd q d` hold, and let $(L,\zeta,a,b)$ be a layer. Then $L/\mathbb Q$ is Galois of degree $2^{n+1}$, and $\mathrm{gal}_L:\operatorname{Gal}(L/\mathbb Q)\to(\mathbb Z/2^n)^\times\times\{\pm1\}^2$ is a group isomorphism.

*Proof.* (1) *Galois.* The roots of $f_0=(X^{2^n}-1)(X^2+q)(X^2+d)$ are the powers of $\zeta$ and $\pm a$, $\pm b$, all in $L$, and they generate $L$. So $L$ is a splitting field of $f_0$ over $\mathbb Q$. In characteristic $0$ the product of the distinct irreducible factors of $f_0$ is separable and has the same splitting field, so $L/\mathbb Q$ is Galois. [Milne, *Fields and Galois Theory* v5.10, Theorem 3.10, p. 37](https://www.jmilne.org/math/CourseNotes/FT.pdf)

(2) *Homomorphism.* $\sigma\mapsto u_\sigma$ is a homomorphism. Since $\sigma(a)^2=-q$, $\sigma(a)=\pm a$ and $\sigma(a)=s_\sigma(a)\,a$ with $a\ne0$. Hence $s_{\sigma\tau}(a)=s_\sigma(a)s_\tau(a)$, by checking the four sign cases, and likewise for $b$.

(3) *Injective.* An automorphism is determined by its values on the generators $\zeta,a,b$, and $\mathrm{gal}_L(\sigma)$ determines them: $\sigma(\zeta)=\zeta^{u_\sigma}$, $\sigma(a)=s_\sigma(a)a$, $\sigma(b)=s_\sigma(b)b$.

(4) *Lower bound.* Let $K=\mathbb Q(\zeta)\subseteq L$, a cyclotomic field of degree $\varphi(2^n)=2^{n-1}$. The primes $q$ and $d$ are odd, so they do not divide $2^n$, and Lemma 2 applies with $M=2^n$. It shows that none of $a$, $b$, $ab$ lies in $K$: $a^2=q\cdot(-1)$ with $q\nmid-1$, $b^2=d\cdot(-1)$, and $(ab)^2=q\cdot d$ with $q\nmid d$ because $q\ne d$ are primes. By Galois theory, an element outside $K$ is moved by some automorphism fixing $K$. This gives $\sigma_1,\sigma_2,\sigma_3\in\operatorname{Gal}(L/K)$ moving $a$, $b$, $ab$ respectively. Their sign pairs $v_i=(s_{\sigma_i}(a),s_{\sigma_i}(b))$ satisfy: the first coordinate of $v_1$ is $-1$, the second coordinate of $v_2$ is $-1$, and the product of the coordinates of $v_3$ is $-1$, because $\sigma_3(ab)=s_{\sigma_3}(a)s_{\sigma_3}(b)\,ab\ne ab$. Every element of $\{\pm1\}^2$ is $1$, one of the $v_i$, or a product of two of them, as a check of the cases shows (`klein_four_cover`). The third element is needed when $v_1=v_2=(-1,-1)$. So the sign map restricted to $\operatorname{Gal}(L/K)$ is onto $\{\pm1\}^2$, and $[L:K]=|\operatorname{Gal}(L/K)|\ge4$. Hence $[L:\mathbb Q]=[L:K][K:\mathbb Q]\ge4\cdot2^{n-1}=2^{n+1}$.

(5) The target has $\varphi(2^n)\cdot4=2^{n+1}$ elements (`card_galL`, using $n\ge1$), and $|\operatorname{Gal}(L/\mathbb Q)|=[L:\mathbb Q]\ge2^{n+1}$. An injective map from a set of at least $2^{n+1}$ elements into one of $2^{n+1}$ elements is bijective, and the degree is $2^{n+1}$. $\square$ [Lean, read] (`…/CentralOrderTwo/Galois.lean:64–130,136–305`; Mathlib's `IntermediateField.adjoin.finrank`, `cyclotomic_eq_minpoly_rat`, `IsGalois.fixedField_fixingSubgroup`, `IsGalois.card_fixingSubgroup_eq_finrank` and `IsGalois.card_aut_eq_finrank` at statement level) [Milne, *Algebraic Number Theory* v3.08, Theorem 6.4(a), p. 99](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Lemma 4 (the host field and its Galois group).** Let `HypOdd q d` hold and let $(L,\zeta,a,b)$ be a layer at level $n=e+2$. Let $\tau_0\in\operatorname{Gal}(L/\mathbb Q)$ be the element with $\mathrm{gal}_L(\tau_0)=(-1,1,1)$ (`tau0`).

1. $\tau_0$ has order $2$, and $E=\mathbb Q(\theta,a,b)=L^{\langle\tau_0\rangle}$.
2. $E/\mathbb Q$ is Galois of degree $2^{e+2}$.
3. Every $\sigma\in\operatorname{Gal}(E/\mathbb Q)$ is the restriction of some $\tau\in\operatorname{Gal}(L/\mathbb Q)$, and for every such $\tau$, $\mathrm{gal}_E(\sigma)=((s_\tau(a),s_\tau(b)),[u_\tau])$.
4. $\mathrm{gal}_E$ is a group isomorphism $\operatorname{Gal}(E/\mathbb Q)\cong GG(e)$. This is `galEquiv`.
5. For every $\sigma$: $\sigma(a)=s\,a$ and $\sigma(b)=s'\,b$, where $(s,s')$ is the $G_0$-coordinate of $\mathrm{gal}_E(\sigma)$, and the $H_e$-coordinate equals $[u]$ if and only if $\sigma(\theta)=\zeta^{u}+\zeta^{-u}$.

*Proof.* The key identity is that, for nonzero $x,y$ in a field, $x+x^{-1}=y+y^{-1}$ holds exactly when $x=y$ or $xy=1$. Indeed $(x-y)(xy-1)=xy\bigl((x+x^{-1})-(y+y^{-1})\bigr)$. Applied to powers of $\zeta$ it says $\zeta^{u}+\zeta^{-u}=\zeta^{v}+\zeta^{-v}$ if and only if $u\equiv\pm v\pmod T$ (`trace_eq_iff_units`).

(1) $\tau_0$ exists and is unique by Lemma 3, which applies since $n\ge2\ge1$. It fixes $a$ and $b$ and sends $\zeta$ to $\zeta^{-1}$, so it fixes $\theta$. It is not the identity, because $-1\not\equiv1\pmod T$ for $T\ge4$, and $\tau_0^2$ has label $(1,1,1)$, so $\tau_0^2=1$. Every generator of $E$ is fixed by $\tau_0$, so $E\subseteq L^{\langle\tau_0\rangle}$. Conversely, let $\sigma$ fix $E$. Then $\zeta^{u_\sigma}+\zeta^{-u_\sigma}=\sigma(\theta)=\theta$ gives $u_\sigma=\pm1$, and $s_\sigma(a)=s_\sigma(b)=1$. So $\mathrm{gal}_L(\sigma)$ is $(1,1,1)$ or $(-1,1,1)$, and $\sigma\in\{1,\tau_0\}$. The subgroup fixing $E$ is therefore $\langle\tau_0\rangle$, and by the Galois correspondence $E=L^{\langle\tau_0\rangle}$.

(2) By Artin's theorem $[L:E]=|\langle\tau_0\rangle|=2$, so $[E:\mathbb Q]=2^{n+1}/2=2^{e+2}$. $\operatorname{Gal}(L/\mathbb Q)$ is abelian, since $\mathrm{gal}_L$ embeds it in an abelian group. So $\langle\tau_0\rangle$ is normal and its fixed field $E$ is Galois over $\mathbb Q$. [Milne, *Fields and Galois Theory* v5.10, Corollary 3.11, p. 38, and Theorem 3.17, pp. 39–40](https://www.jmilne.org/math/CourseNotes/FT.pdf)

(3) $L/\mathbb Q$ is normal, so $\sigma$ extends to $L$ (Mathlib's `AlgEquiv.liftNormal`). For a lift $\tau$, $\sigma x=x$ if and only if $\tau x=x$ for $x\in E$, so $s_\sigma=s_\tau$ on $a$ and $b$. Also $\sigma(\theta)=\tau(\theta)=\zeta^{u_\tau}+\zeta^{-u_\tau}$. The class chosen by `hPart` is some $[u]$ with $\zeta^{u}+\zeta^{-u}=\sigma(\theta)$, so $[u]=[u_\tau]$ by the key identity.

(4) For $\sigma,\sigma'$ with lifts $\tau,\tau'$, the product $\tau\tau'$ lifts $\sigma\sigma'$, so (3) and Lemma 3 give multiplicativity. If $\mathrm{gal}_E(\sigma)=\mathrm{gal}_E(\sigma')$, the lifts have the same signs and $u_\tau=\pm u_{\tau'}$. If $u_\tau=u_{\tau'}$ then $\tau=\tau'$. If $u_\tau=-u_{\tau'}$ then $\tau=\tau'\tau_0$, and $\tau_0$ fixes $E$. In both cases $\sigma=\sigma'$. Given $((s_1,s_2),[u])$, let $\tau$ have $\mathrm{gal}_L(\tau)=(u,s_1,s_2)$; its restriction to the normal subfield $E$ (Mathlib's `AlgEquiv.restrictNormal`) has the given label by (3).

(5) If $\sigma(a)\ne a$ then $\sigma(a)=-a$, because $\sigma(a)^2=a^2$. The statement for $\theta$ is (3) and the key identity. $\square$ [Lean, read] (`src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/Galois.lean:19–91,97–193,213–419`, `src/Formalism/FrobeniusOrbits/RealSubfieldLeCompositum.lean:19–47,80–99,179–273`)

**Lemma 5 (the Artin map under every embedding).** Let `HostHyp q d` hold, let $(L,\zeta,a,b)$ be a layer at level $n=e+2$, and let $\iota:L\to\mathbb Q(\zeta_N)$ be any $\mathbb Q$-algebra map. Let $u\in(\mathbb Z/N)^\times$ and let $\tau\in\operatorname{Gal}(\mathbb Q(\zeta_N)/\mathbb Q)$ satisfy $\tau(w)=w^{u}$ for every $N$-th root of unity $w$. If $\sigma\in\operatorname{Gal}(E/\mathbb Q)$ has $\mathrm{gal}_E(\sigma)=\mathrm{art}_0(u)$, then $\iota(\sigma x)=\tau(\iota x)$ for all $x\in E$.

*Proof.* Both sides are $\mathbb Q$-algebra maps $E\to\mathbb Q(\zeta_N)$, and $E$ is generated by $\theta,a,b$ (Lemma 4(1)). So it suffices to compare them on these three elements.

At $\theta$: the $H_e$-coordinate of $\mathrm{art}_0(u)$ is $[v]$ with $v=u\bmod T$, so $\sigma(\theta)=\zeta^{v}+\zeta^{-v}$ by Lemma 4(5) and $\iota(\sigma\theta)=\iota(\zeta)^{v}+\iota(\zeta)^{-v}$. Since $\iota(\zeta)^{T}=1$, $\iota(\zeta)$ is an $N$-th root of unity, so $\tau(\iota\theta)=\iota(\zeta)^{u}+\iota(\zeta)^{-u}$, and $\iota(\zeta)^{u}=\iota(\zeta)^{v}$.

At $a$: by Lemma 4(5) and the definition of $\mathrm{art}_0$, $\sigma(a)=\bigl(\tfrac uq\bigr)a$, so $\iota(\sigma a)=\bigl(\tfrac uq\bigr)\iota(a)$. On the other side $\iota(a)^2=-q$ in $\mathbb Q(\zeta_N)$. Since $q\equiv3\pmod4$, $g_q$ is a square root of $-q$ there, so $\iota(a)=\pm g_q$ and $\tau(\iota a)=\bigl(\tfrac uq\bigr)\iota(a)$ (`sqrt_act`, read in [Chapter 5, §5.3.1.3](05-the-square-root-barrier-core-gm.md#5313-the-second-host-sign-from-a-quadratic-gauss-sum)). The case of $b$ is the same with $d$ in place of $q$, using $d\equiv3\pmod4$. $\square$ [Lean, read] (`…/TotientGaloisClasses/ArtinMapSecondEqJacobiSym.lean:15–77,184–224`)

No property of $\iota$ other than being a $\mathbb Q$-algebra map is used. This is why the archive can take `layerEmb` $:=$ `Classical.choice (layer_emb …)` (lines 177–182): every one of the $2^{e+3}$ embeddings gives the same compatibility. What the proof does use is that $\mathrm{gal}_E$ and $\mathrm{art}_0$ read the same generators in the same roles: $\zeta$ for the class modulo $T$, $a$ for the symbol at $q$, $b$ for the symbol at $d$.

**Theorem 19.3.11 (the layer host).** Let $\varphi$ be a frame with injective $h$ and $e=\varphi.e\ge2$. Let $q,d$ satisfy `HostHyp q d`, let $(L,\zeta,a,b)$ be a layer at level $e+2$ for $(q,d)$, and let $\iota:L\to\mathbb Q(\zeta_N)$ be a $\mathbb Q$-algebra map. Such a layer exists by Lemma 1 and such a map by `layer_emb`. Read off this one layer and this one map, the following data form a raw host $H$ over $\varphi$:

- `q` $=q$, `d` $=d$, `QS` $=T=2^{e+2}$, `hyp` and `two_le_e` the given hypotheses;
- `E` $=\mathbb Q(\theta,a,b)\subseteq L$ with `galois` from Lemma 4(2), and `gal` $=$ `ggIso` $\circ\,\mathrm{gal}_E$;
- `sqd` $=b$, so that `sqd_sq` is $b^2=-d$ and `gal_sqd` is Lemma 4(5);
- `cycEmb` $=\iota|_E$, `cycZeta` $=z_N$, and `art` $=$ `ggIso` $\circ\,\mathrm{art}_0$.

Moreover:

1. $[E:\mathbb Q]=2^{e+2}=4\,\mathrm{ord}$, and `conj` $=\mathrm{gal}^{-1}(\varphi.\mathrm{cc})$ is the automorphism with label $\mathrm{cc}$. It negates $a$ and $b$ and fixes $\theta$.
2. The archive's `D7.hostRaw φ hinj hH he h` is $H$ for $\iota=$ `layerEmb`, an embedding chosen by `Classical.choice`. Every field except `cycEmb` is independent of this choice, and the theorem holds for each of the $2^{e+3}$ embeddings.
3. `hostDer` proves the thirty fields of `HostDer H`, so `D7.hostAx` is a `HostAx φ`, conditionally on the producers named in the table after the proof. Of these fields, `finrank_E`, `ps_root` and `art_ch` follow from Lemma 4 and the definition of $\mathrm{art}_0$, and `art_surj` is `art0_surjective`. `cm`, `conj_iff`, `finrank_F`, `mem_F` and `cmType` come from the derivations `hostConj_of`, `hostReal_of` and `hostCMType_of`, whose only hypotheses are `hostGalois` and `hostGalSpec`, that is, Lemmas 3–4. `ps_d` and the twenty arithmetic fields use the full `HostHyp`.
4. `exists_hostAx φ hinj he hH` holds. It gives some $H':$ `HostAx φ` with $H'.q=q$, $H'.d=d$, $H'.QS=2^{e+2}$, `φ.TwoGroup`, `CoprimeFifteen`, `MuPM` when $q\ne3$, `PsQ`, `Exact`, and an $s\in E$ with $s^2=-q$ and $\sigma(s)=\epsilon\,s$ for all $\sigma$, where $\epsilon$ is the first sign of $\mathrm{gal}(\sigma)$. The witness is $H'=$ `D7.hostAx` for a layer obtained from `layerExists (φ.e + 2) q d`, with $s=a$.

*Proof.* The values are those of `hostRaw` (`ArtinMapSecondEqJacobiSym.lean:238–288`). We check the twenty-six fields of `HostRaw` (`ConjEMemHostFIff.lean:12–46`).

*Arithmetic fields.* `QS_pos` and `tower_dvd` hold because `QS` is $2^{e+2}$. `QS_coprime` holds because $q$ and $d$ are odd (`coprime_two`). `QS_split` is vacuous, since the only prime dividing `QS` is $2$.

*Field and labelling.* `E` carries the field and number-field structures of a subfield of $L$ (the fields `instField` and `instNF`). `galois` is Lemma 4(2). `gal` is the composite of the isomorphisms of Lemma 4(4) and Definition 5. `sqd_sq` is the clause $b^2=-d$ of `IsLayer`. `gal_sqd` is Lemma 4(5), because `ggIso` does not change the $G_0$-coordinate (`ggIso_fst`).

*Cyclotomic fields.* `cycEmb` is $\iota$ composed with the inclusion of $E$. `cycZeta` and `cycZeta_prim` are Mathlib's fixed primitive root $z_N$. For `art_spec`, suppose $\tau(z_N)=z_N^{u}$. Every $N$-th root of unity is a power $z_N^{i}$, and $\tau(z_N^{i})=(z_N^{i})^{u}$. The automorphism $\sigma=\mathrm{gal}^{-1}(\mathrm{art}(u))$ has $\mathrm{gal}_E(\sigma)=\mathrm{art}_0(u)$, since `ggIso` is injective. So Lemma 5 applies. For `art_neg_one`: since $q\equiv d\equiv3\pmod4$, $\bigl(\tfrac{-1}q\bigr)=\bigl(\tfrac{-1}d\bigr)=-1$ (`sgnN_neg_one`), and $[-1]=1$ in $H_e$. So $\mathrm{art}_0(-1)=\mathrm{cc}$, and `ggIso` maps $\mathrm{cc}$ to $\varphi.\mathrm{cc}$ (`ggIso_mk_one`). `art_h` says that the $H_e$-image of the frame coordinate of $\mathrm{art}(u)$ is $[u\bmod T]$, which holds by definition (`artinMap_dyadic_eq`, `hH_ggIso`). For `art_d`, $u\equiv1\pmod{Tq}$ makes the $q$-symbol and the class trivial, so $\mathrm{art}_0(u)$ is $1$ or $((1,-1),1)$, which is $\varphi.\mathrm{iod}$. For `art_q`, $u\equiv1\pmod{Td}$ makes the class trivial, and signs square to $1$. This accounts for all twenty-six fields.

(1) is Lemma 4(2) with `ord_eq`, and the label $\mathrm{cc}$ means $s(a)=s(b)=-1$ and class $1$. (2) holds because Lemma 5 is proved for an arbitrary $\iota$, and no other field mentions $\iota$. (3) is the term `hostDer` (`NonemptyFieldAxiomsCyclicPow.lean:537–649`). `finrank_E` is `finrank_cmField`, which is Lemma 4(2), rewritten by `ord_eq`. `ps_root` is $\langle a$, $a\ne0$, `gal_sqq`$\rangle$, and `gal_sqq` is Lemma 4(5). `art_ch` reads the second coordinate of $\mathrm{art}_0$. `art_surj` composes `ggIso` with `art0_surjective` (`ArtinMapSecondEqJacobiSymOfModEq.lean:240–246`). The latter is the Chinese remainder argument of Lemma 3(6) in §19.3.10, here with $Q=T$, so that no twist is needed and $\gcd(T,qd)=1$ is automatic. The other fields are as tabulated. (4) is `exists_hostAx` (lines 669–676). Its proof destructs `layerExists (φ.e + 2) q d`, takes `D7.hostAx`, supplies the three values by `rfl`, and supplies the six properties from `twoGroup` (that is, `ord_eq`), `coprimeFifteen_of_coprime`, `muPM`, `psQ`, `exact` and $\langle a$, `sqq_sq`, `gal_sqq`$\rangle$ (lines 506–535, 653–660). $\square$ [Lean, read] for the raw fields, the Galois fields and the assembly; [Lean] for the named producers below.

| `HostDer` fields | Producer in `hostDer` | Inputs | Reading |
|---|---|---|---|
| `finrank_E`, `ps_root`, `art_ch` | `finrank_cmField`, `gal_sqq`, `artinMap_second_eq_jacobiSym` | Lemmas 3–4, `HypOdd` | [Lean, read] |
| `art_surj` | `art0_surjective` | CRT, $q\equiv d\equiv3\pmod 4$ | cited from §19.3.10 |
| `cm`, `conj_iff`, `finrank_F`, `mem_F`, `cmType` | `isCMField_hostE`, `isConj_iff_galE`, `finrank_hostF`, `conjE_mem_hostF_iff`, `Final.cmType` | `hostConj_of`, `hostReal_of`, `hostCMType_of` applied to `hostGalois`, `hostGalSpec` | derivations [Lean] |
| `ps_d` | `jac_dq` | `HostHyp` | [Lean] |
| `frob`, `frob_any`, `inertia`, `decomp`, `inertia_d`, `decomp_typeI`, `decompConj`, `unramEF`, `splitK`, `ordinary`, `eta` | `Final.frob`, `frob_art`, `frob_any_art`, `inertia_art`, `decomp_art`, `hostInertia`, `PfN.stab_Psi`, `hostDecompConj`, `hostUnramEF`, `splitK_E`, `hostOrdinary`, `hostEta` | `HostHyp` | [Lean] |
| `diffSupport`, `principal`, `unimodular`, `discr_sq`, `discr_primes`, `rd_ge`, `rd_le`, `rd_sq_ge`, `norm_mu` | `hostDiffSupport`, `principal_stable`, `hostUnimodular`, `hostDiscr_of discriminant_real_subfield`, `real_ge`, `real_le`, `real_sq`, `rd_eq`, `norm_mu` | `HostHyp` | [Lean] |

**Proposition 19.3.11 (where the construction is used).**

1. `exists_hostAx` has three callers: `GlobalTheory.EX.HostExist.exists_host` (`src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HostExistenceOfChoices.lean:59–95`), `UpperTheory.Host.exists_host_of_injective` (`src/Development/AutomorphicArithmetic/PrimeDiscriminants/ExistsHost.lean:98–174`) and `exists_host_with_primes_cyclic_two_power` (`…/PrimeDiscriminants/ExistsHostWithPrimesCyclicTwoPower.lean:53–85`). The first two complete the `HostAx` to a `Host` directly. They take `φ₀ := hcm.some` with the nonemptiness argument of Lemma 6 of §19.3.10, `𝔟` from `der.principal`, and `QS_le` from `qs_le`, which is $2^{e+2}\le2^{2e}$ and uses $e\ge2$; `small_le` is vacuous because `QS` is a power of $2$. The third passes the `HostAx` with a `FieldRows` record to `admissible_ranks_of_CMDatum`, the completion of §19.3.10, and relevels the result. In `exists_host_of_injective` the pair comes from Dirichlet's theorem on primes in progressions (Mathlib's `Nat.forall_exists_prime_gt_and_zmodEq`). With $P=1\cdot3\cdots(2B-1)$, a prime $d\equiv8P-1\pmod{16P}$ has $d\equiv7\pmod{16}$ and $\bigl(\tfrac{-d}p\bigr)=1$ for the odd primes $p\le B$. A prime $q\equiv1+6d\pmod{8d}$ then has $q\equiv3\pmod8$ and $\bigl(\tfrac{-d}q\bigr)=\bigl(\tfrac qd\bigr)=1$ by quadratic reciprocity (lines 44–96).
2. None of these three callers is a name of DeDeo's five-root main-theorem export, and neither are `exists_hostAx`, `HostExist.exists_hostGood`, `HostExist.hostEx`, `GlobalTheory.T.host_existence_of_choices` and the wrappers `exists_host_over_cyclic_two_power` and `nonempty_host_over_cyclic_two_power`. A text search of the pinned source finds four further applications of the constructor `D7.hostAx`: `Formalism.L2.DIV.hostEx` (Example 1), `GlobalTheory.Mem.Explicit.ax` (`src/Development/AbelianVarietyTheory/Definitions/Foundations/FoundationsPrimeFact.lean:119`), `Inhab.Arith.ax` (`src/Formalism/SharpRestriction/InertJacobiLevels/HostFam.lean:245–246`) and `Examples₂.hostAx0` (Example 2). Of all these, only `hostAx0` is in the export. [DeDeo, V8](../sources/SOURCES.md#v8) [Checked]
3. The second constructor reaches `riemannHypothesis` through the sample host of Example 2. `D7.hostAx`, `D7.hostRaw`, `D7.hostDer`, `layerEmb`, `layer_emb`, `art0`, `art0_surjective`, `galEquiv` and the compatibility lemma of Lemma 5 are reachable, each by a path through `Examples₂.H0` and `GlobalTheory.MemLoc.record_nonempty`. That theorem proves `Nonempty D7` from `exampleRecord`, a record built from `H0`, $T_0$, $\pi_0$ and a local datum (`src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalGapNonemptyAndRecordNonempty.lean:8–15`, `src/Formalism/LocalRingCardinality/SpanPowerMembership.lean:46–51`). The structure `D7` contains a host among many other fields (`src/Formalism/LocalRingCardinality/RhoDetPrimeEqMuTildeMulChiPow.lean:76–80`). Its consumer `GlobalTheory.WachPlace.exists_positions_global` destructs the record and reads only its local fields `loc`, `locA` and `locT` (`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSlotsGlobal.lean:279–280,294`). `layerExists`, `layerGalois`, `hostGalois`, `hostFixed` and `Final.cmType` are also reachable through the bundle `Final.host_field` (`src/Formalism/FrobeniusOrbits/HostCorollaries.lean:40–46`). The path to the bundle runs through `orderOf_unit_class_eq_two_pow` (`src/Formalism/LocalRingCardinality/RankBoundMonotoneInDimension.lean:463–464`), which reads only its component `HostGroup`, the order of $[5]$ in $H_e$. The bundle also contains `hostExample`, the statement that layers exist for $(11,7)$ at every level (`FrobeniusOrbitsProofs/CoprimeTwoPow.lean:176–177`). [Checked]

*Proof.* Items 1 and 3 restate the cited lines, read in the archive [Lean, read]. The export statements in items 2 and 3 are a computation on the export. We parsed all $1{,}080{,}769{,}494$ records and followed references in declaration types and values, projections and inductive data from `riemannHypothesis`. This reached $1{,}478{,}219$ of the $1{,}484{,}729$ exported declarations, as in §19.4, and we printed one path for each reachable query. The paths are recorded in `closure/closure.log` of the run directory. They establish named dependency in the exported proof, not mathematical use. The list of applications in item 2 rests on a text search of the pinned source. $\square$

The sample `D7` has an empty local index type. [§6.4.23](06-stepanovs-method-and-multiplicity.md#local-record-inertia-polynomial) follows the local fields into the conditional inertia theorem for a record with an actual index and place.

The export certificate exhibits a path through `H0` and `record_nonempty`. On that path, `exists_positions_global` uses the local fields of the inhabited `D7` record. [Open] Whether every path through the construction passes through that record. The general existence theorem `exists_hostAx` and the Dirichlet-based supply are not in the export.

**Example 3 (choices not made together).** The theorem reads every field off one layer at the frame's level, in fixed roles. Two ways of dropping this common choice show what fails.

(a) *A layer at another level.* Keep the frame `cyclicFrame 2`, with $|\varphi.GG|=4\,\mathrm{ord}=16$ and $QS=16$, and take the layer $L'=\mathbb Q(\zeta_{32},\sqrt{-11},\sqrt{-7})$ from `layerExists 5 11 7`. By Lemma 4 with $e=3$, its host field $\mathbb Q(\zeta_{32}+\zeta_{32}^{-1},\sqrt{-11},\sqrt{-7})$ has degree $32$. So no isomorphism `gal` onto $\varphi.GG$ exists. Nor does $L'$ embed in $\mathbb Q(\zeta_{1232})$. For even $m$ the roots of unity in $\mathbb Q(\zeta_m)$ form a cyclic group of order $m$, and $32\nmid1232$. Equivalently, $\mathbb Q(\zeta_{32},\zeta_{1232})=\mathbb Q(\zeta_{2464})$ has degree $\varphi(2464)=960>480=\varphi(1232)$. In the archive the type of `D7.hostRaw`, which asks for `IsLayer (φ.e + 2) q d ζ a b`, excludes this. [Milne, *Algebraic Number Theory* v3.08, Theorem 6.4(a) and Remark 6.6(b), pp. 99–100](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

(b) *A labelling chosen separately from the generators.* In Example 1, let $\alpha$ be the automorphism of $GG(2)$ that is the identity on $G_0$ and inversion on $H_2$, so that it exchanges $[3]$ and $[5]$ and fixes $[1]$ and $[7]$. Put $\mathrm{gal}'=$ `ggIso` $\circ\,\alpha\circ\mathrm{gal}_E$. This is again an isomorphism, so it fits the field `gal` of `HostRaw`. Several fields are unchanged. `galois` is unchanged; `gal_sqd` still holds because the signs are untouched; `art`, `art_neg_one`, `art_h`, `art_d` and `art_q` do not involve `gal`. Since $\alpha(\mathrm{cc})=\mathrm{cc}$, the conjugation $\mathrm{gal}'^{-1}(\varphi.\mathrm{cc})$ is the old one, and with it `cm`, `conj_iff` and the CM type. Even `art_spec` at $u=-1$ survives, and that is the only instance the consumers of §19.3 use (§19.3.9, Lemma 3(2)). But `art_spec` fails at $u=3$. Now $\mathrm{gal}'^{-1}(\mathrm{art}(3))$ is the automorphism with $\mathrm{gal}_E$-label $((1,-1),[5])$. It sends $\theta$ to $\zeta^{5}+\zeta^{-5}$, while $\tau_3(\iota\theta)=\iota(\zeta)^{3}+\iota(\zeta)^{-3}$. These differ, because $\iota$ is injective and $\zeta^5+\zeta^{-5}\ne\zeta^3+\zeta^{-3}$ by the key identity of Lemma 4, as $5\not\equiv\pm3\pmod{16}$. Numerically, $2\cos(5\pi/8)\approx-0.765$ and $2\cos(3\pi/8)\approx0.765$. The Frobenius fields fail in the same way: a Frobenius element at $3$ has $\mathrm{gal}_E$-label $\bigl(\bigl(\bigl(\tfrac{-11}3\bigr),\bigl(\tfrac{-7}3\bigr)\bigr),[3]\bigr)=((1,-1),[3])=\mathrm{art}_0(3)$, while $\mathrm{gal}'$ assigns it the frame label of $((1,-1),[5])$. The labelling is not a free choice. It must be read off the same $\zeta$, $a$, $b$ that the formula for $\mathrm{art}_0$ evaluates. [Expository] (`check_layer_hosts.py` computes both parts.)

**Remark (what is chosen and what is determined).** The construction contains four choices, and only the last two influence any field.

- The layer. Two layers for the same $(n,q,d)$ are isomorphic, since both are splitting fields of one polynomial (Lemma 3(1)). `exists_hostAx` destructs `layerExists` inside a proof, while `H0` needs data and takes four successive choices (Example 2).
- The generators within their roles. Replacing $\zeta$ by $\zeta^{k}$ with $k$ odd changes neither $E$ nor $\mathrm{gal}_E$, since $\sigma(\zeta^k)=(\zeta^k)^{u_\sigma}$. Replacing $a$ by $-a$ changes no field of the raw host, and replacing $b$ by $-b$ replaces `sqd` by $-$`sqd` and $\Phi_\delta$ by its complement.
- The embedding. Any of the $2^{e+3}$ maps works (Lemma 5), and the image $\iota(E)\subseteq\mathbb Q(\zeta_N)$ is the same subfield for all of them.
- $\varphi_0$, an unspecified element of $\Phi_\delta$, as in §19.3.10.

The level, the roles and the labelling are determined rather than chosen, and Example 3 shows that they cannot be varied separately.

**Remark (which hypothesis serves which field).** `layerExists` uses no hypothesis. Lemmas 3 and 4, and with them `galois`, `gal`, `finrank_E` and the five derived Galois fields, use only `HypOdd`, that is, $q\ne d$ odd primes. The congruences $q\equiv d\equiv3\pmod4$ enter in four places: `layer_emb`, through the Gauss sums; Lemma 5, through `sqrt_act`; `art_neg_one`; and `art_surj`, through `exists_sign`. Injectivity of $h$ enters through `ggIso` and `ord_eq`. The bound $e\ge2$ is the field `two_le_e`; it is used by `QS_le`, by `exact`, and inside `hostDer` by `decompConj`, `eta`, `discr_primes` and `rd_sq_ge`. The full `HostHyp`, that is, $q\equiv3\pmod8$, $d\equiv7\pmod{16}$ and $\bigl(\tfrac{-d}q\bigr)=1$, is used by the arithmetic fields of the table and by `ps_d`.

**Remark (comparison with the first constructor).** In §19.3.10 the field $E$ is a subfield of $\mathbb Q(\zeta_N)$ cut out by the kernel of a twisted Artin map, and `cycEmb` is an inclusion. Here $E$ is an abstract field, its Galois group is computed from three generators, and `cycEmb` is any embedding. The twist of §19.3.10 compensates for a frame coordinate that contains odd characters. Here $h$ is injective, the frame coordinate is the class of $u$ modulo $T$ read through $h$, and $\mathrm{art}_0(-1)=\mathrm{cc}$ holds without a twist. The two constructors also reach `HostAx` through different proofs of `HostDer`: `HostAx.ofRaw` uses the general producer `HostRaw.der` of §19.3.9, while `D7.hostAx` uses the layer-specific `hostDer`.

**Reading the production proof.** [Lean, read] Archive A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The thirty archive files cited in this subsection are byte-identical in the tarball and the unpacked tree, and their SHA-256 values are recorded in [Sources](../sources/SOURCES.md#chapter-19-19311-2026-11-25).

*Layer.* `layerExists` (`…/CentralOrderTwo/Galois.lean:307–366`) sets $f$ to the product of `cyclotomic (2 ^ n) ℚ` and the two quadratics and works in `SplittingField f`. It obtains the splitting of the three factors from `SplittingField.splits` and `Splits.of_dvd`, and the roots from `exists_eval_eq_zero` with the degree computations `degree_cyclotomic` and `degree_X_pow_add_C`. Primitivity of $\zeta$ is `isRoot_cyclotomic_iff_charZero`. It identifies the two `Algebra ℚ` structures on the splitting field by `Subsingleton.elim`. Generation follows from `SplittingField.adjoin_rootSet`: a root of the cyclotomic factor is a power of $\zeta$ by `eq_pow_of_pow_eq_one`, and a root of a quadratic factor is $\pm a$ or $\pm b$ by `sq_eq_sq_iff_eq_or_eq_neg`.

*Ramification.* `not_sq_in_cyclotomic_ring` (lines 10–52) takes a prime $P$ above $p$ from `nonempty_primesOver` and $e(P)=1$ from `ramificationIdx_eq_of_not_dvd`. It gets $X\in P$ by `mem_of_pow_mem`, the Bezout identity from `coprime_iff_not_dvd`, and $p\in P^2$ from an identity proved by `linear_combination`. It then compares with the supremum defining `ramificationIdx'` by `le_csSup` and `omega`. `not_sq_cyc` (lines 54–62) passes from $K$ to $\mathcal O_K$ through the monic polynomial $X^2-pm$.

*Galois group of the layer.* `layer_splitting` and `layer_isGalois` (lines 136–169) give the splitting field of $(X^{2^n}-1)(X^2+q)(X^2+d)$ and the Galois property. `layer_ext`, `galMap_injective` and `galMap_mul` (lines 171–199) rest on `AlgHom.ext_of_adjoin_eq_top`, `sgn_spec` and `sgn_mul` (lines 87–108). `layer_finrank_ge` (lines 209–289) computes `finrank ℚ K` $=2^{n-1}$ and excludes $a$, $b$, $ab$ from $K$ by `not_sq_cyc`, with $m=-1$, $-1$ and $d$. It produces $\sigma_1,\sigma_2,\sigma_3$ from `fixedField_fixingSubgroup`, proves the three sign facts by case analysis, and obtains a surjection onto $\{\pm1\}^2$ from `klein_four_cover` (lines 118–130). It then multiplies degrees. `layerGalois` (lines 293–305) compares `card_aut_eq_finrank` with `card_galL` (lines 201–207) and concludes with `bijective_of_nat_card_le`.

*Host field.* In `FrobeniusOrbitsProofs/Galois.lean`, `tau0` (lines 123–124) is the `choose` of surjectivity at $(-1,1,1)$, and lines 150–193 prove that it fixes $\theta$, $a$ and $b$ and has order $2$. `hostE_eq_adjoin`, `hostE_le_fixedField`, `fixingSubgroup_hostE_le` and `hostE_eq_fixedField` (lines 213–265) are Lemma 4(1). The converse inclusion uses `trace_eq_iff` and `trace_eq_iff_units` (lines 37–62) and injectivity of the layer labelling. `finrank_cmField` (lines 271–280) divides $2^{e+3}$ by `orderOf_zeta_inversion` through `finrank_fixedField_eq_card`. `isGalois_hostE` (lines 282–288) uses `gal_mul_comm_of_isLayer` and `IsGalois.of_fixedField_normal_subgroup`. `exists_lift`, `exists_restrict`, `sgn_lift`, `hPart_lift` and `galE_lift` (lines 290–332) are Lemma 4(3). `hostGalois` (lines 352–390) proves multiplicativity, injectivity through the two cases $u=\pm u'$ with `mem_hostE_iff`, and surjectivity through `QuotientGroup.mk_surjective`. `hostGalSpec` (lines 392–419) is Lemma 4(5). In `RealSubfieldLeCompositum.lean`, `galEquiv` (lines 97–99) is `MulEquiv.ofBijective` of these, and `galE_aE`, `galE_bE` and `galE_snd_eq_hcl_iff` (lines 207–273) restate Lemma 4(5) in the form used by Lemma 5.

*Artin map and assembly.* `algEquiv_apply_eq_tau_of_galE_eq_art0` (`ArtinMapSecondEqJacobiSym.lean:184–224`) applies `algHom_ext_of_eq_adjoin` to the generating set $\{\theta,a,b\}$ from `hostFixed`. The three cases use `galE_snd_eq_hcl_iff` with `Cond.pow_mod_of`, and `galE_aE` or `galE_bE` with `sqrt_act`. `hostRaw` (lines 238–288) fills the fields as in the theorem. `art_spec` reduces $\tau(z_N)=z_N^{u}$ to all $N$-th roots of unity by `eq_pow_of_pow_eq_one` and recovers $\mathrm{gal}_E(\sigma)=\mathrm{art}_0(u)$ by `apply_symm_apply` and injectivity of `ggIso`. `art_neg_one` is `artinMap_neg_one` (lines 167–173) with `ggIso_mk_one`; `art_d` splits on `Int.units_eq_one_or`, and `art_q` uses `Int.units_sq`. `exists_hostAx` (`NonemptyFieldAxiomsCyclicPow.lean:669–676`) is one `obtain` on `layerExists` followed by an anonymous constructor.

| Role | Archive-relative source and lines |
|---|---|
| Layer, labelling, `LayerExists`, `LayerGalois` | `src/Formalism/TameInertiaTowers/StatementField.lean:11–40`, `…/TameInertiaTowers/StatementGroup.lean:8` |
| `layerExists`, ramification lemma, `layerGalois` and helpers | `src/Formalism/TameInertiaTowers/CentralOrderTwo/Galois.lean:10–62,64–130,136–305,307–366` |
| Host field, labelling, `HostFixed`, `HostGalois`, `HostGalSpec` | `src/Formalism/FrobeniusOrbits/Statement.lean:13–43,53–87,112–138` |
| `tau0`, fixed field, degree, lifts, `hostFixed`, `hostGalois`, `hostGalSpec` | `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/Galois.lean:19–91,97–193,213–419` |
| `galEquiv`, sign and class lemmas, conjugation | `src/Formalism/FrobeniusOrbits/RealSubfieldLeCompositum.lean:19–47,80–99,179–333` |
| Named derivations and the bundle | `…/FrobeniusOrbitsProofs/ConjReal.lean:56,85`, `…/FrobeniusOrbitsProofs/RealCyclotomicSubfield.lean:295`, `src/Formalism/FrobeniusOrbits/HostCorollaries.lean:31–46`, `…/FrobeniusOrbitsProofs/CoprimeTwoPow.lean:176–177,219`, `src/Formalism/LocalRingCardinality/RankBoundMonotoneInDimension.lean:463–464` |
| `sgnN`, Gauss sums, `ggIso`, `ord_eq`, `art0`, `layerEmb`, compatibility, `hostRaw` | `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ArtinMapSecondEqJacobiSym.lean:15–106,120–173,177–224,228–288` |
| `art0_surjective` | `…/TotientGaloisClasses/ArtinMapSecondEqJacobiSymOfModEq.lean:147,202,233–246` |
| `hostDer`, `hostAx`, `exists_hostAx` and the packaged properties | `…/TotientGaloisClasses/NonemptyFieldAxiomsCyclicPow.lean:451–535,537–651,653–676` |
| `HostRaw`, `PsQ`, `Exact`, `MuPM`, `HostDer` | `…/TotientGaloisClasses/ConjEMemHostFIff.lean:12–46,54–83,87–170` |
| Cyclic frame, `u5`, `R0` | `…/TotientGaloisClasses/FrameCyclicGenerator.lean:113–160`, `src/Formalism/TameInertiaTowers/StatementGroup.lean:21`, `src/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleRanksRankComplement.lean:6–45` |
| Examples | `src/Formalism/LocalToGlobal/Divisibility/NumbersLemmas.lean:1022–1032`, `src/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleLayerExistsGenerators.lean:149–331`, `src/Formalism/LocalRingCardinality/DataHost.lean:39–109` |
| Callers of `exists_hostAx` and other applications of `D7.hostAx` | `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HostExistenceOfChoices.lean:59–95,179–320`, `…/GlobalInterpolation/HostExistenceOfChoicesStatement.lean:12–13`, `src/Development/AutomorphicArithmetic/PrimeDiscriminants/ExistsHost.lean:44–187`, `…/PrimeDiscriminants/ExistsHostWithPrimesCyclicTwoPower.lean:53–85`, `src/Development/AbelianVarietyTheory/Definitions/Foundations/FoundationsPrimeFact.lean:119`, `src/Formalism/SharpRestriction/InertJacobiLevels/HostFam.lean:230–246` |
| Path of `H0` to the RH proof | `src/Formalism/LocalRingCardinality/SpanPowerMembership.lean:46–54`, `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalGapNonemptyAndRecordNonempty.lean:8–15`, `src/Formalism/LocalRingCardinality/RhoDetPrimeEqMuTildeMulChiPow.lean:76–80`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSlotsGlobal.lean:257–294` |
| Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474` | `Mathlib/NumberTheory/NumberField/Cyclotomic/Ideal.lean:311` (`ramificationIdx_eq_of_not_dvd`), `Mathlib/FieldTheory/Galois/Basic.lean:109,314,344,421`, `Mathlib/NumberTheory/LSeries/PrimesInAP.lean:451` (`Nat.forall_exists_prime_gt_and_zmodEq`); the other Mathlib lemmas named above by name |

**Reading boundary.** R3 [Lean, read] covers `layerExists`; `not_sq_in_cyclotomic_ring` and `not_sq_cyc`; the sign lemmas, `klein_four_cover`, `layer_splitting`, `layer_isGalois`, `layer_ext`, `galMap_injective`, `galMap_mul`, `card_galL`, `layer_finrank_ge` and `layerGalois`; `trace_eq_iff`, `trace_eq_iff_units`, `hcl_eq_iff`, `tau0` and its properties, `hostE_eq_adjoin`, `hostE_eq_fixedField`, `finrank_cmField`, `isGalois_hostE`, `exists_lift`, `exists_restrict`, `galE_lift`, `hostFixed`, `hostGalois`, `hostGalSpec`, `galEquiv`, `galE_aE`, `galE_bE` and `galE_snd_eq_hcl_iff`; `hIso`, `ggIso`, `ord_eq`, `art0`, `artinMap_neg_one`, `algEquiv_apply_eq_tau_of_galE_eq_art0` and `hostRaw`; the term `hostDer` as a list of producers, with `isCMField_hostE`, `isConj_iff_galE`, `finrank_hostF` and `conjE_mem_hostF_iff` as call lines; `hostAx` and `exists_hostAx`; the definitions of the examples, of `Host` and of `D7`; and the call lines of the three callers, of `record_nonempty`, of `exists_positions_global` and of `orderOf_unit_class_eq_two_pow`. Inherited without rereading: `layer_emb` (§19.3.10), `sqrt_act`, `gs_act` and `gs_sq` (Chapter 5, §5.3.1.3), the Chinese remainder argument behind `art0_surjective` (§19.3.10, Lemma 3(6)), and the nonemptiness of the CM type (§19.3.10, Lemma 6).

The derivations `hostConj_of`, `hostReal_of` and `hostCMType_of` are read in [§19.3.11.1](#193111-complex-conjugation-the-real-fixed-field-and-the-cm-type-of-the-layer-host). The producers of the five discriminant fields are read in [§19.3.13](#19313-the-discriminant-of-the-second-hosts-real-subfield). Named inputs at statement level [Lean]: the producers of `ps_d` and the other arithmetic fields in the table; the helpers `gal_eq_art`, `gal_eq_cc`, `galE_conj` and `cc_mem_zpowers`; `exact_art`, `Final.host_field` and its component `HostMu` behind `muPM`; `hostGroup`; `prime_large`; Dirichlet's theorem in Mathlib; and Mathlib's `ramificationIdx_eq_of_not_dvd`, `IntermediateField.adjoin.finrank`, `cyclotomic_eq_minpoly_rat`, `IsGalois.card_fixingSubgroup_eq_finrank`, `IsGalois.fixedField_fixingSubgroup`, `IsGalois.card_aut_eq_finrank`, `IntermediateField.finrank_fixedField_eq_card`, `IsGalois.of_fixedField_normal_subgroup`, `AlgEquiv.liftNormal`, `AlgEquiv.restrictNormal`, `IntermediateField.nonempty_algHom_of_adjoin_splits` and `IsPrimitiveRoot.autToPow`. The three examples are textbook exposition checked by a script; only `hostEx` and `H0` are archive declarations [Expository]. The dependency statements are a computation on DeDeo's export [Checked]. Nothing here is a Lean kernel check; the reading is of source text at the pinned hash.

#### 19.3.11.1 Complex conjugation, the real fixed field and the CM type of the layer host

A choice of one embedding above each real place of the host is needed in §19.3.8. In the layer constructor, the value of the distinguished square root of $-d$ makes that choice. To explain why it works, we first identify the single automorphism of $E$ that induces complex conjugation at every embedding. The roots of both negative radicands change sign under this automorphism. Their product survives and, together with the real cyclotomic generator, gives the real field.

**Examples.** Keep $q=11$ and $d=7$, and take levels $e+2=4$ and $5$. At level $4$ the real cyclotomic generator is $\sqrt{2+\sqrt2}$. At level $5$ it is $\sqrt{2+\sqrt{2+\sqrt2}}$. The two imaginary generators can be taken as $a=i\sqrt{11}$ and $b=i\sqrt7$, so $ab=-\sqrt{77}$. In each case complex conjugation fixes the real cyclotomic generator and $ab$. The full calculations below give respectively $8$ and $16$ real embeddings of the fixed field, with exactly one extension above each in the chosen CM type.

**Definitions.** For $e\ge0$ put $T=2^{e+2}$. A layer at level $e+2$ for $q,d$ consists of a number field $L$ generated over $\mathbb Q$ by $\zeta,a,b$, with $\zeta$ of order $T$, $a^2=-q$ and $b^2=-d$. Put
$\displaystyle \theta=\zeta+\zeta^{-1},\qquad E=\mathbb Q(\theta,a,b)\subset L, \qquad H_e=(\mathbb Z/T)^\times/\{1,-1\}.$
Write $[u]$ for the class of $u$ in $H_e$. The labels in $GG(e)=\{\pm1\}^2\times H_e$ have coordinates $((s,t),[u])$ and act on $(a,b,\theta)$ by $(sa,tb,\zeta^u+\zeta^{-u})$. The subgroup $\Psi(e)$ consists of labels with $t=1$. The element $\mathrm{cc}_e$ is $((-1,-1),[1])$. For an embedding $\psi:E\to\mathbb C$, write $\bar\psi(x)=\overline{\psi(x)}$. The maximal real subfield is the set of elements of $E$ with real image at every complex embedding. A CM field is a totally imaginary quadratic extension of a totally real field. A CM type is a set containing exactly one embedding from each pair $\{\psi,\bar\psi\}$. [Paper] [Milne, *Complex Multiplication*, Proposition 1.4 and Definition 1.8, pp. 10–11](https://www.jmilne.org/math/CourseNotes/CM.pdf)

**Lemma 1 (conjugation before restriction).** Suppose $q,d$ are distinct odd primes. There is a unique automorphism $J$ of $L$ whose layer label is $(-1,-1,-1)$, in the order (unit, $a$-sign, $b$-sign). For every $\lambda:L\to\mathbb C$ one has $\lambda\circ J=\bar\lambda$. Its restriction $c$ to $E$ has label $\mathrm{cc}_e$. For every $\psi:E\to\mathbb C$ and every $\sigma\in\operatorname{Gal}(E/\mathbb Q)$,
$\displaystyle \psi\circ\sigma=\bar\psi\quad\Longleftrightarrow\quad \sigma=c\quad\Longleftrightarrow\quad \mathrm{gal}_E(\sigma)=\mathrm{cc}_e.$

*Proof.* The inherited layer identification of §19.3.11 supplies $J$ with $J(\zeta)=\zeta^{-1}$, $J(a)=-a$, and $J(b)=-b$. The image $\lambda(\zeta)$ has absolute value $1$, so its complex conjugate is its inverse. The images of $a,b$ square to negative real numbers. Each is nonzero and purely imaginary, since a number whose square is negative real has zero real part. Complex conjugation negates both. The two rational embeddings $\lambda\circ J$ and $\bar\lambda$ agree on the three generators and therefore agree on $L$. The same argument in reverse, using injectivity of $\lambda$, recovers the three generator actions from the conjugation identity.

Since $J(\theta)=\theta$ and $J$ negates $a,b$, it restricts to $E$ and the inherited restriction formula of §19.3.11 gives precisely $\mathrm{cc}_e$, because $[-1]=[1]$. This $J$ and the layer automorphism with label $(-1,1,1)$ play different roles. The latter fixes $E$ pointwise, whereas $c$ negates both roots in $E$. To pass the conjugation identity to an arbitrary $\psi$, extend that very embedding to $\lambda:L\to\mathbb C$. Such an extension exists by choosing a root in $\mathbb C$ of the image of the minimal polynomial of $\zeta$ over $E$, since $L=E(\zeta)$. On $x\in E$ the identity reads $\psi(c x)=\lambda(Jx)=\overline{\psi(x)}$. If $\psi\circ\sigma$ has the same property, injectivity gives $\sigma=c$. The equivalence with the label uses the injectivity of $\mathrm{gal}_E$. $\square$ [Lean, read] [Archive and literature references](../sources/SOURCES.md#chapter-19-193111-layer-conjugation-and-cm-type)

**Lemma 2 (the real field).** Under the hypotheses of Lemma 1, let $F$ be the maximal real subfield of $E$. Then
$\displaystyle F=E^{\langle c\rangle}=\mathbb Q(\theta,ab),\qquad [E:F]=2,\qquad [F:\mathbb Q]=2^{e+1},$
and $E/F$ is CM.

*Proof.* If $cx=x$, Lemma 1 shows that every $\psi(x)$ is real. Conversely if all $\psi(x)$ are real, apply the lemma at one embedding and use injectivity to obtain $cx=x$. The automorphism $c$ has order two from its action on the generators and $a\ne0$. The fixed field has relative index two. Every embedding of $F$ into $\mathbb C$ extends to $E$ by choosing roots in $\mathbb C$ successively for generators, so its image is real. For every $\psi:E\to\mathbb C$, the value $\psi(a)$ is imaginary and nonzero, hence $E$ is totally imaginary. This proves the CM assertion from the definition. The degree $[E:\mathbb Q]=2^{e+2}$ is inherited from §19.3.11, and the tower law gives $[F:\mathbb Q]$.

To identify the generators, work inside this same $E$. An automorphism of label $((s,t),[u])$ fixes $\theta$ exactly when $[u]=[1]$, by the dyadic clause of `hostGalSpec`. It fixes $ab$ exactly when $st=1$, since the two signs multiply and $ab\ne0$. The labels with both properties are the identity and $\mathrm{cc}_e$. Thus the subgroup fixing $\mathbb Q(\theta,ab)$ is $\{1,c\}$, and the Galois correspondence gives the claimed equality. In particular $E=F(b)$, since $a=ab/b$. The archive first uses the all-embedding criterion for CM in `hostConj_of`. Its real-field proof then uses the resulting quadratic degree, and computes this same two-element stabilizer inside $E$. $\square$ [Lean, read] [Archive references](../sources/SOURCES.md#chapter-19-193111-layer-conjugation-and-cm-type) · [Milne, *Fields and Galois Theory*, Corollary 3.11 and Theorem 3.17, pp. 38–40](https://www.jmilne.org/math/CourseNotes/FT.pdf)

**Lemma 3 (one embedding from each pair).** Let $B=i\sqrt d$ with positive real square root, and let $\Phi_b=\{\psi:E\to\mathbb C\mid \psi(b)=B\}$. Then conjugation bijects $\Phi_b$ with its complement. For every embedding $\psi$, $\psi\in\Phi_b$ if and only if $\bar\psi\notin\Phi_b$. The type has cardinality $2^{e+1}$. For every $\psi\in\Phi_b$ and every $\sigma\in\operatorname{Gal}(E/\mathbb Q)$,
$\displaystyle \psi\circ\sigma\in\Phi_b\quad\Longleftrightarrow\quad \mathrm{gal}_E(\sigma)\in\Psi(e).$

*Proof.* Each $\psi(b)$ squares to $-d$, so it is exactly one of $B,-B$. These differ since $d>0$. Their complex conjugates are $-B,B$, respectively. This proves the complement assertion, and conjugation is its own inverse. There are $[E:\mathbb Q]=2^{e+2}$ embeddings by separability, so each half has size $2^{e+1}$. If $\psi(b)=B$ and the second sign of $\sigma$ is $t$, then $(\psi\circ\sigma)(b)=tB$ by the defining sign action. This equals $B$ exactly when $t=1$. Equivalently, since $E=F(b)$, a real embedding of $F$ has two extensions, determined by the two roots of $X^2+d$. The positive imaginary root specifies the unique extension in $\Phi_b$. This lemma uses the $b$-coordinate and the inherited degree. Its proof in the archive builds the complement by complex conjugation directly. $\square$ [Lean, read] [Archive references](../sources/SOURCES.md#chapter-19-193111-layer-conjugation-and-cm-type)

**Theorem 19.3.11.1 (the five fields of the layer host).** Let $\varphi$ be any frame with injective $h$ and $e=\varphi.e\ge2$. Assume `HostHyp q d`: $q,d$ are primes with $q\equiv3\pmod8$, $d\equiv7\pmod{16}$ and $\left(\frac{-d}{q}\right)=1$. Take any number field $L$ and any layer $(\zeta,a,b)$ at level $e+2$ for these primes. Set $N=Tqd$, and use `D7.hostRaw` for that frame and layer. Let $\iota:L\to\mathbb Q(z_N)$ be any of the algebra embeddings supplied by §19.3.11, where $z_N$ is primitive of order $N$. Then `HostDer.cm`, `conj_iff`, `finrank_F`, `mem_F` and all three clauses of `cmType` are given by Lemmas 1–3 with the labels transported by `ggIso`. The host conjugation is $c$, the host field $F$ is $\mathbb Q(\theta,ab)$ of degree $2\,\varphi.\mathrm{ord}$, and the host CM type is exactly $\Phi_b$, also of cardinality $2\,\varphi.\mathrm{ord}$. For every $x\in E$, the field test is $x\in F\Longleftrightarrow cx=x$. Writing $\kappa$ for complex conjugation on $\mathbb Q(z_N)$, one has
$\displaystyle (\iota|_E)\circ c=\kappa\circ(\iota|_E).$

*Proof.* The congruences in `HostHyp` imply the distinct odd prime hypothesis of the lemmas. The inherited `ggIso` preserves the two signs and takes $[1]$ to the frame's identity coordinate. Thus the labels $\mathrm{cc}_e$ and $\Psi(e)$ map to $\varphi.\mathrm{cc}$ and $\varphi.\Psi$. The raw definition takes `gal` to be this transported labelling, `sqd` to be $b$ in $E$, and `conj` is by definition the inverse image of $\varphi.\mathrm{cc}$. The raw real field is the maximal real subfield of the same $E$. These are exactly the objects in the lemmas. The inherited equality $\varphi.\mathrm{ord}=2^e$ converts both cardinalities. With any embedding of $\mathbb Q(z_N)$ into $\mathbb C$, complex conjugation acts on the image by $z_N\mapsto z_N^{-1}$. Compose that embedding with $\iota$ and use Lemma 1, followed by injectivity, to obtain the displayed identity. In the actual raw structure the fixed choice `layerEmb` is used for `cycEmb`, restricted to $E$. The three production proofs use the abstract layer. The formula for arbitrary $\iota$ expresses their compatibility with that raw field and embedding choice. $\square$ [Lean, read] for the five assignments and their producers. The displayed compatibility also follows from the inherited Artin compatibility at $-1$. [Archive references](../sources/SOURCES.md#chapter-19-193111-layer-conjugation-and-cm-type)

**Hand calculations.** Both examples use the injective `cyclicFrame e` of §19.3.11. The primes $7,11$ pass trial division by $2$ and, for $11$, by $3$. Their residues are $11\equiv3\pmod8$ and $7\equiv7\pmod{16}$, and $2^2\equiv -7\pmod{11}$. For the common cyclotomic model take $z_N=\exp(2\pi i/N)$, $\zeta=z_N^{77}$, and the quadratic Gauss sums for $11,7$ at $z_N^{N/11},z_N^{N/7}$, respectively. The inherited Gauss evaluation gives $a=i\sqrt{11}$, $b=i\sqrt7$. Thus the displayed generators describe one layer in the same cyclotomic field. Restriction of its inclusion is a choice of $\iota|_E$. We use the identity embedding of this model as the origin of the embedding labels. The inherited Galois identification supplies each signed label exactly once. One can also realize every row and column by an ambient cyclotomic automorphism. For signs $(s,t)=(+,+),(+,-),(-,+),(-,-)$, use residues $r=1,34,43,76$ modulo $77$, respectively. These give $r\equiv s\pmod{11}$ and $r\equiv t\pmod7$, and $-1$ is a nonsquare at both primes. For any row $k$, set $u=r+77j$, where $j$ is the residue of $5(k-r)$ modulo $T$. Indeed $77\cdot 5\equiv1$ modulo $16$ and $32$. Then $u\equiv k\pmod T$, and $z_N\mapsto z_N^u$ acts on the two Gauss sums with the stated signs by reindexing their sums. This specifies the same ambient embedding for all three images. [Expository] [Conrad, *Gauss and Jacobi sums*, Corollary 2.3, p. 2, and appendix, p. 18](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf)

Let $\psi_{k,s,t}$ denote the embedding with $\theta\mapsto\theta_k=\zeta^k+\zeta^{-k}$, $a\mapsto sa$, $b\mapsto tb$. In the tables $+$ and $-$ denote $1$ and $-1$. Each row contains four embeddings. In each entry the triple gives the signs on $a,b,ab$, in that order, relative to their initial values. Bold entries belong to $\Phi_b$. Conjugation interchanges columns $++$ and $--$, and columns $+-$ and $-+$, within each row, because $\theta_k$ is real. Restriction to $F$ keeps $(\theta_k,st\,ab)$. This explains why the middle two columns have the same restriction and the outside two columns have the same restriction.

*Level $4$ ($e=2$, $T=16$, $N=1232$).* Take $k=1,3,5,7$, one from each pair of odd residues modulo $16$. Put $A=\sqrt{2+\sqrt2}$ and $D=\sqrt{2-\sqrt2}$. For $\theta_j=\zeta^j+\zeta^{-j}$ the identity $\theta_j^2=2+\theta_{2j}$ follows by squaring. The four $\theta_{2k}$ are $\sqrt2,-\sqrt2,-\sqrt2,\sqrt2$ by the angles $k\pi/4$. The cosines at $k\pi/8$ have signs $+,+,-,-$. This gives:

| $k$ | $\theta_k$ | $++$ | $+-$ | $-+$ | $--$ |
|---|---|---|---|---|---|
| $1$ | $A$ | **$(+,+,+)$** | $(+,-,-)$ | **$(-,+,-)$** | $(-,-,+)$ |
| $3$ | $D$ | **$(+,+,+)$** | $(+,-,-)$ | **$(-,+,-)$** | $(-,-,+)$ |
| $5$ | $-D$ | **$(+,+,+)$** | $(+,-,-)$ | **$(-,+,-)$** | $(-,-,+)$ |
| $7$ | $-A$ | **$(+,+,+)$** | $(+,-,-)$ | **$(-,+,-)$** | $(-,-,+)$ |

The four trace values are distinct since $A>D>0$. For each one, $ab$ has two distinct images, $-\sqrt{77}$ and $\sqrt{77}$. Hence the table gives eight distinct restrictions to $F=\mathbb Q(A,-\sqrt{77})$. Every $F$-embedding extends to $E$ and thus occurs in the table. It follows that $[F:\mathbb Q]=8$, $[E:\mathbb Q]=16$ and $[E:F]=2$. The type consists of the eight embeddings in the $++$ and $-+$ columns. The embedding $\psi_{1,+,+}$ is one possible base embedding for the place enumeration.

*Level $5$ ($e=3$, $T=32$, $N=2464$).* Use the same $A,D$ as real constants and write $R(x)=\sqrt{2+x}$ for $x>-2$. Now the eight representatives are $1,3,5,7,9,11,13,15$. The doubled trace values, in order, are $A,D,-D,-A,-A,-D,D,A$, obtained by reducing $k$ modulo $16$ up to sign. The sign of $\cos(k\pi/16)$ is positive in the first four cases and negative in the last four. The same square identity gives:

| $k$ | $\theta_k$ | $++$ | $+-$ | $-+$ | $--$ |
|---|---|---|---|---|---|
| $1$ | $R(A)$ | **$(+,+,+)$** | $(+,-,-)$ | **$(-,+,-)$** | $(-,-,+)$ |
| $3$ | $R(D)$ | **$(+,+,+)$** | $(+,-,-)$ | **$(-,+,-)$** | $(-,-,+)$ |
| $5$ | $R(-D)$ | **$(+,+,+)$** | $(+,-,-)$ | **$(-,+,-)$** | $(-,-,+)$ |
| $7$ | $R(-A)$ | **$(+,+,+)$** | $(+,-,-)$ | **$(-,+,-)$** | $(-,-,+)$ |
| $9$ | $-R(-A)$ | **$(+,+,+)$** | $(+,-,-)$ | **$(-,+,-)$** | $(-,-,+)$ |
| $11$ | $-R(-D)$ | **$(+,+,+)$** | $(+,-,-)$ | **$(-,+,-)$** | $(-,-,+)$ |
| $13$ | $-R(D)$ | **$(+,+,+)$** | $(+,-,-)$ | **$(-,+,-)$** | $(-,-,+)$ |
| $15$ | $-R(A)$ | **$(+,+,+)$** | $(+,-,-)$ | **$(-,+,-)$** | $(-,-,+)$ |

Since $2>A>D>0$, the four positive radicals are distinct and all nonzero. Again the possible signs of $ab$ give two different restrictions per row. The field $F=\mathbb Q(R(A),-\sqrt{77})$ has degree $16$, $E$ has degree $32$, and $[E:F]=2$. The type is the sixteen embeddings in the $++$ and $-+$ columns. These two examples validate the local fields with legal frame and layer parameters. For the ranks $t=15,r=9$ of the archive's example, the separate `qd_big` condition is $541<q,d$, which the small prime pair fails at both levels. The full archived host $H_0$ of §19.3.11 supplies a legal full-host witness at $(q,d,e)=(571,599,2)$. [Expository]

**Deleting the conjugation label.** Keep every layer datum at level $4$ and replace $c$ by $\sigma$ with label $((1,-1),[1])$. This is an involution and negates $b$, so it still exchanges membership and nonmembership in $\Phi_b$. But at the identity embedding it fixes $a=i\sqrt{11}$, whose conjugate is $-i\sqrt{11}$. Its fixed field contains $a$ and therefore has a nonreal embedding. It is $\mathbb Q(\theta,a)$ since its stabilizer consists of the identity and $\sigma$. The fixed field still has degree eight and index two. The equality of indices and the change of membership in the CM type are insufficient to identify the real role. [Expository]

**Remark (how the archive makes the restriction).** In `conj_main`, surjectivity of `layerGalois` gives $J$, and normality of $E/\mathbb Q$ allows `restrictNormal`. The proof uses the commutation of that restriction with the inclusion $E\hookrightarrow L$ in two places. It lets `hostGalSpec` read off the label on $E$, and it lets the lifted embedding evaluate $Jx$ where the original embedding evaluates $cx$. The lift is `ComplexEmbedding.lift L ψ`, whose restriction is the original $\psi$. For the CM instance the formal proof excludes each real place using $a^2=-q$, then applies `IsCMField.of_forall_isConj` to the same $c$ and the universal embedding equation.

In the real-field proof, the wrapper `hostReal_of` calls `UpperTheory.Reformulated.B.JumpSetsAlt.hostReal_of`. The auxiliary definitions there unfold to the same intermediate fields and labels. The proof takes the unique inverse image of $\mathrm{cc}_e$ and proves the fixed-point test using the embedding equation. It forms the field generated by $a_Eb_E,\theta_E$ inside $E$ and uses `lift_adjoin` to express membership in the copy inside $L$. In the first inclusion every automorphism fixing the two generators has label $1$ or $\mathrm{cc}_e$, so it fixes every $c$-fixed element. In the opposite inclusion both generators lie in the field fixed by powers of $c$, so their generated field does too. The degree calculation uses the quadratic instance and multiplies degrees in the same tower. The type producer constructs the swap of the two halves by the conjugation involution on embeddings. For the action clause it tests whether $\sigma(b)=b$; the other case is $\sigma(b)=-b$ by equality of squares and $b\ne0$. These give the two values of the second sign. [Lean, read] [Archive references](../sources/SOURCES.md#chapter-19-193111-layer-conjugation-and-cm-type)

**Remark (return to the record).** Every entry below uses the frame and layer of the theorem. The field projections and the consumers were identified in §§19.3.8–19.3.11.

| `hostDer` assignment | Producer and identification | Consumer |
|---|---|---|
| `cm` (548) | `isCMField_hostE` projects `hostConj_of` | `bridge_star_holds` and `places_bijective` install the CM instance |
| `conj_iff` (549) | `isConj_iff_galE` uses `conjE_apply` and injectivity; `gal_eq_cc` transports the equivalence | `conjE_apply` for the raw-host interface identifies the internal conjugation in `bridge_star_holds` |
| `finrank_F` (551) | `finrank_hostF` projects `hostReal_at`; `ord_eq` changes $2^{e+1}$ to $2\,\varphi.\mathrm{ord}$ | `HostAx.finrank_hostF` exposes the degree used in the cardinality comparison in `realPlBij` |
| `mem_F` (552–554) | `galE_conj` and `eq_conjE_iff` identify the raw involution with `conjE`; `conjE_mem_hostF_iff` specializes `hostReal_at` | `HostAx.conjE_mem_hostF_iff` exposes the fixed-field test. `cE_inv_fix` uses it to fix elements from the real field. The companion adjoin formula supplies the field for the discriminant proof |
| `cmType` (555–556) | `Final.cmType` applies `hostCMType_of`. The first clause pairs embeddings, the second uses `ord_eq`, and the third uses the same second sign before and after `ggIso` | `range_iff` uses the conjugate-pair clause on the enumerated embeddings. The cardinality clause gives the nonemptiness used to choose $\varphi_0$. `factCardPsi` reads the cardinality and `factEmb` reads the action clause at $\varphi_0$ |

**Remark (two production proofs).** The main constructor of §§19.3.9–19.3.10 starts with a fixed field inside the conductor cyclotomic field. The general `HostRaw.der` proves the embedding equation by transporting the Artin operator at $-1$ through `cycEmb`, `art_spec` and `art_neg_one`. Its `Der.cmType` uses the raw square-root and sign fields. Here `D7.hostDer` invokes the layer producers, which start from $J$ on $L$, compute the real fixed role inside $E$, and derive the CM-type clauses from $b$ and the explicit layer labels. The resulting five fields have the same mathematical content and the same interfaces. The distinction is where the proof obtains the conjugation and sign data.

**Reading boundary.** Local R3 [Lean, read] covers the three production proofs, their direct conjugation and real-field steps, and the five return assignments. Archive paths and line ranges are in the source ledger at A2 SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The layer existence and Galois identifications, the main constructor, the discriminant, and the integral-basis and trace transport retain their previous scope. Further Mathlib interfaces used by the producers include `AlgEquiv.restrictNormal_commutes`, `IsGalois.fixedField_fixingSubgroup`, `IntermediateField.lift_adjoin` and `IntermediateField.mem_lift` at statement level [Lean]. The discriminant proof uses the same field $\mathbb Q(\theta,ab)$. The integral bases and trace transport require their own arithmetic hypotheses. The five local conclusions passed same-source initial review. [Open] Different-source review of this reading. [Archive and literature references](../sources/SOURCES.md#chapter-19-193111-layer-conjugation-and-cm-type)

### 19.3.12 The finite group and the stable frame order

**Motivation.** The character-group constructor records two pieces of a unit: its class modulo a power of two up to sign, and its class under the characters in $\Xi$. A common congruence can constrain those two records. The frame must also have order $c\,2^e$ with one coefficient $c$ for every sufficiently large level. Both questions precede the choice of primes and the host field in the [character-group construction](#19310-producing-the-raw-host-from-a-character-group).

**Example 1 (the character projection).** Write $U_m=(\mathbb Z/m)^\times$ and $C_k=\mathbb Z/k$ in additive notation. Take $e=2$, $M=8$, and $\Xi=\langle\chi\rangle$, where $\chi(-1)=1$ and $\chi(5)=-1$. The four units modulo $8$ are $\pm1,\pm5$, with both factors of order two. So $\operatorname{ann}(\Xi)=\{\pm1\}$ and $B=U_8/\{\pm1\}\simeq C_2$ by the exponent of $5$. The only possible modulus $Q$ is $16$, since $T=2^{e+2}=\operatorname{lcm}(T,M)$.

Modulo $16$ the powers of $5$ are $1,5,9,13$. They and their negatives exhaust the eight units. For $u=\pm5^k$ the maps $\mathrm{cl},\xi,\eta$ give $k\bmod4$, $k\bmod2$, and $(k\bmod4,k\bmod2)$. They are homomorphisms because multiplication adds exponents and the maps ignore sign. Their kernels are $\{\pm1\}$, $\{\pm1,\pm9\}$ and $\{\pm1\}$, respectively. The images are $C_4$, $C_2$ and the graph over $C_4$ of reduction modulo two. On that graph $p_1$ is bijective, and $p_2$ is onto with kernel $\{(0,0),(2,0)\}$. The kernel generator $(2,0)$ has order two. Thus $(\mathrm{ord},n_0,o)=(4,2,2)$. In these coordinates *toA* gives the graph point, $\xi_A$ reads the second entry, and $w(-1)$ is the identity. Both lifts of $1\in C_2$ have order four, so $p_2$ has no section. Its proposed product $C_2\times C_2$ has exponent two, whereas $R\simeq C_4$ has exponent four. [Expository]

**Example 2 (the two-adic projection).** Keep $e=2$ and take $M=32$. Let $\Xi$ be generated by the character $\chi(-1)=1$, $\chi(5)=\exp(2\pi i/8)$. Modulo $32$ the powers of $5$ are $1,5,25,29,17,21,9,13$. They are all $1\bmod4$, so together with their negatives they give every unit. Thus the character is defined on all units and $\operatorname{ann}(\Xi)=\{\pm1\}$. The possible $Q$ are $16$ and $32$. The unit $17$ is $1$ modulo $16$ but has exponent $4$ modulo $32$, excluding $Q=16$. With $B=C_8$, the maps on $u=\pm5^k$ are

$\displaystyle \mathrm{cl}(u)=k\bmod4,\qquad \xi(u)=k\bmod8,\qquad \eta(u)=(k\bmod4,k\bmod8).$

Multiplication adds exponents, so these are homomorphisms. Their kernels are $\{\pm1,\pm17\}$, $\{\pm1\}$ and $\{\pm1\}$, and their images are $C_4$, $C_8$ and the graph over $C_8$ of reduction modulo four. The projection $p_1$ is onto with kernel $\{(0,0),(0,4)\}$ and $p_2$ is bijective. The kernel generator for $p_2$ is the identity, of order one. Thus $(\mathrm{ord},n_0,o)=(8,1,8)$. In these coordinates *toA* gives the displayed pair, $\xi_A$ reads the second entry, and $w(-1)$ is the identity. Both lifts of $1\in C_4$ have exponents $1,5$ in $C_8$, hence order eight. So $p_1$ has no section and the proposed product $C_4\times C_2$ has exponent four.

At every level for this same character, $Q_e=\max(2^{e+2},32)$. The witness $17$ excludes every candidate below $32$ and, once $2^{e+2}\ge32$, $W_e=T_e$ leaves a single candidate. The image consists of $(k\bmod 2^e,k\bmod8)$ with $k$ taken modulo $\max(2^e,8)$. Hence $\xi_e(\ker\mathrm{cl}_e)$ in $B$ consists of multiples of $2^e$, of order $8,4,2,1,1,\ldots$ for $e=0,1,2,3,4,\ldots$. The frame has $\mathrm{ord}=\max(2^e,8)$, $n_0=\max(2^e,8)/8$, and $o=8$, with stable coefficient $c=1$ from $e=3$. Both examples concern the finite frame. [Expository]

**Definitions.** For $e\in\mathbb N$, put $T_e=2^{e+2}$ and $H_e=U_{T_e}/\langle-1\rangle$, with quotient map $\mathrm{hcl}_e$. In `FrobeniusOrbits.Statement`, `GG e` is $G_0\times H_e$ for $G_0=\{\pm1\}^2$. The second sign map $\mathrm{chD}$ has kernel $\Psi_e$. Put $\mathrm{cc}=((-1,-1),1)$ and $\mathrm{sg}=((-1,1),1)$.

For `ModData`, take $m>0$ with $T_e\mid m$, an abelian group $B$, and a homomorphism $\xi:U_m\to B$. Set $\mathrm{cl}=\mathrm{hcl}_e\circ\mathrm{red}_{m,T_e}$, $\eta=(\mathrm{cl},\xi)$, and $R=\operatorname{im}\eta$. Denote the two restricted projections by $p_1,p_2$. Write $K=\ker\mathrm{cl}$, $J=\ker\xi$ and $B'=\operatorname{im}\xi$. The common quotient of the two coordinate images is $U_m/(KJ)$. The next theorem makes the maps to that quotient explicit.

For `AnyGrp.data`, take $M>0$ and a subgroup $\Xi$ of the complex Dirichlet characters modulo $M$. At every level use $B=U_M/\operatorname{ann}(\Xi)$ with $\operatorname{ann}(\Xi)=\bigcap_{\chi\in\Xi}\ker\chi$. Put $W_e=\operatorname{lcm}(T_e,M)$. Let $\xi_{W_e}:U_{W_e}\to B$ be reduction modulo $M$ followed by the quotient. Take $m=Q_e$, the least divisor of $W_e$ divisible by $T_e$ such that $\xi_{W_e}$ kills the kernel of reduction to $U_m$. This is `Good` and `QS` from §19.3.10. The induced map $\xi_e$ is `EvenGrp.xi` and satisfies $\xi_e\circ\mathrm{red}_{W_e,Q_e}=\xi_{W_e}$.

**Lemma 1 (the base host group).** For every $e\in\mathbb N$, $H_e$ has order $2^e$ and $[5]$ generates it with order $2^e$. The map $k\bmod2^e\mapsto[5]^k$ is an isomorphism. The group $G_0\times H_e$ has order $2^{e+2}$, $\Psi_e$ has index two, $\mathrm{cc}\notin\Psi_e$, $\mathrm{sg}\in\Psi_e$, and $\mathrm{cc}$ has order two.

*Proof.* Exactly half the residues modulo $T_e$ are units. The unit $-1$ has order two since $T_e\ge4$, so $|H_e|=2^e$. For odd $x$ and $K\ge1$, $2^{K+1}\mid(x-1)(x+1)$ holds exactly when $2^K$ divides one of $x-1,x+1$. Write $x=2a+1$, cancel powers of two, and use that one of $a,a+1$ is odd. Also $x^2+1\equiv2\bmod4$. Induction on $j$ now gives, for odd $\ell$, $L\ge1$, and $j\ge0$,

$\displaystyle \ell^{2^j}\equiv\pm1\pmod{2^{L+j}} \quad\Longleftrightarrow\quad \ell\equiv\pm1\pmod{2^L}.$

The case $j=0$ is immediate. For the step take $x=\ell^{2^j}$ and $K=L+j$. The negative sign for $x^2$ is excluded, and factoring $x^2-1$ gives the test just proved. For $e\ge1$, take $L=3$ and $j=e-1$. Because $5\not\equiv\pm1\bmod8$, $[5]^{2^{e-1}}\ne1$. Its order divides $2^e$, so equals $2^e$. At $e=0$ the quotient is trivial. Thus the integer power map descends modulo $2^e$ and is bijective. The second sign map is onto, since $b$ has lift $((1,b),1)$. Its kernel and the two elements stated in the lemma have the indicated properties by their coordinates. This proves all nine clauses of `hostGroup`, including the prescribed image of $1$. [Lean, read]

**Theorem 19.3.12 (the frame and its projections).** For every `ModData` above, let $K=\ker\mathrm{cl}$, $J=\ker\xi$, $B'=\operatorname{im}\xi$, $S=\xi(K)$ and $L=\mathrm{cl}(J)$. Then

$\displaystyle R\simeq U_m/(K\cap J),\qquad \ker p_1=\{1\}\times S,\qquad \ker p_2=L\times\{1\}.$

The images of $p_1,p_2$ are $H_e,B'$. The group $R$ is the pullback of the quotient maps from $H_e$ and $B'$ to $H_e/L\simeq B'/S$. It equals the full coordinate product exactly when $S=B'$, equivalently $L=H_e$. For the chosen generator $g$ of $\ker p_2$, the frame satisfies

$\displaystyle \mathrm{ord}=2^e|S|,\qquad n_0=|L|=\operatorname{ord}(g),\qquad o=|B'|.$


*Proof.* For positive $d\mid m$, reduction $U_m\to U_d$ is onto. Given a unit represented by $a$ modulo $d$, take $k$ to be the product of the primes dividing $m$ that do not divide $a$, with empty product $1$. If $p\mid m$ divides $a$, it divides neither $d$ nor $k$, so $p\nmid a+kd$. If $p\nmid a$, then $p\mid k$, so again $p\nmid a+kd$. This gives the unit lift used by Mathlib's `ZMod.unitsMap_surjective`. Therefore $\mathrm{cl}$ is onto. The kernel of $\eta$ is $K\cap J$, giving the quotient. A witness $u$ for a point of $R$ gives each projection kernel by imposing that its corresponding coordinate is $1$.

The common quotient is $U_m/(KJ)$: map $\mathrm{cl}(u)$ and $\xi(u)$ to the class of $u$. The maps are well defined because two lifts of either coordinate differ by an element of $K$ or $J$, respectively. Their kernels are $\mathrm{cl}(J)$ and $\xi(K)$, so the common quotient identifies with both $H_e/L$ and $B'/S$. For equality of the two quotient coordinates at $(\mathrm{cl}(u),\xi(v))$, write $u^{-1}v=kj$ with $k\in K,j\in J$. Then $uk=vj^{-1}$ realizes the pair. Conversely a common lift gives equal images. The pullback equals the product exactly when the common quotient is trivial, as is seen by testing pairs with one coordinate the identity. These descriptions express the joint image in textbook terms. [Expository]

The map $p_1$ is injective on $\ker p_2$, a subgroup therefore isomorphic to a subgroup of the cyclic $H_e$. Choose a generator $g$, with $g=1$ for a trivial kernel. For every integer $k$, if $p_1(g^k)=1$ then $g^k=1$ because $p_2(g^k)=1$ as well. This is the last hypothesis of `Frame.ofGroup`. The fibers of $p_1$ give $|R|=2^e|S|$. The order of $g$ is $|\ker p_2|=|L|$, and the fibers of $p_2$ give $|R|=|\ker p_2||B'|$. Dividing proves the formula for $o$. [Lean, read]

**Corollary (the stable character-group coefficient).** For every $M>0$ and every $\Xi$ above there exist $c,e_0\in\mathbb N$ with $1\le c\le|\Xi|$ such that $\mathrm{ord}=c\,2^e$ for `AnyGrp.frame Ξ e` for every $e\ge e_0$. The choices of $c,e_0$ follow the choice of $M,\Xi$. At every level $o=|\Xi|$.

*Proof.* The two maps $U_{W_e}\to U_M\to B$ are onto, so $\xi_e$ is onto. The equality $|B|=|\Xi|$ follows from character extension: restriction from the double dual of $U_M$ to the dual of $\Xi$ is onto. Under evaluation duality the resulting map from $U_M$ has kernel $\operatorname{ann}(\Xi)$, and the dual of $\Xi$ has order $|\Xi|$. [Conrad, *Characters of finite abelian groups*, Theorem 3.3, p. 7, Theorem 3.13, pp. 9–10, and Theorem 3.14, p. 10](https://kconrad.math.uconn.edu/blurbs/grouptheory/charthy.pdf)

Set $S_e=\xi_e(\ker\mathrm{cl}_e)\subseteq B$. If $b\in S_{e+1}$, lift its witnessing unit modulo $Q_{e+1}$ to $w\in U_{W_{e+1}}$. Since powers of $-1$ are exactly $\pm1$, the reduction of $w$ modulo $T_{e+1}$ is $1$ or $-1$. The sign survives reduction modulo $T_e$. Because $W_e\mid W_{e+1}$, reduce $w$ through $W_e$ to $Q_e$ to obtain a unit in $\ker\mathrm{cl}_e$. Its $\xi_e$-value is $b$: both character values are read from $w$ modulo $M$. Thus $S_{e+1}\subseteq S_e$ inside the same $B$. The two reductions from $W_{e+1}$ suffice for the comparison, with no hypothesis $Q_e\mid Q_{e+1}$.

The integer sequence $|S_e|$ is nonincreasing, with $1\le |S_e|\le |B|$. Let $e_0$ be a level attaining its minimum, and put $c=|S_{e_0}|$. For $e\ge e_0$, monotonicity gives $|S_e|\le c$ and minimality gives $c\le |S_e|$. The order formula now gives the claimed equality. This is `ordAny`, which uses an attained infimum of the range. [Lean, read]

**Frame fields and readers.** Transport the additive form of $R$ along an enumeration $\varepsilon:\mathrm{Fin}(\mathrm{ord})\simeq R$.

| Field or interface | Value and reader |
|---|---|
| `e`, `ord`, `grp` | `Frame.ofGroup` gives the level, the number of elements of $R$, and the transported additive group. `AnyGrp.data` supplies the same $e,Q_e,B,\xi_e$ when creating both the frame and `AnyGrp.host`. |
| `h0`, `projection_surjective_field` | $p_1$ in additive notation composed with $\varepsilon$, with surjectivity from the unit lift. The multiplicative form `hH` is $p_1$ under `iso`. |
| `gen0`, `zsmul_generator_eq_zero_of_projection` | $\varepsilon^{-1}(g)$ and the injectivity condition on its powers. The derived fields `a0`, `A0`, `n0`, `o` are the generator, transported $\ker p_2$, its order, and its index. `AnyLevel.lean:109` uses membership in `A0` to make the induced character trivial there. |
| `toA`, `xiA`, `w` | `toA` is $\eta$ in frame coordinates, with image the whole frame group and kernel $K\cap J$. It satisfies $\mathrm{hH}\circ\mathrm{toA}=\mathrm{cl}$. `xiA` is $p_2$ there, so $\mathrm{xiA}\circ\mathrm{toA}=\xi$, used for character evaluation in `AnyLevel.lean:115`. The sign-unit map $w$ is `toA` on $\{\pm1\}$, so $w(-1)$ corresponds to $(1,\xi(-1))$ and $w(s)^2=1$. The inherited `charData.art_h` uses $\mathrm{hH}(w(s))=1$ and $\mathrm{hH}\circ\mathrm{toA}=\mathrm{cl}$. |
| `twoGroup` | If $\xi(u)^{2^j}=1$ for all $u$ for one $j$, then every $(h,b)\in R$ has $(h,b)^{2^{e+j}}=1$ by the coordinate formulas. By Cauchy's theorem $R$ is a finite $2$-group and `ord` is a power of two. The cyclicity of $\ker p_2$ holds for general `ModData`. |
| `FieldChi` order outputs | `FieldChi.lean:28–32` applies `ordAny` to $\Xi=\langle\psi.\chi\rangle$, choosing $c,e_1$ before $e,q,d,b$. The final threshold is $\max(e_1,2,4M,64\lvert\Xi\rvert)$ with $M=\psi.N$. Lines 53–55 return that same frame with `HostAx.ofRaw (AnyGrp.host …)`, using `hord e he1` for its order and `AnyGrp.o_eq` for its quotient order. |

**Notes.** Both $G_0\times H_e$ in `HostGroup` and $G_0\times\varphi.\mathrm{MA}$ in the raw host are products by definition. For $R$ the two coordinates are independent precisely when the common quotient is trivial. Dropping this condition permits the following failure: in Example 1 the coordinate pair $(0,1)$ belongs to the ambient product, but every lift of the first coordinate has second coordinate $0$. Examples 1 and 2 violate that condition with genuine `AnyGrp.data` and obstruct each of the two proposed section maps. The base isomorphism is pinned by $1\mapsto[5]$. The frame uses a generator from `exists_gen.choose` and an enumeration from `Fintype.equivFin`.

**Reading the production proof.** [Lean, read] Archive A2, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Paths are relative to `src/`. The Mathlib pin and file hashes are in [Sources](../sources/SOURCES.md#chapter-19-19312-the-finite-group-and-the-stable-frame-order).

| Step | Source and scope |
|---|---|
| Base group | `Formalism/FrobeniusOrbits/Statement.lean:24–43,95–101` and `Formalism/TameInertiaTowers/StatementGroup.lean:21` give the definitions. `Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/CoprimeTwoPow.lean:13–106,108–131,141–154,179–304` proves the result. `card_H` divides the totient by two. `orderOf_hcl_u5_eq_two_pow` uses `ind` to exclude a smaller order. `hostGroup` factors the integer power map by `ZMod.lift` and uses equal finite cardinalities. |
| Joint image | `Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/AnyFrame.lean:9–219`. `exists_gen` takes the cyclicity clause of `hostGroup`. `hA_ker` checks both coordinates. `o_eq` divides by the order computed with `Frame.ofGroup_order`. |
| Transport | In the same `TotientGaloisClasses/` directory, `FrameCyclicGenerator.lean:17–71` transports the structure and computes the order, and `ZsmulGeneratorEqZeroOfProjection.lean:15–23,53–70,87–96` gives the frame fields and derived notation. |
| Stabilization | `Development/AutomorphicArithmetic/CharacterBoxes/OrdAny.lean:6–107`. §19.3.10 covered `ord_eq_mul` (6–31). `cl_eq_one_iff` (33–45) uses parity, `unitsMap_unitsMap` (47–50) composes reductions, `step` (52–84) changes levels, and `ordAny` (86–107) picks the attained minimum. |
| Main path | `InertiaGaloisSymmetry/OfCharLevel.lean:27–100` supplies the inherited modulus and quotient. `InertiaGaloisSymmetry/AnyLevel.lean:17–34,105–123` gives specialization and character consumers. `InertiaGaloisSymmetry/AnyFrame.lean:313–353` forwards the frame to the raw host. `Development/AutomorphicArithmetic/CharacterBoxes/FieldChi.lean:20–59` gives the order and assembly call sites. The downstream chain follows the wiring proposition of §19.3.10. |

The Mathlib interfaces for cyclic subgroups, generators, `ZMod.lift` and finite character duality enter by name, with the unit reduction proof and composition law read directly. The field and CM construction, `HostRaw.der`, the second layer construction, and the `FieldRows` producers retain their inherited reading levels. The examples have an exact finite certificate [Checked]. The reading concerns proof text at the pinned archive hash.

**Reading boundary.** The specified A2 bodies are author-level local R3 [Lean, read]. The common-quotient proof and the two character examples are textbook exposition [Expository]. The five conclusions passed same-source initial review. [Open] Different-source final review and Lean kernel replay of these readings. The export evidence for the second constructor remains scoped to the path through `H0` described in §19.3.11.

The [next section](#19313-the-discriminant-of-the-second-hosts-real-subfield) returns to the second constructor to read the discriminant fields of its real subfield.

### 19.3.13 The discriminant of the second host's real subfield

The second constructor starts with a layer at level $e+2$. Its CM field $E$ contains square roots of $-q$ and $-d$, while its real subfield $F$ contains their product. That product retains both odd primes in the discriminant of $F$. To compute the power of $2$, we first study a different quadratic extension, the cyclotomic field over its real part. Its relative different has absolute norm $4$. The corresponding norm for $E/F$ is $1$.

**Examples.** For the archive's sample host $(q,d,e)=(571,599,2)$, the real field has degree $8$ and discriminant $2^{22}\cdot571^4\cdot599^4$. The layer given by $(619,727,3)$ yields a real field of degree $16$ and discriminant $2^{62}\cdot619^8\cdot727^8$. The calculations below verify the host conditions and show how the absolute and root discriminants change with the layer.

**Definitions.** Write $\Delta_K$ for the signed discriminant and $\operatorname{rd}(K)=|\Delta_K|^{1/[K:\mathbb Q]}$. For a number field extension $B/A$, the trace dual of $\mathcal O_B$ is the fractional ideal $\{x\in B:\operatorname{Tr}_{B/A}(x\mathcal O_B)\subseteq\mathcal O_A\}$. Its inverse is the different $\mathfrak D_{B/A}$, an ideal of $\mathcal O_B$. The relative discriminant ideal is its ideal norm down to $\mathcal O_A$. The notation $\mathrm N\mathfrak D_{B/A}$ denotes the absolute ideal norm to $\mathbb Z$.

Put $m=2^e$, $T=4m$, $C=\mathbb Q(\zeta_T)$, $\theta=\zeta_T+\zeta_T^{-1}$, $C^+=\mathbb Q(\theta)$ and $A_e=m(e+1)-1$. With layer generators $a^2=-q$, $b^2=-d$, the identifications of [§19.3.11.1](#193111-complex-conjugation-the-real-fixed-field-and-the-cm-type-of-the-layer-host) give $E=C^+(a,b)$ and $F=C^+(ab)$. These are `hostE ζ a b` and `hostF ζ a b` in Lean, with `hostF` an intermediate field of `hostE`. The field `F1 ζ` denotes $C^+$ inside the ambient layer.

**Lemma 1 (the different in a quadratic tower).** For any tower $B/A/\mathbb Q$,
$|\Delta_B|=|\Delta_A|^{[B:A]}\mathrm N\mathfrak D_{B/A}$.
If $\mathcal O_B=\mathcal O_A[z]$ with quadratic minimal polynomial $f$, then $\mathfrak D_{B/A}=(f'(z))$.

*Proof.* Write $z'$ for the other root and $\delta=z-z'=f'(z)$. The traces of $1/\delta$, $z/\delta$ and $z^2/\delta$ are $0,1,z+z'$ respectively. The trace pairing of $1,z$ against $1/\delta,z/\delta$ thus has determinant $-1$. The latter two elements generate the trace dual, so its inverse is $(\delta)$.

For the tower, transitivity of trace says that $x$ is in the absolute trace dual of $\mathcal O_B$ exactly when $\operatorname{Tr}_{B/A}(xy)$ lies in the absolute trace dual of $\mathcal O_A$ for every $y\in\mathcal O_B$. Indeed, any multiple of $y$ by an element of $\mathcal O_A$ is again in $\mathcal O_B$. After localizing at a prime of $\mathcal O_A$, divide by a local generator of the base trace dual to recover the relative trace dual. Inverting the resulting identity gives $\mathfrak D_{B/\mathbb Q}=\mathfrak D_{B/A}(\mathfrak D_{A/\mathbb Q}\mathcal O_B)$. The norm of an absolute different is the absolute discriminant, and the norm of an extended ideal is the base norm raised to $[B:A]$. This gives the tower formula. The pinned Lean proof uses the conductor times different identity for the derivative, with unit conductor for a full integral generator. $\square$ [Lean, read] for the cited different and norm proof bodies, with the quadratic pairing as textbook exposition. [Sources](../sources/SOURCES.md#chapter-19-19313-discriminant-of-the-second-host)

**Lemma 2 (the real cyclotomic discriminant).** For every $e\ge0$, $\Delta_{C^+}=2^{A_e}$.

*Proof.* Every image of $\theta$ is real. The primitive root $\zeta_T$ is nonreal and satisfies $X^2-\theta X+1$, so $[C:C^+]=2$. The prime-power cyclotomic integral basis gives $\mathcal O_C=\mathbb Z[\zeta_T]$, hence $\mathcal O_C=\mathcal O_{C^+}[\zeta_T]$. Lemma 1 gives different generator $\zeta_T-\zeta_T^{-1}$. Multiplication by the unit $\zeta_T$ turns it into $(\zeta_T-1)(\zeta_T+1)$. Both $\zeta_T$ and $-\zeta_T=\zeta_T^{1+T/2}$ are primitive, and $\Phi_T(X)=X^{2m}+1$ has value $2$ at $1$. Each factor has absolute norm $2$, so $\mathrm N\mathfrak D_{C/C^+}=4$.

The derivative of $\Phi_T$ at $\zeta_T$ is $2m\zeta_T^{2m-1}$, giving $|\Delta_C|=(2m)^{2m}=2^{2m(e+1)}$ on the cyclotomic integral basis. The tower identity first divides by $4$, then takes a square root. Total reality gives the positive sign. For $e=0$, $C=\mathbb Q(i)$ and $C^+=\mathbb Q$, giving $A_0=0$.

In `DiscriminantRealSubfield.lean:77–126` the proof excludes $\zeta_T$ from the real field to identify the minimal polynomial and degree. Lines 128–197 use the integral generation result, remove the conductor from `conductor_mul_differentIdeal` and evaluate the derivative after extending scalars. The two norms are computed on the primitive roots $\zeta_T,-\zeta_T$. Lines 212–246 use the prime-power absolute discriminant, norm transitivity and positivity. Lines 256–315 transport the result from the real subfield of $\mathbb Q(\zeta_T)$ to the generated subfield of the ambient layer. $\square$ [Lean, read] [Sources](../sources/SOURCES.md#chapter-19-19313-discriminant-of-the-second-host)

**Lemma 3 (compositum with coprime discriminants).** Let $K_1/\mathbb Q$ be Galois and suppose $K_1,K_2$ have coprime discriminants. Then they are linearly disjoint, and their compositum has absolute discriminant $|\Delta_{K_1}|^{[K_2:\mathbb Q]}|\Delta_{K_2}|^{[K_1:\mathbb Q]}$.

*Proof.* The tower identity makes the absolute discriminant of the intersection divide both discriminants. Minkowski's bound rules out absolute discriminant $1$ in degree greater than one. Trivial intersection with a Galois factor gives linear disjointness. The two extended absolute differents are coprime: each contains its field's discriminant, and Bézout's identity applies in the compositum. For linearly disjoint fields with these coprime differents the base-change identity identifies $\mathfrak D_{K_1K_2/K_2}$ with the extension of $\mathfrak D_{K_1/\mathbb Q}$. Its local content is that an unramified base change preserves the different, while an unramified extension stays unramified after base change. Lemma 1 and the two degrees now give the formula. The pinned proof of the base-change step uses divisibility in both directions. The transported trace-dual basis gives the first divisibility. Transitivity applied in both orders and coprimality of the extended ideals give the reverse divisibility. $\square$ [Lean, read] for the compositum proof. [Sources](../sources/SOURCES.md#chapter-19-19313-discriminant-of-the-second-host)

**Theorem 19.3.13 (the real discriminant bound).** Let $e\ge0$ and let $q,d$ be distinct primes with $q\equiv d\equiv3\pmod4$. Then
$\Delta_F=2^{2A_e}(qd)^m$ and $\Delta_E=2^{4A_e}(qd)^{2m}=\Delta_F^2$.
Both root discriminants equal $2^{e+1-1/m}\sqrt{qd}$. In particular,
$2^{e+1-1/m}\sqrt d\le\operatorname{rd}(F)<(T/2)\sqrt{qd}$.
In absolute-discriminant form, $\Delta_F$ is exactly one quarter of $((T/2)\sqrt{qd})^{2m}$. The ramified rational primes are $q,d$ and, for $e\ge1$, $2$. The discriminant exponents at $2$ are $2A_e$ and $4A_e$ in $F$ and $E$, and at each of $q,d$ they are $m$ and $2m$.

*Proof.* The field $M=\mathbb Q(ab)$ is quadratic, since $(ab)^2=qd$ and $qd$ is squarefree. The congruences give $qd\equiv1\pmod4$. The element $\omega=(1+ab)/2$ satisfies $X^2-X+(1-qd)/4$. On $1,\omega$ the trace matrix has entries $2,1,1,(1+qd)/2$, so its determinant is $qd$. The square of the index in the full ring of integers divides this determinant. Squarefreeness forces index $1$. This is the real quadratic application of `quadDiscr`. The imaginary integer bases are familiar from Chapter 17's canonical RayData. Here we take $\Delta_{\mathbb Q(a)}=-q$ and $\Delta_{\mathbb Q(b)}=-d$ as quadratic discriminant inputs.

Apply Lemma 3 to $M$ and $C^+$. The first discriminant is odd and the second a power of $2$, and $M/\mathbb Q$ is Galois. The compositum $F$ has degree $2m$. Its total reality gives $\Delta_F=2^{2A_e}(qd)^m$. Thus every odd factor comes from the original $qd$.

For $E$, first compose the two imaginary quadratic fields. Their discriminants $-q,-d$ are coprime, so $J=\mathbb Q(a,b)$ has degree $4$ and absolute discriminant $q^2d^2$. This is the two-prime case of `mqDiscr`. Its induction starts with `quadDiscr` on one imaginary quadratic field. The step isolates the last prime, excludes it from the earlier discriminant by distinctness, then applies the compositum formula. The count of complex places restores the sign. Apply Lemma 3 again to the Galois field $J$ and $C^+$. The degree is $4m$. Every embedding sends $a$ to an imaginary square root of $-q$, so there are $2m$ complex places. The sign is therefore $(-1)^{2m}=1$, yielding $\Delta_E=2^{4A_e}(qd)^{2m}$. Dividing the exponents by the degrees gives the root discriminants. Since $T/2=2^{e+1}$, the ratio at the upper bound is $2^{-1/m}$, and its $2m$-th power is $1/4$. The lower bound uses $q\ge1$. Finally, a rational prime ramifies exactly when it divides the absolute discriminant. This gives the claimed prime list, including the disappearance of $2$ at $e=0$.

In `DiscrB.lean:125–200` the proof forms two intermediate fields inside `hostF`, lifts the generators, checks squarefreeness and the residue modulo $4$, transports the real cyclotomic discriminant by an equivalence and proves that the two intermediate fields generate the whole field. At lines 47–123 the complex version forms the analogous fields inside `hostE`, using the pair of imaginary generators in the first. Both apply the compositum theorem with the inherited field identifications and degrees. The lemmas `sqF`, `rdE` and `rdF` normalize the results. The `hostDiscr_of` wrapper returns all five clauses under `HostHyp`. Its stronger congruences imply distinctness and the conditions modulo $4$. Its Legendre condition serves the host construction. $\square$ [Lean, read] for the `HostHyp` instance. The weaker sufficient hypotheses and strict inequality are textbook deductions. [Sources](../sources/SOURCES.md#chapter-19-19313-discriminant-of-the-second-host)

**First host calculation.** For $(571,599,2)$, trial division by $2,3,5,7,11,13,17,19,23$ suffices. The remainder lists are $(1,1,1,4,10,12,10,1,19)$ and $(1,2,4,4,5,1,4,10,1)$. We have $571=8\cdot71+3$, $599=16\cdot37+7$ and $63^2\equiv543\equiv-599\pmod{571}$. This is the archived full host `H0` over `cyclicFrame 2`. Here $m=4$, $T=16$ and $qd=342029$. The cyclotomic field has degree $8$ and $|\Delta_C|=8^8=2^{24}$. Dividing by $4$ and taking the square root gives $\Delta_{C^+}=2^{11}$. The quadratic field has discriminant $342029$. Thus $\Delta_F=(2^{11})^2(342029)^4$, with exponents $(22,4,4)$ at $(2,571,599)$ in degree $8$. The degree-$16$ field $E$ has exponents $(44,8,8)$. The common root discriminant $2^{11/4}\sqrt{342029}$ lies between $2^{11/4}\sqrt{599}$ and $8\sqrt{342029}$, and its square $2^{11/2}\cdot342029$ exceeds $16=4m$. [Expository]

**Second host calculation.** For $(619,727,3)$ the same trial primes suffice. Their remainders are $(1,1,4,3,3,8,7,11,21)$ and $(1,1,2,6,1,12,13,5,14)$. We have $619=8\cdot77+3$, $727=16\cdot45+7$ and $65^2\equiv511\equiv-727\pmod{619}$. Thus `HostHyp` holds, and the inherited constructor gives a `HostAx` over `cyclicFrame 3`. Here $m=8$, $T=32$ and $qd=450013$. The cyclotomic field has degree $16$ and $|\Delta_C|=16^{16}=2^{64}$. The same different norm gives $\Delta_{C^+}=2^{31}$, while $\Delta_M=450013$. Thus $\Delta_F=(2^{31})^2(450013)^8$ with exponents $(62,8,8)$ at $(2,619,727)$ in degree $16$. The degree-$32$ field $E$ has exponents $(124,16,16)$. The common root discriminant $2^{31/8}\sqrt{450013}$ lies between $2^{31/8}\sqrt{727}$ and $16\sqrt{450013}$, and its square $2^{31/4}\cdot450013$ exceeds $32=4m$. [Expository]

**Failure cases.** Drop coprimality of the odd radicands by taking $q=d=11$ and $e=2$. Then $ab=\pm11$, so $F=C^+$ has degree $4$ and discriminant $2^{11}$. The factor $11^8$ from a literal substitution into the theorem disappears along with the purported quadratic factor. Drop oddness by taking $q=2,d=7,e=0$. Then $F=\mathbb Q(\sqrt{14})$ and $\Delta_F=56$, four times the proposed $14$. The trace matrix on $1,\sqrt{14}$ is diagonal with entries $2,28$. Any nontrivial index in the ring of integers would be $2$. There can be no new integral element $(u+v\sqrt{14})/2$ with $u$ or $v$ odd, because its norm would require $u^2-14v^2\equiv0\pmod4$. The value equals the proposed strict upper bound $2\sqrt{14}$. At $e=1$, the same pair also tests the overlap of discriminant supports. Now $C^+=\mathbb Q(\sqrt2)$ has discriminant $8$ and $M$ has discriminant $56$. The fields are distinct quadratic fields. The integral element $(\sqrt2+\sqrt{14})/2$ has square $4+\sqrt7$, so it lies in the full ring of integers, outside the product order with basis $1,\sqrt2,\sqrt{14},\sqrt{28}$. The trace pairing on this basis is the tensor product of the two quadratic pairings and gives discriminant $8^2\cdot56^2$. The exhibited half-element forces an index divisible by $2$, so the field discriminant is strictly smaller than this uncorrected product. The residue condition also matters among odd primes: $q=3,d=5,e=0$ gives $\mathbb Q(\sqrt{15})$ with discriminant $60$ by the same index test modulo $4$. [Expository]

**Back to HostDer.** At $e=\varphi.e\ge2$ the raw host has `QS` equal to $T$ and `condN` equal to $Tqd$. The inherited frame calculation gives `φ.ord` equal to $m$. The binding `hdisc` at `NonemptyFieldAxiomsCyclicPow.lean:541` supplies five fields of `HostDer`.

- `discr_sq` takes the third clause of `hdisc`. As $[E:F]=2$, the identity also gives $\mathrm N\mathfrak D_{E/F}=1$. Thus $E/F$ is unramified at every finite prime.
- `discr_primes` uses the first clause. Each prime divisor of $\Delta_E$ divides $2$ or $qd$, hence `condN`. The exponent at $2$ is positive for $e\ge2$, and $d$ divides $qd$ with positive discriminant exponent. The field requires this containment and the two explicit divisibilities.
- `rd_ge` and `rd_le` rewrite `H.rd` using `rd_eq`, which substitutes the degree into the fourth clause. The proof of `real_ge` uses $\sqrt d\le\sqrt{qd}$, and `real_le` bounds $2^{e+1-1/m}$ by $T/2$.
- `rd_sq_ge` uses `rd_eq` and the frame order. Since $1/m\le1$ and $2e\ge e+2$ for $e\ge2$, the squared root discriminant is at least $2^{2e}qd\ge2^{e+2}=4m$.

The five assignments are at lines 590–594 and 629–649. The fifth clause of `hdisc` independently gives the same root discriminant on $F$. The two bounds use the original $q,d$ and the same level $e$ as the raw host. The group, layer and frame inputs for this calculation are named in §§19.3.10–19.3.11. The real-field identification used here is in §19.3.11.1. [Lean, read] [Sources](../sources/SOURCES.md#chapter-19-19313-discriminant-of-the-second-host)

**Reading the two towers.** The calculation in Lemma 2 takes the different of the cyclotomic extension $C/C^+$. The return to `HostDer` takes the different of $E/F$. For the primitive-root integral basis and absolute discriminant used in Lemma 2, continue to [§19.3.14](#19314-integral-power-bases-and-discriminants-at-prime-power-conductor).

### 19.3.14 Integral power bases and discriminants at prime-power conductor

The second host requires the integer ring of the pure cyclotomic field and its absolute discriminant. A derivative computes the trace determinant of a power basis, even when the corresponding order is proper. The calculation first restricts the possible prime divisors of the index. A separate argument then eliminates them.

**Examples.** For primitive roots of orders $8$ and $9$, the field discriminants are $256$ and $-19683$. We will obtain each from both a trace matrix and a derivative norm.

**Definitions.** For a number field $K$, let $\mathcal O_K$ be its ring of integers and $\Delta_K$ the signed determinant of the trace pairing on an integral basis. For a subring $A\subseteq\mathcal O_K$ of finite additive index, let $D(A)$ be the determinant on a $\mathbb Z$-basis of $A$. If $U$ expresses that basis in an integral basis, the trace matrix is $U^{\mathsf T}G U$, where $G$ is the integral trace matrix. Hence $D(A)=[\mathcal O_K:A]^2\Delta_K$, by the determinant formula for the index of integer lattices. We use the ordinary, unnormalized trace and norm.

**Theorem.** For each prime $p$, integer $r\ge1$ and primitive $p^r$-th root $\zeta$, put $K=\mathbb Q(\zeta)$, $b=p^{r-1}$ and $d=b(p-1)$. Then $(1,\zeta,\ldots,\zeta^{d-1})$ is an integral basis, and $\Delta_K=(-1)^{\lfloor d/2\rfloor}p^{rd-b}$. In particular $|\Delta_K|=p^{p^{r-1}(r(p-1)-1)}$. At $r=0$, the conductor is $1$, $K=\mathbb Q$, the basis is $(1)$ and the discriminant is $1$.

**Lemma 1 (the trace determinant of the order).** With $r\ge1$, the minimal polynomial is $f(X)=\sum_{j=0}^{p-1}X^{jb}$, and $D(\mathbb Z[\zeta])=(-1)^{\lfloor d/2\rfloor}p^{rd-b}$.

*Proof.* In $(X^b-1)f(X)=X^{p^r}-1$, the roots of $X^b-1$ are exactly the nonprimitive $p^r$-th roots. All roots are simple in characteristic zero. Modulo $p$ the two binomials become $(X-1)^b$ and $(X-1)^{p^r}$. Cancel in $\mathbb F_p[X]$ to obtain $f(X+1)\equiv X^d\pmod p$. The constant term $f(1)=p$ is divisible by $p$ only once, so $f(X+1)$ is Eisenstein. Irreducibility survives translation. Monic division by $f$ now gives the indicated power basis of $A=\mathbb Z[\zeta]$, and $A$ has full rank in $\mathcal O_K$.

Let $V$ have rows $(1,\zeta_i,\ldots,\zeta_i^{d-1})$ for the conjugates $\zeta_i$. The trace matrix is $V^{\mathsf T}V$. The Vandermonde determinant gives $D(A)=\prod_{i<j}(\zeta_j-\zeta_i)^2$. Each unordered pair contributes one negative of its squared difference to $\prod_i f'(\zeta_i)$, so $D(A)=(-1)^{d(d-1)/2}N_{K/\mathbb Q}(f'(\zeta))$.

Differentiate the binomial identity and evaluate at $\zeta$ to get $(\zeta^b-1)f'(\zeta)=p^r\zeta^{p^r-1}$. The root $\eta=\zeta^b$ has order $p$. Its minimal polynomial is the degree $p-1$ geometric sum, so $N_{\mathbb Q(\eta)/\mathbb Q}(1-\eta)=p$. The tower degree is $[K:\mathbb Q(\eta)]=b$. Thus $|N_{K/\mathbb Q}(\eta-1)|=p^b$. The norm of a rational scalar is its $d$-th power and that of a root of unity has absolute value $1$. Consequently $|N_{K/\mathbb Q}(f'(\zeta))|=p^{rd-b}$.

For $p^r>2$, all embeddings come in complex-conjugate pairs, so the derivative norm is positive and the Vandermonde sign is $(-1)^{d/2}$. At conductor $2$, $\zeta=-1$, $d=1$ and $f'=1$. For $p=2$ the denominator above is the scalar $-2$, whose norm is positive when $r\ge2$. At $r=2$ the field is $\mathbb Q(i)$ with determinant $-4$, and at $r\ge3$ the determinant is positive. $\square$

**Lemma 2 (removing a denominator at an Eisenstein prime).** Suppose $\pi$ generates a number field and its monic minimal polynomial $g\in\mathbb Z[X]$ of degree $d$ is Eisenstein at $p$. If $x$ is integral and $px\in\mathbb Z[\pi]$, then $x\in\mathbb Z[\pi]$.

*Proof.* Write $px=\sum_{i=0}^{d-1}a_i\pi^i$ and let $j$ be the first index with $p\nmid a_j$, if one exists. Multiply by $\pi^{d-1-j}$. Terms with $i<j$ lie in $p\mathbb Z[\pi]$ by their coefficients. Terms with $i>j$ do as well, since $g(\pi)=0$ implies $\pi^d\in p\mathbb Z[\pi]$. Subtract those terms and divide their coefficients by $p$ to get $a_j\pi^{d-1}=py$ for some integral $y$. The norm on the left has $p$-adic valuation $d-1$, since $N(\pi)=(-1)^dg(0)$ and $p\nmid a_j$. The norm on the right is $p^dN(y)$, divisible by $p^d$ because $y$ is integral. This contradiction shows that every coefficient is divisible by $p$. Repeating the argument with integral multiples of $x$ removes any denominator $p^s$. $\square$

**Proof of the theorem.** Put $\pi=\zeta-1$. The orders $\mathbb Z[\pi]$ and $\mathbb Z[\zeta]$ agree by translation. The squared-index identity and Lemma 1 show that the index is a power of $p$. The quotient $\mathcal O_K/A$ is killed by its order, so each integral $x$ has some $p^s x\in A$. The minimal polynomial of $\pi$ is $f(X+1)$, so Lemma 2 gives $x\in A$. The order determinant is now the field discriminant. Mathlib obtains the denominator bound directly from the trace pairing: the coordinates of an integral $x$ in powers of $\pi$ satisfy the trace Gram system with integral right-hand side $\operatorname{Tr}(x\pi^j)$. Multiplication by the adjugate gives $D(A)x\in A$. $\square$

**Calculation at conductor $8$.** For $z=\zeta_8$, the conjugate exponents are $1,3,5,7$. Thus $\operatorname{Tr}(z^k)=z^k\sum_{j=0}^3(z^{2k})^j$, which is zero unless $4\mid k$. For $k=0,\ldots,6$ the values are $(4,0,0,0,-4,0,0)$. The Gram rows are $(4,0,0,0)$, $(0,0,0,-4)$, $(0,0,-4,0)$, $(0,-4,0,0)$. The last three indices form an antidiagonal block, giving determinant $4[-(-4)^3]=256$. Here $f=X^4+1$, $f'(z)=4z^3$ and $N(z)=1$ by the constant coefficient of $f$. Thus $N(f'(z))=4^4$ and the Vandermonde sign is $(-1)^6=1$.

**Calculation at conductor $9$.** The conjugate exponents are $1,2,4,5,7,8$. Subtract the sum over the multiples of $3$ from that over all residues modulo $9$. For $z=\zeta_9$ this gives $\operatorname{Tr}(z^k)=9\mathbf 1_{9\mid k}-3\mathbf 1_{3\mid k}$, with values $(6,0,0,-3,0,0,-3,0,0,6,0)$ for $k=0,\ldots,10$. The Gram rows are $(6,0,0,-3,0,0)$, $(0,0,-3,0,0,-3)$, $(0,-3,0,0,-3,0)$, $(-3,0,0,-3,0,0)$, $(0,0,-3,0,0,6)$ and $(0,-3,0,0,6,0)$. Reorder both axes as $(0,3,1,4,2,5)$. The first block has determinant $6(-3)-9=-27$. The other block has zero diagonal blocks and identical off-diagonal blocks with rows $(-3,-3)$ and $(-3,6)$. Exchanging the two pairs of columns has positive sign, so the remaining determinant is $(-27)^2$. The full determinant is $(-27)^3=-19683$.

Here $f=X^6+X^3+1$ and $f'(z)=3z^2(2z^3+1)$. Again $N(z)=1$. Put $w=z^3$. The product $(2w+1)(2w^2+1)=4-2+1=3$ uses $w^3=1$ and $w+w^2=-1$. The tower degree over $\mathbb Q(w)$ is $3$, so $N(2w+1)=3^3$ and $N(f'(z))=3^6\cdot3^3=19683$. The Vandermonde sign is $(-1)^{15}=-1$.

**Failure with a proper order.** In $\mathbb Q(i)$ the theorem gives $\mathcal O_K=\mathbb Z[i]$ and $\Delta_K=-4$. The integral generator $2i$ of the field gives the order $\mathbb Z+2i\mathbb Z$ of index $2$. Its trace matrix on $(1,2i)$ is diagonal with entries $2,-8$. Its minimal polynomial $X^2+4$ has derivative $4i$ at $2i$, of norm $16$. Both methods give $-16$ for the order. The factor $2^2$ is the square of the index.

**Remark (Lean production and consumption).** Mathlib's IsCyclotomicExtension.discr_prime_pow works on a field power basis. It differentiates the cyclotomic product identity, applies the norm calculation in separate odd-prime and two-power branches, and handles conductors $1$ and $2$ by rank-one trace. The rational integral-closure proof first bounds denominators using the determinant of the translated basis. Its Eisenstein supplier removes the prime denominator by coefficient induction, isolating a norm with the exponent $d-1$ as in Lemma 2. Mathlib transports the order basis along the integral-closure equivalence to the integer ring. Rat.discr_prime_pow then compares that basis with the field basis by localization and reindexing. Rat.adjoin_singleton_eq_top uses the same integral basis in its prime-power branch.

For every integer $e\ge0$, put $m=2^e$ and let $z$ be primitive of order $2^{e+2}$. The consumer takes $C=\mathbb Q(z)$, including when this is the generated subfield of a larger layer. Substitution $p=2$, $r=e+2$, $b=d=2m$ gives $\mathcal O_C=\mathbb Z[z]$ and $|\Delta_C|=2^{2m(e+1)}$. The signed value is negative exactly at $e=0$. In DiscriminantRealSubfield.lean:128–144, generation over $\mathbb Z$ implies generation over the integer ring of the real subfield. At lines 212–228 the signed integer is used through its absolute value. The relative different norm $4$, coprime composita and five HostDer fields are inherited from §19.3.13. The prime in the theorem refers to the conductor of $C$.

[Lean, read] for the cited production bodies and consumer branches. The hand calculations and proper-order example are textbook deductions. [Sources](../sources/SOURCES.md#chapter-19-19314-prime-power-cyclotomic-integral-bases)

### 19.3.15 Integral bases at general cyclotomic conductor

Multiplying integral basis elements of two linearly disjoint fields gives a rational basis of their compositum. To decide whether it is an integral basis, we must also control its span over the integers. Mathlib does this by identifying a relative trace-dual lattice and then taking its dual.

**Examples.** At conductor $15$ the factors are $3$ and $5$. At conductor $20$ the factors are $4$ and $5$. In each example the factor degrees are $2,4$, and the eight products form an integral basis. For the distinct quadratic fields $\mathbb Q(i)$ and $\mathbb Q(\sqrt3)$ the four products instead span an order of index $4$.

**Definitions.** Write $O_H$ for the integer ring of a number field $H$ and $\Delta_H$ for its signed discriminant. In a finite extension $H/F$, the dual of a full $O_F$-lattice $M$ is $M^\vee=\{s\in H:\operatorname{Tr}_{H/F}(sM)\subseteq O_F\}$. The dual of $O_H$ is the inverse different $\mathfrak D_{H/F}^{-1}$. A product of two integer rings in a common field means the ring of finite sums of products.

**Lemma 1 (cyclotomic subfields).** For positive coprime $a,b$, let $z$ have order $ab$ and put $x=z^b$, $y=z^a$, $F=\mathbb Q(x)$, $G=\mathbb Q(y)$, $H=\mathbb Q(z)$. Then $x,y$ have orders $a,b$, $FG=H$, and $\mathbb Z[x,y]=\mathbb Z[z]$.

*Proof.* The equality $z^{bk}=1$ holds exactly when $a\mid k$, and the argument for $y$ interchanges $a,b$. Choose integers $u,v$ with $bu+av=1$. Then $x^uy^v=z$. Reduce $u,v$ modulo $a,b$ to express this product with nonnegative exponents. Both inclusions of the rings follow, and taking fractions gives $FG=H$. Any other primitive root of a fixed order is a power of the designated root, since the powers already list all the roots of the binomial. This also gives the same generated ring for any choice of the primitive roots. $\square$

The source assigns cyclotomic structures to the two generated fields. It identifies their supremum by taking the least common multiple and using uniqueness of the cyclotomic subfield inside the ambient field. The least-common-multiple supplier uses the equality of the algebra generated by two roots and the algebra generated by a primitive root of the least common multiple. In the coprime case the product $xy$ has order $ab$, and the Bézout calculation gives explicit coordinates for the specified $z$.

**Lemma 2 (relative integral basis).** Let $F,G$ be linearly disjoint number fields over $\mathbb Q$ in a common overfield, with $H=FG$. Suppose $I=\mathfrak D_{F/\mathbb Q}O_H$ and $J=\mathfrak D_{G/\mathbb Q}O_H$ satisfy $I+J=O_H$. For every integer basis $(\beta_j)$ of $O_G$, its images form an $O_F$-basis of $O_H$. Multiplication induces an integral algebra isomorphism $O_F\otimes_{\mathbb Z}O_G\longrightarrow O_H$.

*Proof.* Over $\mathbb Q$, multiplication identifies $F\otimes_{\mathbb Q}G$ with $H$. The multiplication matrix of an element of $G$ on the $F$-basis $(\beta_j)$ is the rational matrix on $G$ viewed over $F$. Consequently $\operatorname{Tr}_{H/F}|_G=\operatorname{Tr}_{G/\mathbb Q}$. The rational dual basis $(\beta_j^*)$ is therefore also the relative dual basis. For $N=\sum_j O_F\beta_j$ we have $N^\vee=\sum_j O_F\beta_j^*$. Since $\beta_j\in O_H$, the relative coordinates of an element $s\in O_H^\vee$ on the dual basis, namely $\operatorname{Tr}_{H/F}(s\beta_j)$, lie in $O_F$. This gives $O_H^\vee\subseteq N^\vee$.

For clarity, the different equality inherited from §19.3.13 is applied with exactly these two ideals. Extending the last inclusion to $O_H$ gives $\mathfrak D_{H/F}^{-1}\subseteq J^{-1}$, since the $\beta_j^*$ span the absolute trace dual of $O_G$. Inversion gives $\mathfrak D_{H/F}\mid J$. The two towers give $I\mathfrak D_{H/F}=J\mathfrak D_{H/G}$, and $I+J=O_H$ gives $J\mid\mathfrak D_{H/F}$. Hence $O_H^\vee=J^{-1}$. As each $\beta_j^*$ belongs to $J^{-1}$, this gives $N^\vee\subseteq O_H^\vee$ as well.

Testing with dual basis elements gives $(N^\vee)^\vee=N$. For any nonzero fractional $O_H$-ideal $U$, its relative trace dual is $\mathfrak D_{H/F}^{-1}U^{-1}$. Indeed the trace condition on $sU$ permits testing $su$ against all of $O_H$ because $U$ is an ideal. It is equivalent to $sU\subseteq\mathfrak D_{H/F}^{-1}$, giving the formula by invertibility of $U$. Applying it twice with $U=O_H$ gives $(O_H^\vee)^\vee=O_H$. Thus $N=O_H$. Independence holds over $F$, so these are basis coordinates. The inverse of multiplication takes $w=\sum_j c_j\beta_j$ to $\sum_j c_j\otimes\beta_j$, with $c_j\in O_F$. If $(\alpha_i)$ is an integer basis of $O_F$, expansion of the $c_j$ gives the integer basis $(\alpha_i\beta_j)$ of $O_H$. $\square$

The local form of the hypothesis is that at every nonzero prime of $O_H$ at least one of the extended differents becomes the unit ideal. The source obtains this from $\gcd(|\Delta_F|,|\Delta_G|)=1$. Indeed the adjugate of the integral Gram matrix gives $\Delta_F O_F^\vee\subseteq O_F$ for the absolute trace dual, so $\Delta_F$ lies in the absolute different. The same argument for $G$ and an integer Bézout identity give $I+J=O_H$. For Galois factors the support of the different above a ramified rational prime is the whole fiber, so a shared ramified prime violates the local hypothesis.

**Theorem 19.3.15.** For every integer $n\ge1$ and primitive $n$-th root $z$ in characteristic zero, $O_{\mathbb Q(z)}=\mathbb Z[z]$ with integer basis $(z^k)_{0\le k<\varphi(n)}$. For every positive coprime factorization $n=ab$ the factors of Lemma 1 give the tensor isomorphism of Lemma 2. The signed discriminant is $(-1)^{\lfloor\varphi(n)/2\rfloor}n^{\varphi(n)}\big/\prod_{p\mid n}p^{\varphi(n)/(p-1)}$, with the product over rational primes.

*Proof.* First establish the discriminant formula independently of the general integral basis, as the source does. Use the cyclotomic degree $\varphi(n)$ and Galois property from Chapter 6. The sign comes from $\varphi(n)/2$ complex pairs for $n>2$ and from $\mathbb Q$ for $n=1,2$. The absolute formula at a prime power is §19.3.14, with $1$ at conductor $1$. Induct on the number of distinct primes, taking $a$ to be a full prime-power factor and $b$ the complementary product. The smaller absolute discriminants divide $a^{\varphi(a)}$ and $b^{\varphi(b)}$, since each denominator exponent is bounded by the corresponding totient. They are coprime. Lemma 1 and the degrees with $\varphi(ab)=\varphi(a)\varphi(b)$ give linear disjointness. Lean uses instead the Galois and coprime discriminant criterion of §19.3.13, Lemma 3. The same lemma gives $|\Delta_H|=|\Delta_F|^{\varphi(b)}|\Delta_G|^{\varphi(a)}$. The numerators combine into $(ab)^{\varphi(a)\varphi(b)}$. For $p\mid a$ the denominator exponent becomes $\varphi(b)\varphi(a)/(p-1)$, an integer since $p-1\mid\varphi(a)$ by prime factorization. For $p\mid b$ interchange the factors. This proves the formula and support at all conductors.

Now induct again on the number of distinct primes. The prime-power basis, including conductor $1$, is inherited from §19.3.14. In the coprime step the support just proved gives comaximal differents. Apply Lemma 2 using Lemma 1 and the two smaller bases. This gives $O_H=O_FO_G=\mathbb Z[x,y]=\mathbb Z[z]$. Monic division by the minimal polynomial $\Phi_n$ gives the asserted basis. The same argument after the induction proves the tensor identity for any coprime factorization, including a rank-one factor. $\square$

**Two changes of basis.** Put $d_b=\varphi(b)$ and $t_{i d_b+j}=x^iy^j$ for $0\le i<\varphi(a)$, $0\le j<d_b$. The forward map sends $t_{i d_b+j}$ to the remainder of $Z^{bi+aj}$ modulo $\Phi_{ab}(Z)$. The inverse sends $z^k$ to the product of the remainders of $X^{uk\bmod a}$ modulo $\Phi_a(X)$ and $Y^{vk\bmod b}$ modulo $\Phi_b(Y)$. The identity $bu+av=1$ recovers $z$, and $bu\equiv1\pmod a$, $av\equiv1\pmod b$ recover $x$ and $y$ from the inverse. All reductions are monic divisions over $\mathbb Z$. Flattening the pair of indices is a reindexing. The passage from products to powers uses integer linear combinations.

**Conductor $15$.** Use $x=z^5$, $y=z^3$ and $z=x^2y^2$ since $5\cdot2+3\cdot2\equiv1\pmod{15}$. Reduce with $x^2=-1-x$, $y^4=-1-y-y^2-y^3$, and $\Phi_{15}(Z)=Z^8-Z^7+Z^5-Z^4+Z^3-Z+1$, obtained by dividing $Z^{15}-1$ by $(Z-1)\Phi_3(Z)\Phi_5(Z)$. For example the relation gives row 5 on the left, and multiplication by $z$ followed by reduction gives row 3. On the right $z^7=x^{14}y^{14}=x^2y^4$.

| $k$ | $t_k$ in the power basis | $z^k$ in the product basis |
|---:|---|---|
| 0 | $1$ | $t_0$ |
| 1 | $z^3$ | $-t_2-t_6$ |
| 2 | $z^6$ | $-t_4-t_5-t_6-t_7$ |
| 3 | $z^9=-1+z^2-z^3-z^6+z^7$ | $t_1$ |
| 4 | $z^5$ | $-t_3-t_7$ |
| 5 | $z^8=-1+z-z^3+z^4-z^5+z^7$ | $t_4$ |
| 6 | $z^{11}=-z-z^6$ | $t_2$ |
| 7 | $z^{14}=1-z^2+z^3-z^4+z^6-z^7$ | $t_0+t_1+t_2+t_3+t_4+t_5+t_6+t_7$ |

For a primitive $p$-th root, the power trace is $p-1$ if $p$ divides the exponent and $-1$ otherwise. The factor matrices have rows $(2,-1),(-1,-1)$ and $(4,-1,-1,-1),(-1,-1,-1,-1),(-1,-1,-1,4),(-1,-1,4,-1)$. The first determinant is $-3$. Subtract row 2 from rows 1, 3 and 4 in the fifth-root matrix, giving $(5,0,0,0),(0,0,0,5),(0,0,5,0)$ in those positions. Expansion gives $125$. The product matrix is the Kronecker product because multiplication on a simple tensor has the product trace. Its determinant is $(-3)^4(125)^2=3^4 5^6=1265625$. The inverse integer matrix makes the change unimodular, so the power-basis determinant agrees. Directly, its Gram entry at $(i,j)$ is the power trace at $k=i+j$, namely $15\mathbf1_{15\mid k}-5\mathbf1_{5\mid k}-3\mathbf1_{3\mid k}+1$. This follows by removing the nonunit residues divisible by $3$ or $5$ and adding back their intersection.

**Conductor $20$.** Use $x=z^5$, $y=z^4$ and $z=xy^4$, since $5+4\cdot4\equiv1\pmod{20}$. Reduce with $x^2=-1$, the same relation for $y^4$, and $\Phi_{20}(Z)=Z^8-Z^6+Z^4-Z^2+1$. This polynomial is $(Z^{10}+1)/(Z^2+1)$, as the numerator roots have orders $4,20$. It reduces $z^8,z^9$, and $z^{10}=-1$ reduces the other high powers. On the inverse side $z^6=x^6y^{24}=-y^4$ gives row 6.

| $k$ | $t_k$ in the power basis | $z^k$ in the product basis |
|---:|---|---|
| 0 | $1$ | $t_0$ |
| 1 | $z^4$ | $-t_4-t_5-t_6-t_7$ |
| 2 | $z^8=-1+z^2-z^4+z^6$ | $-t_3$ |
| 3 | $z^{12}=-z^2$ | $-t_6$ |
| 4 | $z^5$ | $t_1$ |
| 5 | $z^9=-z+z^3-z^5+z^7$ | $t_4$ |
| 6 | $z^{13}=-z^3$ | $t_0+t_1+t_2+t_3$ |
| 7 | $z^{17}=-z^7$ | $-t_7$ |

The quadratic trace matrix has diagonal entries $2,-2$ and off-diagonal entries zero. With the fifth-root matrix this gives tensor determinant $(-4)^4(125)^2=2^8 5^6=4000000$, again unchanged on the other basis. The direct power-basis Gram entries at $k=i+j$ are $20\mathbf1_{20\mid k}-10\mathbf1_{10\mid k}-4\mathbf1_{4\mid k}+2\mathbf1_{2\mid k}$, by removing even residues and multiples of $5$ and adding the multiples of $10$.

**Failure at a shared discriminant prime.** Take $F=\mathbb Q(i)$ and $G=\mathbb Q(\sqrt3)$ inside $\mathbb C$. Their discriminants are $-4$ and $12$. For the latter the basis candidate $(1,\sqrt3)$ has trace determinant $12$, so the only possible nontrivial index is $2$. An integral half-element $(h+k\sqrt3)/2$ would require $h^2-3k^2\equiv0\pmod4$, which forces both even. Distinct quadratic fields are linearly disjoint. Set $z=(\sqrt3+i)/2$, of order $12$ with $z^3=i$ and $z+z^{-1}=\sqrt3$. The compositum is $\mathbb Q(z)$ and has the power basis from the theorem. In that basis the images of $(1,i,\sqrt3,i\sqrt3)$ are $(1,z^3,2z-z^3,2z^2-1)$ by $\Phi_{12}(z)=z^4-z^2+1=0$. They span $1,z^3,2z,2z^2$, so the cokernel is $(\mathbb Z/2\mathbb Z)^2$, and $z$ itself is missing. The tensor trace determinant is $(-4)^2(12)^2=2304$. The field determinant is $2304/4^2=144$, also $12^4/(2^4 3^2)$. The defect is supported precisely at the shared prime $2$.

**Remark (production and consumption).** [Lean, read] applies locally to the general-conductor proof steps below. The source constructs a relative basis and uses its coordinates to prove generation by the images of the two integer rings. It constructs the final single-root basis separately by transporting the power basis of the adjoined algebra. The explicit tensor isomorphism, change of coordinates and examples are textbook deductions.

| Node | Production or actual use |
|---|---|
| Mathlib NumberTheory/NumberField/Cyclotomic/Basic.lean:667–735 | Independently computes the general discriminant using coprime subfields and the different formula |
| Same file:738–799 | Uses absolute discriminants for coprimality, transfers primitive roots to integer rings, applies integral spanning and identifies the singleton adjoin |
| Mathlib RingTheory/DedekindDomain/LinearDisjoint.lean:146–282 | Identifies the relative trace dual, takes its dual, constructs the relative basis and uses its coordinates for generation |
| Mathlib NumberTheory/NumberField/Cyclotomic/Basic.lean:803–813,839–867 | Takes the image in the field, identifies the integral closure and transports the power basis, giving its generator and dimension |
| Archive DiscriminantRealSubfield.lean:128–144,212–228,307–315 | Calls the general generation declaration only at $2^{e+2}$ and calls the prime-power discriminant separately |
| Archive DiscrB.lean:107–108,192–193 | Calls the compositum discriminant formula for the actual quadratic or multiquadratic and real cyclotomic factors |
| Archive NonemptyFieldAxiomsCyclicPow.lean:541,590–594,629–649 | Uses the existing package for the discriminant square, prime divisibilities and three root-discriminant bounds |

The three archive rows retain their scope and reading grades from §§19.3.13–14. [Sources](../sources/SOURCES.md#chapter-19-19315-general-cyclotomic-integral-bases)

**Reading the two basis tables.** In row $k$, the left entry expands $t_k$ in powers of $z$. The right entry expands $z^k$ in products of powers of $x$ and $y$. The field-level trace identity used in Lemma 2 is developed in [§19.3.16](#19316-relative-trace-after-extending-the-base-field).

### 19.3.16 Relative trace after extending the base field

The integral-spanning argument of §19.3.15 tests an element of the relative trace-dual lattice against vectors from the original field. To perform the test we need the same multiplication matrix over two different scalar fields, and we need to recover coordinates in the new basis.

**First example.** Let $a=\sqrt2$, $b=\sqrt3$, and $F=\mathbb Q(b)$. If $(u+vb)^2=2$ for $u,v\in\mathbb Q$, then $2uv=0$. This would make either $2$ or $2/3$ a rational square, contrary to its odd $2$-adic valuation. Thus $1,a$ is a basis over $F$ in $H=F(a)$. For $u,v\in F$, the products of $u+va$ with $1,a$ are $u+va,2v+ua$. Reading their coefficients in columns gives
$\displaystyle M(u+va)=\begin{pmatrix}u&2v\\v&u\end{pmatrix},\qquad \operatorname{Tr}(u+va)=2u,\qquad G=\operatorname{diag}(2,4).$
Indeed $\operatorname{Tr}(1)=2$, $\operatorname{Tr}(a)=0$, and $\operatorname{Tr}(a^2)=4$. The inverse Gram matrix is $\operatorname{diag}(1/2,1/4)$ and its columns give dual vectors $1/2,a/4$. Their pairing columns are $(1,0)$ and $(0,1)$. The tower law gives $[H:\mathbb Q(a)]=2$, so $1,b$ is a basis in the reverse direction. Here the two products are $u+vb,3v+ub$, and
$\displaystyle M(u+vb)=\begin{pmatrix}u&3v\\v&u\end{pmatrix},\qquad \operatorname{Tr}(u+vb)=2u,\qquad G=\operatorname{diag}(2,6).$
The traces of $1,b,b^2$ are $2,0,6$. The inverse Gram is $\operatorname{diag}(1/2,1/6)$, giving the dual $1/2,b/6$ with the same identity pairing columns. In either direction restricting $u,v$ to $\mathbb Q$ gives the original quadratic calculation.

**Definitions.** Let $K$ be a field, let $E,F$ be finite extensions embedded over $K$ into a common field $\Omega$, and identify them with their images. Put $H=EF\subseteq\Omega$. Give $F\otimes_K E$ its $F$-algebra structure through the first factor. Linear disjointness in $\Omega$ means injectivity of the multiplication map $\mu(a\otimes x)=ax$. For a $K$-basis $(b_i)_{i=1}^n$ of $E$, write $x=\sum_i c_i(x)b_i$. The trace of $x$ is the diagonal sum of left multiplication by $x$. The trace Gram matrix is $G_{ij}=\operatorname{Tr}_{E/K}(b_i b_j)$. When this matrix is invertible, the dual basis satisfies $\operatorname{Tr}_{E/K}(b_i b_j^\vee)=\delta_{ij}$. [Stacks Project, Definition 9.27.2](https://stacks.math.columbia.edu/tag/09IF)

**Lemma (tensor coordinates).** The $F$-linear maps
$\displaystyle C(a\otimes x)=(a c_i(x))_i,\qquad D((v_i)_i)=\sum_i v_i\otimes b_i$
are mutually inverse between $F\otimes_K E$ and $F^n$.

*Proof.* The rule for $C$ is additive in both arguments and $K$-balanced by $K$-linearity of the coordinates. Multiplication on the first tensor factor scales all coordinates. Since $c_i(b_j)=\delta_{ij}$ we have $CD=1$. For a simple tensor,
$\displaystyle DC(a\otimes x)=\sum_i ac_i(x)\otimes b_i =a\otimes\sum_i c_i(x)b_i=a\otimes x.$
Simple tensors additively generate, giving $DC=1$. $\square$

**Theorem (field basis and relative trace).** For every $K,E,F,\Omega$ as above, $\mu$ is onto $H$. Linear disjointness, $\mu$ being an $F$-algebra isomorphism, and the image of some (equivalently every) $K$-basis of $E$ being an $F$-basis of $H$ are equivalent. Under linear disjointness an indexed family in $E$ is a $K$-basis exactly when its image is an $F$-basis of $H$. In any such basis the multiplication matrix of every $x\in E$, its trace, and the trace Gram matrix are transported by $K\hookrightarrow F$. The entire relative trace is the $F$-linear extension of the trace on $E$. If $E/K$ is separable, the original trace-dual basis transports to the relative trace-dual basis.

*Proof.* The image of $\mu$ is a subring of $\Omega$ containing both fields and is finite-dimensional over $F$ by the lemma. Multiplication by a nonzero element of the image is an injective endomorphism of this space. It is surjective by finiteness, so $1$ has a preimage and the element is invertible in the image. Hence the image is $H$. The columns of $\mu D$ are precisely $b_i$ in $H$. Since $D$ is invertible, $\mu$ is injective exactly when these columns form a basis. If $h=\sum_i v_i b_i$, then $\mu^{-1}(h)=\sum_i v_i\otimes b_i$. The inverse coordinate map on $H$ is $C\mu^{-1}$. In particular $\mu^{-1}(x)=1\otimes x$ for $x\in E$, so on $E$ the relative coordinates are exactly the original coordinates embedded in $F$.

For descent of a family in $E$, a nonzero $K$-linear relation would give a nonzero $F$-linear relation. If an independent family failed to span $E$, extend it to a $K$-basis by adding a vector. That vector remains independent of the family over $F$, so the original family cannot span $H$.

The $j$th column of multiplication by $x$ over $K$ is $(c_i(xb_j))_i$. The relative column is the coordinate vector of the same product and is its scalar image. Left multiplication by $ax$ for $a\in F$ scales this matrix by $a$, and every element of $H$ is a sum of such products. Taking the diagonal sum gives the trace formulas. Applying them to $b_i b_j$ gives the Gram formula. The nondegeneracy criterion of Chapter 5 gives invertibility of $G$ for a finite separable extension. Extending the entries of $G^{-1}$ gives the inverse of the extended Gram matrix, and its columns give the relative dual basis. Separability enters at this inversion step. $\square$ [Pinned Mathlib, FieldTheory/LinearDisjoint.lean:741–749](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/FieldTheory/LinearDisjoint.lean#L741-L749)

**A separable non-Galois example.** Let $c$ be the real cube root of $5$, $E=\mathbb Q(c)$, and $F=\mathbb Q(\sqrt3)$. Eisenstein at $5$ gives $[E:\mathbb Q]=3$. The real field $E$ omits the nonreal roots of $T^3-5$, so the extension is separable and nonnormal. A reducible cubic over $F$ would have a root in $F$, but every root has degree $3$ over $\mathbb Q$, which does not divide $2$. Thus $1,c,c^2$ is an $F$-basis and the theorem gives linear disjointness. It gives the same conclusion for the quadratic example. For $z=u+vc+wc^2$ the three products with the basis vectors are $z$, $5w+uc+vc^2$, and $5v+5wc+uc^2$, so
$\displaystyle M(z)=\begin{pmatrix}u&5w&5v\\v&u&5w\\w&v&u\end{pmatrix},\qquad \operatorname{Tr}_{H/F}(z)=3u.$
The traces of $1,c,c^2,c^3,c^4$ are $3,0,0,15,0$. Consequently
$\displaystyle G=\begin{pmatrix}3&0&0\\0&0&15\\0&15&0\end{pmatrix},\qquad G^{-1}=\begin{pmatrix}1/3&0&0\\0&0&1/15\\0&1/15&0\end{pmatrix}.$
The product is the identity. The dual vectors $1/3,c^2/15,c/15$ pair to $1$ on the diagonal by the traces of $1$ and $c^3$, and all other products have trace zero. These are also the rational dual vectors.

**Failure of injectivity.** Take $E=F=\mathbb Q(a)$ in the same overfield, with $a^2=2$. In $F$-coordinates on the tensor product, $\mu(u,v)=u+av$, so $\ker\mu=\{(-av,v):v\in F\}$. This is the line generated by $1\otimes a-a\otimes1$. Equivalently, multiplication is evaluation at $a$ on $F[T]/(T^2-2)$ and the kernel is the ideal $(T-a)$. The rank drops from $2$ to $1$. On the tensor product multiplication by $1\otimes a$ has the quadratic matrix with $u=0,v=1$, of trace $0$. On $H=F$ it has matrix $(a)$, of trace $a$. Both input extensions are separable.

**Inseparability boundary.** Take $K=\mathbb F_2(t)$, $F=\mathbb F_4(t)$ and $E=K(a)$ with $a^2=t$. Eisenstein at $t$ over both polynomial rings gives the basis $(1,a)$ before and after extension, hence linear disjointness. The same matrix $\left(\begin{smallmatrix}u&tv\\v&u\end{smallmatrix}\right)$ gives trace zero in characteristic two. Both Gram matrices vanish and neither dual basis exists. [Stacks Project, Lemma 9.20.7](https://stacks.math.columbia.edu/tag/0BIL)

**How the fixed proof produces the basis [Lean, read].** The left subfield in Mathlib is $F$, the right subfield is $E$, and the ambient field in its trace lemma is $H$. Algebraicity of the right factor turns the field supremum into the algebra supremum. The subalgebra proof identifies multiplication with its range using injectivity. The range is the supremum because it contains both factors and consists of sums of products. The top-subalgebra equivalence then identifies the range with $H$. The relative basis is built by tensoring with the unit basis of $F$ over itself, reindexing away the singleton, and mapping along the multiplication equivalence. On an element of $E$ the inverse gives $1\otimes x$. The matrix lemma rewrites each entry as the coordinate of a product, and matches the two coordinates inside $H$. The trace lemma takes the diagonal sum of this matrix. The general linear-map base-change trace lemma uses a parallel tensor basis construction and the entrywise matrix formula for the extended linear map. [Pinned Mathlib, RingTheory/LinearDisjoint.lean:230–294,539–545](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/LinearDisjoint.lean#L230-L294)

**How relative coordinates are used [Lean, read].** Specialize the consumer's base ring to $\mathbb Z$, its two rings to $O_F,O_E$ and its larger ring to $O_H$. An integer basis of $O_E$ first localizes to a rational basis of $E$. Spanning follows by expanding the numerator of an element written with a rational denominator. Independence follows by clearing denominators in a relation and using independence in $O_E$. The integer span of these same vectors in $E$ is exactly the image of $O_E$, by its original basis property.

The field theorem gives an $F$-basis. For $y$ in the relative trace-dual lattice of $O_H$, its coordinate on the $j$th relative dual basis vector is $\operatorname{Tr}_{H/F}(yb_j)$, which belongs to $O_F$ because $b_j\in O_H$. This gives one inclusion of lattices at lines 45–71. At lines 196–199 the field trace identity is used again to turn the pairing of transported basis and dual vectors into $\delta_{ij}$. The lattice equality at lines 146–174 and the bidual step use the separate different-ideal hypotheses of §19.3.15. They are what upgrade spanning over $F$ to spanning over $O_F$. [Pinned Mathlib, RingTheory/DedekindDomain/LinearDisjoint.lean:146–203](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/DedekindDomain/LinearDisjoint.lean#L146-L203)

The next subsection uses the primitive-root integral basis of [§19.3.15](#19315-integral-bases-at-general-cyclotomic-conductor) to present the integer ring by generators and relations. [Sources](../sources/SOURCES.md#chapter-19-19316-relative-trace-after-extending-the-base-field)

### 19.3.17 Cyclotomic integer quotients and translated integral bases

**Motivation.** Two ring maps out of a cyclotomic ring of integers agree everywhere if they agree on the same primitive root. The host uses this when it compares residue maps for Frobenius. The arithmetic input is that the primitive root generates the entire integer ring. We use Chapter 5's multiplication and trace conventions to describe its polynomial relation and the integral coordinates after shifting the root by $1$. [Pinned integral generation](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/Cyclotomic/Basic.lean#L736-L813) · [§5.3.1.10](05-the-square-root-barrier-core-gm.md#53110-power-bases-from-the-quotient-ring-remainders-multiplication-matrices-and-transport)

**First example.** If $z$ is a primitive twelfth root of unity, then $z^4-z^2+1=0$. To use $s=z-1$ as a coordinate, substitute $z=s+1$. The relation becomes $s^4+4s^3+5s^2+2s+1=0$. In particular, multiplication by $s$ sends $s^3$ to $-1-2s-5s^2-4s^3$. The full calculation below explains how this rule carries the very same multiplication operation as its matrix in the $z$-coordinates.

**Definitions.** Fix an integer $n>0$, a cyclotomic number field $K$ of order $n$ over $\mathbb Q$, and any primitive $n$-th root $z$ in $K$. Thus $K=\mathbb Q(z)$. Write $O_K$ for the integral closure of $\mathbb Z$ in $K$, $d=\varphi(n)$, $s=z-1$, and $\Psi_n(T)=\Phi_n(T+1)$. Put $B=(z^j)_{0\le j<d}$ and $C=(s^j)_{0\le j<d}$ in increasing exponent order. For an ordered basis $D$, use column coordinates $[x]_D$, let $M_D(x)$ denote left multiplication by $x$, and let $G_D$ have entries $\operatorname{Tr}_{K/\mathbb Q}(D_iD_j)$.

**Lemma (the integer presentation). [Expository]** Evaluation gives $\mathbb Z$-algebra isomorphisms
$\mathbb Z[T]/(\Phi_n(T))\to O_K$, $[T]\mapsto z$, and
$\mathbb Z[U]/(\Psi_n(U))\to O_K$, $[U]\mapsto s$.
The map from the first quotient to the second sends $[T]$ to $[U+1]$, and its inverse sends $[U]$ to $[T-1]$.

*Proof.* Use the classical identity $O_K=\mathbb Z[z]$ and the fact that the rational minimal polynomial of $z$ is $\Phi_n$ of degree $d$. The image of integer evaluation at $z$ is the whole of $O_K$. If $f(z)=0$, divide $f$ by the monic $\Phi_n$ over $\mathbb Z$. The remainder vanishes at $z$ and has degree less than $d$, so it is zero by rational minimality. This proves the kernel equality over $\mathbb Z$. The polynomial substitutions $T\mapsto U+1$ and $U\mapsto T-1$ are inverse and carry the two principal ideals to one another. Their evaluations agree under $z=s+1$. This gives the second presentation with its specified generator. The same substitution over $\mathbb Q$ shows that $\Psi_n$ is the rational minimal polynomial of $s$. For $n=1$ the relations are $T-1$ and $U$, and both bases consist of $1$. For $n=2$ the relations are $T+1$ and $U+2$, again with basis $(1)$. $\square$

**Theorem 19.3.17 (translation and the trace form). [Expository]** For every such $n,K,z$, both $B$ and $C$ are $\mathbb Z$-bases of $O_K$. With $P$ taking $C$-coordinates to $B$-coordinates and $Q$ taking $B$-coordinates to $C$-coordinates, their entries for $0\le i\le j<d$ are
$P_{ij}=(-1)^{j-i}\binom ji$ and $Q_{ij}=\binom ji$.
Entries with $i>j$ are zero, $PQ=QP=I$, and $\det P=\det Q=1$. For each $x\in O_K$,
$M_C(x)=Q M_B(x) P$ and $M_B(x)=P M_C(x) Q$ over $\mathbb Z$. These formulas also hold over $\mathbb Q$ for each $x\in K$. The trace is invariant and $G_C=P^{\mathsf T}G_B P$. In particular both discriminants equal the signed field discriminant.

*Proof.* Integer generation and monic reduction span $O_K$ by $B$, and rational minimality gives independence. Expand $s^j=(z-1)^j$ and $z^j=(s+1)^j$. In both expansions every exponent is at most $j<d$, so each coefficient already belongs to its proposed coordinate column. Substituting the second expansion in the first and conversely gives identity matrices, since $T\mapsto T+1$ and $T\mapsto T-1$ are inverse on polynomials of degree less than $d$. Both matrices are upper unitriangular. Thus $C$ spans the same integer lattice and is independent, and both determinants are $1$ by triangularity.

For $x,y\in O_K$, the equality $[xy]_B=M_B(x)P[y]_C=P M_C(x)[y]_C$ holds for every coordinate vector. This gives the similarity formulas. Rational extension of the bases gives the same formulas on $K$. Taking matrix traces proves trace invariance by $\operatorname{tr}(AB)=\operatorname{tr}(BA)$. For the Gram matrices, bilinearity gives
$(G_C)_{ij}=\sum_{a,b}P_{ai}\operatorname{Tr}_{K/\mathbb Q}(z^{a+b})P_{bj}$.
Taking determinants gives $\det G_C=(\det P)^2\det G_B=\det G_B$. The equality identifies the trace form of the same ring on two integral bases. The scalar field and trace pairing stay fixed throughout the argument. For the separate compositum identity, linear disjointness lets one extend scalars in a multiplication matrix. $\square$ [Pinned relative trace theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/FieldTheory/LinearDisjoint.lean#L741-L749)

**Calculation at $n=12$.** The primitive twelfth roots are exactly the roots of $T^6+1$ left after removing the primitive fourth roots. Dividing by $T^2+1$ gives $\Phi_{12}(T)=T^4-T^2+1$. Expansion gives $\Psi_{12}(U)=U^4+4U^3+5U^2+2U+1$. The bases are $B=(1,z,z^2,z^3)$ and $C=(1,s,s^2,s^3)$. Expanding their powers by degrees $0,1,2,3$ gives
$P=\begin{pmatrix}1&-1&1&-1\\0&1&-2&3\\0&0&1&-3\\0&0&0&1\end{pmatrix}$
and
$Q=\begin{pmatrix}1&1&1&1\\0&1&2&3\\0&0&1&3\\0&0&0&1\end{pmatrix}$.
For multiplication by $s$ in $B$, the first three columns are the coordinates of $z-1,z^2-z,z^3-z^2$. The last comes from $z^4-z^3=-1+z^2-z^3$. In $C$ the first three columns shift once and the last is the remainder from $\Psi_{12}$. Thus
$M_B(s)=\begin{pmatrix}-1&0&0&-1\\1&-1&0&0\\0&1&-1&1\\0&0&1&-1\end{pmatrix}$
and
$M_C(s)=\begin{pmatrix}0&0&0&-1\\1&0&0&-2\\0&1&0&-5\\0&0&1&-4\end{pmatrix}$.
Both have trace $-4$.

For the trace form, the conjugates of $z$ are $z^a$ for $a=1,5,7,11$. Pairing $a$ with $a+6$ modulo $12$ kills the odd moments. For $k=2$ the sum is $2(z^2+z^{-2})=2$. For $k=4$ it is $2(z^4+z^{-4})=-2$, and for $k=6$ all terms are $-1$. These give the moments $(4,0,2,0,-2,0,-4)$ for $B$. For $C$ the binomial expansion gives $(4,-4,6,-10,14,-14,0)$. In each case the entry $(i,j)$ of the Gram matrix is the moment of index $i+j$. In $B$ the even and odd exponent blocks are $\begin{pmatrix}4&2\\2&-2\end{pmatrix}$ and $\begin{pmatrix}2&-2\\-2&-4\end{pmatrix}$. Simultaneous permutation of rows and columns leaves the determinant unchanged. Both blocks have determinant $-12$, so both bases have discriminant $144$.

**Calculation at $n=15$.** Removing roots of orders $1,3,5$ from $T^{15}-1$ gives
$\Phi_{15}(T)=(T^{15}-1)(T-1)/((T^5-1)(T^3-1))=T^8-T^7+T^5-T^4+T^3-T+1$.
The quotient identity can also be checked by multiplying by the denominator. Substituting $T=U+1$ and collecting coefficients gives
$\Psi_{15}(U)=U^8+7U^7+21U^6+36U^5+39U^4+28U^3+14U^2+4U+1$.
The bases are $B=(1,z,z^2,z^3,z^4,z^5,z^6,z^7)$ and $C=(1,s,s^2,s^3,s^4,s^5,s^6,s^7)$. Pascal's rule gives rows of $Q$ in the table. For the same row of $P$, multiply the displayed entry in column $j$ by $(-1)^{j-i}$. Both matrices therefore include the diagonal $1$ and all entries below it.

| Row $i$ | Entries of $Q$ in columns $0$ through $7$ | Entries of $P$ in columns $0$ through $7$ |
|---|---|---|
| 0 | $1,1,1,1,1,1,1,1$ | $1,-1,1,-1,1,-1,1,-1$ |
| 1 | $0,1,2,3,4,5,6,7$ | $0,1,-2,3,-4,5,-6,7$ |
| 2 | $0,0,1,3,6,10,15,21$ | $0,0,1,-3,6,-10,15,-21$ |
| 3 | $0,0,0,1,4,10,20,35$ | $0,0,0,1,-4,10,-20,35$ |
| 4 | $0,0,0,0,1,5,15,35$ | $0,0,0,0,1,-5,15,-35$ |
| 5 | $0,0,0,0,0,1,6,21$ | $0,0,0,0,0,1,-6,21$ |
| 6 | $0,0,0,0,0,0,1,7$ | $0,0,0,0,0,0,1,-7$ |
| 7 | $0,0,0,0,0,0,0,1$ | $0,0,0,0,0,0,0,1$ |

Write $e_j$ for coordinate column $j$ of the identity, starting at $0$. The columns of $M_C(s)$ are $e_1,e_2,\ldots,e_7$ and $(-1,-4,-14,-28,-39,-36,-21,-7)^{\mathsf T}$. Those of $M_B(s)$ are $e_{j+1}-e_j$ for $0\le j\le6$, followed by $(-1,1,0,-1,1,-1,0,0)^{\mathsf T}$ from $z^8-z^7$. Thus the two traces are $-7$.

For the Gram matrices, sum $z^{ak}$ over the residues $a$ coprime to $15$. Sum first over all residues, subtract the multiples of $3$ and of $5$, and add back $0$. Evaluating each geometric sum gives
$\operatorname{Tr}(z^k)=15\,\mathbf 1_{15\mid k}-5\,\mathbf 1_{5\mid k}-3\,\mathbf 1_{3\mid k}+1$.
For $0\le k\le14$ the result is
$(8,1,1,-2,1,-4,-2,1,1,-2,-4,1,-2,1,1)$.
In the shifted basis use $\sum_{r=0}^k(-1)^{k-r}\binom kr\operatorname{Tr}(z^r)$ to obtain
$(8,-7,7,-10,19,-42,94,-196,371,-640,1022,-1536,2182,-2828,2828)$.
These again specify every Gram entry. The discriminant formula for a cyclotomic field yields $15^8/(3^4 5^2)=1\,265\,625$, with positive sign from four pairs of complex embeddings. The congruence of the two Gram matrices gives this discriminant in both bases.

**Why integral generation matters.** In the cyclotomic field $\mathbb Q(i)$ take the integral generator $\alpha=2i$ of the field over $\mathbb Q$. Its rational power basis is $(1,2i)$ and its polynomial is $T^2+4$. The resulting integer order is $\mathbb Z[\alpha]=\mathbb Z+2i\mathbb Z$. Indeed $\alpha^2=-4$ reduces every higher power, and $1,i$ are rationally independent. Since $O_K=\mathbb Z[i]$ by the inherited result at $n=4$, the order has index $2$. The integer $i$ is missing. Its trace Gram in $(1,\alpha)$ is $\operatorname{diag}(2,-8)$ with determinant $-16$, whereas $(1,i)$ gives $\operatorname{diag}(2,-2)$ and $-4$. Translation to $\alpha-1$ keeps the index at $2$ because $\mathbb Z[\alpha-1]=\mathbb Z[\alpha]$. This example retains integrality, a monic minimal polynomial and a rational power basis while dropping generation of the full integer ring.

**Source proofs.** [Lean, read] In the fixed Mathlib, `CyclotomicRing n ℤ ℚ` is the subalgebra generated by **all** $n$-th roots of unity in the chosen splitting field `CyclotomicField n ℚ`. In `IsCyclotomicExtension.Rat.cyclotomicRing_isIntegralClosure`, the fraction-ring algebra map provides injectivity. An integral element belongs to the singleton adjoin by the integral-closure theorem for the singleton adjoin. The primitive root lies in the all-roots set, so adjoin monotonicity puts that element in `CyclotomicRing`. In the other direction each root satisfies the monic $T^n-1$. Adjoin integrality and the algebra map to the splitting field give integrality of every element. The quotient above presents this identified ring by evaluation. [Integral-closure proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/Cyclotomic/Basic.lean#L819-L828) · [Ring construction](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Cyclotomic/Basic.lean#L727-L835)

In `IsPrimitiveRoot.subOneIntegralPowerBasis`, the integral lift of $z-1$ is the proposed generator. Its singleton adjoin contains the old generator because $z=(z-1)+1$. The lemma `PowerBasis.adjoin_eq_top_of_gen_mem_adjoin` therefore gives the top adjoin, and `PowerBasis.ofAdjoinEqTop'` transports the integral adjoin basis across that equality. This constructor uses a monic minimal-polynomial quotient. The next declaration identifies its generator with the integral lift of $z-1$. The binomial matrices and the conjugacy formulas make the resulting coordinate change explicit in the textbook. [Translated basis](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/Cyclotomic/Basic.lean#L869-L886) · [Integral adjoin basis](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/FieldTheory/Minpoly/IsIntegrallyClosed.lean#L205-L262)

**Return to the host.** [Lean, read] In A2, `RootEqOfSubMem.lean:74–85` compares integer-ring maps agreeing at `zO N`. It calls the inherited `Rat.adjoin_singleton_eq_top` and applies adjoin induction. In the presentation above the same test is equality on $[T]$ and hence on every polynomial class. For a rational prime $l$ and a prime $Q$ above $(l)$, write $\rho\colon O_{\mathrm{Cond.Cyc}(N)}\to O_{\mathrm{Cond.Cyc}(N)}/Q$ for reduction. The reverse inertia implication compares $\rho\circ\tau_N(u)$ with $\rho$ at `:160–168` and uses $u\equiv1$ modulo the prime-to-$l$ part of $N$. For Frobenius at `:179–185` the comparison is with $\operatorname{Frob}_l\circ\rho$ and the congruence is $u\equiv l$ modulo the same part of $N$. In the host discriminant argument `RdDiff.lean:134–152` uses the inherited integer generation to enlarge scalars to the subfield's integer ring, and `DiscriminantRealSubfield.lean:128–144` uses it for the pure two-power field. These calls account for the relation to the original host arguments. The two newly read Mathlib declarations provide a textbook side branch. The direct host proofs use the singleton-generation theorem described above. The local reading leaves the complete Main dependency check and the existing full same-host `FieldChi` and `HostDer` production boundary [Open]. [Source record](../sources/SOURCES.md#chapter-19-19317-cyclotomic-integer-quotients-and-translated-integral-bases)

[§19.3.18](#19318-cyclotomic-irreducibility-and-the-primitive-roots-minimal-polynomial) gives the proof of the inherited minimal-polynomial identity.

**Attribution.** [Paper] Milne's *Algebraic Number Theory*, Theorem 6.4(a–b), covers the positive-order rational cyclotomic field, its degree and its primitive-root integral basis. Lemma 2.23 gives the determinant-square rule over a finite free algebra and Remark 6.6(c) gives the cyclotomic discriminant formula for the nontrivial orders used above. The translated presentation and binomial computations are textbook deductions from these inputs and the cited Mathlib bodies. [Milne, pp. 33, 99–101](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

### 19.3.18 Cyclotomic irreducibility and the primitive root's minimal polynomial

**Motivation.** In §19.3.17 the map to the ring of integers sends $X$ to the chosen primitive root $z$. Knowing that $\Phi_n(z)=0$ gives a relation. Identifying the kernel requires knowing that this relation has least degree. The same issue occurs when the host construction computes the degree of the field generated by a primitive root. Why must a single irreducible factor containing $z$ also contain all the powers $z^a$ with $a$ coprime to $n$? [Integer presentation](#19317-cyclotomic-integer-quotients-and-translated-integral-bases)

**First example.** For a primitive twelfth root $z$, the powers with exponents $1,5,7,11$ have order twelve. Raising to the fifth or seventh power stays among these four powers. To prove that these steps preserve a rational polynomial relation, we reduce the polynomial coefficients modulo $5$ or $7$. The root whose relation we are tracking stays in characteristic zero.

**Definition.** For each $n\ge1$, define $\Phi_n$ over $\mathbb C$ as the product of $X-w$ over roots $w$ of exact multiplicative order $n$. In any field containing a primitive $n$th root $z$, the $n$ distinct powers of $z$ exhaust the roots of $X^n-1$. The order of $z^a$ is $n/\gcd(a,n)$, since $(z^a)^j=1$ exactly when $n$ divides $aj$. Thus the primitive roots are indexed by the $\varphi(n)$ unit classes modulo $n$. For $n=1$ use $1$ as a positive exponent for the sole class.

**Lemma 1 (the integral polynomial and its coefficient maps).** The defining product is monic of degree $\varphi(n)$ and belongs to $\mathbb Z[X]$. In any characteristic-zero field $K$ containing a primitive $n$th root, its coefficient image is the product over the primitive roots in $K$.

*Proof.* Partition the roots by order to get $X^n-1=\prod_{d\mid n}\Phi_d(X)$ over $\mathbb C$. Induct on $n$. The product over proper divisors is monic and by induction has integer coefficients. Divide $X^n-1$ by that product using monic division over $\mathbb Z$. Over $\mathbb C$ the defining product is the quotient and the remainder is zero. Uniqueness proves the integral assertion, including the empty product at $n=1$. For each $d\mid n$, the element $z^{n/d}$ of $K$ has order $d$. Partition the roots by order in $K$ and apply the same induction and uniqueness to identify the factors with the images of $\Phi_d$. The map $\mathbb Z[X]\to K[X]$ factors through $\mathbb Q[X]$ by the prime-field embedding. These two maps preserve degree, and each relation is evaluated after mapping its coefficients. More generally, the integer polynomial maps to any characteristic-zero commutative ring by its canonical integer map. This map preserves degree. The rational coefficient map requires a $\mathbb Q$-algebra structure, which the field $K$ has canonically. $\square$ [Pinned construction and coefficient maps](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean#L148-L267)

**Lemma 2 (Gauss's lemma).** A primitive integer polynomial has coefficient gcd $1$. Products of primitive polynomials are primitive. A primitive polynomial of positive degree is irreducible over $\mathbb Z$ exactly when its rational image is irreducible. A monic rational factor of a monic integer polynomial belongs to $\mathbb Z[X]$. Divisibility of an integer polynomial by a primitive integer polynomial descends from $\mathbb Q[X]$.

*Proof.* Modulo any prime, two primitive polynomials reduce to nonzero polynomials, whose product is nonzero in the polynomial ring over the prime field. Hence the product is primitive. Clearing denominators and dividing by the coefficient gcd writes any nonzero rational polynomial as a rational scalar times a primitive integer polynomial. If such a scalar multiple is integral, the denominator in lowest terms divides the coefficient gcd and hence is $1$. If the multiple is also primitive, the scalar is $1$ or $-1$.

A rational factorization of a primitive integer polynomial therefore gives a product of primitive integer factors with overall scalar $1$ or $-1$. A nonunit integer constant cannot divide a primitive polynomial, so irreducibility agrees in the two rings. When the product and both rational factors are monic, choose primitive factors with positive leading coefficient. Their product is the original polynomial and the two positive integer leading coefficients multiply to $1$. Thus both primitive factors are monic and equal the original rational factors. For divisibility, write a nonzero integer polynomial as $F(cG)$ with $F,G$ primitive and $c$ rational. The integrality of $c(FG)$ gives $c\in\mathbb Z$. The zero dividend is immediate. $\square$ [Milne, Propositions 1.13–1.14](https://www.jmilne.org/math/CourseNotes/FT.pdf) · [Pinned Gauss lemmas](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/GaussLemma.lean#L299-L326)

**Lemma 3 (transport by one prime).** Fix $n\ge1$, a characteristic-zero field $K$ and a primitive $n$th root $z\in K$. For every prime $p\nmid n$, the monic minimal polynomials of $z$ and $z^p$ over $\mathbb Q$ coincide.

*Proof.* The kernel of rational polynomial evaluation at $z$ is prime because the target is a field, and contains $X^n-1$. Its monic generator $P$ is an irreducible monic factor of $X^n-1$. Lemma 2 puts $P$ in $\mathbb Z[X]$ and gives integer irreducibility. It is also the monic least-degree integer relation because every integer relation lies in the rational kernel. The same holds for the polynomial $Q$ of $z^p$, whose order is still $n$. Since $Q(X^p)$ vanishes at $z$, we have $P\mid Q(X^p)$ over $\mathbb Q$ and hence over $\mathbb Z$ by Lemma 2.

Write bars for coefficient reduction modulo $p$. Frobenius gives $\overline{Q(X^p)}=\bar Q(X)^p$. Both reductions retain positive degree by monicity. The derivative $nX^{n-1}$ of $X^n-1$ is coprime to $X^n-1$ in $\mathbb F_p[X]$, so this polynomial and its divisor $\bar P$ are squarefree. Unique factorization now gives $\bar P\mid\bar Q$ from $\bar P\mid\bar Q^p$. If $P$ and $Q$ were distinct, their irreducible monic rational images would be coprime. Since each divides $X^n-1$, their product would divide it over $\mathbb Q$ and then over $\mathbb Z$ by Lemma 2. Reduction would give $\bar P^2\mid X^n-1$ over $\mathbb F_p$, contradicting squarefreeness and the positive degree of $\bar P$. Thus $P=Q$. $\square$ [Pinned prime transport](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/RootsOfUnity/Minpoly.lean#L40-L157)

**Theorem (all positive orders). [Expository]** For every $n\ge1$, $\Phi_n$ is irreducible in $\mathbb Z[X]$ and its image is irreducible in $\mathbb Q[X]$. For every characteristic-zero field $K$ and every $z\in K$ of exact order $n$, the monic minimal polynomials of $z$ over $\mathbb Z$ and $\mathbb Q$ are the corresponding $\Phi_n$. In particular $[\mathbb Q(z):\mathbb Q]=\varphi(n)$.

*Proof.* Every positive $a$ coprime to $n$ is a product of primes avoiding $n$, allowing the empty product. Applying Lemma 3 at each step shows that the polynomial $P$ of $z$ vanishes at every primitive power. In $K$ it has at least $\varphi(n)$ distinct roots and its degree is unchanged. Since $\Phi_n(z)=0$, $P\mid\Phi_n$ over $\mathbb Q$ and over $\mathbb Z$. The degree bound and monicity give equality. For each $n$ the complex root $\exp(2\pi i/n)$ supplies a witness, so the irreducibility of $P$ applies to $\Phi_n$ for every positive order. The degree of the simple field extension is the degree of the minimal polynomial. $\square$

**Order boundaries.** At $n=1$ the root is $1$ and the relation is $X-1$. At $n=2$ it is $-1$ and the relation is $X+1$. Both are linear. If $n>2$ is a prime power, the transport primes avoid the sole prime divisor of $n$. If $n$ has at least two distinct prime divisors, they avoid all those divisors. Every positive unit representative factors into allowed primes in both cases. A step by a prime $p\mid n$ would send the root to one of order $n/p$ and make $X^n-1$ reduce to $(X^{n/p}-1)^p$. The order and squarefreeness arguments both use $p\nmid n$.

**Worked order $12$.** Divide $X^{12}-1$ by $X^6-1$ to remove all orders dividing $6$. The only other proper order is $4$, with $\Phi_4=(X^4-1)/(X^2-1)=X^2+1$. Multiplication gives
$$
X^6+1=(X^2+1)(X^4-X^2+1),\qquad \Phi_{12}=X^4-X^2+1.
$$
For a primitive power $w$, $w^6=-1$ and $w^2+1\ne0$ because $w$ has order $12$. The displayed identity gives $\Phi_{12}(w)=0$. Start with $z=\exp(2\pi i/12)$ and apply the prime steps
$$
1\xrightarrow{5}5,\qquad 1\xrightarrow{7}7,\qquad 5\xrightarrow{7}11\quad(\bmod 12).
$$
The last step uses $35\equiv11\pmod{12}$. In both prime fields the derivative test is $3X(X^{12}-1)'-(X^{12}-1)=1$, since $3\cdot12\equiv1$ modulo $5$ and $7$. Lemma 3 gives all four distinct powers as roots of the same minimal polynomial. That monic polynomial divides the displayed quartic and has degree at least four, so it is the quartic over $\mathbb Q$ and over $\mathbb Z$.

**Worked order $15$.** Dividing $X^{15}-1$ by $X^5-1$ removes orders $1$ and $5$. The remaining proper order $3$ contributes $X^2+X+1$. Direct multiplication gives
$$
(X^2+X+1)(X^8-X^7+X^5-X^4+X^3-X+1)=X^{10}+X^5+1.
$$
The second factor is $\Phi_{15}$. For every primitive power $w$, $w^5$ has order $3$, so $1+w^5+w^{10}=0$. Since $w$ itself has order $15$, $w^2+w+1$ is nonzero and we can cancel it. Start with $z=\exp(2\pi i/15)$ and use
$$
1\xrightarrow{2}2\xrightarrow{2}4\xrightarrow{2}8,\qquad
1\xrightarrow{7}7\xrightarrow{2}14\xrightarrow{2}13\xrightarrow{2}11
\quad(\bmod 15).
$$
The last two multiplications on the second path give $28\equiv13$ and $26\equiv11$. The eight exponents are precisely the units modulo $15$. Here $X(X^{15}-1)'-(X^{15}-1)=1$ in both prime fields because $15\equiv1$ modulo $2$ and $7$. Lemma 3 supplies eight roots of the same minimal polynomial. This monic polynomial divides the degree-eight factor above and therefore equals it over $\mathbb Q$ and over $\mathbb Z$.

**What changes with the coefficients.** In $\mathbb F_7$, $2^2=4$ and $2^3=1$, so $2$ has order $3$ and minimal polynomial $X-2$ over $\mathbb F_7$. Yet $\Phi_3$ maps to $(X-2)(X-4)$. Even with the order prime to the characteristic, irreducibility and the corresponding finite-field minimal-polynomial identification can fail. The integer relation $X-2$ likewise shows why the integer minimal-polynomial identification needs characteristic zero. The rational coefficient map is undefined here. At a prime dividing the order, for example $p=n=3$, $\Phi_3$ reduces to $(X-1)^2$ and $X^3-1=(X-1)^3$. There is no primitive third root in any characteristic-$3$ field because $(x-1)^3=0$ implies $x=1$. Even in characteristic zero, the minimal polynomial over the target field itself is $X-z$. Over $\mathbb C$, for instance, all four factors of $\Phi_{12}$ are linear.

**The pinned proof. [Lean, read]** In `RingTheory/RootsOfUnity/Minpoly.lean`, `minpoly_dvd_expand` applies integer minimal-polynomial divisibility to $Q(X^p)$. The next two declarations use Frobenius and remove the power by squarefreeness. In `minpoly_eq_pow` both ordinary minimal polynomials are already monic and irreducible. Gauss's lemma brings product divisibility back from $\mathbb Q[X]$, and a square of a nonunit contradicts squarefreeness. The coprime-exponent lemma iterates by prime factorization, and `totient_le_degree_minpoly` counts distinct roots. In `RingTheory/Polynomial/Cyclotomic/Roots.lean`, `cyclotomic_eq_minpoly` combines that lower bound with monic divisibility. `cyclotomic_eq_minpoly_rat` maps the equality to $\mathbb Q$ by fraction-field compatibility. `cyclotomic.irreducible` specializes the completed integer equality to the complex primitive root and invokes ordinary minimal-polynomial irreducibility. `cyclotomic.irreducible_rat` then uses Gauss's lemma. The ordinary minimal-polynomial facts used during transport precede the cyclotomic identification. [Root transport and degree](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/RootsOfUnity/Minpoly.lean#L75-L215) · [Cyclotomic conclusions](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/Cyclotomic/Roots.lean#L153-L193)

**Return to the original root.** Replacing $z$ by $z^a$ for a unit modulo $n$ preserves its order, its minimal polynomial and the generated field. An inverse unit expresses $z$ as a power of $z^a$, and the common minimal relation gives a rational automorphism of that field sending $z$ to $z^a$. Complex conjugation uses the unit $-1\bmod n$ and fixes the sole root at $n=1$. An injective field map preserves the exact order by reflecting each equation $z^j=1$. In §19.3.17 the class $[X]$ still denotes the specified root and the shifted coordinate still denotes that root minus $1$. Integral generation and the accompanying basis and discriminant inputs retain their scopes. [Integer presentation](#19317-cyclotomic-integer-quotients-and-translated-integral-bases) · [Power-basis mechanism](05-the-square-root-barrier-core-gm.md#53110-power-bases-from-the-quotient-ring-remainders-multiplication-matrices-and-transport)

**Actual consumers.** In archive A2, `CharData` forms the fixed field using `galEquivZMod` through `OfChar.lean:43–53`. The rational Mathlib specialization of this equivalence supplies `cyclotomic.irreducible_rat` to `autEquivPow`. `CycBasic.lean:35–40` uses the inverse equivalence at the specified ambient root. For the second constructor, `RealCyclotomicSubfield.lean:107–114` rewrites the simple-adjoin degree by `cyclotomic_eq_minpoly_rat` at its given order $2^{e+2}$. In `RdDiff.lean:29–42` the rational identity supplies the shifted minimal relation of $\eta-1$ at order $m>1$. At `:269–284` the proof explicitly computes the order of a power with exponent $(1-u)$, which may be a nonunit. The degree of the ambient cyclotomic field still uses its original order $N$. The integer-ring map comparison in §19.3.17 calls the separate singleton-generation theorem. The hand proof and examples have zero archive calls. Kernel replay, full declaration reachability from Main and independent review are [Open]. [Source ledger](../sources/SOURCES.md#chapter-19-19318-cyclotomic-irreducibility-and-the-primitive-roots-minimal-polynomial)

**Attribution. [Paper]** Dedekind's 1857 proof gives the general theorem by reduction at primes away from the order. Milne's *Fields and Galois Theory*, Propositions 1.13–1.14 and Theorem 5.10, gives the primitive factor argument in modern form. The pinned Mathlib files credit Riccardo Brasca and Johan Commelin for the root transport file and Brasca for the cyclotomic conclusions. Dedekind credits Kronecker’s 1854 general theorem on the first page of the paper. The book contributes the dependency explanation, the two worked composite orders and the links to the host constructions. [Dedekind, pp. 27–30, collected reprint](https://rcin.org.pl/Content/136330) · [Milne, pp. 12, 65–66](https://www.jmilne.org/math/CourseNotes/FT.pdf)

### 19.3.19 From conjugate roots to power-basis isomorphisms

**Motivation.** A unit exponent turns the primitive root $\zeta$ in a cyclotomic field $L$ into another root $\zeta^u$ of the same minimal polynomial. We want the assignment $\zeta\mapsto\zeta^u$ to act on every element of $L$, respecting multiplication and with an inverse. Chapter 5 supplies power bases and monic remainders. The missing step is to check which polynomial relations the assignment respects. [Quotient power bases](05-the-square-root-barrier-core-gm.md#53110-power-bases-from-the-quotient-ring-remainders-multiplication-matrices-and-transport) · [Primitive-root minimal polynomials](#19318-cyclotomic-irreducibility-and-the-primitive-roots-minimal-polynomial)

**Example.** For $\zeta=\exp(2\pi i/9)$, the relation $\zeta^6+\zeta^3+1=0$ gives the reduction rule for the basis $1,\zeta,\ldots,\zeta^5$ of $\mathbb Q(\zeta)$. To substitute $\zeta^2$ for $\zeta$, we must preserve that rule. Indeed $(\zeta^2)^6+(\zeta^2)^3+1=\zeta^3+\zeta^6+1=0$. The inverse substitution will use $\zeta^5$, since $2\cdot5\equiv1\pmod9$. We construct the two algebra maps before using this congruence.

**Definition (power basis and evaluation).** Let $A$ be a commutative ring and let $S$ and $T$ be associative unital $A$-algebras. Their structure maps have central image, so polynomial evaluation $p\mapsto p(y)$ at $y$ in either algebra is an $A$-algebra homomorphism. A power basis of $S$ with generator $\alpha$ is an $A$-module basis $(\alpha^i)_{0\le i<d}$ for a finite $d$. Write $m_\alpha=\operatorname{minpoly}_A(\alpha)$ for its monic minimal relation. The power-basis identities from Chapter 5 give integrality of $\alpha$, degree $d$ over a nonzero base, and a polynomial representative for every $s\in S$. The zero polynomial represents the sole element if the basis is empty. [Mathlib/RingTheory/PowerBasis.lean:53–64,95–137,166–222](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/PowerBasis.lean#L53-L222)

**Lemma (one substitution).** Given a power basis of $S$ with generator $\alpha$ and $y\in T$, there is a unique $A$-algebra homomorphism $F_y:S\to T$ with $F_y(\alpha)=y$ exactly when $m_\alpha(y)=0$. When it exists, $F_y(p(\alpha))=p(y)$ for every $p\in A[X]$.

*Proof.* On coordinates define $C_y(\sum_{i<d}a_i\alpha^i)=\sum_{i<d}a_i y^i$, with each coefficient acting through the relevant structure map. This is the linear map constructed by `Basis.constr`. Assume $m_\alpha(y)=0$. For any $p$, take the monic remainder $r$ of $p$ by $m_\alpha$. Both evaluations kill $p-r$. If $r=0$, both values vanish. Otherwise $\deg r<d$, and the coefficient expansion gives $C_y(r(\alpha))=r(y)$. Thus $C_y(p(\alpha))=p(y)$. Taking $p=X$ gives the generator action, even when $X$ lies outside the coordinate degree bound. Taking $p$ constant gives preservation of the structure maps and of $1$. For arbitrary $s=p(\alpha)$ and $s'=q(\alpha)$, apply the identity to $pq$ to get $C_y(ss')=p(y)q(y)$. This establishes multiplicativity and constructs $F_y$. An algebra homomorphism with this generator action must carry $p(\alpha)$ to $p(y)$, giving uniqueness and the necessary equation by taking $p=m_\alpha$. For the zero base ring both unital algebras are zero, and all evaluation identities hold. The construction [Lean, read] uses `constr_pow_aeval`, its specializations `constr_pow_gen`, `constr_pow_algebraMap`, `constr_pow_mul`, and the packaged map `lift` with `lift_gen` and `lift_aeval`. $\square$ [Mathlib/RingTheory/PowerBasis.lean:249–303](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/PowerBasis.lean#L249-L303) · [Mathlib/Algebra/Polynomial/RingDivision.lean:79–82](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/RingDivision.lean#L79-L82)

**Theorem (two substitutions).** Suppose $S$ and $T$ have power bases with generators $\alpha$ and $\beta$ over the same $A$. The following conditions are equivalent.

1. There is an $A$-algebra isomorphism $E:S\to T$ carrying $\alpha$ to $\beta$.
2. $m_\beta(\alpha)=0$ and $m_\alpha(\beta)=0$.
3. $m_\alpha=m_\beta$.

The isomorphism is unique and satisfies $E(p(\alpha))=p(\beta)$ and $E^{-1}(p(\beta))=p(\alpha)$ for every $p\in A[X]$.

*Proof.* Use $m_\alpha(\beta)=0$ for the forward lift $F:S\to T$ and $m_\beta(\alpha)=0$ for the backward lift $G:T\to S$. On an arbitrary $p(\beta)$, $F(G(p(\beta)))=F(p(\alpha))=p(\beta)$. On an arbitrary $p(\alpha)$, $G(F(p(\alpha)))=G(p(\beta))=p(\alpha)$. All elements have these representatives. In the pinned `PowerBasis.equivOfRoot pb pb' h₁ h₂` [Lean, read], the arguments are ordered with $h_1$ at $\alpha$ and $h_2$ at $\beta$. The constructor `AlgEquiv.ofAlgHom` receives $F$, $G$, then $F\circ G=\operatorname{id}_T$ and $G\circ F=\operatorname{id}_S$, in that order. Its forward and inverse functions are the two supplied lifts. The `equivOfRoot_aeval` and `equivOfRoot_gen` proofs are the forward lift's action facts. In `equivOfRoot_symm` the inverse is definitionally the construction with the bases and proofs swapped.

The equality $m_\alpha=m_\beta$ rewrites each generator's own vanishing into the required relation from the other algebra. This is the construction of `PowerBasis.equivOfMinpoly`. Its `equivOfMinpoly_aeval` and `equivOfMinpoly_gen` delegate to the corresponding root lemmas. The lemma `equivOfMinpoly_symm` identifies the inverse with the construction using the reversed equality. Uniqueness follows from polynomial evaluation, and applying an isomorphism and its inverse to the two relations gives condition 2.

Finally, over a nonzero $A$ the evaluation kernel at $\alpha$ is exactly $(m_\alpha)$. Divide a vanishing polynomial by $m_\alpha$. Its remainder vanishes at $\alpha$, so linear independence of the powers makes every coefficient zero. The same applies at $\beta$. The two root equations imply mutual containment of the two evaluation kernels. Their monic generators agree by uniqueness of monic division, giving condition 3. For the zero base their polynomials agree because $A[X]$ is zero. $\square$ [Mathlib/RingTheory/PowerBasis.lean:347–404](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/PowerBasis.lean#L347-L404) · [Mathlib/Algebra/Algebra/Equiv.lean:473–483,493–495](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Algebra/Equiv.lean#L473-L495)

**Which relation matters?** A common annihilator $g$ belongs to both kernels and can be a proper multiple of both minimal polynomials. It gives maps out of $A[X]/(g)$. The maps between the two algebras require the full relations in the respective directions. For fields, the familiar case is two roots of one monic irreducible polynomial, each generating its respective field. The simple fields have the requisite power bases by Chapter 5, and irreducibility ensures their minimal polynomials equal the given polynomial. The construction with supplied bases also works without separability and without field hypotheses on the algebras. [Milne, *Fields and Galois Theory*, Proposition 2.1(b), pp. 27–28](https://www.jmilne.org/math/CourseNotes/FT.pdf)

**Return to the cyclotomic field. [Lean, read]** In `IsCyclotomicExtension.autEquivPow`, $K$ is a field, $L$ is a commutative $K$-algebra and an integral domain, $n>0$, and $L/K$ has the singleton cyclotomic-extension structure at $n$. The declaration takes irreducibility of $\Phi_n$ over $K$ and obtains the nonvanishing of the image of $n$ from that structure. It selects $\zeta$ by `zeta_spec`, and `pow_of_coprime` gives exact order $n$ for $\zeta^u$ using the natural representative of the unit class. `IsPrimitiveRoot.powerBasis` supplies the two bases of the **same** $L$. Each minimal polynomial is $\Phi_n$ by the irreducibility input. The declaration `equivOfMinpoly` produces the inverse image of $u$ under the exponent equivalence, and `equivOfMinpoly_gen` gives its action on $\zeta$. The algebra inverse sends $p(\zeta^u)$ to $p(\zeta)$, because the reverse lift takes $\zeta^u$ back to $\zeta$. The outer inverse checks use determination by $\zeta$ on automorphisms and equality of exponents modulo $n$ from equality of powers of a root of exact order $n$. Inside `equivOfRoot` the two checks are identities on the algebras themselves. Over $\mathbb Q$, `Rat.galEquivZMod` supplies the irreducibility input from §19.3.18. In A2, `CharData.cyc` consumes this at $N=QS\,q\,d$ in the original ambient field, and `tauN` is the inverse exponent equivalence in `Cond.Cyc N`. Its rule holds at `Cond.z N` via `tauN_root`, which applies to every $w$ with $w^N=1$. [Mathlib/NumberTheory/Cyclotomic/PrimitiveRoots.lean:91–95,122–128](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Cyclotomic/PrimitiveRoots.lean#L91-L128) · [Mathlib/NumberTheory/Cyclotomic/Gal.lean:77–110](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Cyclotomic/Gal.lean#L77-L110) · [Source ledger](../sources/SOURCES.md#chapter-19-19319-power-basis-isomorphisms)

**Hand calculation 1 (order nine).** Use the quotient $L=\mathbb Q[X]/(X^6+X^3+1)$ and identify its class $\zeta=[X]$ with the specified complex root by §19.3.18 and the simple-adjoin isomorphism from Chapter 5. The identity $(X^3-1)(X^6+X^3+1)=X^9-1$ gives the displayed $\Phi_9$ via the divisor product. The powers at exponents $6,7,8$ reduce to $-1-\zeta^3$, $-\zeta-\zeta^4$, and $-\zeta^2-\zeta^5$. For $u=2,5,4$ the residues $(3u,6u)$ modulo $9$ are either $(3,6)$ or $(6,3)$, so the three images satisfy the same defining relation. Write $\sigma_u$ for the resulting automorphisms.

| Basis vector | $\sigma_2$ | $\sigma_5$ | $\sigma_4$ |
|---|---|---|---|
| $1$ | $1$ | $1$ | $1$ |
| $\zeta$ | $\zeta^2$ | $\zeta^5$ | $\zeta^4$ |
| $\zeta^2$ | $\zeta^4$ | $\zeta$ | $-\zeta^2-\zeta^5$ |
| $\zeta^3$ | $-1-\zeta^3$ | $-1-\zeta^3$ | $\zeta^3$ |
| $\zeta^4$ | $-\zeta^2-\zeta^5$ | $\zeta^2$ | $-\zeta-\zeta^4$ |
| $\zeta^5$ | $\zeta$ | $-\zeta-\zeta^4$ | $\zeta^2$ |

For example $\sigma_2(\zeta\zeta^2)=\sigma_2(\zeta^3)=-1-\zeta^3=\zeta^2\zeta^4$. Both $\sigma_2\circ\sigma_5$ and $\sigma_5\circ\sigma_2$ send $\zeta$ to $\zeta^{10}=\zeta$. Also $\sigma_2\circ\sigma_2$ sends $\zeta$ to $\zeta^4$, giving $\sigma_4$, a nonidentity map because the two independent basis vectors $\zeta$ and $\zeta^4$ differ. In general $\sigma_u\circ\sigma_v$ sends $\zeta$ to $(\zeta^u)^v=\zeta^{uv}$ and thus equals $\sigma_{uv}$.

**Hand calculation 2 (a common relation and equal dimensions).** Set $S=\mathbb Q[X]/(X^2-2)$ and $T=\mathbb Q[X]/(X^2+1)$, with generators $\alpha$ and $\beta$. Each defining polynomial is irreducible over $\mathbb Q$. A rational square cannot equal $-1$, and $a^2=2b^2$ for coprime integers $a,b$ with $b\ne0$ forces both even. Thus these are fields, each with the Chapter 5 basis $(1,[X])$, and the displayed monic quadratics are the minimal polynomials. The polynomial $g=(X^2-2)(X^2+1)=X^4-X^2-2$ evaluates to zero at both generators because their squares are $2$ and $-1$. The cross-evaluations give $m_\alpha(\beta)=-3$ and $m_\beta(\alpha)=3$, so neither proposed substitution exists. The fields themselves are nonisomorphic over $\mathbb Q$. An isomorphism out of $T$ would give a square root of $-1$ in $S$. But $S$ embeds in $\mathbb R$ by evaluation at $\sqrt2$, whose minimal relation is $X^2-2$. Equal basis sizes therefore give no algebra isomorphism here.

**Nonunit exponent on the original field.** In the same order-nine field, take $\eta=\zeta^3$. Then $\eta^3=1$ and $\eta\ne1$, so its order is exactly $3$. In fact $\Phi_3(\eta)=0$, $\Phi_9(\eta)=3$, and $\Phi_3(\zeta)=1+\zeta+\zeta^2\ne0$ by the original basis. The simple field $\mathbb Q(\eta)$ has degree two by §19.3.18 and sits properly in the original degree-six $L$. The proposed substitution $\zeta\mapsto\eta$ fails already as an endomorphism of $L$, because it would send the zero $\Phi_9(\zeta)$ to $3$. Both elements still satisfy $X^9-1$. More generally the order of $\zeta^u$ is $n/\gcd(n,u)$, since $n\mid uk$ exactly when $n/\gcd(n,u)\mid k$. A nonunit exponent for $n>1$ lowers the order. An algebra automorphism preserves it by invertibility.

**Reading boundary.** The local reading covers the two lifts, their inverse proofs and their action lemmas in Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474` pinned by A2, archive SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. `PowerBasis.map` from Chapter 5 starts with a supplied isomorphism, and `equivOfRoot_map` recovers that isomorphism. Here the two root equations supply it. The earlier cyclotomic and quotient results are used at their existing reading grades. The examples are textbook calculations checked by exact arithmetic. Kernel replay and full dependency reachability are [Open]. [Declaration and attribution ledger](../sources/SOURCES.md#chapter-19-19319-power-basis-isomorphisms)

### 19.3.20 Root discriminant bounds for the general raw host

**Motivation.** The general constructor of [§19.3.9](#1939-the-host-fields-raw-data-derived-properties-and-their-producers) supplies the Artin map on the units of the conductor. Its kernel determines which cyclotomic automorphisms fix the embedded host field. The proportion of a reduction kernel lying outside this one subgroup measures a contribution to the log root discriminant. Counting these proportions gives the three inequalities needed by `HostRaw.der`. The second constructor has the explicit fields of [§19.3.13](#19313-the-discriminant-of-the-second-hosts-real-subfield), where their discriminants are evaluated by a tower and coprime composita.

**Examples.** At $N=15$, the subgroup generated by $4$ leaves half of each of two reduction kernels outside, giving root discriminant $\sqrt{15}$. At $N=120$, the subgroup generated by $49$ leaves respectively $1/2,3/4,3/4$ outside the kernels that contribute at $2,4,8$. The same subgroup leaves half outside at $3$ and $5$. It gives root discriminant $4\sqrt{15}$ and attains the upper bound below. Both computations use the indicated cyclotomic fixed field.

**Definitions.** Let $N\ge1$, $G=(\mathbb Z/N\mathbb Z)^\times$ and $U\le G$. Write $\varphi$ for Euler's totient and $\Lambda$ for von Mangoldt's function, so $\Lambda(p^j)=\log p$ for a prime $p$ and $j\ge1$, with value zero otherwise. For $f\mid N$ put
$\displaystyle KK(N,f)=\{u\in G\mid u\equiv 1\pmod f\},\qquad \rho_U(f)=\frac{|KK(N,f)\setminus U|\varphi(f)}{\varphi(N)},\qquad SS(U)=\sum_{m\mid N}\Lambda(m)\rho_U(N/m).$
Take $L=\mathbb Q(\zeta_N)$ and identify $G$ with its Galois group by $\sigma_u(\zeta_N)=\zeta_N^u$. Write $E=L^U$, $n=[G:U]$, $\Delta_E$ for its signed discriminant and $\operatorname{rd}(E)=|\Delta_E|^{1/n}$. An embedded number field with this same group of fixing automorphisms can be used in place of $L^U$.

**Theorem 19.3.20.** For this single $U$ one has
$\displaystyle \log \operatorname{rd}(E)=SS(U)= \sum_{p^v\parallel N}\log p\sum_{j=1}^v\rho_U(N/p^j), \qquad \log[G:U]\le2SS(U).$
In particular $\operatorname{rd}(E)^2\ge n$, $|\Delta_E|\ge n^{n/2}$, and the exponent at $p$ in $|\Delta_E|$ is $n\sum_{j=1}^v\rho_U(N/p^j)$ for $p^v\parallel N$. The absolute discriminant is supported on primes dividing $N$.

- **Upper bound.** Suppose $2\mid N$, $q,d$ are distinct odd primes dividing $N$, and $\rho_U(N/q),\rho_U(N/d)\le1/2$. Then
$\displaystyle SS(U)\le \log N-\log 2-\frac{\log q}{2}-\frac{\log d}{2}, \qquad \operatorname{rd}(E)\le \frac{N}{2\sqrt{qd}}.$
- **Lower bound.** Suppose $e$ is a nonnegative integer, $2^{e+2}\mid N$, $d$ is an odd prime dividing $N$, every $u\in U$ reduces to $1$ or $-1$ modulo $2^{e+2}$, and $\rho_U(N/d)\ge1/2$. Then
$\displaystyle SS(U)\ge(e+1-2^{-e})\log 2+\frac{\log d}{2}, \qquad \operatorname{rd}(E)\ge2^{e+1-2^{-e}}\sqrt{d}.$
Taking $n$th powers gives the corresponding bounds for $|\Delta_E|$.

**Lemma 1 (kernel counts).** Reduction onto $(\mathbb Z/f\mathbb Z)^\times$ is surjective. Hence
$\displaystyle |KK(N,f)|\varphi(f)=\varphi(N),\qquad \rho_U(f)=\frac{|KK(N,f)\setminus U|}{|KK(N,f)|} =1-\frac{|KK(N,f)\cap U|\varphi(f)}{\varphi(N)}.$
In particular $0\le \rho_U(f)\le1-\varphi(f)/\varphi(N)$. An element outside $U$ in $KK(N,f)$ gives $\rho_U(f)\ge1/2$. If every product of two elements of $KK(N,f)\setminus U$ belongs to $U$, then $\rho_U(f)\le1/2$.

*Proof.* At a prime power dividing $f$, lift a unit residue to the corresponding prime power of $N$. The lift is still prime to that prime. At a prime of $N$ absent from $f$, use the residue $1$. The Chinese remainder theorem gives a unit modulo $N$. The fibres are cosets of the kernel, which contains $1$. The inside and outside filters partition this kernel and the inside filter contains $1$. For an outsider $u_0$, multiplication by $u_0$ injects the inside filter into the outside filter, since $u_0v\in U$ with $v\in U$ would give $u_0\in U$. Under the product condition the same multiplication sends the outside filter into the inside filter. The empty outside filter satisfies the upper bound directly.

There is also a gcd rule. If $a,b\mid N$ and both $KK(N,a)$ and $KK(N,b)$ lie in $U$, so does $KK(N,\gcd(a,b))$. For $u$ in the latter kernel, choose a residue $k\equiv1\bmod a$, $k\equiv u\bmod b$ by the Chinese remainder theorem for compatible residues. The residue is a unit modulo $\operatorname{lcm}(a,b)$ because it is a unit on each prime power in that modulus. Lift it to $v\in G$. Now $v$ lies in $KK(N,a)$, $v^{-1}u$ lies in $KK(N,b)$, and their product is $u$. $\square$

**Lemma 2 (the transformed finite sum).** For each $t\mid N$, $t>1$,
$\displaystyle \sum_{\substack{m\mid N\\ t\mid m}}\Lambda(m)\varphi(N/m) =\varphi(N)\frac{\Lambda(t)}{\varphi(t)}.$
Let $a(u)$ be the additive order of $u-1$ in $\mathbb Z/N\mathbb Z$. Then
$\displaystyle \sum_{u\in G\setminus U}\frac{\Lambda(a(u))}{\varphi(a(u))}=SS(U).$

*Proof.* If $t$ has two different prime factors, every summand vanishes. For $t=p^j$ with $j\ge1$, write $N=p^v M$ with $p\nmid M$. The surviving $m$ are $p^k$ for $j\le k\le v$. They give
$\displaystyle (\log p)\varphi(M)\sum_{k=j}^v\varphi(p^{v-k}) =(\log p)\varphi(M)p^{v-j}.$
Indeed $\varphi(1)+\sum_{i=1}^s\varphi(p^i)=1+\sum_{i=1}^s(p^i-p^{i-1})=p^s$, and $\varphi(p^v)=p^{v-j}\varphi(p^j)$. This proves the first identity. In the second, $a(u)\mid N$, and $a(u)>1$ because $1\in U$. For $m\mid N$, the condition $a(u)\mid m$ is $N\mid m(u-1)$, or $u\equiv1\bmod N/m$. Apply the first identity with $t=a(u)$, divide by $\varphi(N)$ and interchange the two finite sums. For each $m$ the inner indicator counts exactly $|KK(N,N/m)\setminus U|$, giving its stated $\rho_U(N/m)$ weight. Explicitly, the sum becomes
$\displaystyle \frac{1}{\varphi(N)}\sum_{m\mid N}\Lambda(m)\varphi(N/m)\sum_{u\in G\setminus U}\mathbf{1}_{a(u)\mid m}=SS(U).$
 Grouping the terms with $\Lambda(m)\neq0$ gives the prime-power expansion in the theorem. $\square$

**Proof of the discriminant identity.** Set $r=[L:E]$. Use the integral generation of the cyclotomic field from [§19.3.15](#19315-integral-bases-at-general-cyclotomic-conductor) and the different and tower identities of [§19.3.13, Lemma 1](#19313-the-discriminant-of-the-second-hosts-real-subfield). The equality $\mathcal O_L=\mathbb Z[\zeta_N]$ gives $\mathcal O_L=\mathcal O_E[\zeta_N]$. The minimal polynomial over $E$ has roots $\sigma_u\zeta_N$ for $u\in U$ because the root generates $L$ and the extension is Galois. Its derivative at the generator is $\prod_{u\in U\setminus\{1\}}(\zeta_N-\sigma_u\zeta_N)$. It generates the relative different, and the analogous product over $G\setminus\{1\}$ generates the absolute different. Taking absolute norms and applying the tower identity gives
$\displaystyle r\log|\Delta_E|=\sum_{u\in G\setminus U}\log \big|\mathrm N_{L/\mathbb Q}(\zeta_N-\sigma_u\zeta_N)\big|.$
All factors used in the subtraction are nonzero. For $u\notin U$, the difference equals a root of unity times $\eta-1$, where $\eta=\zeta_N^{1-u}$ has order $a(u)>1$. The unit factor has norm of absolute value $1$. The norm of $\eta-1$ in $\mathbb Q(\eta)$ has absolute value $|\Phi_{a(u)}(1)|$. For $t=p^j$ the quotient $(X^{p^j}-1)/(X^{p^{j-1}}-1)$ evaluates to $p$ at $1$. For $t>1$ with two or more prime factors, $\prod_{s\mid t, s>1}\Phi_s(1)=t$ by evaluating $(X^t-1)/(X-1)$. The proper prime-power divisors already supply $t$, and induction shows every remaining proper divisor contributes $1$, so $\Phi_t(1)=1$. Consequently
$\displaystyle \log \big|\mathrm N_{L/\mathbb Q}(\zeta_N-\sigma_u\zeta_N)\big| =\varphi(N)\frac{\Lambda(a(u))}{\varphi(a(u))}.$
Here the norm from $\mathbb Q(\eta)$ is raised to $[L:\mathbb Q(\eta)]=\varphi(N)/\varphi(a(u))$. Divide the preceding sum by $rn=\varphi(N)$ and use Lemma 2. Each $n\rho_U(f)$ is an integer. If $K=KK(N,f)$, then $\rho_U(f)=1-1/[K:K\cap U]$, and $[K:K\cap U]$ divides $n$ because $K/(K\cap U)$ is the image of $K$ in $G/U$. Exponentiating $nSS(U)$ now gives the asserted prime exponents. This is the cyclotomic different calculation of the archive. In the classical conductor–discriminant formulation, the same $\rho_U(N/p^j)$ counts the fraction of quotient characters nontrivial on the image of $KK(N,N/p^j)$. Exactly a fraction $1/|\operatorname{im}(KK(N,N/p^j))|$ descends to the quotient by that image, since a finite abelian group has as many characters as elements. The $j$th term at $p$ thus counts the characters whose conductor has $p$-exponent at least $v-j+1$. Adding the indicators sums their conductor exponents. $\square$ [Milne, Class Field Theory, Theorem 3.27, p. 165](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

**Proof of the index bound.** Choose the smallest divisor $c$ of $N$ with $KK(N,c)\subseteq U$. Such a divisor exists because $KK(N,N)=\{1\}$. The gcd rule shows that $\gcd(c,f)$ also works for every eligible $f$. Minimality and $\gcd(c,f)\le c$ force $c\mid f$. The kernel count gives
$\displaystyle [G:U]|KK(N,c)|\le[G:U]|U|=\varphi(N) =\varphi(c)|KK(N,c)|,$
so $[G:U]\le \varphi(c)\le c$. Put $N=ck$. For $m\mid N$, $c\mid N/m$ is equivalent to $m\mid k$: the former writes $N=mcj$ and the latter writes $N=cmj$. The sum of $\Lambda(m)$ over $m\mid k$ is $\log k$ because each prime $p$ contributes its exponent in $k$ times $\log p$. The same identity for $N$ leaves exactly $\log c$ in the complementary divisor filter. In that filter $KK(N,N/m)$ has an outsider, so each $\Lambda(m)$ is bounded by $2\Lambda(m)\rho_U(N/m)$. This uses $\Lambda(m)\ge 0$, so multiplication preserves the inequality. Extending to all divisors adds only nonnegative terms. Thus $\log[G:U]\le \log c\le2SS(U)$. At $N=1$ the divisor sum is zero and the index is one. $\square$

**Proof of the upper bound.** Remove $q$ and $d$ from the divisor sum. Their terms use at most half their respective $\log p$ weights. For each remaining divisor $m$ the loss from $\Lambda(m)$ is at least $\Lambda(m)\varphi(N/m)/\varphi(N)$ by Lemma 1. All the even divisors are in this remainder, and their loss terms alone sum to exactly $\log 2$. In fact, writing $N=2^v M$ with $M$ odd, their sum is
$\displaystyle \frac{\log 2}{\varphi(N)}\sum_{j=1}^v\varphi(2^{v-j})\varphi(M) =\frac{\log 2}{2^{v-1}\varphi(M)}\,2^{v-1}\varphi(M)=\log 2.$
The sum of all unrestricted weights is $\log N$. Subtract the two half-log losses and this even-divisor loss to obtain the upper bound. Exponentiation uses positivity and gives $N/(2\sqrt{qd})$. $\square$

**Proof of the lower bound.** Write $N=2^v M$, $M$ odd and $v\ge e+2$. For $0\le i\le e+2$, put $f=2^i M$, $F_0=2^{e+2}M$. The inside filter of $KK(N,f)$ has at most $|KK(N,F_0)|$ elements reducing to $+1$ modulo $2^{e+2}$. Such elements are already $1$ modulo $M$, so they are in $KK(N,F_0)$. If there is a member $w$ reducing to $-1$, multiply each member with that sign by $w^{-1}$ to inject that part into $KK(N,F_0)$. For $i\ge2$ there is no such $w$, since $1$ and $-1$ differ modulo $4$. For $i<2$ one must allow both parts, and $\varphi(2^i)=1$ for $i=0,1$. The inside count multiplied by $\varphi(2^i)$ is therefore at most $(\varphi(2^i)+\mathbf{1}_{i<2})|KK(N,F_0)|$. Using $\varphi(N)=|KK(N,F_0)|\,2^{e+1}\varphi(M)$ and $\varphi(f)=\varphi(2^i)\varphi(M)$ gives
$\displaystyle \rho_U(2^iM)\ge1-\frac{\varphi(2^i)+\mathbf{1}_{i<2}}{2^{e+1}}.$
In $SS(U)$ take the $e+2$ distinct positive powers $m=2^{v-i}$ for $0\le i\le e+1$. They divide $N$, each has weight $\log 2$, and $N/m=2^iM$. Together their lower-bound coefficient of $\log 2$ is
$\displaystyle (e+2)-\frac{\sum_{i=0}^{e+1}\varphi(2^i)+\sum_{i=0}^{e+1}\mathbf{1}_{i<2}}{2^{e+1}} =(e+2)-\frac{2^{e+1}+2}{2^{e+1}} =e+1-2^{-e}.$
Add the distinct odd divisor $d$ with weight at least $(\log d)/2$. All omitted summands are nonnegative. Exponentiating gives the claimed root-discriminant bound. $\square$

**First calculation ($N=3\cdot5$).** The units are $1,2,4,7,8,11,13,14$. The element $4$ squares to $1$, so $U=\{1,4\}$ has index $4$. Under the Chinese remainder map it is trivial at $3$ and the sign subgroup at $5$, hence $E=\mathbb Q(\zeta_3,\zeta_5+\zeta_5^{-1})$. In the tables $K_f=KK(N,f)$.

| $m$ | $f=N/m$ | $K_f$ | $K_f\cap U$ | $\rho_U(f)$ | Weighted term |
| --- | --- | --- | --- | --- | --- |
| 1 | 15 | $\{1\}$ | $\{1\}$ | $0$ | $0$ |
| 3 | 5 | $\{1,11\}$ | $\{1\}$ | $1/2$ | $(\log 3)/2$ |
| 5 | 3 | $\{1,4,7,13\}$ | $\{1,4\}$ | $1/2$ | $(\log 5)/2$ |
| 15 | 1 | $G$ | $\{1,4\}$ | $3/4$ | $0$ |

The additive orders $a(u)=15/\gcd(15,u-1)$ on outsiders are $3$ for $11$, $5$ for $7,13$, and $15$ for $2,8,14$. The other expression for $SS$ is therefore $(\log 3)/2+2(\log 5)/4+3\cdot0$. The smallest eligible divisor is $c=15$ and $k=1$. The complementary sum of unweighted terms is $\log 3+\log 5$, exactly $2SS(U)$, while $\log 4<\log 15$. Multiplying $SS$ by $4$ gives $\Delta_E=3^2 5^2$ with positive sign because the field has two complex places. In particular $\operatorname{rd}(E)=\sqrt{15}$ and $\operatorname{rd}(E)^2=15>4$. The odd modulus supplies no even-divisor loss, and indeed the proposed upper bound without $2\mid N$ would be $\sqrt{15}/2$, below the actual value.

**Second calculation ($N=2^3\cdot3\cdot5$).** Here $G$ is the product of the unit groups at $8,3,5$, of orders $4,2,4$. The element $49$ corresponds to $(1,1,-1)$ and has order two. Thus $U=\{1,49\}$, $n=16$, and $E=\mathbb Q(\zeta_8,\zeta_3,\zeta_5+\zeta_5^{-1})$. To enumerate $KK(N,f)$ by hand, in each prime-power coordinate take the units congruent to $1$ modulo the corresponding part of $f$. At $8$, the surviving counts at levels $8,4,2,1$ are $1,2,4,4$. At $3$ they are $1,2$ at levels $3,1$, and at $5$ they are $1,4$ at levels $5,1$. Multiply the three counts. The inside filter always contains $1$ and contains $49$ exactly when $f\mid48$.

| $m$ | $f$ | $\lvert K_f\rvert$ | $|K_f\cap U|$ | $\rho_U(f)$ | Weighted term |
| --- | --- | --- | --- | --- | --- |
| 1 | 120 | 1 | 1 | $0$ | $0$ |
| 2 | 60 | 2 | 1 | $1/2$ | $(\log 2)/2$ |
| 3 | 40 | 2 | 1 | $1/2$ | $(\log 3)/2$ |
| 4 | 30 | 4 | 1 | $3/4$ | $3(\log 2)/4$ |
| 5 | 24 | 4 | 2 | $1/2$ | $(\log 5)/2$ |
| 6 | 20 | 4 | 1 | $3/4$ | $0$ |
| 8 | 15 | 4 | 1 | $3/4$ | $3(\log 2)/4$ |
| 10 | 12 | 8 | 2 | $3/4$ | $0$ |
| 12 | 10 | 8 | 1 | $7/8$ | $0$ |
| 15 | 8 | 8 | 2 | $3/4$ | $0$ |
| 20 | 6 | 16 | 2 | $7/8$ | $0$ |
| 24 | 5 | 8 | 1 | $7/8$ | $0$ |
| 30 | 4 | 16 | 2 | $7/8$ | $0$ |
| 40 | 3 | 16 | 2 | $7/8$ | $0$ |
| 60 | 2 | 32 | 2 | $15/16$ | $0$ |
| 120 | 1 | 32 | 2 | $15/16$ | $0$ |

In the additive-order sum, the prime-power orders are $2$ for $61$, $4$ for $31,91$, $3$ for $41$, and $5$ for $73,97$. The other $24$ outsiders have composite non-prime-power orders: a prime-power order divides $120$ and would have appeared among these four lists or in the order-$8$ list, which is empty because every unit is odd and its additive order at the $8$-coordinate is at most $4$. Thus the sum by orders is $\log 2+2(\log 2)/2+(\log 3)/2+2(\log 5)/4$. Both sums give $2\log 2+(\log 3+\log 5)/2$. Now $c=120$ and $k=1$, and the complementary unrestricted sum is $\log 120$. The index comparison reads $16<120<\operatorname{rd}(E)^2=240$. In the upper bound with $(q,d)=(5,3)$, the losses at $2,4,8$ are $(1/2,1/4,1/4)\log 2$. Both odd terms take half their weight. This gives equality $\operatorname{rd}(E)=120/(2\sqrt{15})=4\sqrt{15}$. For the lower bound take $e=1$, so $v=3$ and $M=15$. For $i=0,1,2$ the proved lower fractions are all $1/2$. The terms at $8,4,2$ therefore supply at least $(3/2)\log 2$, and the term at $d=3$ adds $(\log 3)/2$. The bound $2^{3/2}\sqrt{3}$ is strict here. The exact discriminant is $2^{32}3^8 5^8$, with positive sign because the field has eight complex places.

**Failure of a layer substitution.** The finite hypotheses can hold at the same degree and give different exact values. Take $N=2^3\cdot3\cdot7$, $(q,d,e)=(3,7,1)$ and use the coordinates modulo $8,3,7$. In both subgroups the mod-$7$ coordinate uses the quadratic character with square subgroup $\{1,2,4\}$.

- First take the sign subgroup at $8$, the identity at $3$, and the squares at $7$. This is $U_1=\{1,25,79,121,127,151\}$. For $m=2,4,8$, the total kernel counts are $2,4,4$ and the inside counts are $1,2,2$. For $m=3,7$ the counts are $2,6$ with $1,3$ inside. Thus $SS(U_1)=(3/2)\log 2+(\log 3+\log 7)/2$.
- For $U_2$, take the identity at $8$ and impose equality of the two quadratic signs at $3$ and $7$. The subgroup is $\{1,17,25,41,89,121\}$. The inside counts at $2,4,8$ become $1,1,1$. The odd inside counts remain $1,3$ because each of the two kernels fixes the other odd coordinate. Thus $SS(U_2)=2\log 2+(\log 3+\log 7)/2$.

Both indices are $48/6=8=4\cdot2^e$. Both subgroups satisfy the sign condition at $8$ and have odd fractions $1/2$. The absolute discriminants are $2^{12}3^4 7^4$ and $2^{16}3^4 7^4$. The respective fixed fields are $\mathbb Q(\zeta_8+\zeta_8^{-1},\sqrt{-3},\sqrt{-7})$ and $\mathbb Q(\zeta_8,\sqrt{21})$. For the latter, the two odd signs act on $\sqrt{-3}\sqrt{-7}$ through their product, so their agreement fixes $\sqrt{21}$. The first field has the shape in §19.3.13 and its calculated value agrees with that theorem. Substituting the layer value for the second field, with the layer field identification removed, misses a factor of $2^4$ in the absolute discriminant. Using $U_1$ in the exact log identity for the fixed field of $U_2$ fails for the same reason. These finite-group models use $e=1$, where the finite theorem applies, while the archive's host assembly requires its own raw data and $e\ge2$.

Dropping the reduction-to-sign hypothesis can even break the lower bound. Take $U=KK(120,3)$, so $E=\mathbb Q(\zeta_3)$. The subgroup projects onto all four units modulo $8$ and $\rho_U(120/3)=1/2$. All the contributions except the one at $3$ vanish, giving $\operatorname{rd}(E)=\sqrt{3}<2^{3/2}\sqrt{3}$ for $e=1$. [Expository]

**Return to the raw host.** Take exactly $N=H.\mathrm{condN}=H.\mathrm{QS}\,H.q\,H.d$ and $U=\ker H.\mathrm{art}$. The embedding `H.cycEmb` identifies the host $H.E$ with the fixed field of $U$ by the Galois correspondence. Indeed, `H.art_spec` identifies the action of $\sigma_u$ on its image with the action of the host automorphism labelled by $H.\mathrm{art}(u)$. Injectivity of the embedding makes pointwise fixation equivalent to the identity label. `log_rd_eq` applies the discriminant identity via `log_rd` and `abel`. The nonzero discriminant makes $H.\mathrm{rd}$ positive.

- For `rd_le`, the given $q$ and $d$ are distinct odd primes and $2^{e+2}\mid H.\mathrm{QS}$. At $d$ the only possible nonidentity image of $KK(N,N/d)$ is the given involution `iod`, by `H.art_d`. At $q$, reduction modulo $q$ injects $KK(N,N/q)$ into the cyclic group $(\mathbb Z/q\mathbb Z)^\times$: an element trivial modulo both $q$ and $N/q$ is trivial modulo $N$ by coprimality. The image of a generator under `H.art` has square $1$ by `H.art_q`. Even powers therefore have trivial image and odd powers have the same image. In each kernel the product of two outsiders is inside $U$, giving both upper fractions. Expanding $\log N$ leaves $\log H.\mathrm{QS}-\log 2+(\log H.q+\log H.d)/2$. This proves $H.\mathrm{rd}\le(H.\mathrm{QS}/2)\sqrt{H.q\,H.d}$ from $H$ alone.
- For `rd_ge`, the composite of $H.\mathrm{art}$, the second projection and the frame map $\varphi.\mathrm{hH}$ equals reduction modulo $2^{e+2}$ followed by the quotient map `hcl` with kernel $\langle-1\rangle$. Its value at a member of $U$ is the identity, giving the sign condition. To see an outsider in $KK(N,N/d)$, assume this kernel lies inside $U$. Then the composition with the host sign character $\mathrm{chD}$ is trivial there and on $KK(N,d)$, the latter by the Jacobi-symbol rule `C.art_ch`. Since $\gcd(N/d,d)=1$, the gcd rule makes the composition trivial on $G$. At $-1$ it has value $-1$ by `H.art_neg_one`, a contradiction. This proves $\rho_U(N/d)\ge 1/2$. Together with the upper estimate at $d$ it gives $\rho_U(N/d)=1/2$. The lower theorem gives $2^{e+1-2^{-e}}\sqrt{H.d}\le H.\mathrm{rd}$.
- For `rd_sq_ge`, `C.art_surj` gives $[G:U]=|\varphi.\mathrm{GG}|=4\varphi.\mathrm{ord}$, where $\varphi$ here denotes the frame. The log-index inequality gives $4\varphi.\mathrm{ord}\le H.\mathrm{rd}^2$ with the same $U$.
- For `discr_primes`, the assembly uses the tower divisibility $\Delta_{H.E}\mid \Delta_L$ and the cyclotomic discriminant formula to confine support to $N$. The odd prime $d$ has a nonidentity inertia element labelled `iod`, via `C.inertia_d`. At $2$, use an outsider in $KK(N,M)$ for $M$ the odd part of $N$. For existence, assume all of $KK(N,M)$ lies in $U$. The same composite of $H.\mathrm{art}$ then kills that kernel and $KK(N,2^{e+2})$. Their moduli are coprime, so it kills all of $G$. Lift $3$ modulo $2^{e+2}$ to a unit of $G$. Its class in the sign quotient is nontrivial because $e\ge2$ and $2^{e+2}$ divides neither $3-1$ nor $3+1$. This contradicts triviality. The outsider gives nontrivial inertia by `C.inertia`. In both cases, absence of the prime from the discriminant implies unramifiedness and therefore inertia of cardinality one. Thus $2$ and $H.d$ divide $\Delta_{H.E}$.
- The adjacent `discr_sq` assignment uses the relative extension $H.E/H.F$. Here `C.cm` gives the quadratic Galois group generated by complex conjugation. At a prime containing the relative different, the interface `kc_not_dvd_different` reduces the contradiction to triviality of inertia. Even powers of conjugation are the identity. The input `kc_unr` excludes the odd power. The different is therefore the unit ideal. Its norm and the tower formula give $|\Delta_{H.E}|=|\Delta_{H.F}|^2$. There are $2\varphi.\mathrm{ord}$ complex places because `C.finrank_E` gives degree $4\varphi.\mathrm{ord}$ and the field is totally complex. The sign is positive, giving $\Delta_{H.E}=\Delta_{H.F}^2$.

The last equality relates the discriminants of a general host and its own real subfield. The exact values in §19.3.13 additionally identify that subfield with the specified layer compositum. The estimates from $SS$ retain only bounds on the relevant fractions, while evaluation of $SS$ for an explicitly given $U$ recovers its own discriminant.

**Declaration and consumer map.** Paths in the table are relative to A2's `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/`. Here [Lean, read] records a local source reading.

| Original declaration | Production proof | Actual consumer |
| --- | --- | --- |
| `KK`, `mem_ker_iff`, `card_KK`, `rho`, `rho_eq`, `rho_nonneg`, `rho_le`, `half_le_rho`, `rho_le_half`, `KK_gcd` | `RdArith.lean:155–198,237–424`. Reduction, cardinality, complementary filters, both injections and the gcd rule. | `RdBound.lean:29–166,172–290` and `DvdDiscrOfInertia.lean:123–206,235–237`. |
| `sum_totient_pow`, `weight_sum`, `order_dvd_iff`, `abel` | `RdArith.lean:9–127,131–153,200–235`. Prime-power support and finite-sum interchange. | `abel` at 217 consumes `weight_sum`; `DvdDiscrOfInertia.lean:82` uses `abel`; `RdBound.lean:137,378` uses the totient sums. |
| `log_rd` and `log_rd_eq` | `RdDiff.lean:9–58,68–73,86–248,251–336`; `DvdDiscrOfInertia.lean:64–88`. Norms of root differences, tower subtraction, degree cancellation and identification of the fixing subgroup. | `DvdDiscrOfInertia.lean:238,252,260` rewrites the logarithm in all three bounds. |
| `SS`, `log_index_le`, `SS_le`, `rho_two`, `le_SS` | `RdBound.lean:11,13–109,111–166,168–290,292–393`. | `Der.rd_ge` at 235, `Der.rd_le` at 246 and `Der.rd_sq_ge` at 257 in `DvdDiscrOfInertia.lean`. |
| `Der.discr_sq`, `Der.discr_primes`, `Der.rd_ge`, `Der.rd_le`, `Der.rd_sq_ge` | `KcDiff.lean:184–212` and `DvdDiscrOfInertia.lean:214–261`. | `HostRaw.der`, `OfRawToHostRaw.lean:35–39`. Only `rd_le` here uses $H$ without the additional `HostCore` argument. |

**Reading boundary.** The local reading leaves `C.unramEF` (`OfRawToHostRaw.lean:28`), `kc_unr`, `kc_not_dvd_different`, `C.inertia`, `C.inertia_d`, `C.art_ch`, `C.art_surj` and the raw Artin compatibility properties as named inputs for this section. The five assignments have local R3 coverage at the listed ranges. The computations are finite checks, with same-source and independent review of this new section and Lean kernel replay pending. [Sources](../sources/SOURCES.md#chapter-19-19320-root-discriminant-bounds-for-the-general-raw-host)

[§19.3.21](#19321-from-trivial-inertia-to-the-unit-relative-different) opens the two inertia interfaces used in the discriminant-square assignment.

### 19.3.21 From trivial inertia to the unit relative different

**Motivation.** The signed discriminant square in [§19.3.20](#19320-root-discriminant-bounds-for-the-general-raw-host) concerns the same CM host $E=H.E$ and its real fixed field $F=H.F$. The discriminant tower formula measures the obstruction to the square by the norm of the relative different. The host input speaks instead about how complex conjugation acts modulo each finite prime. To connect these statements, we need the size of the inertia group and the separability of the residue extension.

**Examples.** For $\mathbb Q(\sqrt3,i)/\mathbb Q(\sqrt3)$ there is one prime above the prime over $2$, with a quadratic residue extension. Above either base prime over $13$ there are two primes exchanged by complex conjugation. Both situations give trivial inertia. In $\mathbb Q(\zeta_5)/\mathbb Q(\sqrt5)$ the unique prime over $5$ has ramification index two and complex conjugation acts trivially on its residue field. The calculations below distinguish these cases using integral generators.

**Definitions.** Let $E/M$ be a finite Galois extension of number fields, $A=\mathcal O_M$, $B=\mathcal O_E$, and $G=\operatorname{Gal}(E/M)$. For a nonzero prime $P$ of $B$ put $\mathfrak p=P\cap A$. Write $\kappa(\mathfrak p)$ and $\kappa(P)$ for the respective residue fields, $e=e(P/\mathfrak p)$ for the exponent of $P$ in $\mathfrak p B$, $f=[\kappa(P):\kappa(\mathfrak p)]$, and $g$ for the number of primes over $\mathfrak p$. The decomposition group $D_P$ stabilizes $P$. The inertia group $I_P$ consists of the $\sigma\in G$ such that $\sigma x-x\in P$ for every $x\in B$. This test implies $\sigma P=P$. Indeed, applying it to $x$ and to $\sigma^{-1}x$ gives $x\in P$ if and only if $\sigma^{-1}x\in P$. Hence $I_P$ is the kernel of the action of $D_P$ on $\kappa(P)$. For an element of $D_P$, failure of the inertia test means its action on the residue field is nontrivial. The different $\mathfrak D_{E/M}$ is the inverse of the trace dual of $B$, as in [§19.3.13, Lemma 1](#19313-the-discriminant-of-the-second-hosts-real-subfield). Divisibility $P\mid\mathfrak D_{E/M}$ means $\mathfrak D_{E/M}\subseteq P$.

**Lemma 1 (the prime-by-prime bridge).** If $P$ is a nonzero prime and $I_P=\{1\}$, then $P\nmid\mathfrak D_{E/M}$. The zero prime also does not divide the different, with no inertia hypothesis.

*Proof.* For $P=(0)$, divisibility by $P$ means the different is zero. It is nonzero because the field extension is separable and the trace pairing is nondegenerate. More explicitly, the trace dual is a full fractional ideal, so its inverse is nonzero. A2 handles this branch first using Mathlib's `differentIdeal_ne_bot` and `zero_dvd_iff`.

Suppose $P\ne(0)$. Choose $0\ne b\in P$. In the monic minimal polynomial of $b$ over $M$ the coefficients lie in $A$ by integrality and integral closedness. The nonzero constant term lies in $bB\cap A$, so $\mathfrak p\ne(0)$. Both primes are maximal. For any nonzero $a\in\mathfrak p$, multiplication by $a$ on the finite free $\mathbb Z$-module $A$ has nonzero determinant, so $A/aA$ is finite and its quotient $A/\mathfrak p$ is finite. The same argument applies to $B/P$. At a maximal ideal the quotient is already the residue field of the localization. In `KcPair.lean:157–162` the explicit instances are maximality and finiteness for $\mathfrak p$. The proof invokes `Ideal.eq_bot_of_comap_eq_bot`, `Ideal.finiteQuotientOfFreeOfNeBot` and the quotient-to-residue-field bijection. An injective Frobenius on a finite field is surjective. Thus $\kappa(\mathfrak p)$ is perfect and $\kappa(P)/\kappa(\mathfrak p)$ is separable.

**Inertia gives the ramification index.** The natural map $D_P\to\operatorname{Gal}(\kappa(P)/\kappa(\mathfrak p))$ is onto. Its kernel gives $|D_P|=|I_P|f$. In the pinned proof, `IsFractionRing.stabilizerQuotientInertiaEquiv` gives this quotient using the action on the residue fields. The residual extension is finite and normal by the invariant-ring hypotheses and separable by perfection of the base residue field, so its Galois group has cardinality $f$. Orbit–stabilizer gives $g|I_P|f=|G|$ by transitivity on primes above $\mathfrak p$. The other equality $gef=|G|$ comes from the finite flat rank formula. In the number field case $B$ is finite torsion-free over the Dedekind domain $A$, hence finite flat. Locally the fibre over $\mathfrak p$ has a factor $B_P/\mathfrak p B_P$ for each $P$, with $e$ successive quotients of dimension $f$ over $\kappa(\mathfrak p)$. This yields the sum formula, and Galois transitivity makes $e$ and $f$ constant over the fibre. Both $g$ and $f$ are positive, so cancellation gives $|I_P|=e$. Mathlib's `Ideal.card_inertia_eq_ramificationIdxIn` requires a finite group acting with the Galois group property, finite flatness of the domain extension and `PerfectField` of the base residue field. It gives the common index `ramificationIdxIn`. The preceding `Ideal.ramificationIdxIn_eq_ramificationIdx` identifies this with the index at $P$.

**Index one gives unramifiedness.** Now $I_P=\{1\}$ implies $e=1$, so $\mathfrak p B_P=PB_P$. The local criterion for `Algebra.IsUnramifiedAt A P` requires this equality and separability of $\kappa(P)/\kappa(\mathfrak p)$. The pinned `Algebra.isUnramifiedAt_iff_of_isDedekindDomain` is a wrapper around `Ideal.ramificationIdx'_eq_one_iff.symm`. That latter alias uses the length of $B_P/\mathfrak p B_P$. Length one makes the extended ideal maximal, and the proof invokes `Algebra.IsAlgebraic.isSeparable_of_perfectField` for the algebraic residue extension. The wrapper supplies perfection from finite quotients of the finite $\mathbb Z$-module $A$ and, at the generic prime in its broader statement, from characteristic zero. This is where the residue separability condition is discharged. The count $|I_P|=1$ by itself only supplies the index in this argument.

**Unramifiedness excludes divisibility.** The pinned `not_dvd_differentIdeal_iff` uses separability of the fraction-field extension. For the direction used here, it factors $\mathfrak p B=PQ$ with $P$ and $Q$ coprime since $e=1$. The Chinese remainder isomorphism gives $B/\mathfrak p B\simeq B/P\times B/Q$. Separability makes the trace from $B/P$ to $A/\mathfrak p$ a nonzero linear form. Choose a lift $y\in B$ with nonzero residue trace in the $P$ factor and zero component modulo $Q$. The integral trace of $y$ reduces to the sum of the two traces, so it lies outside $\mathfrak p$. If $P\mid\mathfrak D_{E/M}$, then $\mathfrak D_{E/M}Q\subseteq PQ=\mathfrak p B$. Multiplying by the trace dual $\mathfrak D_{E/M}^{-1}$ puts $Q$ in $\mathfrak p\mathfrak D_{E/M}^{-1}$, whose integral traces lie in $\mathfrak p$. This contradicts the choice of $y$. In the reverse direction, the pinned theorem excludes $e\ge2$ by $P^{e-1}\mid\mathfrak D_{E/M}$ and excludes an inseparable residue factor by its zero trace. Its own generic-prime branch uses separability of fraction fields, while the A2 caller proves the required nondivisibility directly. This proves the bridge. $\square$ [Milne, Algebraic Number Theory, §7, p. 127 n. 10 and Proposition 8.11](https://www.jmilne.org/math/CourseNotes/ANT.pdf) · [Sutherland, MIT 18.785 (2018), Lecture 12, Theorem 12.19](https://math.mit.edu/classes/18.785/2018fa/LectureNotes12.pdf) · [Pinned proof locations](../sources/SOURCES.md#chapter-19-19321-inertia-and-the-relative-different)

**Lemma 2 (the original host).** For $E=H.E$ and $F=H.F$, assume the input `C.unramEF` of the same `HostCore H`. Then $\mathfrak D_{E/F}=B$ and $\Delta_E=\Delta_F^2$.

*Proof.* By definition $F=H.F$ is the maximal real subfield of $E$. The CM structure `C.cm` makes $E/F$ quadratic, with relative complex conjugation $c$ of order two. The frame automorphism `H.conj` lies in the rational automorphism group. In `kc_conj_eq` the proof applies the injective labelling `H.gal` and chooses an embedding $E\hookrightarrow\mathbb C$. The CM automorphism acts as complex conjugation under this embedding. The inherited `C.conj_iff` therefore sends its restriction of scalars to the label $\varphi.\mathrm{cc}$, the same label as `H.conj`. The equality after restriction of scalars induces the same action on $B$. If $c$ belonged to $I_P$ for a nonzero $P$, every integral $x$ would satisfy the congruence for `H.conj`, contrary to `C.unramEF`. This is `kc_unr`.

If the different were proper, take a maximal ideal $P$ containing it. Invoke Lemma 1, supplying the inertia test only when $P$ is nonzero. Every relative automorphism is $c^k$ for an integer $k$. Reduce $k$ modulo two. The even class gives the identity. An odd class in $I_P$ would give $c\in I_P$, excluded by `kc_unr`. This proves the required triviality and contradicts divisibility by $P$. Consequently the absolute ideal norm of $\mathfrak D_{E/F}$ is $1$. The inherited tower identity and $[E:F]=2$ give $|\Delta_E|=|\Delta_F|^2$. By `C.finrank_E`, $[E:\mathbb Q]=4\varphi.\mathrm{ord}$. Total complexity gives $2\varphi.\mathrm{ord}$ complex places, an even number. The discriminant sign formula now gives $\Delta_E=\Delta_F^2$. $\square$

**Calculation 1 (an unramified CM quadratic extension).** Set $s=\sqrt3$, $z=(s+i)/2=\zeta_{12}$. Then $F=\mathbb Q(s)$, $\mathcal O_F=\mathbb Z[s]$ by the quadratic integral basis, and $E=\mathbb Q(z)=\mathbb Q(s,i)$ since $z+z^{-1}=s$ and $z-z^{-1}=i$. The cyclotomic integral basis of [§19.3.15](#19315-integral-bases-at-general-cyclotomic-conductor) gives $\mathcal O_E=\mathbb Z[z]=\mathcal O_F[z]$. Its relative basis $1,z$ has polynomial $X^2-sX+1$. Conjugation sends $z$ to $s-z=z^{-1}$. With the full relative order, reduction of this polynomial computes the primes, their exponents and residue extensions.

- Above $2$, the polynomial $s^2-3$ has the double root $1$, so the base prime is $\mathfrak p_2=(2,s-1)$. The relative polynomial becomes $X^2+X+1$, irreducible over $\mathbb F_2$ since its values at $0,1$ are both $1$. Thus $P=\mathfrak p_2 B$ is the single prime, with $(e,f,g)=(1,2,1)$ and residue field $\mathbb F_4$. Conjugation acts by $z\mapsto 1-z=z^2$ on the residue generator, the nontrivial Frobenius. It stabilizes $P$ and lies outside inertia.
- Above $3$ the base prime is $\mathfrak p_3=(3,s)$ since $s^2-3$ reduces to $X^2$. Now $X^2+1$ has no root over $\mathbb F_3$, so again $(e,f,g)=(1,2,1)$ and $P=\mathfrak p_3 B$. On the residue field $\mathbb F_9$, conjugation sends $z$ to $-z=z^3$. The difference is nonzero, and inertia is trivial although the prime is stable.
- Above $13$ the base primes are $(13,s-4)$ and $(13,s+4)$, since $4^2\equiv3$. Over $s=4$, the roots are $6,11$, whose sum is $4$ and product is $1$ modulo $13$. The upper primes are $(13,s-4,z-6)$ and $(13,s-4,z-11)$. Conjugation exchanges them via $z\mapsto4-z$. Over $s=-4$, the roots are $2,7$ and conjugation again exchanges the two primes. Each has $(e,f,g)=(1,1,2)$, residue field $\mathbb F_{13}$ and trivial decomposition and inertia groups.

The derivative $2z-s=i$ is an integral unit with relative norm $1$. Hence the relative different is $(i)=B$, with relative ideal norm $\mathcal O_F$ and absolute norm $1$. Equivalently the relative polynomial discriminant is $-1$, so its reduction is squarefree at every finite base prime, including characteristic two. The signed absolute discriminants can be computed independently. For $1,s$ the trace matrix is diagonal with entries $2,6$, giving $12$. For $1,z,z^2,z^3$ the traces of $z^k$ for $0\le k\le6$ are $4,0,2,0,-2,0,-4$, by summing over powers $1,5,7,11$ of $z$. Grouping even and odd basis powers gives blocks
$$
\begin{pmatrix}4&2\\2&-2\end{pmatrix},
\qquad
\begin{pmatrix}2&-2\\-2&-4\end{pmatrix}.
$$
Each has determinant $-12$, giving $\Delta_E=144$ directly.

**Calculation 2 (delete the finite inertia hypothesis).** Let $w=\zeta_5$, $t=w+w^{-1}$ and $F=\mathbb Q(t)=\mathbb Q(\sqrt5)$. One has $t^2+t-1=0$ and $\mathcal O_F=\mathbb Z[t]$ by the quadratic integral basis. The field $E=\mathbb Q(w)$ is CM over this $F$, and $\mathcal O_E=\mathbb Z[w]=\mathcal O_F[w]$. The relative polynomial is $X^2-tX+1$. Modulo $5$ the polynomial of $t$ is $(X-2)^2$, so the only base prime there is $\mathfrak p=(5,t-2)$, with residue field $\mathbb F_5$. The relative polynomial reduces to $(X-1)^2$. Hence $\mathfrak p B=P^2$ with $P=(5,t-2,w-1)$ and $(e,f,g)=(2,1,1)$. Conjugation preserves $P$ and reduces to the identity because $w=w^{-1}=1$ in its residue field and $w$ generates $B$ over $A$. Thus $I_P=G$ and the finite inertia premise of Lemma 2 fails.

The derivative is $2w-t=w-w^{-1}$. Its relative field norm is $4-t^2=3+t$, whose norm to $\mathbb Q$ is $9+3(-1)-1=5$. Also $w-w^{-1}=w^{-1}(w-1)(w+1)$. The norms of $w-1$ and $w+1$ to $\mathbb Q$ are $\Phi_5(1)=5$ and $\Phi_5(-1)=1$, respectively. Thus $(w-1)=P$ and $\mathfrak D_{E/F}=P$, with relative ideal norm $\mathfrak p$ and absolute norm $5$. There are no other finite primes in the relative different. Independently, $\Delta_F=5$ from the matrix of traces of $1,t$, with entries $2,-1,-1,3$. The absolute power basis for $w$ gives $|\Delta_E|=|\mathrm N_{E/\mathbb Q}(\Phi'_5(w))|=5^4/5=125$, because $(w-1)\Phi'_5(w)=5w^4$. The sign is positive from two complex places. Thus $\Delta_E=125$ whereas $\Delta_F^2=25$.

**Remarks.** Both examples are CM quadratic extensions of the same absolute degree as each other, with positive discriminant sign. Finite unramifiedness in the first example coexists with complexification at both real places. In the second, the archimedean CM structure leaves the finite obstruction at $5$. In the book's general host the finite obstruction is excluded by `C.unramEF`, whose construction is a separate input.

**Archive connection.** [Lean, read] `Formalism.HC.Der.kc_not_dvd_different` is in `KcPair.lean:148–168`. The rewrite in lines 163–166 changes the goal successively to unramifiedness, index one, inertia cardinality one and the assertion that all inertia elements are the identity. `kc_conj_eq` and `kc_unr` are in `KcBase.lean:165–182`. `KcDiff.lean:184–212` calls the bridge at 189 and excludes the odd class at 203, then uses the inherited discriminant norm and sign formulas. `OfRawToHostRaw.lean:28,35` installs `C.unramEF` and `Der.discr_sq H C` in the same `HostDer H`. The Artin kernel counts, three bounds and layer-host discriminant are inherited from [§19.3.20](#19320-root-discriminant-bounds-for-the-general-raw-host) and [§19.3.13](#19313-the-discriminant-of-the-second-hosts-real-subfield). The construction of `C.unramEF` remains a named [Lean] input at `DecompTypeI.lean:55` and its producer `CycGrp.lean:604` is read in [§19.3.22](#19322-constructing-the-unramified-extension-of-the-raw-host-the-decomposition-type-i-producer). The examples use classical arithmetic with an exact calculation certificate. Independent review and Lean kernel replay of this section remain [Open]. [Source record](../sources/SOURCES.md#chapter-19-19321-inertia-and-the-relative-different)

### 19.3.22 Constructing the unramified extension of the raw host: the decomposition type I producer

**Motivation.** The relative extension here is the existing CM quadratic extension $E=H.E$ over $F=H.F$. The input `C.unramEF` of [§19.3.21](#19321-from-trivial-inertia-to-the-unit-relative-different) asserts that complex conjugation acts nontrivially somewhere modulo every nonzero upper prime. At primes of decomposition type I, the raw host supplies more information: complex conjugation moves the prime itself. At the prime dividing $d$, the proof of movement needs a separate argument modulo $16$, while the proof about inertia can read off a sign. These distinctions determine which hypotheses are needed at each step.

**Examples.** Over $5$, the two primes of the Gaussian field are exchanged by conjugation. Over $2$, the single prime is fixed and conjugation acts as the identity on its residue field. The cyclic real cubic field of conductor $7$ gives a third possibility over $2$: the prime is fixed and Frobenius acts with order three on its residue field. We compute all three by reducing integral bases.

**Definitions.** Use the groups $D_P$ and $I_P$ of §19.3.21, with the base indicated by $D_P(E/M)$ and $I_P(E/M)$. Write $c=H.\mathrm{conj}$, $X=H.\mathrm{sqd}$, $M_0=H.QS\,H.q$ and $N=M_0d$, where $d=H.d$. Let $\chi_d$ be the second sign on the labelled Galois group and $\Psi=\ker\chi_d$. The raw action is $\sigma X=\chi_d(H.\mathrm{gal}(\sigma))X$, where $X^2=-d$. The label of $c$ is $\mathrm{cc}=((-1,-1),1)$, and the label $\mathrm{iod}=((1,-1),1)$ will describe the nonidentity inertia element at $d$. A finite upper prime $P$ over a rational prime $\ell$ is of **decomposition type I** here when $\ell\mid M_0$. The assertion attached to this case in `HostCore.decomp_typeI` is $H.\mathrm{gal}(D_P(E/\mathbb Q))\subseteq\Psi$. This is the decomposition criterion for the specified raw host. Write $e_0=\varphi.e$ for the dyadic tower parameter, and $e(P/\mathfrak p)$ for a ramification index.

**Lemma 1 (the quadratic subfield and type I).** For a type I prime $P$, the absolute decomposition group fixes $\mathbb Q(X)$. For $\mathfrak p=P\cap\mathcal O_F$, the prime $\mathfrak p$ splits in $E/F$. In particular $P$ is unramified over $\mathfrak p$.

*Proof.* The raw hypotheses give $d$ prime, $d\equiv7\bmod16$, $\gcd(M_0,d)=1$, $2^{e_0+2}\mid H.QS$, and a nonzero square $-d\bmod\ell$ for each odd prime $\ell$ dividing $M_0$. The odd condition comes from `QS_split` on the factors of $H.QS$ and `HostHyp` at $q$. Put $\omega=(1+X)/2$, with monic polynomial
$$
h(T)=T^2-T+(d+1)/4.
$$
Since $-d$ is squarefree and congruent to $1$ modulo $4$, $\mathbb Z[\omega]$ is the full integer ring of $\mathbb Q(X)$. Its basis discriminant is $-d$. The Dedekind factorization criterion thus applies at every rational prime, and at $\ell\mid M_0$ the discriminant is a unit. For odd $\ell\mid M_0$, a square root $s$ of $-d$ gives the distinct roots $(1+s)/2$ and $(1-s)/2$ of $\bar h$. At $2$, $d\equiv7\bmod8$ gives $\bar h=T(T-1)$ with two simple roots. Hence $\ell$ splits in $\mathbb Q(X)$. In each case $h'(T)=2T-1$ is nonzero at the roots modulo $\ell$. Hensel's lemma in the complete DVR $\mathbb Z_\ell$ lifts both roots uniquely, and the two factors of $\mathbb Q(X)\otimes_{\mathbb Q}\mathbb Q_\ell$ are copies of $\mathbb Q_\ell$. The discriminant criterion here concerns the quadratic subfield, whose power basis is known. [Neukirch, I §8, (8.3)–(8.4) and III §2, (2.12)](https://web.math.ucsb.edu/~agboola/teaching/2021/fall/225A/neukirch.pdf) · [Serre, II §4, Proposition 7](https://doi.org/10.1007/978-1-4757-5673-9)

An automorphism stabilizing $P$ stabilizes its contraction to $\mathbb Z[\omega]$. The sign $-1$ on $X$ sends $\omega$ to $1-\omega$ and exchanges the two distinct primes of $\mathbb Z[\omega]$. Thus any such automorphism has sign $+1$. In particular $c$ is outside $D_P(E/\mathbb Q)$. The relative stabilizer is the intersection with $\operatorname{Gal}(E/F)=\{1,c\}$, so it is trivial. For this Galois extension the residue map from the stabilizer is onto, and the residue extension is finite and separable. Therefore $|D_P(E/F)|=|I_P(E/F)|f=e(P/\mathfrak p)f$. Both $e(P/\mathfrak p)$ and $f$ are $1$, and the prime count in degree two is $2$. Equivalently both relative completions have degree one, so the relative discriminant ideal is a unit at $\mathfrak p$. [Serre, I §7, Propositions 19–20 and III §5, Theorem 1 and Corollary 1](https://doi.org/10.1007/978-1-4757-5673-9) · [Neukirch, II §9, (9.9)](https://web.math.ucsb.edu/~agboola/teaching/2021/fall/225A/neukirch.pdf)

*The integral congruence in Lean.* `CycGrp.lean:13–117,167–172,428–526` obtains one integer $s$ with $M_0\mid s^2+d$. At an odd prime, if $s^2+d=\ell^n t$, choose $a$ with $t+2sa\equiv0\bmod\ell$ and replace $s$ by $s+\ell^n a$. This works because $2s$ is a unit. At $2$ start with $s=1$ modulo $8$. If $s^2+d=2^nt$ for $n\ge3$, replacing $s$ by $s+2^{n-1}$ changes $t$ modulo $2$ by $s$, an odd number. Choose whether to make this change according to the parity of $t$. The Chinese remainder theorem combines the prime powers. Since $16\mid M_0$, $s$ is odd and $\ell\mid M_0/4$ for each prime $\ell\mid M_0$. With $r=(1+s)/2$ we have
$$
(\omega-r)(\omega-(1-r))=-(s^2+d)/4\in P.
$$
Primality puts one factor in $P$. If a stabilizer element had sign $-1$, it would send that factor to minus the other factor. Subtraction would then give $s\in P$, hence $\ell\mid s$ and $\ell\mid d$, contrary to coprimality. The source uses the integral half-generator even in characteristic two. The proof uses $16\mid M_0$ to keep the common product divisible by $2$ after division by $4$. The local splitting proof above requires only $d\equiv7\bmod8$ for the prime $2$. $\square$

**Lemma 2 (conjugation on the conductor support).** If $P$ lies over a prime dividing $N$, then $c\notin D_P(E/\mathbb Q)$.

*Proof.* For $\ell\mid M_0$, use Lemma 1. The remaining prime is $d$. The cyclotomic lift through $\mathbb Q(\zeta_N)$ gives
$$
H.\mathrm{gal}(I_P(E/\mathbb Q))=\{1,\mathrm{iod}\}.
$$
Indeed, the cyclotomic inertia is the kernel of reduction of units modulo $M_0$, the part of $N$ coprime to $d$. Restriction onto host inertia and `H.art_d` give the inclusion in the two labels. For the other inclusion, the unit $u\equiv1\bmod M_0$, $u\equiv-1\bmod d$ has second sign $\left(\frac{-1}{d}\right)=-1$, so its label is $\mathrm{iod}$. The sign uses the inherited raw Artin character identity, and the inertia restriction and cyclotomic congruence are the named supplies `exists_over` and `tauN_inertia_iff`. [Source record](../sources/SOURCES.md#chapter-19-19322-the-raw-host-unramifiedness-producer)

Choose $u_F\equiv d\bmod M_0$, $u_F\equiv1\bmod d$ by the Chinese remainder theorem. Its Artin label $a=H.\mathrm{art}(u_F)$ gives an arithmetic Frobenius lift at $P$. The first sign of $a$ is $-1$. In fact $d\equiv -s^2\bmod M_0$ for the unit $s$ in Lemma 1, the first sign of Artin factors through modulus $M_0$ because the two inertia labels have first sign $+1$, and the sign of a square is $+1$. The first sign of the label of $-1$ is $-1$. The frame component of $a$ maps to $[d]$ in
$$
U_{e_0}=(\mathbb Z/2^{e_0+2}\mathbb Z)^\times/\langle-1\rangle
$$
by the raw compatibility `H.art_h`. If $c$ stabilized $P$, its image on the finite residue field would be a power of Frobenius. Thus $\mathrm{cc}=H.\mathrm{gal}(\rho)a^k$ for some $\rho\in I_P(E/\mathbb Q)$ and $k\ge0$. Comparing first signs makes $k$ odd. The inertia labels and $\mathrm{cc}$ have trivial frame component, so $[d]^k=1$. Since $e_0\ge2$, reducing modulo $16$ would give $7^k\equiv\pm1\bmod16$. For odd $k$, $7^k\equiv7\bmod16$, a contradiction. This proves the assertion at $d$. The argument follows `CycGrp.lean:181–219,369–426,528–602`. In `Decomp.lean:18–96` the residue automorphism of a stabilizer element is a power of the $d$-power map, and composition with the inverse power gives the required inertia element. $\square$

**Lemma 3 (the producer of the unramifiedness input).** For every nonzero prime $P$ of $\mathcal O_E$ there exists $y\in\mathcal O_E$ with $c(y)-y\notin P$. Consequently $E/F$ is unramified at every finite prime.

*Proof.* A nonzero prime contracts to $(p)$ in $\mathbb Z$ for a rational prime $p$. For example, the constant term of the integral minimal polynomial of a nonzero element of $P$ gives a nonzero integer in $P$. If $p\ne d$, take $y=\omega$. Then $c(\omega)-\omega=-X$ and its square is $-d$. If the difference lay in $P$, contraction would give $p\mid d$, impossible. The half-generator is integral and works also at $p=2$. If $p=d$, $c$ has label $\mathrm{cc}$, which differs from $1$ and from $\mathrm{iod}$. The inertia description established in the proof of Lemma 2 excludes $c$ in this case as well. This is the proof of `Der.unramEF` in `CycGrp.lean:604–622`, with the witness for $p\ne d$ supplied by `Inertia.sqrt_fixed`. The relative inertia group is the intersection of the absolute inertia group with $\{1,c\}$. It is therefore trivial, and finite residue separability gives relative unramifiedness by the inertia–index criterion. $\square$

**Calculation 1 (Gaussian primes).** For $E=\mathbb Q(i)$, $F=\mathbb Q$, the full integral basis $1,i$ has trace matrix $\operatorname{diag}(2,-2)$ and discriminant $-4$. Conjugation is the nonidentity element of the quadratic Galois group.

- At $5$, $T^2+1=(T-2)(T+2)$ modulo $5$. The primes $P_\pm=(5,i\mp2)$ have residue field $\mathbb F_5$, and $(5)=P_+P_-$. Their $(e(P_\pm/5),f,g)$ is $(1,1,2)$. Conjugation exchanges them, so each stabilizer and inertia group is trivial. For the lift of $2$ modulo $25$, write $2+5a$. The value of $T^2+1$ is $5(1+4a)$ modulo $25$, so $a=1\bmod5$ gives the root $7$. Its negative gives the other root. The derivative $2T$ is a unit at both roots, so Hensel lifting gives two completions $\mathbb Q_5$.
- At $2$, $\bar h=(T-1)^2$ for $h=T^2+1$. The sole prime $P=(2,i-1)=(1+i)$ satisfies $(2)=P^2$, since $(1+i)^2=2i$. Its residue field is $\mathbb F_2$ and $(e(P/2),f,g)=(2,1,1)$. Conjugation fixes $P$ and acts trivially modulo it. Thus $D_P=I_P=\{1,c\}$. The root $1$ has zero derivative modulo $2$, and no odd integer solves $T^2+1\equiv0\bmod4$ since every odd square is $1\bmod4$. With $\pi=1+i$, the equation $\pi^2-2\pi+2=0$ is Eisenstein at $2$ and gives the totally ramified quadratic completion. These results agree with the discriminant at both primes.

**Calculation 2 (a cubic relative layer).** Take $L=\mathbb Q(\zeta_7)^+$ over $\mathbb Q$, the degree-three fixed field of $\{\pm1\}$ in the full cyclotomic field, and set $t_j=\zeta_7^j+\zeta_7^{-j}$, $t=t_1$. The six elements $\zeta_7,\ldots,\zeta_7^6$ form an integral basis because multiplication by the unit $\zeta_7$ carries the usual cyclotomic basis to this one. Their conjugation invariants have basis $t_1,t_2,t_3$. Now $t_2=t^2-2$, $t_3=1-t-t^2$, and $t^3=t_3+3t$, so the full cubic integer ring has basis $1,t,t^2$, with $g(T)=T^3+T^2-2T-1$. For a cubic with coefficients $(a,b,c)$ below the leading term, the discriminant is $a^2b^2-4b^3-4a^3c-27c^2+18abc$. Substitution gives $4+32+4-27+36=49$.

- At $2$, $\bar g=T^3+T^2+1$ has value $1$ at both $0$ and $1$. It is irreducible and separable, so $(2)$ is prime, with residue field $\mathbb F_8$ and $(e,f,g_{\rm primes})=(1,3,1)$. Frobenius sends $\bar t$ to $\bar t^2=\overline{t_2}$, then to $\bar t^4=1+\bar t+\bar t^2=\overline{t_3}$, and then back to $\bar t$. The full cyclic group is the decomposition group and inertia is trivial. The simple residue root in $\mathbb F_8$ lifts in the completed upper integer ring, and the completion is the unramified cubic extension of $\mathbb Q_2$.
- At $7$, $\bar g=(T-2)^3$. The unique prime is $P=(7,t-2)$ with $(7)=P^3$, residue field $\mathbb F_7$, and $(e,f,g_{\rm primes})=(3,1,1)$. Inertia is the full cyclic group. In the shifted generator the polynomial is $g(Y+2)=Y^3+7Y^2+14Y+7$, Eisenstein at $7$. This gives the totally ramified cubic completion and agrees with $7\mid49$.

**Remarks on deleting hypotheses.** Dropping $\ell\mid M_0$ from Lemma 1 makes its decomposition-group inclusion false even for the original raw host: at $\ell=d$, the inertia element labelled $\mathrm{iod}$ lies in $D_P(E/\mathbb Q)$ and has second sign $-1$. At $d$ the polynomial $h$ has a double root since its discriminant is $-d$. The separate argument at $d$ still proves relative splitting under the full raw hypotheses. In the general quadratic stabilizer criterion, dropping the containment in the sign kernel permits actual relative ramification. The Gaussian calculation at $2$ has the full decomposition group and ramification index two. More generally, even a genuine odd-discriminant quadratic subfield can ramify at a prime excluded from the type I support. For $E=\mathbb Q(\sqrt{-7})$ over $F=\mathbb Q$, take $P=(7,\omega-4)$ with $\omega=(1+\sqrt{-7})/2$. Here $h=T^2-T+2$ reduces to $(T-4)^2$ modulo $7$. Hence $(7)=P^2$, the residue field is $\mathbb F_7$, and the sign-changing conjugation is in $I_P$. In the raw host the extra first sign instead excludes conjugation from inertia at $d$.

The bound $e_0\ge2$ is needed for the stronger assertion at $d$. To see the exact failure, lower the layer to $e_0=1$, take $q=11$, $d=7$, $QS=8$, and take
$$
E_1=\mathbb Q(\sqrt{-11},\sqrt{-7},\sqrt2),\qquad
F_1=\mathbb Q(\sqrt{77},\sqrt2).
$$
The three independent square classes give degree eight, with maximal real field $F_1$ and the standard frame $A=U_1$ of order two. The conductor ambient field is $\mathbb Q(\zeta_{616})$. The three Artin coordinates are the quadratic signs for $-11$ and $-7$ and the class modulo $8$ up to $\pm1$, acting on $\sqrt2$. These supply the raw Artin compatibilities: $-1$ negates both imaginary square roots, units congruent to $1\bmod88$ act only on $\sqrt{-7}$, and the labels of units congruent to $1\bmod56$ have square one. The congruences $11\equiv3\bmod8$, $7\equiv7\bmod16$ and $-7\equiv4\bmod11$ hold. The odd-prime condition for $QS$ is vacuous.

At $7$, $\sqrt2$ already lies in $\mathbb Q_7$ by the simple roots $\pm3$ of $T^2-2$ modulo $7$. The polynomial $T^2+11$ reduces to $T^2-3$, irreducible since the nonzero squares are $1,2,4$. It gives an unramified quadratic completion. The polynomial $T^2+7$ is Eisenstein, giving a totally ramified quadratic completion. Their compositum has $e=f=2$ over $\mathbb Q_7$, by adjoining the Eisenstein root to the unramified quadratic field, in which $7$ is still a uniformizer. Its decomposition group comprises both independent imaginary signs, and its inertia is the sign change on $\sqrt{-7}$ alone. Thus $c$ is in the decomposition group and acts nontrivially on the residue field. In $F_1$ the local generator $\sqrt{77}$ is Eisenstein at $7$, so $E_1/F_1$ is inert and unramified there, with relative $(e,f)=(1,2)$. On the label side $[7]=[-1]=1$ in $U_1$, so the odd Frobenius power gives no contradiction. Lemma 3 still holds for this lowered layer, since its two branches use the integral witness and the inertia labels. For the type I calculation at this layer, $8\mid M_0$ already makes $M_0/4$ even, which is the divisibility needed in the integral product argument.

**Archive connection.** The three fields in `DecompTypeI.lean:48–55` are `decomp_typeI`, `decompConj` and `unramEF`. `CycAll.lean:90–106` installs the three producers independently in `Der.hostCore H`. The producer of `unramEF` invokes `inertia_d` at $d$ and the half-generator witness away from $d$. `OfRawToHostRaw.lean:9–10,26–28,35` installs that same core's `C.unramEF` alongside `Der.discr_sq H C` in `HostDer H`. In the consumer, `KcBase.lean:165–182` identifies the relative CM conjugation and transfers the congruence test, `KcPair.lean:148–168` gives the prime-by-prime bridge, and `KcDiff.lean:184–212` supplies the signed square as in §19.3.21. The new reading covers the producer bodies and immediate interfaces [Lean, read]. Independent review and Lean kernel replay remain [Open]. [Source record](../sources/SOURCES.md#chapter-19-19322-the-raw-host-unramifiedness-producer)

## 19.4 Global doubling

**Motivation.** Unfolding identifies an Eisenstein period with a doubling zeta integral
in a right half-plane. The flat section family allows the integrals to be studied as functions
of the parameter. The domain of the unfolding identity and the pole bound for the Eisenstein
family answer different questions.

**Example.** At rank $2$, the right half-plane is $\Re s>1$. A section based at
$s_1=3/2$ passes the numerical guard, while sections based at $s_1=1$ or $s_1=1/2$
fall outside it. With $b=4$ the separate pole bound applies at $(4-2)/2=1$,
exactly on the boundary of the unfolding region. With $b=2$ the pole clause's
guard $2<b$ fails. These are checks of the numerical premises for otherwise eligible data.
[Expository]

**Definition 19.2 (two doubling interfaces).** Both `GlobalTheory.Published.DoublingMethod`
and `ResidueKilled.DM` take a positive-rank Hermitian space $V$ over the archive datum $D$,
majorant and Iwasawa data for the doubled group, a Hecke character $\mu$ with restriction
`ResEta D μ b`, and a section $\varphi$ in `degPS V a μ s₁`. For this input they give
three conjuncts.

1. The flat family has Eisenstein continuation and, at each $s_0$, satisfies `EisRegularAt`
   for some order $k$. This gives a holomorphic extension of the family multiplied
   by $(s-s_0)^k$, with joint continuity and a local uniform polynomial height bound.
2. In `DoublingMethod`, if $\operatorname{rank}(V)<b$, the Eisenstein family has a pole
   of order at most one at $(b-\operatorname{rank}(V))/2$. In `DM` this conjunct is `True`.
3. For each eligible infinity family, signature, Cartan frame, Haar measure and pair of
   cusp forms, the first component gives `BasicIdentity` at every
   $\Re s>\operatorname{rank}(V)/2$. The second gives meromorphic continuation of the
   zeta integral. The identity itself includes convergence on both sides and equality.

See `src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/EisRegularAtOfEisPoleLE.lean:17–28`
and `src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/EisRegularAtOfEisPoleLE.lean:36–46`,
and `src/Development/WeilBound/RepresentationTheoryGL/EisensteinResidues/AnisotropicGlobalForms/DmOfHyp.lean:13–22`.
The literature bundles carry `DoublingMethodLocalZetaIntegrals`, an abbreviation for `DM`
(`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/DiscreteSpectrumResidualClassification.lean:6`).
[Lean, read]

**Lemma (the archive's base-point identity).** `GlobalTheory.Eis.basicIdentity_of_mem`
explicitly includes `hP : Published.DoublingMethod`, positive rank, the majorant and Iwasawa
hypotheses, the Hecke and `ResEta` conditions, and section membership at $s_1$. It further
requires $\operatorname{rank}(V)/2<\Re s_1$, an eligible infinity family and signature,
a cusp Cartan frame, a measure with a Haar instance, and membership of both forms in
`Cusp.A0 θ V A`. Its conclusion is `BasicIdentity V μ m φ f₁ f₂`.
See `src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/EisRegularAtOfEisPoleLE.lean:159–167`.
[Lean, read]

**Proof and DM version.** The same conclusion follows from `hDM : ResidueKilled.DM` with all
the other premises above. Here is the deduction alongside the operations in the archive proof
at line 167.

| Operation | Archive proof | Deduction with `DM` |
|---|---|---|
| Instantiate at the section | Apply `hP D V h0 a ha hI μ b hμ hb s₁ φ hφ` | Apply `hDM` to the same arguments |
| Take conjunct 3 | Project `.2.2` and supply `θ hθ hV A hA m hm f₁ h₁ f₂ h₂` | Take the same projection and give the same cusp-form data |
| Evaluate the identity | Apply `.1` at `s₁` with the strict inequality `hs` | Do the same, obtaining the identity for `flat V a φ s₁ s₁` |
| Return to the original section | Rewrite with `flatH_self` | Use the same rewrite to replace the flat section at its base point by `φ` |

The archive's proof reads conjunct 3. The right column is the textbook deduction obtained
by reading the matching conjunct of `DM`. The flat section abbreviations and the rewrite
are in `src/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean:25–42`,
`src/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean:161–165`
and `src/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean:306–310`.
[Expository]

**Lemma 19.5 (main-path doubling input).**

1. `dm_of_two` proves `DM` from `CuspRapidDecay`, `SiegelEisensteinContinuation` and `True`.
2. The literature layer defines `doubling_method O` as `dm_of_two` applied to its proofs of the
   first two inputs and `trivial`, and assigns it to the `dbl` and `doublingMethod` fields of the
   bundles `published_results_analytic : GeometricGaloisRepCompatibility` (`:645–657`),
   `published_results_eigen : UnitaryGroupThirdPlaceHypotheses` (`:666–726`) and
   `published_results_first : ThetaLocalInputs` (`:727–780`).
3. The companion slot `siegelEisensteinSimplePole` of the bundle `UnitaryGroupThirdPlaceHypotheses`
   has type `UnusedSlot72`, which is `True`, and the literature layer fills it with `trivial`.
4. `rallis_of_dm` destructs `DM` as $\langle h_1,-,h_3\rangle$ and never reads the middle conjunct.
5. On the main path the `doublingMethod` field of `published_results_eigen` is read by
   `ontoX_and_lamLow_of_unitaryGroupHypotheses'` and by `open_orbit_of_unramified_exponents_alt`.

*Proof.* (1) In `src/Development/WeilBound/RepresentationTheoryGL/EisensteinResidues/AnisotropicGlobalForms/DmOfHyp.lean:24–34`,
conjunct 1 is the value of `SiegelEisensteinContinuation` at the given data (`:26`). The continuation
statement is in
`src/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/SiegelEisensteinContinuationOfDoublingMethod.lean:14–19`.
The middle conjunct is `trivial` (`:27`). For conjunct 3, rapid decay of the two cusp forms comes from
`rapidDec_of_cuspForm` (`:28–29`), which uses smooth automorphy and cuspidality extracted from
`Cusp.A0` membership. See
`src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/UnifModGrowthOfIsUnifModerate.lean:99–112`
and `src/Development/AbelianVarietyTheory/Definitions/Foundations/MemL2OfBoundedContinuousInvariant.lean:306–319`.
The basic identity on $\Re s>\operatorname{rank}(V)/2$ comes from
`doubling_basicIdentity_unfolding` with the moderate-growth estimate
`siegelEisenstein_spherical_moderateGrowth_real_point` (`:30–32`). Zeta continuation comes from
`zetaContinues_of_eisRegularAt` (`:33–34`). The two unfolding inputs are assembled in
`src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingBasicIdentityUnfoldingStatement.lean:15–16`
and `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SiegelEisensteinSphericalModerateGrowthRealPointStatement.lean:17–18`.
The unfolding splits off the open orbit, makes the negligible orbits vanish by cuspidality,
and identifies the open-orbit integral with `zetaH`
(`src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingBasicIdentityUnfolding.lean:38–155`).
The moderate-growth proof applies local regularity to the spherical section at the real point
(`src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SiegelEisensteinSphericalModerateGrowthRealPoint.lean:22–30`).
The zeta continuation integrates the locally regularized family against the two rapidly decreasing
forms, using a common integrable majorant, then divides by the regularizing power and checks
agreement on the original half-plane
(`src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SiegelEisensteinContinuationAndPoles.lean:24–96`).
[Lean, read]
(2) is `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:371–372`,
with the assignments at `:654`, `:678` and `:740`.
(3) is `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/BernsteinUnitaryProductIrreducible.lean:74`,
`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/DiscreteSpectrumResidualClassification.lean:7`
and `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:505–506`, with the assignment at `:718`.
(4) is `src/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/RallisDM.lean:40–41`.
(5) `every_character_of_theta_integrals_local_matching` passes its bundle `P` to
`nonempty_hyps_definite_side_of_closed_bound`
(`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SiegelEisensteinSecondTermHypotheses.lean:69–74`).
That proof calls the two readers at `:51` and `:58`, the second through the wrapper
`open0_of_unitary_group_hypotheses`
(`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/OpenOrbitOfUnramifiedExponents.lean:75–76`).
They hand `P.doublingMethod` on to
`lamLow_of_hypotheses_alt_alt`
(`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SurjectiveAndLowWeightOfUnramifiedExponents.lean:27–29`)
and to `main_theorem_published_inputs_third_alt_alt`
(`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/OpenOrbitOfUnramifiedExponents.lean:50–53`). $\square$ [Lean, read]

**Comparison.** Gan–Qiu–Takeda Theorem 1.3 calls $Z^*$ “the normalized doubling zeta
integral.” The Lean basic identity concerns the period integral and `zetaH`, at
first in a right half-plane, while that theorem evaluates an $L$-factor times
$Z^*$ at the Rallis point. [GanQiuTakeda2014]

**Remark (the full construction).** `doublingMethod_of_three` takes proofs of
`CuspRapidDecay`, `SiegelEisensteinContinuation` and `SiegelEisensteinSimplePole` as direct
arguments. At fixed section data it pairs the continuation with the guarded pole bound and
passes the pair to `siegel_eisenstein_continuation_and_poles`, which forwards to
`doublingMethod_of_eisenstein`. The latter uses the same rapid decay, unfolding and zeta
continuation as `dm_of_two` and carries the supplied pole proof into the middle conjunct.
See `src/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/SiegelEisensteinSimplePoleOfDoublingMethod.lean:14–19`,
`src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingMethodOfEisensteinFacts.lean:8–11`,
`src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SiegelEisensteinContinuationAndPolesStatement.lean:16–17`
and `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SiegelEisensteinContinuationAndPoles.lean:98–110`.
[Lean, read]

**Remark (the dependency closure).** We checked the declarations exported from
`riemannHypothesis` by following references in declaration types, proof and definition
bodies, and inductive declarations in DeDeo's verified main-theorem export. This closes
the question of whether the exported RH proof consumes the full named interface.
[DeDeo, V8](../sources/SOURCES.md#v8) [Checked]

| Reachability from `riemannHypothesis` | Archive declarations |
|---|---|
| Absent from the closure and from the five-root export | `GlobalTheory.Published.DoublingMethod`, `GlobalTheory.Published.SiegelEisensteinSimplePole`, `basicIdentity_of_mem`, `doublingMethod_of_three`, `siegel_eisenstein_continuation_and_poles`, `doublingMethod_of_eisenstein`, `siegelEisensteinContinuation_of_doublingMethod`, and the full-interface Rallis bridge `UpperTheory.Lit.rallisInnerProductConvergent` |
| Reachable from the RH root | `ResidueKilled.DM`, `dm_of_two`, `doubling_method`, `SiegelEisensteinContinuation`, `rallis_of_dm`, and both bundle readers in Lemma 19.5(5) |

This is a result about named declarations in the exported proof. Other pole-order reasoning
can occur in the closure, which contains `EisRegularAt.of_poleLE`. The literature wrapper
for `SiegelEisensteinContinuation` supplies `PositivityTheory.RgEis.Sp.Hd.siegelEisensteinContinuation`
(`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:369–370`).
The upstream proof of that input and the eventual extraction of data by the two bundle readers
remain [Open].

**Remark (normalization).** The step from the archive's `zetaH` to the normalized
$Z^*$ of Gan–Qiu–Takeda (arXiv:1207.4709v3, Theorems 1.2(ii) and 1.3, §11.6)
is [Open]. The comparison requires matching the Satake, spectral parameter and Haar
measure conventions, including the local factor $d_v$ referred to in Lapid–Rallis,
p. 334, Remark 3. See Section 19.5. [GanQiuTakeda2014] [LapidRallis2005]

## 19.5 Unramified split doubling

**Motivation.** At a split unramified place the doubling integral contributes
two standard factors and an inverse normalization factor.

**Example.** Let $n=1$, $q=4$, $s=1/2$, and take trivial Satake parameter.
The prescribed product is $(1-4^{-1})^{-2}(1-4^{-2})=5/3$. In rank one with the
trivial character, the two valuation tails sum to $1+2\sum_{j\ge1}4^{-j}=5/3$.
In general $(1+X)/(1-X)=(1-X)^{-2}(1-X^2)$ with $X=q^{-(s+1/2)}$.
Rescaling Haar measure by two doubles the integral wherever it converges.
Thus the Haar normalization is essential. [Expository]

**Definition.** `UnramifiedDoublingGL` takes a characteristic-zero nonarchimedean
local field, Haar measure with volume one for the maximal compact, a representation
with Satake parameter $\alpha$, and a zonal coefficient. It asserts one real threshold
for each such input and integrability at every complex $s$ to its right. The integral
equals $L(\alpha,s+1/2)L(\alpha^{-1},s+1/2)$ times
$\prod_{i=1}^n(1-q^{-(2s+i)})$.
See `src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/PairwiseDisjointCell.lean:304–324`. [Lean]

| Polarity | Clause |
|---|---|
| Input | Normalized Haar measure and Satake and zonal conditions |
| Output | Existential threshold followed by universal complex parameter |
| Output | Integrability and the unramified product identity |

**Lemma (proof of the local identity).** The proof obtains a uniformizer, substitutes a spherical
function with equal double-coset sums and uses the generating-series radius to
choose the threshold. It returns to the zonal coefficient by swapping the coset sums,
then applies the coset integral theorem with volume one. The consumer `hasSum`
takes integrability and bi-invariance from the formula and evaluates it on the
antitone Cartan representatives.
See `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsCommensuratedKO.lean:125–161`
and `src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/PairwiseDisjointCell.lean:326–343`. [Lean, read]

**Lemma 19.6 (main-path producer and readers).** The literature layer supplies the closed theorem
`GlobalTheory.UnramDoublingProof.unramifiedDoublingGL` as `unramified_doubling_gl_of_literature O`
and assigns it to the fields `GeometricGaloisRepCompatibility.udbl`, `unramifiedDoublingGL` and
`unramifiedDoublingGL` of the three bundles of Lemma 19.5(2). The two readers of Lemma 19.5(5) pass `P.unramifiedDoublingGL` on
together with `P.doublingMethod`.

*Proof.* See `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:529–530`,
the assignments at `:655`, `:679` and `:741`, and the reader lines cited in Lemma 19.5(5). $\square$ [Lean, read]

**Comparison.** Gan–Qiu–Takeda call $L(s,\pi)$ “the standard L-function of $\pi$” in
Theorem 1.3. For unramified data they state that the local zeta integral equals
$L(s+1/2,\pi_v\times\chi_{V,v})/d_v(s,\chi_V)$, where $d_v$ is “the product of a number of
explicit Hecke L-factors (see [LR, P. 334, Remark 3])” (§11.6, p. 54). The Lean right-hand side
has this shape: $\prod_{i=1}^n(1-q^{-(2s+i)})$ is the reciprocal of a product of local zeta
factors, and $L(\alpha,s+1/2)L(\alpha^{-1},s+1/2)$ is the form a standard factor takes at a split
place. [GanQiuTakeda2014] [Expository]

**Remark (status).** Section 19.5.1 compares the split-place factor. [§19.6.5.1](#19651-the-lapidrallis-denominator-at-an-inert-place) reads Lapid–Rallis (22) and Remark 3 for the inert normalization in odd residue characteristic. What the
two readers of Lemma 19.5(5) do with the identity is [Open]. A further reader on the main path
is traced in Section 19.5.1.

### 19.5.1 The doubling normalizing factor at split places

**Motivation.** Gan–Qiu–Takeda divide the unramified doubling integral by
$L(s+1/2,\pi_v\times\chi_{V,v})$ and say that what is left is $1/d_v(s,\chi_V)$, a product of Hecke
$L$-factors that they do not write out (Section 19.5). The archive does write it out. Its local
zeta statement `LocalZetaOn` names a factor `LFun.dv`, and at split places a short algebraic lemma
turns it into the factor $\prod_{i=1}^n(1-q^{-(2s+i)})$ that `UnramifiedDoublingGL` produces. This
subsection reads that definition and lemma and checks the count of factors: a split place of a
unitary group of rank $n$ contributes exactly $n$ factors $\zeta_v(2s+i)$, $1\le i\le n$. [Expository]

**Example ($\mathrm{GL}_1$ by hand).** Let $n=1$, let $q$ be the residue cardinality, put
$X=q^{-(s+1/2)}$, and let the unramified character take the value $\alpha$ on a uniformizer. The
spherical section of Section 19.5 takes the value $X^{\lvert e\rvert}$ on $\varpi^e$, the zonal
coefficient is $\alpha^e$, and each coset $\varpi^e\mathcal O^\times$ has volume $1$. For
$\lvert\alpha X\rvert<1$ and $\lvert\alpha^{-1}X\rvert<1$,

$$\sum_{e\in\mathbb Z}\alpha^eX^{\lvert e\rvert}=\frac{1}{1-\alpha X}+\frac{\alpha^{-1}X}{1-\alpha^{-1}X}=\frac{1-X^2}{(1-\alpha X)(1-\alpha^{-1}X)}.$$

The numerator is $1-q^{-(2s+1)}=\zeta_v(2s+1)^{-1}$, so $d_v(s)=\zeta_v(2s+1)$: one factor for rank
one. With $q=4$, $s=1$ and $\alpha=2$ we get $X=1/8$ and the value $(63/64)/((3/4)(15/16))=7/5$.
With $\alpha=1$ the value is $9/7$, the number $(1+X)/(1-X)$ of Section 19.5. [Expository]

**Example ($\mathrm{GL}_2$, a check on the count).** For $n=2$, $q=4$, $s=1$ and Satake parameter
$(2,1/3)$, the predicted value is
$L(3/2,\alpha)L(3/2,\alpha^{-1})(1-4^{-3})(1-4^{-4})=1071/460$. Our script sums the Cartan
series $\sum_{e_1\ge e_2}\mathrm{vol}(Kt_eK)\,q^{-(1+s)(\lvert e_1\rvert+\lvert e_2\rvert)}\,\omega(t_e)$
with Macdonald's formula for $\omega$ over $\lvert e_i\rvert\le30$ in exact rational arithmetic. The
truncated sum differs from $1071/460$ by $1.5\cdot10^{-13}$. A normalizer with four factors
$\zeta_v(2s+i)$, $1\le i\le4$, would multiply the value by
$(1-4^{-5})(1-4^{-6})\approx0.9988$, far outside that error. The parameter $(3/2,5/7)$ gives
$11025/6292$ to within $10^{-22}$. Run directory `check/check_dv.py`. [Expository; computation]

**Definition (`LFun.dv`).** Let $E/F$ be a CM extension of number fields and $v$ a finite place of
$F$. The archive sets $\eta_v=1$ if $v$ splits in $E$ and $\eta_v=-1$ otherwise (`etaU`). The family
`etaFam E k` puts the single parameter $\eta_v^k$ at $v$ when $v$ is unramified in $E$ or $k$ is even,
and the empty multiset otherwise. Then

$$d_v(a,b;s)=\prod_{i=0}^{a-1}L_v\bigl(2s+a-i,\ \eta^{\,b+i}\bigr),\qquad L_v(t,\eta^k)=\bigl(1-\eta_v^k\,q_v^{-t}\bigr)^{-1}\ \text{or}\ 1.$$

In Lean, `dv E a b v s` is `∏ i ∈ Finset.range a, locL (etaFam E (b + i)) v (2 * s + a - i)`, where
`locL c w s` is `eulerFac (c w) (npow w (-s))` and `eulerFac B x` is $\prod_{\beta\in B}(1-\beta x)^{-1}$.
See `src/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean:16–18`,
`:106`, `:396`, `:404` and `:435–436`. [Lean, read]

Reindexing by $j=a-i$ gives $d_v(a,b;s)=\prod_{j=1}^{a}L_v(2s+j,\eta^{\,a+b-j})$. In the consumer
below, $a$ is the rank of the hermitian space and $b$ is fixed by `ResEta`: the Hecke character
$\chi$ restricts to $\eta^b$ on the ideles of $F$
(`src/Formalism/LocalToGlobal/BesselHermitianTheta/DefsReal.lean:91–92`). [Lean, read]

**Definition (`LocalZetaOn`).** For the host `D : D7` and a set $C$ of finite places of $F$,
`LocalZetaOn D C` says the following. Take a hermitian space $A$ of rank $r$ with a self-dual lattice
$L$, a Hecke character $\chi$ with `ResEta D χ b`, a place $v\in C$ at which $\chi$ is unramified
above $v$, a Haar measure $\mu$ on $G_v=U(A)(F_v)$ giving the lattice stabilizer volume $1$, a
complex $s$ with $\operatorname{Re}s>r$, a normalized spherical section $\varphi$ of the degenerate
principal series with character $\chi^{-1}$, and a bounded spherical coefficient $c$ with Satake
family `par`. Then $y\mapsto\varphi(\iota(y,1))c(y)$ is $\mu$-integrable and

$$\int_{G_v}\varphi(\iota(y,1))\,c(y)\,d\mu(y)=\frac{L_v^{\mathrm{tw}}(\mathrm{par},\chi;s+1/2)}{d_v(r,b;s)}\,c(1).$$

Here $L_v^{\mathrm{tw}}$ is `LFun.LvTw`: the product over the places $w\mid v$ of $E$ of
$\prod_{\beta\in\mathrm{par}(w)}(1-\beta\,\chi(w)^{-1}N w^{-(s+1/2)})^{-1}$.
See `src/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IntegrandSZero.lean:138–145`
and `src/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean:353–362`. [Lean, read]

| Polarity | Clause |
|---|---|
| Input | Self-dual lattice, Hecke character with $\chi\vert_{\mathbb A_F^\times}=\eta^b$, unramified at $v\in C$ |
| Input | Haar measure normalized on the lattice stabilizer, $\operatorname{Re}s>r$, spherical section and coefficient |
| Output | Integrability and the value $L_v^{\mathrm{tw}}(s+1/2)/d_v(r,b;s)$ times $c(1)$ |

**Lemma 19.5.1 (`LvTw_div_dv_split`).** Let $v$ split in $E$ as $w\ne w'$, with
$Nw=Nw'=q$, let $B(w')=B(w)^{-1}$ and $m(w)m(w')=1$, and put $\mu=m(w)$ and $X=q^{-(s+1/2)}$. Then

$$\frac{L_v^{\mathrm{tw}}(B,m;s+1/2)}{d_v(r,b;s)}=\prod_{\beta\in B(w)}\frac{1}{(1-\mu^{-1}\beta X)(1-\mu\beta^{-1}X)}\cdot\prod_{i=1}^{r}\bigl(1-q^{-(2s+i)}\bigr).$$

In particular $d_v(r,b;s)=\prod_{i=1}^r\zeta_v(2s+i)$ at a split place, whatever $b$ is.

*Proof.* The places above $v$ are exactly $w$ and $w'$, so $L_v^{\mathrm{tw}}$ is a product of two
local factors. In the $w'$ factor substitute $B(w')=B(w)^{-1}$, $m(w')^{-1}=\mu$ and
$Nw'^{-(s+1/2)}=X$; this gives the second product over $\beta\in B(w)$. In the $w$ factor
$m(w)^{-1}=\mu^{-1}$ gives the first. For $d_v$: $v$ splits, so $v$ is unramified in $E$ and
$\eta_v=1$; every factor of $d_v$ is $(1-q^{-(2s+r-i)})^{-1}$ with $0\le i<r$, independent of $b$.
Inverting and reindexing $i\mapsto r-i$ gives $\prod_{i=1}^r(1-q^{-(2s+i)})$. $\square$
The Lean proof does these steps in the same order (`hL`, `hr1`, `hr2`, `hd`, final rewrite). See
`src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LvTwDivDvSplit.lean:17–46`. [Lean, read]

**Lemma 19.5.2 (`localZetaOn_split`).** `UnramifiedDoublingGL` implies
`LocalZetaOn D C` for every host `D`, with $C$ the set of places split in $E$.

*Proof.* Fix the data of `LocalZetaOn` at a split $v$. Choose a place $w\mid v$ of $E$ and let
$w'$ be its conjugate. A split chart identifies $G_v$ with $\mathrm{GL}_r(E_w)$ and the coefficient
vector with a Satake vector of parameter $B=\mathrm{par}(w)$. The parameter at $w'$ is $B^{-1}$
(`eq_map_inv_of_isParamVec`), and $\chi(w)\chi(w')=1$ because $\chi$ restricts to a power of
$\eta$ and $\eta_v=1$. On a double coset $Kt_dK$ the section equals
$z^{\sum d_i}q^{-(r/2+s)\sum\lvert d_i\rvert}$ with $z=\chi(w)^{-1}$
(`sphericalSection_graph_splitPlace`). The theorem `zeta_sum_GL_complex`, which takes
`UnramifiedDoublingGL` as its first argument, sums the coset series to
$L(s+1/2,zB)L(s+1/2,(zB)^{-1})\prod_{i<r}(1-q^{-(2s+r-i)})\,c(1)$. Lemma 19.5.1 rewrites this value
as $L_v^{\mathrm{tw}}/d_v$. The coset sum is moved to $G_v$ along the chart, and the
integral over $G_v$ equals the coset sum because the stabilizer has volume $1$. $\square$
See `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedDoublingIntegralSplitPlaceAdelic.lean:35–101`;
the statement-level wrapper `GlobalTheory.T.unramifiedDoublingIntegral_splitPlace_adelic` is at
`src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedDoublingIntegralSplitPlaceAdelicStatement.lean:15–16`.
The statement of `zeta_sum_GL_complex` and its two calls to the hypothesis are at
`src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ZetaSumGLComplex.lean:18–19,96–97`.
Its power-series continuation, the section graph and the parameter bounds stay [Lean]. [Lean, read]

**Where it is used.** `heckeForm_of_doubling'` combines Lemma 19.5.2 with the inert-place
statement through `localZetaOn_all_of_split_inert` and obtains `LocalZetaOn D (fun _ => True)`. It
passes the result to `doubling_eulerProduct_farRight` and then to the Hecke inner-product formula
`heckeInnerProductFormula_of_doublingEuler`. Its doubling input is the interface
`DoublingMethodLocalZetaIntegrals` of Section 19.4. So $d_v$ is the local factor of the partial
normalizer $\prod_{v\notin S}d_v$ in the archive's Euler product for the doubling integral. A
variant `heckeForm_of_doubling₂` with the full `DoublingMethod` has the same body and is not in
the export. See
`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/HeckeFormOfDoubling.lean:16–25`
and `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeckeFormOfDoubling.lean:29–36,47–56`. [Lean, read]

**Comparison with the literature.** C. Li's survey of the unitary theta correspondence states the
unramified identity in the form used here. For $G=U(W)$ with $W$ of dimension $2n$ and $\chi$ with
$\chi\vert_{\mathbb A^\times}=\eta^m$, the unramified local zeta integral is
$L(s+1/2,\pi_v\times\chi_v)/b_{2n,v}(s)$, where $b_{k,v}(s)=\prod_{i=1}^{k}L(2s+i,\eta_v^{k-i})$
“is a product of Hecke L-factors” [Li2024, §2.4, p. 6]. Li cites Harris–Kudla–Sweet,
Lapid–Rallis and Yamana for the doubling $L$-factor. With $a=k$ the archive's reindexed
$d_v(a,b;s)=\prod_{j=1}^aL_v(2s+j,\eta^{a+b-j})$ has the same $L$-values and characters when $b$ is
even. At a split place both are $\prod_{j=1}^{k}\zeta_v(2s+j)$, and this is what Lemma 19.5.1 and
the two examples check. Gan–Qiu–Takeda refer the same factor to [LapidRallis2005, Remark 3, p. 334]
(§11.6, p. 54). [Paper] [Li2024] [GanQiuTakeda2014]

**Remark (Lean correspondence and status).**
1. The split-place comparison asked for in Section 19.5 is closed. The archive's own `dv`, the
algebra of Lemma 19.5.1, Li's restatement, and the $\mathrm{GL}_1$ and $\mathrm{GL}_2$ examples
give the same $n$ factors $\zeta_v(2s+i)$. The comparison is with Li's restatement, not with Lapid–Rallis's own page. [Lean, read] [Paper]
2. At a nonsplit place, Harris–Kudla–Sweet (6.16), p. 970, defines the local
factor $b_n(s,\chi)=\prod_{r=0}^{n-1}L(2s+n-r,\chi^\circ\varepsilon_{E/F}^{\,r})$,
where $\chi^\circ=\chi\vert_{F_v^\times}$ is the restriction to the base field. It is the
denominator of the spherical intertwining scalar in (6.14), and (6.17)
uses its reciprocal for an unramified Whittaker integral. With $n=a$,
$\varepsilon_{E/F}=\eta_v$ and $\chi^\circ=\eta_v^b$, its terms match
those of $d_v(a,b;s)=\prod_{i=0}^{a-1}L_v(2s+a-i,\eta^{b+i})$ term by term,
including odd $b$ (whereas Li's $b_{k,v}(s)$ specializes to $\chi^\circ=\varepsilon_{E/F}^k$).
At split places the archive, HKS and Li all reduce to the zeta factors
$\prod_{i=1}^a\zeta_v(2s+i)$ of Lemma 19.5.1. Globally, the archive's
partial normalizer `LFun.dSfun` in `EulerRight` / `HeckeForm` is the finite-away
product $\prod_{v\notin S}d_v(a,b;s)$ of these local factors outside the finite
set $S$ (with archimedean places handled separately in the local integrals),
so the HKS identity accounts for every unramified local factor in the global
product. Lapid–Rallis Proposition 3, (22), and p. 334 Remark 3 identify the spherical doubling denominator with this factor at every inert place in their odd-residue-characteristic range, including odd $b$. The comparison of induction, twists and Haar normalizations is in [§19.6.5.1](#19651-the-lapidrallis-denominator-at-an-inert-place).
[Paper] [HarrisKudlaSweet1996](../sources/SOURCES.md#chapter-19-split-place-dv)
3. Export closure. We traversed the pinned five-root export (1,080,769,494 records) from the
single root `riemannHypothesis`. The traversal reaches `UnramifiedDoublingGL`, its `hasSum`,
`LFun.dv`, `LocalZetaOn`, `LvTw_div_dv_split`, `zeta_sum_GL_complex` and `localZetaOn_split`. One
recorded path is `riemannHypothesis` ← `rhOfAll` ← `allChi` ← `everyCharacter` ←
`every_character_of_literature_of_vWin` ← `every_character_of_theta_integrals_local_matching` ←
`nonempty_hyps_definite_side_of_closed_bound` ← `functionalsSeparate_of_howeUnram_of_siegelWeil` ←
`real_functionals_separate_of_hypothesis` ← `twist_core_surjective` ← … ←
`heckeForm_of_doubling'` ← `unramifiedDoublingIntegral_splitPlace_adelic` ← `localZetaOn_split`.
So the split-place identity and its $d_v$ lie inside the `riemannHypothesis` closure. This also
locates a reader of the bundle field of Lemma 19.6 besides the two readers of Lemma 19.5(5):
`real_functionals_separate_of_hypothesis` passes `P.unramifiedDoublingGL` on
(`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/RealFunctionalsSeparateOfHypothesis.lean:27`). This is a
computation on the export, not a kernel replay. [Lean, computation]

## 19.6 Convergent Rallis inner product

**Motivation.** The formula translates a pairing of lifts into a special value
of a doubling integral.

**Example.** The archive's rank pair $(5,9)$ with target signature $(8,1)$ has
Witt index at most $1$, so $5+1<9\le10$. At rank pair $(5,6)$ with Witt index
$1$, the strict convergence test fails even though $5<6\le10$.
See `src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/LowerLiftsZeroOfWittIdxEqZero.lean:89–95`. [Lean, read]

**Definition.** `RallisInnerProductConvergent` requires $a<b\le2a$ and
Witt index zero or $a+r_B<b$. It takes compatible ordinary and doubled Weil data,
majorant, covolume and Cartan data, cusp forms and lower-lift vanishing, and a
$K$-finite doubled vector made from the two theta inputs. For each pair it asserts
convergence, square-integrability and `ZetaValueAt` with value the Petersson
pairing divided by the target quotient volume.
See `src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/LowerLiftsZeroOfWittIdxEqZero.lean:22–32`
and `src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/LowerLiftsZeroOfWittIdxEqZero.lean:41–59`. [Lean]

| Polarity | Clause |
|---|---|
| Input | Convergent range, compatible Schwartz data and lower-lift vanishing |
| Output | Convergence and square-integrability of both lifts |
| Output | Volume-normalized pairing as the doubling zeta value |

**Lemma 19.7 (`rallis_of_dm`).** `DM`, `SiegelWeilUnitaryConvergent` and `WeilThetaConvergence`
imply `RallisInnerProductConvergent`.

*Proof.* `rallis_of_dm` obtains the value of the doubled Eisenstein section and
passes it to the holomorphic zeta-value argument. Seesaw Fubini proves the two
integrability assertions and rewrites the paired lift integral. The kernel product
identity cancels the determinant character with its inverse, and quotient averaging
gives the volume factor. The proof introduces the lower-lift premise as `_hLow`
and closes this convergent deduction without using it. By Lemma 19.5(4) it also leaves the
middle conjunct of `DM` unread.
See `src/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/RallisDM.lean:24–110`. $\square$ [Lean, read]

**Lemma 19.8 (where the formula goes).** The literature layer defines
`rallis_inner_product_convergent_of_literature O` as `rallis_of_dm` applied to the doubling,
Siegel–Weil and theta-convergence inputs above. It assigns the result to the field
`rallisInnerProductConvergent` of `published_results_first O : ThetaLocalInputs`, which is passed
as `F` to `every_character_of_theta_integrals_local_matching` and then to
`nonempty_hyps_definite_side_of_closed_bound`. That proof reads `F.siegelSetUnitary` and
`F.howeDualityReal` by name, and passes `F` whole to further lemmas. The source spelling search finds no projection of the field `.rallisInnerProductConvergent`.

*Proof.* See `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:485–486`,
the assignment at `:739`, the call at `:811`, and
`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SiegelEisensteinSecondTermHypotheses.lean:44–74`.
The field is declared at
`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/BernsteinUnitaryProductIrreducible.lean:18`.
In the source search the only dotted occurrence is the theorem name
`UpperTheory.Lit.rallisInnerProductConvergent` of Section 19.4. $\square$ [Lean, read]

**Comparison.** Gan–Qiu–Takeda Theorem 1.3(i) uses the phrase “is cuspidal” for the first-occurrence
lift under lower-lift vanishing, and expresses the pairing via the
value of the product of a standard factor and normalized doubling integral. The
Lean interface specializes to the convergent side and states the zeta value before
this factorization. Theorem 1.2(ii) in the second term range compares Laurent
coefficients modulo the image of an Eisenstein residue. The rank $(5,6)$ example
exhibits the boundary that prevents simply extending the convergent proof across it.
[GanQiuTakeda2014]

### From a pairing of theta lifts to a nonvanishing test

**Motivation.** A pairing of theta lifts can be evaluated through a doubling
zeta family. On the diagonal the pairing measures the size of one lift.
The analytic difficulty is that computing the pairing integrates over the
target quotient, whereas each lift is already an integral over the source.

**Example.** On $\mathbb C^2$ put $T(z_1,z_2)=z_1+z_2$ and
$Q(z,w)=Tz\,\overline{Tw}/2$. The form has matrix
$\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}$ and radical $\ker T$.
The nonzero vector $(1,-1)$ has $Q(z,z)=0$. The vector $(1,i)$ has image
$1+i$ of squared norm $2$ and gives $Q(z,z)=1$. For the coordinate vectors
$e_1,e_2$, the mixed value $Q(e_1,e_2)=1/2$ forces both images to be
nonzero. The diagonal test uses strict positivity because its possible
values are nonnegative reals. A mixed value can be complex, as
$Q(e_1,ie_2)=-i/2$ shows. This finite computation illustrates the
inference from a norm identity. [Expository]

**Definition.** Let $X$ and $Y$ be the left quotients of the adelic
groups of $A$ and $B$ by their rational points. Their quotient measures
$\mu$ and $\nu_Y$ are induced from the archive's $m$ and $m_H$. Write $K_\Phi(g,h)$
for the ordinary theta kernel and
$T_{\Phi,f}(h)=\int_X K_\Phi(g,h)\overline{f(g)}\,d\mu(g)$
for its lift. The Petersson pairing is linear in slot one:
$\langle P,Q\rangle_Y=\int_Y P\overline Q\,d\nu_Y$.
The archive's zeta-value assertion combines a certificate for the zeta
family with a continuation and a Laurent constant at the indicated
point. The convergent proof obtains a holomorphic value there. [Lean]

**Lemma (exchange of integrals).** Let $X_1,X_2,Y$ be $\sigma$-finite
measure spaces, with measures $\mu_1,\mu_2,\nu_Y$. Take jointly
measurable kernels $k_j(x,y)$ and measurable weights $u_j(x)$. Suppose
the integrals defining $T_j(y)=\int_{X_j} k_j(x,y)u_j(x)\,d\mu_j(x)$
are absolutely convergent for every $y$. Suppose also that
$\int_Y |k_j(x,y)|^2\,d\nu_Y(y)\le N_j(x)^2$ and
$M_j=\int_{X_j}N_j(x)|u_j(x)|\,d\mu_j(x)<\infty$, using extended
nonnegative integrals. Then $T_j\in L^2(Y)$ and
$\langle T_1,T_2\rangle_Y=\int_{X_1\times X_2}\langle k_1(x_1,-),k_2(x_2,-)\rangle_Y u_1(x_1)\overline{u_2(x_2)}\,d(\mu_1\otimes\mu_2)$.
On the right the weighted integrand is zero when a weight vanishes.
The slice pairing exists almost everywhere on the remaining set. In
the automorphic application all slices are in $L^2$. [Lean, read]

*Proof.* Put $a_j=|k_j|$, $b_j=|u_j|$ and let $n_j(x)$ be the
$L^2$ size of the slice $a_j(x,-)$, allowing $+\infty$. Tonelli makes
$n_j$ measurable and the slice bound gives $n_j\le N_j$. Expand the
product of the two absolute source integrals into a product-measure
integral. Tonelli moves its target integral inside. For each source
pair, Cauchy–Schwarz bounds the target integral of $a_1a_2$ by
$n_1n_2$. With the weights included, the absolute triple integral is
therefore bounded by
$(\int_{X_1} n_1 b_1\,d\mu_1)(\int_{X_2} n_2 b_2\,d\mu_2)\le M_1M_2$.
With both slots equal, the integral triangle inequality bounds
$\int_Y|T_j|^2$ by this same estimate with bound $M_j^2$.
Joint measurability supplies measurability of the parameter integral.
For the mixed pairing, conjugation commutes with integration and the
product of the two source integrals is the integral of
$k_1(x_1,y)u_1(x_1)\overline{k_2(x_2,y)u_2(x_2)}$ over the source pair.
The absolute bound permits Fubini. Extracting the weights from the
target integral gives the stated pairing. $\square$ [Lean, read]

**Proof on the quotients.** In the seesaw proof the kernels descend
by rational left invariance in both variables. To obtain measurable
functions, the proof replaces arbitrary quotient representatives by
a measurable section and uses joint continuity. At each fixed target
point, source moderate growth bounds the kernel by a power of the
quotient height $H_X$. The product of that power with the absolute value
of a rapidly decreasing source weight is integrable, so the lift
converges at every target point. A separate moderate-growth assumption
on the diagonal kernel pairing gives
$\int_Y |K(g,h)|^2\,d\nu_Y(h)\le cH_X(g)^a$ with $c\ge0$. The archive
takes $N(g)=1+cH_X(g)^a$, using $t\le(1+t)^2$ for $t\ge0$.
Weighted height integrability gives $\int_X N|u|<\infty$. The abstract
lemma supplies both $L^2$ assertions and the pairing. Rational
invariance in the target variable passes under the lift integral.
[Lean, read]

**Proof of the pairing-to-value step.** The convergent producer calls
the seesaw proof with the two ordinary theta kernels and
$u_j=\overline{f_j}$. The compatibility clause expresses the product
$K_1(g_1,h)\overline{K_2(g_2,h)}$ as the doubled kernel at the embedded
pair times $\chi_B(\det g_2)$. Integrating in $h$ replaces the doubled
kernel by its mean times the target volume $V=\nu_Y(Y)>0$. In the
remaining source integral the weight is
$\overline{f_1(g_1)}f_2(g_2)$, and the determinant factor equals the
inverse of the input character in the doubling integral at $\chi_B^{-1}$.
The seesaw identity thus identifies the pairing divided by $V$ with
the doubling integral of that mean. The analytic input identifies the
latter integral with the holomorphic value of the family of the flat
section from $\delta(A,B,\Phi_1,\Phi_2)$ at $s_0=\mathrm{sZero}(A,B)$.
Substitution gives the zeta-value assertion with scalar
$V^{-1}\langle T_{\Phi_1,f_1},T_{\Phi_2,f_2}\rangle_Y$.
The hypotheses are those of §19.6, including cusp membership in the
specified irreducible cuspidal subrepresentation and $K$-finiteness
of the doubled vector. The producer introduces the lower-lift
vanishing premise as an unused parameter. [Lean, read]

**Remark (the conditional use of the formula).** For an admissible
diagonal choice, the actual zeta value $c$ is a nonnegative real and
$c=\|T_{\Phi,f}\|_2^2/V$. Thus $c\ne0$, $c>0$, and nonzero lift as an
$L^2$ class are equivalent. One such choice gives a nonzero vector in
the span of the lifts. A nonzero mixed value also forces both classes
to be nonzero. As the kernel vector $(1,-1)$ in the finite example
shows, a nonzero source vector $f$ does not by itself guarantee a
nonzero lift: to use either implication one needs independent
evidence that the indicated value $c$ is nonzero. Gan–Qiu–Takeda, Theorem
1.3(i)–(ii), distinguishes the value of the product from evaluation of
its factors under the stated holomorphy condition. Theorem 1.4 gives
the local–global criterion under additional hypotheses; its dimension
window $(n+\epsilon_0)<m\le 2(n+\epsilon_0)$ ($a<b\le 2a$ in the unitary
case $\epsilon_0=0$) matches the bundle statement above rather than the
$b>2a$ low-weight route below. [Expository]
[GanQiuTakeda2014, pp. 6–7] [Paper]

**Bundle use in the main assembly.** The two assembly calls in Lemma 19.8
(`every_character_of_theta_integrals_local_matching` and
`nonempty_hyps_definite_side_of_closed_bound`) forward
`F : GlobalTheory.FunPr.ThetaLocalInputs` as a whole bundle without
projecting `.rallisInnerProductConvergent`; those two local bodies
alone do not exclude extraction of the field further down. [Lean, read]
In an author-level single-root traversal of the pinned five-root export
(1,080,769,494 records), the constructor of
`GlobalTheory.FunPr.ThetaLocalInputs`, `published_results_first`, and
the theorem `rallis_of_dm` that fills the Rallis slot are reported
reachable from `riemannHypothesis`, whereas the named field projection
is absent from the export, there are zero primitive projections of
field index $11$ (counting from zero), and the structure recursor is
unreachable from this root. The export check is framed to distinguish
producing the field from extracting it by projection or positional
elimination, but that global export scan has not been independently
verified and cannot be certified here as an audited global negative;
whether any reachable path extracts the field remains [Open].
[Expository; author export calculation, unverified] [Open]

**The convergent pairing actually used.** The same export reaches a
different route through `adelC_of_siegelWeil_of_doubling_alt`. That
proof passes cusp decay, the unitary Weil–Siegel formula, and the
Eisenstein continuation to `innerProductFormula_of_hypotheses` via
its statement wrapper. The latter supplies
`SphericalVolumeLift.Convergent D` to the definite inner-product
proof. This is a separate quantified assertion. Its source rank is
$a$, its target rank is $a+t$, and it requires $a<t$ and Witt index
zero or less than $t$. In particular, the target rank here is
strictly greater than $2a$, so its rank range $b>2a$ is disjoint from
the $a<b\le 2a$ range of the bundle field `RallisInnerProductConvergent`
and neither proposition substitutes for the other. For an admissible kernel pair with
coefficient $c(g)$ and two source cusp forms, it gives convergence
and $L^2$ membership of the lifts, absolute integrability of
$c(g)\overline{\langle r(g)f_1,f_2\rangle_X}$ on the source adelic
group, and the identity
$\langle T_1,T_2\rangle_Y=V\int c(g)\overline{\langle r(g)f_1,f_2\rangle_X}\,dm(g)$,
where $r(g)$ denotes right translation. The producer splits on the
kernel orientation. For the direct orientation it applies the
conjugate-orientation lemma as supplied. For the swapped orientation
it first converts the kernel-pair certificate, keeping the kernels
and coefficient in the conclusion. [Lean, read]

**Proof of the definite consumer.** For each admissible lift datum,
`innerProductFormulaC_of_convergent` obtains a definite target of
Witt index zero and the rank and Cartan hypotheses from the parameter
choice. In its notation the source is $W_c$ and the target is $V_c$.
The two polynomial data give Fock vectors $\phi_1,\phi_2$, and the
lowest-type inputs give cusp forms $F_1,F_2$. The Weil data and a
covolume-one model give a kernel-pair certificate in the swapped
orientation, with coefficient the Weil pairing
$c(g)=\langle\omega(1,g)\phi_1,\phi_2\rangle$. Applying the convergent
assertion gives the two lift certificates, integrability, and the
pairing identity. [Lean, read]

The source fundamental-domain formula identifies the quotient lifts
with the two lifts called `upLift` and replaces the translated cusp
pairing by its fundamental-domain expression. Call the resulting
integrand $Z(g)$. Its continuity follows from the coefficient and
Petersson continuity inputs. Right invariance under principal level
follows because the level subgroup fixes the first Fock vector and
the translated Petersson coefficient is right invariant there. The
adelic integration supplier then gives absolute integrability of
the sum over the level coset representatives $x$ integrated over the
real variable $b$, together with equality of that integral and
$\int Z\,dm$. Finally the target fundamental-domain formula identifies
the target quotient volume with the measure of the domain
$\mathcal F$ and the Petersson pairing with its integral on that
domain. These substitutions yield
$\langle T_1,T_2\rangle_{\mathcal F}=\nu(\mathcal F)\int\sum_x Z(\mathrm{pt}(x,b))\,d(\prod_\rho m_\rho)(b)$.
The consumer also transfers pointwise source integrability for the
first lift and integrability of the product on the target domain.
These are the other two integrability clauses of `InnerProductFormulaC`.
The adelic scalar proof receives this identity alongside separate
coefficient, level, and Euler-product inputs. The read proof gives
an inner-product identity at this step. [Lean, read]

**Source locations.** Archive [A2], SHA-256 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc.

- The lift and range are in `src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/LowerLiftsZeroOfWittIdxEqZero.lean:22–32,41–59`. The zeta and continuation definitions are in `src/Development/AbelianVarietyTheory/Definitions/Foundations/EisValueAtIffEisPoleLE.lean:63–88` and `src/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean:226`.
- The abstract proof and its bridge are in `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralKernelLiftsFubiniSigmaFinite.lean:10–153` and `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralKernelLiftsFubiniSigmaFiniteStatement.lean:7–18`.
- The quotient preparation and final substitution are in `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeesawFubiniTwoLiftsModerateGrowthKernels.lean:21–134` and `src/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/RallisDM.lean:24–110`. The holomorphic zeta-value supplier (`src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingZetaValueAtEisensteinHolomorphicPoint.lean:102`), the pointwise and diagonal kernel moderate-growth producers, and the weighted quotient-height integrability supplier are [Lean] here.
- The export checks the field in `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/BernsteinUnitaryProductIrreducible.lean:6–19`. The distinct main-path use is in `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/FinitenessInputsRealData.lean:13–27,38–39` (via `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwistedThetaLiftInnerProductFormulaOfPublishedStatement.lean:26–27` and `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwistedThetaLiftInnerProductFormulaOfHyp.lean:29–31`).
- The consumed assertion and its orientation proof are in `src/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SphericalVolumeLift.lean:64–91` and `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RallisInnerProductConvergentOfWeilSiegelFormula.lean:23–32` (statement wrapper `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RallisInnerProductConvergentOfWeilSiegelFormulaStatement.lean:20–22`). The analytic orientation supplier and the kernel conversion are read in [§19.6.1](#1961-conjugate-orientations-in-the-absolutely-convergent-range).
- The definite consumer and its output are in `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaInnerProductFormulaDefiniteOfRallisConverge.lean:41–116` (statement wrapper `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaInnerProductFormulaDefiniteOfRallisConvergeStatement.lean:14–15`) and `src/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/RealLowestKTypeCoeffSquareIntegrable.lean:91–96,105–121`. The Fock-data, level and adelic integration suppliers are [Lean] here.

The published §19.6 exposition has a distinct-source review of its five scoped claims. Lean kernel replay, independent verification of the global export-reader check, and the second-term identity remain [Open]. [Source record](../sources/SOURCES.md#chapter-19-convergent-rallis-pairing)

### 19.6.1 Conjugate orientations in the absolutely convergent range

**Motivation.** Section 19.6 exchanges the integrations in a pairing of
theta lifts. For the low-weight consumer, the resulting pairing still has
to be identified with a convergent doubling integral. There is also a
choice of model. The analytic calculation starts with a Weil action on the
ordered pair $(A,B)$, where $A$ is the source. The definite consumer uses a
Weil action on $(B,A)$. The Boolean $o$ in
`SphericalVolumeLift.Convergent` lets the same statement accept either
description of $K_1,K_2,c$. Passing from the exchanged description to the
source-first description requires transporting the Weil action, its Fock
vectors and the measure used to form its coefficients.

**Examples.** Write $a=\operatorname{rank} A$ and
$b=\operatorname{rank} B=a+t$. Under $a<t$, the doubled source rank $2a$
lies strictly below $b$, placing `SphericalZero.sZero`,
$s_0=(b-a)/2=t/2$, inside the doubling half-plane
$\operatorname{Re}s>a/2$ with positive margin
$s_0-a/2=(b-2a)/2=(t-a)/2>0$. The smallest positive integer example is
$(a,t,b)=(1,2,3)$, where $s_0=1>a/2=1/2$ and $s_0-a/2=1/2>0$. The rank
inequality alone determines the window; for the analytic application one
takes, for instance, a target of Witt index zero and imposes the data
below. At $(a,t,b)=(1,1,2)$ the point sits on the boundary $s_0=a/2=1/2$
($s_0-a/2=0$) and belongs to the bundle window $a<b\leq 2a$ of §19.6,
which is disjoint from $b>2a$.

For a finite model of the change of variables, put
$X=\mathbb Z[i]/3\mathbb Z[i]$ and let $L=\{0,1,2\}$ be its real residue
subgroup. The imaginary residues $F=\{0,i,2i\}$ give one representative per
coset of $L$. Give each point of $X$ mass $1/3$, so that $F$ has mass one.
Model the adjoint by $e(z)=(1+i)\overline z$, with inverse
$e^{-1}(y)=\overline{y/(1+i)}=((1+i)/2)\overline y$ on $\mathbb Q(i)$. Both
maps descend to bijections on $X$ since $(1+i)(2-2i)=4\equiv 1\pmod 3$.
Then $e(L)$ is generated by $1+i$, and $e(F)=\{0,1-i,2-2i\}$ is generated
by $1-i$; its mass for the pushforward measure $e_*\mu$ is again one.
Choose $x$ and $\Phi$ on $F$ with $x(0)=1+i$, $x(i)=2-i$, $\Phi(0)=1$ and
$\Phi(i)=i$, and both zero at $2i$, extended to $X$ along cosets. Their
coefficient on $F$ is $((1+i)+(2-i)(-i))/3=-i/3$. Under the conjugate
pullback $(Jf)(y)=\overline{f(e^{-1}y)}$, one has $(Jx)(0)=1-i$,
$(Jx)(1-i)=2+i$, $(J\Phi)(0)=1$ and $(J\Phi)(1-i)=-i$, so the transformed
coefficient on $e(F)$ is $((1-i)+(2+i)i)/3=i/3=\overline{-i/3}$, while
conjugating $(Jx)(0)=1-i$ recovers the original kernel value $x(0)=1+i$.
The finite calculation models the measure pushforward, covolume
preservation and the two conjugations. [Expository]

**Definitions.** Put $G=U(A)(\mathbb A)$, $H=U(B)(\mathbb A)$ and write
$[G]$ and $[H]$ for their automorphic quotients. Let $m,m_H$ be Haar
measures on the groups, with $m_{[G]},m_{[H]}$ the induced quotient
measures and $V=\operatorname{vol}([H])$ their real target quotient volume
(`volQ B`). Use Petersson pairings linear in the first argument. The lift
`SphericalVolumeLift.lift` integrates $K(g,h)\overline{f(g)}$ on $[G]$. Its
convergence certificate `LiftConv` requires source integrability for every
$h$ and a lift in $L^2([H])$ with rational left invariance.

The two witnesses for `IsKernelPair` have the following form. Write
$\Theta_\omega(g,h;\Phi)$ for evaluation at zero of $\omega(g,h)\Phi$, with
arguments in the order of the given Weil model, and let
$\langle\ ,\ \rangle_F$ denote the coefficient integral on an additive
fundamental domain $F$ of covolume one.

| $o$ | Weil model and kernel | Weil coefficient |
|---|---|---|
| `true` | $(B,A)$ and $K_j(g,h)=\Theta_\omega(h,g;\Phi_j)$ | $\langle\omega(1,g)\Phi_1,\Phi_2\rangle_F=c(g)$ |
| `false` | $(A,B)$ and $K_j(g,h)=\overline{\Theta_\omega(g,h;\Phi_j)}$ | $\langle\omega(g,1)\Phi_1,\Phi_2\rangle_F=\overline{c(g)}$ |

The source-first calculation uses `up`, the integral of
$\Theta_\omega(g,h;\Phi)u(g)$ on $[G]$. Its `UpConv` certificate has the
corresponding pointwise and automorphic $L^2$ clauses. Write
$w(g)=\langle\omega(g,1)\Phi_1,\Phi_2\rangle_F$ for `wcoef` and
$r(g)=\langle R(g)u_1,u_2\rangle_{[G]}$ for `rcoef`, with $R(g)$ right
translation. In `integrand` the factor multiplying $w(g)r(g)$ is the adelic
height raised to $s-s_0$; at $s=s_0$ it simplifies to one
(`integrand_sZero`). The `Pair` structure bundles `HidaSetting`, a majorant
frame $a\in\operatorname{GL}_a(\mathbb A_E)$ and its Cartan normalization,
the oriented Weil datum on $(A,B)$, and the covolume-one coefficient
measure and domain. Here `HidaSetting` records $1\le a$, $1\le t$,
$b=a+t$, the infinite place family, source signature and Cartan frame, and
Cartan involutions on $A$ and $B$ compatible with the source frame.
[Lean, read]

**Lemma 19.6.1 (pairing in both orientations).** Assume `CuspRapidDecay`,
`WeilSiegelFormulaUnitary` and `SiegelEisensteinContinuation`. Take
`HidaSetting` as above with $a<t$ and either
$\operatorname{wittIndex}(B)=0$ or $\operatorname{wittIndex}(B)<t$. Let
$f_1,f_2$ belong to the archimedean compact-finite cusp space `A0` and take
an `IsKernelPair` certificate in either orientation $o\in\{\mathrm{true},\mathrm{false}\}$,
with the two extra vector predicates everywhere `True`. Then both lifts
$T_j$ satisfy `LiftConv`, the function
$g\mapsto c(g)\overline{\langle R(g)f_1,f_2\rangle_{[G]}}$ is integrable
for $m$, and
$\langle T_1,T_2\rangle_{[H]}=V\int_G c(g)\overline{\langle R(g)f_1,f_2\rangle_{[G]}}\,dm(g)$.
This supplies `SphericalVolumeLift.Convergent D`. [Lean, read]

**Proof.**

1. **Transport the exchanged certificate.** In the `true` branch
   (`ThetaKernelPairFlipConjugate.lean:29–143`), let $e$ (`adjO A B`) be
   the Hermitian adjoint from the mixed model for $(B,A)$ to that for
   $(A,B)$, with inverse $e^{-1}$ (`adjO B A`). For the standard additive
   character, `hermitianAdjoint_laws_standardCharacter` makes $e$ an
   additive homeomorphism carrying the rational lattice bijectively onto
   its counterpart. Define $(J\Phi)(y)=\overline{\Phi(e^{-1}y)}$ (`dag`).
   Calling `ExistsConjWeilDatumExchangedPair.lean:122` produces a
   source-first Weil datum $\omega'$ on $(A,B)$ with characters
   $(\chi_A,\chi_B)$ satisfying $\omega'(g,h)J\Phi=J(\omega(h,g)\Phi)$. For
   Fock preservation (`fock_dag`), `FockVectorsConjAdjointPullbackBijection.lean:77–129`
   transports directional derivatives through $J$ via `dRho_dag` and flips
   the sign of the Cartan complex structure in `cdag_cplx` so that
   $\overline i=-i$ cancels in `annih_dag`, moving a single annihilation
   operator across $J$ along the transformed direction `cdag`. Every
   intermediate vector remains a theta function (`annih_theta`,
   `foldr_theta`), and list induction (`foldr_dag`) moves any word of
   length $N$ across $J$ without changing its length, preserving the
   annihilation bound on $J\Phi_j$.

   Put $\mu'=e_*\mu$ and $F'=(e^{-1})^{-1}(F)=e(F)$ (`coef_dag`). Lattice
   equivariance transports the additive fundamental-domain property,
   pushforward preserves additive Haar measure, and
   $\mu'(F')=\mu(F)=1$. Changing variables along $e$ yields
   $\int_{F'} Jx\,\overline{J\Phi_2}\,d\mu'=\overline{\int_F x\,\overline{\Phi_2}\,d\mu}$,
   giving $\overline{c(g)}$ for $x=\omega(1,g)\Phi_1$. Since
   $e^{-1}(0)=0$, evaluating at zero gives
   $\overline{\Theta_{\omega'}(g,h;J\Phi_j)}=\Theta_\omega(h,g;\Phi_j)=K_j(g,h)$.
   Together these assemble the `false` certificate for the same
   $K_1,K_2,c$; a supplied `false` certificate enters Step 2 directly
   (`convergent_both_orientations`). [Lean, read]

2. **Normalize the majorant and form the doubled section.** At each
   infinite place $\tau$, let $G_\tau$ be the Gram matrix, $s_{A,\tau}$ the
   Cartan involution and $M_\tau$ the component of the adelic majorant
   frame $a$ (`ExistsAdelicMajorantFrameForCartanInvolutions.lean:24–36`).
   Here `exists_isMaj_frameInv_eq` gives
   $s_{A,\tau}=M_\tau M_\tau^{\mathrm H}G_\tau$, and `isMaj_iff` makes
   $M_\tau^{\mathrm H}G_\tau M_\tau$ diagonal with entries $\pm1$, whence
   $M_\tau^{\mathrm H}(G_\tau s_{A,\tau})M_\tau=(M_\tau^{\mathrm H}G_\tau M_\tau)^2=I$,
   completing `Pair`.

   Inside `UnitaryThetaInnerProductFormulaConvergentRange.lean:36–55`, the
   unconditional supplier `weilRepresentationUnitaryPair`
   (`ImportsBis.lean:8–11`) feeds `exists_weilDatum_hermitianSpaceDoubled`
   to produce a doubled Weil datum on $(A\oplus(-A),B)$ with trivial source
   character and target character $\chi_B$. Form the doubled vector
   $\delta(x_L,x_R)=\Phi_1(x_L)\overline{\Phi_2(-x_R)}$. For the doubling
   embedding $\iota$, `doublingMap_thetaIdentity_any_weilData` gives
   $\Theta_{\mathrm{dbl}}(\iota(g_1,g_2),h;\delta)=\Theta_\omega(g_1,h;\Phi_1)\overline{\Theta_\omega(g_2,h;\Phi_2)}\chi_B(\det g_2)^{-1}$.
   Averaging $\omega_{\mathrm{dbl}}(g,1)\delta$ along $(w,-w)$ over the
   covolume-one domain defines the Siegel–Weil section $S_\delta$
   (`swSec`), whose restriction $S_\delta(\iota(g,1))=w(g)$ is supplied by
   `siegelWeilSection_doubling_eq_matrixCoefficient`. Compact finiteness of
   $\delta$ (`doublingVector_fockPair_isCompactFinite`) and the majorant
   frame place $S_\delta$ in the degenerate principal series at $s_0$ with
   character $\chi_B^{-1}$
   (`doublingSiegelWeilSection_mem_degeneratePrincipalSeries`), while
   self-duality of `frameLat A` (`isSelfDualC_frameLat`) yields the adelic
   Iwasawa decomposition (`adelicIwasawa_doubledGroup_selfDualLattice`).
   [Lean, read]

3. **Use the basic identity at the convergent point.** From $b=a+t$ and
   $a<t$ (`UnitaryThetaInnerProductFormulaConvergentRange.lean:45–103`),
   one has $2a<b$, $s_0=(b-a)/2=t/2>a/2$ (margin
   $s_0-a/2=(b-2a)/2>0$), and either $\operatorname{wittIndex}(B)=0$ or
   $a+\operatorname{wittIndex}(B)<b$. In this convergent Weil range,
   `thetaIntegral_eq_siegelEisenstein_of_weilRange` applies
   `WeilSiegelFormulaUnitary` to identify the target quotient average
   (`thetaMean`) of the doubled theta kernel directly with the convergent
   Eisenstein value $E(S_\delta)$ at $s_0$, with no second-term regularized
   residue step.

   Next, `doublingBasicIdentity_flatSection_cuspForms` applies
   `SiegelEisensteinContinuation` and `CuspRapidDecay` at character
   $\chi_B^{-1}$ (a Hecke character since $\chi_B$ is) to the conjugated
   cusp forms $\overline{u_1},\overline{u_2}\in\mathrm{A0}$
   (`cuspFormsArchimedeanKFinite_star_comp_mem`), with $s_0$ serving as
   both the flat-section base point and the evaluation point in
   $\operatorname{Re}s>a/2$. By `flatH_self`, the flat section at its own
   base point is $S_\delta$. On $G$, the basic-identity integrand is
   $S_\delta(\iota(g,1))$ times the conjugate of the translated Petersson
   coefficient of $\overline{u_1},\overline{u_2}$; the first factor is
   $w(g)$ and double conjugation turns the second into $r(g)$. Hence $wr$
   is integrable on $G$ and the doubling integral of $E(S_\delta)$ equals
   $\int_G w(g)r(g)\,dm(g)$. [Lean, read]

4. **Insert the seesaw exchange.** In lines `105–155`, the Weil datum
   supplies joint continuity and rational left source invariance of each
   theta kernel, `thetaKernel_normSq_moderateGrowth_large` supplies slice
   $L^2([H])$ membership and moderate growth of the diagonal slice norm
   squared, and `theta_kernel_moderate_growth_both_variables` supplies
   moderate growth in $g$ at each fixed $h$. Paired with rapid decay of
   $u_j$ (`rapidDec_of_cuspForm`), `seesaw_fubini` yields both `UpConv`
   certificates and rewrites $\langle\mathrm{up}_1,\mathrm{up}_2\rangle_{[H]}$
   as the $[G]\times[G]$ integral of paired $[H]$-slices weighted by
   $u_1(g_1)\overline{u_2(g_2)}$.

   Multiplying the doubling theta identity by $\chi_B(\det g_2)$ and
   converting the $[H]$-integral into $V$ times the quotient average
   (`measure_smul_average`) equates each slice pairing to
   $V\chi_B(\det g_2)\,\mathrm{thetaMean}(\iota(g_1,g_2);\delta)$. In
   `dblInt` at $\chi_B^{-1}$, the character factor $(\chi_B^{-1}(\det g_2))^{-1}$
   is $\chi_B(\det g_2)$ and the conjugated cusp inputs reproduce
   $u_1(g_1)\overline{u_2(g_2)}$. Substituting $E(S_\delta)$ and Step 3
   gives $\langle\mathrm{up}_1,\mathrm{up}_2\rangle_{[H]}=V\int_G w(g)r(g)\,dm(g)$.
   [Lean, read]

5. **Return to the lift in the statement.** Finally
   (`ConvergentInnerProductConjugateOrientationWeil.lean:27–83`), set
   $u_j=f_j$. Under the `false` certificate,
   $K_j=\overline{\Theta_\omega}$ and $c=\overline w$, so
   $T_j=\overline{\mathrm{up}_j}$ because $K_j\overline{f_j}=\overline{\Theta_\omega f_j}$.
   Complex conjugation preserves pointwise source integrability and
   $L^2([H])$ membership (`integrable_star_comp`, `memL2_conj_comp`), and
   conjugates the Petersson pairing when applied to both entries
   (`petersson_star_comp`). Since $V\in\mathbb R$ is unchanged and
   $\overline{w(g)r(g)}=c(g)\overline{\langle R(g)f_1,f_2\rangle_{[G]}}$,
   all four clauses of Lemma 19.6.1 follow for both orientations.
   [Lean, read]

**Notes.** This reading is author-level local R3 (`[Lean, read]`) for the
four proof files `ThetaKernelPairFlipConjugate.lean:1–143`,
`ExistsAdelicMajorantFrameForCartanInvolutions.lean:1–37`,
`UnitaryThetaInnerProductFormulaConvergentRange.lean:1–157` and
`ConvergentInnerProductConjugateOrientationWeil.lean:1–86`, together with
the definitions and `integrand_sZero` in `IntegrandSZero.lean:1–192` and
the Fock/Weil conjugation lemmas read in
`ExistsConjWeilDatumExchangedPair.lean:122–196` and
`FockVectorsConjAdjointPullbackBijection.lean:77–129`. The twelve
`DecoratedLatticeProofs/*Statement.lean` suppliers (doubled Weil datum,
doubling theta identity, section-to-coefficient restriction, compact
finiteness, degenerate principal-series membership, self-dual adelic
Iwasawa, cusp-space conjugation, two-variable and slice-norm-square kernel
growth bounds, convergent theta-average–Eisenstein equality, flat-section
basic identity, and the seesaw wrapper whose body was read in §19.6), as
well as `weilRepresentationUnitaryPair` (`ImportsBis.lean:8–11`),
`hermitianAdjoint_laws_standardCharacter`
(`HermitianAdjointLawsStandardCharacterStatement.lean:10–11`),
`exists_isMaj_frameInv_eq` / `isMaj_iff`, `isSelfDualC_frameLat` and
`rapidDec_of_cuspForm`, are used at `[Lean]` interface level here.
The two diagonal-growth and theta-average bodies are read in
[§19.6.2](#1962-square-integrability-and-moderate-growth-of-theta-slices).
`CuspRapidDecay`, `WeilSiegelFormulaUnitary` and `SiegelEisensteinContinuation` enter as explicit `Published` premises.
A distinct-source review accepted five scoped claims of §19.6.1,
including the conditional interface match and the quotient volume.
Lean kernel replay, the second-term identity and the global field-reader
exclusion from §19.6 remain [Open].
[Pinned declarations and line ranges](../sources/SOURCES.md#chapter-19-conjugate-orientations-and-the-convergent-range)

For the classical comparison, Li §2.4 (pp. 5–6) summarizes the same
doubling seesaw, Weil-representation tensor product and matrix-coefficient
specialization, and states the Rallis inner-product formula under Weil's
convergence condition (Theorem 2.4.1). Gan–Qiu–Takeda §1.10 (p. 5) write
the critical point $s_{m,n}=(m-n-\epsilon_0)/2$, which specializes in the
unitary case $\epsilon_0=0$ with $(n,m)=(a,b)$ to $s_0=(b-a)/2$, while
their Theorem 1.3 (pp. 6–7) treats the complementary window
$(n+\epsilon_0)<m\leq 2(n+\epsilon_0)$ and notes that the convergent range
was established earlier. These are `[Paper]` comparisons under their
respective normalizations. [Li2024](https://arxiv.org/pdf/2402.12159v2) · [GanQiuTakeda2014](https://arxiv.org/pdf/1207.4709v3)

### 19.6.2 Square-integrability and moderate growth of theta slices

**Motivation.** The seesaw exchange in [§19.6.1](#1961-conjugate-orientations-in-the-absolutely-convergent-range)
uses two estimates on a theta kernel. For each source point $g$, the target
slice must belong to $L^2([H])$. As $g$ varies, its squared $L^2$ norm must
be bounded by a fixed power of the source height. The first estimate
comes from absolute integrability of a doubled theta slice. The second
comes from a uniform bound on the Eisenstein series that represents its
target average.

**Example 1 (phase and averaging).** Take a source character $k\mapsto i^k$ on
$\mathbb Z/4\mathbb Z$ and fix $k=1$. On the three-point target group
with counting Haar measure, a slice takes the values $1+i,\ 2-i,\ 0$.
Its squared moduli are $2,5,0$. With phase $i$ the
doubled slice has values $-2i,-5i,0$. Multiplication by $i$ recovers
$2,5,0$ pointwise, and the absolute values of the doubled slice already
give $2,5,0$. The doubled integral is $-7i$, whereas the doubled average is
$-7i/3$. Multiplying the average by the phase and volume gives
$3i(-7i/3)=7$, the squared $L^2$ norm. Halving the Haar measure changes
the volume to $3/2$ and the squared norm to $7/2$, while the average
stays $-7i/3$. This finite model illustrates the phase and the volume
conversion. Its integrability comes from the finite domain. [Expository]

**Example 2 (pulling a polynomial bound back to the diagonal).** At one
real place, use the height
$H(x)=\max(1,\|x\|_{\mathrm{op}},\|x^{-1}\|_{\mathrm{op}})$.
For $x=\operatorname{diag}(3,1/2)$, its inverse is
$\operatorname{diag}(1/3,2)$, so $H(x)=3$. The repeated block
$X=\operatorname{diag}(x,x)$ and its inverse have the same operator norms
as $x$ and $x^{-1}$, giving $H(X)=3\le H(x)^2=9$. Suppose a model
Eisenstein bound is $|E(Y)|\le 2H(Y)^3$ and the target volume is $4$.
At $X$ this gives $4|E(X)|\le 8\cdot 27=216$. Using just the product
comparison gives $4|E(X)|\le 8H(x)^6=5832$. The comparison produces a
uniform exponent $6$ from the doubled exponent $3$, even when the
estimate is loose at individual points. At the identity the same
constants give a bound of $8$. This matrix model illustrates the height
calculation. Its height has one local factor and its Eisenstein bound is
assumed. The archive's adelic $D7$ datum and its two analytic inputs require
the hypotheses of the lemma below. [Expository]

**Definitions.** Use the source-first $\mathrm{Pair}$ of §19.6.1 on a
fixed archive datum $D:D7$. Write $a=\operatorname{rank} A$,
$b=\operatorname{rank} B=a+t$, $r=\operatorname{wittIndex}(B)$, and
$G=U(A)(\mathbb A)$, $H=U(B)(\mathbb A)$,
$G^\square=U(A\oplus(-A))(\mathbb A)$. Write $M$ for the adelic majorant
frame (the variable named `a` in Lean), and $\iota$ for the doubling
embedding. The setting requires $a,t\ge 1$, the stipulated infinite
place family, source signature and Cartan frame, and Cartan involutions
$s_A,s_B$ with the source frame compatibility. The `Pair` also supplies
the majorant condition on $M$ and its archimedean normalization
$M_\tau^{\mathrm H}(G_\tau s_{A,\tau})M_\tau=I$, with $G_\tau$ the
source Gram matrix. The Weil datum $\omega$ has additive character
$\psi$ (standard by the datum) and circle-valued splitting characters
$\chi_A,\chi_B$. The Fock hypothesis on $\Phi$ means that it is a theta
function and that all words of some fixed length in the specified
archimedean annihilation operators kill it.

There are two measures. On the additive mixed space $WO(A,B)$, the
Haar measure $\nu$ and fundamental domain $\mathcal F$ for the rational
lattice satisfy $\nu(\mathcal F)=1$ (`IsCovolOne`). For a doubled vector $\delta$ the Siegel–Weil section is
$$
S_\delta(x)=\int_{\mathcal F}
  [\omega^\square(x,1)\delta](w,-w)\,d\nu(w).
$$
Here $(w,-w)$ is the specified Lagrangian embedding of the mixed space. On $H$, take any Haar measure $m_H$ and let $\mu_H$ be its
quotient measure on $[H]$, the left quotient of $H$ by $U(B)(F)$. Write
$V=\mu_H([H])$, a finite positive real number. In this section
`thetaMean` is the integral against $\mu_H/V$. The Petersson pairing
uses $\mu_H$ itself and is linear in the first slot. The additive
covolume normalization and the target quotient volume enter different
integrals.

Let $H_A(g)$ and $H_\square(x)$ be the archive group heights on $G$ and
$G^\square$. Moderate growth for a complex function $P$ on $G$ means
$|P(g)|\le C H_A(g)^d$ for some real $C$ and natural $d$, for every $g$.
For a target slice, `MemL2Quotient` records rational left invariance
and $L^2(\mu_H)$ membership of its descended function. [Lean, read]

**Lemma 19.6.2 (diagonal theta-slice estimate).** Assume
`Published.WeilSiegelFormulaUnitary` and
`Published.SiegelEisensteinContinuation`. In the setting just defined,
suppose $a<t$ and $r=0$ or $r<t$. For every Fock vector $\Phi$, put
$K_g(h)=\Theta_\omega(g,h;\Phi)$. Then every $K_g$ belongs to
`MemL2Quotient` on $[H]$. For some $C\ge0$ and $N\in\mathbb N$,
uniformly in $g$,
$$
\langle K_g,K_g\rangle_{[H]}=\|K_g\|_{L^2(\mu_H)}^2
\ \le\ VC H_A(g)^{2N}.
$$
The pairing on the left is real and nonnegative, so the inequality also
bounds its complex modulus. [Lean, read]

**Proof.**

1. **Double the slice.** The doubled Weil datum $\omega^\square$ on
   $(A\oplus(-A),B)$ has source character $1$ and target character
   $\chi_B$. Put $\delta(x_L,x_R)=\Phi(x_L)\overline{\Phi(-x_R)}$.
   The doubling theta clause makes $\delta$ a theta function and
   gives the action identity before evaluation at zero, the operation
   defining each theta kernel in the mixed model. Its proof
   uses the negative-space Weil datum to conjugate the second factor,
   then the orthogonal-sum tensor rule. The source characters multiply
   to $\chi_A\chi_A^{-1}=1$. The negative-space action contributes
   $\chi_B(\det g_2)^{-1}$ on the second block and both block projections
   send zero to zero. Thus at $g_1=g_2=g$, with
   $\xi(g)=\chi_B(\det g)$ and
   $T_x(h)=\Theta_{\omega^\square}(x,h;\delta)$, one has
   $$
   |K_g(h)|^2=\xi(g)T_{\iota(g,g)}(h),
   \qquad |K_g(h)|^2=|T_{\iota(g,g)}(h)|.
   $$
   The second equality follows from $|\xi(g)|=1$. The first equality
   will also let us integrate the complex doubled kernel itself.
   [Lean, read]

2. **Descend and apply the convergent formula.** Since $b=a+t$ and
   $a<t$, we have $2a<b$. The Witt condition is precisely
   $r=0$ or $a+r<b$. In `thetaMean_eq_eis_of_weil` the equality of
   `wittIdx` and `wittIndex` translates this hypothesis to the
   spelling used in `Published.WeilSiegelFormulaUnitary`. The input's
   doubled-datum clause gives absolute integrability of the descended
   $T_x$ for *every* $x\in G^\square$. Its $2a<b$ clause also gives
   rational parabolic invariance of the section, absolute coset
   convergence and equality of the coset sum with the quotient
   average. The production proof reads the integrability clause
   directly and identifies the coset sum with $E(S_\delta)$.
   Here `swSection_eq_swSec` identifies the two versions of the section
   by comparing the two blocks of $(w,-w)$ under the same additive
   $(\nu,\mathcal F)$. We obtain
   $$
   M_\delta(x):=\frac{1}{V}\int_{[H]}T_x(h)\,d\mu_H(h)
   =E(S_\delta)(x).
   $$

   The Weil action preserves theta functions. Its rational
   automorphy, applied to $(1,\gamma)(g,h)$ for $\gamma\in U(B)(F)$,
   gives $K_g(\gamma h)=K_g(h)$. Continuity comes from the Weil
   evaluation map. The quotient measurability lemma applied to this
   continuous invariant lift gives almost-everywhere strong
   measurability downstairs. Absolute integrability of $T_{\iota(g,g)}$
   and the modulus identity in Step 1 now give integrability of
   $|K_g|^2$. This proves the $L^2$ clause, with rational invariance
   supplying the other part of `MemL2Quotient`. [Lean, read]

3. **Find the holomorphic value and bound its height.** Compact
   finiteness enters here. The doubled vector is a polynomial Fock
   vector by the tensor-map supplier. The normalized majorant
   gives a doubled Cartan involution commuting with $K_{\!M}$
   (`Khat A M`). The compact-commuting-Cartan theorem therefore gives
   a finite-dimensional span of the $K_{\!M}$ orbit of $\delta$.
   This is the compact-finiteness input to the section-membership
   theorem, which places $S_\delta$ in the degenerate principal series
   at $s_0=(b-a)/2$ with inducing character $\chi_B^{-1}$.

   The self-dual frame lattice and the majorant provide adelic
   Iwasawa decomposition with this $K_{\!M}$. The decomposition
   gives $x=pk$ with $p$ in the adelic Siegel parabolic and $k\in K_{\!M}$.
   The associated positive parabolic height $h_M(x)$ gives the flat
   family $S_s(x)=S_\delta(x)h_M(x)^{s-s_0}$. The inverse character is
   Hecke because inversion preserves continuity and rational triviality. Its restriction to
   the base-field ideles is still $\eta^b$, since $\eta$ is quadratic
   (`resEta_inv`). These are the inputs to
   `Published.SiegelEisensteinContinuation` for this family.

   The convergence half-plane in the archive is
   $\operatorname{Re}s>a/2$. At its own base point the flat section
   equals $S_\delta$ (`flatH_self`), and
   $s_0-a/2=(t-a)/2>0$. The convergent flat family is holomorphic
   there, giving `EisValueAt` with value $M_\delta$ by Step 2.
   Continuation supplies `EisRegularAt` with some order $k$ at
   $s_0$. This means the family multiplied by $(s-s_0)^k$ extends
   holomorphically on a disk and satisfies a uniform height-power
   bound there. To use this at order zero, `EisRegularAt.of_eisValueAt`
   uses holomorphy of the actual value to show that the regularized
   family vanishes at the center whenever the order is positive.
   Dividing out one factor uses the holomorphic divided difference,
   with its center value given by the derivative. On a smaller disk
   the Schwarz estimate bounds this divided difference by the same
   height power with a changed constant. Repeating to order zero
   and evaluating at the center gives
   $$
   |M_\delta(x)|\le C H_\square(x)^N
   $$
   with one $C,N$ for all $x$. The constant is nonnegative because the
   height is positive and the bound holds at the identity. [Lean, read]

4. **Return to the source height and measure.** Integrate the first
   equality of Step 1 using $\mu_H$. The character is constant in
   $h$, so
   $$
   \langle K_g,K_g\rangle_{[H]}
     =\xi(g)V M_\delta(\iota(g,g)),
   \qquad
   \|K_g\|_{L^2(\mu_H)}^2=V|M_\delta(\iota(g,g))|.
   $$
   The group-height comparison `IoHeight.height_io_le` gives
   $H_\square(\iota(g_1,g_2))\le H_A(g_1)H_A(g_2)$.
   At each place the block diagonal and its inverse have matrix
   norms bounded by the maximum of their corresponding block norms.
   The heights include $1$ as well as the forward and inverse norms,
   so the local maximum is bounded by the product of the two block
   heights. Multiply over the places, using finite support of the
   nontrivial finite-place factors. The archive packages the result
   with witnesses $(C_2,c)=(1,1)$. In the general witness notation
   the final bound is $VC C_2^N H_A(g)^{2cN}$, which gives the
   claimed $VC H_A(g)^{2N}$ with those witnesses. [Lean, read]

**Notes.** In the seesaw hypotheses of §19.6.1, this lemma supplies the
target $L^2$ clause and the moderate-growth clause for the diagonal
Petersson pairing, separately for each input vector. The consumer
uses source rational invariance to pass the latter bound to the
quotient height, and rapid decay to make the resulting weighted
source integral finite. Source integrability at fixed target point
uses the separate pointwise-in-$g$ bound from
`theta_kernel_moderate_growth_both_variables`. The next doubling
supplier is `doublingBasicIdentity_flatSection_cuspForms`, called at the
same $s_0$ in §19.6.1.

The reading is author-level local R3 for
`ThetaKernelNormSqModerateGrowthLarge.lean:31–145` and
`ThetaIntegralEqSiegelEisensteinOfWeilRange.lean:23–33`, with the
direct doubling, compact-finiteness and height steps identified in the
source record. The two `Published` propositions are named inputs.
The remaining direct suppliers used through their interfaces are the
Weil-model constructors and tensor rules, the deeper compact-Fock
theorems, self-dual lattice Iwasawa and section membership, and the
quotient measure and measurability results. Independent review of this
subsection and Lean kernel replay are [Open]. [Source record](../sources/SOURCES.md#chapter-19-square-integrability-and-moderate-growth-of-theta-slices)

Weil's original Proposition 8 (pp. 75–76) gives the convergence
criterion in his classical-group notation. His Theorem 5 (pp. 76–77)
uses a target quotient measure of mass one for the large-range identity.
For the unitary comparison, Li's §2.3, pp. 4–5, gives the window
and Theorem 2.3.1 gives $E=\tfrac12 I$ in the large-rank case with
Tamagawa measure. Here the rank of the doubled source *space* is
$2a$, so Li's $n$ for that space is $a$, and his $m$ is $b$. Gan–Qiu–Takeda,
§2.5, pp. 10–11, give unitary Tamagawa volume $2$, and §3.1, p. 14,
uses the quotient average and states the convergence window. This
explains the archive's average convention and the single factor
$V$ when returning to Petersson measure. Li's §2.4, p. 6, also shows
the character twist in the doubled Weil tensor product. These are
[Paper] comparisons under their stated conventions.
[Weil1965](https://doi.org/10.1007/BF02391774) · [Li2024](https://arxiv.org/pdf/2402.12159v2) · [GanQiuTakeda2014](https://arxiv.org/pdf/1207.4709v3)

### 19.6.3 Unfolding the doubling basic identity

**Motivation.** The seesaw calculation produces an Eisenstein period over two copies of the
source quotient. The Rallis formula uses one integral over the source adelic group. In the
convergent half-plane, a positive spherical Eisenstein series controls the sum of the absolute
values of the period's terms. This bound permits splitting the sum by orbits and unfolding
each orbit. Cuspidality then gives a zero integral on each orbit outside the open one.
This is the identity used in [§19.6.1](#1961-conjugate-orientations-in-the-absolutely-convergent-range).

**Example 1 (finite open and closed orbits).** Let $\Gamma=S_3$,
$J=\{1,(12)\}$ and $G=\Gamma\times\mathbb Z/2\mathbb Z$. Embed $\Gamma$
in the first factor and give $G$ counting Haar measure. A fundamental domain is
$F=\{(1,0),(1,1)\}$ and the quotient has mass $2$. Take a finite set of
coset labels with two orbits under the right action of $\Gamma\times\Gamma$. The open
labels are $d\in\Gamma$ with action $d\cdot(a,b)=b^{-1}da$. The closed
labels are the three cosets $Jd$ with $(Jd)\cdot(a,b)=Jda$. The open
stabilizer at $1$ is the diagonal and its intersection with the first copy of $\Gamma$
is trivial. The closed stabilizer at $J$ is $J\times\Gamma$ and its intersection with the
first copy is $J$. Representatives $1,(13),(23)$ give the three closed labels, since the
pairs of elements in their cosets are disjoint and exhaust $S_3$.

Use the trivial character, $f_1(0)=1,\ f_1(1)=-1$, and
$f_2(0)=2,\ f_2(1)=1$, viewed as functions on the quotient. For the quotient
coordinates $t_1,t_2$, assign open weight $2$ when $t_1=t_2$ and $0$ otherwise, for each of
the six labels, and closed weight $1$ for each of the three labels. The open period is
$12(1\cdot 2+(-1)\cdot 1)=12$. After unfolding it is the sum over $g\in G$ of
$k(g)\sum_{x\in F}\overline{f_1(xg)}f_2(x)$, with $k(g)=2$ when the second
coordinate of $g$ is zero and zero otherwise. The six contributing $g$ each give
$2(2-1)=2$.

For a closed representative, a fundamental domain for $J$ acting on $G$ has
three first coordinates and both second coordinates. The subgroup
$N=J\times\mathbb Z/2\mathbb Z$ is normalized by $J$ and has $N\cap\Gamma=J$.
On the quotient of $N$ by $N\cap\Gamma$, the $f_1$ sum at any translate is $1-1=0$.
For each fixed $t_2$, the unfolded closed integral is $3f_2(t_2)(1-1)=0$.
Replace only $f_1$ by $f_1+1=(2,0)$. Then the closed part is
$3(2+0)(2+1)=18$, the open part is $12(2\cdot2)=48$, and the period
is $66$. The finite sums still converge. Dropping the zero constant term leaves
a nonzero closed contribution. [Expository]

**Definitions.** Fix the archive datum $D:D7$ with CM extension $E/F_0$ and a Hermitian
space $V$ of rank $n$. Let $G=U(V)(\mathbb A_{F_0})$, $\Gamma=U(V)(F_0)$,
$G^\square=U(V\oplus(-V))(\mathbb A_{F_0})$, and $\Gamma^\square$ its rational
points. Let $P$ stabilize the diagonal Lagrangian $L_0$ in the doubled space and
let $P_0=P\cap\Gamma^\square$. Write $X$ for the countable set of cosets
$P_0\gamma$ with $\gamma\in\Gamma^\square$, $\iota(g_1,g_2)$ for the block embedding,
and $[G]$ for the left quotient of $G$ by $\Gamma$. If $m$ is Haar measure on $G$, use
the quotient measure $\bar m$ obtained by restricting $m$ to a measurable fundamental
domain $\mathcal F$ and mapping it to $[G]$. This is `autMeasure V m`, and
its total mass is $m(\mathcal F)$. Rational translates use counting measure on $\Gamma$.

Write $\epsilon(g)=\mu(\det g)$ for the circle-valued character induced by a
continuous Hecke character $\mu$ of the archive's adelic unit group. In
particular $\epsilon(\gamma)=1$ for $\gamma\in\Gamma$. For a majorant
frame $M$ (`a` in Lean), let $K=\widehat K(V,M)$ and write $h$ for the
positive inducing height `hgt V M`. A section $\Phi\in\mathrm{degPS}(V,M,\mu,s)$
is continuous and $K$-finite and transforms by
$$
\Phi(py)=\mu(a_P(p))\,|a_P(p)|_{\mathbb A_E}^{s+n/2}\Phi(y)
\qquad(p\in P).
$$
Here $a_P(p)$ is the determinant of the action on $L_0$, and the absolute value
is the normalized idelic absolute value. The transformation is trivial on $P_0$
by the Hecke and product formulas. On $\iota(x,x)$ the action on $L_0$ is $x$.
The determinant times its CM conjugate is $1$. Their absolute values agree,
so each has idelic absolute value $1$. Thus $\Phi(\iota(x,x)y)=\epsilon(x)\Phi(y)$.
Use $E_\Phi(y)=\sum_{q\in X}\Phi(\gamma_qy)$ for the Eisenstein series,
where $\gamma_q$ represents $q$. Its summands are independent of these representatives.

For a function $E$ on $G^\square$, put
$$
B_E(g_1,g_2)=E(\iota(g_1,g_2))\overline{f_1(g_1)}f_2(g_2)\epsilon(g_2)^{-1}.
$$
Write $C_m(g)=\langle R(g)f_1,f_2\rangle_{\bar m}$ for `petCoef`, with
$R(g)f_1(x)=f_1(xg)$ and the pairing linear in the first slot.
$$
C_m(g)=\int_{[G]}f_1(xg)\overline{f_2(x)}\,d\bar m(x).
$$
The matrix heights $H_G,H_\square$ control growth and decay. Write
$Q(x)=\inf_{\gamma\in\Gamma}H_G(\gamma x)$ for the quotient height.
`RapidDec` includes rational left invariance, continuity and decay
at all powers of $Q$. The archive supplies $Q^N|f|\in L^1(\bar m)$ for
such functions for every natural $N$. In particular, $f_1$ is bounded and $f_2$ is
integrable on the quotient, so $C_m(g)$ converges absolutely for every $g$. The `IsCuspFun` condition says
that the integral of $f(ux)$ on the rational quotient of each adelic
unipotent radical of a nonzero rational isotropic flag is zero for
every $x$, with quotient measure induced by Haar measure on the radical.
[Lean, read]

**Theorem 19.6.3 (convergent basic identity and its flat-section form).**
Take $D,V,M,\mu,m$ as above with $M$ an `IsMaj` frame. Suppose
$\sigma=\Re s>n/2$, $\Phi\in\mathrm{degPS}(V,M,\mu,s)$, and the spherical
Eisenstein series for the real parameter $\sigma$ has moderate growth
for $H_\square$. Let $f_1,f_2$ satisfy `RapidDec`, and let $f_1$ satisfy
`IsCuspFun`. Then $B_{E_\Phi}$ is invariant under rational left translations
in both variables. Both sides of the identity below are absolutely integrable.
$$
\int_{[G]\times[G]}B_{E_\Phi}(g_1,g_2)\,d\bar m(g_1)d\bar m(g_2)
=
\int_G \Phi(\iota(g,1))\overline{C_m(g)}\,dm(g).
$$
The left side also has an integrable absolute sum of section terms on
$\mathcal F\times\mathcal F$.

For the flat-section form, assume the named propositions
`Published.SiegelEisensteinContinuation` and `Published.CuspRapidDecay`.
Take $n>0$, assume `HasIwasawa` for $P,K$ on $G^\square$, and take
$\varphi\in\mathrm{degPS}(V,M,\mu,s_1)$ at any complex **base point** $s_1$.
Let $\theta$ satisfy `IsInfFam`, let $A$ be the archive's `CptF V` frame,
and let both $f_j$ belong to $\mathrm{Cusp.A0}(\theta,V,A)$. For every
**evaluation point** $s$ with $\Re s>n/2$, the same conclusion holds
for $\Phi=\mathrm{flat}(V,M,\varphi,s_1,s)$. The invariance, integrability
on both sides, and equality are the clauses of `Eis.BasicIdentity`.
[Lean, read]

**Proof.** We first use the section at its evaluation parameter.

1. **Absolute convergence.** The general producer obtains $G^\square=PK$
   from the doubled adelic Iwasawa theorem for the self-dual frame lattice
   and the majorant. For $y=pk$ we have $h(y)=|a_P(p)|_{\mathbb A_E}$.
   The maximum of $|\Phi|$ on compact $K$ gives $C\ge0$ with
   $|\Phi(y)|\le C h(y)^{\sigma+n/2}$. Put $S_\sigma=E_{\mathrm{sph}_\sigma}$
   for the spherical section $\mathrm{sph}_\sigma(y)=h(y)^{\sigma+n/2}$.
   The spherical convergence supply gives a convergent sum at every $y$ when
   $\sigma>n/2$, and the spherical family result gives continuity there.
   Positivity of the spherical terms gives
   $$
   \sum_{q\in X}|\Phi(\gamma_q y)|
   \le C\sum_{q\in X}h(\gamma_qy)^{\sigma+n/2}=C S_\sigma(y).
   $$
   The right side and $E_\Phi$ are invariant under rational left
   translation on $G^\square$, by permutation of the cosets. The growth
   hypothesis bounds $S_\sigma$ by $B H_\square^N$ with $B\ge0$. Choose rational
   translates $g'_j$ with $H_G(g'_j)\le 2Q(g_j)$ and use
   $H_\square(\iota(g'_1,g'_2))\le H_G(g'_1)H_G(g'_2)$. After multiplying
   by $|f_1(g_1)f_2(g_2)|$, the resulting bound is
   $$
   CB\,4^N\bigl(Q(g_1)^N|f_1(g_1)|\bigr)\bigl(Q(g_2)^N|f_2(g_2)|\bigr).
   $$
   Its integral on the quotient product is finite by the weighted $L^1$
   supplies. The inverse character has modulus one and conjugation
   preserves modulus. With $T_q=B_{\Phi(\gamma_q\,\cdot)}$, Tonelli on
   measurable absolute values now gives
   $$
   \sum_{q\in X}\int_{\mathcal F\times\mathcal F}|T_q|\,d(m\times m)
   =\int_{\mathcal F\times\mathcal F}\sum_{q\in X}|T_q|\,d(m\times m)<\infty.
   $$
   This budget controls all subseries and all sums of integrated terms.
   Countable sums are measurable as limits of finite sums. For almost
   every second variable in $\mathcal F$, Fubini gives a finite
   first-variable integral of the absolute sum. The complex integrals
   and countable sums can therefore be interchanged and regrouped.
   Rational invariance of $E_\Phi$, the two forms, and $\epsilon$ under
   rational translation gives descent of the full period.

2. **The open labels and descent of the split sum.** The right
   $\Gamma\times\Gamma$ orbit of the identity coset consists of
   $P_0\iota(\delta,1)$ for $\delta\in\Gamma$. Indeed,
   $\iota(a,b)=\iota(b,b)\iota(b^{-1}a,1)$, and $\iota(b,b)\in P_0$.
   If two labels coincide, $\iota(\delta'\delta^{-1},1)$ stabilizes
   $L_0$, so $\delta'=\delta$. The test
   $\gamma_q\iota(\delta,1)^{-1}\in P$ is equivalent to equality
   of these rational left cosets, since the product is rational.
   Thus the open subseries is
   $E_o(y)=\sum_{\delta\in\Gamma}\Phi(\iota(\delta,1)y)$,
   and the complementary subseries $E_c$ runs over all other labels.
   A rational change $(a,b)$ in the variables reindexes the open sum
   by $\delta\mapsto b^{-1}\delta a$, with the extra left factor
   $\iota(b,b)$ acting trivially. Right multiplication also permutes
   the complementary labels, and changing any representative inserts
   a factor in $P_0$. With $\epsilon(b)=1$ and the rational invariance
   of both forms, these give representative-independent integrands
   $B_{E_o}$ and $B_{E_c}$ on $[G]^2$. Each is integrable by step 1,
   so the period splits into their two integrals.

   Geometrically the coset $P_0\gamma$ determines the Lagrangian
   $L=\gamma^{-1}L_0$. The assignment is well defined and equality of
   the Lagrangians implies equality of the cosets. If projection of
   $L$ to the second copy of $V$ is invertible, $L$ is the graph of a
   rational isometry $d$ from that copy to the first, by isotropy.
   Then $L=\iota(d,1)L_0$, so $\gamma\iota(d,1)$ stabilizes $L_0$ and
   the open label is $\delta=d^{-1}$. Conversely every open label
   has this graph property. Transversality is the open condition.

3. **Non-open terms and the constant term.** Fix $g_2\in\mathcal F$
   with finite first-variable absolute budget and write $U_q(x)=T_q(x,g_2)$.
   On complementary labels use the left action
   $\delta\cdot q=q\,\iota(\delta^{-1},1)$. Then
   $U_{\delta\cdot q}(\delta x)=U_q(x)$, by rational invariance of
   $f_1$ and the representative rule. In each orbit choose $q=P_0\gamma$
   and a lift $\delta_a$ with $\delta_a\cdot q=a$ for each label $a$.
   The stabilizer is
   $$
   \Gamma_q=\{\delta\in\Gamma:\gamma\iota(\delta,1)\gamma^{-1}\in P\}.
   $$
   Two lifts give the same label exactly when they differ by
   multiplication on the right by $\Gamma_q$. Thus the inverses of
   the lifts give the cosets $\Gamma_q\delta_a^{-1}$, and the union
   $\mathcal F_q$ of $\delta_a^{-1}\mathcal F$ is a fundamental domain
   for $\Gamma_q$. Its $\Gamma_q$ translates are the $\Gamma$ translates
   of $\mathcal F$, disjoint up to null sets. Left Haar invariance
   and equivariance identify the integral of $U_q$ on
   $\delta_a^{-1}\mathcal F$ with that of $U_a$ on $\mathcal F$.
   The same holds for absolute values. Thus $U_q$ is integrable on
   $\mathcal F_q$, and the orbit sum equals $\int_{\mathcal F_q}U_q\,dm$.

   Since the second projection of $L$ is singular,
   $W=\{w:(w,0)\in L\}$ is a nonzero isotropic subspace of $V$.
   In the source the projections of $\gamma^{-1}(x,x)$ are
   $P_1x,Q_2x$ and a basis of $\ker Q_2$ gives the frame of $W$ after
   applying $P_1$. The stabilizer $\Gamma_q$ preserves $W$. Let $N$
   be the adelic unipotent radical of the flag stabilizer of $W$ in $G$.
   It fixes $W$ and acts trivially on $W^\perp/W$. For $(v,w)\in L$,
   isotropy gives $v\in W^\perp$. Thus $(uv-v,0)\in W\oplus 0\subseteq L$
   for $u\in N$, and $(\iota(u,1)-1)|_L$ has square zero. The induced action
   on $L$ has determinant $1$. Hence $\gamma\iota(u,1)\gamma^{-1}\in P$
   with $a_P=1$. In particular $\Gamma_q\cap N=\Gamma\cap N$, and
   $\Gamma_q$ normalizes $N$ because it preserves the flag.
   These are the conclusions of the non-open geometry supplier.

   Factor $U_q(x)=K_q(x)F_1(x)$ with $F_1=\overline{f_1}$ and
   $K_q(x)=\Phi(\gamma\iota(x,g_2)) f_2(g_2)\epsilon(g_2)^{-1}$.
   The determinant-one property gives $K_q(ux)=K_q(x)$ for $u\in N$.
   Both factors are left $\Gamma_q$-invariant. For Haar measure
   $\kappa$ on $N$, take a fundamental domain $\mathcal N$ of
   $\Gamma_q\cap N$ in $N$. Cocompactness gives
   $0<v_N=\kappa(\mathcal N)<\infty$. By cuspidality and conjugation
   under the integral, $\int_{\mathcal N}F_1(ux)\,d\kappa(u)=0$.

   For the averaging argument of `unfold_zero_mean`, use pairs
   $(ux,x)$ with measure transported from $d\kappa(u)dm(x)$. Right
   translation on $N$ sends a lattice fundamental domain to another
   for the same lattice. Conjugation by $\Gamma_q$ does so as well,
   since it normalizes both $N$ and $\Gamma_q\cap N$. The common finite
   positive volume forces their Haar scaling factors to be one.
   Thus $\kappa$ is also right invariant and inversion preserves it.
   The pair swap $(u,x)\mapsto(u^{-1},ux)$ preserves the product measure
   by inversion invariance and left invariance of $m$.
   The group of pairs $(\alpha,\beta)\in\Gamma_q^2$ with
   $\alpha\beta^{-1}\in N$ also preserves the pair measure, since
   it acts on the $N$ coordinate by
   $u\mapsto(\alpha\beta^{-1})\beta u\beta^{-1}$.
   The image of $\mathcal N\times\mathcal F_q$ is a fundamental
   domain up to null sets. Reduce $x$ by $\beta$ using $(\beta,\beta)$,
   then reduce the new $u$ by $\Gamma_q\cap N$ in the first component.
   The same reductions prove uniqueness up to null sets. The swap
   normalizes the pair group and sends this domain to another one.
   Since $U_q$ on the first coordinate is group-invariant,
   its integral there equals the integral of $U_q$ on the second
   coordinate on the original domain. Apply the same argument to
   $|U_q|$ to justify integrability. The second coordinate has absolute
   integral $v_N\int_{\mathcal F_q}|U_q|\,dm$. In the original variables
   the equality of integrals is
   $$
   v_N\int_{\mathcal F_q}U_q(x)\,dm(x)
   =\int_{\mathcal F_q} K_q(x)\int_{\mathcal N}F_1(ux)\,d\kappa(u)\,dm(x)
   =0.
   $$
   Division by $v_N$ gives zero for the orbit. Step 1 permits summing
   over the orbits and integrating over $g_2$. The complementary
   quotient integral is zero.

4. **The open integral.** Put $H(g_1,x)=B_\Phi(g_1,x)$. The term for
   $\delta$ at $(g_1,x)$ is $H(\delta g_1,x)$. The embedding is
   multiplicative, $f_1(\delta g_1)=f_1(g_1)$, and all second-variable
   factors stay fixed. Write the quotient integrals on $\mathcal F^2$.
   By absolute convergence the integral of the sum is the sum of the
   integrals. For almost every $x\in\mathcal F$, the $\delta\mathcal F$
   tile $G$ up to null sets, so the first-variable integral becomes the
   Haar integral of $H(g_1,x)$ over $G$. The same calculation for
   absolute values gives $\int_{\mathcal F}\int_G |H(g_1,x)|\,dm(g_1)dm(x)<\infty$.
   Set $g_1=xg$ using left invariance of $m$. The integrand becomes
   $$
   H(xg,x)=\epsilon(x)\Phi(\iota(g,1))\,\overline{f_1(xg)}f_2(x)\epsilon(x)^{-1}
          =\Phi(\iota(g,1))\,\overline{f_1(xg)}f_2(x).
   $$
   Fubini makes $g$ the outer variable. The inner integral over
   $\mathcal F$ is $\Phi(\iota(g,1))\overline{C_m(g)}$ using the
   same quotient measure. Its modulus is bounded by the inner integral
   of $|H(xg,x)|$. This proves absolute integrability of the single
   integral and the asserted equality.

5. **Specialize to the flat family.** The section is
   $\mathrm{flat}(V,M,\varphi,s_1,s)(y)=\varphi(y)h(y)^{s-s_1}$.
   Its restriction to $K$ is fixed, and the height covariance extends
   the induction law at $s_1$ to the law at $s$. With the supplied
   Iwasawa factorization, `flat_mem` supplies this membership,
   including continuity and compact finiteness. The spherical real-point
   growth supplier applies `Published.SiegelEisensteinContinuation`
   to the spherical section with trivial character and restriction datum
   $0$, using the holomorphic value at $\sigma$ in the convergence domain.
   This gives the growth assumption of step 1. Membership in `Cusp.A0`
   supplies smooth automorphy and cuspidality. `rapidDec_of_cuspForm`,
   with `IsInfFam` and `Published.CuspRapidDecay`, supplies rapid decay
   for each form. The zero average used in step 3 is the cuspidality
   of the first form. Apply the general identity at $s$. $\square$

**Example 2 (a countable sum with a nonreal character).** Take
$G=\mathbb Z\times\mathbb Z/4\mathbb Z$ in additive notation, with rational
subgroup $\Gamma=\mathbb Z\times\{0\}$, and Haar mass $c=2/3$ per point.
The four quotient representatives $(0,t)$ each have mass $c$.
Let $\epsilon(n,t)=i^t$ and let $k(n,1)=(1+i)2^{-|n|}$ with $k(n,t)=0$
for $t\ne1$. On $G\times G$ take $\Phi(y,x)=\epsilon(x)k(y-x)$, so
diagonal translation by $b$ multiplies $\Phi$ by $\epsilon(b)$.
Use $f_1(2)=1+2i$ and $f_2(1)=2-i$, each zero at the other residues.

Only $(t_1,t_2)=(2,1)$ contributes. The term with label $\delta\in\mathbb Z$
has character $i$ times $i^{-1}$, and
$\overline{f_1(2)}f_2(1)=-5i$. Thus it is $(5-5i)2^{-|\delta|}$.
Since $\sum_{\delta\in\mathbb Z}2^{-|\delta|}=1+2=3$,
integrating the absolute sum gives $c^2\,15\sqrt2=20\sqrt2/3$.
Integrating before or after summing gives $c^2(15-15i)=20(1-i)/3$.

On the single-integral side, for $g=(n,1)$ the only contributing
coefficient term is $x=(0,1)$, so $C_m(g)=c(1+2i)(2+i)=10i/3$.
Its conjugate is $-10i/3$. Integrating $k(g)\overline{C_m(g)}$
multiplies by $c$ per point and gives $c(-10i/3)(1+i)\cdot3=20(1-i)/3$.
Replacing the inverse character by $\epsilon$ in the original period
introduces $i^2=-1$ and reverses the sign. Dropping the conjugate on
the coefficient also reverses the sign. The quotient volume is $4c=8/3$.
Dividing both quotient measures in the period by that volume gives
$15(1-i)/16$. The same value follows on the right by scaling both the
group Haar measure and its induced quotient measure. Averaging only the
coefficient introduces just one factor $3/8$.

For a failure of countable interchange, take counting coordinates
$n,j\ge0$ and the array $b_{nj}=\mathbf 1_{n=j}-\mathbf 1_{n=j+1}$.
Every column sums to zero. Row $0$ sums to $1$ and every later row sums to
zero. Integrating the row sums gives $1$, whereas summing the column
integrals gives $0$. The absolute double sum counts two units per
column and diverges. Both iterated results exist. [Expository]

**Remarks on measures, sources, and the consumer.** Scaling $m$ by $\lambda>0$
scales $\bar m$ and $C_m$ by $\lambda$, so the two sides scale by
$\lambda^2$. Both sides use raw measures, with the auxiliary $v_N$ canceled
in step 3. At `innerProduct_convergent` the source rank is $a$, the target
rank is $b=a+t$ with $a<t$, and $s_1=s=s_0=\mathrm{sZero}(A,B)=t/2>a/2$.
The base section is the doubled Siegel–Weil section. `flatH_self` sets
its flat multiplier to one. The consumer uses $\mu=\chi_B^{-1}$ and
$f_j=\overline{u_j}$. On the quotient side,
$\epsilon(g_2)^{-1}=\chi_B(\det g_2)$ and
$\overline{f_1(g_1)}f_2(g_2)=u_1(g_1)\overline{u_2(g_2)}$.
On the group side the section at $\iota(g,1)$ is the Weil coefficient
$w(g)$ and $\overline{C_m(g)}=\langle R(g)u_1,u_2\rangle_{\bar m}=r(g)$.
The consumer gets integrability of $w(g)r(g)$ and equality of its
integral with the twisted period. The seesaw step uses
$\chi_B(\det g_2)$ to undo the inverse character of the doubled theta
kernel. It multiplies by the target volume $\mathrm{volQ}(B,m_H)$ once,
converting the target quotient average into the integral in the
Petersson pairing.
$$
\langle \mathrm{up}(\Phi_1,u_1),\mathrm{up}(\Phi_2,u_2)\rangle_{[U(B)]}
=\mathrm{volQ}(B,m_H)\int_G w(g)r(g)\,dm(g).
$$
The target volume is real and remains the same when the orientation
is conjugated as in §19.6.1. [§19.6.2](#1962-square-integrability-and-moderate-growth-of-theta-slices)

Li v2, §2.4, pp. 5–6, and Gan–Qiu–Takeda v3, §§11.5–11.6, pp. 53–54,
give the second-variable inverse character in the period and the matrix
coefficient with the section restricted to $\iota(g,1)$ in the local
zeta integrals. Their initial statements use $\Re s\gg0$. The explicit
strict threshold and the pairing convention above come from the archive.
Gan–Qiu–Takeda v3, §2.5, pp. 10–11, uses unitary Tamagawa volume $2$.
In the theorem $m$ and $m_H$ are the specified Haar measures.
[Paper] [Li v2](https://arxiv.org/pdf/2402.12159v2) · [Gan–Qiu–Takeda v3](https://arxiv.org/pdf/1207.4709v3)

The new reading is author-level local R3. The independent review of
§19.6.1 covers its consumer and normalization. The independent review of
§19.4 covers its earlier unfolding summary. Independent review of the
expanded proof and fresh Lean kernel replay are [Open].
[Source record](../sources/SOURCES.md#chapter-19-unfolding-the-doubling-basic-identity)

### 19.6.4 Two ranges for the Fock Siegel–Weil formula

**Motivation.** A doubled Fock vector gives a theta kernel and a Siegel
section. The comparison needs two conclusions: the theta slice is
absolutely integrable, and its quotient average is the holomorphic
Eisenstein value at the distinguished parameter. These are separate
assertions. The theta integral is controlled by the Witt index. Direct
summation of the flat Eisenstein family near the distinguished
parameter requires a strict inequality involving the two ranks.

**Example 1 (large range).** Write $n=\operatorname{rank}A$,
$m=\operatorname{rank}B$, and $r=w(B)$ for the rational Witt index.
For the rank and Witt calculations, work over $\mathbb Q(i)$ with
complex conjugation. Let $A$ have Gram matrix $I_2$, and take
$B$ with Gram matrix $H\oplus H\oplus [1]$, where
$H=\begin{pmatrix}0&1\\1&0\end{pmatrix}$. The first basis vector
of each plane gives a two-dimensional totally isotropic subspace.
For every totally isotropic subspace $W$ of a nondegenerate
five-dimensional space, $W\subseteq W^\perp$ implies
$2\dim W\le 5$. Thus $(n,m,r)=(2,5,2)$. The theta margin is
$m-n-r=5-2-2=1$. Also $m-2n=1$, so $s_0=(5-2)/2=3/2$ lies
$1/2$ to the right of $n/2=1$. The Weil branch evaluates there by
absolute summation. [Expository]

**Example 2 (small range).** Take Gram matrices $I_3$ and $H\oplus I_3$.
The first basis vector of $H$ is isotropic. Over $\mathbb C$, the vectors
$(1,1)$ and $(1,-1)$ diagonalize $H$ with Gram entries $2$ and $-2$.
Together with the three positive lines this gives signature $(4,1)$.
Projection to the single negative coordinate is injective on any
totally isotropic subspace, since its kernel is positive definite.
Scalar extension preserves dimension, so $r=1$ already over
$\mathbb Q(i)$. Here $m-n-r=5-3-1=1$, but $m-2n=-1$.
Thus $s_0=1$ lies $1/2$ to the left of $n/2=3/2$.
The theta condition still holds. Ichino's input gives the value
at $s_0$. The Eisenstein summation argument applies to the
family on $\Re s>3/2$. [Expository]

**Boundary comparison.** With $(n,m)=(2,4)$ we have $s_0=1=n/2$.
One hyperbolic plane and two positive lines give $r=1$ and
$2+1<4$. Two hyperbolic planes give $r=2$ and $2+2=4$.
The theta margins are $1$ and $0$, while the Eisenstein margin is
$0$ for both. The first datum enters the Ichino branch. Deleting
the Witt premise would admit the second datum, where Ichino's
strict inequality fails and the large-range analytic-value call still
requires a positive margin. The comparison tests applicability of the
proof. At the same
ranks an anisotropic target has $r=0$, and $n+r<m$ follows
from $n<m$. [Expository]

**Definitions and fixed data.** Fix a host $D$ and Hermitian spaces
$A,B$ over its CM field $E$ with $1\le n<m$. The doubled source is
$A^\square=A\oplus(-A)$, of rank $2n$. Its Siegel parabolic is $P$.
Set $G=U(A^\square)(\mathbb A)$ and let $X_B$ denote the left quotient
of $U(B)(\mathbb A)$ by $U(B)(F)$. The archive uses the following data
throughout the proof.

| Field | Meaning and identity across the two calls |
|---|---|
| $D,A,B,\psi$ | The same host, spaces and additive character. The doubled space is built from this $A$ in both branches. |
| $\chi_B,\omega$ | The same target splitting character $\chi_B:\mathbb A_E^\times\to\mathbb S^1$ and doubled Weil action. The datum has splitting characters $(1,\chi_B)$ in the order $(A^\square,B)$ and satisfies `IsWeilDatumO` for $\psi$. This carries the standard additive character, both Hecke and restriction conditions, and the action laws. |
| $u,K$ | The same adelic matrix $u$ satisfying `IsMaj A u`, and $K=\mathrm{Khat}(A,u)$. The archive calls the matrix `a`. |
| $\theta,J_S,J_B$ | The same admissible infinite-place family and Cartan involutions for $A^\square$ and $B$. At each infinite place the matrix of every $k\in K$ commutes with the source involution in the chosen coordinates. |
| $\phi$ | The same vector on the doubled Weil space satisfying `IsFockVec` for these data. Its first field is `IsThetaFunO`. The second supplies a uniform length at which every word of the indicated annihilation operators kills $\phi$. |
| $\nu,\mathcal F$ | The same additive Haar measure and fundamental domain for the rational lattice `ratL B A` in `WO A B`. The condition `IsCovolOne` gives $\nu(\mathcal F)=1$. These data are used for evaluating the section. |
| $m_H,dq$ | The same Haar measure $m_H$ on $U(B)(\mathbb A)$ and its induced quotient measure $dq=\mathrm{autMeasure}(B,m_H)$ on $X_B$. These data are used for integrating the theta slice. |

At $g\in G$, write $\Theta_\phi(g,q)$ for the descent of
$h\mapsto(\omega(g,h)\phi)(0)$, the archive's `thetaKO`. The rational
invariance follows from the automorphy field of the Weil datum applied
to $\omega(g,h)\phi$, which is again a theta function. Its target quotient average is
`ThetaMean.thetaMean`, which in the usual finite positive volume
notation reads
$$
T(g)=\frac{1}{V_B}\int_{X_B}\Theta_\phi(g,q)\,dq,
\qquad V_B=\int_{X_B}1\,dq.
$$
The archive uses the measure-theoretic average directly. A positive
rescaling of $m_H$ scales the integral and volume by the same factor.
Covolume one on $\mathcal F$ belongs to the additive evaluation and
gives no prescription for $V_B$.

Let $L(y)=(y,-y)$ in the doubled coordinates. Define the base section
and flat family by
$$
S(g)=\int_{\mathcal F}(\omega(g,1)\phi)(L(y))\,d\nu(y),
\qquad
S_s(g)=S(g)H_u(g)^{s-s_0},
\qquad s_0=\frac{m-n}{2}.
$$
Here $H_u$ is the positive Iwasawa height `hgt A u` on the
doubled group, given by the Levi absolute value in the archive.
It equals $1$ on $K$, and $S_{s_0}=S$. We use the previously read
identities `lagr_eq_lagr` and `swSection_eq_swSec` for the two
coordinate presentations of $L$ and $S$. The latter identifies
Weil's section with the base section of this flat family, using
the very same $\omega,\nu,\mathcal F,\phi$.

For a section $F_0$ invariant under $P(F)$, write $E(F_0)(g)$
for the coset sum with summands $F_0(\gamma g)$ over the rational
left cosets of $P(F)$ in $U(A^\square)(F)$. The archive writes
`Eis.eis A F₀`. The assertion
`EisValueAt A (flat A u S s₀) s₀ T` includes rational parabolic
invariance and coset convergence at every point of $\Re s>n/2$,
and, for every $g$, a meromorphic extension on a right domain
containing $s_0$ that is holomorphic at $s_0$ with value $T(g)$.
Thus `EisValueAt` contains a condition on the whole right-half-plane
family as well as one at $s_0$.
[Source record](../sources/SOURCES.md#chapter-19-two-ranges-for-the-fock-siegelweil-formula)

**Lemma (the character of the induced section).** If $\chi$ is a
circle-valued Hecke character, so is its pointwise inverse.
Indeed inversion on the circle is continuous and the inverse
of the value $1$ on each rational unit is $1$. This checks
both clauses of `IsHeckeChar`. In particular the target Hecke
field `hecT` of the fixed Weil datum supplies the hypothesis for
$\mu=\chi_B^{-1}$.

The section membership used below is $S\in I_{u}(\mu,s_0)$,
where $I_u$ denotes `degPS`. Membership includes continuity, right
$K$-finiteness and the left law
$$
S(pg)=\mu(a_P(p))\,|a_P(p)|^{s_0+n/2}\,S(g)
\qquad (p\in P).
$$
Here $a_P$ is the archive's parabolic determinant map and the
absolute value is the one used in its height. The exponent at
$s_0$ is $m/2$. The inverse character occurs in this transformation law. The theta
slice still uses the original Weil datum.
The membership producer takes the Weil representation input and
the given covolume-one integral, theta-function field and $K$-finite
vector. At its last step the right translate $S(gk)$ is the
evaluation section for $\omega(k,1)\phi$. Evaluation is linear
on the span of these vectors because the translates are integrable
on $\mathcal F$. Its image is finite-dimensional, which supplies
right $K$-finiteness of $S$. The transformation law and continuity
are the other two named suppliers to that producer.
[Source record](../sources/SOURCES.md#chapter-19-two-ranges-for-the-fock-siegelweil-formula)

**Theorem 19.6.4 (conditional Fock Siegel–Weil formula).** Assume
the three archive propositions `WeilRepresentationUnitaryPair`,
`WeilSiegelFormulaUnitary` and `SiegelWeilUnitaryConvergent`.
For every fixed datum as above satisfying
$$
r=0\quad\text{or}\quad n+r<m,
$$
each $\Theta_\phi(g,\cdot)$ is integrable for $dq$, and
the flat family $S_s$ has `EisValueAt` at $s_0$ with value $T$.
These are the two conclusions of `SiegelWeilFock D`. The archive
assembles them in `siegelWeilAll_of_hypotheses`.

**Proof.** First take the theta-function field of the Fock
hypothesis. The compact-Fock supplier applies to this doubled
action, the compact subgroup $K$, the specified infinite-place
family, the two Cartan involutions and the commutation hypothesis.
It gives `IsKFinVec` for the same $\phi$. The Iwasawa supplier
applies to $A$, its self-dual frame lattice and the given majorant
$u$. For this frame lattice the resulting compact subgroup is
$K$. Thus the section, the spherical majorant and both range calls
use one Iwasawa datum. Finally `wittIdx_eq_wittIndex` identifies
the Witt index in the two Published signatures with $r$.

| Rank condition | Required theta condition in the call | How the two output fields are obtained |
|---|---|---|
| $n<m\le 2n$ | $n+r<m$ | Ichino gives slice integrability and the holomorphic value of $S_s$ at $s_0$. |
| $2n<m$ | $r=0$ or $n+r<m$ | Weil gives slice integrability and the coset sum of $S$ at $s_0$. Induction and strict half-plane convergence identify the holomorphic value. |
| Common output | Same $\Theta_\phi$, $dq$ and $T$ | Same base section $S$, flat family $S_s$, and point $s_0$. |

The two paths meet at the same family and average.

$$
\begin{array}{ccc}
 & (D,A,B,\psi,\chi_B,\omega,\phi,u,\nu,\mathcal F,m_H) & \\
 \swarrow\ m\le2n & & m>2n\ \searrow \\
 \text{Ichino value for }S_s & &
 \text{Weil sum for }S\text{ and holomorphy for }S_s \\
 \searrow & & \swarrow \\
 & \displaystyle\bigl(\forall g,\ \Theta_\phi(g,\cdot)\in L^1(dq)\bigr),
 \qquad \operatorname{HolVal}_{s_0} E(S_s)=T. &
\end{array}
$$

**Small range.** If $m\le2n$, the Witt disjunction supplies
$n+r<m$ in both cases. When $r=0$, it reduces to the given
$n<m$. Otherwise the strict inequality is already supplied.
Apply `SiegelWeilUnitaryConvergent` with $n<m$, $m\le2n$,
the translated Witt inequality and the Iwasawa witness.
Its remaining arguments are exactly the fields in the table,
including the full Fock and Cartan data, $\nu,\mathcal F$ and
$m_H$. Its return pair already has the indicated section, family,
parameter and target measure. It includes the entire boundary
$m=2n$ subject to the same Witt condition.

**Large range.** The other case gives $2n<m$. Apply
`WeilSiegelFormulaUnitary` with $D,A,B,m_H$, the Haar witness,
$1\le n$ and the translated Witt disjunction. The first top-level
conjunct is a seminorm estimate, unused here. In the second
conjunct, specialize to the given $\psi,\chi_B,\omega,\phi$ and
the theta-function field. The first returned assertion is
integrability of the descended theta slice for every $g$ on
the prescribed $dq$. This supplies the first output even before
using $2n<m$. Now specialize the second assertion to $2n<m$
and the given covolume-one data. It gives rational parabolic
left invariance of the Weil section, absolute coset convergence
there and the pointwise equality of the coset sum with $T(g)$.
The production body uses the equality in this last triple.

To obtain the second output, apply the section membership theorem
to `WeilRepresentationUnitaryPair`, the fixed Weil and theta
data, the covolume-one evaluation and the $K$-finiteness already
proved. Use the inverse-character lemma for its character.
The Iwasawa witness gives the spherical summability input
`Eis.sphConv` for the same $A,u$. The flat-section theorem
preserves the induction law with $s$ in place of $s_0$.
For a rational parabolic element, $a_P(p)$ is a diagonal rational
idele. Its absolute value is $1$ by the product formula, and
$\mu(a_P(p))=1$ by the Hecke property. This gives rational
parabolic invariance.
For a fixed $g$ and $s$, continuity on the compact set $Kg$
gives $M_{s,g}=\sup_{k\in K}|S_s(kg)|$. Factor a rational
representative as $\gamma=pk$. The induced law and unit modulus of
$\mu$ give
$$
|S_s(\gamma g)|\le M_{s,g} H_u(\gamma)^{\Re s+n/2}.
$$
The height sum on the right is the spherical sum at the identity. This
yields absolute coset convergence throughout $\Re s>n/2$. For
holomorphy, each summand is a fixed coefficient times
$H_u(\gamma g)^{s-s_0}$. On a compact parameter set in the half-plane,
use real endpoints $\sigma_-,\sigma_+$ in that half-plane. For
heights at most $1$ the smaller exponent dominates, and for heights
at least $1$ the larger exponent dominates. The two absolute sums
at these endpoints give a summable majorant. Thus the series is
holomorphic there. These convergence and analyticity steps feed
`SphConv.eisValueAt_flat`.

The strict numerical premise of that theorem is
$$
\Re s_0-\frac n2=\frac{m-2n}{2}>0.
$$
It follows by casting $2n<m$ to the reals and rearranging.
Therefore the holomorphic value at $s_0$ is $E(S_{s_0})=E(S)$.
For each $g$ use `swSection_eq_swSec` to rewrite the section
in $E(S)(g)$ as Weil's section. The equality just obtained from
Weil then reads $E(S)(g)=T(g)$, with the same quotient measure.
Function extensionality gives $E(S)=T$. Substitution into the
value assertion finishes the large range. The two rank cases
are exhaustive, so the pair of conclusions holds for every
allowed datum. $\square$
[Source record](../sources/SOURCES.md#chapter-19-two-ranges-for-the-fock-siegelweil-formula)

**Worked normalization model.** This finite-coset model illustrates
the section law, flat specialization and two measure roles with
explicit data. Use the large-range numbers $n=2,m=5$ and
$G_{\mathrm{toy}}=\mathbb R_{>0}\times C_4\times C_2$, with
coordinates $(t,j,k)$ and cyclic groups written additively. Use
the first two factors as the parabolic and the last factor as
$K$. The toy rational subgroup is the last factor, so the
rational parabolic is trivial and the coset sum has two terms.
Take $\chi(j)=i^j$ and $\mu(j)=i^{-j}$. Use an additive
fundamental interval $0\le y<1$ with Lebesgue measure and
evaluation along $(y,-y)$. For the compact and target labels
$k,h\in C_2$, fix the vector of functions
$$
f_{k,h}(x,z)=d_{k,h}\bigl(1+\sin(2\pi x)\bigr),
\qquad
(d_{k,h})=
\begin{pmatrix}4+2i&0\\0&6-4i\end{pmatrix}.
$$
In this model evaluate the section by integrating each row along
$(y,-y)$ and taking its mean over the two column labels. The
compact generator translates the row label. The first two
factors act by the scalar $i^{-j}t^{5/2}$. This defines an
action on the two-dimensional span of the row translates.
As the integral of the sine is zero, the base section is
$$
S(t,j,k)=i^{-j}t^{5/2}c_k,\qquad
c_0=2+i,\quad c_1=3-2i.
$$
It obeys the parabolic law by multiplication of the scalar
factors. Its flat family is $S_s(t,j,k)=i^{-j}t^{s+1}c_k$.
Every coset sum in the model is entire in $s$. At $t=4$, $j=1$
the base-point coset sum is
$$
(-i)\,4^{5/2}(c_0+c_1)=32(-1-5i)=-32-160i.
$$
At $s=2$ the same sum doubles, since $4^{2-3/2}=2$.
Replacing $\mu(1)=-i$ with $\chi(1)=i$ reverses the sign.

On the target side take the toy kernel at each label $h$ to be
$i^{-j}t^{5/2}\sum_k f_{k,h}(0,0)$, using the same matrix.
Equip the target group $C_2$ with Haar mass $2$ per point and
use the quotient by the trivial subgroup. At the identity of
the source group the integral is
$2(4+2i)+2(6-4i)=20-4i$. Dividing by volume $4$ gives
$5-i=c_0+c_1$. Both sides carry the same scalar at general
$(t,j,k)$, so the equality also gives $-32-160i$ at the source
point above. With Haar mass $3$ per point the integral is
$30-6i$ and the volume is $6$, yielding the same mean. The
additive section integral keeps its mass-one interval.
If the division by target volume is dropped at mass $2$,
the right side at the identity is $20-4i$. If the additive
interval is instead assigned total mass $2$, the left side
doubles. These calculations check the two normalization operations independently.
The finite coset set models the algebra of the section and average. [Expository]

**Remark (the boundary and the consumers).** Holomorphic
continuation is in $s$ for a fixed flat family. Changing $m$ to
move $s_0$ changes the underlying theta and Weil data. Even at
fixed $m=2n$, continuation of the Eisenstein family by itself
would still require a proof of regularity at $s_0$ and of
identification with the theta average. The large-range proof
establishes neither at that boundary. Ichino's input supplies
both there under the original theta hypothesis.

In the archive `globalForm_of_siegelWeil` passes the resulting
`SiegelWeilFock D` to `global_form_frame_lattice` and transfers the
frame-lattice result to a self-dual lattice. The frame-lattice proof
uses the value field on the doubled mixed vector
$\delta(\Phi_1,\Phi_2)$. It passes the same value at $s_0$ to
`doubling_zeta_value_at_eisenstein_holomorphic_point`, with the inverse
character and the source cusp forms. The latter uses a source Haar
measure distinct in role from $m_H$. For
the diagonal vector $\delta(\Phi,\Phi)$,
`normSq_theta_modGrowth` uses both fields with the same target
Haar measure to obtain slice $L^2$ and the growth input for
seesaw. In these calls $m=n+t$ and $t>0$, so $r<t$ implies
$n+r<m$. The low-weight large-rank route of
[§19.6.1](#1961-conjugate-orientations-in-the-absolutely-convergent-range)
uses the separate Weil-range supplier. The growth and unfolding
arguments are explained in
[§19.6.2](#1962-square-integrability-and-moderate-growth-of-theta-slices)
and [§19.6.3](#1963-unfolding-the-doubling-basic-identity).

**Sources and scope.** Weil's Proposition 8, pp. 75–76, and
Theorem 5, pp. 76–77, give the classical convergence test and
the identity in the larger range with a mass-one target measure.
Li v2, §2.3, pp. 4–5, gives the unitary parameter conventions
and credits Ichino's Theorem 1.1 for $n<m\le 2n$. The reference to
Ichino's theorem follows Li's published-result attribution. For
$m>n$, Li's Theorem 2.3.1 gives the factor $1/2$ with Tamagawa measure.
Gan–Qiu–Takeda v3, §2.5, pp. 10–11, gives unitary Tamagawa
volume $2$ and §3.1, p. 14, uses the quotient average.
In this comparison $n$ is the parabolic block size of the
doubled source, and $m$ is the target rank.
[Paper] [Weil 1965](https://doi.org/10.1007/BF02391774) · [Ichino 2007](https://doi.org/10.1007/s00209-006-0045-8) · [Li v2](https://arxiv.org/pdf/2402.12159v2) · [Gan–Qiu–Takeda v3](https://arxiv.org/pdf/1207.4709v3)

The two published formulae and the Weil representation
proposition are hypotheses of the conditional theorem. The
reading of the assembly and its local steps is author-level R3
[Lean, read] in A2 SHA-256
`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`,
with Lean `v4.33.1` and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. The compact-Fock
and self-dual-lattice Iwasawa supplies and deeper analytic
lemmas enter at their cited interfaces. Independent review of
this section and Lean kernel replay are [Open].
[Declaration and reading record](../sources/SOURCES.md#chapter-19-two-ranges-for-the-fock-siegelweil-formula)

### 19.6.5 From the inert spherical sum to the standard local factor

**Motivation.** The open orbit in §19.6.3 gives a doubling integral with a section and a matrix coefficient. At an unramified inert place, the local factor of that integral can be evaluated with the stabilizer of a self-dual lattice given volume one. The local calculation below applies in the archive's half-plane $\operatorname{Re}s>n$, where $n$ is the dimension of the Hermitian space being doubled. The global unfolding has its own convergence bound, and the critical point in the Siegel–Weil calculation has its own range. For example, $s_0=(b-n)/2>n/2$ allows $s_0\le n$, with $b$ the target dimension. Here the parameter $s$ stays in the local far-right half-plane.

**Two local examples.** Take the unramified quadratic extension $\mathbb Q_3(i)/\mathbb Q_3$, with uniformizer $3$, residue sizes $q=3$ and $Q=9$. Indeed $T^2+1$ is irreducible and separable over $\mathbb F_3$. Conjugation fixes $3$ and $\sigma(i)-i=-2i$ is a unit, giving the residue involution condition in `IsUnramInv`. Use the Hermitian anti-identity model and its integral subgroup $K$. The constant zonal function $1$ has Satake coordinate $\alpha=3^{n-1}$ in the two ranks below. This is the archive's `isZonal_one` with a single coordinate. A local unramified character with sign $\epsilon$ is $a\mapsto \epsilon^{\operatorname{ord}(a)}$. We use the normalized section for this character. These are local models, with no global host or lift required. The identity and the coset calculations are proved or explained below. [Expository]

- **Dimension two, even restriction exponent.** Put $n=2$, $b=2$, $s=3$, and $\epsilon=1$. Then $X=3^{-8}$ is the section's weight per unit of Cartan length, $Y=3^{-7}$ is the geometric-series variable, and the Satake multiset is $\{3,1/3\}$. The three domain moduli are $3^{-7},3^{-6},3^{-8}$. The closed spherical sum, for the constant zonal function, is
  $$
  \frac{(1-3^{-8})(1+3^{-7})}{(1-3^{-6})(1-3^{-8})}
  =\frac{1+3^{-7}}{1-3^{-6}}.
  $$
  In the adelic notation put $z=s+1/2=7/2$. The upper-place norm gives $9^{-z}=3^{-7}$, so the two standard Euler factors are $(1-3^{-6})^{-1}$ and $(1-3^{-8})^{-1}$. The two factors of $d_v(2,2;s)$ are $(1-3^{-8})^{-1}$ and $(1+3^{-7})^{-1}$, at $2s+2$ and $2s+1$ respectively. Dividing gives the displayed sum. A constant coefficient $c(g)=2$ yields twice this value.

- **Dimension three, odd restriction exponent.** Put $n=3$, $b=3$, $s=4$, and $\epsilon=-1$. Now $X=-3^{-11}$ and $Y=-3^{-9}$. The Satake multiset is $\{9,1/9,1\}$, with domain moduli $3^{-9},3^{-7},3^{-11}$. At this $X$ the three polynomial factors in the spherical sum are $1+3^{-11},1-3^{-10},1+3^{-9}$. The three geometric factors contribute the reciprocals of $1+3^{-7},1+3^{-11},1+3^{-9}$. Thus the sum is
  $$
  \frac{(1+3^{-11})(1-3^{-10})(1+3^{-9})}
       {(1+3^{-7})(1+3^{-11})(1+3^{-9})}
  =\frac{1-3^{-10}}{1+3^{-7}}.
  $$
  Here $z=9/2$ gives $\epsilon\,9^{-z}=-3^{-9}$, so the adelic numerator has exactly those three geometric factors. The base-place denominator $d_v(3,3;s)$ has signs $-,+,-$ in its Euler parameters and arguments $11,10,9$. Its reciprocal is exactly the three displayed polynomial factors. The central Satake entry $1$ contributes the factor $(1+3^{-9})^{-1}$ before division. A constant coefficient $c(g)=3$ yields three times the displayed value.

One can also sum the cosets by length in these models. For a fixed $q$ take the trivial character and let real $s$ vary with $s>n$. The supplied length sum below then converges as a power series for positive $X=q^{-(2s+n)}$, hence absolutely on a disk about zero. The count at each length is finite since the sum is finite at some positive $X$. Its coefficients are determined by the closed form, using $Y=q^{n-1}X$. The signed $X$ in dimension three is inside the same geometric radius of convergence and uses the same length counts. At dimension two it becomes $(1+qX)/(1-q^2X)$ and at dimension three it becomes $(1+qX)/(1-q^4X)$. Expanding the geometric factor gives the length-zero coefficient $1$ and the length-$j$ coefficients $(q^2+q)q^{2(j-1)}$ and $(q^4+q)q^{4(j-1)}$, respectively, for $j\ge1$. These are coefficients of the A2 spherical sum. For example the length-one multiplicities are $12$ and $84$ at $q=3$. The two evaluations are also $1+12\cdot 3^{-8}\sum_{j\ge0}(3^{-6})^j$ and $1-84\cdot 3^{-11}\sum_{j\ge0}(-3^{-7})^j$. This expansion uses the archive's length generating function with zonal function $1$ and keeps the multiplicities of the individual cosets. [`UnramifiedDoublingIntegralInertPlace.lean`:109–139]

**Definitions.** Fix a host $D$ with CM extension $E/F$, a Hermitian space $A$ of dimension $n$ and a self-dual lattice $\Lambda$ (A2's $L$). At a place $v$ of $F$ write $G_v=U(A)(F_v)$ and let $K_v$ be `stabLoc`. The test function on $G_v$ is
$$
f_v(g)=\phi(\operatorname{ioAt}(g))\,c(g),\qquad
c(g)=\ell(\rho(g)x).
$$
Here $\operatorname{ioAt}$ is the graph embedding $g\mapsto(g,1)$ into the doubled local group. The section $\phi$ is in the normalized principal series for the finite-place character of $\chi^{-1}$ at $s$, right invariant under the doubled lattice stabilizer and equal to $1$ at the identity (`IsSphSecAt`). The coefficient certificate `IsSphCoef` includes boundedness, a common representation $\rho$, vector $x$ and linear functional $\ell$, a parameter certificate for every $w$ above $v$, and the relation $\ell(\rho(kg)x)=\ell(\rho(g)x)$ for $k\in K_v$. The parameter certificate implies $x$ is fixed by $K_v$. Here $b$ denotes the exponent in `ResEta`, equal to the target dimension in the Rallis application. The measure $\mu$ is Haar with $\mu(K_v)=1$.

At the inert place let $w$ be the unique place of $E$ above $v$. Write $q=|\mathcal O_F/v|$, $Q=|\mathcal O_E/w|=q^2$, $M=E_w$, and $\sigma$ for the local involution in the parameter chart. The group isomorphism $e\colon G_v\to G'$ carries $K_v$ to $K'$. Here $G'$ is `GU` in the archive, the group preserving the Hermitian anti-identity form, and $K'$ is `KU`, its integral subgroup. Let $G^{\mathrm d},P^{\mathrm d},K^{\mathrm d}$ denote the standard doubled group, its Siegel parabolic and its integral compact subgroup. For the determinant $a(p)$ of the Siegel Levi on the diagonal, the local spherical section $\Phi$ satisfies
$$
\Phi(pk)=\xi(a(p))\,q^{-2\operatorname{ord}_w(a(p))(s+n/2)}
\quad(p\in P^{\mathrm d},\ k\in K^{\mathrm d}),
$$
where $\xi=\operatorname{locChar}(\chi^{-1},w)$. This is `secVal` at $s+n/2$. Positive real bases in complex powers are evaluated using their real logarithm. Let $\varpi$ be the uniformizer from the same chart, $\epsilon=\xi(\varpi)$, and put
$$
X=\epsilon q^{-(2s+n)},\qquad Y=\epsilon q^{-(2s+1)}=q^{n-1}X.
$$
These are `varX` and `varY`. The base-change multiset $B_n(\alpha)$ consists of $\alpha_i,\alpha_i^{-1}$ for each $1\le i\le\lfloor n/2\rfloor$, and one $1$ if $n$ is odd. The indices in the archive are zero-based. The multiplicities are part of the multiset.

Write $\mathcal E(B,u)=\prod_{\beta\in B}(1-\beta u)^{-1}$, so that
$$
\begin{aligned}
\operatorname{stdL}(q,n,\alpha,\epsilon,z)&=\mathcal E(B_n(\alpha),\epsilon Q^{-z}),\\
\operatorname{dFac}(q,n,b,s)&=\prod_{j=0}^{n-1}
             (1-(-1)^{b+j}q^{-(2s+n-j)})^{-1}.
\end{aligned}
$$
The spherical-domain condition is $|Y|<1$, $|Y\alpha_i|<1$ and $|Y/\alpha_i|<1$ for every $i$. It controls the geometric series in the closed form and rules out the corresponding zero Euler denominators.

**Lemma 19.6.5a (the domain at the same parameters).** Suppose $q\ge2$, $|\epsilon|=1$ and $\operatorname{Re}s>n$. If $\max(|\alpha_i|,|\alpha_i^{-1}|)\le Q^{n/2}$ for all $i$, then `Domain` holds at $Y$ and $\alpha$.

**Proof.** The modulus of $q^{-(2s+1)}$ is $q^{-(2\operatorname{Re}s+1)}$. Also $Q^{n/2}=(q^2)^{n/2}=q^n$. Hence
$$
|Y|\max(|\alpha_i|,|\alpha_i^{-1}|)
\le q^{n-2\operatorname{Re}s-1}<1.
$$
The exponent is negative, including when $n=0$. The same estimate of $|Y|$ gives $|Y|<1$. This proves all clauses, with the paired clauses vacuous in dimensions zero and one. [`UnramifiedDoublingIntegralInertAdelic.lean`:21–47]

**Theorem 19.6.5b (the adelic inert local integral).** Assume the archive's standard-model input `UnramDoublingInert` and `ParamBoundOn` for $D$ on the nonsplit set. For every $A,\Lambda$ as above, take any Hecke character $\chi$ satisfying `ResEta` with exponent $b\in\mathbb N$, and any nonsplit $v$ at which $\chi$ is unramified at every $w$ over $v$. Take any normalized local Haar measure $\mu$, any $s$ with $\operatorname{Re}s>n$, any `IsSphSecAt` section $\phi$ for $\chi^{-1}$ and any `IsSphCoef` certificate for $(\operatorname{par},c)$ as above. Then $f_v$ is $\mu$-integrable and
$$
\int_{G_v} f_v(g)\,d\mu(g)=
\frac{\operatorname{LvTw}(\operatorname{par},\operatorname{val}\chi,v,s+1/2)}
     {\operatorname{dv}(E,n,b,v,s)}\,c(1).
$$
Here `ParamBoundOn` asserts that at every such place and every certified coefficient with $c(1)\ne0$, the multiset $\operatorname{par}(w)$ has cardinality $n$ and each of its entries has modulus at most $|\mathcal O_E/w|^{n/2}$. The conclusion is the nonsplit instance of `LocalZetaOn`. [Lean, read]

**Proof.**

1. **Use the chart of the given coefficient.** Choose a place $w$ above $v$ by lying over and read the parameter certificate of $x$ there. Its split alternative contradicts the chosen nonsplit condition. The other alternative supplies inertness and the same $\sigma,\varpi,e,\alpha$ for which $\rho'=\rho\circ e^{-1}$ makes $x$ a spherical Hecke eigenvector and $\operatorname{par}(w)=B_n(\alpha)$. Inertness gives the single upper prime: extension of $v$ is itself the prime $w$, so any upper prime containing that extension equals $w$. Taking the norm of the extended ideal in degree two gives $Q=q^2$. The valuation of the chart uniformizer is the nonzero value for order one, so the element is nonzero and can be used as a field unit. Relative unramifiedness follows from this inert prime ideal equality. [`UnramifiedDoublingIntegralInertAdelic.lean`:55–74 · `ExistsUniqueIsConjAt.lean`:21–34]

2. **Transport the section and character.** The doubled chart $f^{\mathrm d}$ appearing in `KerInert.exists_isSphSec` carries the doubled compact subgroup and the Siegel parabolic to their standard counterparts and intertwines both graph embeddings and the Levi determinants via the inert completion map. Set $\Phi=\phi\circ(f^{\mathrm d})^{-1}$. Right invariance and $\phi(1)=1$ reduce its value at $pk$ to the normalized inducing law. The absolute value of the transported Levi determinant is $q^{-2\operatorname{ord}_w(a(p))}$, since the residue size is $Q$. This gives the displayed `secVal` formula and
   $$
   \phi(\operatorname{ioAt}(g))=\Phi(\operatorname{io1}(e(g))).
   $$
   The quotient of two uniformizers has valuation one in multiplicative notation (order zero), so an unramified character has the same value on both. Thus $\xi(\varpi)=(\operatorname{val}\chi(w))^{-1}$. Restriction to the base ideles is the quadratic character to the $b$th power. At the inert place a base uniformizer has order one upstairs and the base quadratic character takes value $-1$ on it. It follows that $\epsilon=(-1)^b$, since the inverse of this sign equals itself. The local character has modulus one by its circle-valued construction. The equality of signs here still comes from the inverse character in the induced section. [`ExistsIsSphSec.lean`:24–66 · `NotIsSplitOfIsInertAt.lean`:352–393 · `RamificationIdxEqOneOfIsSquare.lean`:577–587]

3. **Keep the vector and split on its identity coefficient.** Put $C(h)=\ell(\rho'(h)x)$. By the chart and the same functional, $C(e(g))=c(g)$, $C(1)=\ell x$, and $C$ is left $K'$-invariant. The fixed vector gives right $K'$-invariance. For each $h$ take the Hecke function $1_{K'hK'}$. The double coset contains a finite positive number $N_h$ of cosets of the form $aK'$, by commensuration. Applying $\ell$ to its action on $x$ gives
   $$
   N_h C(h)=\lambda_\alpha(1_{K'hK'})\,\ell x,
   $$
   where $\lambda_\alpha$ is the eigencharacter of $x$. More generally, applying $\ell$ to any spherical Hecke action gives the corresponding Hecke sum of $C$. If $\ell x=0$, the displayed equality gives $C(h)=0$ for every $h$. The branch is a zero matrix coefficient. The adelic parameter certificate itself requires $x\ne0$ through `IsSatVecU`, so here it describes a functional with $\ell x=0$ on the certified vector. The integrand and sum are zero, with no division by $\ell x$ and no use of the parameter bound. If $\ell x\ne0$, the same Hecke equations show that $W=C/(\ell x)$ is bi-invariant, normalized by $W(1)=1$, and has eigencharacter $\lambda_\alpha$. Since $c(1)=\ell x\ne0$, `ParamBoundOn` now applies. Both $\alpha_i$ and $\alpha_i^{-1}$ occur in $\operatorname{par}(w)$, so both satisfy the bound with $Q^{n/2}$. The lemma gives `Domain` for precisely the character and complex parameter of Step 2. [`InvariantSphericalCoefficientEqZeroOrZonal.lean`:19–59 · `UnramifiedDoublingIntegralInertAdelic.lean`:75–92]

4. **Obtain the spherical `HasSum`.** The Cartan decomposition writes $h=k_1tk_2$ with $t=\operatorname{diag}(\varpi^{d_i})$. The graph-section formula gives $\Phi(\operatorname{io1}(h))=X^{\sum_i\max(d_i,0)}$. In particular multiplication on the right by $k\in K'$ leaves it unchanged. The local proof of `UnramDoublingInert` uses the equivalent matrix length formula, evaluates the spherical length sum with `hasSum_spherical`, and compares the eigenfunction in that sum with the given zonal function by their finite double-coset Hecke sums. A bi-invariant length weight is constant on each double coset. Its contribution is the weight times the sum over the individual cosets in that double coset. For a block $B=K'hK'$, the two weighted sums agree by the Hecke eigenvalue equation at the identity. Because the given zonal function and the weight are constant on $B$, the sum of the norms of those terms is the norm of the block sum. The same norm is bounded by the sum of the norms of the model eigenfunction terms on $B$. Summing this inequality over the blocks transfers absolute summability and then the value. This is `dosetSwap`, which retains the finite coset multiplicities. The length count, Iwasawa cells, Satake formula and Levi geometric summation enter here as named inputs. The result in `Domain` is integrability of $\Phi(\operatorname{io1}(h))W(h)$ and the value
   $$
   \prod_{j=0}^{n-1}(1-(-q)^j X)
   \prod_i\frac{1}{(1-Y\alpha_i)(1-Y/\alpha_i)}
   \begin{cases}
   1 & n\text{ even},\\
   (1-Y)^{-1} & n\text{ odd}.
   \end{cases}
   $$
   For Haar measure on $G'$ with $K'$ of mass one, each open coset $hK'$ has mass one. Integrability and right invariance bound every finite sum of the norms of the coset terms by the integral of the norm. This gives the absolute coset sum. Its sum is the integral, by the coset integration argument in Step 5. Multiplying the sum by $\ell x$ restores the original coefficient. In the zero case the zero sum gives the same `HasSum` statement directly. [`HasSumDoublingInert.lean`:21–51 · `UnramifiedDoublingIntegralInertPlace.lean`:109–142]

5. **Return to the original quotient and Haar measure.** Right invariance of both factors implies $f_v(gk)=f_v(g)$ for $k\in K_v$. The isomorphism $e$ takes the relation $a^{-1}b\in K_v$ to $(e a)^{-1}e b\in K'$ and induces a bijection $G_v/K_v\to G'/K'$. This means cosets $gK_v$ and $hK'$, with no normality required. Two choices of representative of the image coset differ by right multiplication by $K'$, hence give equal summands. The same map carries each block $K_v g K_v$ to its corresponding $K'e(g)K'$ and preserves the individual cosets in it. The finite-subset limits defining `HasSum` are transported by the quotient bijection. The sum therefore belongs to the original $f_v$ with its own normalized Haar measure $\mu$. For a right-invariant function with such a sum, the nonzero coset values have countable support and their norms are summable. On each open coset the function is constant and the mass is one by left invariance of Haar measure. Summing the integrals of the norms on these disjoint cosets gives integrability, using zero on the complement. Summing the complex integrals gives the original `HasSum` value. The same argument on $G'$ justified the integral-to-sum identification in Step 4. [`HasSumQuotientTransport.lean`:5–29 · `IntegralRightInvariantEqSumOpenSubgroupCosets.lean`:9–69 · `UnramifiedDoublingIntegralInertAdelic.lean`:93–115]

6. **Identify the very same local quotient.** For $z=s+1/2$ the positive-base norm identity gives $\epsilon Q^{-z}=\epsilon q^{-(2s+1)}=Y$. The standard Euler polynomial pairs each $\alpha_i$ with its inverse. If $n$ is even, $n\bmod 2=0$ and the multiset ends with the empty multiset. If $n$ is odd, $n\bmod 2=1$ and the singleton $\{1\}$ contributes $(1-Y)^{-1}$. These are the two branches of `closedForm_eq`. Independently, for each $0\le j<n$,
   $$
   (-q)^jX=(-1)^{b+j}q^{-(2s+n-j)}.
   $$
   Consequently the first product in Step 4 is $1/\operatorname{dFac}(q,n,b,s)$. All its factors are nonzero here since $2\operatorname{Re}s+n-j>0$. In adelic notation `LvTw` twists by the inverse of the supplied value family. At the single $w$ its argument in $\mathcal E$ is $(\operatorname{val}\chi(w))^{-1}Q^{-z}$ and its multiset is $\operatorname{par}(w)$. It is exactly `stdL` with the parameters used in the sum. At the base place $v$, `dv` takes the $j$th local factor of the family $\eta^{b+j}$ at $2s+n-j$. Unramifiedness makes that family a singleton there, and $\eta_v(\varpi_v)=-1$. Thus its $j$th Euler factor is the $j$th factor of `dFac`, at $s$. These identities hold entry by entry for every dimension. The adelic proof rewrites the ratio by `LvTw_div_dv_inert_eq_stdL`, substitutes the uniformizer character value, and rewrites $\ell x=c(1)$. In the zero branch A2 still states the same product times zero, using its total complex inverse; an Euler factor at a possible pole in that branch has no analytic role in the zero integral. This finishes `LocalZetaOn`, including the specified integrability. [`UnramifiedDoublingIntegralInertPlace.lean`:84–107 · `LvTwDivDvInertEqStdL.lean`:18–36 · `UnramifiedDoublingIntegralInertAdelic.lean`:115–117]

**What the hypotheses control.** In the dimension-two model keep $s=3$ and $Y=3^{-7}$ but test the algebraic parameter $\alpha=3^8$. Then $|Y\alpha|=3$ and $\sum_{j\ge0}(Y\alpha)^j$ fails the term test. Taking $\alpha=3^{-8}$ instead makes $|Y/\alpha|=3$. These are parameter tests of the implication to `Domain`. The tests leave open which parameters are realizable by an adelic coefficient satisfying the other hypotheses. They also explain why a pointwise rational expression alone gives no convergence evidence for the spherical series. For a shift test return to dimension three and keep $d_v(3,3;s)$ and the section fixed. Using $z=s=4$ would give $\epsilon Q^{-z}=-3^{-8}$. The three standard reciprocal factors would then have denominators $1+3^{-6},1+3^{-10},1+3^{-8}$. Each exceeds its counterpart at $z=9/2$ and gives a strictly smaller positive standard value. The same positive $d_v$ divides both, so the changed ratio differs strictly from the actual coset sum. [Expository]

**Literature.** The factor comparison with HKS (6.16) is in §19.5.1. [§19.6.5.1](#19651-the-lapidrallis-denominator-at-an-inert-place) ties it directly to the spherical doubling integral in Lapid–Rallis, p. 333 (22) and p. 334 Remark 3, on the odd-residue-characteristic range of their §7.

The public forwarder is `GlobalTheory.T.unramified_doubling_integral_inert_adelic`. Its result is used beside the split formula in the far-right Euler product (whose interface asks for $\operatorname{Re}s>n+1$). The source ledger records the local `UnramDoublingInert` producer, the parameter-bound supplier and the direct consumers. The conditional argument here is an author-level source reading of fixed A2, with the local chart, length and spherical Hecke inputs at the indicated interfaces. The scoped same-source preliminary review accepted the internal A2 chain. Distinct-source review and fixed-version Lean kernel replay remain [Open]. [Source ledger](../sources/SOURCES.md#chapter-19-the-unramified-inert-local-zeta-integral)

#### 19.6.5.1 The Lapid–Rallis denominator at an inert place

**Motivation.** A spherical intertwining operator and a spherical doubling integral can have the same denominator for different reasons. Section 19.5.1 identifies the Harris–Kudla–Sweet factor with the archive's $d_v$. For the integral itself, Lapid–Rallis place $d^{\mathcal V}$ in the denominator of Proposition 3, equation (22), on printed p. 333. The Hermitian line of Remark 3 on p. 334 contains the restriction to the whole base multiplicative group. Its value on a base uniformizer accounts for the sign when $b$ is odd. [Paper] [Lapid–Rallis, pp. 333–334](https://web.archive.org/web/20140907232426/http://www.math.huji.ac.il/~erezla/papers/13_LR.pdf#page=25)

**Two examples.** Use the local models of §19.6.5, with $E_w=\mathbb Q_3(i)$, $F_v=\mathbb Q_3$ and shared uniformizer $3$. The polynomial $T^2+1$ is irreducible and separable modulo $3$, so the extension is unramified with residue sizes $3$ and $9$. The antidiagonal Hermitian form gives the integral model. In either rank below the trivial representation has the single normalized spherical coordinate $\alpha=3^{n-1}$. Take $\omega(u)=(-1)^{b\operatorname{ord}_w(u)}$. We calculate (22) with the coefficient of value $1$, then restore the scalar $c(1)$. [Expository]

- **Even $b$.** Take $n=b=2$, $s=3$, $c(1)=2$. At a Siegel Levi determinant $3$ the spherical section has value $9^{-(3+1)}=3^{-8}$. In the order $j=1,2$ of Remark 3 the characters are $\eta_v,1$ at arguments $7,8$, giving the reciprocal denominator $(1+3^{-7})(1-3^{-8})$. The numerator has reciprocal $(1-3^{-6})(1-3^{-8})$, from $9^{-7/2}=3^{-7}$ and the entries $3,1/3$. Thus
  $$
  Z_{\mathrm{unit}}=\frac{1+3^{-7}}{1-3^{-6}}=\frac{547}{546},
  \qquad Z=2Z_{\mathrm{unit}}=\frac{547}{273}.
  $$
- **Odd $b$.** Take $n=b=3$, $s=4$, $c(1)=3$. At a Siegel Levi determinant $3$ the section has value $-9^{-(4+3/2)}=-3^{-11}$. The characters in the order of Remark 3 are $\eta_v,1,\eta_v$ at arguments $9,10,11$, giving the reciprocal denominator $(1+3^{-9})(1-3^{-10})(1+3^{-11})$. The numerator uses $-9^{-9/2}=-3^{-9}$ and the entries $9,1/9,1$. Its reciprocal is $(1+3^{-7})(1+3^{-11})(1+3^{-9})$. The last factor is from the extra entry $1$ at $s+1/2$. Hence
  $$
  Z_{\mathrm{unit}}=\frac{1-3^{-10}}{1+3^{-7}}=\frac{14762}{14769},
  \qquad Z=3Z_{\mathrm{unit}}=\frac{14762}{4923}.
  $$

**Definitions and comparison.** Fix an inert instance of Theorem 19.6.5b. Write $F_0=F_v$, $E_0=E_w$, $n=\dim_{E_0}A_v$, $q=|\mathcal O_{F_0}/\mathfrak p_{F_0}|$, and $Q=q^2$. Let $\eta_v$ be the quadratic character of $E_0/F_0$ and $\chi_w$ the local component of the archive character $\chi$. Use the same self-dual lattice, $K_v$, Haar measure $\mu$, section $\phi$, and coefficient $c$ as in `LocalZetaOn`. In the paper comparison assume odd residue characteristic and use the integral models for this lattice and its double. [Paper] [Lean, read]

| Datum | Lapid–Rallis, printed page | Fixed A2 |
|---|---|---|
| Space and parabolic | pp. 313–314, $\dim_{E_0}\mathcal V=n$, doubling with $h\oplus(-h)$, stabilizer of $V^\Delta=\{(u,u)\}$ | $n=A.\mathrm{rank}$, `dblSp A`, `siegelH` |
| Levi and section | pp. 314–315 and 320, $\Delta=\det_{V^\Delta}$ and normalized induction from $\omega\lvert\cdot\rvert_{E_0}^{s}$ | `aH`, `IsSphSecAt` for $\chi^{-1}$ at $s$, `secVal` at $s+n/2$ |
| Character and units | pp. 314 and 332, $\omega$ unramified on $E_0^\times$, $\omega^0=\left.\omega\right\rvert_{F_0^\times}$ | $\omega=\chi_w^{-1}$ via `charAt` and `locChar`; `UnrAt` gives triviality on both unit groups, and `ResEta` gives $\omega^0=\eta_v^b$ |
| Embedding and coefficient | pp. 314–315, left quotient of $G\times G$ by $G^\Delta$, with $\omega(\kappa)$ and dual pairing | `ioAt` uses $(g,1)$ where $\kappa=1$, and `IsSphCoef` gives $c(g)=\ell(\rho(g)x)$ |
| Normalizations | pp. 332–334, spherical section of value $1$, spherical vectors with pairing $1$, and spherical Haar scale | $\phi(1)=1$, $\mu(K_v)=1$, and `hasSum_doubling_inert` restores $c(1)$ |
| Numerator | pp. 312–313 and 332–333, $L^{\mathcal V}(s+1/2,\pi\times\omega)$ via standard base change to $\mathrm{GL}_n(E_0)$ | `bcParam`, `stdL` uses $Q$ and $z=s+1/2$, and `LvTw` inverts its input value family |
| Denominator | p. 333, (22), and p. 334, Remark 3, $d^{\mathcal V}(\omega,s)=\prod_{j=1}^n L_{F_0}(2s+j,\omega^0\eta_v^{n-j})$ | `LFun.dv` with index $i=n-j$, exponent $b+i$, base residue size $q$, and argument $s$ |

**Theorem 19.6.5c (translation of the spherical normalization).** For every odd-residue-characteristic inert instance of Theorem 19.6.5b with the conventions just specified, take $\omega=\chi_w^{-1}$. The Hermitian denominator of Lapid–Rallis, Proposition 3 and Remark 3, satisfies the meromorphic identity
$$
d^{\mathcal V}(\omega,s)=b_n(s,\omega)=d_v(n,b;s).
$$
Here $b_n$ is the local Harris–Kudla–Sweet factor of (6.16), and $d_v$ means `LFun.dv` where the reciprocal Euler factors are defined analytically. If $c(1)\ne0$, the normalized $c/c(1)$ is the spherical coefficient of the irreducible spherical representation with the given Hecke character. The Lapid–Rallis integral for this coefficient is the `LocalZetaOn` integral divided by $c(1)$. Restoring this scalar gives
$$
\int_{G_v}\phi(\operatorname{ioAt}(g))c(g)\,d\mu(g)
=\frac{\operatorname{LvTw}(\operatorname{par},\operatorname{val}\chi;v,s+1/2)}
 {d_v(n,b;s)}\,c(1)
 \qquad(\operatorname{Re}s>n).
$$
The paper's formula starts in its convergence region and extends meromorphically. Absolute integrability throughout the archive's half-plane and the zero coefficient branch are supplied by the fixed A2 theorem. [Paper] [Lean, read]

**Proof.**

1. **Section.** The inert chart of the original lattice and the doubled chart used by `KerInert.exists_isSphSec` transport both compact groups, the graph, the Siegel parabolic and its determinant. The Gram matrix in a basis of the self-dual lattice is unimodular, hence the forms reduce nondegenerately. Apply the Hermitian modulus formula of LR p. 320 to the doubled space and its diagonal isotropic subspace. Their dimensions are $2n$ and $n$, so the parabolic modulus is $|\Delta|_{E_0}^n$. The normalized section transforms by $\omega(\Delta)|\Delta|_{E_0}^{s+n/2}$. Since $|\Delta|_{E_0}=Q^{-\operatorname{ord}_w(\Delta)}$, this is A2's `secVal`. On the decomposition into the Siegel parabolic times the doubled compact from p. 315, this transformation and the value $1$ at the identity determine the spherical section. The parameter of the section is exactly $s$. The half-shift occurs in the standard factor of (22).

2. **Integral and scalar.** Every class in the left quotient of $G_v\times G_v$ by $G^\Delta$ has the unique representative $(g_2^{-1}g_1,1)$. The quotient measure becomes Haar on $G_v$ since the two right actions on the quotient become left and right translations. Choose the Haar scale of the unramified calculation, $\mu(K_v)=1$. In the compact anisotropic computation on p. 333 the integral of the constant normalized data is $1$, exhibiting this scale. The compact in the doubled group fixes the section. The compact of mass $1$ in the integral lies in $G_v$. On $(g,1)$, the second-slot determinant in $\kappa$ is $1$, so the factor $\omega(\kappa)$ is $1$.

   For each $g$, let $h_g$ be the indicator of $K_vgK_v$ and $N_g$ the positive number of cosets $yK_v$ therein. Pairing the Hecke eigenvector equation with $\ell$ gives $N_gc(g)=\lambda(h_g)c(1)$, as in `coeff_zero_or_zonal`. Thus $c$ vanishes if $c(1)=0$. For $c(1)\ne0$, take the irreducible smooth spherical constituent of the normalized unramified principal series with the given Hecke character. Spherical Satake classification supplies this constituent and its one-dimensional fixed line. Compact averaging extends the functional on the line to a fixed vector of the smooth dual; choose its pairing with the spherical vector to be $1$. Its matrix coefficient then satisfies $N_gc_{\mathrm{unit}}(g)=\lambda(h_g)$. Hence $c_{\mathrm{unit}}=c/c(1)$ pointwise. This uses a classical spherical constituent even when the ambient A2 representation $\rho$ is arbitrary. [Mínguez, Theorem 2.3 and Proposition 2.6, author PDF pp. 6–8](https://albertominguez.com/papers/minguez_unramified_unitary_groups.pdf#page=6)

3. **Standard factor.** In `SatU` the torus element $t_a$ has exponents $(a_1,\ldots,a_m,0,-a_m,\ldots,-a_1)$, with the middle $0$ only for odd $n$. The determinant on the upper triangular unipotent Lie algebra, after extension to $E_0$, has exponent $\sum_j(n+1-2j)d_j=2\sum_i(n+1-2i)a_i$ for this diagonal with exponents $d_j$. Taking its base absolute value and square root gives the half-modulus $\prod_i q^{-(n+1-2i)a_i}$. The inner cosets at fixed $a$ in `SatU` correspond to the cosets $u(N\cap K_v)$ in the upper unipotent $N$ by $u\mapsto t_a uK_v$. Their sum is the $N$-integral when $N\cap K_v$ has volume $1$. Thus the outer weight in `SatU` is the normalized Satake weight $\delta^{1/2}(t_a)\prod_i\alpha_i^{a_i}$. The spherical constituent of Step 2 has inducing coordinates $\alpha_i$. The standard quadratic base change sends them to reciprocal pairs with one extra $1$ in odd dimension. On the dual diagonal the involution reverses and inverts the entries, and restriction from base Frobenius to extension Frobenius sends $t\rtimes\mathrm{Frob}_{F_0}$ to the matrix $t\theta(t)$. Its multiset is `bcParam n α`. This is the standard transfer used on LR p. 332. With $z=s+1/2$, a factor is $(1-\beta\,\omega(\varpi)Q^{-z})^{-1}$. Since `LvTw` inverts the supplied family $\operatorname{val}\chi$, the numerator in `LvTw_div_dv_inert_eq_stdL` agrees with this product. Rank zero has empty products and the trivial group. [Mínguez, Theorems 2.4 and 4.1, author PDF pp. 6–7 and 17](https://albertominguez.com/papers/minguez_unramified_unitary_groups.pdf#page=17)

4. **Denominator.** Since $\omega$ is unramified upstairs it is trivial on $\mathcal O_{F_0}^\times$. The ramification index is one, so the base uniformizer is also a uniformizer upstairs. By `ResEta.val_of_isInertAt` and `KerInert.sphSec_inert` its value is $\omega(\varpi)=\chi_w(\varpi)^{-1}=(-1)^b$. Therefore $\omega^0=\eta_v^b$. With $i=n-j$ the Hermitian line of Remark 3 has argument $2s+n-i$ and character $\omega^0\eta_v^i=\eta_v^{b+i}$. This is the corresponding term of HKS (6.16) and of `LFun.dv` by the comparison in §19.5.1. Equation (22) is consequently the same quotient, for either parity of $b$. Theorem 19.6.5b evaluates the same integral at every $\operatorname{Re}s>n$ and supplies integrability there. Its nonzero branch is in the spherical domain, and the zero branch has identically zero integrand.

   The normalization of the quotient Haar measure in (22) can also be recovered in every rank from the comparison. If its pushforward were $t\mu$ with $t>0$, take the trivial spherical representation, trivial $\omega$ and sufficiently large real $s$. The LR right-hand side and the fixed A2 formula with $b=0$ are the same nonzero quotient, by the preceding factor comparison. The integrands agree pointwise and rescaling gives $t$ times the A2 integral. Dividing by the nonzero value forces $t=1$. [HKS (6.16), p. 970](https://doi.org/10.1090/S0894-0347-96-00198-1) · [Lapid–Rallis, p. 334](https://web.archive.org/web/20140907232426/http://www.math.huji.ac.il/~erezla/papers/13_LR.pdf#page=26)

**Deleting the character restriction.** Keep the even example's group, trivial character, section, normalized Haar and $s=3$, use $c(1)=1$, and set the comparison exponent to $b=3$. This is an unramified spherical input satisfying $\omega|_{\mathcal O_{F_0}^\times}=\eta_v^3|_{\mathcal O_{F_0}^\times}$, with different values on $3$. The actual denominator keeps characters $\eta_v,1$ in the order $j=1,2$, whereas $d_v(2,3;3)$ uses $1,\eta_v$. The proposed quotient using $b=3$ divided by the actual integral is
$$
\frac{(1-3^{-7})(1+3^{-8})}{(1+3^{-7})(1-3^{-8})}\ne1.
$$
The bottom product exceeds the top product by $2(3^{-7}-3^{-8})>0$. All other local data, including the numerator, are fixed. As a separate scale check, replacing $\mu$ by $2\mu$ doubles the same nonzero integral with the section and coefficient fixed. [Expository]

**Consumer and scope.** In `LocZetaInertAd.localZetaOn_inert`, `sphSec_inert` supplies both character identities. The final rewrite at lines 115–117 takes the Haar integral from the transported coset sum, applies `LvTw_div_dv_inert_eq_stdL` and restores $c(1)$. The same nonsplit clause enters `eulerRight_of_unramifiedDoubling`, lines 29–44, with the same place, section and coefficient. The comparison includes odd $b$ on the common domain. LR §7 explicitly assumes odd residue characteristic. At residue characteristic two, §19.6.5 gives the A2 identity under its named inputs. The ledger records the fixed declarations, source pages and review status. [Lean, read] [Source ledger](../sources/SOURCES.md#chapter-19-the-lapidrallis-denominator-at-an-inert-place)

### 19.6.6 How bounded zonal functions constrain Satake parameters

**Motivation.** The local formula in §19.6.5 needs a bound on the Satake parameters of the given matrix coefficient. In the standard inert model the bound comes from comparing two convergence statements. The constant zonal function counts cosets by degree. A single upper bound for the given zonal function $w$ then gives its weighted sum a common disk of absolute convergence. A parameter that is too large, or too small, puts a denominator zero inside that disk. The local integral formula gives the identity that makes such a zero impossible.

**Two hand calculations.** Use the unramified quadratic extension $\mathbb Q_3(i)/\mathbb Q_3$. The polynomial $T^2+1$ is irreducible and separable modulo $3$. The involution preserves the valuation, fixes the uniformizer $3$, and sends $i$ to $-i$, with $-2i$ a unit. The upper residue field has nine elements, so $q=3$. Use the Hermitian anti-identity model and $w(g)=1$ on its unitary group. The A2 declaration `isZonal_one` gives the single coordinate $\alpha=3^{n-1}$ in each of the following ranks. Thus $C=1$ is a uniform bound for the actual function. Here $c=q^{n-1}$, $Y=cX$, $N$ is the numerator and $P$ the denominator of the closed form. The lower bound on the convergence radius is $R=c^{-2}$, and $\delta=(cM)^{-1}$ with $M=1+|\alpha|+|\alpha^{-1}|$ is an initial radius supplied by the proof. The calculations of the series use the local integral input specified below. [Expository] [`GaussianBinomialClosedForm.lean:125–140`](../sources/SOURCES.md#chapter-19-the-bound-from-a-bounded-zonal-function)

- **Even dimension $n=2$.** Here $c=3$, $\alpha=3$, $M=13/3$, $\delta=1/13$ and $R=1/9$. The numerator and denominator are
  $$
  N(X)=(1-X)(1+3X),\qquad P(X)=(1-9X)(1-X).
  $$
  The raw candidate poles are $1/9$ and $1$. The numerator roots are $1$ and $-1/3$. The factor $1-X$ cancels, and the numerator at $X=1/9$ is $(8/9)(4/3)=32/27$. On the open disk the sum is
  $$
  \frac{1+3X}{1-9X}=1+\sum_{j\ge1}12\cdot 9^{j-1}X^j.
  $$
  For example $x=1/27$ lies in the initial interval, where $Y=1/9$ and the three domain moduli are $1/9,1/3,1/27$. The sum there is $(10/9)/(2/3)=5/3$. The grouped terms at $X=1/9$ are $12/9$ for every $j\ge1$, so the radius is exactly $1/9$ in this model. The bound reads $|3|=3$ and $|1/3|\le3$. The upper-place multiset is $\{3,1/3\}$ and the consumer's bound is $9^{2/2}=9$.

- **Odd dimension $n=3$.** Now $c=9$, $\alpha=9$, $M=91/9$, $\delta=1/91$ and $R=1/81$. The numerator and denominator are
  $$
  N(X)=(1-X)(1+3X)(1-9X),\qquad
  P(X)=(1-81X)(1-X)(1-9X).
  $$
  The raw candidate poles are $1/81$, $1$ and $1/9$. The last comes from the extra odd factor $1-Y$. The numerator roots are $1$, $-1/3$ and $1/9$. The two common factors cancel in the quotient near zero. At $X=1/81$ the numerator is $(80/81)(28/27)(8/9)$, which is nonzero. The sum on the open disk is
  $$
  \frac{1+3X}{1-81X}=1+\sum_{j\ge1}84\cdot81^{j-1}X^j.
  $$
  At $x=1/243$ the domain moduli are $1/27,1/3,1/243$. The sum is $(82/81)/(2/3)=41/27$. At $X=1/81$ the grouped terms are $84/81$ for every $j\ge1$, giving exact radius $1/81$. The bound reads $|9|=9$ and $|1/9|\le9$. The multiset is $\{9,1/9,1\}$, with upper-place bound $9^{3/2}=27$.

For each series expansion, absolute convergence of the constant-function sum at any positive $r<R$ makes each degree fiber finite: every coset in degree $j$ contributes the same positive $r^j$. Grouping the sum by degree therefore gives a power series whose coefficients are the coset counts. Equality near zero and uniqueness of power-series coefficients give the displayed counts by expanding the geometric factor. In particular the first positive-degree counts are $12$ and $84$. The uncancelled poles on $|X|=R$ account for equality in the parameter bound. The proof below gives the absolute convergence used here.

**Definitions and local input.** Fix a complete field $L$ with the archive's multiplicative discrete valuation into $\{0\}\cup\operatorname{Multiplicative}(\mathbb Z)$, a uniformizer $\varpi\in L^\times$, a ring endomorphism $\sigma$ and $q,n\in\mathbb N$. The hypothesis `IsUnramInv` says that $\sigma$ is an involution preserving the valuation, $\sigma(\varpi)=\varpi$, the order of $\varpi$ is $1$, and some integral element differs from its conjugate by a unit. Also $q\ge2$ and the residue field has cardinality $q^2$. Write $G=GU(\sigma,n)$ for the group preserving the Hermitian anti-identity matrix and $K=KU(\sigma,n)$ for its integral subgroup.

For $\alpha=(\alpha_i)_{0\le i<\lfloor n/2\rfloor}$ in $\mathbb C^\times$, `IsZonal` for $w:G\to\mathbb C$ means $K$-bi-invariance, $w(1)=1$, and
$$
(h\cdot w)(1)=\operatorname{Sat}_U(h)(\alpha)
$$
for every spherical Hecke function $h$, with the action and normalized Satake evaluation of A2. The boundedness hypothesis is $\exists C\in\mathbb R\ \forall g\in G,\ |w(g)|\le C$. In particular $C\ge1$. The actual `TrivialBound` conclusion is
$$
(q^2)^{-(n-1)/2}\le|\alpha_i|\le(q^2)^{(n-1)/2}
\qquad\text{for every }i.
$$
When $n\ge2$, positivity and $\alpha_i\ne0$ make this equivalent to $|\alpha_i|,|\alpha_i^{-1}|\le c=q^{n-1}$. The index set is empty for $n=0,1$, so the formal lower and upper bounds demand no comparisons there. [`StatementF.lean:14–27` · `GaussianBinomialClosedForm.lean:31–33` · `TrivialParameterBound.lean:10–11,25–29`](../sources/SOURCES.md#chapter-19-the-bound-from-a-bounded-zonal-function)

The proof assumes `UnramDoublingInert`. In its domain clause, for the normalized Haar measure $\mu(K)=1$, an unramified character $\chi:L^\times\to\mathbb C^\times$, a complex $s$ and a spherical section $\Phi$ in the doubled group, put
$$
X=\chi(\varpi)q^{-(2s+n)},\qquad Y=\chi(\varpi)q^{-(2s+1)}.
$$
Unramified here means trivial on valuation units. The spherical section has value $\chi(a)q^{-2\operatorname{ord}(a)(s+n/2)}$ on a Siegel-parabolic times compact decomposition, with $a$ the Levi determinant. The domain is
$$
|Y|<1,\qquad |Y\alpha_i|<1,\qquad |Y/\alpha_i|<1\quad\text{for every }i.
$$
In this domain the graph-section integrand $\Phi(\operatorname{io1}(g))w(g)$ is integrable, and its integral is the closed form with numerator
$$
N(X)=\prod_{j=0}^{n-1}(1-(-q)^jX)
$$
and, when $Y=cX$, denominator
$$
P_\alpha(X)=\prod_i(1-cX\alpha_i)(1-cX/\alpha_i)
\begin{cases}
1 & n\text{ even},\\
1-cX & n\text{ odd}.
\end{cases}
$$
The full input also contains the signed-character Euler-factor comparison and a separate integral-equals-one clause for $n\le1$. The bound uses the integrability and closed-form components of the domain clause. It can therefore choose arbitrary nonzero $\chi(\varpi)$, including values of modulus different from one. The earlier section explains the local evaluation and the coset-integral conversion used here. [`GaussianBinomialClosedForm.lean:14–65`](../sources/SOURCES.md#chapter-19-the-bound-from-a-bounded-zonal-function) · [Local calculation in §19.6.5](#1965-from-the-inert-spherical-sum-to-the-standard-local-factor)

**Lemma 19.6.6a (one grading for the sections).** For $n\ge1$, the cosets $a=gK$ admit a degree $d(a)\in\mathbb N$ such that each $X\ne0$ can be realized by a spherical section with $Y=cX$ whose graph pullback is right $K$-invariant and has value $X^{d(a)}$ on $a$.

**Proof.** Choose a representative $a_{\mathrm{out}}$ and a Cartan decomposition $a_{\mathrm{out}}=k_1 t k_2$ with $t=\operatorname{diag}(\varpi^{d_j})$. Set $d(a)=\sum_j\max(d_j,0)$ using these choices, before choosing $X$. For given $X\ne0$, set $s=0$ and $\chi(u)=(Xq^n)^{\operatorname{ord}(u)}$. Additivity of the order gives a character, trivial on units and with $\chi(\varpi)=Xq^n$. The section exists: two Siegel-parabolic times compact decompositions differ on the parabolic side by an element of the intersection, whose Levi determinant is a valuation unit. The determinant and the determinant of the inverse are integral there. Thus the section value is independent of the decomposition, and the A2 construction assigns zero outside this product set. The variable formulas give $\chi(\varpi)q^{-n}=X$ and $\chi(\varpi)q^{-1}=cX$. The graph diagonal formula evaluates the pullback as $X^{\sum_j\max(d_j,0)}$. Multiplying $k_2$ on the right by any element of $K$ gives the same value, so the graph pullback is constant on each coset. [`SatakeTrivialBoundOfBoundedZonalSphericalUnitary.lean:134–164` · `HasSumUnramifiedZetaSumUnitaryInert.lean:27–34,53–65,92–99` · `GaussianBinomialClosedForm.lean:83–110`](../sources/SOURCES.md#chapter-19-the-bound-from-a-bounded-zonal-function)

**Lemma 19.6.6b (continue the product identity).** Let $d:I\to\mathbb N$, $b:I\to\mathbb C$, $\delta,R>0$, and let $P,N$ be entire. Suppose $\sum_a |b(a)|r^{d(a)}$ is finite for every $0<r<R$ and
$$
\left(\sum_a b(a)x^{d(a)}\right)P(x)=N(x)\qquad(0<x<\delta),
$$
with sums on the displayed initial interval understood where the identity is supplied. Then $F(X)=\sum_a b(a)X^{d(a)}$ is holomorphic on $|X|<R$ and $F(X)P(X)=N(X)$ there. In particular $P(X)\ne0$ at any point of that disk where $N(X)\ne0$.

**Proof.** The sums over $I$ are limits over finite subsets. The summable majorant at any one positive radius below $R$ also implies that the support of $b$ is countable. For any $X_0$ with $|X_0|<R$ take $r=(|X_0|+R)/2$. On $|X|<r$ the polynomial terms are bounded by the summable family $|b(a)|r^{d(a)}$. The finite sums converge uniformly there, by the uniform bound on their tails, to a holomorphic function. The difference $FP-N$ is holomorphic on the whole disk. It vanishes on $0<x<\min(\delta,R)$, a sequence of zeros of which can tend to $0$ inside the disk. The identity theorem gives $FP=N$ on the connected disk. If $P(X)=0$ there, evaluating the product forces $N(X)=0$. [`GradedSeriesMulNeZero.lean:7–44`](../sources/SOURCES.md#chapter-19-the-bound-from-a-bounded-zonal-function)

**Theorem 19.6.6 (bounded zonal functions give the trivial Satake bound).** Assume `UnramDoublingInert`. For every $L,\varpi,\sigma,q,n$ with the complete valued-field structure and `IsUnramInv` specified above, every $\alpha$ of length $\lfloor n/2\rfloor$ in $\mathbb C^\times$, and every $w:G\to\mathbb C$ satisfying `IsZonal` for this same $\alpha$ and admitting a single uniform bound on $G$, the tuple $\alpha$ satisfies `TrivialBound`. In dimensions $n\ge2$ this is the pair of inequalities $|\alpha_i|\le q^{n-1}$ and $|\alpha_i^{-1}|\le q^{n-1}$.

**Proof.** For $n=0,1$ there is no index $i$, and the proof returns immediately. In dimension zero the polynomials are both $1$. In dimension one the odd factor remains: $c=1$, $N(X)=P_\alpha(X)=1-X$. The domain quotient is $1$ for $|X|<1$. The separate rank-at-most-one integral clause is an input and has no role in the vacuous parameter conclusion.

For $n\ge2$, use the degree of Lemma 19.6.6a and set $R=q^{-2(n-1)}=c^{-2}$. The integral proof uses the Borel structure and Haar measure normalized by the open compact $K$. Each coset $gK$ has mass one by left invariance. We use the integral-to-summability and integral-equals-sum results of §19.6.5 for right $K$-invariant functions. The summability in this step is over individual cosets, with all their multiplicities. [`SatakeTrivialBoundOfBoundedZonalSphericalUnitary.lean:168–183`](../sources/SOURCES.md#chapter-19-the-bound-from-a-bounded-zonal-function)

1. **Count with the constant zonal function.** The constant function $1$ has coordinates $\alpha_i^0=q^{n-1-2i}$ from `isZonal_one`. The index range gives $0\le n-1-2i\le n-1$. Hence both $|\alpha_i^0|$ and $|(\alpha_i^0)^{-1}|$ are bounded by $c$. For $0<r<R$, use Lemma 19.6.6a with $X=r$. Now $|Y|c=c^2r<1$, and $c\ge1$, so all three domain inequalities hold for $\alpha^0$. Apply the integrability clause of `UnramDoublingInert` to the section and the constant function. The sum of the norms of its coset values is finite:
   $$
   \sum_{a\in G/K} r^{d(a)}<\infty.
   $$
   With the original $w$ and its one bound $C$ we have
   $$
   \sum_{a\in G/K}|w(a_{\mathrm{out}})|r^{d(a)}
   \le C\sum_{a\in G/K}r^{d(a)}<\infty.
   $$
   This estimate uses the local integral for the constant function before requiring any bound of size $c$ for the parameters of $w$. [`SatakeTrivialBoundOfBoundedZonalSphericalUnitary.lean:185–197,220–225`](../sources/SOURCES.md#chapter-19-the-bound-from-a-bounded-zonal-function)

2. **Get the initial identity with that same $w$.** Take $M=1+\sum_i(|\alpha_i|+|\alpha_i^{-1}|)$. It bounds $1$ and every coordinate modulus and inverse modulus. Put $\delta=(cM)^{-1}$. For real $0<x<\delta$, choose the section for $X=x$ and $Y=cx$. Now $|Y|M<1$ gives the domain for this $\alpha$. The section times $w$ is right $K$-invariant by Lemma 19.6.6a and bi-invariance of $w$. The integrability and integral identity for this section and this $w$, converted to the coset sum, give $F_w(x)=N(x)/P_\alpha(x)$ with $F_w(X)=\sum_a w(a_{\mathrm{out}})X^{d(a)}$. Here integrability gives absolute summability even if $x\ge R$ lies in the initial interval. Each denominator factor is nonzero on $|X|<\delta$ by the same domain inequalities. Multiplying out the reciprocals gives
   $$
   F_w(x)P_\alpha(x)=N(x).
   $$
   The A2 proof starts with this identity on the positive real interval. By holomorphy and uniqueness it is also an identity on the small disk $|X|<\min(\delta,R)$. [`SatakeTrivialBoundOfBoundedZonalSphericalUnitary.lean:74–102,117–130,199–218`](../sources/SOURCES.md#chapter-19-the-bound-from-a-bounded-zonal-function)

3. **Exclude zeros on the larger open disk.** The estimate in Step 1 gives Lemma 19.6.6b with the coefficients of $w$. Thus the product identity holds on $|X|<R$ regardless of whether the initial domain inequalities were available there. For $0\le j<n$ one has
   $$
   |(-q)^jX|=q^j|X|\le q^{2(n-1)}|X|<1.
   $$
   Every numerator factor is nonzero there, so $P_\alpha$ has no zero in the disk. This simultaneously excludes zeros of every paired factor and, in odd dimension, of $1-cX$. Its possible zero $X=1/c$ is outside the disk since $c>1$. The continued identity is between holomorphic $F_wP_\alpha$ and $N$. A2's total complex inverse gives an algebraic value at a zero of a denominator. That value has no role here: the reciprocal cancellation was on the initial domain, and uniqueness was applied to the product with the polynomial $P_\alpha$. Division on the larger disk is justified only after the zero exclusion. [`SatakeTrivialBoundOfBoundedZonalSphericalUnitary.lean:104–113,219–227` · `GradedSeriesMulNeZero.lean:24–44`](../sources/SOURCES.md#chapter-19-the-bound-from-a-bounded-zonal-function)

4. **Read both reciprocal factors.** For each $i$, the points
   $$
   X_i^+=\frac{1}{c\alpha_i},\qquad X_i^-=\frac{\alpha_i}{c}
   $$
   annihilate $1-cX\alpha_i$ and $1-cX/\alpha_i$, respectively. If $|\alpha_i|>c$, then $|X_i^+|=(c|\alpha_i|)^{-1}<R$. If $|\alpha_i^{-1}|>c$, then $|X_i^-|=(c|\alpha_i^{-1}|)^{-1}<R$. Either strict violation would put a denominator zero inside the disk. The result is the weak bound on both moduli and hence the stated `TrivialBound`. The proof gives absolute convergence for radii strictly below $R$, and equality in the bound places the corresponding zero on the boundary. The examples exhibit that equality with an actual bounded $w$. [`SatakeTrivialBoundOfBoundedZonalSphericalUnitary.lean:24–70,219–227`](../sources/SOURCES.md#chapter-19-the-bound-from-a-bounded-zonal-function)

**Deleting boundedness.** [Expository] In the same rank-two field model use the test tuple $\alpha=9$. Then $Y=3X$ and
$$
P_\alpha(X)=(1-27X)(1-X/3),\qquad N(X)=(1-X)(1+3X).
$$
Here $R=1/9$ and the candidate poles are $1/27$ and $3$. The initial bound from $M=1+9+1/9$ gives $\delta=3/91<1/27$. At $X=1/27$ the second factor is $80/81$, and $N(1/27)=(26/27)(10/9)=260/243$. Thus the first pole is inside the common disk with no numerator cancellation. Taking $\alpha=1/9$ switches the two denominator factors and tests violation by the inverse modulus.

The unboundedness deletion has a zonal model. A2's `exists_zonalSphericalFunction_unramifiedUnitary` accepts every nonzero tuple in this chart. It defines the normalized value on $KgK$ by evaluating its Hecke indicator at $\alpha$ and dividing by the finite positive number of cosets in $KgK$. It supplies a function for $\alpha=9$ with all the required local and zonal data. Under the same integral input its initial sum has the displayed numerator and denominator. If this function admitted a uniform bound, the product would extend to $X=1/27$ and yield $0=260/243$. One can also see the growth on the degree fibers. Absolute summability for this witness at every $0<x<\delta$ follows from its own local integral. On a smaller disk the same positive-radius majorants justify grouping by degree and comparing coefficients at zero. The initial quotient decomposes as
$$
-\frac13+\frac{13/12}{1-27X}+\frac{1/4}{1-X/3}.
$$
In degree $j\ge1$ the sum of its values is $(13/12)27^j+(1/4)3^{-j}$. Dividing by the rank-two count $12\cdot9^{j-1}$ gives a mean at least $(13/16)3^j$. A common bound on the individual absolute values would bound all these means. This uses the same $w$ throughout, and singles out boundedness as the missing hypothesis. [`ExistsZonalSphericalFunctionUnramifiedUnitary.lean:52–95`](../sources/SOURCES.md#chapter-19-the-bound-from-a-bounded-zonal-function)

**The original `ParamBoundOn` consumer.** Take any host $D:D7$, Hermitian space $A$ of rank $n$ with a self-dual lattice, nonsplit base place $v$, and the given `IsSphCoef` certificate for $(\operatorname{par},f)$ with $f(1)\ne0$. This certificate supplies a bounded $f$, a representation $\rho$, a vector $x$, a functional $\ell$ with $f(g)=\ell(\rho(g)x)$, left stabilizer invariance and a parameter certificate for each upper prime $\mathfrak w\mid v$. For this $\mathfrak w$, nonsplitting eliminates the split alternative. The inert certificate gives the chart $e:G_v\to GU(\sigma,n)$, the uniformizer and involution, the same vector $x$ as a Satake vector for $\rho'=\rho\circ e^{-1}$, and $\operatorname{par}(\mathfrak w)=B_n(\alpha)$. The chart matches the lattice stabilizer with $K$. The normalized zonal function is
$$
w(g)=\frac{\ell(\rho'(g)x)}{\ell x},
$$
with $\ell x=f(1)\ne0$. The finite Hecke-sum normalization of §19.6.5 gives `IsZonal` for this very $\alpha$. If $|f|\le C_f$, the bound on this $w$ is $C_f/|\ell x|$ since $\ell(\rho'(g)x)=f(e^{-1}g)$. The consumer calls `GlobalTheory.T.satakeTrivialBound_of_bounded_zonal_spherical_unitary` with this function, bound and the original `UnramDoublingInert` premise.

Write $q=|\mathcal O_F/v|$ and $Q=|\mathcal O_E/\mathfrak w|=q^2$ at the same inert prime. The multiset $B_n(\alpha)$ consists of all the pairs $\alpha_i,\alpha_i^{-1}$, with multiplicities and one extra $1$ if $n$ is odd. Its cardinality is $2\lfloor n/2\rfloor+(n\bmod 2)=n$. Each paired entry has modulus at most $Q^{(n-1)/2}$. For the odd entry the same bound holds since $n\ge1$; in rank zero there is no entry. Monotonicity in the exponent yields the required $Q^{n/2}$ bound for each entry. This is `ParamInert.paramBoundOn_nonsplit` and its public forwarder `GlobalTheory.T.sphericalParameterBound_nonsplit_places`. In the archive `heckeForm_of_doubling₂` and `eulerRight_of_unramifiedDoubling` use the supplied inert integral both to get this parameter bound and to feed the nonsplit `LocalZetaOn` argument of §19.6.5. The first bound is deduced from the standard-model integral in its own `Domain`, which already follows on the small interval from finiteness of the tuple. The subsequent adelic integral uses the new bound to enter `Domain` at every $\operatorname{Re}s>n$. [`SphericalParameterBoundNonsplitPlaces.lean:20–64` · `IntegrandSZero.lean:131–150` · `HeckeFormOfDoubling.lean:47–56` · `DoublingEulerProductFarRightOfRapidDecayUnramifi.lean:29–44`](../sources/SOURCES.md#chapter-19-the-bound-from-a-bounded-zonal-function)

**Scope and references.** The theorem is a [Lean, read] explanation of `GlobalTheory.ZonalBound.trivialBound_of_bounded` and its public forwarder in fixed archive A2, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, with Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Its bound allows the moduli displayed in the constant-function examples. The integral premise stays explicit. The named deeper inputs, the literature comparison, and review status are recorded in the source ledger. Gan–Qiu–Takeda, arXiv:1207.4709v3, §11.6, p. 54, give context for the unramified zeta quotient and refer to Lapid–Rallis for the explicit factors. The comparison with Lapid–Rallis appears in [§19.6.5.1](#19651-the-lapidrallis-denominator-at-an-inert-place). [Source ledger](../sources/SOURCES.md#chapter-19-the-bound-from-a-bounded-zonal-function) · [Gan–Qiu–Takeda v3, p. 54](https://arxiv.org/pdf/1207.4709v3#page=54)

### 19.6.7 Why unitary Cartan exponents come in opposite pairs

**Motivation.** The inert spherical sum uses diagonal representatives for the integral unitary double cosets. Ordinary elementary divisors first give a diagonal with integer exponents. What forces its largest exponent to be the negative of its smallest? The unitary condition makes the image lattice self-dual. Comparing determinants on terminal coordinate sets turns that equality of lattices into equality of ordered exponent lists.

#### Two local calculations

Use $L=\mathbb Q_3(\iota)$, $\iota^2=-1$, and $\sigma(a+b\iota)=a-b\iota$. For a nonzero $a+b\iota$, the order is $\min(\operatorname{ord}_3 a,\operatorname{ord}_3 b)$, with a zero coordinate assigned $+\infty$. After dividing out the smaller power of $3$, reduction is nonzero in the field $\mathbb F_3[T]/(T^2+1)$, since $T^2+1$ has no root in $\mathbb F_3$. Products of such reductions are nonzero, giving the valuation and showing that its ring is $\mathcal O=\mathbb Z_3[\iota]$, with maximal ideal $3\mathcal O$. Completeness follows from completeness in both coordinates. The extension is quadratic and unramified, with nine residue classes. Conjugation preserves order and squares to the identity. For $\varpi=3$ and $q=3$, it fixes $\varpi$, whose order is $1$, and $\sigma(\iota)-\iota=-2\iota$ has order $0$. These are exactly the field conditions below.

**Rank two.** In a hyperbolic basis set
$$
J_2=\begin{pmatrix}0&1\\1&0\end{pmatrix},
\qquad
g_2=\begin{pmatrix}9&0\\0&1/9\end{pmatrix}.
$$
Write $g^\dagger=(\sigma(g_{ji}))_{i,j}$. Both diagonal entries lie in the fixed field, so $g_2^\dagger=g_2$. Then
$$
g_2^\dagger J_2=\begin{pmatrix}0&9\\1/9&0\end{pmatrix},
\qquad
g_2^\dagger J_2g_2=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
The inverse is $\operatorname{diag}(1/9,9)$. The entries on the diagonal have additive orders $2,-2$ and multiplicative values $\exp(-2),\exp(2)$ in the value group below. The displayed matrix gives $d=(2,-2)$ with identity integral factors. Its terminal determinants at $0,1$ are $1,1/9$, with orders $0,-2$. Successive differences, appending $0$ for the empty terminal set, recover $2,-2$. The lattice $9\mathcal O e_0\oplus (1/9)\mathcal O e_1$ is self-dual, since dualizing inverts the powers and interchanges the coordinates.

**Rank three.** Take a hyperbolic pair in positions $0,2$ and an orthogonal norm-one vector in position $1$. Then
$$
J_3=\begin{pmatrix}0&0&1\\0&1&0\\1&0&0\end{pmatrix},
\quad
g_3=\begin{pmatrix}27&0&0\\0&\iota&0\\0&0&1/27\end{pmatrix},
\quad
g_3^\dagger=\begin{pmatrix}27&0&0\\0&-\iota&0\\0&0&1/27\end{pmatrix}.
$$
Multiplication gives
$$
g_3^\dagger J_3=\begin{pmatrix}0&0&27\\0&-\iota&0\\1/27&0&0\end{pmatrix},
\qquad
g_3^\dagger J_3g_3=
\begin{pmatrix}0&0&27/27\\0&-\iota^2&0\\27/27&0&0\end{pmatrix}=J_3.
$$
The inverse is $\operatorname{diag}(1/27,-\iota,27)$. The diagonal entries of $g_3$ have orders $3,0,-3$ and values $\exp(-3),1,\exp(3)$. Absorb the middle unit into the integral factor $\operatorname{diag}(1,\iota,1)$, whose inverse is $\operatorname{diag}(1,-\iota,1)$. This gives $d=(3,0,-3)$. The terminal determinants are $\iota,\iota/27,1/27$ and their orders are $0,-3,-3$, giving $3,0,-3$ by successive differences. The image lattice spanned by $27e_0,\iota e_1,(1/27)e_2$ is self-dual. Pairing with the outer generators interchanges the two scale constraints, and $\iota\mathcal O=\mathcal O$ gives the same constraint in the middle.

#### Definitions and the theorem

In A2, $L$ is a field with a multiplicative valuation $v$ in $\mathbb Z_{\mathrm{mult}}\cup\{0\}$, the ordered multiplicative copy of the integers with an adjoined bottom element. Write $\exp(j)$ for the value group element corresponding to $j$, with $\exp(0)=1$. Put $\operatorname{ord}(x)=-j$ when $v(x)=\exp(j)$ for $x\ne0$. For valuation inequalities we extend the additive order by $+\infty$ at zero. Lean's total `ordL` takes value $0$ at zero. Put $\mathcal O=\{x:v(x)\le1\}$. For $\varpi\in L$, a ring homomorphism $\sigma:L\to L$, and $q\in\mathbb N$, the exact hypothesis `IsUnramInv` is the conjunction
$$
\begin{gathered}
\sigma(\sigma(x))=x,\quad v(\sigma(x))=v(x)\quad\text{for every }x\in L,\\
\sigma(\varpi)=\varpi,\qquad v(\varpi)=\exp(-1),\\
\exists x\in\mathcal O\ \ v(\sigma(x)-x)=1,\qquad q\ge2,\qquad
|\mathcal O/\mathfrak m_{\mathcal O}|=q^2.
\end{gathered}
$$
The first condition makes $\sigma$ an involution, the fifth detects a nontrivial action on residues, and the value of $\varpi$ makes it nonzero and of order $1$. Completeness enters at the later unitary double-coset interface. [`StatementF.lean:9–27`](../sources/SOURCES.md#chapter-19-opposite-cartan-exponents-at-inert-places)

Index coordinates by $0,\ldots,n-1$ and put $i^{\mathrm{rev}}=n-1-i$. The matrix $J=\mathrm{antiJ}$ has entry $1$ when $j=i^{\mathrm{rev}}$ and $0$ elsewhere. Write $G=\mathrm{GU}(\sigma,n)$ for the subgroup defined by $g^\dagger Jg=J$. Let $H=\mathrm{GL}_n(\mathcal O)$ inside $\mathrm{GL}_n(L)$, so both the matrix and its inverse have integral entries. A2 calls this image `GLint`. The integral unitary subgroup $K=\mathrm{KU}(\sigma,n)$ is $G\cap H$, regarded as a subgroup of $G$. Write $D_\pi(d)=\operatorname{diag}(\pi^{d_i})$ for a list of length $n$ and any uniformizer $\pi$. In Lean the exponent is `d.getD i.val 0`, whose default is unused at length $n$. In `HasDiv` the uniformizer is existential and the factors belong to $H$. The predicate `Good n d` requires length $n$, $d_i\ge d_j$ for every $i<j$, and $\operatorname{dualLab}(d)=d$, where
$$
\operatorname{dualLab}(d)=(-d_{n-1},\ldots,-d_0).
$$
[`Statement.lean:13–28,48–52,197–198` · `GaloisOfRegularForms.lean:20–24` · `ScalarOnPartsFull.lean:205` · `ExistsAntiJFrame.lean:13–33`](../sources/SOURCES.md#chapter-19-opposite-cartan-exponents-at-inert-places)

**Theorem 19.6.7 (symmetric elementary divisors).** Under `IsUnramInv`, for every $n\in\mathbb N$ and $g\in G$ there is a list $d$ with `Good n d` and a factorization $g=A D_\varpi(d)B$ with $A,B\in H$. Every decreasing list of length $n$ in a factorization of this kind is this same $d$, even with a different uniformizer. The existence assertion is `UnitaryDiv.exists_good_div`. The declaration `GlobalTheory.T.exists_symmetric_elementaryDivisors_unitary` forwards that signature exactly. The uniqueness assertion here states the list comparison in the proof for any two integral factorizations. [`ExistsSymmetricElementaryDivisorsUnitary.lean:15–68` · `ExistsSymmetricElementaryDivisorsUnitaryStatement.lean:8–9`](../sources/SOURCES.md#chapter-19-opposite-cartan-exponents-at-inert-places)

#### Proof

**Lemma 19.6.7a (clear denominators and diagonalize).** Every $g\in\mathrm{GL}_n(L)$ admits $g=A D_\varpi(d)B$ with $A,B\in H$ and a decreasing list $d$ of length $n$.

*Proof.* The value of $\varpi$ supplies nontriviality and generates the nonzero value group. For $x\ne0$, $v(x)=v(\varpi)^{\operatorname{ord}(x)}$. Every nonzero integral ideal is generated by an element of least order: all its elements divided by that element lie in $\mathcal O$. The valuation ring is a DVR and hence a PID. Choose a nonzero $c\in\mathcal O$ making $cg$ integral, for example a single power of $\varpi$ large enough for the finite set of entries. The archive's `glint_exists_denom` chooses a common denominator for $g$ and $g^{-1}$. This call uses the integrality of $cg$. The integral matrix has nonzero determinant, since over $L$ it is $c^n\det g$.

Apply the full-rank Smith basis theorem over $\mathcal O$ to the image of $cg:\mathcal O^n\to\mathcal O^n$. The map is an isomorphism onto its image because it is injective. Smith gives an ambient basis $f_i$ and an image basis $u_i f_i$ with $u_i\in\mathcal O\setminus\{0\}$. The ambient basis matrix $P$ and the isomorphism $C$ into the image, written in its chosen basis, are integral invertible. Thus $cg=P\operatorname{diag}(u_i)C$. Divide each diagonal entry by $c$. Write $u_i/c=\epsilon_i\varpi^{a_i}$, where $a_i=\operatorname{ord}(u_i/c)$ and $\epsilon_i$ and its inverse have valuation one. Absorb the diagonal unit matrix into $P$. Permuting the diagonal and absorbing the two inverse permutation matrices into the integral factors gives the antitone tuple of `exists_cartan`. Taking `List.ofFn` preserves length $n$, antitonicity gives the pairwise inequality, and in-range lookup preserves the matrix identity. [`FSatakeA.lean:12–20` · `GlintPrincRelIndexNeZero.lean:114–140` · `Cartan.lean:13–65,221–333` · `ExistsSymmetricElementaryDivisorsUnitary.lean:15–29,56–68`](../sources/SOURCES.md#chapter-19-opposite-cartan-exponents-at-inert-places)

**Lemma 19.6.7b (the dual lattice gives a second label).** If $g\in G$ has a factorization $g=A D_\varpi(d)B$ with $A,B\in H$ and $|d|=n$, then $g$ also has one with label $\operatorname{dualLab}(d)$, uniformizer $\sigma(\varpi)$, and two integral general linear factors.

*Proof.* For the pairing $x^\dagger Jy$, the lattice $\Lambda=\mathcal O^n$ is self-dual. Pairing against the $j$-th basis vector tests integrality of the conjugate of coordinate $j^{\mathrm{rev}}$, and $\sigma$ preserves $\mathcal O$. For an invertible $M$, put $M^\vee=J(M^{-1})^\dagger J$. Since
$$
x^\dagger JM y=(JM^\dagger J x)^\dagger J y,
$$
the condition $x^\dagger JM\Lambda\subseteq\mathcal O$ is equivalent to $JM^\dagger J x\in\Lambda$. That matrix has inverse $M^\vee$, so $(M\Lambda)^\vee=M^\vee\Lambda$. Unitarity gives $Jg^\dagger J=g^{-1}$ and hence $g^\vee=g$.

The archive implements the duality by matrix identities. Conjugate transpose and inversion both reverse multiplication, and $J^2=1$, so $(MN)^\vee=M^\vee N^\vee$. If $U\in H$, the entries of $U^\vee$ are the conjugates of entries of $U^{-1}$ with indices transposed and reversed. Its inverse $JU^\dagger J$ has entries obtained from $U$ by the same operations. Both matrices are integral by valuation preservation. Their two inverse equations hold over $\mathcal O$ because it embeds in $L$, yielding $U^\vee\in H$ via `exists_glint` and `exists_dual`. Inverting $D_\varpi(d)$ negates every exponent. Transposition leaves a diagonal, $\sigma$ replaces $\varpi$ by $\sigma(\varpi)$, and the two $J$'s reverse the diagonal. The exponent in position $i$ is therefore $-d_{i^{\mathrm{rev}}}$. We obtain the second factorization of the same matrix
$$
g=g^\vee=A^\vee D_{\sigma(\varpi)}(\operatorname{dualLab}(d))B^\vee.
$$
Here $v(\sigma(\varpi))=\exp(-1)$, and `IsUnramInv` gives $\sigma(\varpi)=\varpi$. This is `hasDiv_dualLab`, which uses valuation preservation and permits the resulting uniformizer to be $\sigma(\varpi)$. The new list has length $n$. If $d$ is decreasing, negation reverses the inequalities and reversing the order of entries restores decreasing order. [`UnitaryDivisorDualLabel.lean:12–133` · `ExistsSymmetricElementaryDivisorsUnitary.lean:35–41`](../sources/SOURCES.md#chapter-19-opposite-cartan-exponents-at-inert-places)

**Lemma 19.6.7c (compare the terminal determinants).** Let $\mu$ be a decreasing exponent tuple. Suppose $M=A D_\pi(\mu)B$ is upper triangular with diagonal entries $(\pi')^{a_i}$, all entries of $A,B$ are integral, and $v(\pi)=v(\pi')=\exp(-1)$. For $0\le k<n$, set $I=\{k,\ldots,n-1\}$. Then
$$
\sum_{i\in I}\mu_i\le\sum_{i\in I}a_i.
$$

*Proof.* The terminal principal submatrix $M_{I,I}$ is upper triangular and its determinant has order $\sum_{i\in I}a_i$. Expand this determinant by multilinearity. Column $i$ is a sum of columns $j$ of $A$ restricted to $I$, weighted by $\pi^{\mu_j}B_{ji}$. Thus
$$
\det M_{I,I}=
\sum_{p:I\to\{0,\ldots,n-1\}}
  \det A_{I,p}\ \prod_{i\in I}\pi^{\mu_{p(i)}}\
                 \prod_{i\in I}B_{p(i),i},
$$
where $A_{I,p}$ uses columns $p(i)$ in the order of $i\in I$. If $p$ repeats an index, the determinant has equal columns and vanishes. For an injective $p$, the determinant of the integral matrix and the product of integral entries both have nonnegative orders. The power product has order $\sum_{j\in p(I)}\mu_j$. Put $S=p(I)$. Cancel $I\cap S$ from the two subset sums. The sets $I\setminus S$ and $S\setminus I$ have equal cardinality. On the first set $\mu_i\le\mu_k$, and on the second $\mu_j\ge\mu_k$. Hence $\sum_{j\in S}\mu_j\ge\sum_{i\in I}\mu_i$. Every nonzero term therefore has order at least the latter sum, and the nonarchimedean inequality gives the same lower bound on the whole determinant. In the multiplicative convention this is the upper bound $\exp(-\sum_{i\in I}\mu_i)$ on $v(\det M_{I,I})$. Comparing with the order from the upper triangular diagonal proves the inequality. [`ExistsAntiJFrame.lean:35–44,60–108` · `Cartan.lean:103–107`](../sources/SOURCES.md#chapter-19-opposite-cartan-exponents-at-inert-places)

**Apply the comparison in both directions.** Write $g=A D_\varpi(d)B=C D_{\pi'}(e)F$, where $e=\operatorname{dualLab}(d)$ and $\pi'=\sigma(\varpi)$. Cancelling the factors gives
$$
\begin{aligned}
D_\varpi(d)&=(A^{-1}C) D_{\pi'}(e)(FB^{-1}),\\
D_{\pi'}(e)&=(C^{-1}A)D_\varpi(d)(BF^{-1}).
\end{aligned}
$$
The four parenthesized factors belong to $H$ by subgroup closure, providing integral entries in both directions. Write $T_d(k)=\sum_{i\ge k}d_i$ and similarly for $e$. Apply `tail_le` to the first equality with input exponents $e$ and output exponents $d$. This gives $T_e(k)\le T_d(k)$. The second equality gives $T_d(k)\le T_e(k)$. Thus the tails agree. With $T_d(n)=T_e(n)=0$, equality of tails at $k$ and $k+1$ gives
$$
d_k=T_d(k)-T_d(k+1)=T_e(k)-T_e(k+1)=e_k .
$$
Equivalently, cancel the already equal strictly later entries by descending induction, as in `eq_of_tails`. Equality of the length-$n$ tuples implies equality of the lists by `eq_of_getD`. For $n=0$ both lists are empty. The three fields of `Good n d` now hold, proving `good_of_mem`. Applied to the list from `exists_cartan` this gives `exists_good_div`. The same two inequalities and cancellation work for any two decreasing labels of a single matrix, proving the uniqueness assertion. [`ExistsSymmetricElementaryDivisorsUnitary.lean:31–68` · `ExistsAntiJFrame.lean:15–28,46–54`](../sources/SOURCES.md#chapter-19-opposite-cartan-exponents-at-inert-places)

#### Signs, the hypothesis boundary, and the spherical sum

**Parity and signs.** For $n=2m$, set $\lambda_i=d_i$ for $i<m$. Each reflected partner comes later, so $d_i\ge -d_i$ and $\lambda_i\ge0$. The first half is decreasing, and the complete list is
$$
(\lambda_0,\ldots,\lambda_{m-1},-\lambda_{m-1},\ldots,-\lambda_0).
$$
For $n=2m+1$ the same comparison applies to $i<m$. The middle index is fixed by reversal, so $2d_m=0$ in $\mathbb Z$. Insert $0$ between the halves. This includes the empty and rank-one lists, and permits zero pairs. A positive exponent forces a negative exponent at its reflected position and vice versa. A negative exponent has negative order and gives a diagonal entry outside $\mathcal O$. The matrix $g$ then has a nonintegral entry as well, since an integral $g$ would make $A^{-1}gB^{-1}$ integral. The full exponent sum is zero, and the sum of the positive exponents is $\sum_{i<m}\lambda_i$. [`ExistsAntiJFrame.lean:30–33,126–148`](../sources/SOURCES.md#chapter-19-opposite-cartan-exponents-at-inert-places)

**Deleting the unitary premise.** Keep the same $L,\sigma,\varpi,q,J_3$ and set $h=\operatorname{diag}(9,3,1/27)$. It is invertible with determinant $1$ and $h^\dagger=h$. The orders $2,1,-3$ give an already decreasing label with identity factors. The terminal determinant orders are $0,-2,-3$, giving those exponents by subtraction. The reversed negative list $(3,-1,-2)$ differs from $(2,1,-3)$, and uniqueness excludes a symmetric decreasing label with any integral factors and uniformizer. Directly,
$$
h^\dagger J_3h=\begin{pmatrix}0&0&1/3\\0&9&0\\1/3&0&0\end{pmatrix}\ne J_3.
$$
This deletes precisely the unitary membership hypothesis of `good_of_mem`, with all the field and factorization data retained.

**Return to the spherical sum.** The first call of `ZetaSumU.cartan_complete` is directly to `UnitaryDiv.exists_good_div`. Its factors $A,B$ belong to $H$. For example, the rank-two factorization also allows the outer factors $2I_2$ and $(1/2)I_2$, both in $H$. The first scales $J_2$ by $4$ under the unitary test, and the second scales it by $1/4$. The second call, `InertThetaCompare.exists_diag`, constructs $t\in G$ with matrix $D_\varpi(d)$. At the anti-diagonal entries the unitary equation reduces to
$$
\sigma(\varpi^{d_i})\,\varpi^{d_{i^{\mathrm{rev}}}}
=\varpi^{d_i+d_{i^{\mathrm{rev}}}}=1.
$$
Both sides of $t^\dagger Jt=J$ vanish off the anti-diagonal. The third call, `GlobalTheory.T.unitaryDoubleCoset_of_GLintDoubleCoset`, takes the complete-field structure, the two unitary elements $t,g$, and their ordinary integral double-coset relation. The proof in [§19.6.9](#1969-why-integral-gl-equivalence-gives-integral-unitary-double-cosets) supplies new factors $k_1,k_2\in K$ with $g=k_1tk_2$. [`ExistsAntiJFrame.lean:150–154` · `FSatakeB.lean:87–114` · `HasSumUnramifiedZetaSumUnitaryInert.lean:27–34` · `UnitaryDoubleCosetOfGLintDoubleCosetStatement.lean:8–9`](../sources/SOURCES.md#chapter-19-opposite-cartan-exponents-at-inert-places)

The graph-section formula evaluates the pullback on $k_1tk_2$ by $X^{\sum_i\max(d_i,0)}$. Multiplying on the right by $k\in K$ replaces $k_2$ by $k_2k$ and preserves this value. The two worked examples have degrees $2$ and $3$. In the integer-$t$ theorem `hasSum_zetaSum_inert`, `sph_eq` uses `cartan_complete` to identify the graph pullback with the given `KerU` weight $\phi$, and `kerU_biInv` uses it for invariance of the weight on each unitary double coset. These are the inputs at lines 155, 161–162 and 209–211 of the proof of the sum of $\phi(a.\mathrm{out})\ell(\rho(a.\mathrm{out})x)$ over $a\in G/K$. The arbitrary-complex-$s$ argument of §19.6.5 uses `DoublingSumU.hasSum_doubling_inert`, whose first step makes the same substitution $k_2k$. In §19.6.6, `ZonalBound.exists_deg` chooses the representatives and their exponents before varying $X$, giving the fixed grading in its two-sided bound. [`HasSumUnramifiedZetaSumUnitaryInert.lean:39–50,139–220` · `SphericalDoublingSectionGraphDiagonalEq.lean:182–208` · `HasSumDoublingInert.lean:21–27` · `SatakeTrivialBoundOfBoundedZonalSphericalUnitary.lean:134–164`](../sources/SOURCES.md#chapter-19-opposite-cartan-exponents-at-inert-places)

**Scope.** The paired-label proof is a local [Lean, read] account of fixed archive A2. The matrix examples are [Expository]. The source ledger records the separate completion and graph interfaces, the pinned Smith theorem and the review status. For the integral's literature context, Gan–Qiu–Takeda, arXiv:1207.4709v3, §11.6, printed p. 54, give the unramified quotient and refer to Lapid–Rallis for the denominator. The comparison with Remark 3 appears in [§19.6.5.1](#19651-the-lapidrallis-denominator-at-an-inert-place). [Source ledger](../sources/SOURCES.md#chapter-19-opposite-cartan-exponents-at-inert-places) · [Gan–Qiu–Takeda v3, p. 54](https://arxiv.org/pdf/1207.4709v3#page=54)

### 19.6.8 Why a submodule and its ambient module have compatible bases

In the Cartan calculation of [§19.6.7](#1967-why-unitary-cartan-exponents-come-in-opposite-pairs), an integral matrix acts on a free module and its image is another lattice in that module. A basis of the image alone tells us little about the matrix. What we need is an ambient basis in which every image basis vector is a scalar times a single ambient basis vector. Over a principal ideal domain, a linear functional whose image ideal is maximal gives the first matching pair. Its kernel then keeps the rest of the problem inside the same ambient module.

#### Two calculations

**A full-rank sublattice of $\mathbb Z^2$.** Set $M=\mathbb Z^2$ and let $N$ be generated by $y=(4,-2)$ and $v=(2,4)$. These are the columns of a non-diagonal matrix of determinant $20$. Use $\phi(x_1,x_2)=x_1+x_2$. Since $\phi(y)=2$ and $\phi(v)=6$, the image is $(2)$. Every functional takes even values on $N$, so $(2)$ is a maximal image ideal. Take $a=2$ and $y'=(2,-1)$. Then $y=2y'$ and $\phi(y')=1$.

The kernel in $M$ is $K=\mathbb Z k$ for $k=(-1,1)$. An element $r y+s v$ belongs to the kernel in $N$ precisely when $2r+6s=0$, or $r=-3s$. Thus
$$
L=N\cap K=\mathbb Z(v-3y)=\mathbb Z(10k).
$$
On $K$ take the coordinate functional $\phi_1(bk)=b$. Its image on $L$ is $(10)$, and every other functional on this line has image contained in $(10)$. The next choices are $a_1=10$, $y_1'=k$, with both new kernels zero. Prepending the first vectors gives
$$
\mathcal B_M=((2,-1),(-1,1)),\qquad
\mathcal B_N=((4,-2),(-10,10)).
$$
The matrix with columns $\mathcal B_M$ has determinant $1$. The second image vector is $v-3y$, so the replacement of $v$ is invertible over $\mathbb Z$, and the diagonal of the inclusion in these bases is $(2,10)$.

**A rank-deficient submodule of $\mathbb F_3[t]^3$.** Write $R=\mathbb F_3[t]$ and $M=R^3$. Set
$$
y'=(t,1-t,1),\quad k=(1,-1,0),\quad l=(0,0,1),\quad
y=t y',\quad w=t(t+1)(k+t l).
$$
Take $N=Ry+Rv$ with $v=(t+1)y+w$. Thus the given generators, in standard coordinates, are $(t^2,t-t^2,t)$ and $(t(t+1)^2,-t^2(t+1),t(t+1)^2)$. Use $\phi(x_1,x_2,x_3)=x_1+x_2$. We have $\phi(y')=1$, $\phi(y)=t$, $\phi(w)=0$ and $\phi(v)=t(t+1)$. Both generators are multiples of $t$ in $M$, so every functional has image contained in $(t)$. The chosen image equals $(t)$ and $a=t$.

Now $K=\ker\phi=Rk\oplus Rl$. The equation $\phi(r y+s v)=t(r+(t+1)s)=0$ gives $r=-(t+1)s$, hence $L=N\cap K=Rw$. In the basis $(k,l)$ of $K$, take $\phi_1(bk+cl)=b$. Its image on $L$ is $(t(t+1))$, which contains the image of every functional on $K$ restricted to $L$ since $w=t(t+1)(k+t l)$. Take $a_1=t(t+1)$ and $y_1'=k+t l$. Then $\phi_1(y_1')=1$. The next kernels are $Rl$ in $K$ and $0$ in $L$: on $Rw$ the equation $t(t+1)s=0$ gives $s=0$. The remaining ambient basis is $(l)$ and the remaining image basis is empty. The two final bases are
$$
\mathcal B_M=(y',k+t l,l),\qquad \mathcal B_N=(t y',t(t+1)(k+t l)).
$$
In fact, subtracting $t$ times the last basis vector from the second leaves $(y',k,l)$, of determinant $-1$ in standard coordinates. Replacing $v$ by $v-(t+1)y=w$ preserves the span, and $y,w$ are independent by applying $\phi$ first and $\phi_1$ on the remaining relation. The inclusion has two columns, with respective entries $t$ in row one and $t(t+1)$ in row two and zeros elsewhere. The third ambient direction has no corresponding image basis vector.

#### Compatible bases and the maximal image ideal

Let $R$ be a principal ideal domain and $E$ a finite free $R$-module. For submodules $N\le M\le E$, all equalities of vectors below are in $E$. Bases of $M$ and $N$ are **compatible** if, after indexing them respectively by $1,\ldots,m$ and $1,\ldots,n$, with $n\le m$, their vectors satisfy $f_i=a_i e_i$ for $1\le i\le n$. For a linear functional $\phi:M\to R$, its **image ideal on $N$** is $I_\phi=\phi(N)$, called `LinearMap.submoduleImage` in Lean. A maximal projection in the terminology of the proof is a functional with $I_\phi$ maximal by inclusion among the image ideals of these functionals.

**Theorem 19.6.8.** For every PID $R$, every finite free $R$-module $E$ and every pair $N\le M\le E$, there exist finite bases $(e_1,\ldots,e_m)$ of $M$ and $(f_1,\ldots,f_n)$ of $N$, an inequality $n\le m$, and scalars $a_1,\ldots,a_n\in R\setminus\{0\}$ such that $f_i=a_i e_i$ in $E$ for each $i\le n$. In particular this applies when $M=E$. The inclusion has a rectangular diagonal matrix with one nonzero entry in each of its $n$ columns. [Mathlib, `FreeModule/PID.lean:492–508`](../sources/SOURCES.md#chapter-19-compatible-bases-over-a-pid)

**Lemma 19.6.8a (a generator lift is divisible in the ambient module).** Suppose $M$ has a finite basis and $N\ne0$. There are a functional $\phi:M\to R$, a nonzero generator $a$ of its maximal image ideal $I_\phi$, and $y'\in M$ with $\phi(y')=1$ and $a y'\in N$.

**Proof.** Each image is an ideal of $R$. The family of images contains $0$, from the zero functional. Every ideal is finitely generated, so $R$ is Noetherian. Concretely the union of an increasing chain of ideals is an ideal, and its generator belongs to some member of the chain. From that member onward the chain is constant. The ascending chain condition gives a maximal member of any nonempty family of ideals: if there were none, one could start with any member and keep choosing a strictly larger one in the family. Choose such an $I_\phi$ and write $I_\phi=(a)$. If $a=0$, every image ideal must be zero by maximality of the zero ideal in the family. Each basis coordinate functional then vanishes on $N$, so every vector of $N$ is zero. This contradicts $N\ne0$. Since $a\in I_\phi$, choose $y\in N$ with $\phi(y)=a$. [`FreeModule/PID.lean:75–84,168–186` · `Noetherian/Defs.lean:153–157` · `PrincipalIdealDomain.lean:111–117`](../sources/SOURCES.md#chapter-19-compatible-bases-over-a-pid) The general finite-generation, ACC and maximal-element proof is in [§17.4.18.6](17-behrends-sphere-lemma-and-host-geometry.md#noetherian-acc).

For any linear functional $\psi:M\to R$, take a generator $d$ of the ideal $(a,\psi(y))$. Since $d$ belongs to this two-generated ideal, there are $r,s\in R$ with $d=ra+s\psi(y)$. Define $\eta=r\phi+s\psi$. Evaluation on the **same** $y\in N$ gives $\eta(y)=d$. Therefore
$$
I_\phi=(a)\ \subseteq\ (d)\ \subseteq\ I_\eta.
$$
The first inclusion uses $a\in(d)$ and the second uses $d\in I_\eta$. Both endpoints are image ideals. Maximality of $I_\phi$ makes them equal and forces the middle ideal to equal them as well. Thus $\psi(y)\in(d)=(a)$. Apply this to every coordinate of a basis $(u_i)$ of $M$. Write the coordinates of $y$ as $a c_i$ and put $y'=\sum_i c_i u_i$. Then $y=a y'$ inside $E$ and $a=a\phi(y')$. Since $R$ is a domain and $a\ne0$, cancellation gives $\phi(y')=1$. This uses Bézout coefficients from an ideal generator. [`FreeModule/PID.lean:89–92,107–137,187–213`](../sources/SOURCES.md#chapter-19-compatible-bases-over-a-pid)

**Lemma 19.6.8b (split the pair along two matching lines).** For the data just constructed, set $K=\ker(\phi:M\to R)$ and $L=\ker(\phi|_N:N\to R)=N\cap K$, both regarded as submodules of $E$. Then
$$
M=Ry'\oplus K,\qquad N=R(a y')\oplus L,\qquad L\le K.
$$

**Proof.** For $x\in M$, the difference $x-\phi(x)y'$ belongs to $K$. Applying $\phi$ to a relation $c y'+z=0$ with $z\in K$ gives $c=0$, and then $z=0$. For $x\in N$ write $\phi(x)=ab$ with $b\in R$, possible because $I_\phi=(a)$. Then $x-b(a y')$ belongs to $N$ and is killed by $\phi$, so it lies in $L$. In a relation $c(a y')+z=0$ with $z\in L$, applying $\phi$ gives $ca=0$ and hence $c=0$, followed by $z=0$. The coefficient $b$ is unique by the same cancellation. The inclusion $N\le M$ respects the two direct sums: on the first line it is multiplication by $a$ in the indicated bases, and on the kernels it is the inclusion $L\le K$. Equivalently $M/K\simeq R$ via $\phi$ and $N/L\simeq R$ by dividing the value of $\phi|_N$ by $a$. [`FreeModule/PID.lean:215–259`](../sources/SOURCES.md#chapter-19-compatible-bases-over-a-pid)

#### Rank descent and basis reassembly

**Proof of the theorem.** Write $F$ for the fraction field of $R$. For any submodule $S\le E$, use the dimension of its $F$-span in $F\otimes_R E$ as its rank. The inclusion of $E$ in this vector space is injective because $E$ is free. Independent vectors in $E$ remain independent over $F$, by clearing the finitely many denominators in a relation. The direct sums of Lemma 19.6.8b give
$$
\operatorname{rank} K=\operatorname{rank} M-1,\qquad
\operatorname{rank} L=\operatorname{rank} N-1.
$$
Indeed each first vector spans an $F$-line independent of the span of the respective kernel, again by clearing denominators in a putative relation. Both lines are nonzero and they agree over $F$. These are strict decreases for the complementary submodules, which represent the quotients by the two first lines.

First, every $S\le E$ has a finite basis. Induct on its rank. At rank zero it is zero and has the empty basis. Otherwise use the two lemmas with outer module $E$ and inner module $S$. The kernel on $S$ has smaller rank. Prepend $a y'$ to its finite basis using the direct sum for $S$. This proves the freeness supply while keeping the outer free module fixed. In the pinned library, `nonempty_basis_of_pid` makes this first use of `basis_of_pid_aux` and `basisOfPid` chooses the resulting basis. [`FreeModule/PID.lean:280–302`](../sources/SOURCES.md#chapter-19-compatible-bases-over-a-pid)

Now induct on the rank of the **outer** submodule $M$, with the claim for all $N\le M$. The preceding freeness argument gives a basis of $M$ for the first split. If $N=0$, take its empty basis and any finite basis of $M$. This also covers $M=0$, when both are empty. Otherwise apply the two lemmas and invoke the induction hypothesis on $L\le K$ in the original $E$. Write $u_1,\ldots,u_{m'}$ for the returned basis of $K$ and $v_1,\ldots,v_{n'}$ for that of $L$, with $v_i=b_i u_i$ and $n'\le m'$. The direct sums give bases $(y',u_1,\ldots,u_{m'})$ and $(a y',v_1,\ldots,v_{n'})$. The positionwise scalars are $(a,b_1,\ldots,b_{n'})$ and $1+n'\le 1+m'$. All equalities still hold in $E$, since the recursive bases belong to $L\le K\le E$. The scalars are nonzero, as is also forced by the nonzero vectors of the inner basis.

In Lean, `basis_of_pid_aux` supplies this split and the extension operation. The kernels, initially submodules of the types $M$ and $N$, are mapped into $E$ by their subtype inclusions. The two relation tests with a single first vector are the witnesses used by `Submodule.inductionOnRank`. Appending the kernel bases after the first vectors is `Basis.mkFinConsOfLE`; the two spanning checks are the two subtractions in Lemma 19.6.8b. At index zero the relation is $y=a y'$, and at each successor index it is the recursive relation, with `Fin.castLE` embedding the shorter index set into the longer one. The outer theorem `Submodule.exists_smith_normal_form_of_le` first chooses a basis of $M$, handles the empty inner basis, and then uses the extension operation on the returned kernel bases. [`FreeModule/PID.lean:153–165,215–270,492–508` · `Basis/Fin.lean:41–80` · `Dimension/StrongRankCondition.lean:393–404`](../sources/SOURCES.md#chapter-19-compatible-bases-over-a-pid)

#### Where the hypotheses and the matrix factors enter

**Without principality.** For any field $k$, put $R=k[x,y]$, $M=R$, $N=(x,y)\le R$. This keeps a Noetherian domain and an ambient free module of rank one. Each functional $R\to R$ is multiplication by some $c\in R$. Every image $cN$ lies in $N$, and the identity attains $N$. This largest image has no generator: a principal generator would divide both $x$ and $y$, hence would be a unit because these are nonassociate primes. But evaluation at $(0,0)$ kills the whole ideal, so it is proper. The ideal is nonzero and has fraction-field rank one. Compatible bases would therefore give a single basis vector for $N$, contradicting nonprincipality. Here maximality exists and the generator step fails.

**Scope of the diagonal.** The displayed Mathlib existence statement gives a coordinate embedding and a scalar at each occupied position. The scalar properties used in this section are the equalities and nonvanishing, with rank equality needed only for a square diagonal. A divisibility chain and a sorted list of entries are absent from that declaration. The classical integer precedent in Smith's original article gives a two-sided reduction for a full-rank square integer matrix with entries expressed using successive determinantal divisors. [Smith, Phil. Trans. R. Soc. Lond. 151 (1861), Art. 14, printed pp. 314–317](https://doi.org/10.1098/rstl.1861.0016)

**The existing A2 Cartan consumer.** For a square matrix $G$ over a PID with $\det G\ne0$, `cartan_smith` takes $N=\operatorname{im}(G)$ and the isomorphism $e_0:R^m\to N$ given by that very map with codomain restricted to its image. The ranks agree, so `exists_smith_normal_form_of_rank_eq` gives the ambient basis $b'$ and the image basis $ab'$ on the same index set, with $(ab')_i=a_i b'_i$. The left factor $P$ has columns $b'_i$ in standard coordinates. The right factor $C$ sends a standard-coordinate column $x$ to the coordinates of $e_0(x)$ in $ab'$. Both are basis or isomorphism matrices and have unit determinants. For each $x$, the equality in the original module is
$$
Gx=\sum_i (Cx)_i (ab')_i
   =\sum_i a_i (Cx)_i b'_i
   =P\,\operatorname{diag}(a)\,Cx.
$$
In particular the right factor is the coordinate map for the original $G$ through its image, in this direction. In `cartan_decomp_gen` the same $P,C$ for the cleared integral matrix are lifted as matrix units and base-changed. The already established unit absorption and exponent sorting take place there. [A2, `Cartan.lean:20–65,291–333` · pinned source map](../sources/SOURCES.md#chapter-19-compatible-bases-over-a-pid) · [§19.6.7](#1967-why-unitary-cartan-exponents-come-in-opposite-pairs)

The pinned library construction is [Lean, read] at author level for the stated production path. The two calculations, fraction-field presentation of rank descent, and deleted-hypothesis example are expository. The DVR calculation in [§10.4.7.2.1](10-congruence-modules-to-sha.md#104721-quotient-length-and-determinant-valuation-over-a-dvr) applies diagonalization to quotient length. [Source ledger](../sources/SOURCES.md#chapter-19-compatible-bases-over-a-pid)

### 19.6.9 Why integral GL equivalence gives integral unitary double cosets

**Motivation.** The elementary divisors in [§19.6.7](#1967-why-unitary-cartan-exponents-come-in-opposite-pairs) give an integral general linear factorization around a diagonal representative. To use that representative in the inert spherical sum, both factors must preserve the same Hermitian form as the two matrices being compared. The proof corrects the left factor by taking a polynomial norm of its Gram matrix. The equation relating the original matrices then transports that very polynomial to a second integral Gram matrix on the right.

The DVR and value-one unit tests on the original integer ring are proved in [§6.4.40](06-stepanovs-method-and-multiplicity.md#discrete-valuation-ring-production).

#### Two low-rank calculations [Expository]

Write $J_n$ for the matrix with ones on the reverse diagonal, and write $x^\dagger$ for the conjugate transpose. In the following calculations use the $J_n$-adjoint $x^\sharp=J_n x^\dagger J_n$. If $h^\dagger h=J_n$, then $(hxh^{-1})^\dagger=h x^\sharp h^{-1}$. Thus one can compute the two Gram matrices and their polynomial evaluations in the original coordinates. The calculations give explicit admissible choices for the two polynomial norms used in the proof.

**Rank two over $\mathbb Q_3(i)$.** Use $i^2=-1$, conjugation $i\mapsto-i$, and the complete ring of integers $\mathbb Z_3[i]$ from §19.6.7. Here $\varpi=3$ and $q=3$. An integral frame is
$$
h=E_+ +\lambda E_-,\qquad E_\pm=(I\pm J_2)/2,\qquad \lambda=r(1+i),
$$
where $r\in\mathbb Z_3$ satisfies $r^2=-1/2$ and $r\equiv1\bmod 3$. The equation has the simple root $1$ modulo $3$. The complementary idempotents $E_\pm$ are Hermitian and $\lambda\bar\lambda=2r^2=-1$, so $h^\dagger h=E_+-E_-=J_2$. The inverse is $E_++\lambda^{-1}E_-$, with integral entries. This is evaluation of a polynomial in $J_2$.

Set
$$
g=\operatorname{diag}(3,1/3),\quad
u=\begin{pmatrix}1&i\\0&1\end{pmatrix},\quad
v=\begin{pmatrix}1&0\\i&1\end{pmatrix},\quad
S=\operatorname{diag}(4,1).
$$
The matrices $u,v$ preserve $J_2$ because $i+\bar i=0$, and their inverses replace $i$ by $-i$. The diagonal $g$ preserves $J_2$ since its paired entries multiply to one. Take the original factors
$$
a=uS=\begin{pmatrix}4&i\\0&1\end{pmatrix},\qquad
b=S^{-1}v=\begin{pmatrix}1/4&0\\i&1\end{pmatrix}.
$$
They are integral units. Their Gram matrices are $a^\sharp a=4I$ and $b^\sharp b=I/4$. Since $Sg=gS$,
$$
g'=agb=ugv=\begin{pmatrix}8/3&i/3\\i/3&1/3\end{pmatrix}
$$
is in the same unitary group as $g$. Also $(b^{-1})^\sharp b^{-1}=4I$. Both Gram matrices become $4I$ in the unit-form coordinates. Use $p(X)=2+(X-4)/4$, which takes the value $2$ at $4$ and satisfies the full characteristic-polynomial divisibility:
$$
p(X)^2-X=(X-4)^2/16.
$$
Its evaluation on either Gram matrix is $2I$. The corrected factors in the original coordinates are
$$
k_1=a/2=\begin{pmatrix}2&i/2\\0&1/2\end{pmatrix},\qquad
k_2=2b=\begin{pmatrix}1/2&0\\2i&2\end{pmatrix}.
$$
Their inverses are $\begin{pmatrix}1/2&-i/2\\0&2\end{pmatrix}$ and $\begin{pmatrix}2&0\\-2i&1/2\end{pmatrix}$, respectively. The scalar corrections give $k_1^\sharp k_1=k_2^\sharp k_2=I$, and $k_1gk_2=agb=g'$. Both new factors have a nonzero off-diagonal entry.

**Rank three in characteristic two.** Let $\omega^2+\omega+1=0$ in $\mathbb F_4$, take $L=\mathbb F_4((\pi))$ with its complete $\pi$-adic valuation, and let $\sigma$ fix $\pi$ and square every coefficient. Here $\mathcal O=\mathbb F_4[[\pi]]$, $\varpi=\pi$, $q=2$ and $\sigma(\omega)-\omega=1$. These data satisfy the seven conditions below. In coordinates $0,2$ use the frame
$$
W=\begin{pmatrix}1&\omega\\1&\omega+1\end{pmatrix}.
$$
Each column has norm zero for the unit form, their mutual pairing is $\omega+(\omega+1)=1$, and $\det W=1$. Extend $W$ by the identity in coordinate $1$ to get $h^\dagger h=J_3$. This gives an explicit integral frame for the calculation.

Use $g=\operatorname{diag}(\pi,1,\pi^{-1})$, $u=I+E_{02}$ and $v=I+E_{20}$, where $E_{ij}$ is the matrix with a single one in position $(i,j)$. Here $u^\sharp=u=u^{-1}$ and $v^\sharp=v=v^{-1}$, since $1+1=0$. Put
$$
s=1+\pi\omega,\qquad t=\bar s s=1+\pi+\pi^2,\qquad S=\operatorname{diag}(t,1,1),\qquad
a=uS,\qquad b=S^{-1}v.
$$
Both $s$ and $t$ have constant term $1$, so $a,b$ are integral units with inverses $S^{-1}u$ and $vS$. The matrix $g$ preserves $J_3$ and commutes with $S$. Thus
$$
g'=agb=ugv=\begin{pmatrix}\pi+\pi^{-1}&0&\pi^{-1}\\0&1&0\\\pi^{-1}&0&\pi^{-1}\end{pmatrix}
$$
also preserves $J_3$. The two Gram matrices in the original coordinates are both $D=\operatorname{diag}(t,1,t)$, since $a^\sharp a=(b^{-1})^\sharp b^{-1}=S^\sharp S$. In particular $a$ fails the unitary condition, and $b$ would be unitary only if $b^{-1}$ were.

With $p(X)=1+\omega(X-1)/(1+\pi)$, one has $p(1)=1$ and $p(t)=s$. In fact
$$
p(X)\bar p(X)-X=\frac{(X-1)(X-t)}{(1+\pi)^2}.
$$
This is divisible by the minimal polynomial of $D$, so it gives the matrix identity directly. To obtain a polynomial with the exact characteristic-polynomial divisibility used in the proof, put $F=p\bar p-X$ and replace $p$ by $p_1=p(1+\omega F q_0)$, where $q_0=-t^{-1}$. Then $p_1$ has the same evaluations at $1,t$. Modulo $F^2$, its norm defect is $F(1+X q_0)$, which is divisible by $(X-1)(X-t)^2$ because $1+Xq_0$ vanishes at $t$. The omitted terms, multiples of $F^2$, are divisible by that characteristic polynomial as well.

The evaluations in the unit-form coordinates are both $hTh^{-1}$ with $T=\operatorname{diag}(s,1,s)$. After returning to the reverse-diagonal form, the new factors are
$$
k_1=aT^{-1}=u\operatorname{diag}(\bar s,1,s^{-1}),\qquad
k_2=Tb=\operatorname{diag}(\bar s^{-1},1,s)v.
$$
For the two displayed diagonal matrices the conjugate of each entry times its opposite entry is $1$. Their inverses have integral entries because $s,\bar s$ are units, and the same holds for $u,v$. Thus both products lie in the integral unitary subgroup. The diagonal matrices are mutual inverses and commute with $g$, so $k_1gk_2=ugv=g'$. This example has nontrivial corrections in both factors and uses a single nonconstant polynomial for the two Gram matrices.

#### Definitions and hypotheses [Lean, read]

Let $L$ be a complete field with multiplicative valuation $v\colon L\to\mathbb Z_{\mathrm{mult}}\cup\{0\}$, with the bottom element $0$ and with $\exp(j)$ denoting the value group element corresponding to the integer $j$. Put $\mathcal O=\{x:v(x)\le1\}$, the original integer subring `intL L`. For a unital ring map $\sigma\colon L\to L$, a choice of $\varpi\in L$ and $q\in\mathbb N$, the seven clauses of `IsUnramInv` are
$$
\begin{gathered}
\sigma^2=\mathrm{id},\qquad v(\sigma x)=v(x)\quad(x\in L),\qquad \sigma(\varpi)=\varpi,\\
v(\varpi)=\exp(-1),\qquad \exists\,\omega\in\mathcal O:\ v(\sigma\omega-\omega)=1,\qquad
2\le q,\qquad \#(\mathcal O/\mathfrak m)=q^2,
\end{gathered}
$$
where $\mathfrak m$ is the maximal ideal of the valuation ring. The same valuation ring is used for both matrices and all factors. For $n\ge0$, let $U_J(L)=\{x\in\mathrm{GL}_n(L):x^\dagger Jx=J\}$, and put $G=U_{J_n}(L)$, the archive's `GU σ n`. The image of $\mathrm{GL}_n(\mathcal O)$ under the inclusion on invertible matrices is `GLint`. Inside $G$, its preimage is $K$, the archive's `KU σ n`. An element of $\mathrm{GL}_n(L)$ belongs to `GLint` exactly when its matrix and its inverse both have entries in $\mathcal O$. The ring $\mathcal O$ is compact: its quotients by the powers of $\varpi$ are finite, and completeness identifies it with their inverse limit. The pairs $(x,x^{-1})$ of integral matrices form a closed subset of two copies of the compact space of integral matrices, by the two inverse equations. On that space $x^\dagger J_nx=J_n$ is a closed condition, since $\sigma$ preserves value and is continuous. Thus $K$ is compact. It is open in $G$ because requiring all entries of $x$ and $x^{-1}$ to lie in the open subring $\mathcal O$ is an open condition. [A2, `StatementF.lean:9–27` · `Cartan.lean:73–96` · `IsOpenIsCompactUnitaryIntegralPoints.lean:12–74`](../sources/SOURCES.md#chapter-19-integral-unitary-double-cosets)

**Theorem 19.6.9 (integral unitary double-coset conversion).** Under these hypotheses, for every $n$ and every $g,g'\in G$, if $a,b\in\mathrm{GL}_n(\mathcal O)$ satisfy $g'=agb$ in $\mathrm{GL}_n(L)$, there are $k_1,k_2\in K$ with $g'=k_1gk_2$ in $G$. In particular the map from $K\backslash G/K$ to the double cosets for $\mathrm{GL}_n(\mathcal O)$ in $\mathrm{GL}_n(L)$ is injective. The proof uses the given $g,g',a,b$ throughout. [A2, `UnitaryDoubleCosetOfGLintDoubleCoset.lean:96–111`](../sources/SOURCES.md#chapter-19-integral-unitary-double-cosets)

#### The norm input and the change of frame

**Lemma 19.6.9a (norm modulo a monic polynomial).** Let $c$ be the restriction of $\sigma$ to $\mathcal O$. For $f\in\mathcal O[X]$ monic with $\bar f=f$ and $f(0)\in\mathcal O^\times$, there is $p\in\mathcal O[X]$ with $f\mid p\bar p-X$. The bar on polynomials applies $c$ to the coefficients.

**Proof.** Value preservation gives $v(\sigma x)=v(x)\le1$ for $x\in\mathcal O$, so $c$ is a ring map to the same subring, and $c^2=\mathrm{id}$. It preserves $\mathfrak m$, equivalently it takes nonunits to nonunits since it is an involution. The witness $\omega$ gives $\omega-c(\omega)\in\mathcal O^\times$, since changing the sign of a difference leaves its value unchanged. The uniformizer makes the valuation nontrivial and the value group discrete of rank one. The valuation ring is a Noetherian DVR and $\mathfrak m$ is generated by $\varpi$. Completeness of $L$ gives $\mathfrak m$-adic completeness of $\mathcal O$: a compatible sequence has differences tending to zero in $L$, its limit has value at most one, and the closed balls for the powers of $\mathfrak m$ give the required congruences at the limit. The archive applies `NormIntegers.isAdicComplete_of_fg` for this step. Since $q^2>0$, the archive's `Nat.card` equality also supplies actual finiteness. [A2, `UnitaryDoubleCosetOfGLintDoubleCoset.lean:16–54`](../sources/SOURCES.md#chapter-19-integral-unitary-double-cosets)

Now put $R=\mathcal O[X]/(f)$, write $\xi$ for the class of $X$, and put $I=\mathfrak m R$. Monicity gives a finite $\mathcal O$-module. The finite-algebra adic completeness supply makes $R$ complete along $I$, so $(R,I)$ is Henselian. Also $R/I$ is a finite module over the finite residue field, hence a finite ring. Since $\bar f=f$, coefficient conjugation descends to an involution of $R$ fixing $\xi$. It preserves $I$ and the image of $\omega-c(\omega)$ is a unit. Write $f=f(0)+XQ$. Then $\xi Q(\xi)=-f(0)$, so $\xi$ is a fixed unit. All the hypotheses of the [Chapter 12 fixed-unit norm theorem](12-galois-representations-and-local-langlands.md#lifting-fixed-units-as-norms-in-henselian-rings) now hold in $(R,I)$. That theorem gives $y\bar y=\xi$. Choosing a polynomial representative $p$ of $y$ gives $p\bar p-X\in(f)$. This applies also when $f=1$, in which case the divisibility is automatic. The finite-ring and Henselian correction in Chapter 12 works in residue characteristic two. Its separate odd-prime binary-norm application places no oddness restriction here. [A2, `ExistsNormEqXModMonicOfAdicCompleteInvolution.lean:9–73`](../sources/SOURCES.md#chapter-19-integral-unitary-double-cosets)

**Lemma 19.6.9b (polynomial Gram factorization).** If $B\in\mathrm{GL}_n(\mathcal O)$ and $B^\dagger=B$, then there is $p\in\mathcal O[X]$ for which $P=p(B)\in\mathrm{GL}_n(\mathcal O)$ and $P^\dagger P=B$.

**Proof.** Set $f=\det(XI-B)$. It is monic. Entrywise conjugation carries it to the characteristic polynomial of $\bar B$, and transposition preserves the characteristic polynomial. Since $\bar B^{\,t}=B$, it follows that $\bar f=f$. Its constant coefficient is $(-1)^n\det B$, a unit. Take the polynomial from Lemma 19.6.9a. Each power $B^j$ is Hermitian and scalars are central, so $p(B)^\dagger=\bar p(B)$. The evaluations of the two scalar polynomials commute. Cayley–Hamilton then gives
$$
P^\dagger P=(\bar p p)(B)=B.
$$
The determinant of this product is a unit in the commutative ring $\mathcal O$, so $\det P$ is a unit, hence $P$ is an invertible matrix over $\mathcal O$. [A2, `UnitaryMemIntegralUnitaryDoubleCosetOfGLnDoubleC.lean:78–120,171–174`](../sources/SOURCES.md#chapter-19-integral-unitary-double-cosets)

Apply Lemma 19.6.9b to the reverse-diagonal matrix over $\mathcal O$. Its entries are fixed by $c$, it is symmetric, and $J_n^2=I$. For the resulting $h=p(J_n)$, the equation $h^\dagger h=J_n$ gives $(J_n h^\dagger)h=I$, exhibiting the integral inverse. Base change gives the same equation in $L$, and thus $(h^{-1})^\dagger J_n h^{-1}=I$. For $x\in G$,
$$
(hxh^{-1})^\dagger(hxh^{-1})
=(h^{-1})^\dagger x^\dagger J_n xh^{-1}
=(h^{-1})^\dagger J_n h^{-1}=I.
$$
This is the frame direction needed to reduce to the unit form. Conjugating by $h$ also preserves $\mathrm{GL}_n(\mathcal O)$, since $h$ and $h^{-1}$ belong to it. [A2, `UnitaryDoubleCosetOfGLintDoubleCoset.lean:56–78` · `InertPlaceHeckeDoubleCosetsInverseRepsLabel.lean:108–124`](../sources/SOURCES.md#chapter-19-integral-unitary-double-cosets)

#### Correcting the two factors and returning to the same subgroup

**Proof of Theorem 19.6.9.** Write $x=hgh^{-1}$, $y=hg'h^{-1}$, $A=hah^{-1}$ and $B=hbh^{-1}$. Then $x^\dagger x=y^\dagger y=I$, $A,B\in\mathrm{GL}_n(\mathcal O)$, and
$$
y=h(agb)h^{-1}=A x B.
$$
Set $H=A^\dagger A$ and $H_R=(B^{-1})^\dagger B^{-1}$. Both Gram matrices are Hermitian and are invertible over $\mathcal O$. Apply Lemma 19.6.9b to $H$ to obtain $P=p(H)$ with $P^\dagger P=H$. Put $u=A P^{-1}$. This is invertible over $\mathcal O$, with inverse $PA^{-1}$, and
$$
u^\dagger u=(P^{-1})^\dagger H P^{-1}
=(P^{-1})^\dagger P^\dagger P P^{-1}=I.
$$
The second factor is forced once $u$ is chosen. Define $w=x^{-1}u^{-1}y$ in $\mathrm{GL}_n(L)$. All three terms are unitary for $I$, so $w^\dagger w=I$ and $y=uxw$. It remains to prove that $w$ and its inverse are integral. [A2, `UnitaryMemIntegralUnitaryDoubleCosetOfGLnDoubleC.lean:125–192`](../sources/SOURCES.md#chapter-19-integral-unitary-double-cosets)

The original equation gives $Ax=yB^{-1}$ and $A=yB^{-1}x^{-1}$. Using $(x^{-1})^\dagger=x$ and $y^\dagger y=I$ we have
$$
H x=A^\dagger A x
=(yB^{-1}x^{-1})^\dagger y B^{-1}
=x (B^{-1})^\dagger y^\dagger y B^{-1}
=x H_R.
$$
Thus $H^j x=xH_R^j$ for all $j\ge0$ by induction. Scalar coefficients commute with $x$, so $P x=x p(H_R)$ for the same polynomial $p$. The original factors cancel in the following order:
$$
w=x^{-1}PA^{-1}y=x^{-1}PA^{-1}(AxB)
=x^{-1}P x B=p(H_R)B.
$$
The last expression has entries in $\mathcal O$. Its inverse is $w^\dagger$, which has integral entries by value preservation. Lifting the two matrices through the subring inclusion preserves both inverse equations by injectivity. Hence $w$ is the image of an invertible matrix over $\mathcal O$. This is the extra step in `doubleCoset_one` after `exists_unitary_factors` presents the integral matrix for the right factor. [A2, `UnitaryMemIntegralUnitaryDoubleCosetOfGLnDoubleC.lean:194–239` · `UnitaryDoubleCosetOfGLintDoubleCoset.lean:80–92` · `InvMemDoubleCosetAndComm.lean:358–374`](../sources/SOURCES.md#chapter-19-integral-unitary-double-cosets)

Finally, put $k_1=h^{-1}uh$ and $k_2=h^{-1}wh$. For either $z\in\{u,w\}$, the product $h^{-1}zh$ and its inverse $h^{-1}z^{-1}h$ are integral. Its form calculation is
$$
(h^{-1}zh)^\dagger J_n(h^{-1}zh)
=h^\dagger z^\dagger\big((h^{-1})^\dagger J_nh^{-1}\big) z h
=h^\dagger I h=J_n.
$$
Thus both $k_1,k_2$ belong to the original $K$. The equality is
$$
g'=h^{-1}yh=h^{-1}uxwh
=(h^{-1}uh)(h^{-1}xh)(h^{-1}wh)=k_1gk_2.
$$
This proves the equality inside $G$ by injectivity of its inclusion in $\mathrm{GL}_n(L)$. Conversely, factors in $K$ are integral general linear units, yielding the claimed injection on double cosets. [A2, `UnitaryDoubleCosetOfGLintDoubleCoset.lean:96–111`](../sources/SOURCES.md#chapter-19-integral-unitary-double-cosets)

#### Remarks and the original Cartan consumer

**Delete left integrality [Expository].** In the same $\mathbb Q_3(i)$ model take $g=I$, $g'=\operatorname{diag}(3,1/3)$, $b=\begin{pmatrix}1&0\\i&1\end{pmatrix}$, and $a=g'b^{-1}=\begin{pmatrix}3&0\\-i/3&1/3\end{pmatrix}$. Both $g,g'$ preserve $J_2$, and $b$ is an integral unit. The equation $g'=agb$ holds with $a\in\mathrm{GL}_2(L)$, but the bottom right entry of $a$ has order $-1$. If $g'=k_1 g k_2$ with $k_1,k_2\in K$, then $g'$ is a product of two invertible matrices over $\mathcal O$ and has integral entries. Its bottom right entry has order $-1$, a contradiction. This deletes only the membership of $a$ in `GLint`.

**The integer labels index the double cosets [Lean, read].** In `ZetaSumU.cartan_complete` at original lines 27–34, the input is a single $g\in G$. Line 31 calls `UnitaryDiv.exists_good_div` from §19.6.7, giving the same integral factors $a,b$ and a decreasing list $d$ of length $n$ with $d_i=-d_{n-1-i}$ and $g=a D_\varpi(d)b$. Line 32 calls `InertThetaCompare.exists_diag`. The paired powers of the fixed uniformizer multiply to $1$, so it gives an element $t\in G$ whose underlying matrix is $D_\varpi(d)$. Line 33 calls `T.unitaryDoubleCoset_of_GLintDoubleCoset` with inputs $t,g,a,b$ in that order. The conversion above gives $g=k_1tk_2$. Line 34 returns $i\mapsto d.\mathrm{getD}(i,0)$, $t$, the diagonal equality and the two factors. The default is unused at these indices because $|d|=n$.

Every decreasing symmetric integer list gives a unitary diagonal by the same diagonal lemma. If two such diagonals lie in the same $K$ double coset, the $K$ factors also give an integral GL equivalence. The uniqueness in §19.6.7 forces equality of the lists. Thus these lists give a bijection with $K\backslash G/K$, including the single empty label in rank zero. Equivalently, the first $\lfloor n/2\rfloor$ entries form a weakly decreasing list of nonnegative integers, and the other entries are recovered by reflection and negation, with a zero in the middle for odd $n$. The next two consumers, `kerU_biInv` and `sph_eq`, use the actual $K$ factors to absorb multiplication and evaluate on the same diagonal, respectively. [A2, `HasSumUnramifiedZetaSumUnitaryInert.lean:27–50`](../sources/SOURCES.md#chapter-19-integral-unitary-double-cosets)

**Reading scope.** The production proofs above belong to Levent Alpöge with Claude. The [declaration ledger](../sources/SOURCES.md#chapter-19-integral-unitary-double-cosets) identifies the Mathlib interfaces and the retained finite-module precompleteness supply. The graph evaluation through `UGraph.exists_kappa`, zonal existence and the Satake laws, the coset-sum and Haar comparisons, and the inert local-factor and Rallis inputs keep the scope of [§19.6.5](#1965-from-the-inert-spherical-sum-to-the-standard-local-factor) and [§19.6.6](#1966-how-bounded-zonal-functions-constrain-satake-parameters). The literature context for the local quotient is Gan–Qiu–Takeda, arXiv:1207.4709v3, §11.6, printed p. 54. Independent review and Lean kernel replay of this section's dependency cone are [Open]. [Gan–Qiu–Takeda](https://arxiv.org/pdf/1207.4709v3#page=54) · [Contributions](../CONTRIBUTIONS.md#chapter-19-1969-integral-unitary-double-cosets)

## 19.7 Status of the open items

| Section | Earlier [Open] item | Status now |
|---|---|---|
| 19.1 | Proof of `ShinGaloisRep` and a direct `Row0b` consumer | Closed by Lemmas 19.1–19.2: no proof, no consumer. The normalization against `wdOf` stays [Open], off the main path |
| 19.2 | Proof of `ChenevierHarris` and its use by `Row0b` | Closed by Lemmas 19.1–19.2 |
| 19.3.1 | Siegel-set control and the weighted torus integral | [Lean, read] for the assembly, control lemma and cone induction |
| 19.3.2 | Rational covering and compact-tail reduction | [Lean, read] for the induction and absorption; deeper compactness and modulus inputs [Open] |
| 19.3.3 | Translated lattice estimates and the torus majorant | [Lean, read] for the direct producer and consumers; the weighted count is read in §19.3.7. The Schwartz input is in §19.3.5 |
| 19.3.4 | Common denominator, full lattice and compact right action | [Lean, read] for the cited production bodies and consumers. The full lattice is proved in the place model |
| 19.3.5 | A common finite support and all-order Schwartz bound | [Lean, read] for the finite tensor decomposition, majorant and stated consumers. See §19.3.6 for the three model and chart producers |
| 19.3.6 | Compatible adelic coordinates and real parameters | [Lean, read] for the direct splitting, inverse chart and size producers. Compact two-sided comparison is textbook exposition |
| 19.3.7 | Uniform weighted lattice count | [Lean, read] for the count, its cell and coordinate lemmas and the stacked call. The place identification is read in §19.3.8 |
| 19.3.8 | CM-type place identification | [Lean, read] for `mk_tauE_bijective`, `places_bijective` and the enumeration `factEmb`. The host structure fields are inputs here and are derived in §19.3.9 |
| 19.3.9 | Host fields behind the place identification | [Lean, read] for the general producer `HostRaw.der` and the bodies of `cm`, `conj_iff`, `finrank_E`, `finrank_F`, `mem_F` and `cmType`. The raw-host constructors and the choice of $\varphi_0$ are read in §19.3.10; the general discriminant and root discriminant assignments are read in [§19.3.20](#19320-root-discriminant-bounds-for-the-general-raw-host) |
| 19.3.10 | Construction of the raw host and the choice of $\varphi_0$ | [Lean, read] for `AnyGrp.host` through `ModData.host`, `CharData.toHostRaw` and the modulus `EvenGrp.QS`, for `art_surj`, `exists_gen` and `exists_cmType`, and for the wiring from `fieldChi` to `exists_hostNF`. Theorem 19.3.10 is the conditional existence statement under `HostHyp`, $\gcd(M,qd)=1$, $e\ge2$ and the splitting at the odd primes dividing $M$. The second constructor `D7.hostRaw` is read for `layer_emb` and its field list here and in full in §19.3.11. `hostGroup` and `ordAny` are read in [§19.3.12](#19312-the-finite-group-and-the-stable-frame-order). The `FieldRows` producers stay [Lean] |
| 19.3.11 | Layer host of the second constructor | [Lean, read] for `layerExists`, `layerGalois`, `hostFixed`, `hostGalois`, `hostGalSpec`, `galEquiv`, the compatibility of `art0` under every embedding, `hostRaw` and `exists_hostAx`. Theorem 19.3.11 is the conditional statement under `HostHyp`, $e\ge2$ and injective $h$. The export certificate exhibits a path through the sample host `H0` and `record_nonempty`. The five discriminant producers are read in §19.3.13. The other arithmetic producers stay [Lean] |
| [19.3.11.1](#193111-complex-conjugation-the-real-fixed-field-and-the-cm-type-of-the-layer-host) | Layer conjugation, real fixed field and CM type | The three layer producers and five record assignments are [Lean, read]. Worked embedding tables are [Expository]. |
| [19.3.12](#19312-the-finite-group-and-the-stable-frame-order) | Finite group and stable frame order | Local R3 [Lean, read] for `hostGroup`, the frame projections, and the common-modulus step and attained minimum in `ordAny`. The pullback and nonsplitting examples are [Expository]. |
| [19.3.13](#19313-the-discriminant-of-the-second-hosts-real-subfield) | Discriminants of the second host | The real cyclotomic tower, coprime composita and five discriminant assignments are [Lean, read]. The weaker formulation and examples are [Expository]. |
| [19.3.14](#19314-integral-power-bases-and-discriminants-at-prime-power-conductor) | Integral power bases at prime-power conductor | The pinned discriminant and integral-closure proofs and the named layer calls are [Lean, read]. Calculations are [Expository]. |
| [19.3.15](#19315-integral-bases-at-general-cyclotomic-conductor) | Integral bases at general conductor | The pinned all-conductor induction and relative integral basis are [Lean, read]. The integer coordinate tables are [Expository]. |
| [19.3.16](#19316-relative-trace-after-extending-the-base-field) | Relative trace after extending the base field | The pinned compositum trace and trace-dual coordinates are [Lean, read]. The inverse coordinate proof and examples are [Expository]. |
| 19.3.17 | Cyclotomic integer presentation and translation | [Lean, read] for the two fixed Mathlib proofs and the named host call sites. The presentations and matrix formulas are textbook deductions. |
| 19.3.18 | Irreducibility and the minimal relation at all positive orders | [Lean, read] for the pinned prime transport, degree comparison, final integer and rational declarations, and named local consumer bridges. The hand proof and examples are [Expository]. |
| 19.3.19 | Power-basis isomorphism at two generators | [Lean, read] for the two lifts and inverse proofs in `equivOfRoot` and `equivOfMinpoly` and their action lemmas. The hand calculations are [Expository]. |
| [19.3.20](#19320-root-discriminant-bounds-for-the-general-raw-host) | General raw host discriminant supply | Local R3 [Lean, read] for the five assignments `discr_sq`, `discr_primes`, `rd_ge`, `rd_le` and `rd_sq_ge` at the cited bounds. The adjacent `C.unramEF` assignment stays at statement level. The finite computations are [Expository]. |
| [19.3.21](#19321-from-trivial-inertia-to-the-unit-relative-different) | Trivial inertia and the relative different | Local R3 [Lean, read] for `kc_not_dvd_different`, `kc_conj_eq`, `kc_unr` and the `discr_sq` consumer. The original host input `C.unramEF` is named [Lean]. |
| [19.3.22](#19322-constructing-the-unramified-extension-of-the-raw-host-the-decomposition-type-i-producer) | Raw-host unramifiedness and decomposition type I | Local R3 [Lean, read] for the two decomposition assertions and the separate inertia exclusion. |
| 19.4 | Does the RH proof consume the full `DoublingMethod`? How does the normalization compare? | Closed for the named full interface and `SiegelEisensteinSimplePole`: both are absent from the `riemannHypothesis` closure. Upstream `SiegelEisensteinContinuation`, the use of `DM` beyond the two bundle readers, and the $Z^*$ normalization remain [Open] |
| [19.5.1](#1951-the-doubling-normalizing-factor-at-split-places) | Split-place comparison with the published normalization | Closed at split places: `LFun.dv` and `LvTw_div_dv_split` [Lean, read] give $\prod_{i=1}^n\zeta_v(2s+i)$, as in Li's restatement [Paper]. Harris–Kudla–Sweet (6.16) matches the local factor term by term, including odd $b$ [Paper]. The original inert integral has the same denominator on the range of [§19.6.5.1](#19651-the-lapidrallis-denominator-at-an-inert-place). |
| [19.6](#from-a-pairing-of-theta-lifts-to-a-nonvanishing-test) | Second-term identity and Rallis field reader | Second-term identity stays [Open] (not stated by the inputs traced here). In §19.6, `seesaw_fubini`, `abstract_fubini_two_lifts`, `convergent_both_orientations` and `innerProductFormulaC_of_convergent` (consuming `SphericalVolumeLift.Convergent D` on $b=a+t>2a$) are [Lean, read] within the scope of the distinct-source review. Growth, height-integrability and adelic-integration suppliers remain [Lean], while the orientation and convergent analytic suppliers are read in [§19.6.1](#1961-conjugate-orientations-in-the-absolutely-convergent-range). Whole-bundle forwarding in the two Lemma 19.8 assembly bodies is [Lean, read]; global absence of a field reader in the export is an unverified author calculation and stays [Open] |
| [19.6.1](#1961-conjugate-orientations-in-the-absolutely-convergent-range) | Orientation and convergent analytic supply for the low-weight consumer | `thetaKernelPair_flip_conjugate`, `exists_adelicMajorantFrame_for_cartanInvolutions`, `unitary_theta_innerProduct_formula_convergent_range` ($s_0=(b-a)/2=t/2>a/2$) and `convergentInnerProduct_conjugateOrientation_weil` are [Lean, read] at author-level local R3. Their deeper `*Statement.lean`, adjoint-law and Weil-existence suppliers remain [Lean] at interface level. The scoped distinct-source review is complete. Lean kernel replay remains [Open] |
| [19.6.2](#1962-square-integrability-and-moderate-growth-of-theta-slices) | Target-slice $L^2$ and diagonal Petersson growth | Both production bodies are [Lean, read] at author-level local R3 with the two named analytic inputs. Independent review remains [Open] |
| [19.6.4](#1964-two-ranges-for-the-fock-siegelweil-formula) | Both ranges of the Fock Siegel–Weil formula | Author-level local R3 [Lean, read] for the range assembly, with the three named Published hypotheses. Independent review and kernel replay [Open]. |
| [19.6.5](#1965-from-the-inert-spherical-sum-to-the-standard-local-factor) | Inert local zeta integral | [Lean, read] at author-level local R3 for the conditional far-right evaluation, including the spherical-domain bound, coset transport and the exact archive ratio. A scoped same-source preliminary review accepted the internal A2 steps. [§19.6.5.1](#19651-the-lapidrallis-denominator-at-an-inert-place) gives the author-level comparison with the original formula in odd residue characteristic. Distinct-source review and kernel replay remain [Open]. |
| [19.6.6](#1966-how-bounded-zonal-functions-constrain-satake-parameters) | Trivial Satake bound from boundedness | [Lean, read] at author-level local R3 under `UnramDoublingInert`, with the same nonsplit `ParamBoundOn` consumer. Review and replay [Open]. |
| [19.6.7](#1967-why-unitary-cartan-exponents-come-in-opposite-pairs) | Symmetric elementary divisors at inert places | [Lean, read] at author-level local R3. The integral unitary conversion is proved in [§19.6.9](#1969-why-integral-gl-equivalence-gives-integral-unitary-double-cosets). |
| [19.6.8](#1968-why-a-submodule-and-its-ambient-module-have-compatible-bases) | Compatible bases over a PID | [Lean, read] at author-level local R3 for the maximal image ideal, the paired kernel splittings and basis extension. Independent review and Lean kernel replay [Open]. |
| [19.6.9](#1969-why-integral-gl-equivalence-gives-integral-unitary-double-cosets) | Integral unitary double-coset conversion and Cartan labels | [Lean, read] at author-level local R3 for the polynomial norm correction and the same two factors. Independent review and Lean kernel replay [Open]. |

The two Galois dependency questions and the full doubling dependency question are closed. The pattern in
Sections 19.4 and 19.6 adds a case to the polarity table of Section 18.1.2: a literature slot
whose name evokes a full theorem can be filled by a weaker proposition (`DM`), by `True`
(`UnusedSlot72`), or by a proposition whose reader has not been found.
