# Declaration map for the absolutely convergent Cauchy character sum

[Read the companion](../chapters/13-cauchy-convergence.md) · [Bibliography and attribution](SOURCES.md#ch13-cauchy-convergence-sources)

The reference is Levent Alpöge with Claude, [archive A2](SOURCES.md#a2), joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The archive was read in place. `lean/lean-toolchain:1` specifies Lean `v4.33.1` and `lean/lake-manifest.json:6–13` pins Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All paths below start at `lean/src/Development/`. **CI** denotes `WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/` and **BD** denotes `AutomorphicSpectrum/Proofs/BlockDecomposition/`.

[Lean, read] refers to local inspection of the indicated proof and its use. [Lean] identifies dependencies taken as supplied at the indicated call. The proof and examples of the companion are [Expository]. A declaration-level compiled path from the displayed results to `lean/src/Main.lean:4–12`, and independent Lean kernel replay of this chain, are pending verification. A2's direct source calls establish the local use shown below. They give no verdict about the main theorem.

## Textbook inputs and outputs

| Chapter item | Source and role |
|---|---|
| Semistandard polynomial and zero-part convention | [Paper] Dwivedi, Blasiak and Grinberg, Remark 2.10, p. 6, gives the tableau monomial expansion. [Chapter 9 weighted basis](../chapters/09-gt-weyl-character.md#finite-interlacing-and-the-weighted-basis) supplies its use in the trace argument. [Bibliography](SOURCES.md#ch13-cauchy-convergence-sources) |
| Lemma 1 | [Expository] Specialize the preceding Chapter 13 formal Cauchy theorem one degree at a time and count weak compositions. [Formal Theorem 8](../chapters/13-frobenius-characteristic.md#4-cauchys-identity-and-the-complete-and-elementary-bases) |
| Theorem 2 | [Expository] The termwise tableau comparison, explicit uniform tail, and finite-subset proof are the companion's analytic argument. `Cauchy` is the corresponding A2 pointwise statement under its ordered-rank and complex-unit hypotheses. |
| Corollary 3 and compact interpretation | [Expository] The partition bijection transports the unordered sum and absolute bound. The interpretation as a trace consumes the published compact model comparison. [Chapter 9 trace](../chapters/09-gt-weyl-character.md#from-the-model-to-the-actual-compact-type) · [Inherited declaration map](gt-weyl-character-source-map.md#transport-to-actual-compact-types) |
| Examples and deleted-hypothesis tests | [Expository] Forced two-letter columns and the inherited Jacobi–Trudi determinant give the coefficients. Singleton row terms supply the divergence tests. [Formal Lemma 9](../chapters/13-frobenius-characteristic.md#4-cauchys-identity-and-the-complete-and-elementary-bases) |

## General statement and assembly

| A2 declaration and location | Role |
|---|---|
| `CI/SchurJT.lean:12–27` `hN`, `hZ`, `jt`, `padN`, `cjt` | [Lean, read] Finite homogeneous sum, extension by zero to negative degrees, transposed Jacobi–Trudi determinant, zero padding, and determinant majorant. |
| `CI/SchurJT.lean:29–54` `HGen`, `ERel`, `AltJT`, `JTPad`, `SchurJT`, `SumBd`, `BetaGen`, `BetaAll` | [Lean, read] The interfaces used in assembly. Positive real bounds enter the determinant estimates. Distinct second-alphabet entries occur in `BetaGen`. |
| `CI/SchurJT.lean:56–62` `Cauchy` | [Lean, read] Ordered ranks, complex units, weak pointwise norm bounds and strict `‖X‖ * A * B < 1`. Returns `Summable` of the norms and exact `HasSum`. |
| `CI/CauchyFormula/CauchyOfBetaBounds.lean:11–25` `CauchyPositivity.exists_pos`; `30–47` `cauchy_of_beta_bounds` | [Lean, read] Continuity at zero allows both bounds to be replaced by a positive maximum with the same small parameter. When either original bound is nonpositive the product at that maximum evaluated at zero is zero. Apply the all-entry formula and compare the norm product to the summable determinant majorant after padding. |
| `CI/CauchyVariationInequality.lean:14–18` `cauchy_variation_inequality` | [Lean, read] Assembles the homogeneous series, bounds, Schur comparison, distinct-letter sum, passage to all entries and padding into `Cauchy`. |

## Estimates, finite determinants and limits

| Supplier and location | Role |
|---|---|
| `CI/HGenerators/CompleteHomogeneousGenerating.lean:77–114` `complete_homogeneous_generating` | [Lean, read] Multiply absolutely summable coordinate geometric families and regroup by total exponent. The cardinality estimate for degree $p$ bounds the norm by $(p+1)^r A^p$. `pi_hasSum` and `card_le` are supplied in the same file at 22–50 and 52–63 [Lean]. |
| `CI/ProductCoefficients/ElementaryRelationOfGenerating.lean:111–129` `elementary_relation_of_generating` | [Lean, read] Match two finite coefficient ranges using their respective vanishing conditions. `coeff_eq` at 88–106 supplies the coefficient identity [Lean]. The `HGen` argument is unused in this body. |
| `CI/StaircaseDeterminants/AlternatingJacobiTrudiOfRelation.lean:19–25,67–70` `factor`, `alternating_jacobi_trudi_of_relation` | [Lean, read] Factor the power matrix through the elementary/complete relation and take determinants, using the staircase determinant equal to one. |
| `CI/AlternantEvaluation/SchurJacobiTrudiOfAlternating.lean:69–82` `schur_jacobi_trudi_of_alternating` | [Lean, read] Compare after multiplication by the staircase alternant in the Laurent polynomial ring, cancel there and evaluate the determinant. The named evaluation-separation and alternant facts are supplied [Lean]. |
| `CI/JacobiTrudiPadding/JacobiTrudiPadding.lean:15–53` `det_unitri`, `jt_pad_add`, `jacobi_trudi_padding` | [Lean, read] Padding creates a zero upper-right block and a lower unitriangular trailing block. Their determinants yield the original value. |
| `CI/PolynomialGeometricSums/HomogeneousSumBound.lean:55–71,73–107,112–132` `jt_le`, `summable_pi`, `summable_poly_geom`, `homogeneous_sum_bound` | [Lean, read] Sum over determinant permutations using the entry estimate at lines 35–53 [Lean]. The weight separates over the coordinates of the index vector with geometric ratio $\rho AB$. Construct a summable product and restrict it to antitone vectors. |
| `CI/BetaGenerators/BetaGeneratingOfSumBound.lean:123–175,177–223,228–299` `finite_id`, `KL_mono`, `KL_exh`, `entry_lim`, `altN_ne`, `beta_generating_of_sum_bound` | [Lean, read] Apply finite Cauchy–Binet, subtract the staircase from the strictly decreasing minor indices, and identify both determinants. Finite index sets exhaust the partitions. Complete homogeneous series give matrix entry limits. The determinant limits agree, and the staircase factor can be cancelled for distinct second-alphabet entries. `AAInvW.cauchyBinet` and Mathlib's Vandermonde and determinant limit facts are named supplies [Lean]. |
| `CI/ContinuityOfH/BetaAllOfGenerating.lean:13–27,32–131` `continuous_hN`, `continuous_hZ`, `continuous_jt`, `beta_all_of_generating` | [Lean, read] Increase $B$ to $B'$ with the strict disk condition intact. The nearby entries $\beta_j\exp(tj)$ are eventually distinct for $t\to0^+$ and remain bounded by $B'$. Dominate all shape terms by the same summable majorant, apply the named Mathlib dominated-convergence result [Lean], and use continuity of the product, whose denominators are nonzero. |

## Three-by-two specialization and consumers

| A2 declaration and location | Role |
|---|---|
| `BD/CauchyIdentitySchurGL3GL2.lean:13–25` `antitonePairEquiv` | [Lean, read] The inverse subtracts the second entry from the first in the naturals. Antitonicity ensures the reconstruction. |
| Same file `27–31` `padN_pair`, `33–36` `pair_cast`, `38–39` `pair_sum` | [Lean, read] The three-entry label gets a trailing zero. The two-entry label undergoes only the integer cast. The total exponent is $m+2n$. |
| Same file `41–49` `GlobalTheory.CompanionTheory.CauchyUnit.cauchy_unit` | [Lean, read] Instantiate `Cauchy` at ranks $3,2$ and bounds $1,1$. Select the `HasSum` conjunct and transport it by Mathlib's `Equiv.hasSum_iff` [Lean]. |
| `BD/CauchyIdentitySchurGL3GL2Statement.lean:13–15` `GlobalTheory.T.cauchy_identity_schur_GL3_GL2` | [Lean, read] Exposes the same absolute-radius identity as a named local `HasSum` supplier. |
| `BD/NormCpowLtOne.lean:21–25,41–82` `norm_cpow_lt_one`, `unramified_sum` | [Lean, read] Use the real-part condition on $s$ to obtain the strict disk bound. Calls at 59–60 use the given alphabets and their componentwise inverses. In the second branch, the rank-three triple is invariant as a multiset under inversion, so the factors retain only the inversion of the rank-two variables. The Shintani and local zeta interfaces invoked here are named supplies [Lean]. |
| `CI/CauchyVariationInequality.lean:20–21` `cauchy_local_inequality`; `WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/CauchyAll.lean:7` `cauchyAll` | [Lean, read] A separate named branch applies the local-prime wrapper to the general theorem and passes it to a prime assembly. `cauchy_local_of_cauchy` and `cauchy_of_local_prime` are named supplies [Lean] for this map. |
