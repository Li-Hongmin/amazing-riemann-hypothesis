# Declaration map for Witt cancellation and Hermitian spaces

[English companion](../chapters/05-witt-cancellation-and-hermitian-spaces.md) · [Bibliography](SOURCES.md#ch05-witt-cancellation-sources)

The A2 archive from Levent Alpöge with Claude is pinned by joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The toolchain at `lean/lean-toolchain:1` is Lean v4.33.1. The manifest at `lean/lake-manifest.json:6–13` pins Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Paths below are relative to `lean/`. Reading levels follow the [proof map](../notes/proof-map.md#reading-levels-used-in-this-note). Read on 2026-12-07, Shanghai.

## Classical statements and examples

| Claim | Evidence |
| --- | --- |
| Examples 1 and 2 | [Expository] Explicit congruences over the Gaussian rationals. Example 2 leaves a nonzero diagonal line. |
| Definitions, involution, trace and norm | [Expository] Fixed and anti-fixed coordinates give the quadratic basis and the trace and determinant of multiplication. See the corresponding quadratic-extension declarations below. |
| Lemma 1 | [Expository] Surjectivity onto the restricted conjugate dual and a direct argument for the radical of the complement. Witt 1937, Satz 1, p. 33, gives the symmetric predecessor. |
| Lemma 2 | [Expository] Trace-one self-pairing and successive line splits. Witt 1937, Satz 2, pp. 33–34, gives the symmetric specialization. |
| Lemma 3 | [Expository] The normalized partner and half-length correction coincide with the local CM formula below. Witt 1937, Hilfssatz, p. 34, gives the binary calculation, with the second vector scaled by two. |
| Lemma 4 and Theorem 5 | [Expository] Expands and applies the archived rank-one adjustment, using $-1$ in the exceptional branch. Witt 1937, Satz 4, p. 34, reduces to cancelling a line and compares perpendiculars. Gallier–Quaintance, Theorem 29.46, p. 1065, obtains cancellation via extension under condition (T). |
| Nondegenerate extension | [Expository] Post-cancellation construction on the two orthogonal sums. |
| Theorem 6 | [Expository] Repeated splitting, cancellation, and induction on a prescribed totally isotropic subspace. Witt 1937, Satz 5, p. 35, handles one splitting and uniqueness in the symmetric case. Gallier–Quaintance, Theorem 29.34, p. 1048, treats the strong decomposition with the anisotropic remainder. The general chapter proof of uniqueness is a hand proof. |
| Example 3 and controls | [Expository] Real signature $(3,2)$ by a rational-coordinate isometry. Direct Gram and parity arguments show the limits in characteristic two, for a degenerate form, and over Gaussian integers. |
| Relative rank | [Expository] Split torus on hyperbolic pairs and a character-space upper bound. The archive comparisons below concern the index and adapted coordinates. |
| Tensor trace and the Weil model | [Expository] Tensor Gram invertibility, alternation and trace nondegeneracy. [Paper] Weil 1964, p. 143 and Chapter I §§3–5, pp. 148–150, for the central extension, symplectic bicharacter and translation–modulation model. |

## Fixed formal statements, splitting and cancellation

The following four filenames below are in `src/GroundTheory/AutomorphicForms/`. The declarations there are in the `GroundTheory.Automorphic` namespace, with form-specific operations in `HermitianForm`.

| Declaration and fixed lines | Reading |
| --- | --- |
| `QuadraticConj.lean:129–159`, `conjLinear_conjLinear`, `conj`, `conj_apply`, `conj_conj`, `conj_algebraMap`, `add_conj`, `mul_conj` | [Lean, read] Local R3 for involution and the outer trace and norm identities. Multiplication for the constructor and quadratic trace infrastructure enter as named inputs. |
| `HermitianSpaces.lean:56–90`, `IsHermitianFor`, `conjHom`, `HermitianForm`, `unitaryGroup`, `mem_unitaryGroup` | [Lean] Definitions read. [Lean, read] R3 for group closure and the membership identity. The nonsingularity field is bijectivity to the linear dual. |
| `HermitianOrthogonal.lean:20–26,28–77`, `exists_trace_eq_one`, `exists_not_mem_range`, `conj_eq_self_iff`, `exists_mul_conj_eq_one_ne_one` | [Lean, read] R3. Separability supplies nonzero field trace. The exceptional case uses the ratio of the conjugate of a nonfixed scalar to that scalar. |
| `HermitianOrthogonal.lean:87–122,126–205,208–235`, `Isometric`, `conj_toSesq`, `toSesq_smul_left`, `toSesq_smul_right`, `eq_zero_of_forall`, `toSesq_eq_zero_comm`, `conj_toSesq_self`, `toSesq_self_mem_range`, `Isometric.refl`, `Isometric.symm`, `Isometric.trans`, `Isometric.finrank_eq`, `prod`, `prod_apply`, `Isometric.prod`, `isometric_prod_comm`, `isometric_prod_assoc`, `ofUnit`, `ofUnit_apply` | [Lean] Isometry and product/line definitions. The symmetry, scalar and radical lemmas are R3 [Lean, read]. Product, line and equivalence identities describe the objects of cancellation. |
| `HermitianOrthogonal.lean:238–309`, `IsOrthoCompl`, `restrict`, `isometric_prod_restrict`, `isOrthoCompl_span_singleton` | [Lean, read] R3 for the restriction's nonsingularity, direct sum isometry and line splitting. |
| `HermitianOrthogonal.lean:315–333`, `exists_apply_self_ne_zero` | [Lean, read] R3. Scale a cross term to trace one. The proof by successive complements in the chapter also follows the induction in the archived cancellation. |
| `HermitianWitt.lean:14–39,244–281`, `bijective_of_injective_sesq`, `orthogonal`, `mem_orthogonal`, `isOrthoCompl_orthogonal` | [Lean, read] R3 for finite-basis surjectivity and the splitting, with the orthogonal definition at 244–248. The archive uses the dual in the opposite slot from Lemma 1. |
| `HermitianWitt.lean:69–145`, `quasiReflection`, `quasiReflection_apply`, `toSesq_quasiReflection`, `equivOfIsometry`, `equivOfIsometry_apply`, `exists_isometry_apply_eq_of_ne`, `exists_isometry_apply_eq` | [Lean, read] R3. Rank-one expansion, injectivity, denominator identity and norm-one fallback. |
| `HermitianWitt.lean:43–67,147–242`, `toSesq_self_ne_zero_of_eq`, `exists_isometric_prod_ofUnit`, `isometric_of_prod_ofUnit`, `isometric_of_prod_isometric_prod` | [Lean, read] R3. Cancels an orthogonal line by correcting the isometry and restricting both directions, then inducts on the dimension of the common summand. |
| `HermitianWitt.lean:283–335`, `toSesq_prodEquivOfIsCompl`, `exists_extend_of_isOrthoCompl`, `exists_extend_of_nondegenerate` | [Lean, read] R3. Line 305 visibly calls cancellation. `src/GroundTheory/AutomorphicForms/HermitianWittExtension.lean:36–52` gives its use in the nondegenerate branch of `exists_extend` at 50. Only that branch is included here [Lean] R2 for the broader statement. |

## Hyperbolic plane, index and decomposition

| Declaration and fixed lines | Reading |
| --- | --- |
| `src/CompanionTheory/SpectralGeometry/CountingDefinitions/AdelicEulerProducts/HypJ.lean:11–14`, `hypJ` | [Lean] Definition. The leading two-by-two block is the standard unit cross-pairing matrix. |
| `src/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/IsotropicVectorSplitsHyperbolicPlane.lean:16–109,111–190`, `hE_eq_dot`, `hLin`, `hLin_apply`, `hE_conj`, `exists_partner`, `finrank_perp`, `gram_eq`, `det_ne_zero_of_hypJ`, `selfDualLattice_projection_mem_of_unit_length`, `sigma_invol`, `splitHyp` | [Lean, read] R3. The misleadingly named projection theorem at 111–172 supplies a field Gram congruence via a basis of a perpendicular kernel. It takes no integral lattice argument. |
| `src/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/IsotropicVectorSplitsHyperbolicPlaneStatement.lean:7–8`, `GlobalTheory.T.isotropic_vector_splits_hyperbolic_plane` | [Lean, read] R3 for the wrapper calling `splitHyp`. |
| `src/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean:596–641`, `wittIndex`, `isGreatest_wittIndex`, `finrank_le_wittIndex`, `le_wittIndex_iff`, `wittIndex_pos_iff`, `wittIndex_eq_zero_iff` | [Lean, read] R3 for the named index lemmas and read definition. The supremum is attained by boundedness and the zero subspace. The zero test uses a vector and its span. |
| `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MajorantExistsAndWittDecomposition.lean:25–128`, `isoFrame_le`, `isoFrame_extend`, `aniso_or_hypDec`, `maj_and_witt` | [Lean, read] R3. The matrix proof concatenates isotropic frames and uses maximal rank. The calls to `wittLowEx` at 109, `exists_hypDec_mem_NI` at 118 and `exists_isMaj` at 128 are the named suppliers. |
| `src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MajorantExistsAndWittDecompositionStatement.lean:19–20`, `GlobalTheory.T.majorant_exists_and_witt_decomposition` | [Lean, read] R3 for the forwarding wrapper. |

## Host and Weil interfaces

| Declaration and fixed lines | Reading |
| --- | --- |
| `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ConjEMemHostFIff.lean:12–46,174–200`, `HostRaw`, `HostAx`, `isCMField_hostE`, `galE_conjE`, `isConj_iff_galE`, `conjE_apply`, `conjE_mem_hostF_iff` | [Lean] Structures. [Lean, read] R3 for the named projections and conjugation identity, which use `HostDer`. |
| `src/Formalism/LocalRingCardinality/DataHost.lean:39–109`, `Host`; `src/Development/AutomorphicArithmetic/CharacterBoxes/HostOfField.lean:8–23`, `hostOfField`, `supplyOfAdm` | [Lean] Structure. [Lean, read] R3 for the two forwarding terms. |
| `src/Development/AutomorphicArithmetic/ShortNorms/hostOfFieldOf.lean:97–119,159–255`, `hof_exists_host`, `hostOfFieldOf` | [Lean, read] R3 for construction of the initial host from admitted choices. Local R3 for the main assembly through 255. Its analytical and prime-selection suppliers enter at their named interfaces. The field equality is retained at 210 and 223, with the same field after setting `TT`. |
| `src/Development/AutomorphicArithmetic/PrimitiveCosets/CoreAtH.lean:29–41`, `CoreAtH`; `CoreGm.lean:12–74` in the same directory, `UpperTheory.Comparison₂.core_gm` | [Lean] Conditional input definition. [Lean, read] R3 for the supplied-interfaces Fourier/size argument. |
| `src/Development/AbelianVarietyTheory/Definitions/Divisors/HilbertNinetyQuotientHomEqIff.lean:119–132,326–335`, `Darboux`, `Darboux.rho`, `IsSplitting`, `hTens`, `symp`, `actB`, `actAB` | [Lean] Read definitions. The trace receives an explicit scalar and Darboux coordinates intertwine the alternating form with the standard cross difference. |
| `src/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/WeilTensorModels.lean:98–105,160–215,350–370`, `IsStd`, `Spc`, `form`, `HasSig`, `IsCartan`, `Spc.IsHerm`, `Spc.IsSkew`, `Model`, `Rep`, `Base.IsGood`, `Geo.IsGood` | [Lean] Read definitions. In the left-linear convention the textbook Gram matrix is the transpose of the archived matrix when the slots are reversed. The model holds an adelic Darboux isomorphism, local vacua, a measure and a domain. |
| Same file, 518–548,552–592, `Plane`, `skip`, `Plane.IsAdapted`, `stepFac`, `StepBeta`, `StepAlpha`, `LocalMatching`, `ThetaIntegralsAgree` | [Lean] Read definitions and quantified inputs. The hyperbolic and integral clauses of `Plane.IsAdapted` have separate roles. |
| `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneAutomorphicFunctionTwist.lean:21–73`, `planeMap`, `planeMap_apply`, `planeMap_bij`, `scaleMap`, `scaleMat`, `scaleMat_mulVec`, `scaleMat_mul`, `scaleMat_one`, `scaleGL` | [Lean, read] R3 for the local coordinate construction. Integral splitting across a spanning lattice gives surjectivity before rank gives injectivity. The diagonal action is then conjugated into the original coordinates. |
| `src/Development/AbelianVarietyTheory/Definitions/Divisors/MatchingOfParts.lean:8–43`, `KDecay`, `KConst`, `KCoinv`, `KBeta`, `KAlpha`, `KReal`, `KFin`, `agree_of_parts`, `matching_of_parts` | [Lean] Definitions. [Lean, read] Local R3 for the actual package constructors. Decay, constant-term, coinvariant and two step inputs supply agreement. Real and finite matching witnesses supply local matching. |
| `src/Development/WeilBound/ThetaLifts/AgreeOfLeaves.lean:7–8`, `agree_of_leaves`; `src/Development/WeilBound/ThetaLifts/Reductions/FiniteClosure/TheoremKOfMod.lean:14–27`, `theoremK_head2_of_mod`, `thetaIntegralsAgree_and_localMatching_of_siegelWeil`, `theoremK_head2` | [Lean, read] Local R3 for the outer constructors and calls. The latter passes the named local and archimedean data and two Siegel–Weil inputs to `Tr.closeSph`. |
| `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SiegelEisensteinSecondTermHypotheses.lean:44–73`, `nonempty_hyps_definite_side_of_closed_bound`, `every_character_of_theta_integrals_local_matching` | [Lean, read] Local R3 for the outer proof terms. The formulas at 49–54 consume both supplied inputs in the row and grid constructions. Suppliers enter at their existing read boundaries. |

The inherited arithmetic inputs are [trace realization](../chapters/01-statement-and-fidelity.md#12214-from-a-rational-hermitian-trace-form-to-a-euclidean-lattice), [lattice summability](../chapters/01-statement-and-fidelity.md#12213-from-a-rational-trace-form-to-gaussian-summability), and [finite-place norm transport](../chapters/05-the-square-root-barrier-core-gm.md#53117-finite-place-completion-embeddings-and-tensor-norm-transport).

## Verification boundaries

The listed proof terms have local source readings. The cited trace, dimension, and matrix infrastructure belongs to Mathlib. Fresh kernel replay and declaration-level dependency from the exported `Main` theorems are [Open] checks for this chapter. The local direct calls, including cancellation into extension and the adapted-plane consumer, are visible in the cited source. The community replay and dependency work is recorded independently. [Community record](https://github.com/aapolipponen/rh-lean-check-lumi)
