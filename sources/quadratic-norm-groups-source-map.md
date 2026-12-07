# Source map for quadratic norm groups and Hilbert symbols over Qp

[English companion](../chapters/11-quadratic-norm-groups-and-hilbert-symbols.md) · [Source register](SOURCES.md#ch11-quadratic-symbols-sources)

## Classical pages

| Tag | Fixed source | Reading and use |
|---|---|---|
| [Paper] | J.-P. Serre, *A Course in Arithmetic*, Springer GTM 7, English edition 1973, II §2.2, pp. 14–15 | Newton lifting lemma, Theorem 1 and its corollaries. The chapter writes the corrections specifically for a unit square root, at odd primes and at 2. |
| [Paper] | Serre, II §3.3, Theorems 3–4 and corollaries, pp. 17–18 | The odd and dyadic square criteria, representatives, and unit coordinates. |
| [Paper] | Serre, III §1.1, Propositions 1–2, pp. 19–20 | The ternary form, its symmetry, and the norm criterion. |
| [Paper] | Serre, III §1.2, Theorems 1–2 and proofs, pp. 20–23 | The local formulas, nondegeneracy and matrices. Serre derives the quadratic index from the local formula. This companion takes the already established index as input and then derives the formulas. The specialization at the radicand minus one is the earlier Chapter 11 example. |
| [Paper] | Serre, III §2.1, Theorem 3, p. 23 | Global product formula, cited at the boundary of the local chapter. |
| [Paper] | J. S. Milne, *Class Field Theory*, v4.03 (2020-08-06), I §1, Theorem 1.1(b), printed p. 20, PDF p. 29 | Finite abelian Artin quotient and norm index. The chapter uses the degree-two index through the existing Chapter 15 proof. |

Original pages checked online on 2026-12-07. Serre PDF SHA-256 `0a3d61aff5de5be99d34f641d4087e5342c39c22f282addbcece156feaf2d839`. Milne PDF SHA-256 `50d79af78250a9f1117ad9d337e0b231704a533fc707966ed1bfa52e13d498f5`. [Rochester-hosted Serre](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Serre-Course.pdf) · [Milne's author PDF](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=29)

## Fixed archive and production bodies

[A2](SOURCES.md#a2) is the archive by Levent Alpöge with Claude, read in the external `RH-lean-archive/lean` tree. Joined tarball SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Toolchain `leanprover/lean4:v4.33.1` at `lean-toolchain:1`. Mathlib pin `0df444a360eaa60ab8c11dca51a86af692955474` at `lake-manifest.json:6–13`. Read on 2026-12-07 in Asia/Shanghai.

All paths below are relative to `lean/src/`. Local abbreviations are `LF` = `GroundTheory/LocalFields`, `GF` = `GroundTheory/GlobalFields`, and `WQ` = `LF/QuadraticAbelian/WeilRepQuadratic.lean`. `[Lean, read]` attests the specified body or call.

| Declaration | Fixed file and lines | Evidence and reading boundary |
|---|---|---|
| `normUnits`, `coe_normUnits` | `LF/ExistsUnitFiltrationUnitsLeRangeNormUnits.lean:18–26` | [Lean, read] Wraps the determinant norm with `Units.map` on the fields. Coercion to the field gives the determinant norm by reflexivity. |
| `normIntegerUnits`, `coe_normIntegerUnits`, `normUnits_unitsIncl` | Same file `:123–133` | [Lean, read] Uses the integer rings, then compares via the field-unit inclusions. |
| `ord_norm` | Same file `:195–201` | [Lean, read] Reads the reduction to the uniformizer-order declarations. The order of a nonzero norm is the residue degree times the normalized upstairs order. Supply inherited from Chapter 15 §15.4.3.15. |
| `normal_of_finrank_eq_two`, `isGalois_of_finrank_eq_two`, `card_gal_eq_two`, `exists_ne_one_gal`, `conj`, `conj_ne_one`, `eq_one_or_eq_conj` | `WQ:21–66` | [Lean, read] Splits the remaining factor of the minimal polynomial after extracting one root. Separability is in the context. Uses the degree to enumerate the two automorphisms. |
| `isMulCommutative_gal`, `isAbelianGalois_of_finrank_eq_two` | `WQ:136–139,210–215` | [Lean, read] The two automorphism cases give commutativity. The local context includes compatible valuation, finite dimension, separability and degree two. |
| `index_range_normUnits_eq_two` | `WQ:219–238` | [Lean, read] Embeds the field into the separable closure, invokes the finite abelian index on its image, and maps norm witnesses along the algebra equivalence and its inverse before substituting the degree. |
| `index_range_normUnits_of_isAbelianGalois` | `LF/NormCorrespondence.lean:15–18` | [Lean, read] Takes cardinalities in the finite local reciprocity equivalence, using the inverse cardinality equality and the finite Galois degree. |
| `bijective_abelianizationOf`, `localReciprocityAbelian` | `LF/LocalReciprocityUniversal.lean:293–306` | [Lean, read] Removes abelianization for an abelian group and composes with finite reciprocity at the call. The deeper reciprocity supply is inherited from Chapter 15. |
| `finiteIndex_range_normUnits`, `isOpen_range_normUnits` | `WQ:240–244` | [Lean, read] Uses the index and the closed norm range. The properness route to closedness remains the Chapter 15 input. |
| `quadChar` | `WQ:248–255` | [Lean, read] Sign by membership in the full field norm range, with multiplicativity from the four branches of Mathlib's index-two membership law. |
| `quadChar_apply_of_mem`, `quadChar_apply_of_notMem`, `quadChar_eq_one_iff` | `WQ:257–269` | [Lean, read] Evaluates the two signs and distinguishes them under coercion to the complex field. |
| `quadChar_normUnits`, `quadChar_sq`, `quadChar_mul_self` | `WQ:271–282` | [Lean, read] A norm supplies its own range witness. The two signs have square one, and multiplication gives the value on a square. |
| `quadChar_ne_one`, `isOpen_ker_quadChar` | `WQ:284–298` | [Lean, read] Index two rules out a trivial character, and the kernel is the open norm image. |
| `normResidueSymbol`, `normResidueSymbol_apply`, `ker_normResidueSymbol` | `GF/NormResidueSymbol/RangeFiniteLocalNormLeKerLocalSymbol.lean:66–79,118–138` | [Lean, read] Galois-group-valued for a fixed finite abelian extension. The proof transports norm witnesses through the embedded field and rewrites finite restriction of reciprocity to identify the kernel. The comparison with the sign after specializing to degree two is [Expository]. |
| `normIntegerUnits_surjective`, `map_normIntegerUnits_unitFiltration` | `LF/UnramifiedNormSurj.lean:170–190` | Inherited Chapter 11 proof. The new chapter invokes its unit-surjectivity endpoint. |
| `mem_range_normUnits_iff` | `LF/UnramifiedNormSurj.lean:235–251` | [Lean, read] The order formula and integral-unit surjectivity give the full unramified valuation test, using a scalar uniformizer power times an upstairs unit for the reverse implication. |
| `map_integerUnitsOver_eq_of_ramificationIdx_eq_one`, `eventually_map_integerUnitsOver_eq`, `mem_range_ideleNorm_iff_forall` | `GF/IdeleGroups/LocalNormsEverywhere.lean:28–67` | [Lean, read] Read the single-coordinate witness, cofinite deduction and removal of the restricted-product condition by the two cofinite inputs. |
| `mem_range_ideleNorm_iff` | `GF/IdeleGroups/LocalNorms.lean:194–205` | [Lean, read] Reads the two directions at the criterion, consuming the gluing theorem from Chapter 11 §11.4.3.6. |
| `mem_range_norm_iff_diagonal_mem_range_ideleNorm`, `mem_range_norm_iff_forall_local`, `mem_range_norm_iff_forall_local_of_finrank_eq_two` | `GF/HasseNorm.lean:49–62,98–105` | [Lean, read] Read the wrappers and idelic criterion call. The cohomological global direction is inherited from Chapter 11, including the original Hasse norm source. |
| `exists_basis_one_sqrt_of_finrank_two`, `TNorm.exists_sq_sub`, `np_of_finrank_two` | `Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NpOfFinrankTwo.lean:9–65` | [Lean, read] Completes the square, transports the basis to the tensor algebra and calls the quadratic Hasse input. The local text consumes the square-root basis and its norm description. |
| `norm_of_basis_one_sqrt` | `Development/AbelianVarietyTheory/PublishedTheorems/AdelicLattices₂/AlgebraMapNormOfBasisOneSqrt.lean:220–231` | [Lean, read] Computes both multiplication columns and evaluates the two-by-two determinant. |
| `hasseNormSt` | `Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/HasseNormTheoremQuadraticExtension.lean:13–32` | [Lean, read] Reads the wrapper to the S-unit theorem in the nonsquare branch and the direct split branch. The deeper Chapter 5 proof is inherited. |

## Direct consumers

`B` is `Development/AutomorphicSpectrum/Proofs/BlockDecomposition`. `W` is `PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/LocalWhittakerDuality`.

| Declaration | Fixed file and lines | Evidence and reading boundary |
|---|---|---|
| `Ad3.K.GL2LocalData.nsg` | `W/LocalFunctionalEquationFinite.lean:83` | [Lean, read] The existential witness is in the full field group. |
| `Ad3.K.GL2LocalData.WGaussLam` | `W/WSteps.lean:25–28` | [Lean, read] The conditional Fourier identity takes the sign and reciprocal modulus as separate factors. Its conclusion identifies the constant with `lamE E χ η`. |
| `GlobalTheory.CompanionTheory.GaussLam.wGaussLam` | `B/WeilGaussConstantHypothesis.lean:95–188` | [Lean, read] Lines 101–113 identify the supplied character through `coe_normUnits`. Lines 114–134 get continuity and a negative witness via the open kernel and nontriviality. Line 138 supplies the witness to Schwartz separation. Lines 166–174 use `quadChar_sq` to replace the inverse character. Deeper analytic inputs retain the source boundaries in Chapter 15. |
| `GlobalTheory.CompanionTheory.SphTheta.UnramQuad.exists_quadChar_unramified` | `B/ExistsQuadCharUnramified.lean:14–70` | [Lean, read] Lines 19–41 derive residue degree two and combine even norm order with the index to prove the converse. Lines 42–70 evaluate `nsg` by membership and package the sign, unramifiedness, square and value at minus one. |
| `GlobalTheory.CompanionTheory.RwKF.rwkf` | `B/FieldWeilMaxCompactFixedVector.lean:203–230` | [Lean, read] The indicated slice sends the actual witness tuple into the unramified Weil Gauss calculation at 212–218, identifying the originally supplied character along the way. |
| `UpperTheory.V.FW.locFin` | `Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FerreroWashingtonIndex/LocFin.lean:47–92` | [Lean, read] Reads the finite-place norm deduction and the direct calls at 82 and 87. The original ideal and CM norm steps remain Chapter 11 supplies. |

[Expository] The new proof and examples are Hongmin Li's textbook exposition with OpenAI Codex assistance. Community verification of A2 is recorded separately. Searches used Hilbert symbol, norm-residue symbol, square-class and quadratic-norm terminology, plus declaration and call names. [Open] The fixed formal counterpart for the general pairing on two square classes and the two explicit formulas remains to be located or checked. This local reading establishes neither kernel replay nor declaration-level Main reachability.
