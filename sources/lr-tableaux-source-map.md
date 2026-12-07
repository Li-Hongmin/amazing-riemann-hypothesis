# Source map for Littlewood–Richardson tableaux and Schur multiplicities

[Chapter](../chapters/13-lr-tableaux.md) · [Source register](SOURCES.md#ch13-lr-tableaux-sources) · [Outline](../notes/outline.md#lr-tableaux-companion)

## Classical theorem and inherited inputs

- **[Paper]** Marc A. A. van Leeuwen, *The Littlewood–Richardson rule, and related combinatorics*, Proposition 1.4.3 and Theorem 1.4.4 on author-preprint p. 6, give the row convention and the general rule. Definition 3.1.1 on p. 15 and Proposition 3.2.1 on p. 16 give the coplactic changes on words and their compatibility with tableaux. The published chapter occupies pp. 95–145. The cited result-specific page numbers use the preprint pagination. [The theorem](https://arxiv.org/pdf/math/9908099#page=6) · [Coplactic operations](https://arxiv.org/pdf/math/9908099#page=15) · [Published record](https://doi.org/10.2969/msjmemoirs/01101c030)
- **[Paper]** John R. Stembridge, *A Concise Proof of the Littlewood-Richardson Rule*, *Electronic Journal of Combinatorics* 9 (2002), #N5, pp. 2–3, gives a proof by cancelling signed terms in an alternant expansion. His cut uses columns and the Bender–Knuth involution. Our chapter keeps the prescribed row word and uses single unmatched-letter moves fixing its first bad prefix. [Journal PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v9i1n5/pdf#page=2) · [DOI](https://doi.org/10.37236/1666)
- **[Paper]** D. E. Littlewood and A. R. Richardson, *Group characters and algebra*, *Philosophical Transactions A* 233 (1934), pp. 99–141. Van Leeuwen quotes historical p. 119, Theorem III, in §4.1 on preprint p. 23. Direct verification of the 1934 page is pending. [Historical record](https://doi.org/10.1098/rsta.1934.0015) · [Quotation and discussion](https://arxiv.org/pdf/math/9908099#page=23)
- **[Expository]** Sections 3–4 supply the stack matching, local row and column checks, cancellation with the shifted exponent and permutation, and extraction of the general coefficient. Section 5 computes the two skew determinant expansions independently of the word tests. The previous companion’s Theorems 2–4, published at book commit 8363403, supply the Hall coefficient, the skew tableau generating function, and induction and restriction multiplicities. Its final paragraph cites the general count. The straight alternant and rank cutoff come from the Frobenius chapter (Theorem 7) and Schur–Weyl chapter. [Skew Schur](../chapters/13-skew-schur.md) · [Frobenius characteristic](../chapters/13-frobenius-characteristic.md) · [Schur–Weyl](../chapters/13-schur-weyl-duality.md)

## Pinned source

The A2 archive by Levent Alpöge with Claude is pinned to compressed SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, toolchain `leanprover/lean4:v4.33.1` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The archive digest was recomputed for this companion. The toolchain and Mathlib pins are at `lean/lean-toolchain:1` and `lean/lake-manifest.json:6–15`. The source was read on 2026-12-07 in Shanghai. A2 paths below start at `lean/src/`. The source read is local to the declarations and call sites listed. [A2 source record](SOURCES.md#a2)

## A2 fixed-rank supply

The table gives a declaration-by-declaration breakdown of the local readings in the [skew Schur map](skew-schur-source-map.md). D/ abbreviates `Development/AbelianVarietyTheory/Proofs/DivisorProofs/` and Q/ abbreviates `Development/AbelianVarietyTheory/Definitions/Divisors/`. The bodies and the indicated call slices were reread for this chapter [Lean, read].

| Declaration | Fixed lines and role |
| --- | --- |
| `GlobalTheory.JSW.schur` | `Q/IsAddHaarMeasureVolumeLie.lean:11–13`. Straight determinant over the integer polynomial ring. Both the shape slots and variables use `Fin n`. The signed degree has a zero branch. |
| `GlobalTheory.JSW.schurAt` | `Q/IsAddHaarMeasureVolumeLie.lean:15`. Evaluation casts to complex coefficients. |
| `GlobalTheory.JSW.sphW` | `Q/IsAddHaarMeasureVolumeLie.lean:17–20`. The negative half-sum exponent factor multiplies the Schur evaluation on antitone vectors. The other branch returns zero. |
| `GlobalTheory.JSW.schur_zero` | `Q/IsAddHaarMeasureVolumeLie.lean:22–27`. The unit diagonal of the triangular matrix gives the base identity used in `D/ShintaniFormula.lean:44`. |
| `GlobalTheory.JSW.sphW_of_not_antitone` | `Q/IsAddHaarMeasureVolumeLie.lean:29–30`. The zero branch is used at `D/ShintaniFormula.lean:59`. |
| `GlobalTheory.JSW.esymm_eq_sum_filter_perm` | `D/EsymmEqSumFilterPerm.lean:7–13`. Rename variables to index subsets in the order used by the determinant permutation. |
| `GlobalTheory.JSW.esymm_mul_alternant` | `D/EsymmEqSumFilterPerm.lean:15–31`. Distribute the subset sum across the expanded determinant to raise each selected exponent by one. |
| `GlobalTheory.T.esymm_mul_det_pow_eq_sum_det_shifted` | `D/EsymmEqSumFilterPermStatement.lean:6–7`. Exposes the preceding producer at the call in `D/EsymmMulSchurPolynomialJacobiTrudi.lean:66`. |
| `Formalism.FT.SymmetricSeries.geom_mul` | `Formalism/ArtinHasse/ArtinHasseProofs/SymmSeries.lean:50–56`. Geometric-series inverse by comparing constant and higher coefficients. |
| `Formalism.FT.SymmetricSeries.coeff_prod_geom` | `Formalism/ArtinHasse/ArtinHasseProofs/SymmSeries.lean:89–95`. The coefficient of the geometric-series product is the sum of the complete symmetric monomials. |
| `GlobalTheory.JSW.Bialt.coeff_prod_one_sub_eq_zero` | `D/SchurMulDetEqDet.lean:12–24`. Finite-set induction bounds the degree of the product of linear factors. |
| `GlobalTheory.JSW.Bialt.ec` | `D/SchurMulDetEqDet.lean:26–28`. Coefficient of the product omitting one variable’s linear factor. |
| `GlobalTheory.JSW.Bialt.ec_eq_zero` | `D/SchurMulDetEqDet.lean:30–34`. The omitted factor reduces the degree bound to below the rank. |
| `GlobalTheory.JSW.Bialt.sum_ec_hsymm` | `D/SchurMulDetEqDet.lean:36–46`. Cancels all but one geometric factor, using `geom_mul` at 43 and `coeff_prod_geom` at 46. |
| `GlobalTheory.JSW.Bialt.sum_ec_hsymm'` | `D/SchurMulDetEqDet.lean:48–65`. Truncates the convolution to the rank using zero coefficients. |
| `GlobalTheory.JSW.Bialt.pow_matrix_eq` | `D/SchurMulDetEqDet.lean:67–76`. The same convolution factors the matrix of powers. |
| `GlobalTheory.JSW.Bialt.det_pow_matrix` | `D/SchurMulDetEqDet.lean:78–93`. Taking determinants and transposing identifies the straight Jacobi–Trudi factor. |
| `GlobalTheory.JSW.Bialt.schur_zero` | `D/SchurMulDetEqDet.lean:95–101`. A separate triangular evaluation at the zero shape. |
| `GlobalTheory.JSW.schur_mul_det_eq_det` | `D/SchurMulDetEqDet.lean:107–114`. The staircase instance identifies the common determinant factor with Vandermonde. The algebraic producer leaves `_hl` unused. |
| `GlobalTheory.T.schur_mul_vandermonde_det_eq_det` | `D/SchurMulDetEqDetStatement.lean:6–7`. Exposes the straight identity used at `D/EsymmMulSchurPolynomialJacobiTrudi.lean:72,85`. |
| `GlobalTheory.JSW.PieriDeterminant.vdm_ne` | `D/EsymmMulSchurPolynomialJacobiTrudi.lean:8–17`. Reverse the columns of the ordinary Vandermonde and use distinct variables. |
| `GlobalTheory.JSW.PieriDeterminant.adj` | `D/EsymmMulSchurPolynomialJacobiTrudi.lean:21–36`. Inside an equal-part interval, find the adjacent change from an unselected to a selected index. |
| `GlobalTheory.JSW.PieriDeterminant.det_zero` | `D/EsymmMulSchurPolynomialJacobiTrudi.lean:38–58`. Non-antitonicity gives such an interval. The adjacent exponents coincide after the staircase offset. |
| `GlobalTheory.JSW.esymm_mul_schur` | `D/EsymmMulSchurPolynomialJacobiTrudi.lean:63–90`. Multiply by Vandermonde, expand by cardinality-restricted subsets, discard zero determinants and cancel. The result adds one cell in each selected row and retains antitonicity. |
| `GlobalTheory.T.esymm_mul_schurPolynomialJacobiTrudi` | `D/EsymmMulSchurPolynomialJacobiTrudiStatement.lean:6–7`. Exposes the single elementary-factor statement. |
| `GlobalTheory.pieri_recursion_zero` | `D/PieriRecursionUnique.lean:6–86`. Remove the first column of a nonzero antitone target. Induct first on total size and second on the number of zero rows. Same-size competitors from a distinct subset either vanish off antitone vectors or acquire a new positive row and force all previous rows positive. The recurrence isolates the target. |
| `GlobalTheory.pieri_recursion_unique` | `D/PieriRecursionUnique.lean:88–102`. The difference of two families has the common recurrence, off-antitone vanishing, and base value zero. |
| `GlobalTheory.T.eq_of_pieri_recursion_of_eq_zero` | `D/PieriRecursionUniqueStatement.lean:6–7`. Exposes uniqueness for the same fixed rank and with the same hypotheses. |
| `GlobalTheory.JSW.shintani_formula` | `D/ShintaniFormula.lean:13–59`. Lines 22–26 give the normalized Whittaker family and zero-extended Schur family times `W 1`. Line 28 calls uniqueness. Lines 31–36 pay the recurrence by polynomial evaluation, 37–51 pay the common base value, and 52–59 undo normalization or use vanishing. |
| `GlobalTheory.T.shintani_formula_alt` | `D/ShintaniFormulaStatement.lean:8–9`. The wrapper exposes the same result. |
| `GlobalTheory.WhitTorus.whittaker_value_emb₂_tD` | `Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfNotAntitoneInt.lean:169–177`. The padded diagonal data are passed to `GlobalTheory.JSW.shintani_formula` at line 176. Scope is the call. |
| `GlobalTheory.JSW.ShiftWhit.main_of_fixed` | `Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SphericalWhittakerDiagonalShiftRamifiedCharacter.lean:143–150`. Nonnegative antitone exponents are passed by `toNat` and the formula rewrites the diagonal evaluation. Scope is the call. |
| `GlobalTheory.JSW.whit_mul_locGL_diagPow_of_fixed` | `D/WhitMulLocGLDiagPowOfFixed.lean:174–182`. Applies the wrapper to the translated Whittaker function and simplifies its base value at the identity diagonal. Scope is the call. |

The Whittaker vanishing and torus Hecke recursion wrappers are consumed at `D/ShintaniFormula.lean:15–16` as named [Lean] supplies. Their proofs and the broader Whittaker-vector construction are outside this local reading.

## A2 Heights and finite characters

The following paths start at `GroundTheory/HeightsAndTheta/Heights/RemainderTerms/`, with declarations in `GroundTheory.Heights₂.Heights.RestTerms` unless specified.

| Declaration | Source and scope |
| --- | --- |
| `completeSymmetric`; `schur` [Lean, read] | `Statements.lean:53–58`. The first tests the sign of the integer degree before applying `toNat`. The determinant uses the signed slot `lam i - i + j`. Its row count and variable type are independent. The polynomial is straight. |
| `symmetricGroupCharacter`; `partitionsOf` [Lean, read] | `Statements.lean:67–73`. The coefficient index is the row vector plus the decreasing staircase. The polynomial is Vandermonde times the product of the listed power sums. The finite partition filter enforces degree and antitonicity. The coefficient definition itself has no Specht module, `FDRep`, or trace. On genuine matching partitions the inherited Frobenius dictionary interprets the value as a trace. |
| `FrobeniusCharacterFormula.Statement`; `FrobeniusCharacterFormula.proof`; `FrobeniusCharacterFormula.full` [Lean, read] | `Statements.lean:197–201`, `PFrobeniusCharacterFormula.lean:13–60` and `Imports.lean:476–477`. Insert the product $p_qp_1^m$, use alternation and homogeneity, apply the partition expansion, and cancel the nonzero Vandermonde. The supplied statement starts at `q ≥ 1`. |
| `extraFactor`; `blockCoeff`; `extraFactor_expand` [Lean, read] | `Expand.lean:315–319,333–349`. The ordinary branch uses the list beginning with `q`. With `q=0` and positive `m` the formula calls the `q=1` case at `m-1`. With both zero it uses the zero partition and the unit. |
| `blockOut`; `hasDD_block`; `hasDD_gmf` [Lean, read] | `Expand.lean:351–361` and `BlockValue.lean:24–31`. Rewriting by `extraFactor_expand` prepares the Schur sum, after which the divided-difference statement distributes over it and over the product of blocks. |
| `pcnt`, `IsLattice`, `latticeWords` [Lean, read] | `Lattice.lean:16–17,19–20,22–23`. The finite prefix counts are ordered at all prefix lengths, and the final counts specify the content. |
| `Comb.IsStandard`, `Comb.rowWord`, `Comb.cellOfWord` [Lean, read] | `StatementsComb.lean:19–20,22–24,26–27`. The word records the row of each standard label. Its inverse uses the letter as row and the earlier occurrence count as column. |
| `youngCells`, `numStandardTable` [Lean, read] | `Statements.lean:60–65`. The diagram is straight, with each label used once in an order-preserving bijection. |
| `CombWordOfTableau.proof` [Lean, read] | `PCombWordOfTableau.lean:11–27`. The supplied prefix and row-cardinality facts give lattice membership and cell decoding. |
| `CombTableauOfWord.proof` [Lean, read] | `PCombTableauOfWord.lean:9–35`. The decoder becomes a bijection by injectivity and equality of finite cardinalities, and inversion recovers the original word. |
| `CombTableEqWords.Statement` [Lean, read] | `StatementsComb.lean:80–82`. The target is the standard straight-tableau count. [Chapter 9 map](standard-tableaux-source-map.md) |
| `CombTableEqWords.proof` [Lean, read] | `ImportsAlt.lean:11–36`. Packages row-word extraction and position decoding in an equivalence, then takes cardinalities. |
| `CombWordOfTableau.full`, `CombTableauOfWord.full`, `CombTableEqWords.full` [Lean, read] | `Imports.lean:362–363,374–375,377–378`. Apply the named supplies and assemble the straight standard-tableau count. |

In the Frobenius coefficient argument, `SchAltPartitionExpansion.full` is consumed at `Imports.lean:476–477`. The deeper strict-exponent decomposition and divided-difference inputs remain [Lean] at their interfaces.

The following paths start at `Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/`.

| Declaration | Fixed lines and role |
| --- | --- |
| `IsChar`, `IsIrr`, `ip` [Lean, read] | `Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabelDatum.lean:17,19–20,22–23`. The first two require actual finite-dimensional trace characters, with simplicity for `IsIrr`. The pairing uses the inverse of the second argument’s group element. |
| `GlobalTheory.CharDec.ip_char_nat` [Lean, read] | `CharacterDecompositionAndClassFunctionExpansion.lean:53–64`. The Hom space runs from the second representation to the first. Mathlib’s `FDRep.scalar_product_char_eq_finrank_equivariant` is a supplied [Lean] interface at line 60. [Pinned Mathlib Character.lean:208–225](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RepresentationTheory/Character.lean#L208-L225) |
| `GlobalTheory.CharDec.class_expand` [Lean, read] | `CharacterDecompositionAndClassFunctionExpansion.lean:168–189`. Subtract the character expansion and pair with each irreducible. The finite central-idempotent and orthogonality supplies at 170 and 185 remain [Lean]. |
| `GlobalTheory.CharDec.char_decomp` [Lean, read] | `CharacterDecompositionAndClassFunctionExpansion.lean:197–220`. The list repeats each irreducible according to its natural coefficient. |
| `GlobalTheory.charDec` [Lean, read] | `CharacterDecompositionAndClassFunctionExpansion.lean:254–256`. Its first field packages `char_decomp`. |
| `GlobalTheory.GLq.GenericConstituent.exists_generic_constituent`, call | `ExistsGenericConstituentHarishChandraCuspidal.lean:101–125`. At line 113 extract the list from the first field. A nonzero Whittaker pairing selects a constituent. The genuine-character input at 111–112 uses finite general linear group induction. [Previous character comparison](skew-schur-source-map.md) |

## Reading and verification

- **[Expository] Classical proof.** The fixed row convention, two reversible changes and sign-reversing involution give the general count. The finite certificate checks the example candidates, wrong reading direction, weakened prefix test, independent determinants and the two directions of the involution on bounded inputs.
- **[Lean, read]** Local body or call-site reading at the displayed declarations. The inherited companion maps document the separate formal induction, straight Schur and character contexts. [Frobenius map](frobenius-characteristic-source-map.md) · [Skew Schur map](skew-schur-source-map.md)
- **[Lean]** Recursive dependencies beyond the marked bodies, including the named Whittaker and deeper character inputs and Mathlib dependencies, are consumed at the recorded interfaces.
- **[Open] General formal count.** The checked source neighborhood supplies the single elementary factor, fixed-rank recursion uniqueness, a power-sum character coefficient and the standard-tableau count. A general Lean theorem counting lattice readings of skew semistandard fillings was not located within that reading.
- **[Open] Fresh kernel replay and declaration-level Main reachability.** Neither was established in this chapter. The Main, Green and RH assessments retain their prior scopes. The textbook proof has author-level verification, with independent mathematical review pending.
