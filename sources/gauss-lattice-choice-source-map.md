# Source map for Gauss integral independence

[Companion chapter](../chapters/09-gauss-lattice-choice.md) · [Source ledger](SOURCES.md#ch09-gauss-choice-sources)

A2 is Levent Alpöge with Claude's joined `lean.tar.gz`, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The archive's `lean-toolchain:1` pins Lean `v4.33.1`. Its `lake-manifest.json:5–16` pins Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The A2 paths below are relative to `src/Formalism/HermitianCurvature/`. Proof-file ranges are inclusive and were read on 2026-12-07. [Archive provenance](SOURCES.md#a2) · [Pinned Mathlib tree](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

## Interfaces

The following local definitions were read [Lean, read].

| A2 file and declaration | Lines | Role |
| --- | --- | --- |
| `BlockKernelPropertiesOfSteps.lean`, `A5.LocalDatum` | 10–29 | The formal setting includes Hausdorffness, a compact open reference subring, the unit scaling and representative conditions, Artinian and reduced ring hypotheses, unitarity and self-duality of the reference subring. |
| `ThetaExistenceInductiveFromPieces.lean`, `A6.IsLat` | 14–15 | Open and compact additive subgroup. |
| Same file, `perp` | 17–28 | Character annihilator and its additive subgroup laws. |
| Same file, `volL` | 30–31 | Relative-index ratio with the reference subring. |
| Same file, `LatInvN` | 41–42 | All points and all translation vectors with coordinates in the period. |
| Same file, `intK` | 49–50 | Relative volume to the coordinate dimension times the sum at coordinatewise quotient representatives. |
| Same file, `hessM` | 105–106 | Matrix for a fixed invertible Hessian parameter. |
| Same file, `gaussF` | 110–112 | Phase on the coordinate support and zero elsewhere. |
| Same file, `GaussAdm` | 114–115 | Inverse-phase triviality for every vector in the coordinate annihilator. |
| Same file, `IsGamma` | 117–122 | Unit modulus, square-class invariance and equality for every admissible periodic pair. |
| Same file, `IntKRefine` | 209–213 | Fine integral equals coarse integral for the same supported periodic function. |
| Same file, `GaussIndep` | 318–324 | Fixed local datum and all nonzero naturals units, then any dimension and symmetric matrix with unit determinant, then arbitrary pairs under compact openness, admissibility and periodicity of both. The conclusion is complex equality. |

**Named input [Lean].** `PerpLat` in the same statement file at 220–224 supplies compact openness of the annihilator, biduality, and reciprocal volume. `HermitianCurvatureProofs/IntegralLatticeRefinementIdentity.lean:435–438` wraps `perp_lat` at 326–346. The wrapper was read. The annihilator proof below that interface is a named supply here. This chapter uses only the middle output, biduality on each original support. `GaussModulus` at 311–316 and `HessDet` at 307–309 supply separate inputs to the Hessian consumer. [Modulus companion and its reading boundary](quadratic-gauss-sums-source-map.md)

## Refining a period

The relevant A2 proofs in this table were read [Lean, read].

| A2 file under `HermitianCurvatureProofs/` and declaration | Lines | Role |
| --- | --- | --- |
| `KernelNonzeroModulusDeterminantEq.lean`, `gi` | 15 | Relative-index ratio. |
| Same file, `gi_of_le` | 20–34 | Computes the ratio with a common lower subgroup. |
| Same file, `Lat` and `relIndex_ne_zero` | 65–67, 69–75 | Compactness and openness yield finite index. |
| Same file, `gi_trans` | 83–95 | Takes a triple intersection and cancels the common index. |
| `IntegralLatticeRefinementIdentity.lean`, `A6x3.finsum_fst` | 10–32 | Counts the finite nonempty fibre. Also handles infinite support under the archive's totalized sum, a branch unnecessary for the chapter's finite sums. |
| Same file, `volL_eq` | 38 | Rewrites the volume as `gi`. |
| Same file, `out_sub_mem` | 40–48 | Coarse representative minus fine representative belongs to the coarse period. |
| Same file, `lat_iff` | 56–57 | Transfers the compact-open hypotheses. |
| Same file, `volL_refine` | 59–65 | Uses `gi_trans` and containment to extract one index factor. |
| Same file, `P.integral_field_refinement` | 402–427 | At 405–415, the quotient equivalence and coordinate cardinality give the index power. At 417–423 periodicity absorbs the lift discrepancy. At 424–427 unfolding `intK` and rewriting `volL_refine` cancel the index power. The compact-support parameters in `IntKRefine` are retained in the statement and unused in this totalized proof. |

Mathlib's quotient equivalences, quotient representative identities, index multiplicativity and general finite-sum API are inherited library inputs [Lean]. The chapter gives the corresponding coset counting argument for the Gauss integrands. [Pinned Mathlib tree](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

## Independence production

The namespace for the following declarations is `Formalism.FourierDecayAlt.P.A6x7.Ind` in `HermitianCurvatureProofs/GaussIndexIndependentOfChoice.lean`. These bodies were read [Lean, read].

| Declaration | Lines | Proof operation |
| --- | --- | --- |
| `finsum_zero_of_fibres` | 665–678 | Converts a finitely supported sum to a Finset sum and groups over the image of that finite support. |
| `finsum_zero_of_shift` | 680–690 | Reindexes by an equivalence and cancels the factor $1-\omega$. |
| `qf` and `qf_add` | 696, 698–705 | Polarizes using symmetry and the unit $2$. |
| `psi_ne_zero` | 707–711 | Multiplies the character at opposite arguments to get $1$. |
| `gaussF_pos` and `gaussF_neg` | 715–717, 719–721 | Unfolds the two branches of the support indicator. |
| `single_mem` | 723–727 | Puts a single-coordinate vector in a coordinate subgroup. |
| `inv_cons` | 729–746 | Tests periodicity at zero for membership and unit phase, then polarizes and cancels at every support point. |
| `inv_sup` | 748–768 | Splits each coordinate over the two supports. Outside the sum, subtraction of the shift would contradict nonmembership. |
| `inv_mem` | 770–782 | Applies admissibility to the chosen dual vector, a coordinate test vector and their sum. Inverse polarization and biduality put the shift in the support. |
| `shiftF` | 784–801 | Uses the unit determinant to multiply back by the matrix. The phase at the inverse shift equals the inverse quadratic phase. The outside-support case uses subgroup membership of the shift. |
| `fin_supp` | 808–823 | The image of a compact lattice in the discrete period quotient is finite. The support is contained in its coordinate product. |
| `key` | 825–909 | Proves equality of the two unweighted sums at the same period. |
| `isLat_inf` | 911–912 | Compact-open intersection in a Hausdorff space. |
| `isLat_sup` | 914–925 | Open by containment of an open subgroup, compact by continuous addition on the compact product. |
| `main` | 927–961 | Proves the full quantified independence claim. |

In `key`, lines 832–841 take the finitely supported difference and group it by reduction to the smaller support quotient. Lines 843–858 compare lifts and kill the zero fibre pointwise. Lines 860–871 choose a nontrivial character using biduality and use `inv_mem` and admissibility to set up the translation. Lines 873–886 record the section discrepancy in the common period. Lines 888–896 preserve fibre membership using the shift and period containments. Lines 898–908 absorb the discrepancy using **both** periodicities, apply **both** phase-shift identities, and show the character multiplier is constant on the fibre. Line 909 handles the zero extension of the fibre mask.

In `main`, lines 929–935 compute the empty-coordinate case as $1$. Lines 936–947 obtain $2$ a unit, build the intersection and sum, and recover the period containment with a coordinate test. Lines 948–953 refine twice and restrict both invariances. Lines 954–961 use `inv_sup`, cancel the common volume from the proof obligation by congruence, and compare the two unweighted sums with the sum-lattice sum via `key`. Line 965 is the public wrapper `Formalism.FourierDecayAlt.P.gauss_index_independent_of_choice`.

## The Hessian consumer

**[Lean, read]** `GaussIndexIndependentOfChoice.lean:342–459` is `A6x7.Hess.main`. Lines 372–394 fix the Hessian determinant unit, positive normalization and choice of pair for each parameter. Lines 395–405 use `hGI` on the same matrix with the arbitrary pair first and the chosen pair second. All eight lattice hypotheses match the order of the definition at 318–324. Lines 422–425 use `hGM` for the unit norm after this complex identity. Lines 458–459 discharge the universally quantified pair clause of `IsGamma` using the comparison. `GaussHess` and `GaussHessAssemble` are stated in `ThetaExistenceInductiveFromPieces.lean:326–332`, and the wrapper `gauss_hessian_index_of_parts` is at 465–466 of the proof file.

**Local routing.** `HeisenbergConjugationMeasurePreserving.lean:1295` is a direct alias `gaussian_independence`. `HermitianCurvatureProofs/GermExpansionMatrixFunction.lean:43–46,99–105` applies the Hessian assembly and lists the independence producer first among candidates for its goal. This is source inspection of the tactic body [Lean, read]. Other shared tactic candidate lists alone give no declaration graph.

**Evidence.** The English proof is a classical hand proof [Expository]. The finite analogue in Taylor's original preprint, printed p. 5, Theorem 1.12, uses cancellation over a subgroup on which the phase is trivial [Paper]. The two examples and deleted-premise controls are hand calculations with an exact cyclotomic arithmetic check [Checked]. The reading scope is local [Lean, read]. A fresh kernel replay of these declarations and compiled declaration reachability from `Main` are open checks [Open]. [Taylor's original text](https://arxiv.org/pdf/2208.06319#page=5)
