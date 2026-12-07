# Tensor characteristic identities from invariant flags · source map

This map follows the local proof of the [tensor identities](../chapters/09-tensor-characteristic-identities.md). A2 is Levent Alpöge's archive with Claude. The joined archive SHA-256 is `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Its `lean/lean-toolchain:1` pins Lean v4.33.1. Its `lean/lake-manifest.json:6–15` pins the Mathlib community library at `0df444a360eaa60ab8c11dca51a86af692955474`. [A2 record](SOURCES.md#a2) · [Mathlib pin](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

Paths below are under `lean/src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/` of the archive. `K/` abbreviates `LaplaceOperators/KTypeLemma/`. The byte hashes are for the source files read and compared to their tar members.

| A2 file | SHA-256 |
|---|---|
| `IsInfUnitary.lean` | `71de9fd90651044e59b0f8542ca3cb3e7a8df0b0b838bc20cedc38d24e679b6f` |
| `K/QuotientHighestWeightTensorStandard.lean` | `a9591751fad1d5782fc123a3ea26ef43e05cd71be09f06f05cf047220dd1fc81` |
| `K/VkGenSubStable.lean` | `958629fb65ad6427434c4d77c25027b7f990093995d83f73749ba5d357b24a63` |
| `K/VermaProductIdentity.lean` | `dac2f067e880819128b2f475988abcd2498e96c54bafa38c0d5d3e3bdf1c2498` |
| `K/MemEigenTensorSpaceIff.lean` | `9f4c7283f44baa26d8ab01f6ddbde7932139742b34a19f86141be2d441e3dcd9` |

## Coordinates and action [Lean, read]

| Declaration | Source | Role in the companion |
|---|---|---|
| `IsGlRep` | `IsInfUnitary.lean:15–17` | Full matrix-unit commutator, including diagonal operators. |
| `root`, `rho` | same, 50–52 | Zero-based diagonal weight difference and half-sum convention. |
| `genSub` | same, 81–82 | Intersection of all stable superspaces. |
| `prj`, `tensV`, `tensVd` | `K/QuotientHighestWeightTensorStandard.lean:19–25` | Slot projection and diagonal actions. The dual slot uses negative transpose. |
| `eeV`, `eeVd` | same, 27–31 | $A$ is the operator-entry transpose, $B$ is the negative of the operator-entry matrix. |
| `thV`, `thVd` | same, 33–35 | $a_t=\lambda_t-(n-1)/2$, $b_s=-\lambda_s-(n-1)/2$. |
| `prodShift` | same, 37–39 | List product of shifted endomorphisms. |
| `vk_tensV_apply`, `vk_tensVd_apply` | `K/VkGenSubStable.lean:15–21` | Evaluate the two tensor actions on a slot. |
| `vk_eeV_apply`, `vk_eeVd_apply` | same, 23–29 | Evaluate the two characteristic operators on a slot. |
| `vk_rel` | same, 31–36 | Evaluate the supplied commutator on a module vector. |
| `vk_eeV_comm` | same, 38–53 | Sum the standard coordinate corrections, splitting on the output slot. |
| `vk_eeVd_comm` | same, 55–73 | Sum the negative-transpose corrections, with opposite sign and other output slot. |
| `vk_natCast_Ioi` | `K/VermaProductIdentity.lean:15–19` | Cast the natural tail count to the scalar-field expression. |
| `vk_stepV` | same, 21–52 | Lowering gives zero to the left, the diagonal gives the strict-tail count, and the upper terms give the right slots. |
| `vk_stepVd` | same, 54–82 | Negative upper terms give the left slots, the diagonal gives the strict-head count, and lowering gives zero to the right. |

## Stable generation and killing [Lean, read]

| Declaration | Source | Role in the companion |
|---|---|---|
| `vk_le_genSub`, `vk_genSub_stable`, `vk_genSub_mono` | `K/VkGenSubStable.lean:81–92` | Containment, stability and nesting for generated subspaces. |
| `vk_genSub_map` | same, 94–103 | Take the stable inverse image of the next subspace under a commuting map. |
| `vk_shift_comm` | same, 105–108 | Scalar shift keeps commutation with the tensor action. |
| `vk_aeval_lin` | same, 110–111 | Evaluate a single polynomial factor. |
| `vk_kill` | same, 113–179 | Suffix induction starts at the empty tail. Lines 141–149 place the first factor on the right of the evaluated suffix. Lines 150–172 handle the first and later generators separately, using the scalar difference on a later generator. Lines 173–179 recover the full list. |
| `vk_prodShift_eq` | same, 181–185 | Identify the ordered list product with polynomial evaluation in one operator. |
| `vk_single_smul` | `K/VermaProductIdentity.lean:84–89` | Scalar linearity of a single slot. |
| `vk_gen_top` | same, 91–125 | The set of module vectors whose every slot copy lies in the generated tensor subspace is a stable submodule. All tuples follow by finite single-slot summation. |
| `vk_tensV_single`, `vk_tensVd_single` | same, 127–137 | Compute the correction to a single-slot tensor action. |
| `vk_hT_V`, `vk_hT_Vd` | same, 139–159 | The difference between the coordinate and tensor actions belongs to the span of copies of that same module vector. |

## Existing interfaces

| Declaration | Location | Handoff |
|---|---|---|
| `VermaProductIdentity` | `K/QuotientHighestWeightTensorStandard.lean:55–59` | Real labels, finite rank, complex module in `Type`, one lowest diagonal eigenvector generating the module. No finiteness of the module is assumed. |
| `verma_product_identity` | `K/VermaProductIdentity.lean:163–190` | Inherited outer account. Calls the standard step at 170 and the dual step at 186. Uses `Fin.rev` on the dual generators, scalars and strict inequalities. |
| `Xs`, `mem_eigenTensorSpace_iff` | `K/QuotientHighestWeightTensorStandard.lean:41–42`, `K/MemEigenTensorSpaceIff.lean:18–22` | Intersection of the coordinate subspace with the kernel of a shift, expressed as coordinates in the given submodule and an eigen-equation. |
| `lowestKType_tensor_lift` | `K/MemEigenTensorSpaceIff.lean:24,44–52,64–68` | Existing consumer interface. Takes the standard product at 48, then uses it in the shifted Lagrange identity at 67. `StrictAnti lam` belongs to this consumer, not the product wrapper. |

The interface rows locate the handoff to the [prior Verma reading](../chapters/12-verma-modules-and-highest-weights.md#reading-the-fixed-lean-comparisons). The cone, polynomial projection and compact transfer retain their inherited scope. Mathlib support for finite sums, submodules, endomorphisms and polynomial evaluation enters at named uses in the listed source. This chapter samples no deeper Mathlib proofs. A fresh kernel replay and declaration-level `Main` reachability for the slice remain [Open] here.

## Classical pages and hand proofs

- **[Paper]** M. D. Gould, *Applications of the characteristic identity for GL(N)*, Ann. Inst. H. Poincaré A **29** (1978), 51–83, §1, printed p. 52 (PDF p. 3). The fundamental matrix in the highest-weight convention and its shifted roots are given there. PDF SHA-256 `97d35f0e7de2e632528c3060df1245830fd3c44e76c3d3d8ba8bb7b33e6439f3`. [Numdam original](https://www.numdam.org/item/AIHPA_1978__29_1_51_0.pdf#page=3)
- **[Paper]** Phillip S. Isaac, Jason L. Werry and Mark D. Gould, *Characteristic identities for Lie (super)algebras*, arXiv:1412.6852v1 (2014), PDF p. 2, §§2.1 and 2.3, and p. 3, §§2.4–2.5. The matrix, its negative transpose and the two highest-weight root lists provide the comparison. PDF SHA-256 `26fea610f844b3a1c83265e2f76a0934ff3177710bb51ed77096588d68c768b9`. Both author texts were checked online on 2026-12-07. [Author preprint](https://arxiv.org/pdf/1412.6852v1#page=2)
- **[Expository]** The commutator cancellation, stable filtration proof and comparison of index conventions are the book's exposition of the pinned and classical material. The arbitrary complex weight and cyclic-submodule formulations are hand-proof consequences, and the rank-two and rank-three calculations and controls are direct evaluations. [Chapter](../chapters/09-tensor-characteristic-identities.md)
