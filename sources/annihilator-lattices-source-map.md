# Annihilator lattices source map

[Chapter](../chapters/09-annihilator-lattices.md) · [Bibliography and credit](SOURCES.md#ch09-annihilator-lattice-sources)

**Version.** A2 is Levent Alpöge with Claude's joined archive, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Its toolchain is Lean v4.33.1 and `lean/lake-manifest.json:6–15` fixes Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. A2 paths are relative to `lean/src/Formalism/HermitianCurvature/`. With the exception of the explicitly marked choice-independence boundary, the indicated A2 declarations are locally read [Lean, read] on 2026-12-07. [A2 archive record](SOURCES.md#a2)

## Datum and output

| Declaration | Lines | Actual role |
| --- | --- | --- |
| `A5.LocalDatum` | `BlockKernelPropertiesOfSteps.lean:10–29` | Hausdorff, open, compact at 13–17. Eventual entry, Artinian and reduced structure and unit representatives at 19–25. Unitarity at 27 and the reference annihilator equivalence at 29. |
| `A6.IsLat`, `A6.perp` | `ThetaExistenceInductiveFromPieces.lean:14–15,17–28` | Compact openness and the additive subgroup obtained by testing every product. Subgroup closure uses distributivity and the character laws. |
| `A6.volL`, `A6.mulLat` | same, 30–31, 33 | Ratio of relative indices and scalar image. |
| `A6.VolScale`, `A6.PerpLat` | same, 215–218, 220–224 | Scalar image and volume scaling contract. PerpLat adds invertibility of every positive natural number in the ambient ring and requires the three annihilator outputs in order. |

## Finite descent

The following names are under `Formalism.FourierDecayAlt.P.A6x3` in `HermitianCurvatureProofs/IntegralLatticeRefinementIdentity.lean`.

| Declaration | Lines | Proof and handoff |
| --- | --- | --- |
| `mem_perp`, `perp_anti`, `le_perp_perp` | 94, 96–97, 99–102 | Unfold membership, restrict the test group, and swap multiplication factors for the canonical inclusion. |
| `mulLeft_injective`, `mem_mulLat`, `mulLat_inv_mulLat`, `perp_mulLat` | 50–52, 104–109, 111–115, 117–128 | Cancel a unit, characterize its image by the inverse, cancel successive scalar maps, and move the unit across the product in the character test. |
| `psi_out` | 130–135 | A chosen lift differs from the input by a member of the restricted subgroup. Its extra character factor is one. |
| `charOf` | 137–150 | Evaluate at the chosen lift. The zero law uses `psi_out` and addition uses quotient induction twice followed by the lift identity. |
| `charOf_mk`, `charOf_eq_iff` | 152–153, 155–170 | Evaluate on a supplied lift. Equality is equivalent to the parameter difference lying in the annihilator of the upper lattice. Division uses that character values are units. |
| `dualMap` | 172–173 | Choose the parameter lift from the quotient of the annihilator by the restriction of the upper lattice. |
| `dualMap_injective` | 175–183 | Use `charOf_eq_iff`, rewrite using self-duality and use the opposite sign difference from Lean's quotient equality convention. |
| `dualMap_mk` | 185–191 | Compare the chosen parameter with a specified lift, using the difference in the restricted subgroup and self-duality. |
| `card_addChar` | 193–196 | Install a `Fintype` and transport Mathlib's formula across the two `Nat.card` conversions. |
| `dualMap_bijective_mul` | 198–212 | Nonzero index supplies a finite bottom quotient at 201. The cardinal comparison at 202–205 is closed by `perp_mulLat`, self-duality and transport by the inverse unit at 206–212. The hand proof produces a nonzero orthogonality coefficient for each character. |
| `exists_charOf` | 214–238 | Build the projection at 217–220. Apply bottom surjectivity to the pullback at 221. Evaluate on the upper subgroup at 222–227. A middle subgroup element has class zero, so its character value is one at 228–234. Finish by quotient extensionality. |
| `dualMap_bijective` | 240–245 | Combine the injection with `exists_charOf` and identify the value at the resulting class via `dualMap_mk`. |
| `relIndex_perp` | 247–257 | The tower product gives nonzero intermediate index. Take cardinalities through the proved bijection and simplify with `card_addChar`. |
| `perp_perp` | 259–280 | After proving the quotient finite, place the candidate in the upper lattice. For a nonzero class find a separating Mathlib character and represent it via `exists_charOf`. Symmetry contradicts the annihilator test. |

**Mathlib [Lean, read].** `AddChar.sum_eq_ite` translates the sum by a witness to nontriviality, then cancels. `AddChar.card_eq` combines the orthogonality upper bound with an injection obtained from explicit characters on a direct sum of cyclic groups. `AddChar.complexBasis` packages independence and the cardinal formula. `AddChar.exists_apply_ne_zero` compares the expansions of a point indicator at a nonzero point and at zero. Its separating test is `ψ a ≠ 1`. [Sum, 325–336](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Group/AddChar.lean#L325-L336) · [Count, basis and separation, 101–149](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/FiniteAbelian/PontryaginDuality.lean#L101-L149)

## Volume and scaling

The names in the table are under `Formalism.FourierDecayAlt.P.A5x5` in `HermitianCurvatureProofs/KernelNonzeroModulusDeterminantEq.lean`.

| Declaration | Lines | Proof and handoff |
| --- | --- | --- |
| `gi`, `gi_self` | 15, 17–18 | Define the two-way ratio and evaluate the identity ratio. |
| `gi_of_le` | 20–34 | Refine both sides by the common smaller subgroup and cancel the same nonzero index factor. |
| `gi_map` | 36–40 | Rewrite the indices using comap and cancel comap after injective transport. |
| `Lat`, `relIndex_ne_zero`, `gi_pos` | 65–67, 69–75, 77–81 | Restrict the open subgroup to the compact group, use the finite quotient result, then cast the two indices to positive reals. |
| `gi_trans` | 83–95 | Use the open triple intersection in all three ratios and cancel the middle factor. |
| `modK_eq`, `modK_one`, `lat_R` | 103, 105–109, 124 | Identify the modulus with a ratio, check unit normalization, and package the reference subgroup. |
| `lat_mulR`, `modK_pos`, `modK_mul` | 126–144, 146–149, 151–164 | The inverse unit proves openness, the unit image proves compactness, and the positive ratios multiply through the scaled reference. |

`BlockKernelPropertiesOfSteps.lean:35–36,38–39` defines `mulR` and `modK`. In `IntegralLatticeRefinementIdentity.lean:38,56–57,67–79,81–86`, `volL_eq` identifies the ratios, `lat_iff` converts between the two compact-open predicates, `lat_mulLat` uses the unit and inverse maps and `volL_mulLat` uses `gi_trans` and `gi_map`. The wrapper `volume_scaling_identity` at 360–363 packages both results.

**Index convention [Lean, read].** Mathlib's definitions give the natural cardinal of a quotient and the index of the restricted subgroup. Zero is the infinite-quotient convention. `to_additive` generates the additive versions. [Pinned Index.lean, 54–65](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/GroupTheory/Index.lean#L54-L65)

## Compact open annihilators

All line numbers in the following table refer to `IntegralLatticeRefinementIdentity.lean`.

| Declaration | Lines | Proof and handoff |
| --- | --- | --- |
| `A6x3.perp_R` | 289–291 | Extensionality turns `LocalDatum.selfDual` into a subgroup equality. |
| `A6x3.nat_mul_mem` | 293–297 | Apply the index annihilation lemma in the restricted subgroup of the numerator group, then rewrite natural scalar addition as multiplication in the ring. |
| `A6x3.perp_small` | 299–324 | At 302–311 the nonzero index and the integer-unit premise supply the inner scaled reference. At 312–320 the annihilator contains the reference and is closed inside the compact inverse-scaled reference. Line 316 calls finite biduality. At 321–324 dual index equality and the two containments give the reciprocal product. |
| `A6x3.perp_lat` | 326–346 | At 329–336 use the opposite index to move the original lattice into the reference. At 337 call the small case. At 338–342 undo scaling in the annihilator and the bidual. At 343–346 use the same scalar volume factor on both sides of the comparison with the small case. |
| `P.orthogonal_lattice_properties` | 435–438 | Convert the compact-open input at 437, call `perp_lat`, and convert the compact-open output back at 438. Both equalities pass through. |

## Consumers

- **[Lean, read]** `HermitianCurvatureProofs/GaussSumModulusOfLattice.lean:425–470`, `A6x6.gaussModulus_of`. Line 427 unpacks `hP,hPP,hvol`. Lines 431 and 434 use `hP` for the coordinate lattice and its inverse-matrix image. Line 436 passes `hPP` into `normSq_sum`. Lines 468–470 use `hvol` in the weighted square. At 506–507, `gauss_sum_modulus_of_lattice` instantiates the input with `orthogonal_lattice_properties`. [Existing finite modulus proof](quadratic-gauss-sums-source-map.md)
- **[Lean, read]** `HeisenbergConjugationMeasurePreserving.lean:1249` exposes the wrapper as `orthogonal_complement_lattice`.
- **[Lean]** `HermitianCurvatureProofs/GaussIndexIndependentOfChoice.lean:958–961,965`. The two calls at 959 and 961 select `.2.1` for the biduals of the two support lattices. Line 965 names the `GaussIndep` assembly. Only the calls and wrapper are located here.

**Named inputs [Lean].** The underlying Mathlib quotient representative, finite quotient, index and quotient transport API, finite abelian structure theorem, and generic basis construction are used at their interfaces. The determinant elimination remains an inherited supply. **[Expository]** The hand proof and examples explain the local contract using two-slot character sums for bottom surjectivity. Exact arithmetic checks cover the examples. **[Open]** Fresh Lean kernel replay, declaration-level reachability from `Main` and independent audit remain separate checks.
