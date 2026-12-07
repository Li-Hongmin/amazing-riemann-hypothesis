# Peter–Weyl source map

[English chapter](../chapters/09-peter-weyl.md) · [Book source register](SOURCES.md#ch09-peter-weyl-sources) · [Contributions](../CONTRIBUTIONS.md#ch09-peter-weyl-contributions)

## Classical sources

- **PW1927 [Paper].** F. Peter and H. Weyl, “Die Vollständigkeit der primitiven Darstellungen einer geschlossenen kontinuierlichen Gruppe,” *Mathematische Annalen* **97** (1927), 737–755. The publisher and Crossref identify the article, authors, year and page span. The historical citation here uses bibliographic verification. [Publisher record](https://doi.org/10.1007/BF01447892)
- **Knapp2002 [Paper].** Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Birkhäuser, 2002. Printed pp. 239–240 for compact Haar and finite-dimensional splitting, Corollary 4.10 pp. 241–242 for Schur orthogonality, Lemmas 4.17–4.19 pp. 243–245 for the translation and convolution inputs, Theorem 4.20 pp. 245–247 for the compact-operator proof, and Corollary 4.21 pp. 247–248 for the basis. Full relevant passages read 2026-12-07. PDF SHA-256 <code>bd7e983a2389349ba5b5e95fdd8b46789b8bc26f9602b3efa20e9c0f80762332</code>. [Author PDF](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf)

## Claim-by-claim map

| Chapter claim | Provenance and scope |
| --- | --- |
| Haar normalization, full support, density of continuous functions and continuity of regular translations | [Expository] Haar existence, uniqueness and regularity are named inputs. The comparison is Knapp2002 pp. 239–240 and Lemma 4.17. The product-neighborhood and regularity arguments cover the compact Hausdorff case. |
| Lemma 1 and dimensions of the coefficient spaces | [Expository] The chapter derives the orthogonality from averaging a rank-one intertwiner and its trace. Classical statement and proof at Knapp2002 Corollary 4.10. |
| Lemma 2, symmetric approximate identity and compact self-adjoint convolution | [Expository] Uses normality, Haar, scalar Stone–Weierstrass and norm integration. The finite-rank kernel approximation uses scalar functions of the two factors. The [Haar approximate-identity companion](../chapters/15-haar-approximate-identities.md) supplies the general background. Knapp2002 Lemmas 4.17–4.19 and Theorem 4.20 use nearby ingredients. |
| Lemma 3, finite-dimensional separation | [Expository] Uses the compact self-adjoint spectral theorem as a named input. The nonzero eigenspaces of all the operators with shrinking supports have dense span. The faithful regular action gives separation. Knapp2002 Theorem 4.20 uses a compact operator and a different contradiction. |
| Theorem 4, Peter–Weyl in both norms | [Expository] Point separation precedes Stone–Weierstrass. Orthogonality and continuous-function density give the Hilbert sum. Knapp2002 Theorem 4.20 and Corollary 4.21 give the classical Hilbert theorem. |
| Fourier matrix, inversion, Parseval, separability and dual labels | [Expository] Finite block calculation from Lemma 1 and Hilbert orthogonality. Countability of the dual is asserted under second countability. |
| Corollary 5, compact-finite vectors and isotypic projection | [Expository] Averages against finite coefficient sums have finite orbit spans. Shrinking support and uniform approximation give Hilbert density. Lemma 1 supplies the matrix-unit and character integration. |
| Restricted smoothness and ambient smooth compact-finite density | [Expository] Automatic smoothness of continuous finite-dimensional Lie group homomorphisms (Knapp2002 §I.10, recalled on p. 248) and differentiation of translated compactly supported scalar bumps. Ambient smoothness failure example is a direct norm calculation. |
| Circle frequencies, finite example and sawtooth | [Expository] Character example in Knapp2002 pp. 241 and 247. Lifting, the explicit Fourier integral and Parseval evaluations are worked in the chapter. |
| Standard SU(2) second moments and projections | [Expository] Direct round-measure and phase integration, with both Hermitian and bilinear Gram matrices. Only the defining representation enters. |
| Noncompact and continuous-norm controls | [Expository] The translation eigenvector obstruction, sawtooth continuity obstruction and trivial-action dense-subspace example are direct proofs in this chapter. |
| P14 use | [Expository] Classical compact representation background. See the separate P14 arithmetic and local Langlands entries in the [proof map](../notes/proof-map.md). |

## A2 local declaration map

A2 is Levent Alpöge with Claude's archive, joined SHA-256 <code>9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc</code>. The toolchain is Lean <code>v4.33.1</code> and <code>lake-manifest.json:6–13</code> pins Mathlib at <code>0df444a360eaa60ab8c11dca51a86af692955474</code>. Paths below expand from <code>lean/src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/</code>. Here D denotes <code>DiscreteSeriesExistence/</code> and H denotes <code>FormalDegree/HaarVolumes/</code>. [Archive provenance](SOURCES.md#a2)

| Pinned body | Reading and direct use |
| --- | --- |
| <code>lean/src/Formalism/RealPlaceAnalysis/InstMeasurableSpaceUJ.lean:14–24</code> and <code>RigidityTheorems/MultOne.lean:12–14</code> | Ambient Haar and second-countability instances and the definition of the closure of the image of the generated module. |
| <code>DefsRep.lean:11–48</code> | Definitions of the matrix groups, <code>IsURepOn</code>, <code>actM</code> and <code>IsDerivedOn</code>. The continuity field is strong orbit continuity. |
| <code>D/SquareIntegrableInnerProduct.lean:12–23,77–80</code> | Definitions of ambient <code>L2</code>, <code>rregG</code>, <code>rreg</code>, <code>toL2</code>. Local R3 for <code>rreg_umat_ae</code>, which uses the measure-preserving composition formula. |
| <code>D/RregRep.lean:11–24,51–150</code> | Local R3 for the comparison, multiplication, continuity and <code>rreg_isURepOn</code> wrapper. Restriction of the continuous <code>DomMulAct</code> action gives continuity and the signature-matrix realization transports it. Existing measure-preserving right translations and the Mathlib action are inputs. |
| <code>D/Smooth.lean:14–57</code> | Local R3 for the construction and interface of <code>smD</code>, <code>smE</code> and <code>isDerivedOn_smE</code>. The ambient smooth-vector submodule and derivative construction enter as named inputs. |
| <code>H/UnGrpHaarProbExists.lean:14–23</code> and <code>H/KdMeasImageProd.lean:60–61</code> | Local R3 for the compact probability supplier. The measure is normalized on the whole compact group by <code>Measure.haarMeasure_self</code>. The actual two calls in the measure comparison use ranks <code>pOf ε</code> and <code>qOf ε</code>. The reading here claims only the consumer calls. |
| <code>D/PropsKfin.lean:17–48</code> | Local R3 for <code>kfin_mapsTo_orth</code> and <code>kfin_starProj_comm</code>. The proof uses surjectivity of the restriction to the finite-dimensional space. This projection comes from a given stable subspace. |
| <code>D/PropsKfin.lean:52–126</code> | Local R3 for diagonal membership, torus weight orthogonality via one relative phase of $-1$, and finiteness via linear independence. |
| <code>D/BridgeExpK.lean:16–83</code> | Local R3 for power invariance, the finite-dimensional norm bound and <code>kStable_of_isKStableSub</code>. The compact exponential supply and the orbit-series identity are named inputs. Direct consumer at <code>D/PropsKfin.lean:219</code>. |
| <code>D/Bridge.lean:121–262</code> | Group stability to derived stability via a derivative at the identity and closedness of the finite-dimensional space. The actual call to <code>isKStableSub_of_kStable</code> is <code>D/PropsKfin.lean:238</code>. The earlier fixed-layer companion supplies this comparison. |
| <code>D/BridgeWt.lean:11–172</code> | Local R3 for the diagonal exponential and <code>isWtOn_iff</code>, including the shifted derivative and integrating factor. The latter equivalence is used at <code>D/PropsKfin.lean:281</code>. |
| <code>D/PropsKfin.lean:136–286,296–309</code> | Local R3 for <code>kfin_key</code> and <code>data_kfin_le</code>. Projection, finite layers, derived stability and the highest-weight witness feed the cutoff. The earlier [fixed-layer section](../chapters/09-heights-slopes-and-near-orthogonality.md#9430-recovering-the-k-finite-vectors-of-the-generated-closure) supplies the layer, highest-weight and Casimir/gap inputs. |
| <code>D/PropsLowK.lean:20–62</code> | Local R3 for <code>data_lowK_eq</code>. Line 27 invokes <code>data_kfin_le</code>, and lines 28–37 pass to the derived module and apply the lowest-weight cutoff to the extracted witness. |
| <code>D/DatumEmbeddingMemHlam.lean:277–291</code> | Local R3 for <code>sigLam_kfin</code>. Lines 279–287 transport the finite stable space into ambient <code>L2</code>. Lines 288–291 apply <code>data_kfin_le</code> and pull back the inclusion. |

R3 here means author-level local body reading [Lean, read]. A named dependency keeps its own registered reading level. The compact Haar calls, projection commutation, and group-to-derived bridges have specific formal bodies. The chapter's general Peter–Weyl theorem is [Expository]. This run records byte identity and source-level call edges. Kernel replay and compiled dependency closure from Main are separate [Open] items for this run.

## The specialized U(2) completeness body

Paths in this table start at <code>lean/src/</code>. W denotes <code>GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/</code>. G denotes <code>Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/EqZeroOfForallIntegralCoeff.lean</code>. These local reads describe the actual proof consumed by the wrapper and its immediate callers.

| Pinned body | Reading and direct use |
| --- | --- |
| <code>G:647–719,723–811</code> | Local R3. Differentiating the polynomial test identities propagates annihilation under rank-one linear factors, using the determinant to absorb the cross term. Unit vectors and two unitary factors realize a rank-one linear test as a multiple of a translated matrix corner. The adjugate expresses conjugate coordinates using the inverse determinant. |
| <code>G:814–876</code> | Local R3 for <code>functional_zero</code>. Induction on the generated algebra extends annihilation to the coordinate star algebra. Matrix extensionality gives separation and the pinned Mathlib Stone–Weierstrass call is at line 867. |
| <code>G:879–903,905–1180</code> | Local R3 for <code>main</code> and the Haar wrapper. The continuous functional is an inner product after the continuous-map embedding into ambient $L^2(U(2))$. Taking the test function to be the conjugate of the original function yields a squared norm. The proof uses injectivity of <code>ContinuousMap.toLp</code> for open-positive measure. |
| <code>W/InstMeasurableSpaceU2.lean:8–48</code> | Local R3 for probability Haar normalization, right invariance, inversion invariance and the three integral identities. The actual callers use the left and right integral changes. |
| <code>W/PeterWeyl.lean:429–432</code> | Local R3 for the direct delegation to G. The file also has its own monomial algebra and point-separation lemmas at lines 357–427. The wrapper calls G instead of those lemmas. |
| <code>W/KTypeExist.lean:15–62</code> | Local R3 for the coefficient formula and the vanishing implication. The call at line 34 is supplied by translating the original averaged tests and canceling determinant factors. Evaluation at the identity gives zero norm of the initial vector. |
| <code>Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IntegralCompression/ContinuousEntryCharacters/CoefInj.lean:12–29,163,178</code> | Local R3 for the helper <code>pw2</code>, which uses the same vanishing test after changes of variables and conjugation. Lines 163 and 178 are the two source-level calls inside <code>coefInj</code>. |

The pinned Mathlib Stone–Weierstrass body at <code>Mathlib/Topology/ContinuousMap/StoneWeierstrass.lean:401–433</code> passes to the real subalgebra and then reconstructs real and imaginary parts. [Pinned Mathlib source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/ContinuousMap/StoneWeierstrass.lean#L401)

The scope of this <code>[Lean, read]</code> claim is the fixed-rank vanishing test and indicated calls. The general compact Hausdorff theorem, its convolution supply and the Hilbert block normalization in this chapter remain [Expository].
