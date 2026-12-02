# Chapter 13. Green's theorem and the literature layer

> **Status tags used in this chapter:** `[Lean, read]` for declarations and `sorry`-free proof
> bodies read line by line in `LabelDatum.lean`, `src/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/GreenRegularCharacters.lean`,
> `SumRangeEqRoots.lean`, `DiscreteSpectrumResidualClassification.lean`,
> `StandardTheoremStatements/GlobalArtinReciprocity.lean`,
> `EveryCharacterOfLiteratureOfVWin.lean` (`OpenLiteratureStatements` and top assembly), and
> `src/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/TemperedProductOfSquareIntegrable.lean` (`OpenImageCondition`) (`R3`), and, in Section 13.4.4, the producer of
> `GreenRegularCharacters` (`ExistsCuspidalCharacterOfRegularCharacterGLn.lean`,
> `IsCharacterCuspidalRootSumRegular.lean`, `GreenCuspidalCharsByRegularCharsProof.lean` and the
> definitions they unfold, `R3`), in Sections 13.4.5–13.4.11, the conditional production proofs
> for inputs `(I1)`, `(I2)`, `(I4)`–`(I8)` (including the virtual-character integral expansion), and `(I9)` at their stated interfaces (`R3`), in Section 13.4.12, the coordinate-free naming laws `nameLaws` (`NameLaws.lean`, `Pin*.lean`, `PairCheckThreeTwo.lean`, `NameCentral.lean`), the representation-level parametrization `PM.greenCuspidal` (`GreenCuspidal.lean`, `LabelMapNonempty.lean`, `ExistsCuspidalWithLabel.lean`, `CuspidalLabelUnique.lean`, `CuspidalLabelPolynomialUniqueAllPrimes.lean`), and their downstream consumer bridges (`CentralUnit.lean`, `ParUniq.lean`, `ProdFactorsOfMonic.lean`, `CuspParamOfGreenParametrisa…`, `AdmissibleLabelWeights…`, `R3` at their stated interfaces), and, in Section 13.4.13, the elliptic determination of cuspidal characters `GlobalTheory.CuspGL.cuspElliptic_statement` (`IrrCharEqOneOfSubsingleton.lean`, `CuspEllipticValues.lean`) together with its direct unipotent-block, integer-Gram, elliptic-Fourier, and Parseval/Vandermonde production chain (`ExistsStandardUnipotentRadicalBijOnNilradical.lean`, `CharacterCosetSumEqZeroOfSubgroupSum.lean`, `CharpolyBlockAndInvariantUnderStabilizerNilradic.lean`, `IsPrimitiveExtendZeroOfSumUnipotentRadical.lean`, `RegularIffNatDegreeAndExistsEllipticGL.lean`, `ExistsIntCoeffPrimitiveGLCharacter.lean`, `EqOfIsPrimitiveOfEqOnEllipticFiniteGL.lean`, `OrthogonalIntVectorsNotAgreeOnRegular.lean`, `ParsevalBoundIntegerVectorSmallFourierSupport.lean`, `CardNonregularResiduesModPowSubOneLe.lean`, `SeparationNumericalIneqCuspidalGL.lean`, `NoNormEightOfFourierVanishingOrderFifteen.lean`, `NoNormTwelveOrderSixtythree.lean`, `R3` at their stated interfaces), and, in Section 13.4.14, the converse regular-label existence `GlobalTheory.CuspFormula.exists_regular` (`ExistsLabel.lean`) together with its esymm-virtuality, primary-class esymm, period-divisibility, and regular-exponent production chain (`EsymmMemVirtualCharactersOfPowerSumEigenvalues.lean`, `NatDegreeMulEsymmRootsPow.lean`, `DvdOfPeriodOfDvdSumPowersetCard.lean`, `CardDvdSumOfInvariantOfCardStabilizerDvd.lean`, `ExistsRegularExponentOfSumSqEq.lean`) and its three call sites (`LabelMapNonempty.lean`, `CuspidalParametrization.lean`, `PCuspChar.lean`), `R3` at their stated interfaces, and, in Section 13.4.15, the central-idempotent orthogonality interface `zIdemOrthogonal_holds` / `GlobalTheory.T.central_idempotent_properties` (`IsoIffIntertwiningHolds.lean`, `SupportExistsAll.lean`, `FiniteDimensionalHcSpace.lean`, `CentralIdempotentProperties.lean`) together with its categorical-simplicity, central-character, Schur character-orthonormality, and Maschke semisimple-faithfulness production chain (`CentralIdempotentAction.lean`, `IRRCentralIdempotent.lean`, `IRRCentralIdemOrthogonal.lean`, `SimpleIffIrreducible.lean`, `SeparableIrreducible.lean`, `Basics.lean`, plus pinned Mathlib `Character.lean`, `Invariants.lean`, `Irreducible.lean`, `Maschke.lean`, `SimpleModule/Basic.lean`, `Triangularizable.lean`) and its return wiring through `iso_of_label` and `cuspParam_all` (`LabelMapNonempty.lean`) to `PM.greenCuspidal` (`GreenCuspidal.lean`) and `greenLab` / `greenO` (`PendTie.lean`, `IrreducibleCharpolyInv.lean`), `R3` at their stated interfaces; `[Lean]` for the existence
> and proved status of individual `UpperTheory.LiteratureTheorems.*` and `GlobalTheory.Published.*`
> declarations (`R1` / `R2`); `[Paper]` for citations to Alpöge's `remark.pdf` and Masullo's draft;
> `[Community]` for public statement-fidelity reviews (notably LUMI's four-batch review of 105
> statements); `[Expository]` for classical Green character theory on $\mathrm{GL}_d(\mathbb F_q)$,
> worked $\mathrm{GL}_2(\mathbb F_q)$ / $\mathrm{GL}_2(\mathbb F_3)$ calculations, and audit
> methodology; `[Open]` for unreviewed named literature `Prop` definitions and unread proof cones.

In Chapter 12 (`src/Development/AutomorphicArithmetic/CharacterBoxes/MainConclusion.lean:7–11`) [Lean, read], we saw that once `Row0b recT` (`P14`) and
`RecTExists` (`P15`) are supplied, the final bridge to `UpperTheory.EveryCharacter` passes through
two remaining nodes of our proof map (`notes/proof-map.md`):

1. **Node P16 (`GlobalTheory.GLq.Green`, `src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabelDatum.lean:108`, proved from `GreenRegularCharacters` in `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumRangeEqRoots.lean:225`):**
   J. A. Green's 1955 classification `[Green1955]` of the complex cuspidal irreducible characters of
   the finite general linear group $\mathrm{GL}_d(\mathbb F_g)$ ($g$ prime): they are parametrized
   bijectively by degree-$d$ monic irreducible polynomials $P \in \mathbb F_g[X]$ ($P(0) \neq 0$),
   have exact degree $\prod_{i=1}^{d-1}(g^i - 1)$, and take the Galois-orbit trace value
   $(-1)^{d-1}\sum_{i=0}^{d-1}\theta_x(z^{g^i})$ on elliptic elements of irreducible characteristic
   polynomial!
2. **Node P18 (`OpenLiteratureStatements` and `OpenImageCondition`, `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:215–813`, `src/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/TemperedProductOfSquareIntegrable.lean:207–343`):**
   The **literature layer** of the archive: **257 `theorem` declarations** in the namespace
   `UpperTheory.LiteratureTheorems.*` (176 named `*_of_literature` and 60 named `*_of_open`) that
   prove ~182 distinct named propositions (chiefly in `GlobalTheory.Published.*`, spanning Poitou–Tate
   duality, global Artin reciprocity, Bernstein–Zelevinsky finiteness, Siegel–Weil, Hironaka
   resolution, Kawamata–Viehweg, arithmetic Hilbert–Samuel, Bhatt–Scholze prismatic crystals, and
   `GreenRegularCharacters` itself!) **inside the archive without axioms**, and bundle them for
   Part II (`P17` and `P12`).

Pairing **P16** and **P18** in the closing chapter of Part III is deliberate. First, we work out
Green's cuspidal character theory by hand on $\mathrm{GL}_2(\mathbb F_q)$ and $\mathrm{GL}_2(\mathbb F_3)$
(order $48$) and read the complete 306-line formal proof of `green_of_regular` (`SumRangeEqRoots.lean`)
line by line (`R3` / `[Lean, read]`). Because `green_of_regular` sits directly atop
`GlobalTheory.Published.GreenRegularCharacters` — which formalizes Green's theorem **restricted to
prime fields $\mathbb F_g = \mathbb Z/g\mathbb Z$** (`Fact g.Prime`) rather than arbitrary prime
powers $q = p^f$ — it serves as a crystal-clear worked specimen of the entire literature layer! From
there we prove why misnamed, narrowed, or even `True`-valued internal `Prop`s (`UnusedSlot72`) **cannot
compromise the logical soundness of `src/Main.lean`**, lay out a rigorous four-step **statement-fidelity
audit methodology**, and synthesize the current community review verdicts across 105 audited
statements (`[Community]`).

---

The textbook chain at the original base level runs from the scalar sum in [§13.4.9.6](#13496-from-whittaker-dimension-to-the-twisted-base-level-sum) to the coefficient-field realization in [§13.4.9.7](#13497-realizing-a-character-over-its-coefficient-field-from-one-line) and the same family's conversion in [§13.4.9.8](#13498-from-a-surjective-action-to-the-same-goodfamily) [Lean, read at the cited declarations].

## 13.1 Motivation

### 13.1.1 Where finite $\mathrm{GL}_d(\mathbb F_g)$ characters enter an analytic number theory proof

Why does a proof of the Riemann Hypothesis need the character table of the finite group
$\mathrm{GL}_d(\mathbb F_g)$ `[Green1955]` [Expository]? We have already met **both** places where
node **P16** bears weight:

1. **Shaping depth-zero level projectors along the theta-lift chain (Chapter 7, `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopShape.lean:33,54`):**
   On a totally definite unitary group $U(X_j)$ split at an auxiliary prime $g$ (`D.host.g 0`, `D.host.g 1`,
   where $U(r_j)(\mathbb Q_g) \cong \mathrm{GL}_{r_j}(\mathbb Q_g)$ and reduction modulo $g$ maps
   $\mathrm{GL}_{r_j}(\mathbb Z_g) \twoheadrightarrow \mathrm{GL}_{r_j}(\mathbb F_g)$!), cutting out
   irreducible depth-zero local types with controlled dimension and central idempotents (`zOf χ`,
   `eSerC L n f`, `ESerTie D` in `src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabelDatum.lean:27,102,114` [Lean, read]) requires knowing:
   - that cuspidal irreducible characters $\tau_P$ of $\mathrm{GL}_d(\mathbb F_g)$ exist for every
     monic irreducible polynomial $P \in \mathbb F_g[X]$ of degree $d \ge 1$ with $P(0) \neq 0$,
   - that distinct polynomials $P \neq P'$ give **orthogonal** cuspidal characters $\tau_P \neq \tau_{P'}$,
   - that *every* cuspidal character arises this way, so Harish-Chandra parabolic induction (`hcL`, `:55`)
     partitions the entire irreducible dual of $\mathrm{GL}_n(\mathbb F_g)$ by polynomial labels (`HasLabel`, `:98`), and
   - that the dimension $\tau_P(1) = \prod_{i=1}^{d-1}(g^i - 1)$ is known explicitly (`closed_linkIRR_of_join_count hGreen`,
     `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopShape.lean:54` [Lean, read])!
2. **Pinning down depth-zero supercuspidal inertia in partial local Langlands (Chapter 12, `src/Development/AutomorphicArithmetic/Foundations/LocalLanglands/IsRecTOfIsRec.lean:35–53`):**
   In `TypeLaw` (Definition 12.1(2)) and `src/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/RecTExists.lean:58–66` [Lean, read], inflating a cuspidal
   representation $\tau_\theta$ of $\mathrm{GL}_n(\mathbb F_g)$ to $\mathrm{GL}_n(\mathbb Q_g)$
   produces a depth-zero supercuspidal representation `[BushnellKutzko1993]` whose Weil–Deligne
   parameter on inertia has characteristic polynomial $\prod_{j=0}^{n-1}(X - \theta(z^{g^j}))$ —
   matching Green's elliptic character formula $(-1)^{n-1}\sum_{j=0}^{n-1}\theta(z^{g^j})$!

### 13.1.2 Why an axiom-free archive still has a "literature layer" — and what an audit actually checks

In a human paper, an author writes *"By Green `[Green1955]`, Theorem 12…"* or *"By Poitou–Tate duality…"*
and moves on. In Lean 4, if you want `src/Main.lean` to depend **only** on Lean's three foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`) — as Alpöge announced (`remark.pdf` p. 1: *"formalized the
arguments without assumptions"* [Paper; remark p. 1]) and half a dozen independent kernel checkers have
verified (Chapter 1; `CONTRIBUTIONS.md` [Community]) — **you cannot write `axiom PoitouTateDuality`**!
Every single classical theorem used anywhere in the argument must be **stated as a Lean `Prop` and
proved from Mathlib**!

To manage a 175,187-file codebase, the archive organizes those classical theorems through an explicit
internal interface (`EveryCharacterOfLiteratureOfVWin.lean` and `src/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/TemperedProductOfSquareIntegrable.lean`):

- Lower-level folders (`PublishedTheorems/`, `StandardTheoremStatements/`, etc.) define named
  propositions such as `GlobalTheory.Published.GreenRegularCharacters : Prop`,
  `GlobalTheory.Published.GlobalArtinReciprocity : Prop`, or `GlobalTheory.Published.ArithHilbertSamuel : Prop`;
- Proof folders (`DivisorProofs/`, `AutomorphicKernels/`, `TemperedRepresentationTheory/`, etc.)
  **prove** each such `Prop` from Mathlib (plus, in 23 cases, from `Row0b` or `RecTExists`);
- `EveryCharacterOfLiteratureOfVWin.lean` collects those proved `Prop` terms into record bundles
  (`UnitaryGroupThirdPlaceHypotheses`, `ThetaLocalInputs`, `PublishedHodgeBundleTheorems`, …) and feeds
  them into Part II!

Here is the crucial distinction that every reader of this book must grasp [Expository]:

- **Machine kernel checking (`con-leche --compare`, `nanoda`, `lean4lean`, `leanchecker`) ALREADY guarantees
  that no unproved assumption leaks into `src/Main.lean`**, *regardless* of what the intermediate `Prop`s in
  `GlobalTheory.Published.*` are named or how weak they are!
- **Human statement-fidelity auditing** asks a *different*, equally vital mathematical question:
  *Does the Lean `Prop` named `GlobalTheory.Published.Foo` actually state the textbook theorem "Foo",
  a narrower special case (e.g. prime fields $\mathbb F_g$ or CM fields), a weaker statement, or even
  a `True` placeholder (`UnusedSlot72`) left over from refactoring?* Without answering that question,
  mathematicians cannot tell which classical theorems have genuinely been formalized for the first time
  in history (reusable for Mathlib!) and where the archive took legitimate shortcuts tailored to its
  specific pipeline!

---

## 13.2 Worked examples

### 13.2.1 Complete hand calculation of Green's cuspidal characters on $\mathrm{GL}_2(\mathbb F_q)$ and $\mathrm{GL}_2(\mathbb F_3)$

Let $q$ be any prime power (in the Lean archive's `Green`, $q = g$ is prime), and put
$G := \mathrm{GL}_2(\mathbb F_q)$, of order $\lvert G \rvert = (q^2 - 1)(q^2 - q) = q(q - 1)^2(q + 1)$
`[Green1955]` [Expository]. Let us construct all cuspidal characters of $G$ and verify parabolic
restriction (`res`), cuspidality (`IsCusp`), and Schur orthonormality (`ip`) completely by hand!

1. **The four conjugacy-class types of $\mathrm{GL}_2(\mathbb F_q)$:** Every matrix $x \in \mathrm{GL}_2(\mathbb F_q)$
   is classified up to $\mathrm{GL}_2(\mathbb F_q)$-conjugacy by its rational canonical / Jordan form over $\mathbb F_q$:
   - **Central scalars** $c_a := \begin{pmatrix} a & 0 \\ 0 & a \end{pmatrix}$ ($a \in \mathbb F_q^\times$):
     **$q - 1$ classes**, each of size $1$ (centralizer $G$);
   - **Regular unipotent shears** $u_a := \begin{pmatrix} a & 1 \\ 0 & a \end{pmatrix}$ ($a \in \mathbb F_q^\times$):
     **$q - 1$ classes**, centralizer $\bigl\{\begin{pmatrix} c & b \\ 0 & c \end{pmatrix} : c \in \mathbb F_q^\times,\ b \in \mathbb F_q\bigr\}$
     of order $q(q - 1)$, so each class has size $\frac{q(q-1)^2(q+1)}{q(q-1)} = q^2 - 1$;
   - **Split regular semisimple** $s_{a, b} := \begin{pmatrix} a & 0 \\ 0 & b \end{pmatrix}$ ($\{a, b\} \subset \mathbb F_q^\times$, $a \neq b$):
     **$\frac{(q-1)(q-2)}{2}$ classes**, centralizer the split torus $T(\mathbb F_q) \cong (\mathbb F_q^\times)^2$
     of order $(q - 1)^2$, so each class has size $\frac{q(q-1)^2(q+1)}{(q-1)^2} = q(q + 1)$;
   - **Elliptic (irreducible-charpoly) semisimple** $y_{\{z, z^q\}}$, acting as $\mathbb F_q$-linear
     multiplication by $z \in \mathbb F_{q^2}^\times \setminus \mathbb F_q^\times$ on $\mathbb F_{q^2} \cong \mathbb F_q^2$,
     with irreducible characteristic polynomial $P_z(X) = (X - z)(X - z^q) \in \mathbb F_q[X]$:
     **$\frac{q^2 - q}{2}$ classes** (one for each Frobenius pair $\{z, z^q\}$), centralizer the nonsplit
     torus $\mathbb F_{q^2}^\times$ of order $q^2 - 1$, so each class has size $\frac{q(q-1)^2(q+1)}{q^2 - 1} = q(q - 1)$!

   Check the total element count and total class count:
   $$(q - 1)\cdot 1 + (q - 1)(q^2 - 1) + \frac{(q - 1)(q - 2)}{2}\,q(q + 1) + \frac{q(q - 1)}{2}\,q(q - 1)
   = q(q - 1)^2(q + 1) = \lvert G \rvert,$$
   and the total number of conjugacy classes (hence of irreducible complex characters!) is
   $(q - 1) + (q - 1) + \frac{(q-1)(q-2)}{2} + \frac{q(q-1)}{2} = q^2 - 1$!

2. **What Harish-Chandra induction (`hc 1 1 α β 2`, `src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabelDatum.lean:45`) produces — and what it misses:**
   Let $B = \bigl\{\begin{pmatrix} h_1 & v \\ 0 & h_2 \end{pmatrix}\bigr\} = M U \subset G$ be the
   upper-triangular Borel subgroup (`InPar 1`, `src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabelDatum.lean:36`), of order $q(q - 1)^2$ and index
   $[G : B] = q + 1$. Inflating $\alpha \otimes \beta : (\mathbb F_q^\times)^2 \to \mathbb C^\times$
   from $M$ across $U$ and inducing to $G$ (`hc 1 1 α β 2`) gives a representation of degree $q + 1$
   that **vanishes identically on every elliptic class $y_{\{z, z^q\}}$** (because an elliptic matrix has
   no $\mathbb F_q$-eigenvector, hence cannot be conjugated into $B$!).
   - For $\alpha = \beta$ ($q - 1$ choices), $\operatorname{Ind}_B^G(\alpha \otimes \alpha) = (\alpha \circ \det) \oplus (\mathrm{St}_2 \otimes (\alpha \circ \det))$
     splits into **$q - 1$ characters of degree $1$** and **$q - 1$ Steinberg characters of degree $q$**;
   - For $\{\alpha, \beta\}$ distinct ($\frac{(q-1)(q-2)}{2}$ unordered pairs), $\operatorname{Ind}_B^G(\alpha \otimes \beta)$
     is irreducible of **degree $q + 1$**.
   Count how many irreducibles parabolic induction has found:
   $(q - 1) + (q - 1) + \frac{(q-1)(q-2)}{2} = \frac{(q-1)(q+2)}{2}$. Subtracting from $q^2 - 1$ leaves
   $$(q^2 - 1) - \frac{(q - 1)(q + 2)}{2} = \frac{q(q - 1)}{2} \quad \text{missing irreducible characters — the cuspidal characters!}$$

3. **Green's formula for $\tau_\theta$, Jacquet vanishing (`IsCusp`), and Schur unit norm:**
   Let $\theta : \mathbb F_{q^2}^\times \to \mathbb C^\times$ be any **regular** character (`IsRegularChar`,
   `src/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/GreenRegularCharacters.lean:10`: $\theta^q \neq \theta$, i.e. $\theta$ does not factor through
   $\operatorname{Nm}_{\mathbb F_{q^2}/\mathbb F_q} : \mathbb F_{q^2}^\times \twoheadrightarrow \mathbb F_q^\times$;
   there are $(q^2 - 1) - (q - 1) = q(q - 1)$ such characters, forming $\frac{q(q-1)}{2}$ Frobenius pairs
   $\{\theta, \theta^q\}$!). Green's class function $\tau_\theta : \mathrm{GL}_2(\mathbb F_q) \to \mathbb C$ is:
   $$\tau_\theta(c_a) = (q - 1)\,\theta(a), \qquad
   \tau_\theta(u_a) = -\theta(a), \qquad
   \tau_\theta(s_{a, b}) = 0, \qquad
   \tau_\theta\bigl(y_{\{z, z^q\}}\bigr) = -\bigl(\theta(z) + \theta(z^q)\bigr)$$
   (notice that on $c_1 = I_2$ this matches `τ θ 1 = ∏_{i ∈ [1,2)} (q^i - 1) = q - 1`, and on elliptic
   $y_{\{z, z^q\}}$ it matches `(-1)^(2-1) * ∑_{i<2} θ(z^(q^i)) = -(θ(z) + θ(z^q))` in
   `src/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/GreenRegularCharacters.lean:16–18`!). Check **both** cuspidality and unit norm by hand:
   - **Jacquet restriction (`res 1 1 τ_θ`, `src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabelDatum.lean:47–49, 64–65`) vanishes identically:**
     For any $h_1, h_2 \in \mathbb F_q^\times$, `res 1 1 τ_θ h₁ h₂` averages $\tau_\theta\begin{pmatrix} h_1 & b \\ 0 & h_2 \end{pmatrix}$
     over the $q$ unipotent entries $b \in \mathbb F_q$:
     - if $h_1 \neq h_2$, every $\begin{pmatrix} h_1 & b \\ 0 & h_2 \end{pmatrix}$ has distinct eigenvalues
       $h_1, h_2 \in \mathbb F_q^\times$, hence is conjugate to $s_{h_1, h_2}$, where $\tau_\theta = 0$!
     - if $h_1 = h_2 = a$, then $b = 0$ gives $c_a$ (contributing $(q - 1)\theta(a)$) while the $q - 1$
       nonzero values $b \in \mathbb F_q^\times$ are all conjugate via $\operatorname{diag}(1, b)$ to $u_a$
       (each contributing $-\theta(a)$), so
       $$\mathrm{res}_{1, 1}(\tau_\theta)(a, a) = \frac{1}{q}\Bigl((q - 1)\theta(a) + (q - 1)\bigl(-\theta(a)\bigr)\Bigr) = 0!$$
   - **Schur inner product (`ip τ_θ τ_θ`, `src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabelDatum.lean:22–23`) equals $1$:**
     Since $\theta^{q-1} \neq 1$ on $\mathbb F_{q^2}^\times$, character orthogonality on $\mathbb F_{q^2}^\times$
     gives $\sum_{z \in \mathbb F_{q^2}^\times} \theta(z^{q-1}) = 0$, whence
     $$\sum_{z \in \mathbb F_{q^2}^\times \setminus \mathbb F_q^\times} \bigl\lvert \theta(z) + \theta(z^q) \bigr\rvert^2
     = \sum_{z \in \mathbb F_{q^2}^\times} \bigl(2 + \theta(z^{q-1}) + \overline{\theta(z^{q-1})}\bigr) - \sum_{a \in \mathbb F_q^\times} 4
     = 2(q^2 - 1) - 4(q - 1) = 2(q - 1)^2.$$
     Dividing by $2$ (for unordered pairs $\{z, z^q\}$) and multiplying by class sizes gives
     $$\sum_{x \in G} \lvert \tau_\theta(x) \rvert^2
     = (q - 1)\cdot (q - 1)^2 + (q - 1)(q^2 - 1)\cdot 1 + 0 + q(q - 1)\cdot (q - 1)^2
     = (q - 1)\bigl[(q - 1)^2 + (q^2 - 1) + q(q - 1)^2\bigr] = q(q - 1)^2(q + 1) = \lvert G \rvert,$$
     so $\langle \tau_\theta, \tau_\theta \rangle_G = 1$! (And because $\tau_\theta$ is realized on a
     virtual character of degree $q - 1 > 0$ — e.g. via the Weil representation or Brauer's theorem —
     $\langle \tau_\theta, \tau_\theta \rangle_G = 1$ with $\tau_\theta(1) > 0$ proves irreducibility!)

4. **Concrete specialization at $g = q = 3$ ($\lvert \mathrm{GL}_2(\mathbb F_3) \rvert = 48$):**
   Over $\mathbb F_3$, $\mathbb F_9^\times$ is cyclic of order $3^2 - 1 = 8$. Choose generator
   $\zeta \in \mathbb F_9^\times$ with minimal polynomial $P_1(X) = X^2 + X + 2 \in \mathbb F_3[X]$
   ($\zeta^2 = 2\zeta + 1$, $\zeta^4 = -1 \in \mathbb F_3^\times$), and send $\zeta \mapsto \omega_8 := e^{2\pi i/8} = \frac{1+i}{\sqrt{2}}$
   via `L.teich`. Since $\theta_\zeta(-1) = \theta_\zeta(\zeta^4) = \omega_8^4 = -1$,
   $\omega_8 + \omega_8^3 = \frac{1+i}{\sqrt{2}} + \frac{-1+i}{\sqrt{2}} = i\sqrt{2}$, and
   $\omega_8^2 + \omega_8^6 = i + (-i) = 0$, the $\frac{3(3-1)}{2} = 3$ monic irreducible polynomials
   `IsPrimeLab 2 P` in $\mathbb F_3[X]$ ($P_1 = X^2 + X + 2$, $P_2 = X^2 + 2X + 2$, $P_3 = X^2 + 1$)
   give the following exact degree-$2$ cuspidal characters $\tau_P$ across all $8$ conjugacy classes of
   $\mathrm{GL}_2(\mathbb F_3)$:

   | Label $P \in \mathbb F_3[X]$ | Roots in $\mathbb F_9^\times$ | $\theta_x(\zeta)$ | $c_1 = I_2$ ($1$) | $c_2 = -I_2$ ($1$) | $u_1$ ($8$) | $u_2$ ($8$) | $s_{1,2}$ ($12$) | $y_{X^2+1}$ ($6$) | $y_{X^2+X+2}$ ($6$) | $y_{X^2+2X+2}$ ($6$) |
   |---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
   | $P_1 = X^2 + X + 2$ | $\{\zeta, \zeta^3\}$ | $\omega_8$ | $2$ | $-2$ | $-1$ | $+1$ | $0$ | $0$ | $-i\sqrt{2}$ | $+i\sqrt{2}$ |
   | $P_2 = X^2 + 2X + 2$ | $\{\zeta^5, \zeta^7\}$ | $-\omega_8$ | $2$ | $-2$ | $-1$ | $+1$ | $0$ | $0$ | $+i\sqrt{2}$ | $-i\sqrt{2}$ |
   | $P_3 = X^2 + 1$ | $\{\zeta^2, \zeta^6\}$ | $i$ | $2$ | $+2$ | $-1$ | $-1$ | $0$ | $+2$ | $0$ | $0$ |

   Check Schur orthonormality directly from the table:
   $$\langle \tau_{P_1}, \tau_{P_1} \rangle = \frac{1}{48}\bigl(1\cdot 4 + 1\cdot 4 + 8\cdot 1 + 8\cdot 1 + 0 + 0 + 6\cdot 2 + 6\cdot 2\bigr) = \frac{48}{48} = 1,$$
   $$\langle \tau_{P_1}, \tau_{P_2} \rangle = \frac{1}{48}\bigl(4 + 4 + 8 + 8 + 0 + 0 + 6(-i\sqrt{2})(-i\sqrt{2}) + 6(i\sqrt{2})(i\sqrt{2})\bigr) = \frac{24 - 12 - 12}{48} = 0,$$
   $$\langle \tau_{P_1}, \tau_{P_3} \rangle = \frac{1}{48}\bigl(1(2)(2) + 1(-2)(2) + 8(-1)(-1) + 8(+1)(-1) + 0 + 6(0)(2) + 0 + 0\bigr) = 0.$$
   Every row has degree $3 - 1 = 2$, Schur norm $1$, Jacquet restriction $0$, and exact pairwise
   orthogonality!

### 13.2.2 Three concrete specimens from `GlobalTheory.Published.*`: faithful, special-case, and `True`

Before stating the general definitions of node **P18**, inspect three actual declarations in the
archive (`src/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/GreenRegularCharacters.lean:13`,
`src/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/ExistsUniqueHcharOfFiniteOrder.lean:70` alongside its proof wrapper
`src/Development/WeilBound/CoreStatements/StandardPublishedResults/StandardTheoremStatements/GlobalArtinReciprocity.lean:8`, and
`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/DiscreteSpectrumResidualClassification.lean:6–7`) [Lean, read]:

1. **A faithful special case (`GlobalTheory.Published.GreenRegularCharacters`, `src/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/GreenRegularCharacters.lean:13–20`):**
   Quantifies over `∀ (g : ℕ) [Fact g.Prime] (d : ℕ), 0 < d → ∀ K [Field K] [Algebra (ZMod g) K], finrank (ZMod g) K = d → ...`.
   Every mathematical clause (cuspidality, degree $\prod_{i=1}^{d-1}(g^i - 1)$, elliptic trace
   $(-1)^{d-1}\sum_{i=0}^{d-1}\theta(z^{g^i})$, Frobenius orbit equivalence $\theta' = \theta^{g^i}$,
   and exhaustion of `IsCusp`) matches Green `[Green1955]`, specialized to **prime base fields
   $\mathbb F_g = \mathrm{ZMod}\,g$** (because the archive only reduces $\mathbb Z_g$-lattices at split
   degree-$1$ places $E_w \cong \mathbb Q_g$!).
2. **A full classical statement (`GlobalTheory.Published.GlobalArtinReciprocity`, `src/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/ExistsUniqueHcharOfFiniteOrder.lean:70–72`):**
   States `IsGlobalArtin art` (`:25–39`: open quotient map $\mathbb A_E^\times \twoheadrightarrow G_E^{\mathrm{ab}}$
   with kernel $\overline{E^\times (E_\infty^\times)^\circ}$, inertia image $\overline{\mathrm{art}(\mathcal O_v^\times)}$,
   and geometric Frobenius on uniformizers) over **every** number field $E$, proved unconditionally via
   the wrapper `PositivityTheory.Stage1.PM.globalArtinReciprocity`
   (`src/Development/WeilBound/CoreStatements/StandardPublishedResults/StandardTheoremStatements/GlobalArtinReciprocity.lean:8–15`,
   invoking `CompanionTheory.FamInh.globalArtin` `[Lean]`), used in Chapter 10 (`CutCoreUnit.main`),
   and audited line by line at `R3` in **Chapter 18** (`Section 18.2`) [Lean, read]!
3. **A `True` placeholder fossil (`GlobalTheory.Published.UnusedSlot72`, `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/DiscreteSpectrumResidualClassification.lean:7`):**
   Literally defined as:
   ```lean
   abbrev GlobalTheory.Published.DoublingMethodLocalZetaIntegrals : Prop := ResidueKilled.DM
   abbrev GlobalTheory.Published.UnusedSlot72 : Prop := True
   ```
   and "proved" in `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:505–506` [Lean, read] by:
   ```lean
   theorem UpperTheory.LiteratureTheorems.siegel_eisenstein_simple_pole
       (O : OpenLiteratureStatements) : GlobalTheory.Published.UnusedSlot72 :=
     trivial
   ```
   As we verified directly in Chapter 7 (Section 7.5.1), `siegelEisensteinSimplePole` is stored as field
   #52 of `UnitaryGroupThirdPlaceHypotheses` and **never projected anywhere downstream**! Meanwhile its
   neighbor `DoublingMethodLocalZetaIntegrals` (`:6`) is **not** `True` — it proves the global doubling
   identity `ResidueKilled.DM` (`doubling_method`, `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:371–372`) —
   yet its name mentions "LocalZetaIntegrals" even though local zeta integrals were refactored out
   (`[Community]`, LUMI R2 #18)!

---

## 13.3 Definitions

### 13.3.1 Finite $\mathrm{GL}_d(\mathbb F_g)$ characters, `LabelDatum`, and `Green` (`LabelDatum.lean`)

**Definition 13.1 (`hc`, `res`, `IsCusp`, `LabelDatum`, `thetaOf`, `IsPrimeLab`, `IsCuspOf`, `HasLabel`, and `Green`, `src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabelDatum.lean:22,45,47,64,81,88,91,93,98,108`).** [Lean, read]

Fix a prime $g$ (`[Fact g.Prime]`) and write `Gn g n := GL (Fin n) (ZMod g)` and
`Mt g n := Matrix (Fin n) (Fin n) (ZMod g)` (`:11–13`), with normalized character inner product
`ip α β := |G|⁻¹ * ∑ x, α x * β x⁻¹` (`:22–23`).

1. **Harish-Chandra induction, Jacquet restriction, and cuspidality (`:36–65`):**
   Write `InPar a M` (`:36`) if $M \in M_n(\mathbb F_g)$ is block upper-triangular with lower-left
   $(n - a) \times a$ block zero, and `tl a M` / `br a b M` for its $a \times a$ top-left and $b \times b$
   bottom-right Levi blocks:
   - `hc a b α β n` (`:40–45`): normalized parabolic induction of class functions $\alpha$ on $\mathrm{GL}_a(\mathbb F_g)$
     and $\beta$ on $\mathrm{GL}_b(\mathbb F_g)$ to $\mathrm{GL}_n(\mathbb F_g)$ (iterated along lists of
     pairs in `hcL`, `:55–57`);
   - `res a b χ h₁ h₂` (`:47–49`): normalized Jacquet (unipotent-coinvariant) average
     $g^{-ab}\sum_{x \in \mathrm{InPar}(a),\ \mathrm{tl}=h_1,\ \mathrm{br}=h_2} \chi(x)$;
   - `IsCusp χ` (`:64–65`): $0 < d$, `IsIrr χ`, and **`∀ a, 0 < a → a < d → res a (d - a) χ 1 1 = 0`**
     (note: for an irreducible character $\chi$, vanishing of the unipotent invariant dimension
     $\dim V^{U_{a, d-a}} = \mathrm{res}_{a, d-a}(\chi)(1, 1) = 0$ forces the entire module $V^{U_{a, d-a}} = 0$,
     hence `res a (d - a) χ h₁ h₂ = 0` for all $(h_1, h_2)$!).
2. **Compatible multiplicative generators and polynomial labels (`LabelDatum`, `IsPrimeLab`, `IsCuspOf`, `HasLabel`, `:81–101`):**
   - `LabelDatum g` (`:81–86`) packages an injective multiplicative Teichmüller embedding
     `teich : Fbar g →* ℂ` (`teich_inj` on $\overline{\mathbb F}_g^\times$) together with norm-compatible
     generators `gen d ∈ Fbar g` of exact multiplicative order $g^d - 1$ (`gen (d*e)^((g^(de)-1)/(g^d-1)) = gen d`);
   - `thetaOf L d x z` (`:88–89`) sends $z = (\mathrm{gen}\,d)^n$ to $(\mathrm{teich}\,x)^n$ (and $0$ if $z \notin \langle \mathrm{gen}\,d \rangle$);
   - `IsPrimeLab d P` (`:91`): $P \in \mathbb F_g[X]$ is monic, irreducible, $P(0) \neq 0$, and $\deg P = d$;
   - `IsCuspOf L P χ` (`:93–96`): `IsPrimeLab d P`, `IsCusp χ`, and for **every** root $x \in \overline{\mathbb F}_g$
     of $P$, every $y \in \mathrm{GL}_d(\mathbb F_g)$ with irreducible characteristic polynomial, and
     every root $z \in \overline{\mathbb F}_g$ of $\mathrm{charpoly}(y)$,
     $$\chi(y) = (-1)^{d - 1} \sum_{i = 0}^{d - 1} \mathrm{thetaOf}(L, d, x, z^{g^i});$$
   - `HasLabel L χ f` (`:98–100`): $\chi$ has nonzero inner product with `hcL` of a list of cuspidal
     pieces `(P_k, χ_k)` whose polynomial labels multiply to $f = \prod_k P_k \in \mathbb F_g[X]$,
     cutting out the central Hecke projector `eSerC L n f` (`:102`).
3. **Green's classification (`GlobalTheory.GLq.Green`, `:108–112`):** For every prime $g$, every
   `L : LabelDatum g`, and every $d > 0$, there exists $\tau : \mathbb F_g[X] \to \mathrm{GL}_d(\mathbb F_g) \to \mathbb C$
   such that:
   - *(Existence & degree)* for every $P$ with `IsPrimeLab d P`, `IsCuspOf L P (τ P)` holds and
     $\tau(P)(1) = \prod_{i = 1}^{d - 1} (g^i - 1)$;
   - *(Injectivity)* if `IsPrimeLab d P`, `IsPrimeLab d P'`, and $\tau(P) = \tau(P')$, then $P = P'$;
   - *(Exhaustion)* for every cuspidal character $\chi$ (`IsCusp χ`), $\chi = \tau(P)$ for some `IsPrimeLab d P`.

### 13.3.2 The literature layer (`OpenLiteratureStatements`, `OpenImageCondition`, and `GlobalTheory.Published.*`)

**Definition 13.2 (Architecture of the literature layer, `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:215–813` and `src/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/TemperedProductOfSquareIntegrable.lean:207–343`).** [Lean, read]

1. **The two root `Prop` structures (`:215` and `:207`):**
   - On the main `EveryCharacter` branch (`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:215–218`),
     `UpperTheory.LiteratureTheorems.OpenLiteratureStatements : Prop` is a **3-field structure**
     `(caraianiLocalGlobalDual : Row, localLanglandsExists : RecTExists, galoisRepOfPolarizedPairLit : Row)`
     whose first and third fields both have type `UpperTheory.One.M.Row` (`Row0b recT`, Chapter 12);
   - On the `VWin` branch (`src/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/TemperedProductOfSquareIntegrable.lean:207–208`),
     `UpperTheory.LiteratureTheorems.OpenImageCondition : Prop` is a **1-field structure**
     `(galoisRepOfPolarizedPairLit : RowT)`, where `RowT` is definitionally identical to `Row`.
2. **Exact inventory of `UpperTheory.LiteratureTheorems.*` and `PublishedTheorems` directories:**
   Across the entire 175,187-file archive (`notes/proof-map.md`, node `P18`), the namespace
   `UpperTheory.LiteratureTheorems.*` contains **257 `theorem` declarations** in total (**195** in
   `EveryCharacterOfLiteratureOfVWin.lean`, import cone **151,285**, and **62** in
   `src/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/TemperedProductOfSquareIntegrable.lean`, import cone **146,662**), comprising:
   - **176** individual theorems named `*_of_literature : OpenLiteratureStatements → <Prop>`,
   - **60** individual theorems named `*_of_open : OpenImageCondition → <Prop>`,
   - **20** named-theorem aliases and intermediate bundle constructors (`literature_local`,
     `literature_automorphy`, `literature_cohomology`, `literature_nonexistence`, `published_results_analytic`,
     `published_results_local`, `published_results_eigen`, `published_results_first`, `published_results_arithmetic`, …), and
   - the master theorem `every_character_of_literature_of_vWin : OpenLiteratureStatements → VWin → EveryCharacter` (`:810`).

   The target propositions live across eight `PublishedTheorems` / `PublishedInputs` directory trees
   (`AbelianVarietyTheory/PublishedTheorems`, `AutomorphicVarieties/PublishedTheorems`,
   `AutomorphicSpectrum/PublishedTheorems`, `WeilBound/CoreStatements/PublishedTheorems`,
   `WeilBound/CoreStatements/StandardPublishedResults`, `PositivityTheory/PublishedTheorems`,
   `PositivityTheory/AutomorphicForms/PublishedInputs`, and `CompanionTheory/.../PublishedTheorems`),
   representing ~182 distinct statement constants (~155 in `GlobalTheory.Published.*` and 27 in
   `ReciprocityTheory.Gal.*`, `Formalism.GaloisCohomology.*`, and `GlobalTheory.CompanionTheory.*`)
   `[Lean]`, `[Community]`.

---

## 13.4 Lemmas and proofs

### 13.4.1 Complete proof of `green_of_regular`: from regular characters of $\mathbb F_{g^d}^\times$ to polynomial labels (`SumRangeEqRoots.lean`)

We read all 306 lines of `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumRangeEqRoots.lean`
(import cone **232** modules) line by line (`R3` / `[Lean, read]`). Let us give its complete human proof!

**Proposition 13.1 (Galois-orbit bridge from `GreenRegularCharacters` to `Green`: `green_of_regular`).**
*If `GlobalTheory.Published.GreenRegularCharacters` holds (`src/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/GreenRegularCharacters.lean:13`), then
`GlobalTheory.GLq.Green` (`src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabelDatum.lean:108`) holds.*
*(Lean: `exists_unit_gen`, `th_inj`, `th_surj`, `pow_inj`, `regular_iff`, `sum_range_eq_roots`,
`thetaOf_pow`, and `GlobalTheory.GreenBridge.green_of_regular`,
`src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumRangeEqRoots.lean:53,142,148,180,207,213,218,225`.)* [Lean, read]

*Proof.* Fix a prime $g$, `L : LabelDatum g`, and $d > 0$. Let $K := \mathrm{GaloisField}\,g\,d \cong \mathbb F_{g^d}$
(`KK g d`, `:18`), of dimension $[K : \mathbb F_g] = d$ and cardinality $g^d$ (`card_KK`, `:26`),
embedded $\mathbb F_g$-linearly into $\overline{\mathbb F}_g = \mathrm{Fbar}\,g$ via `emb g d` (`:20–24`).

1. **Teichmüller parametrization of $\widehat{K^\times} = \operatorname{Hom}(K^\times, \mathbb C^\times)$ (`:53–160`):**
   Since `L.gen d` has order $g^d - 1$, it satisfies $w^{g^d} = w$, hence lies in the image of $K^\times$
   under `emb g d`, defining a cyclic generator $u := \mathrm{uu}(L) \in K^\times$ of order $g^d - 1$
   (`exists_unit_gen`, `orderOf_uu`, `:53, 83`). For every $x \in \overline{\mathbb F}_g$ with
   $x^{g^d - 1} = 1$, `L.teich x` is a $(g^d - 1)$-st root of unity in $\mathbb C^\times$ (`orderOf_tu_dvd`, `:99`),
   so sending $u^n \mapsto (\mathrm{L.teich}\,x)^n$ defines a character $\mathrm{th}(L, x) : K^\times \to \mathbb C^\times$
   (`:105–120`) satisfying:
   - $\mathrm{th}(L, x)(k) = \mathrm{thetaOf}(L, d, x, \mathrm{emb}(k))$ for all $k \in K^\times$ (`th_apply`, `:122`);
   - $\mathrm{th}(L, x^m) = \mathrm{th}(L, x)^m$ for all $m \in \mathbb N$ (`th_pow`, `:137`);
   - **bijectivity** between $\{x \in \overline{\mathbb F}_g : x^{g^d - 1} = 1\}$ and $\operatorname{Hom}(K^\times, \mathbb C^\times)$
     (`th_inj` at `:142` from `L.teich_inj`; `th_surj` at `:148` since `L.teich (L.gen d)` is a primitive
     $(g^d - 1)$-st root of unity in $\mathbb C^\times$!).
2. **Regularity $\iff$ distinct Frobenius conjugates $\iff$ degree-$d$ minimal polynomial (`:172–212`):**
   Using $\mathrm{th}(L, x)^{g^i} = \mathrm{th}(L, x^{g^i})$ and injectivity `th_inj`, `regular_iff` (`:207–211`)
   proves that for $x^{g^d - 1} = 1$,
   $$\mathrm{IsRegularChar}\bigl(g, d, \mathrm{th}(L, x)\bigr)
   \iff \forall\, 0 \le i, j < d,\quad x^{g^i} = x^{g^j} \implies i = j.$$
   In particular, for any `IsPrimeLab d P` ($\deg P = d$, $P$ monic irreducible over $\mathbb F_g$,
   $P(0) \neq 0$), its chosen root $x_0 := \mathrm{rootOf}\,P \in \overline{\mathbb F}_g$ (`:187–195`)
   satisfies $x_0^{g^d - 1} = 1$ (`root_unit`, `:197`) and has $d$ distinct Frobenius conjugates
   $x_0, x_0^g, \dots, x_0^{g^{d-1}}$ (`pow_inj`, `:180–185`), so $\theta_P := \mathrm{th}(L, x_0)$ is
   regular (`hreg`, `:228–231`)!
3. **Constructing $\tau(P) := \tau_G(\theta_P)$ and verifying the three clauses of `Green` (`:225–305`):**
   Apply `hG : GreenRegularCharacters` to $(g, d, K)$ to obtain $\tau_G : (K^\times \to \mathbb C^\times) \to \mathrm{Gn}\,g\,d \to \mathbb C$ (`:227`),
   and set $\tau(P) := \tau_G\bigl(\mathrm{th}(L, \mathrm{rootOf}\,P)\bigr)$ (`:232`):
   - *Degree and root-independent trace (`:233–272`):* `h1` gives `IsCusp (τ P)` and $\tau(P)(1) = \prod_{i=1}^{d-1}(g^i - 1)$.
     For any *other* root $x$ of $P$ and any root $z$ of an irreducible characteristic polynomial $f = \mathrm{charpoly}(y)$,
     $x = x_0^{g^j}$ for some $0 \le j < d$ (`:259–261`). Because $z \mapsto z^{g^j}$ permutes the
     Frobenius root set $\{z, z^g, \dots, z^{g^{d-1}}\}$ of $f$ (`sum_range_eq_roots`, `:213–216`) and
     `thetaOf` satisfies the duality symmetry $\mathrm{thetaOf}(L, d, x_0^{g^j}, w) = \mathrm{thetaOf}(L, d, x_0, w^{g^j})$
     (`thetaOf_pow`, `:218–223`, since $(u^n)^{g^j}$ and $(x_0^{g^j})^n$ both raise $(\mathrm{teich}\,x_0)^n$ to $g^j$!),
     $$\sum_{i = 0}^{d - 1} \mathrm{thetaOf}(L, d, x_0, z^{g^i})
     = \sum_{i = 0}^{d - 1} \mathrm{thetaOf}\bigl(L, d, x_0, (z^{g^j})^{g^i}\bigr)
     = \sum_{i = 0}^{d - 1} \mathrm{thetaOf}\bigl(L, d, x_0^{g^j}, z^{g^i}\bigr),$$
     proving `IsCuspOf L P (τ P)` independently of which root $x$ of $P$ is chosen!
   - *Injectivity (`:273–280`):* If $\tau(P) = \tau(P')$, then `h2` gives $\mathrm{th}(L, x_0') = \mathrm{th}(L, x_0)^{g^i} = \mathrm{th}(L, x_0^{g^i})$
     for some $i < d$, so `th_inj` gives $x_0' = x_0^{g^i}$, which is also a root of $P$ (`root_pow`, `:165`).
     Since $P$ and $P'$ are both monic and irreducible over $\mathbb F_g$ and share the root $x_0'$,
     both equal $\mathrm{minpoly}_{\mathbb F_g}(x_0')$, so $P = P'$ (`:279–280`)!
   - *Exhaustion (`:281–305`):* Given `IsCusp χ`, `h3` gives $\chi = \tau_G(\theta)$ for some regular $\theta$,
     and `th_surj` writes $\theta = \mathrm{th}(L, x)$ with $x^{g^d - 1} = 1$. Let $P := \mathrm{minpoly}_{\mathbb F_g}(x)$
     (`:285`): since $x^{g^d} = x$, $\deg P \mid d$ (`:288`), and if $\deg P < d$ then $x^{g^{\deg P}} = x^1$
     would violate `regular_iff` at $(i, j) = (\deg P, 0)$ (`:291–294`)! Hence $\deg P = d$ and
     `IsPrimeLab d P` holds (`:295`). Finally, $x_0 = \mathrm{rootOf}\,P$ equals $x^{g^j}$ for some $j < d$
     (`:298–302`), so $\mathrm{th}(L, x_0) = \theta^{g^j}$ and `h2` gives $\tau_G(\theta) = \tau_G(\mathrm{th}(L, x_0)) = \tau(P)$ (`:304`)! $\square$

Proposition 13.1 is conditional on its hypothesis `hG`. Section 13.4.4 reads the archive's proof of
`hG`: how regular characters produce the cuspidal characters, and how exhaustion is obtained.

### 13.4.2 Logical soundness vs. statement fidelity: a formal meta-lemma on internal `Prop` layers

Let us state with complete precision why the `GlobalTheory.Published.*` layer does **not** weaken the
machine-checked validity of the five target theorems in `src/Main.lean` [Expository].

**Proposition 13.2 (Cut-elimination / soundness invariance under internal `Prop` naming).**
*In Lean's Calculus of Inductive Constructions, suppose a closed target proposition $T$ defined purely
in terms of Mathlib constants (such as `RiemannHypothesis` in `src/Main.lean:4`) has a well-typed proof
term $t_T : T$ constructed by Modus Ponens $t_T = f\,p$ from an internal proposition $P : \mathrm{Prop}$,
a proof $p : P$, and an implication proof $f : P \to T$, such that the transitive constant closure of
$t_T$ uses no `axiom` declarations beyond `{propext, Classical.choice, Quot.sound}`.* [Lean, read]

1. *(Soundness of $T$ is independent of $P$'s external meaning)* *Whether $P$ faithfully formalizes the
   published mathematical theorem suggested by its identifier, formalizes only a restricted special
   case, formalizes a weaker statement, or is definitionally equal to `True` (`UnusedSlot72`), $t_T = f\,p$
   remains a valid axiom-free derivation of $T$!*
2. *(Polarity dichotomy for intermediate interfaces)* *If $P$ is **weaker** than its namesake classical
   theorem $P_{\mathrm{lit}}$ ($P_{\mathrm{lit}} \implies P$), then proving $p : P$ is easier than
   proving $P_{\mathrm{lit}}$, while proving the consumer $f : P \to T$ requires $T$ to follow from
   less; conversely, if $P$ were **false**, no closed proof $p : P$ could typecheck in a consistent
   kernel!*

*Proof.* Immediate from subject reduction / typing of function application $\frac{\Gamma \vdash f : P \to T \quad \Gamma \vdash p : P}{\Gamma \vdash f\,p : T}$
in Lean's kernel, verified independently on `src/Main.lean` by `con-leche --compare` and `nanoda` against the
Mathlib-only `Challenge.lean` export (Chapter 1, Section 1.6) [Community]. $\square$

### 13.4.3 Statement-fidelity audit methodology and current community verdicts (`[Community]` / `[Open]`)

If Proposition 13.2 guarantees that internal `Prop` names cannot smuggle unproved assumptions into
`src/Main.lean`, why did community teams immediately launch statement-fidelity reviews of
`GlobalTheory.Published.*` (`LUMI doc 07`, `aapolipponen/rh-lean-check-lumi/docs/07-named-theorems.md`
[Community])? Because for **human mathematical understanding** (and for extracting standalone theorems
into Mathlib), we need to know *what mathematics is actually inside the 151,285-module cone*!

A rigorous **four-step statement-fidelity audit** of any named declaration `D : Prop` proceeds as follows [Expository]:

1. **Unfold custom types to Mathlib primitives:** Expand every project-defined wrapper (`CuspSub`,
   `IsPartialZeta`, `IsGlobalArtinMap`, `LocTied`, `GrothendieckMessing`'s categorical PD cohomology)
   at least two definition layers deep so no hidden hypothesis is buried inside a structure type.
2. **Check quantifier polarity and non-vacuity of hypotheses:** Verify that universal hypotheses
   (`∀ P AI, Nonempty (LocTied l P AI) → ...` or `∀ f, IsPartialZeta ... → ...`) are actually inhabited
   by an in-archive existence theorem (as verified for `exists_locPrime_tied`), ensuring the `Prop` is
   not vacuously true on an empty domain!
3. **Classify against the published theorem:** Place `D` into one of five precise buckets:
   - **Faithful:** matches the standard textbook/journal theorem (up to standard equivalences);
   - **Special case:** proves a genuine, non-vacuous restriction (e.g. prime fields $\mathbb F_g$, CM or
     totally complex number fields, unitary groups $U(p, q)$, or convergent Siegel–Weil range);
   - **Safe weakening:** asserts strictly less than the namesake theorem (e.g. qualitative infinitude
     in `ChebotarevDegreeOne` without natural density, or `Row0b` / `RecTExists` in Chapter 12);
   - **Placeholder / misnamed:** `Prop := True` (`UnusedSlot72`) or a declaration whose content belongs
     to a different step than its identifier (`DoublingMethodLocalZetaIntegrals`);
   - **Undetermined / project-specific:** relies on bespoke project definitions not yet matched to
     standard definitions (e.g. categorical crystalline cohomology or `VWin`).
4. **Trace downstream projection sites:** Check whether downstream theorems actually project `D` or
   discard it (`intro _ ...`).

Across four read-only review batches dated 2026-11-20 (`LUMI doc 07` [Community]), community reviewers
applied Steps 1–3 to **105 named statements** (out of ~182 distinct statement constants in the
literature layer, leaving **77–83 constants not yet audited** `[Open]`). Aggregating their twelve
subject tables into five broad mathematical domains gives the following picture (`[Community]`):

| Mathematical domain (synthesized from `LUMI doc 07`) | Audited | Faithful | Special case | Safe weakening | Undetermined | Representative declarations |
|---|---:|---:|---:|---:|---:|---|
| Number fields, class field theory, algebraic groups, and analytic inputs | 24 | 19 | 4 | 1 | 0 | `GlobalArtinReciprocity`, `HermitianHassePrinciple`, `Linnik`, `ChebotarevDegreeOne` |
| Complex, birational, and Arakelov geometry; abelian moduli | 25 | 17 | 4 | 2 | 2 | `ResolutionCharZero`, `KawamataViehweg`, `ArithHilbertSamuel`, `SerreTate` |
| Galois cohomology and $\ell = p$ Hodge theory | 8 | 6 | 1 | 1 | 0 | `BhattScholzeIntegral`, `FontaineBcris`, `DeRhamPotSemistable`, `PoitouTateNormalised` |
| Finite-field, non-archimedean, and archimedean representation theory | 22 | 19 | 3 | 0 | 0 | `GreenRegularCharacters`, `BernsteinZelevinskyFiniteness`, `LocalConverseGL`, `CasselmanWallach` |
| Automorphic forms, theta/Siegel–Weil inputs, and project load-bearing packages | 26 | 4 | 17 | 3 | 2 | `ClozelPurity`, `WeilSiegelFormulaUnitary`, `Row0b`, `RecTExists`, `VWin` |
| **Combined total across all audited statements** | **105** | **65** | **29** | **7** | **4** | **77–83 further constants remain unaudited `[Open]`** |

Three headline takeaways emerge from this community audit (`[Community]`):

1. **Zero vacuous statements found among the 105 audited rows:** Even where an early batch flagged
   period-ring quantification (`LocTied` in `BhattScholzeIntegral`, `BlochKatoLocal`, `DeRhamPotSemistable`),
   a follow-up check located `exists_locPrime_tied` (`src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocalPrimeAinf.lean:281`), confirming
   non-vacuity [Community].
2. **Pragmatic specialization is the norm in automorphic forms:** Nearly 90% (14 of 16) of the audited
   automorphic-form statements restrict to totally complex / CM fields or unitary groups — the exact
   setting needed for our CM host fields $E$!
3. **Massive standalone formalization value (pending proof digestion `[Open]`):** If human refactoring
   confirms the definitions of the **65 faithful** theorems — which include Hironaka's resolution of
   singularities in characteristic zero (`ResolutionCharZero`), Kawamata–Viehweg vanishing, arithmetic
   Hilbert–Samuel, Bhatt–Scholze's prismatic realization of crystalline lattices, Berger's $p$-adic
   monodromy theorem, global Artin reciprocity, Bernstein–Zelevinsky's segment ring, Henniart's local
   converse theorem, and Linnik's theorem — the archive contains formal proofs of dozens of landmark
   twentieth- and twenty-first-century theorems never previously formalized in any proof assistant!


### 13.4.4 Where `GreenRegularCharacters` comes from: regular characters produce cuspidal characters

> **Reading level of this section.** `R3` / [Lean, read] for the existence supplier
> `GlobalTheory.GreenRegular.exists_cusp_of_regular`, its two assembly lemmas
> `GlobalTheory.ParamLabel.isCusp_psi` and `GlobalTheory.CuspGL.isChar_psi_rootSum_of_regular`, its one
> direct consumer `GlobalTheory.greenRegularCharacters_holds`, the definitions they unfold, and the
> elementary Lemmas 13.4, 13.5 and 13.7; `R2` / [Lean] (statement and call site read, proof not read)
> for (I3) (with (I4)–(I5) read in §13.4.6 and (I7) read in §13.4.7). Section 13.4.5 reads (I6), Section 13.4.8 reads (I9), Section 13.4.9 reads (I1) and its `ParamLabel` / choice-of-embedding bridges, and Section 13.4.10 reads (I2) and (I8), each at its stated conditional depth. Paths are relative to `lean/` in the pinned
> `lean.tar.gz` (sha256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`).

**Motivation.** Proposition 13.1 turned `GlobalTheory.Published.GreenRegularCharacters` into polynomial
labels, but it took that statement as a hypothesis `hG`. On the main path the hypothesis is supplied
twice, both times by the same term [Lean, read]. First, `every_character_of_literature_of_vWin`
(`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:810–813`)
hands the bundle `published_results_eigen O` (`:666`) of type `UnitaryGroupThirdPlaceHypotheses`
(field `greenRegularCharacters` declared at
`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/BernsteinUnitaryProductIrreducible.lean:50`,
filled at `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:694`) to `every_character_of_theta_integrals_local_matching`
(`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SiegelEisensteinSecondTermHypotheses.lean:69–73`),
whose line `:72` reads `green_of_regular P.greenRegularCharacters`. The field value is a chain of wrappers:
`green_regular_characters_of_literature O := PositivityTheory.Stage1.PM.greenRegularCharacters`
(`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:399–400`; the argument `O` is not used)
`:= GlobalTheory.T.greenCuspidalCharsByRegularChars_proof`
(`src/Development/WeilBound/CoreStatements/StandardPublishedResults/StandardTheoremStatements/GreenRegularCharacters.lean:5–6`)
`:= GlobalTheory.greenRegularCharacters_holds`
(`src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GreenCuspidalCharsByRegularCharsProofStatement.lean:8–9`,
proof at `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GreenCuspidalCharsByRegularCharsProof.lean:137–168`).
Second, the same call passes as its argument `hX` the covolume bound `topCovolSlim2_use_alt_alt`
(`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:812`),
whose proof uses `green_of_regular greenRegularCharacters_holds` directly
(`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopCovolSlim2Use.lean:16–18`).
The `VWin`-side twin `green_regular_characters_of_open`
(`src/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/TemperedProductOfSquareIntegrable.lean:285–286`)
is the same term. So no Green input on this path uses the argument `O : OpenLiteratureStatements`.
`greenRegularCharacters_holds` does two things: it takes the characters $\tau_\theta$ from the existence
theorem `GlobalTheory.T.exists_cuspidalCharacter_of_regularCharacter_GLn`
(`src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCuspidalCharacterOfRegularCharacterGLnStatement.lean:8–9`,
which is `GlobalTheory.GreenRegular.exists_cusp_of_regular`,
`src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCuspidalCharacterOfRegularCharacterGLn.lean:65–225`),
and it proves exhaustion by counting. The archive builds $\tau_\theta$ directly as a Möbius inversion of
a root power sum over the lattice of invariant subspaces (Definition 13.3); in the files read we found
neither Deligne–Lusztig induction nor Green's uniform functions and degeneracy rule. We first watch the
construction work on $\mathrm{GL}_2(\mathbb F_3)$.

**Example 13.3 ($\mathrm{GL}_2(\mathbb F_3)$ and the characters of $\mathbb F_9^\times$).** [Expository;
every number below was checked in exact arithmetic by our script `verify_green_gl2f3.py`, which is not in
the repository; see `sources/SOURCES.md`, Part I §7]
Take $g = 3$, $d = 2$ and $K = \mathbb F_9 = \mathbb F_3[\zeta]/(\zeta^2 + \zeta + 2)$ as in §13.2.1(4); $\zeta$
generates $K^\times$, which is cyclic of order $8$. Let $\theta_0$ send $\zeta^n$ to $\omega_8^n$ with
$\omega_8 = e^{2\pi i/8}$ and $0$ to $0$. It is multiplicative and injective on nonzero elements, which is
all the archive asks of its Teichmüller map (the archive's map lives on $\overline{\mathbb F}_3$; only its
restriction to $\mathbb F_9$ enters here). Every character of $K^\times$ is
$\theta_k : \zeta^n \mapsto \omega_8^{kn}$ for exactly one $k \in \mathbb Z/8$.

1. *Frobenius orbits.* Raising to the $g$-th power sends $\theta_k$ to $\theta_k^3 = \theta_{3k}$.
   `IsRegularChar 3 2 θ_k` asks $\theta_k^{3^0} \neq \theta_k^{3^1}$, that is $2k \not\equiv 0 \pmod 8$, that is
   $k \notin \{0, 4\}$. The six regular characters form three orbits $\{\theta_1,\theta_3\}$,
   $\{\theta_2,\theta_6\}$, $\{\theta_5,\theta_7\}$, each of length exactly $d = 2$ (since $\theta^8 = 1$,
   $\theta^{3^2} = \theta$). The two non-regular characters $\theta_0, \theta_4$ are the ones that factor
   through the norm $K^\times \to \mathbb F_3^\times$.
2. *The class function.* Put $s_k(P) := \sum_\alpha \theta_0(\alpha)^k$, the sum over the roots of $P$ in
   $\overline{\mathbb F}_3$ counted with multiplicity (the archive's `rootSum`). For every $2 \times 2$ matrix $x$
   over $\mathbb F_3$ set
   $\psi_k(x) := s_k(\mathrm{charpoly}\,x) - \sum_W \psi_k(x|_W)$, the sum over the $x$-invariant subspaces
   $W \neq \mathbb F_3^2$. The zero subspace contributes $s_k(1) = 0$, and an invariant line on which $x$ acts
   by $a$ contributes $s_k(X - a) = \theta_0(a)^k$. Class by class ($a \neq b$ in $\mathbb F_3^\times$,
   $z \in \mathbb F_9 \setminus \mathbb F_3$):
   - scalar $aI$: all four lines are invariant, so $\psi_k = 2\theta_0(a)^k - 4\theta_0(a)^k = -2\theta_0(a)^k$;
   - Jordan block with eigenvalue $a$: one invariant line, $\psi_k = 2\theta_0(a)^k - \theta_0(a)^k = \theta_0(a)^k$;
   - $\mathrm{diag}(a, b)$: two invariant lines, $\psi_k = 0$;
   - elliptic $y$ with roots $z, z^3$: no invariant line, $\psi_k = \theta_0(z)^k + \theta_0(z^3)^k$.

   The archive's character is $\tau_k := (-1)^{d-1}\psi_k = -\psi_k$. With $q = 3$ its values are
   $(q-1)\theta_k(a)$, $-\theta_k(a)$, $0$ and $-(\theta_k(z) + \theta_k(z^3))$: exactly the cuspidal
   character of §13.2.1(3).
3. *Dimension and labels.* $\tau_k(1) = 2 = g - 1 = \prod_{i=1}^{d-1}(g^i - 1)$ for every $k$. The function
   $\tau_k$ depends only on the orbit ($\tau_1 = \tau_3$, $\tau_2 = \tau_6$, $\tau_5 = \tau_7$), and the
   three orbits give three different functions: the three rows of the table in §13.2.1(4), whose labels
   $X^2 + X + 2$, $X^2 + 1$, $X^2 + 2X + 2$ are the minimal polynomials of $\zeta$, $\zeta^2$, $\zeta^5$.
4. *Why regularity is needed.* For $k = 0$ the same recursion gives $\tau_0 = \mathrm{St} - 1$, and for
   $k = 4$ it gives $\tau_4 = (\mathrm{St} - 1)\cdot(\mathrm{sgn}\circ\det)$, where $\mathrm{St}(x)$ is the number
   of $x$-invariant lines minus one. Both have $\langle\tau,\tau\rangle = 2$, so neither is irreducible.
   Both still have vanishing Jacquet sum $\sum_{b}\tau\bigl(\begin{smallmatrix}1&b\\0&1\end{smallmatrix}\bigr) = 0$
   (because $\mathrm{St}$ and $1$ each have a one-dimensional space of unipotent invariants). Cuspidality in
   the sense of Jacquet sums holds for every $k$; only irreducibility needs regularity.
5. *Exact certificate.* The script computes in $\mathbb Q(\zeta_{24})$ with rational coordinates and checks:
   $\psi_k(1) = 1 - 3$ for all $k$; the four class-type values of item 2 at all $48$ elements and all $8$
   values of $k$, and the elliptic formula for both roots; the primitivity identity of Definition 13.3(4)
   for each of the $4$ lines $A$ and each of the $27$ endomorphisms (invertible or not) preserving $A$, for
   all $8$ values of $k$; the Gram identity
   $\sum_{x \in \mathrm{GL}_2(\mathbb F_3)} \psi_k(x)\,\overline{s_l(\mathrm{charpoly}\,x)} = 48 \cdot \#\{i < 2 : 3^i k \equiv l \bmod 8\}$
   for all $64$ pairs $(k, l)$; the norms ($1$ for regular $k$, $2$ for $k = 0, 4$); the orbit
   equivalence; and the $24$ entries of the three rows of the table in §13.2.1(4) ($\tau_1$, $\tau_5$,
   $\tau_2$ give the rows of $P_1$, $P_2$, $P_3$). Independently of the archive it checks
   $\tau_k = \mathrm{Ind}_{ZN}^{G}(\theta_k|_Z \cdot \epsilon) - \mathrm{Ind}_{K^\times}^{G}(\theta_k)$ for regular $k$
   ($ZN$ the scalars times the upper unipotent matrices, $\epsilon$ a nontrivial additive character of
   $\mathbb F_3$ on the unipotent entry, $K^\times$ the elliptic torus), so in this example $\tau_k$ is a difference of two induced
   characters with norm $1$ and degree $2$, hence an irreducible character. Finally the eight functions
   $1$, $\mathrm{sgn}\circ\det$, $\mathrm{St}$, $\mathrm{St}\cdot(\mathrm{sgn}\circ\det)$,
   $\mathrm{Ind}_B^G(1 \otimes \mathrm{sgn})$, $\tau_1$, $\tau_2$, $\tau_5$ are orthonormal, so they are all of
   $\mathrm{Irr}(\mathrm{GL}_2(\mathbb F_3))$, and exactly the three $\tau$'s have zero Jacquet sum: the
   exhaustion clause holds in this example ($2{,}431$ assertions, $0.39$ s CPU).

The example only fixes what the symbols mean; the general statement is proved below.

**Definition 13.3 (the archive's construction).** [Lean, read] Let $F$ be a finite field with $q$
elements, $V$ a finite-dimensional $F$-vector space and $\mathrm{End}_F(V)$ the set of all endomorphisms,
invertible or not. Citations are to
`src/Development/AbelianVarietyTheory/Definitions/CommutativeAlgebra/InvariantSubspaceMobiusInverseRecEqOfFinrankLt.lean`
unless stated otherwise.

1. *Additive functions* (`IsAdditive`, `:21–22`): $s : F[X] \to \mathbb C$ with $s(PQ) = s(P) + s(Q)$ for
   monic $P, Q$. Then $s(1) = 0$.
2. *Root power sums* (`rootSum`, `:65–66`): for $\theta_0 : \overline F \to \mathbb C$ multiplicative and
   $k \in \mathbb N$, $s_k(P) := \sum_{\alpha} \theta_0(\alpha)^k$ over the roots of $P$ in $\overline F$ with
   multiplicity (with Lean's conventions $\theta_0(0) = 0$ and $x^0 = 1$).
3. *Invariant-subspace Möbius inverse* (`invariantSubspaceMobiusInverseRec`, `:24–29`; `psi`, `:35–37`;
   unfolding lemma `psi_eq`, `:55–63`):
   $\psi_s(V, x) = s(\mathrm{charpoly}\,x) - \sum_{W \neq V,\ xW \subseteq W} \psi_s(W, x|_W)$.
   Equivalently $\sum_{W} \psi_s(W, x|_W) = s(\mathrm{charpoly}\,x)$ over all $x$-invariant $W$: $\psi_s$ is the
   Möbius inverse of $W \mapsto s(\mathrm{charpoly}(x|_W))$ on the lattice of $x$-invariant subspaces.
4. *Primitive functions* (`nilRad`, `:11–12`; `IsPrimitive`, `:17–19`): $\varphi : \mathrm{End}_F(V) \to \mathbb C$
   is primitive if $\sum_{h \in N_A}\varphi(x + h) = 0$ for every subspace $0 \neq A \neq V$ and every $x$ with
   $xA \subseteq A$, where $N_A = \{h : h(V) \subseteq A,\ h(A) = 0\}$. For $x = 1$ the set $1 + N_A$ is the
   unipotent radical of the stabilizer of $A$; primitivity is Jacquet vanishing, required on all of
   $\mathrm{End}_F(V)$.
5. *Inner product* (`ipGL`, `:83–84`; `glCard`, `:72`):
   $\mathrm{ipGL}(\varphi, \varphi') = \sum_{x\ \text{invertible}} \varphi(x)\,\overline{\varphi'(x)}$, the
   unnormalized Hermitian product over $\mathrm{GL}(V)$, and $\mathrm{glCard}\,F\,n = \lvert\mathrm{GL}_n(F)\rvert$.
6. *Virtual characters* (`BI.IsChar`, `BI.IsIrrChar`, `BI.Virt`,
   `src/Development/AbelianVarietyTheory/Definitions/CommutativeAlgebra/AbByPOfComm.lean:5–12`): $\chi$ is a
   character if it is the trace of some $\rho : G \to \mathrm{GL}_n(\mathbb C)$; `Virt` is the additive group
   generated by characters.
7. *Regular characters and cuspidality* (`IsRegularChar`,
   `src/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/GreenRegularCharacters.lean:10–11`;
   `IsIrr` and `IsCusp`, `src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabelDatum.lean:19–20, 64–65`):
   $\theta : K^\times \to \mathbb C^\times$ is regular if $\theta^{g^i} = \theta^{g^j}$ with $i, j < d$ forces
   $i = j$. `IsCusp χ` asks $d > 0$, that $\chi$ be the character of a simple finite-dimensional complex
   representation, and `res a (d-a) χ 1 1 = 0` for $0 < a < d$. If $\chi$ is the character of $V$, then
   `res a b χ 1 1` $= g^{-ab}\sum_{u \in U_{a,b}}\chi(u) = \dim V^{U_{a,b}}$, so this is the usual cuspidality: no
   nonzero vector is fixed by the unipotent radical of a maximal standard parabolic.

**Lemma 13.4 (elementary properties).** [Lean, read]

1. Each $s_k$ is additive and $s_k((X - 1)^j) = j$ (`rootSum_isAdditive_and_pow_X_sub_one`,
   `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/RootPowerSumCharacterAdditiveAndXSubOnePow.lean:9–20`).
2. If $s$ is additive, $\psi_s(V, x) = 0$ when $\dim V = 0$, and $\psi_s(V, x) = s(\mathrm{charpoly}\,x)$ when
   $\mathrm{charpoly}\,x$ is irreducible (`psi_of_finrank_eq_zero`, `finrank_eq_zero_of_irreducible_charpoly`,
   `psi_of_irreducible_charpoly`,
   `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/InvariantSubspaceMobiusInverseCharpolyOfIrreduci.lean:7–20, 33–50, 52–56`).
3. If $f \in \mathbb F_g[X]$ is irreducible with a root $z \in \overline{\mathbb F}_g$, its roots are
   $z, z^g, \dots, z^{g^{\deg f - 1}}$, each once (`GreenExists.pow_eq_self_iff`, `GreenExists.rootsBar_eq`,
   `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalCharExistsOfGreen.lean:60–66, 68–94`).
4. If $\varphi$ is primitive on $\mathrm{End}(F^d)$ and $0 < a < d$, then $\sum_{u \in U_{a,d-a}}\varphi(u) = 0$
   (`IsPrimitive.finsum_unipotentRadical_eq_zero`,
   `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/FinsumUnipotentRadicalEqZero.lean:10–26`).

*Proof.* (1) The roots of a product of monic polynomials are the union of the root multisets;
$(X - 1)^j$ has the root $1$ with multiplicity $j$, and $\theta_0(1)^k = 1$. (2) On the zero space the
characteristic polynomial is $1$, there is no proper subspace, and $s(1) = 0$ because $s(1) = s(1 \cdot 1) = 2s(1)$.
If $\mathrm{charpoly}\,x$ is irreducible and $W \neq V$ is invariant with $\dim W > 0$, the minimal polynomial
of $x|_W$ is not constant and divides $\mathrm{charpoly}\,x$, so equals it up to a unit; it also divides
$\mathrm{charpoly}(x|_W)$, of degree $\dim W < \dim V$: impossible. So every proper invariant subspace is $0$
and contributes $0$.
(3) $z^{g^n} = z$ if and only if $\deg f \mid n$, so the $\deg f$ values $z^{g^i}$ are distinct roots, and
there are no others. (4) The statement `exists_standardUnipotentRadical_bijOn_nilradical`
(`src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsStandardUnipotentRadicalBijOnNilradicalStatement.lean:7`, [Lean])
supplies a subspace $A$ of dimension $a$ such that $u \mapsto u - 1$ maps $U_{a,d-a}$ bijectively onto $N_A$.
Since $0 < a < d$, $A \neq 0$ and $A \neq F^d$, and primitivity at $x = 1$ gives
$\sum_{u \in U_{a,d-a}}\varphi(u) = \sum_{h \in N_A}\varphi(1 + h) = 0$. $\square$

**Lemma 13.5 (characters of $K^\times$ as powers of one character).** [Lean, read] Let $g$ be prime,
$d > 0$, and $K$ a field with an $\mathbb F_g$-algebra structure and $[K : \mathbb F_g] = d$. Then
$\lvert K\rvert = g^d$ and $\lvert K^\times\rvert = g^d - 1$. Fix $\theta_0 : \overline{\mathbb F}_g \to \mathbb C$
multiplicative and injective on nonzero elements, an $\mathbb F_g$-embedding $\iota : K \to \overline{\mathbb F}_g$,
and put $\lambda := \theta_0 \circ \iota$ on $K^\times$. Then: (i) $\lambda$ is injective, so $\lambda(\gamma)$ is a
primitive $(g^d - 1)$-th root of unity for a generator $\gamma$ of $K^\times$; (ii) $\lambda^a = \lambda^b$ if and
only if $a \equiv b \pmod{g^d - 1}$; (iii) every $\theta : K^\times \to \mathbb C^\times$ is $\lambda^k$ for some $k$,
written $k(\theta)$; (iv) if $\theta$ is regular, $k(\theta)\,g^i \not\equiv k(\theta) \pmod{g^d - 1}$ for
$0 < i < d$. (`…/InertiaEigenvalues/ExistsCuspidalCharacterOfRegularCharacterGLn.lean:78–81` for the field
size via `Module.card_eq_pow_finrank`, `:85–97` for (i), `:100–110` for (ii), `:111–122` for (iii),
`:123–130` for (iv).)

*Proof.* (i) $\theta_0$ is injective on nonzero elements and $\iota$ is injective. (ii) Evaluate at $\gamma$;
conversely every $u \in K^\times$ satisfies $u^{g^d - 1} = 1$. (iii) $\theta(\gamma)^{g^d - 1} = 1$, so
$\theta(\gamma) = \lambda(\gamma)^k$ for some $k$, and $\gamma$ generates. (iv) If $k g^i \equiv k$, then
$\theta^{g^i} = \lambda^{k g^i} = \lambda^k = \theta^{g^0}$, contradicting regularity at $(i, 0)$. $\square$

Condition (iv) uses only the comparisons with $j = 0$; because $\theta^{g^d} = \theta$ it is equivalent to
full regularity, that is, to "$k, kg, \dots, kg^{d-1}$ are distinct modulo $g^d - 1$", which is Green's
condition (Remark 13.4.4(2)).

**The inputs read at statement level.** The proofs below call the following archive theorems. Each
`GlobalTheory.T.*` statement is a one-line wrapper (`first | exact @…`) of the lemma named after it; we
have read the statements, the wrappers and the call sites, but not the proofs [Lean]. Whether each
proof establishes what its classical counterpart says is part of what remains [Open].

- (I1) A multiplicative $\theta_0 : \overline F \to \mathbb C$ injective on nonzero elements exists
  (`T.exists_teichmuller_map_algebraicClosure_finiteField`,
  `…/CharacterTheory/ExistsTeichmullerMapAlgebraicClosureFiniteFieldStatement.lean:7`; lemma
  `CuspGL.TeichEmb.exists_teichmuller`, `…/CharacterTheory/ExistsTeichmullerMapAlgebraicClosureFiniteField.lean:24`). Section 13.4.9 reads this Witt-vector production proof, its zero-extension and `ParamLabel` bridges, and how changing the embedding permutes labels.
- (I2) If $\dim V > 0$ and $s((X - 1)^j) = j$ for all $j$, then
  $\psi_s(V, 1) = \prod_{i \in [1, \dim V)}(1 - q^i)$ (`T.invariantSubspaceMobiusInverse_one_prod_Ico`,
  `…/CharacterTheory/InvariantSubspaceMobiusInverseOneProdIcoStatement.lean:6`; lemma `CuspGL.psi_one`,
  `…/CharacterTheory/InvariantSubspaceMobiusInverseOneProdIco.lean:74`). Section 13.4.10 reads its
  production proof, a count over the subspace lattice (Lemmas 13.26 and 13.27).
- (I3) For additive $s$, $\psi_s$ is primitive (`T.isPrimitiveEndClassFunction_invariantSubspaceMobiusInverse`,
  `…/CharacterTheory/IsPrimitiveEndClassFunctionInvariantSubspaceMobiStatement.lean:6`; lemma
  `CuspGL.isPrimitive_psi`, `…/CharacterTheory/IsPrimitiveEndClassFunctionInvariantSubspaceMobi.lean:188`),
  and for every $s$ it is invariant under transport by linear isomorphisms, in particular under
  conjugation (`T.invariantSubspaceMobiusInverseCharpoly_linearEquiv_conj`,
  `…/CharacterTheory/InvariantSubspaceMobiusInverseCharpolyLinearEquiStatement.lean:6`; lemma
  `CuspGL.psi_conj`, `…/CharacterTheory/InvariantSubspaceMobiusInverseCharpolyLinearEqui.lean:43`).
- (I4) The Gram identity, for $\dim V = d > 0$ and $\theta_0$ as in (I1):
  $\mathrm{ipGL}(\psi_{s_k}, s_l \circ \mathrm{charpoly}) = \lvert\mathrm{GL}_d(F)\rvert \cdot \#\{i < d : k q^i \equiv l \bmod q^d - 1\}$
  (`T.invertibleEndInnerProduct_rootPowerSum_mobius`,
  `…/CharacterTheory/InvertibleEndInnerProductRootPowerSumMobiusStatement.lean:7`; lemma
  `CuspGL.ipGL_psi_rootSum`, `…/CharacterTheory/InvertibleEndInnerProductRootPowerSumMobius.lean:30`).
- (I5) For additive $s$ and primitive $\varphi$,
  $\mathrm{ipGL}(\varphi, \psi_s) = \mathrm{ipGL}(\varphi, s \circ \mathrm{charpoly})$
  (`T.invertibleEndomorphismInnerProduct_primitive_mobiusInverse`,
  `…/CharacterTheory/InvertibleEndomorphismInnerProductPrimitiveMobiuStatement.lean:6`; lemma
  `CuspGL.PrimOrth.ipGL_psi_eq`, `…/CharacterTheory/InvertibleEndomorphismInnerProductPrimitiveMobiu.lean:92`);
  and for a primitive class function $\varphi$ and invertible $x$,
  $\lvert\mathrm{GL}_d(F)\rvert \cdot d \cdot \varphi(x) = \sum_{l < q^d - 1}\mathrm{ipGL}(\varphi, s_l \circ \mathrm{charpoly})\,\psi_{s_l}(x)$
  (`T.primitiveClassFunction_expansion_rootSums`,
  `…/CharacterTheory/PrimitiveClassFunctionExpansionRootSumsStatement.lean:7`; lemma
  `CuspGL.expand_primitive`, `…/CharacterTheory/PrimitiveClassFunctionExpansionRootSums.lean:156`).
- (I6) $x \mapsto s_k(\mathrm{charpoly}\,x)$ is a virtual character of $\mathrm{GL}_n(F)$ for all $n, k$
  (`T.rootPowerSum_charpoly_mem_virtualCharacters_GL`,
  `…/CharacterTheory/RootPowerSumCharpolyMemVirtualCharactersGLStatement.lean:7`; lemma
  `CuspGL.rootSum_charpoly_mem_virt`, `…/CharacterTheory/RootPowerSumCharpolyMemVirtualCharactersGL.lean:213`,
  whose file imports a Brauer-type induction package (`OneMemClosureInducedCentralByPrimePower`,
  `IsCharacterBrauerLiftAbelianByPrimePower`), elementary symmetric functions of the roots
  (`IsCharacterEsymmRootsCharpoly`) and Newton's identities (`MultisetPowerSumNewtonIdentity`)). This is a
  special case of Green's Theorem 1. Section 13.4.5 reads the production proof and its Brauer-type induction supplier.
- (I7) Parabolic induction preserves virtual characters (`ParabVirt.parab_virt`,
  `…/CharacterTheory/ParabolicInductionTrivialPreservesVirtualCharact.lean:193`): if $\Phi$ is invariant under
  transport by linear isomorphisms and $x \mapsto \Phi(F^a, x)$ is virtual on $\mathrm{GL}_a(F)$, then
  $x \mapsto \sum_{W\ x\text{-invariant},\ \dim W = a}\Phi(W, x|_W)$ is virtual on $\mathrm{GL}_n(F)$. See §13.4.7 for its proof and use in the subtraction.
- (I8) A virtual character of norm one is $\pm$ an irreducible character, and a character of norm one is
  irreducible of positive degree (`T.irreducible_of_virtualCharacter_norm_one`,
  `…/CharacterTheory/IrreducibleOfVirtualCharacterNormOneStatement.lean:7`; lemma `BI.irr_of_norm_one`,
  `…/CharacterTheory/IrreducibleOfVirtualCharacterNormOne.lean:57`); $\overline{\chi(x)} = \chi(x^{-1})$ for
  virtual $\chi$ (`T.star_virtualCharacter_eq_apply_inv`,
  `…/CharacterTheory/StarVirtualCharacterEqApplyInvStatement.lean:7`; lemma `CuspGL.star_virt_eq_inv`,
  `…/CharacterTheory/StarVirtualCharacterEqApplyInv.lean:10`); the bookkeeping identity that rewrites
  $\mathrm{ipGL}$ as a sum over $\mathrm{GL}_d(F)$ (`T.generalLinearFunctionExtendZeroEnd_properties`,
  `…/CharacterTheory/GeneralLinearFunctionExtendZeroEndPropertiesStatement.lean:7`; lemma
  `CuspGL.extZero_spec`, `…/CharacterTheory/GeneralLinearFunctionExtendZeroEndProperties.lean:87`); and
  Mathlib's criterion `FDRep.simple_iff_char_is_norm_one`
  (`Mathlib/RepresentationTheory/FinGroupCharZero.lean:121` at the pinned commit): for a finite group $G$
  and an algebraically closed field of characteristic $0$, a finite-dimensional representation $V$ is
  simple if and only if $\sum_{g \in G}\chi_V(g)\chi_V(g^{-1}) = \lvert G\rvert$. Section 13.4.10 reads the
  production proofs of these four statements (Lemmas 13.28–13.30 and Theorem 13.31).
- (I9) (exhaustion only) A finite set of distinct multisets of cuspidal characters of total degree $n$ has at
  most $g^n - g^{n-1}$ elements (`T.card_cuspidal_multisets_total_degree_le`,
  `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardCuspidalMultisetsTotalDegreeLeStatement.lean:8`).
  We read its assembly `CuspMultisetCount.card_le` (`…/InertiaEigenvalues/CardCuspidalMultisetsTotalDegreeLe.lean:30–61`):
  each multiset is sent to an irreducible constituent of its Harish-Chandra induction with a nonzero
  Whittaker functional, distinct multisets give distinct constituents, and there are at most
  $g^n - g^{n-1}$ such generic irreducible characters. See Theorem 13.17 and its three preceding lemmas for the production proof and its named inputs.

**Proposition 13.6 (the existence supplier `exists_cusp_of_regular`).** [Lean, read], conditional on
(I1)–(I8). Let $g$ be prime, $d > 0$ and $K$ a field with an $\mathbb F_g$-algebra structure and
$[K : \mathbb F_g] = d$. For $\theta : K^\times \to \mathbb C^\times$ put
$\tau_\theta(x) := (-1)^{d-1}\,\psi_{s_{k(\theta)}}(\mathbb F_g^d, x)$ for $x \in \mathrm{GL}_d(\mathbb F_g)$, with
$k(\theta)$ as in Lemma 13.5 (`…/InertiaEigenvalues/ExistsCuspidalCharacterOfRegularCharacterGLn.lean:133–134`). Then for every
regular $\theta$:

1. `IsCusp τ_θ`: $\tau_\theta$ is the character of a simple finite-dimensional complex representation, and
   `res a (d-a) τ_θ 1 1 = 0` for $0 < a < d$;
2. $\tau_\theta(1) = \prod_{i=1}^{d-1}(g^i - 1)$;
3. if $\mathrm{charpoly}\,y$ is irreducible and $z \in K^\times$ is one of its roots, then
   $\tau_\theta(y) = (-1)^{d-1}\sum_{i<d}\theta(z^{g^i})$;

and for regular $\theta, \theta'$:

4. $\tau_\theta = \tau_{\theta'}$ if and only if $\theta' = \theta^{g^i}$ for some $i < d$.

These are the first conjuncts of `GreenRegularCharacters` (`…/GaloisCohomology₂/GreenRegularCharacters.lean:13–20`),
everything except exhaustion.

*Proof.* Write $k = k(\theta)$, $\psi_k := \psi_{s_k}(\mathbb F_g^d, \cdot)$ and $G = \mathrm{GL}_d(\mathbb F_g)$.

*Step 1 ($\psi_k$ is a virtual character;*
`src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterCuspidalRootSumRegular.lean:55–88`*).*
Strong induction on $d$. Sorting the proper invariant subspaces by their dimension $a < d$ (helper
`finsum_proper_invariant_eq_sum_range_finrank`, `:19–52`),
$\psi_k(x) = s_k(\mathrm{charpoly}\,x) - \sum_{a<d}\sum_{W\ x\text{-invariant},\ \dim W = a}\psi_k(W, x|_W)$.
The first term is virtual by (I6). For each $a$ the inner sum is virtual by (I7), applied to
$\Phi = \psi_{s_k}$ (invariant under transport of structure by (I3), `:63–68`) and the induction
hypothesis on $\mathrm{GL}_a$. The proof term is `sub_mem (rootSum_charpoly_mem_virt …) (sum_mem … parab_virt …)`
(`:84–88`).

*Step 2 (norm; `:101–118`).* By (I3) $\psi_k$ is primitive, so by (I5)
$\mathrm{ipGL}(\psi_k, \psi_k) = \mathrm{ipGL}(\psi_k, s_k \circ \mathrm{charpoly})$, which by (I4) is
$\lvert G\rvert \cdot \#\{i < d : k g^i \equiv k\}$ (`:105–107`). Lemma 13.5(iv) makes the set $\{0\}$, so
$\sum_{x \in G}\lvert\psi_k(x)\rvert^2 = \lvert G\rvert$.

*Step 3 (sign; `:119–184`).* $\chi := (-1)^{d-1}\psi_k$ is virtual (Step 1), satisfies
$\sum_x \lvert\chi(x)\rvert^2 = \lvert G\rvert$ by Step 2 and the bookkeeping identity of (I8) (`:134–143`), and
$\chi(1) = \prod_{i=1}^{d-1}(g^i - 1) > 0$ by (I2) and Lemma 13.4(1) (`:145–165`). By (I8) $\chi$ or $-\chi$ is
an irreducible character. If $-\chi$ were, (I8) would give a natural number $n > 0$ with $-\chi(1) = n$,
that is $n + \prod(g^i - 1) = 0$ in $\mathbb N$, which is impossible (`:173–184`). So $\chi$ is the character of
some $\rho : G \to \mathrm{GL}_n(\mathbb C)$ (Theorem 13.31(B) in §13.4.10 gives the complete argument). This is `isChar_psi_rootSum_of_regular` (`:92–184`; statement
wrapper `T.isCharacter_cuspidal_rootSum_regular`,
`…/CharacterTheory/IsCharacterCuspidalRootSumRegularStatement.lean:7–8`).

*Step 4 (`IsCusp`;*
`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:18–48`*).*
Irreducibility (`:25–38`): the representation `FDRep.of ρ` has character $\tau_\theta$; by Mathlib's
criterion (I8) it is simple if and only if $\sum_x \tau_\theta(x)\tau_\theta(x^{-1}) = \lvert G\rvert$; since
$\overline{\tau_\theta(x)} = \tau_\theta(x^{-1})$ for virtual characters (I8) and $((-1)^{d-1})^2 = 1$, this is
Step 2, rewritten as a sum over $G$ by the bookkeeping identity of (I8) (Theorem 13.31(B)(4)). Jacquet vanishing
(`:39–48`): by (I3) and Lemma 13.4(4), $\sum_{u \in U_{a,d-a}}\psi_k(u) = 0$, and
`GreenExists.mem_grUnipBlock_iff`
(`…/InertiaEigenvalues/CuspidalCharExistsOfGreen.lean:17–58`) identifies $U_{a,d-a}$ with the matrices summed
in `res a (d-a) τ_θ 1 1`. This step uses no regularity: every $\psi_s$ with $s$ additive is primitive.

*Step 5 (degree; `…/InertiaEigenvalues/ExistsCuspidalCharacterOfRegularCharacterGLn.lean:137–142`).* (I2) with
Lemma 13.4(1) gives $\psi_k(1) = \prod_{i\in[1,d)}(1 - g^i)$; multiply by $(-1)^{d-1} = \prod_{i \in [1,d)}(-1)$.

*Step 6 (elliptic values; `:143–157`).* If $\mathrm{charpoly}\,y$ is irreducible, Lemma 13.4(2) (through its
statement wrapper `T.invariantSubspaceMobiusInverseCharpoly_of_irreducible`, `:145`) gives
$\psi_k(y) = s_k(\mathrm{charpoly}\,y) = \sum_\alpha\theta_0(\alpha)^k$; by Lemma 13.4(3) applied to $\iota(z)$
(`:152`) the roots are $\iota(z)^{g^i}$ for $i < d$; and $\theta_0(\iota(z)^{g^i})^k = \lambda(z^{g^i})^k = \theta(z^{g^i})$.

*Step 7 (orbit equivalence; `:158–225`).* ($\Rightarrow$) If $\tau_\theta = \tau_{\theta'}$, cancelling the sign
gives $\psi_k = \psi_{k'}$ on $G$, where $k' = k(\theta')$. Pair both sides with $s_{k'} \circ \mathrm{charpoly}$ and
use (I4): $\#\{i < d : k g^i \equiv k'\} = \#\{i < d : k' g^i \equiv k'\} \ge 1$ (the term $i = 0$). So
$k g^i \equiv k' \pmod{g^d - 1}$ for some $i < d$, and $\theta' = \lambda^{k g^i} = \theta^{g^i}$ by Lemma 13.5(ii)
(`:184–205`). ($\Leftarrow$) If $\theta' = \theta^{g^i}$, then $k' \equiv k g^i$, and for every $l$ the sets
$\{i' < d : k' g^{i'} \equiv l\}$ and $\{i' < d : k g^{i'} \equiv l\}$ have the same size, because
$i' \mapsto (i' + i) \bmod d$ carries one onto the other (`pow_modEq_pow_mod`, `filter_modEq_congr`,
`card_filter_le_shift`, `card_filter_shift`, `:21–59`). So $\psi_k$ and $\psi_{k'}$ have the same Gram
coefficients against every $s_l$. Both are primitive class functions (I3), and in the expansion (I5) the
right-hand side depends on the function only through these coefficients; hence
$\lvert G\rvert\, d\, \psi_k(x) = \lvert G\rvert\, d\, \psi_{k'}(x)$ for invertible $x$ (`:206–225`). $\square$

**Lemma 13.7 (an injective labelling for the count).** [Lean, read] With $g, d, K$ as above there is a map
$c$ from $\mathbb F_g[X]$ to the characters of $K^\times$ such that $c(P)$ is regular whenever
`IsPrimeLab d P`, and $c(P') = c(P)^{g^i}$ with $i < d$ forces $P = P'$ for such $P, P'$
(`PrimeLabOrbit.primeLab_to_regularChar`,
`src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonicIrreducibleInjectRegularCharacterOrbits.lean:125–151`,
helpers `:12–124`).

*Proof.* Fix an isomorphism $e : K^\times \cong \mathrm{Hom}(K^\times, \mathbb C^\times)$ (Mathlib's
`CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity`, `:131`; it exists because $K^\times$ is a finite
commutative group and $\mathbb C$ contains all roots of unity). For `IsPrimeLab d P` the field
$\mathbb F_g[X]/(P)$ has $g^d$ elements, so it is isomorphic to $K$ and $P$ has a root $u \in K^\times$
(`exists_unit_root`, `:81–101`); set $c(P) := e(u)$. Its conjugates $u^{g^i}$, $i < d$, are distinct, since
$u^{g^m} = u$ with $0 < m$ makes $P \mid X^{g^m} - X$ and forces $d \le m$ (`le_of_dvd`, `orbit_regular`,
`:60–75`, `:103–124`); as $e$ is a group isomorphism, $c(P)$ is regular. If $c(P') = c(P)^{g^i}$ then the
root $u'$ of $P'$ equals $u^{g^i}$, a root of $P$, so $P = \mathrm{minpoly}(u') = P'$. $\square$

The isomorphism $e$ is not canonical; these labels serve only the count below. The canonical labelling by
roots and the Teichmüller datum of `LabelDatum` is made afterwards by `green_of_regular` (Proposition 13.1).

**Proposition 13.8 (the direct consumer `greenRegularCharacters_holds`: exhaustion by counting).**
[Lean, read], conditional on Proposition 13.6 and (I9). `GlobalTheory.Published.GreenRegularCharacters`
holds: for every prime $g$, every $d > 0$ and every $K$ as above, the $\tau$ of Proposition 13.6 also has
the property that every $\chi : \mathrm{GL}_d(\mathbb F_g) \to \mathbb C$ with `IsCusp χ` equals $\tau_\theta$ for
some regular $\theta$. Citations are to
`src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GreenCuspidalCharsByRegularCharsProof.lean`.

*Proof.* *Step 1 (labels in every degree; `family`, `:23–33`, and `:141–159`).* For each $e > 0$ choose a
field $K_e$ of degree $e$ (the given $K$ if $e = d$, `GaloisField g e` otherwise), take $\tau^{(e)}$ from
Proposition 13.6 for $K_e$ (`:139`, `:156`) and $c$ from Lemma 13.7 (through its statement wrapper
`T.monicIrreducible_inject_regularCharacterOrbits`, `:30`), and set $L_e(P) := \tau^{(e)}(c(P))$. When
`IsPrimeLab e P`, $L_e(P)$ is cuspidal and equals some $\tau^{(e)}_\theta$ with $\theta$ regular; and
$L_e(P) = L_e(P')$ forces $c(P') = c(P)^{g^i}$ (Proposition 13.6(4)) and then $P = P'$ (Lemma 13.7). For
$e = 0$ no polynomial qualifies (`isPrimeLab_pos`, `:18–21`).

*Step 2 (the count; `count`, `:56–131`).* Suppose $\chi$ is cuspidal on $\mathrm{GL}_d(\mathbb F_g)$ and differs
from every $L_d(P)$. Let $T$ be the set of monic $f$ of degree $d$ with $f(0) \neq 0$. Then
$\lvert T\rvert = g^d - g^{d-1}$ (`:71–72`): the $g^d$ monic polynomials of degree $d$ minus the $g^{d-1}$ of
the form $X h$ (statement `T.ncard_monic_natDegree_coeff_zero_ne_zero`, proved by
`GrPolys.card_monic_coeff_zero_ne_zero`,
`…/InertiaEigenvalues/NcardMonicNatDegreeCoeffZeroNeZero.lean:8–63`). Each monic irreducible factor $P$ of
$f \in T$ has $P(0) \neq 0$, so satisfies `IsPrimeLab` (`factor_lab`,
`…/InertiaEigenvalues/GreenCuspidalCharsByRegularCharsProof.lean:35–46`), and the factors multiply back
to $f$ (`prod_factors`, `:48–54`). Send $f$ to the multiset $F(f)$ of pairs $\langle \deg P, L_{\deg P}(P)\rangle$
over its factors. $F$ is injective on $T$: map each pair back through the inverse of
$P \mapsto \langle\deg P, L(P)\rangle$ and multiply (`:62–83`). The singleton $\{\langle d, \chi\rangle\}$ is not
of the form $F(f)$, for otherwise $f$ would have a single factor $P$ of degree $d$ with $L_d(P) = \chi$
(`:84–103`). So $\{\{\langle d, \chi\rangle\}\} \cup F(T)$ consists of $g^d - g^{d-1} + 1$ distinct multisets of
cuspidal characters of total degree $d$ (`:104–130`), contradicting (I9) (`:125, 131`).

*Step 3 (`:160–168`).* If no regular $\theta$ had $\chi = \tau_\theta$, then $\chi \neq L_d(P)$ for every
$P$ (each $L_d(P)$ is some $\tau_\theta$), and Step 2 gives a contradiction. $\square$

In Example 13.3 ($g = 3$, $d = 2$) the count reads as follows. $T$ has $3^2 - 3 = 6$ elements: the three
irreducible labels give the singletons $\{\langle 2, \tau\rangle\}$ for the three cuspidal characters
$\tau_1, \tau_2, \tau_5$, and the three products $(X - a)(X - b)$ with $a, b \in \mathbb F_3^\times$ give the
three multisets of two characters of $\mathrm{GL}_1(\mathbb F_3) = \mathbb F_3^\times$. A fourth cuspidal
character of $\mathrm{GL}_2(\mathbb F_3)$ would give a seventh multiset, against the bound $6$ of (I9).

Together with Proposition 13.1, Propositions 13.6 and 13.8 give the whole Green node `P16` on the main path,
with its two hard inputs isolated: virtuality of $s_k \circ \mathrm{charpoly}$ (I6) and the count of
cuspidal multisets (I9).

**Remarks 13.4.4.**

1. *Green's Theorem 1 and Brauer.* [Green1955, pp. 403–404, Theorem 1] states: if $x \mapsto R(x)$ is a
   representation of a finite group by nonsingular $n \times n$ matrices over a finite field $\mathfrak F^\ast$
   that contains the latent roots $\xi_1(x), \dots, \xi_n(x)$ of every $R(x)$, if $\theta : a \mapsto a_\theta$ is
   any homomorphism of the multiplicative group of $\mathfrak F^\ast$ into that of $\mathbb C$, and if $S$ is a
   symmetric polynomial with rational integer coefficients, then $x \mapsto S(\xi_1(x)_\theta, \dots, \xi_n(x)_\theta)$
   is a character. Green's "character" allows virtual characters (p. 437: "the degree of a character
   $\chi$ of $\mathfrak G$ (even if $\chi$ is not a proper character)"), and his proof rests on Brauer's
   characterisation of characters (p. 403, and §3, pp. 413–415). Input (I6) is the case $R$ = the natural
   representation of $\mathrm{GL}_n(F)$, $S$ = the power sum $t_1^k + \dots + t_n^k$, and the archive's proof
   file also imports a Brauer-type induction package. Green fixes $\theta$ as an isomorphism of the
   multiplicative group of $\mathfrak F^\ast = \mathrm{GF}(q^{n!})$ into that of $\mathbb C$ (p. 415); the
   archive's $\theta_0$ is a multiplicative map on the whole algebraic closure, injective on nonzero elements.
2. *Normalization.* Green's $J_d(k) = I_d^k[1]$ has degree $J_d(k)(1) = \varphi_{d-1}(q)$ (p. 437), where
   $\varphi_r(t) = (1 - t)(1 - t^2)\cdots(1 - t^r)$ (Definition 2.2, p. 409). It vanishes off the primary
   classes, and on a primary class $(f^\lambda)$ it equals
   $k(\lambda, q^{d(f)})\{\theta^k(\gamma) + \theta^{qk}(\gamma) + \cdots + \theta^{q^{d(f)-1}k}(\gamma)\}$ for a root
   $\gamma$ of $f$ (p. 431). The degree of $I_s^k[\lambda]$ has the sign of $(-1)^{(s-1)v}$ (Lemma 7.5, p. 438),
   and $\lVert I_s^k[\lambda]\rVert = 1$ if $k, kq, \dots, kq^{s-1}$ are $s$ distinct residues modulo $q^s - 1$
   (Lemma 7.6, p. 438). The archive's $\psi_{s_k}$ has the same degree $\varphi_{d-1}(q)$ (input (I2)), and on
   elements with irreducible characteristic polynomial its value is the root sum
   $\theta^k(\gamma) + \theta^{qk}(\gamma) + \cdots + \theta^{q^{d-1}k}(\gamma)$ that appears in Green's display.
   The factor $(-1)^{d-1}$ in $\tau_\theta$ is the sign that makes the degree $\prod(q^i - 1)$ positive, and the
   archive's regularity hypothesis is Green's condition of Lemma 7.6 (Lemma 13.5). For $d = 2$ the two
   functions agree on every class [Expository]. Green writes a uniform function on $\mathrm{GL}_2$ through
   two principal parts, $U(c_1) = (q + 1)U'(\alpha, \alpha)/2 + (1 - q)U''(\alpha)/2$,
   $U(c_2) = U'(\alpha, \alpha)/2 + U''(\alpha)/2$, $U(c_3) = U'(\alpha, \beta)$, $U(c_4) = U''(\eta)$ on the
   scalar, Jordan, split and elliptic classes (p. 404). By Example (ii) (pp. 430–431) the principal parts
   of $J_2(k)$ are $0$ for the partition $\{1^2\}$ and $T_{2,1}(k : \eta) = \theta^k(\eta) + \theta^{qk}(\eta)$ for the
   partition $\{2\}$. Reading these as $U'$ and $U''$ (Green's footnote on p. 404 says the general notation
   of Definition 4.12 differs slightly; we did not read Definition 4.12), $J_2(k)$ takes the values
   $(1 - q)\theta^k(\alpha)$, $\theta^k(\alpha)$, $0$, $\theta^k(\eta) + \theta^{qk}(\eta)$, and its degree $1 - q$ agrees with
   p. 437. The recursion of Example 13.3(2), run over $\mathbb F_q$ (a scalar matrix has $q + 1$ invariant
   lines), gives the same four values for $\psi_{s_k}$. For $d \ge 3$, whether $\psi_{s_k}$ agrees with
   $J_d(k)$ off the elliptic classes is neither stated nor needed in the archive, and we leave it [Open].
3. *Field and characteristic.* Green works over $\mathrm{GF}(q)$ for every prime power $q$ (§1, p. 405). The
   archive's general layer (Definition 13.3 and inputs (I2)–(I8)) is stated for every finite field $F$ with
   $q = $ `Nat.card F` (for example `…/CharacterTheory/IsCharacterCuspidalRootSumRegularStatement.lean:7`). The
   restriction to prime fields $\mathbb F_g = \mathbb Z/g\mathbb Z$ enters only when Proposition 13.6
   instantiates $F := \mathbb Z/g\mathbb Z$, as the statement of `GreenRegularCharacters` and
   `Gn g n = GL (Fin n) (ZMod g)` (`…/NonGaloisDescent/LabelDatum.lean:11`) require. No further condition on
   $g$ is used on this path; the hypothesis $5 \le p$ of `isCuspOf_cuspOn_of_green`
   (`…/DivisorProofs/GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:154`), a theorem in the same file as
   `isCusp_psi`, belongs to a different statement. The community statement-fidelity table classifies
   `GreenRegularCharacters` as a special case, "Green's cuspidal characters of GL_d(𝔽_q), only for q = p
   prime" (`LUMI doc 07`, review row R2 #14, an AI statement reading that the page marks as not checked
   against the sources; copy of 2026-11-23, see `sources/SOURCES.md`) [Community]; the reading above shows
   where that restriction enters.
4. *What the route avoids, and where the difficulty went.* In the files read, neither Deligne–Lusztig
   induction nor Green's $S$-functions and degeneracy rule appear. Cuspidality comes from the Möbius
   inversion (I3), irreducibility from a norm computation (I4)–(I5) plus virtuality (I6)–(I7), and
   exhaustion from counting (I9). Section 13.4.5 reads the supply of (I6) conditional on its named lifting inputs, Section 13.4.8 reads the (I9) producers, and Section 13.4.9 reads (I1) and its label-transport bridges at their stated conditional depths.
5. *Other readers of the producer.* Besides the two main-path read sites of the Motivation,
   `PM.greenRegularCharacters` is called directly in the partial local Langlands construction (`nameLaws`,
   `src/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/NameLaws.lean:81`,
   Chapter 12). The bundle `UnitaryGroupThirdPlaceHypotheses` also carries `greenCuspidal : GreenCuspidal`,
   filled by a separate proof `PositivityTheory.Stage1.PM.greenCuspidal`
   (`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:397–398, 668`).
   Both production chains and their actual downstream consumers are read in [§13.4.12](#13412-naming-laws-pmgreencuspidal-and-label-well-definedness-across-consumers) [Lean, read].

**Table 13.4.4 (source-to-text map).**

| Archive declaration | File:line (`lean/`) | Used in | Level |
|---|---|---|---|
| `green_regular_characters_of_literature`, `published_results_eigen`, field `greenRegularCharacters`, `every_character_of_literature_of_vWin` | `…/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:399–400, 666, 694, 810–813` | Motivation | [Lean, read] |
| `every_character_of_theta_integrals_local_matching` (read of `P.greenRegularCharacters`) | `…/ThirdPlaceSeries/SiegelEisensteinSecondTermHypotheses.lean:69–73` | Motivation | [Lean, read] |
| `topCovolSlim2_use_alt_alt` (read of `greenRegularCharacters_holds` in the argument `hX`) | `…/ThirdPlaceSeries/TopCovolSlim2Use.lean:16–18`; call at `…/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:812` | Motivation | [Lean, read] |
| `PM.greenRegularCharacters`, `greenCuspidalCharsByRegularChars_proof`, `exists_cuspidalCharacter_of_regularCharacter_GLn` | `…/StandardTheoremStatements/GreenRegularCharacters.lean:5–6`; `…/InertiaEigenvalues/GreenCuspidalCharsByRegularCharsProofStatement.lean:8–9`; `…/ExistsCuspidalCharacterOfRegularCharacterGLnStatement.lean:8–9` | Motivation | [Lean, read] |
| `psi`, `psi_eq`, `rootSum`, `IsAdditive`, `IsPrimitive`, `nilRad`, `ipGL`, `glCard`; `BI.IsChar`, `BI.Virt` | `…/CommutativeAlgebra/InvariantSubspaceMobiusInverseRecEqOfFinrankLt.lean:11–93`; `…/CommutativeAlgebra/AbByPOfComm.lean:5–12` | Definition 13.3 | [Lean, read] |
| `rootSum_isAdditive_and_pow_X_sub_one`, `psi_of_irreducible_charpoly`, `GreenExists.rootsBar_eq`, `IsPrimitive.finsum_unipotentRadical_eq_zero` | `…/CharacterTheory/RootPowerSumCharacterAdditiveAndXSubOnePow.lean:9–20`; `…/InvariantSubspaceMobiusInverseCharpolyOfIrreduci.lean:7–56`; `…/InertiaEigenvalues/CuspidalCharExistsOfGreen.lean:17–94`; `…/CharacterTheory/FinsumUnipotentRadicalEqZero.lean:10–26` | Lemma 13.4 | [Lean, read] |
| `GreenRegular.exists_cusp_of_regular` and shift lemmas | `…/InertiaEigenvalues/ExistsCuspidalCharacterOfRegularCharacterGLn.lean:21–225` | Lemma 13.5, Proposition 13.6 | [Lean, read] |
| `CuspGL.isChar_psi_rootSum_of_regular` (with `psi_rootSum_charpoly_mem_virt`) | `…/CharacterTheory/IsCharacterCuspidalRootSumRegular.lean:19–184` | Proposition 13.6, Steps 1–3 | [Lean, read] |
| `ParamLabel.isCusp_psi` | `…/DivisorProofs/GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:18–48` | Proposition 13.6, Step 4 | [Lean, read] |
| `PrimeLabOrbit.primeLab_to_regularChar` | `…/InertiaEigenvalues/MonicIrreducibleInjectRegularCharacterOrbits.lean:12–151` | Lemma 13.7 | [Lean, read] |
| `greenRegularCharacters_holds`, `family`, `factor_lab`, `prod_factors`, `count`; `GrPolys.card_monic_coeff_zero_ne_zero` | `…/InertiaEigenvalues/GreenCuspidalCharsByRegularCharsProof.lean:18–168`; `…/NcardMonicNatDegreeCoeffZeroNeZero.lean:8–63` | Proposition 13.8 | [Lean, read] |
| inputs (I2)–(I3) and (I8) (with (I1), (I4)–(I5), and (I7) read conditionally in §§13.4.9, 13.4.6, and 13.4.7, and (I2) and (I8) read in §13.4.10): `T.*` statement wrappers and the `CuspGL`/`BI`/`ParabVirt` lemmas they name | files listed with (I1)–(I8) before Proposition 13.6 | Propositions 13.6 and 13.8 | [Lean] statement; for (I2) and (I8) see Table 13.4.10; other unread deeper proofs [Open] |
| `FDRep.simple_iff_char_is_norm_one` (Mathlib) | `Mathlib/RepresentationTheory/FinGroupCharZero.lean:121` (commit `0df444a`) | Proposition 13.6, Step 4 | [Lean] (Mathlib; statement and proof read in §13.4.10) |

---

### 13.4.5 Why lifted power sums are virtual characters

**Motivation.** Lifting the eigenvalues of a finite-field matrix to complex roots of unity and adding their powers gives a class function. In (I6) we need its coefficients in the irreducible-character basis to be integers, so that we can subtract virtual characters in the Möbius recursion.

**Example 13.9 (positive degree and a negative multiplicity).** Let $G=\mathrm{GL}_2(\mathbb F_3)$ and let $S_4(g)$ be the sum of fourth powers of its two lifted eigenvalues under an injective multiplicative lift. The action on the four lines of $\mathbb F_3^2$ identifies $\mathrm{PGL}_2(\mathbb F_3)$ with $\mathfrak S_4$. A matrix fixing every line is scalar, and the quotient has order $(9-1)(9-3)/2=24$.

For split characteristic polynomials the fourth powers both equal $1$. Scalars act trivially, nonscalar repeated-root matrices act projectively with order three, and distinct roots in $\mathbb F_3$ give two fixed lines and a transposition. For an irreducible polynomial the roots are $z^a,z^{3a}$ with $z$ a generator of $\mathbb F_9^\times$ and $a\notin\{0,4\}$ modulo $8$. Since the lift of $z$ has order eight, both fourth powers equal $(-1)^a$. Multiplication by $z^a$ on $\mathbb F_9$ fixes no line and has projective order equal to the order of $a$ modulo four. Even $a$ gives a double transposition and odd $a$ a four-cycle.

Let $T$ be the character of the sum-zero subspace of the complex permutation representation on the lines, and let $\epsilon$ be the sign of the action.

| Cycle type | $1^4$ | $2\,1^2$ | $2^2$ | $3\,1$ | $4$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Class size in $\mathfrak S_4$ | 1 | 6 | 3 | 8 | 6 |
| $S_4$ | 2 | 2 | 2 | 2 | $-2$ |
| $T$ (fixed lines minus one) | 3 | 1 | $-1$ | 0 | $-1$ |
| $\epsilon$ | 1 | $-1$ | 1 | 1 | $-1$ |

Thus $S_4=1+\epsilon+T-\epsilon T$. The norm squared of $T$ is $(9+6+3+0+6)/24=1$. Hence $T$ and its sign twist are irreducible and they differ on a transposition. Pullback along the surjection preserves irreducibility and distinctness. Both have degree three, so they are distinct from the two displayed linear characters. The coefficient $-1$ of $\epsilon T$ precludes a genuine character even though $S_4(1)=2$.

**Definition 13.4.** For a finite group $G$ let $R(G)$ be the additive subgroup of complex functions generated by genuine representation characters. Complete reducibility and character orthogonality identify it with the integer span of the irreducible characters. Tensor products give pointwise multiplication, and restriction, pullback along a group homomorphism, and induction preserve virtuality by the corresponding operations on representations. Call $E\le G$ *admissible* here if $E/Z(E)$ is an $\ell$-group for some prime $\ell$. Equivalently, for a single prime $\ell$ each $y\in E$ has an $\ell$-power $y^{\ell^j}$ in the center. The archive's `AbByP` replaces the center by an abelian normal subgroup. Admissibility implies `AbByP`, which passes to subgroups by intersection with the chosen normal subgroup.

**Lemma 13.10 (induction and the unit).** Let $A$ consist of the functions $\operatorname{Ind}_E^G v$ with $E$ admissible and $v\in R(E)$. Then $1$ belongs to the integer span of $A$. Consequently a class function $\chi$ belongs to $R(G)$ if its restrictions to all admissible subgroups are virtual.

*Proof.* First construct an integer-valued witness for each $x\in G$ and prime $\ell$. Write $x=cu=uc$ with $c,u$ powers of $x$, the order $m$ of $c$ prime to $\ell$ and the order of $u$ an $\ell$-power. Such powers follow from the Chinese remainder theorem in $\langle x\rangle$. Put $Z=C_G(c)$ and choose a Sylow $\ell$-subgroup $P$ of $Z$ containing $u$. Then $E=\langle c\rangle\times P$ is admissible. Choose an integer $a\equiv 1$ modulo $m$ and $a\equiv 0$ modulo $|P|$. On $E$, $e\mapsto e^a$ is projection onto $\langle c\rangle$. Choose a primitive $m$th root $\zeta$ and the linear character $\lambda$ sending $c$ to $\zeta$ and trivial on $P$. The geometric sum $\sum_{j=0}^{m-1}\zeta^{-j}\lambda(e)^j$ equals $m$ if $e^a=c$ and zero otherwise. By the induction formula, the function $f=\sum_j\zeta^{-j}\operatorname{Ind}_E^G(\lambda^j)$ has value $|D_g|/|P|$ at $g$, where
$$D_g=\{t\in G:t^{-1}gt\in E,\ (t^{-1}gt)^a=c\}.$$
Indeed the sum over $t$ has normalization $1/|E|=1/(m|P|)$. Right multiplication by $P$ preserves $D_g$ since $P$ centralizes $c$, so $f(g)$ is an integer. At $g=x$, the power condition forces $t\in Z$ because $x^a=c$. The remaining condition is $t^{-1}ut\in P$. Thus $f(x)$ counts fixed cosets for $\langle u\rangle$ on $Z/P$, and is congruent to $[Z:P]$ modulo $\ell$ by orbit sizes. This is nonzero modulo $\ell$. The coefficients of $f$ in the displayed induced sum are algebraic integers.

Now for any class function $\phi$,
$$\operatorname{Ind}_E^G(v)\phi=\operatorname{Ind}_E^G(v\,\phi|_E).$$
Every contributing term in the induction sum evaluates $\phi$ on a conjugate of $g$, so the common factor $\phi(g)$ can be taken out. In particular $A$ is multiplicatively closed. Let $J$ be its span over the complex algebraic integers and $B=J\cap\mathbb Z^G$. Both are closed under pointwise multiplication. The value subgroup $B(x)\le\mathbb Z$ is all of $\mathbb Z$ since the witnesses show that no prime divides its generator. Choose $f_x\in B$ with $f_x(x)=1$. The expression $1-\prod_{x\in G}(1-f_x)$ lies in $B$ by induction, starting with zero and changing the current expression $b$ to $b+f_x-bf_x$. The product vanishes at each point, so $1\in J$.

Write $1=\sum_i r_i a_i$ with $r_i$ algebraic integers and $a_i\in A$. In the additive group $M$ generated by $1$ and the $r_i$, the quotient $M/\mathbb Z$ is torsion-free because a rational algebraic integer is an integer. It is finitely generated, hence free. Lifting a basis furnishes an additive retraction $M\to\mathbb Z$ fixing $1$. Let $c_i\in\mathbb Z$ be the images of $r_i$. Put $b=\sum_i c_i a_i-1$. Since $b,a_i,1$ are virtual, $m_i=\langle a_i,b\rangle$ and $d=\langle 1,b\rangle$ are integers. The inner product is linear in its first argument. Pairing the original relation with $b$ gives $\sum_i r_i m_i=d$. Retraction gives $\sum_i c_i m_i=d$, whence $\langle b,b\rangle=0$ and $b=0$. This proves $1=\sum_i c_i a_i$ in the integer span. Multiplying this relation by $\chi$ shows $\chi\in R(G)$ since each term $a_i\chi$ is virtual by the projection formula and the restriction hypothesis. $\square$

**Proposition 13.11 (the virtuality input (I6)).** Let $F$ be a finite field of characteristic $p$, let $n,k\ge 0$, and let $\theta:\overline F\to\mathbb C$ be a multiplicative monoid homomorphism injective on nonzero elements. For $g\in\mathrm{GL}_n(F)$ put $S_k(g)=\sum_\alpha\theta(\alpha)^k$, summing over the roots of the characteristic polynomial in $\overline F$ with multiplicity. Then $S_k\in R(\mathrm{GL}_n(F))$; the proof below reduces this to two named inputs, both proved at local R3 in [§13.4.5.1](#13451-monomial-bases-for-abbyp-groups-and-the-trace-comparison).

1. **Monomial basis.** Over an algebraically closed field $K$, every finite-dimensional representation of a finite `AbByP` group $H$ with $|H|\ne 0$ in $K$ has a basis which each group element permutes up to scalar. This is `CuspGL.exists_monomial_basis_of_abByP` ([Lean, read], Theorem 13.4.5.5 in [§13.4.5.1](#13451-monomial-bases-for-abbyp-groups-and-the-trace-comparison)).
2. **Trace comparison.** For a monomial matrix $M$ over $K$, form $M_\theta$ by lifting its nonzero entries, where $\theta:K\to\mathbb C$ satisfies the same multiplicativity and injectivity assumptions. If $M^N=M_\theta^N=1$ and $N\ne 0$ in $K$, then $\operatorname{tr}(M_\theta)$ equals the sum of lifted eigenvalues of $M$, with multiplicity. This is `MonoTrace.trace_lift_monomial` ([Lean, read], Theorem 13.4.5.7 in [§13.4.5.1](#13451-monomial-bases-for-abbyp-groups-and-the-trace-comparison)).

*Proof.* Take an admissible subgroup $E$ and its prime $\ell$. An element of order prime to $\ell$ is central because it is a power of its own central $\ell^j$th power. For a Sylow $p$-subgroup $Q$ of $E$, if $\ell=p$, the index of $Z(E)Q$ divides both $[E:Z(E)]$ and $[E:Q]$, which are coprime. Thus $E=Z(E)Q$ and $Q$ is normal. If $\ell\ne p$, $Q$ is central and again normal. Schur–Zassenhaus gives a complement $H$ of order prime to $p$. The two factors commute because $H$ is central in the first case and $Q$ is central in the second. The quotient $E/Q$ identifies with $H$, giving a homomorphism $\pi:E\to H$.

Write $g=\pi(g)s$ with $s\in Q$, and choose $m$ with $s^{p^m}=1$. Then $g^{p^m}=\pi(g)^{p^m}$. Over $K=\overline F$, the multiset of roots of a matrix power is obtained by raising the original roots individually to that power, as is seen in a triangular basis. Raising to $p^m$ is injective on $K$, so the original root multisets coincide. Base extension simply maps the characteristic polynomial into $K[X]$. Hence $S_k|_E=(S_k|_H)\circ\pi$.

The group $H$ has `AbByP` and order invertible in $K$. Apply input 1 to the base-changed representation on $H$. Write $h b_i=c(h,i)b_{\sigma_h(i)}$ with nonzero $c(h,i)$. Invertibility makes $\sigma_h$ a permutation. Composition gives $\sigma_{ht}=\sigma_h\sigma_t$ and $c(ht,i)=c(h,\sigma_t(i))c(t,i)$. Applying $\theta$ preserves these identities and the identity matrix, producing a complex representation $\rho$. Both the original and lifted matrices have $|H|$th power the identity, so input 2 gives $\operatorname{tr}\rho(h)=S_1(h)$. Evaluating at $h^k$ and using the power rule on roots gives $S_k(h)=\operatorname{tr}(\rho(h)^k)$.

Let $P_r$ be the $r$th power sum of the complex roots of $\rho(h)$ as a function of $h$ and $e_i$ their elementary symmetric functions. Each $e_i$ is the character of the $i$th exterior power, represented in the archive by the compound matrix. In a triangular basis its trace sums products over $i$ distinct diagonal indices. This includes $e_0=1$ and $e_i=0$ above the dimension. Also $P_0=\dim(\rho)\,1$. Comparing coefficients in $tE'(t)=E(t)\sum_{r\ge1}(-1)^{r-1}P_rt^r$ for $E(t)=\prod_j(1+\alpha_j t)$ gives
$$P_r=(-1)^{r+1}r e_r-\sum_{0<i<r}(-1)^i e_iP_{r-i}\qquad(r>0).$$
Induction in $r$ using the ring operations in $R(H)$ gives $P_k\in R(H)$. The pullback along $\pi$ gives $S_k|_E\in R(E)$. This holds for every admissible $E$. Since conjugation preserves the characteristic polynomial, $S_k$ is a class function and Lemma 13.10 applies. $\square$

**Remarks.**

1. The restrictions in the global test are to subgroups with prime-power central quotient. Its witnesses come from the elementary subgroups $\langle c\rangle\times P$. Cyclic subgroups enter in the element decomposition and the geometric sum. Cyclic restrictions alone are insufficient in general. On $C_2\times C_2$, half the regular character restricts on each order-two subgroup to its regular character, yet its four global irreducible coefficients are all $1/2$.
2. Algebraic integrality is used for the coefficients of the induced linear characters. Integer inner products of **already virtual** characters descend the unit relation. The values of $S_k$ are themselves algebraic integers because the lifted eigenvalues are roots of unity. Pointwise integrality plays no role in the global test, and the proof does not compute the inner products of $S_k$ with individual irreducibles.
3. Green proves a symmetric-function result, invoking Brauer's characterization via elementary subgroups. Green cites Brauer’s 1953 paper for that characterization [Paper]. Its original proof stays [Open] in this reading. Green's characteristic-zero lifting on a group of order prime to $p$ and the deletion of the $p$-part in equation (5) serve the corresponding local purpose. The archive uses a monomial basis and a trace comparison, and obtains the global test by proving the induced-unit identity above. This comparison concerns virtuality. [Green 1955, pp. 403–404 and §3, pp. 413–415](https://doi.org/10.1090/S0002-9947-1955-0072878-2).
4. In Proposition 13.6, Step 1, (I6) supplies exactly the unsigned first term of the subtraction. After rewriting with `heq`, `psi_rootSum_charpoly_mem_virt` uses `rootSum_charpoly_mem_virt F θ hθ d k` as the first argument of `sub_mem` at line 84. For the second argument, line 86 applies (I7) with the induction hypothesis in dimension $a<d$. Line 125 uses the resulting auxiliary virtuality inside `isChar_psi_rootSum_of_regular`. The `T` wrapper exposes the same statement, and line 84 calls the producer directly. The inputs are $n=d$ and the same $\theta,k$. The regularity and sign conditions belong to subsequent steps.

**Source map.** All paths are relative to the unpacked archive pinned by `lean.tar.gz` SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The hand calculation is [Expository]. The R3 reading of the archive is conditional at the depth marked below.

| Role | Archive path and lines | Reading |
| --- | --- | --- |
| `IsChar`, `Virt`, `ind`, `AbByP` | `src/Development/AbelianVarietyTheory/Definitions/CommutativeAlgebra/AbByPOfComm.lean:5–25` | Definitions |
| `rootSum` | `src/Development/AbelianVarietyTheory/Definitions/CommutativeAlgebra/InvariantSubspaceMobiusInverseRecEqOfFinrankLt.lean:65–66` | Definition |
| Virtual-character operations and projection formula | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/VirtualCharactersMulComapConjIndLinear.lean:62–108` and `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IndMulClassFunEqIndMulRestrict.lean:9–21` | [Lean, read] |
| Local witness | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsInducedIntPrimeTo.lean:68–351` | [Lean, read] |
| Integer-valued unit, descent and induced unit | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/OneMemOfMulMemOfForallPrimeNotDvd.lean:5–44`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/OneMemVirtualCharactersOfIntegralCombination.lean:9–53` and `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/OneMemClosureInducedCentralByPrimePower.lean:13–67` | [Lean, read] |
| Monomial lift and trace interface | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterBrauerLiftAbelianByPrimePower.lean:10–74` and `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/MatrixTraceIffIsCharacterOverSubfieldComplex.lean:7–28` | [Lean, read] (inputs 1 and 2 discharged in §13.4.5.1) |
| Monomial basis and trace comparison | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsMonomialBasisAbelianByPrimePower.lean:39–108` and `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/TraceLiftMonomialMatrixEqSumEigenvalues.lean:42–64` | [Lean, read] (proved at local R3 in §13.4.5.1 over pinned Mathlib `[Lean]`) |
| Compound characters, power maps on roots and Newton identity | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterEsymmRootsCharpoly.lean:10–83`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/RootsCharpolyPowEqMapPow.lean:10–79` and `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/MultisetPowerSumNewtonIdentity.lean:8–37` | [Lean, read] |
| Local splitting, Newton recursion and global virtuality | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/RootPowerSumCharpolyMemVirtualCharactersGL.lean:14–233` | [Lean, read] |
| `T.rootPowerSum_charpoly_mem_virtualCharacters_GL` and direct use of (I6) | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/RootPowerSumCharpolyMemVirtualCharactersGLStatement.lean:7–8` and `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterCuspidalRootSumRegular.lean:55–88` and `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterCuspidalRootSumRegular.lean:125` | Wrapper and call sites |

The Lean bodies behind `T.exists_int_relation_of_isIntegral_relation` (`src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsIntRelationOfIsIntegralRelationStatement.lean:7–8`) and `T.virtualCharacter_inner_eq_int_mul_card` (`src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/VirtualCharacterInnerEqIntMulCardStatement.lean:7–8`) are read at author-level local R3 in [§13.4.5.2](#13452-integer-descent-of-algebraic-integer-relations-and-integrality-of-virtual-character-pairings), together with their assembly `BI.one_mem_of_integral_combination` (`src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/OneMemVirtualCharactersOfIntegralCombination.lean:9–53`), which is the Lean form of the retraction-and-orthogonality paragraph of Lemma 13.10. The R3 reading in §§13.4.5, 13.4.5.1 and 13.4.5.2 covers the mapped proof bodies supplying (I6); the pinned Mathlib facts named in §13.4.5.2 stay [Lean] at statement level.

#### 13.4.5.1 Monomial bases for `AbByP` groups and the trace comparison

**Motivation.** Why did Proposition 13.11 have to pass through monomial matrices instead of applying the multiplicative lift $\theta : K \to \mathbb C$ directly to the entries of $\rho(h) \in \mathrm{GL}_n(K)$? Because $\theta$ preserves multiplication, not addition. On a general matrix product $(AB)_{ij} = \sum_{r=1}^n A_{ir} B_{rj}$, applying $\theta$ entrywise fails the moment two summands are nonzero. Monomial matrices—invertible matrices with **exactly one nonzero entry in every row and every column**—are the exact class of matrices whose multiplication performs no nontrivial addition: if $M_1 e_j = c_1(j) e_{\sigma_1(j)}$ and $M_2 e_j = c_2(j) e_{\sigma_2(j)}$, then $(M_1 M_2) e_j = c_1(\sigma_2(j)) c_2(j) e_{\sigma_1(\sigma_2(j))}$, and applying a multiplicative map $\theta$ to the nonzero scalars $c(j)$ preserves matrix multiplication identically.

Once a representation on a finite `AbByP` group $H$ with $(|H| : K) \ne 0$ is conjugated into monomial form (Input 1, `CuspGL.exists_monomial_basis_of_abByP`), entrywise application of $\theta$ produces a genuine complex representation $\rho_\theta : H \to \mathrm{GL}_m(\mathbb C)$. There remains a second subtlety: because $\theta$ is still not a ring homomorphism, one cannot map the coefficients of $\det(XI_m - M)$ term by term to those of $\det(XI_m - M_\theta)$. Input 2 (`MonoTrace.trace_lift_monomial`) resolves this on every finite-order monomial matrix $M$ with $M^N = I_m$, $M_\theta^N = I_m$, and $(N : K) \ne 0$: decomposing the index set into disjoint cycles of the underlying permutation, fixed points contribute $\theta(c(j))$ to both sides, while any cycle of length $r \ge 2$ contributes $0$ to $\operatorname{tr}(M_\theta)$ and contributes $r$ distinct $r$-th roots of its cycle scalar product on the $K$-side whose $\theta$-lifts cancel in $\mathbb C$. In the archive, this cancellation is proved conceptually without choosing radical roots: separability of $X^N - 1$ makes both $M$ and $M_\theta$ semisimple, nonzero injectivity of $\theta$ makes $\theta$ a bijection $\mu_N(K) \xrightarrow{\sim} \mu_N(\mathbb C)$, and cycle-product recursion identifies $\dim_K \ker(M - \mu I_m)$ with $\dim_{\mathbb C} \ker(M_\theta - \theta(\mu) I_m)$ for every $\mu \in \mu_N(K)$.

**Example 13.4.5.1 (Dihedral subgroup $H_1 = D_8 \le \mathrm{GL}_2(\mathbb F_3)$ in a non-monomial $\mathbb F_3$-basis, Clifford induction over $\mathbb F_9$, and return to Example 13.9).** `[Expository]` Work over $F = \mathbb F_3$ ($p = 3$) and consider the matrices
$$r_0 = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}, \qquad s_0 = \begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix} \in \mathrm{GL}_2(\mathbb F_3).$$
Neither generator is monomial in the standard basis of $\mathbb F_3^2$. One checks $r_0^2 = 2I_2 = -I_2$, $r_0^4 = I_2$, $s_0^2 = I_2$, and $s_0 r_0 s_0^{-1} = \begin{pmatrix} 2 & 2 \\ 2 & 1 \end{pmatrix} = -r_0 = r_0^3$, so $H_1 = \langle r_0, s_0 \rangle$ has order $|H_1| = 8 \equiv 2 \ne 0$ in $K = \overline{\mathbb F_3}$ and is isomorphic to the dihedral group $D_8$. Its center is $Z(H_1) = \{\pm I_2\}$ with quotient $H_1 / Z(H_1) \cong C_2 \times C_2$ of order $2^2$, so $H_1$ is admissible in the sense of Definition 13.4 with trivial Sylow $3$-subgroup $Q = \{I_2\}$ (hence $H_1$ is its own $3'$-complement in Proposition 13.11) and satisfies `AbByP` with prime $\ell_0 = 2$ and abelian normal subgroup $A = \langle r_0 \rangle \cong C_4$ ($h^2 \in A$ for all $h \in H_1$).

Follow the Clifford reduction on $A = \langle r_0 \rangle$ over $K$. Because $\chi_{r_0}(X) = X^2 + 1$ has no root in $\mathbb F_3$, simultaneous diagonalization of $A$ passes to $\mathbb F_9 = \mathbb F_3(i) \subset K$ with $i^2 = 2 = -1$. Solving $(r_0 - i I_2)v = 0$ gives $(1 - i)v_1 + v_2 = 0$, so $b_0 = \begin{pmatrix} 1 \\ i - 1 \end{pmatrix}$ spans the simultaneous weight space $W = E(\mu)$ for the character $\mu(r_0^a) = i^a$ of $A$. Since $s_0 r_0 s_0^{-1} = r_0^{-1}$ sends $\mu(r_0) = i$ to $\mu(r_0^{-1}) = -i \ne i$ ($\operatorname{char} K = 3 \ne 2$), the inertia stabilizer of $\mu$ in $H_1$ is $T = A \lneq H_1$ of index $[H_1 : T] = 2$. Choosing coset representatives $\{I_2, s_0\}$ of $H_1 / T$, the translated vector
$$b_1 = s_0 b_0 = \begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix} \begin{pmatrix} 1 \\ i - 1 \end{pmatrix} = \begin{pmatrix} i \\ 1 - i \end{pmatrix}$$
spans $E(\mu \circ c_{s_0}) = \ker(r_0 + i I_2)$, and $\det \begin{pmatrix} 1 & i \\ i - 1 & 1 - i \end{pmatrix} = (1 - i) - i(i - 1) = 2 + i \ne 0$ confirms $K^2 = K b_0 \oplus K b_1$. In the basis $\mathcal B_1 = (b_0, b_1)$, the matrices of $r_0$, $s_0$, and $r_0 s_0$ become monomial:
$$M(r_0) = \begin{pmatrix} i & 0 \\ 0 & -i \end{pmatrix}, \qquad M(s_0) = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \qquad M(r_0 s_0) = \begin{pmatrix} 0 & i \\ -i & 0 \end{pmatrix}.$$
Here $z_0 = 2 + i$ generates $\mathbb F_9^\times$ of order $8$ with $z_0^2 = i$. Fixing the multiplicative lift $\theta : \mathbb F_9 \to \mathbb C$ with $\theta(0) = 0$ and $\theta(z_0) = \zeta_8 = e^{2\pi i / 8}$ (so $\theta(i) = \zeta_8^2 = \sqrt{-1}$ and $\theta(-1) = -1$) produces the genuine complex representation $\rho_\theta(h) = M_\theta(h)$ with
$$M_\theta(r_0) = \begin{pmatrix} \sqrt{-1} & 0 \\ 0 & -\sqrt{-1} \end{pmatrix}, \qquad M_\theta(s_0) = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \qquad M_\theta(r_0 s_0) = \begin{pmatrix} 0 & \sqrt{-1} \\ -\sqrt{-1} & 0 \end{pmatrix}.$$
On $r_0 s_0$, the permutation is the $2$-cycle $(0\;1)$ with scalar product $(-\sqrt{-1})(\sqrt{-1}) = 1$; its trace $\operatorname{tr} M_\theta(r_0 s_0) = 0$ agrees with $\theta(1) + \theta(-1) = 1 + (-1) = 0$ at $N = 8$. Across the five conjugacy classes of $D_8$, write $1, \chi_1, \chi_2, \chi_3$ for the four linear characters ($\chi_1(r_0,s_0)=(1,-1)$, $\chi_2(r_0,s_0)=(-1,1)$, $\chi_3(r_0,s_0)=(-1,-1)$) and $\psi_2 = \operatorname{tr}\rho_\theta$ for the unique irreducible character of degree $2$:

| Conjugacy class in $H_1 = D_8$ | $\{I_2\}$ | $\{r_0^2 = -I_2\}$ | $\{r_0, r_0^3\}$ | $\{s_0, r_0^2 s_0\}$ | $\{r_0 s_0, r_0^3 s_0\}$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Class size | $1$ | $1$ | $2$ | $2$ | $2$ |
| Eigenvalues in $\mathbb F_9^\times$ | $1, 1$ | $-1, -1$ | $i, -i$ | $1, -1$ | $1, -1$ |
| $\psi_2(h) = \operatorname{tr} M_\theta(h) = S_1(h)$ | $2$ | $-2$ | $0$ | $0$ | $0$ |
| $e_2(h) = \det M_\theta(h) = \chi_1(h)$ | $1$ | $1$ | $1$ | $-1$ | $-1$ |
| $S_2(h) = \operatorname{tr}(M_\theta(h)^2)$ | $2$ | $2$ | $-2$ | $2$ | $2$ |
| $S_4(h) = \operatorname{tr}(M_\theta(h)^4)$ | $2$ | $2$ | $2$ | $2$ | $2$ |

Newton's identity $P_2 = e_1 P_1 - 2 e_2 = \psi_2^2 - 2\chi_1$ together with $\psi_2^2 = 1 + \chi_1 + \chi_2 + \chi_3$ yields
$$S_2|_{D_8} = 1 + \chi_2 + \chi_3 - \chi_1 \in R(D_8),$$
exhibiting an explicit virtual character with negative multiplicity $-1$ on $\chi_1$, while $S_4|_{D_8} = 2 \cdot 1_{D_8} \in R(D_8)$ matches the restriction of Example 13.9's global formula $S_4 = 1 + \epsilon + T - \epsilon T$ on $\mathrm{GL}_2(\mathbb F_3)$ (since $r_0^2 = -I_2$ is scalar, $r_0$ acts on $\mathbb P^1(\mathbb F_3)$ with cycle type $2^2$, where $T = -1$, $\epsilon = 1$, and $1 + 1 + (-1) - (-1) = 2$).

**Example 13.4.5.2 (An order-$27$ non-abelian `AbByP` subgroup $H_2 \le \mathrm{GL}_4(\mathbb F_4)$ at $q = 4$: Maschke splitting, climbing past a scalar center, and a nontrivial $3$-cycle scalar product).** `[Expository]` Work now over $F = \mathbb F_4 = \{0, 1, \omega, \omega^2\}$ ($\operatorname{char} F = 2$, $\omega^2 + \omega + 1 = 0$, $\omega^3 = 1$). Note first why rank at least $3$ is needed for a non-abelian $2'$-subgroup over $\mathbb F_4$: $|\mathrm{GL}_2(\mathbb F_4)| = (16 - 1)(16 - 4) = 180 = 2^2 \cdot 45$, so every odd-order subgroup of $\mathrm{GL}_2(\mathbb F_4)$ has order dividing $45 = 3^2 \cdot 5$ and is therefore abelian. To exercise both the reducible Maschke branch and a non-abelian $3$-dimensional `AbByP` block simultaneously, consider $H_2 = \langle d_0, p_0 \rangle \le \mathrm{GL}_4(\mathbb F_4)$ generated by
$$d_0 = \begin{pmatrix} 1 & 0 & 0 & 0 \\ 0 & 1 & \omega^2 & 0 \\ 0 & 0 & \omega & 0 \\ 0 & 0 & 0 & \omega^2 \end{pmatrix}, \qquad p_0 = \begin{pmatrix} 1 & 1 & 1 & \omega \\ 0 & 1 & 1 & \omega \\ 0 & 1 & 1 & 0 \\ 0 & 0 & 1 & 0 \end{pmatrix}, \qquad z_0 := p_0^3 = \begin{pmatrix} 1 & \omega^2 & \omega^2 & 0 \\ 0 & \omega & 0 & 0 \\ 0 & 0 & \omega & 0 \\ 0 & 0 & 0 & \omega \end{pmatrix}.$$
Neither $d_0$ nor $p_0$ is monomial in the standard basis $(e_0, e_1, e_2, e_3)$ of $\mathbb F_4^4$. One checks $z_0^3 = d_0^3 = I_4$, $z_0$ is central in $H_2$, and $p_0 d_0 p_0^{-1} = z_0^2 d_0$, so $H_2 = \{z_0^a d_0^b p_0^c : 0 \le a,b,c < 3\}$ is an extraspecial $3$-group of order $|H_2| = 27$ and exponent $9$. In $K = \overline{\mathbb F_4}$, $|H_2| = 27 \equiv 1 \ne 0$, and $H_2$ satisfies `AbByP` with prime $\ell_0 = 3$ and abelian normal subgroup $A = \langle z_0, d_0 \rangle \cong C_3 \times C_3$ (indeed $(z_0^a d_0^b p_0)^3 = z_0 \in A$ for all $a,b$).

1. *Reducible branch and Maschke complement ($(|H_2| : K) \ne 0$).* The line $U = K e_0$ is fixed pointwise by $H_2$, whereas the naive coordinate complement $\operatorname{span}(e_1, e_2, e_3)$ is not $H_2$-stable ($p_0 e_1 = e_0 + e_1$). Averaging the coordinate projection $\pi_0(v_0, v_1, v_2, v_3) = (v_0, 0, 0, 0)^T$ over $H_2$ using $|H_2|^{-1} = 27^{-1} = 1$ in $\mathbb F_4$ yields the $H_2$-equivariant idempotent
   $$\pi_H = \frac{1}{|H_2|} \sum_{h \in H_2} h \pi_0 h^{-1} = \begin{pmatrix} 1 & 1 & 1 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \end{pmatrix},$$
   cutting out the $3$-dimensional $H_2$-invariant complement $U' = \ker \pi_H = \{v \in K^4 : v_0 + v_1 + v_2 = 0\}$ with $K^4 = U \oplus U'$.
2. *Climbing past the scalar center and Clifford induction on $U'$.* On $U'$, whenever $v_0 + v_1 + v_2 = 0$, the zero-th coordinate of $z_0 v$ equals $v_0 + \omega^2(v_1 + v_2) = (1 + \omega^2)v_0 = \omega v_0$ (using $1 + \omega + \omega^2 = 0$), so $z_0|_{U'} = \omega \operatorname{id}_{U'}$ acts by scalars! Restricting $U'$ to $Z(H_2) = \langle z_0 \rangle$ alone is therefore isotypic and produces no proper inertia subgroup. Climbing to the larger normal subgroup $B = A = \langle z_0, d_0 \rangle$ (`commute_all`), $d_0|_{U'}$ is non-scalar: the simultaneous weight space $W = E(\mu) \le U'$ for $\mu(z_0^a d_0^b) = \omega^a$ is spanned by $w_0 = (1, 1, 0, 0)^T \in U'$. Since $p_0 d_0 p_0^{-1} = z_0^2 d_0$ shifts $\mu(d_0) = 1$ to $\mu(z_0^2 d_0) = \omega^2 \ne 1$, the inertia subgroup of $\mu$ in $H_2$ is $T = A \lneq H_2$ of index $3$. Transporting $w_0$ along the coset representatives $\{I_4, p_0, p_0^2\}$ gives
   $$w_0 = (1, 1, 0, 0)^T, \qquad w_1 = p_0 w_0 = (0, 1, 1, 0)^T, \qquad w_2 = p_0^2 w_0 = (0, 0, 0, 1)^T,$$
   and concatenating $e_0 = (1, 0, 0, 0)^T$ on $U$ with $(w_0, w_1, w_2)$ on $U'$ yields a $4$-element monomial basis $\mathcal B_2$ of $K^4$.
3. *Cycle scalar product and trace comparison.* In $\mathcal B_2$, the matrices of $d_0$ and $p_0$ are
   $$M(d_0) = \operatorname{diag}(1, 1, \omega, \omega^2), \qquad M(p_0) = \begin{pmatrix} 1 & 0 & 0 & 0 \\ 0 & 0 & 0 & \omega \\ 0 & 1 & 0 & 0 \\ 0 & 0 & 1 & 0 \end{pmatrix}.$$
   Thus $M(p_0)$ has permutation $\sigma = (0)(1\;2\;3)$ and scalar tuple $c = (1, 1, 1, \omega)$: the $1$-cycle $\{0\}$ has scalar product $1$, while the $3$-cycle $(1\;2\;3)$ has **nontrivial cycle scalar product** $C_{\mathcal O} = 1 \cdot 1 \cdot \omega = \omega \ne 1$. Its characteristic polynomial $\chi_{M(p_0)}(X) = (X - 1)(X^3 - \omega)$ splits in $\mathbb F_{64} = \mathbb F_4(\zeta_9) \subset K$ ($\zeta_9^3 = \omega$, $\zeta_9^6 + \zeta_9^3 + 1 = 0$) with simple roots $\{1, \zeta_9, \zeta_9^4, \zeta_9^7\} \subset \mu_9(K)$. Under the injective multiplicative lift $\theta$ sending $\zeta_9 \mapsto \xi_9 = e^{2\pi i / 9}$ (and $\omega \mapsto \omega_{\mathbb C} = \xi_9^3 = e^{2\pi i / 3}$), `trace_lift_monomial` with $N = 9$ (or $N = 27$) gives
   $$\operatorname{tr} M_\theta(p_0) = 1 + 0 + 0 + 0 = 1 = 1 + \xi_9(1 + \xi_9^3 + \xi_9^6) = \theta(1) + \theta(\zeta_9) + \theta(\zeta_9^4) + \theta(\zeta_9^7),$$
   while on third powers $S_3(p_0) = \operatorname{tr}(M_\theta(p_0)^3) = 1 + 3\omega_{\mathbb C}$. Writing $\eta_1 = \operatorname{tr}(M_\theta|_{U'})$, $\eta_2 = \overline{\eta_1}$ for the two faithful $3$-dimensional irreducible characters of $H_2$ and $\lambda_{0,1}(z_0^a d_0^b p_0^c) = \omega_{\mathbb C}^c = \det(M_\theta|_{U'})$, Newton's recurrences on $H_2$ produce exact integer combinations in $R(H_2)$:
   $$S_1|_{H_2} = 1 + \eta_1, \qquad S_2|_{H_2} = 1 + \eta_2, \qquad S_3|_{H_2} = 1 + 3\lambda_{0,1} \in R(H_2),$$
   where in $P_3(\eta_1) = 3 e_3(\eta_1) - e_2(\eta_1) P_1(\eta_1) + e_1(\eta_1) P_2(\eta_1) = 3\lambda_{0,1} - \eta_2 \eta_1 + \eta_1 \eta_2$, the two degree-$9$ products cancel identically.

**Definition 13.4.5.3 (`AbByP`, monomial matrices, entrywise lifts, and `GoodRep`).** `[Lean, read]`

1. *`AbByP` groups (`AbByPOfComm.lean:24–25`).* A group $G$ satisfies `GlobalTheory.BI.AbByP G` if there exist a prime $\ell_0$ (written `p` in the Lean definition) and a normal subgroup $A \trianglelefteq G$ such that $A$ is commutative ($\forall a, b \in A,\, ab = ba$) and for every $g \in G$ there is $k \in \mathbb N$ with $g^{\ell_0^k} \in A$.
2. *Monomial bases and monomial matrices (`ExistsMonomialBasisAbelianByPrimePower.lean:39`, `TraceLiftMonomialMatrixEqSumEigenvalues.lean:42`).* Let $K$ be a field and $\rho : G \to \operatorname{End}_K(V)$ a representation. A basis $b = (b_i)_{i \in \operatorname{Fin} m}$ of $V$ is *monomial* for $\rho$ if for every $g \in G$ and $i \in \operatorname{Fin} m$ there exist $j \in \operatorname{Fin} m$ and $c \in K$ with $\rho(g)(b_i) = c\, b_j$. Given a permutation $\sigma \in \operatorname{Perm}(\operatorname{Fin} m)$ and scalars $c : \operatorname{Fin} m \to K$, define the monomial matrix
   $$M(\sigma, c) := \bigl(\text{if } i = \sigma(j) \text{ then } c(j) \text{ else } 0\bigr)_{i,j \in \operatorname{Fin} m} \in M_m(K),$$
   which maps the $j$-th standard basis vector $e_j$ to $c(j) e_{\sigma(j)}$, and for a multiplicative map $\theta : K \to \mathbb C$ define its complex entrywise lift $M_\theta(\sigma, c) := M(\sigma, \theta \circ c) \in M_m(\mathbb C)$.
3. *Orbit scalar products and good cycle representatives (`FinrankEigenspaceMonomialMatrixLift.lean:8–14`).* For $\sigma \in \operatorname{Perm}(\operatorname{Fin} m)$, $a : \operatorname{Fin} m \to K$, $d \in \mathbb N$, and $j \in \operatorname{Fin} m$, put
   $$\operatorname{orbProd}(\sigma, a, d, j) := \prod_{i=0}^{d-1} a(\sigma^i(j)).$$
   An index $j \in \operatorname{Fin} m$ satisfies $\operatorname{GoodRep}(\sigma, a, j)$ if (i) $j \le \sigma^d(j)$ for all $d \in \mathbb N$ (so $j$ is the minimum index in its $\sigma$-cycle) and (ii) $\operatorname{orbProd}(\sigma, a, d, j) = 1$ whenever $\sigma^d(j) = j$.

**Lemma 13.4.5.4 (Subgroup inheritance, simultaneous eigenvectors, ascending commutativity, and Clifford dichotomy).** `[Lean, read]` Let $K$ be an algebraically closed field.

1. *Subgroup closure (`AbByP.subgroup`, `IsAbelianByPrimePowerGroupSubgroup.lean:5–17`).* If a group $G$ satisfies `AbByP` and $T \le G$ is any subgroup, then $T$ satisfies `AbByP`.
2. *Simultaneous eigenvector (`UnimodularLatticeLemma.main`, `Imports.lean:5–52`; `exists_common_eigenvector_of_commute`, `ExistsCharacterEigenvectorOfCommutingRepresentat.lean:6–16`).* Let $V \ne 0$ be a finite-dimensional $K$-vector space and $(f_\alpha)_{\alpha \in I}$ a family of pairwise commuting endomorphisms ($f_\alpha f_\beta = f_\beta f_\alpha$). Then there exists $0 \ne v \in V$ such that for every $\alpha \in I$, $f_\alpha(v) = \mu_\alpha v$ for some $\mu_\alpha \in K$.
3. *Ascending normal-to-central bootstrap (`commute_all`, `CommuteImageAbelianByPrimePowerOfNormalCentral.lean:6–75`).* Let $G$ be a finite group with `AbByP G`, $M$ a monoid, and $\varphi : G \to M$ a monoid homomorphism. Suppose that for every normal subgroup $B \trianglelefteq G$ whose image $\varphi(B)$ is commutative, every $\varphi(b)$ ($b \in B$) commutes with all of $\varphi(G)$. Then $\varphi(G)$ is commutative.
4. *Clifford dichotomy and coset basis (`finrank_eq_one_or_imprimitive`, `InvariantEqTopOfIrreducible.lean:19–112`; `exists_monomial_basis_of_imprimitive`, `ExistsMonomialBasisOfImprimitive.lean:8–41`).* Let $G$ be a finite `AbByP` group and $\rho : G \to \operatorname{End}_K(V)$ an irreducible finite-dimensional $K$-representation. Then either $\dim_K V = 1$, or there exist a proper subgroup $T \lneq G$ and a $T$-invariant subspace $W \le V$ such that $V = \bigoplus_{q \in G/T} \rho(q.\mathrm{out})(W)$. Moreover, in the latter situation (without assuming irreducibility), any $T$-monomial basis $(b_i)_{i \in \operatorname{Fin} r}$ of $W$ transports to a $G$-monomial basis $\bigl(\rho(q.\mathrm{out})(b_i)\bigr)_{(q,i) \in (G/T) \times \operatorname{Fin} r}$ of $V$.

*(None of statements (1)–(4) uses $(|G| : K) \ne 0$.)*

*Proof.*

1. If $(\ell_0, A)$ witnesses `AbByP G`, then $A_T := A \cap T$ (`A.subgroupOf T`) is normal and abelian in $T$, and for $t \in T$ the exponent $k$ with $t^{\ell_0^k} \in A$ in $G$ gives $t^{\ell_0^k} \in A_T$.
2. Let $\mathcal S = \{W \le V : W \ne 0 \text{ and } \forall \alpha \in I,\, f_\alpha(W) \subseteq W\}$. Since $V \ne 0$ is finite-dimensional, $V \in \mathcal S$ and strict inclusion on submodules is well-founded (`wellFounded_lt`), so $\mathcal S$ contains a minimal element $W$. Fix $\alpha \in I$. Because $W \ne 0$ is finite-dimensional over algebraically closed $K$, $f_\alpha|_W$ admits an eigenvalue $\mu_\alpha \in K$ with a nonzero eigenvector $w \in W$ (`Module.End.exists_eigenvalue` `[Lean]`). Set $W' = W \cap \ker(f_\alpha - \mu_\alpha \operatorname{id}_V)$. Then $0 \ne w \in W'$, and for any $\beta \in I$ and $x \in W'$ we have $f_\beta(x) \in W$ and $f_\alpha(f_\beta(x)) = f_\beta(f_\alpha(x)) = \mu_\alpha f_\beta(x)$, so $W' \in \mathcal S$. Since $W' \le W$, minimality of $W$ forces $W' = W$, meaning $f_\alpha|_W = \mu_\alpha \operatorname{id}_W$ for every $\alpha \in I$. Any nonzero $v \in W$ is therefore a common eigenvector.
3. Let $(\ell_0, A)$ witness `AbByP G`, and set $Z = \{b \in G : \forall g \in G,\, \varphi(b)\varphi(g) = \varphi(g)\varphi(b)\}$. Using $\varphi(x)\varphi(x^{-1}) = 1 = \varphi(x^{-1})\varphi(x)$, $Z$ is a subgroup of $G$; it is normal because for $b \in Z$ and $g \in G$, $\varphi(gbg^{-1}) = \varphi(g)\varphi(b)\varphi(g)^{-1} = \varphi(b)$ commutes with every $\varphi(h)$. Since $A \trianglelefteq G$ is abelian, $\varphi(A)$ is commutative, so the hypothesis applied to $B = A$ gives $A \le Z$. Suppose toward a contradiction that $Z \ne G$. Then $G/Z$ is a nontrivial finite $\ell_0$-group because every $\bar g \in G/Z$ satisfies $\bar g^{\ell_0^k} = \overline{g^{\ell_0^k}} = 1$ via $A \le Z$. By `IsPGroup.center_nontrivial` `[Lean]`, choose $1 \ne \bar z \in Z(G/Z)$, lift $\bar z$ to $g \in G \setminus Z$, and let $C \le G$ be the preimage of $\langle \bar z \rangle \le G/Z$. Since $\langle \bar z \rangle$ is central in $G/Z$, $C$ is normal in $G$. Every $c \in C$ has the form $g^i b$ with $i \in \mathbb Z$ and $b \in Z$; because $\varphi(b_1), \varphi(b_2)$ commute with all of $\varphi(G)$ and powers of $\varphi(g)$ commute with one another, $\varphi(g^i b_1)\varphi(g^j b_2) = \varphi(g^{i+j})\varphi(b_1)\varphi(b_2) = \varphi(g^j b_2)\varphi(g^i b_1)$, so $\varphi(C)$ is commutative. Applying the hypothesis to $B = C$ places $g \in Z$, contradicting $\bar z \ne 1$. Thus $Z = G$.
4. Irreducibility of $\rho$ implies $V \ne 0$ (`bot_ne_top` on `Subrepresentation ρ`). If $\rho(G)$ is commutative, part (2) gives $0 \ne v \in V$ spanning a $1$-dimensional $G$-invariant line $K v$; irreducibility (`invariant_eq_top_of_irreducible`) forces $V = K v$, so $\dim_K V = 1$. Suppose $\rho(G)$ is not commutative. By the contrapositive of part (3), there exist $B \trianglelefteq G$ with $\rho(B)$ commutative, $b_0 \in B$, and $g_0 \in G$ such that $\rho(b_0)\rho(g_0) \ne \rho(g_0)\rho(b_0)$. Apply part (2) to $(\rho(b))_{b \in B}$ on $V$ to find $0 \ne v \in V$ and $\mu : B \to K$ with $\rho(b)v = \mu(b)v$. For any $\chi : B \to K$, define the simultaneous eigenspace $E(\chi) = \bigcap_{b \in B} \ker(\rho(b) - \chi(b)\operatorname{id}_V)$. Because $(\rho(b))_{b \in B}$ commute pairwise, the family $(E(\chi))_{\chi : B \to K}$ is linearly independent (`iSupIndep`, supplied in Lean by restricting `Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo` `[Lean]` from generalized to ordinary eigenspaces; directly, in a minimal nontrivial relation $\sum_{s=1}^r w_s = 0$ with $w_s \in E(\chi_s) \setminus \{0\}$ and $\chi_1(b) \ne \chi_2(b)$, applying $\rho(b) - \chi_1(b)\operatorname{id}_V$ yields a shorter nonzero relation).

   Let $c_g(b) = gbg^{-1}$ for $g \in G$ and $b \in B$. For $w \in E(\mu)$, $\rho(b)(\rho(g)w) = \rho(g)\rho(g^{-1}bg)w = \mu(c_{g^{-1}}(b))\,\rho(g)w$, so $\rho(g)(E(\mu)) \subseteq E(\mu \circ c_{g^{-1}})$. Define the inertia subgroup $T = \{g \in G : \mu \circ c_g = \mu\} \le G$ and set $W = E(\mu) \ni v$. Then $W$ is $T$-invariant. If $T = G$, then $W$ is a nonzero $G$-subrepresentation of irreducible $V$, forcing $W = V$; then $\rho(b_0) = \mu(b_0)\operatorname{id}_V$ commutes with $\rho(g_0)$, a contradiction. Hence $T \lneq G$. If $q, q' \in G/T$ satisfy $\mu \circ c_{q.\mathrm{out}^{-1}} = \mu \circ c_{(q'.\mathrm{out})^{-1}}$, composing on the right with $c_{q'.\mathrm{out}}$ shows $(q'.\mathrm{out})^{-1} q.\mathrm{out} \in T$, so $q = q'$. Thus the subspaces $\rho(q.\mathrm{out})(W) \subseteq E(\mu \circ c_{q.\mathrm{out}^{-1}})$ lie in distinct simultaneous eigenspaces of $B$ and are linearly independent (`iSupIndep`). Their sum $S = \sum_{q \in G/T} \rho(q.\mathrm{out})(W)$ contains $v = \rho(1)(v)$ (after factoring $1 = (1.\mathrm{out})\,t_1$ with $t_1 \in T$) and is $G$-invariant: for $g \in G$ and $u \in W$, writing $g \cdot q.\mathrm{out} = (g \cdot q.\mathrm{out}).\mathrm{out} \cdot t^{-1}$ with $t \in T$ (`QuotientGroup.mk_out_eq_mul`) gives $\rho(g)\rho(q.\mathrm{out})u = \rho((gq.\mathrm{out}).\mathrm{out})(\rho(t^{-1})u) \in S$. By irreducibility of $V$, $S = V$.

   Finally, if $V = \bigoplus_{q \in G/T} \rho(q.\mathrm{out})(W)$ and $(b_i)_{i \in \operatorname{Fin} r}$ is a $T$-monomial basis of $W$, each $\rho(q.\mathrm{out})$ is a $K$-linear bijection onto $\rho(q.\mathrm{out})(W)$, so collecting $\bigl(\rho(q.\mathrm{out})(b_i)\bigr)_{(q,i)}$ (`DirectSum.IsInternal.collectedBasis` `[Lean]`) forms a $K$-basis of $V$. For any $g \in G$ and $(q, i)$, factor $g \cdot q.\mathrm{out} = q_1.\mathrm{out} \cdot t^{-1}$ where $q_1 = [g \cdot q.\mathrm{out}] \in G/T$ and $t \in T$; if $\rho(t^{-1})(b_i) = c\,b_j$, then $\rho(g)\bigl(\rho(q.\mathrm{out})b_i\bigr) = \rho(q_1.\mathrm{out})\bigl(\rho(t^{-1})b_i\bigr) = c\,\rho(q_1.\mathrm{out})b_j$, which is again a scalar multiple of a basis vector (`ExistsMonomialBasisOfImprimitive.lean:33–40`). Reindexing $(G/T) \times \operatorname{Fin} r \simeq \operatorname{Fin} m$ completes the proof. $\square$

**Theorem 13.4.5.5 (Monomial basis for finite `AbByP` groups: Input 1, `CuspGL.exists_monomial_basis_of_abByP`, `ExistsMonomialBasisAbelianByPrimePower.lean:39–108`).** `[Lean, read]` Let $K$ be an algebraically closed field, $H$ a finite group satisfying `AbByP H` with $(|H| : K) \ne 0$, and $\rho : H \to \operatorname{End}_K(V)$ a finite-dimensional $K$-representation. Then there exist $m \in \mathbb N$ and a $K$-basis $b : \operatorname{Fin} m \to V$ such that for every $h \in H$ and $i \in \operatorname{Fin} m$, $\rho(h)(b_i) = c\,b_j$ for some $j \in \operatorname{Fin} m$ and $c \in K$.

*Proof (with exact locus of $(|H| : K) \ne 0$).* Argue by strong induction on $M = |H| + \dim_K V$ universally over all pairs $(H, V)$ satisfying the hypotheses.

- *Zero-dimensional base (`:50–51`).* If $\dim_K V = 0$, the empty basis indexed by $\operatorname{Fin} 0$ satisfies the conclusion vacuously.
- *Irreducible branch (`:52–75`).* Suppose $\dim_K V > 0$ and $\rho$ is irreducible. By Lemma 13.4.5.4(4), either $\dim_K V = 1$—in which case any single-element basis $(b_0)$ satisfies $\rho(h)(b_0) = c(h) b_0$ (`:54–58`)—or there exist a proper subgroup $T \lneq H$ and a $T$-invariant subspace $W \le V$ with $V = \bigoplus_{q \in H/T} \rho(q.\mathrm{out})(W)$. Since $T \lneq H$ is finite, $|T| < |H|$ (`:62–65`) while $\dim_K W \le \dim_K V$ (`:66`), so $|T| + \dim_K W < |H| + \dim_K V$. By Lemma 13.4.5.4(1), $T$ inherits `AbByP`. **First use of $(|H| : K) \ne 0$ (`:67–71`):** by Lagrange's theorem $|H| = |T|\cdot d$ in $\mathbb N$, so $(|H| : K) = (|T| : K)(d : K) \ne 0$ forces $(|T| : K) \ne 0$. Applying the induction hypothesis to $(T, W)$ yields a $T$-monomial basis of $W$, which Lemma 13.4.5.4(4) transports to an $H$-monomial basis of $V$.
- *Reducible branch (`:76–105`).* Suppose $\dim_K V > 0$ and $\rho$ is not irreducible. Because $V \ne 0$, failure of irreducibility means there exists a subrepresentation $U \le V$ with $U \ne 0$ and $U \ne V$ (`:77–88`). **Second (and load-bearing) use of $(|H| : K) \ne 0$ (`:76, 89`):** the hypothesis $(|H| : K) \ne 0$ supplies the `NeZero (Nat.card H : K)` instance for Maschke's theorem (`Maschke.lean:162, 184` `[Lean]`), which produces a complementary $H$-subrepresentation $U' \le V$ with $U \cap U' = 0$ and $U + U' = V$ (`exists_isCompl U`). Because $U \ne 0$ and $U \ne V$, both $U$ and $U'$ are proper subrepresentations of $V$ ($U' = V$ would force $U = U \cap U' = 0$), so $\dim_K U < \dim_K V$ and $\dim_K U' < \dim_K V$. By the induction hypothesis on $(H, U)$ and $(H, U')$, both admit $H$-monomial bases, and concatenating them along $U \oplus U' \xrightarrow{\sim} V$ (`exists_monomial_basis_of_isCompl`, `:11–37`) yields an $H$-monomial basis of $V$. $\square$

*(In classical Clifford theory, when $V$ is irreducible on $H$, $W = E(\mu)$ is already $T$-irreducible because any proper nonzero $T$-subspace $W_0 \lneq W$ would generate a proper nonzero $H$-subspace $\bigoplus_{q \in H/T} \rho(q.\mathrm{out})(W_0) \lneq V$; thus every **irreducible** representation of a finite `AbByP` group over $K$ is monomial without assuming $(|H| : K) \ne 0$. The archive's combined induction on $|H| + \dim_K V$ avoids proving $T$-irreducibility of $W$ separately and instead routes any $T$-reducibility through the same Maschke step.)*

**Lemma 13.4.5.6 (Cycle eigenspace dimension, lift invariance, separability semisimplicity, and root-of-unity bijection).** `[Lean, read]` Let $K$ be a field, $m \in \mathbb N$, $\sigma \in \operatorname{Perm}(\operatorname{Fin} m)$, and $c : \operatorname{Fin} m \to K$ with $c(j) \ne 0$ for all $j$. Put $M = M(\sigma, c) \in M_m(K)$.

1. *Cycle formula and lift invariance (`finrank_eq_card` and `finrank_eigenspace_monomial_lift`, `FinrankEigenspaceMonomialMatrixLift.lean:90–167`).* For any $\mu \in K^\times$,
   $$\dim_K \ker(M - \mu I_m) = \bigl|\bigl\{j \in \operatorname{Fin} m : \operatorname{GoodRep}(\sigma, c\mu^{-1}, j)\bigr\}\bigr|.$$
   If $\theta : K \to \mathbb C$ is a multiplicative monoid homomorphism injective on $K^\times$, then $\theta(\mu) \ne 0$ and
   $$\dim_K \ker(M - \mu I_m) = \dim_{\mathbb C} \ker\bigl(M_\theta(\sigma, c) - \theta(\mu) I_m\bigr).$$
2. *Separability and semisimplicity (`sum_roots_charpoly_eq_finsum_eigenspace`, `SumCharpolyRootsEqFinsumEigenspaceFinrank.lean:8–48`).* Assume $K$ is algebraically closed, $N \in \mathbb N$ satisfies $(N : K) \ne 0$, and $g \in \operatorname{End}_K(V)$ on a finite-dimensional $K$-space $V$ satisfies $g^N = 1$. Then every root $\mu$ of $\chi_g(X)$ lies in $\mu_N(K) := \{\mu \in K : \mu^N = 1\}$ with algebraic multiplicity equal to $\dim_K \ker(g - \mu \operatorname{id}_V)$, so for any map $h : K \to \mathbb C$,
   $$\sum_{\alpha \in \operatorname{roots}(\chi_g)} h(\alpha) = \sum_{\mu \in \mu_N(K)} \dim_K \ker(g - \mu \operatorname{id}_V)\,h(\mu).$$
3. *Bijection on $N$-th roots of unity (`ncard_pow_eq_one` and `bijOn_pow_eq_one`, `TraceLiftMonomialMatrixEqSumEigenvalues.lean:10–40`).* If $K$ is algebraically closed, $(N : K) \ne 0$, and $\theta : K \to \mathbb C$ is multiplicative and injective on $K^\times$, then $|\mu_N(K)| = N = |\mu_N(\mathbb C)|$ and $\theta$ restricts to a bijection $\mu_N(K) \xrightarrow{\sim} \mu_N(\mathbb C)$.

*Proof.*

1. For $v \in K^m$ and $j \in \operatorname{Fin} m$, row $\sigma(j)$ of $M$ has a single nonzero entry $c(j)$ in column $j$, so $(Mv)_{\sigma(j)} = c(j) v_j$. Because $\sigma$ is bijective and $\mu \ne 0$, $Mv = \mu v$ holds if and only if $v_{\sigma(j)} = c(j)\mu^{-1} v_j$ for all $j$ (`mem_eigenspace_iff`, `:128–143`). Setting $a(j) = c(j)\mu^{-1}$, induction on $d \in \mathbb N$ gives $v_{\sigma^d(j)} = \operatorname{orbProd}(\sigma, a, d, j)\,v_j$ (`apply_pow`, `:41–46`). Every index $i$ lies in the $\sigma$-orbit of its unique cycle minimum $s = \min\{\sigma^d(i) : d \in \mathbb N\}$ (`exists_rep`, `:53–60`). Put $S = \{s \in \operatorname{Fin} m : \operatorname{GoodRep}(\sigma, a, s)\}$ and consider the restriction map $f : \ker(M - \mu I_m) \to K^S$, $f(v)(s) = v_s$.
   - *Injectivity (`:97–115`):* Suppose $f(v) = 0$. Pick any $i$ and its cycle minimum $s$ with $\sigma^d(s) = i$. If $s \in S$, then $v_s = f(v)(s) = 0$. If $s \notin S$, minimality of $s$ holds by construction, so there exists $r \in \mathbb N$ with $\sigma^r(s) = s$ and $\operatorname{orbProd}(\sigma, a, r, s) \ne 1$; then $v_s = v_{\sigma^r(s)} = \operatorname{orbProd}(\sigma, a, r, s)\,v_s$ forces $v_s = 0$. Either way $v_i = \operatorname{orbProd}(\sigma, a, d, s)\,v_s = 0$, so $v = 0$.
   - *Surjectivity (`:61–89, 116–125`):* For each $s \in S$, if $\sigma^d(s) = \sigma^{d'}(s)$ with $d \le d'$, then $\sigma^{d'-d}(s) = s$, so $\operatorname{orbProd}(\sigma, a, d', s) = \operatorname{orbProd}(\sigma, a, d'-d, s)\operatorname{orbProd}(\sigma, a, d, s) = \operatorname{orbProd}(\sigma, a, d, s)$ (`orbProd_eq`). Defining $u^{(s)}(i) = \operatorname{orbProd}(\sigma, a, d, s)$ when $i = \sigma^d(s)$ lies in the cycle of $s$ and $0$ off that cycle yields $u^{(s)} \in \ker(M - \mu I_m)$ with $u^{(s)}(s) = 1$ and $u^{(s)}(t) = 0$ for every $t \in S \setminus \{s\}$ (distinct cycles are disjoint, and a single cycle has a unique minimum). Thus $(u^{(s)})_{s \in S}$ is a basis of $\ker(M - \mu I_m)$ dual to evaluation on $S$, proving $\dim_K \ker(M - \mu I_m) = |S|$.

   Now apply $\theta : K \to \mathbb C$. From $\mu \mu^{-1} = 1$ we get $\theta(\mu)\theta(\mu^{-1}) = \theta(1) = 1$, hence $\theta(\mu) \ne 0$ and $\theta(\mu)^{-1} = \theta(\mu^{-1})$ (`:149–151`). For every $j$ and $d$, multiplicativity of $\theta$ gives
   $$\operatorname{orbProd}\bigl(\sigma, (\theta \circ c)\,\theta(\mu)^{-1}, d, j\bigr) = \theta\bigl(\operatorname{orbProd}(\sigma, c\mu^{-1}, d, j)\bigr).$$
   Because each $c(\sigma^i(j))$ and $\mu^{-1}$ is nonzero in $K$, $\operatorname{orbProd}(\sigma, c\mu^{-1}, d, j) \ne 0$ (`:160–161`). Since $\theta(1) = 1$ and $\theta$ is injective on $K^\times$, $\theta(\operatorname{orbProd}(\sigma, c\mu^{-1}, d, j)) = 1$ if and only if $\operatorname{orbProd}(\sigma, c\mu^{-1}, d, j) = 1$. Thus $\operatorname{GoodRep}$ selects the **identical** subset of $\operatorname{Fin} m$ over $K$ and over $\mathbb C$.
2. Because $(N : K) \ne 0$, the polynomial $X^N - 1 \in K[X]$ has derivative $N X^{N-1}$ coprime to $X^N - 1$ and is separable (`separable_X_pow_sub_C` `[Lean]`), hence squarefree. Since $g^N - 1 = 0$ annihilates $g$, $g$ is semisimple (`Module.End.isSemisimple_of_squarefree_aeval_eq_zero` `[Lean]`), its generalized eigenspaces coincide with its ordinary eigenspaces (`maxGenEigenspace_eq_eigenspace` `[Lean]`), and for every $\mu \in K$ the root multiplicity of $\mu$ in $\chi_g$ equals $\dim_K \ker(g - \mu\operatorname{id}_V)$ (`LinearMap.finrank_maxGenEigenspace_eq` `[Lean]`, `:17–21`). Moreover, any root $\mu$ of $\chi_g$ has a nonzero eigenvector $v$, so $0 = (g^N - 1)v = (\mu^N - 1)v$ forces $\mu^N = 1$ (`:38–47`). Grouping the multiset sum over $\operatorname{roots}(\chi_g)$ by distinct elements therefore sums over $\mu_N(K)$ with weights $\dim_K \ker(g - \mu\operatorname{id}_V)$.
3. From $(N : K) \ne 0$ it follows in particular that $N \ne 0$ in $\mathbb N$. Over an algebraically closed field in which $N \ne 0$, a primitive $N$-th root of unity exists (`HasEnoughRootsOfUnity.exists_primitiveRoot` `[Lean]`), so $\mu_N(K)$ is finite of cardinality $N$, and likewise $|\mu_N(\mathbb C)| = N$ since $(N : \mathbb C) \ne 0$. Because $N \ne 0$, $0 \notin \mu_N(K)$; for $\mu \in \mu_N(K)$, $\theta(\mu)^N = \theta(\mu^N) = \theta(1) = 1$ shows $\theta(\mu_N(K)) \subseteq \mu_N(\mathbb C)$, and injectivity of $\theta$ on $K^\times$ makes $\theta|_{\mu_N(K)}$ an injection between two finite sets of equal cardinality $N$, hence a bijection (`Set.eq_of_subset_of_ncard_le`, `:37–40`). $\square$

*(Connection to the explicit cycle characteristic polynomial.)* On each $\sigma$-cycle $\mathcal O$ of minimal period $r \ge 1$ with minimum $s$ and cycle scalar product $C_{\mathcal O} = \prod_{i=0}^{r-1} c(\sigma^i(s)) \ne 0$, the condition $\operatorname{GoodRep}(\sigma, c\mu^{-1}, s)$ holds if and only if $C_{\mathcal O} \mu^{-r} = 1$, i.e. $\mu^r = C_{\mathcal O}$, matching the block characteristic polynomial $\chi_{M|_{\mathcal O}}(X) = X^r - C_{\mathcal O}$. When $M^N = I_m$, $M^N e_s$ lies on $e_{\sigma^N(s)}$, forcing $r \mid N$ and $C_{\mathcal O}^{N/r} = 1$; since $(N : K) \ne 0$ implies $(r : K) \ne 0$, $X^r - C_{\mathcal O}$ has $r$ distinct roots $\alpha_0 \zeta_r^t$ ($0 \le t < r$) in $K^\times$. For $r = 1$, $\operatorname{tr}(M_\theta|_{\mathcal O}) = \theta(c(s))$; for $r \ge 2$, $\operatorname{tr}(M_\theta|_{\mathcal O}) = 0$, and $\theta(\zeta_r) \ne \theta(1) = 1$ (by injectivity of $\theta$ on $K^\times$) is a nontrivial $r$-th root of unity in $\mathbb C$, so $\sum_{t=0}^{r-1} \theta(\alpha_0)\theta(\zeta_r)^t = 0 = \operatorname{tr}(M_\theta|_{\mathcal O})$ cycle by cycle.

**Theorem 13.4.5.7 (Trace comparison for lifted monomial matrices: Input 2, `MonoTrace.trace_lift_monomial`, `TraceLiftMonomialMatrixEqSumEigenvalues.lean:42–64`).** `[Lean, read]` Let $K$ be an algebraically closed field, $\theta : K \to \mathbb C$ a multiplicative monoid homomorphism injective on $K^\times$, $m, N \in \mathbb N$, $\sigma \in \operatorname{Perm}(\operatorname{Fin} m)$, and $c : \operatorname{Fin} m \to K$ with $c(j) \ne 0$ for all $j$. Put $M = M(\sigma, c) \in M_m(K)$ and $M_\theta = M_\theta(\sigma, c) \in M_m(\mathbb C)$. If $(N : K) \ne 0$, $M^N = I_m$, and $M_\theta^N = I_m$, then
$$\operatorname{tr}(M_\theta) = \sum_{\alpha \in \operatorname{roots}(\chi_M)} \theta(\alpha).$$

*Proof.* From $(N : K) \ne 0$ we have $N \ne 0$ in $\mathbb N$, hence $(N : \mathbb C) \ne 0$. Because $\mathbb C$ is algebraically closed, $\operatorname{tr}(M_\theta)$ equals the sum of the roots of $\chi_{M_\theta}$ in $\mathbb C$ with multiplicity (`Matrix.trace_eq_sum_roots_charpoly` `[Lean]`, `:53`). Applying Lemma 13.4.5.6(2) over $\mathbb C$ to $g = M_\theta$ with $h = \operatorname{id}_{\mathbb C}$ (`:50–55`) and over $K$ to $g = M$ with $h = \theta$ (`:48–49`) gives
$$\operatorname{tr}(M_\theta) = \sum_{\xi \in \mu_N(\mathbb C)} \dim_{\mathbb C}\ker(M_\theta - \xi I_m)\,\xi, \qquad \sum_{\alpha \in \operatorname{roots}(\chi_M)} \theta(\alpha) = \sum_{\mu \in \mu_N(K)} \dim_K \ker(M - \mu I_m)\,\theta(\mu).$$
By Lemma 13.4.5.6(3), $\theta$ maps $\mu_N(K)$ bijectively onto $\mu_N(\mathbb C)$ (`finsum_mem_eq_of_bijOn`, `:57`), and every $\mu \in \mu_N(K)$ is nonzero since $N \ne 0$ (`:59–61`). Reindexing the first sum by $\xi = \theta(\mu)$ and substituting $\dim_K \ker(M - \mu I_m) = \dim_{\mathbb C}\ker(M_\theta - \theta(\mu) I_m)$ from Lemma 13.4.5.6(1) (`:62`) makes the two sums termwise identical. $\square$

**Return to Proposition 13.11 and $R(H)$ membership (`IsCharacterBrauerLiftAbelianByPrimePower.lean:10–74`, `RootPowerSumCharpolyMemVirtualCharactersGL.lean:143–233`).** `[Lean, read]` We now trace the exact handoff at the two call sites in Proposition 13.11:

1. *At "Apply input 1" (`IsCharacterBrauerLiftAbelianByPrimePower.lean:25–65`).* Given an admissible subgroup $E \le \mathrm{GL}_n(F)$ ($\operatorname{char} F = p$), Proposition 13.11 splits $E$ via Schur–Zassenhaus (`Subgroup.exists_right_complement'_of_coprime` `[Lean]`, `RootPowerSumCharpolyMemVirtualCharactersGL.lean:41`) onto a $p'$-complement $H \le E$ with projection $\pi : E \to H$. Because $E$ is admissible, $E$ satisfies `AbByP` with $A = Z(E)$ (`:197–200`), so $H$ inherits `AbByP H` by Lemma 13.4.5.4(1) (`:168`), while $p \nmid |H|$ gives $(|H| : K) \ne 0$ in $K = \overline F$ (`:204`). Base-changing $E \hookrightarrow \mathrm{GL}_n(F) \to \mathrm{GL}_n(K)$ and restricting to $H$ defines $R : H \to \operatorname{End}_K(K^n)$. Calling Theorem 13.4.5.5 (`GlobalTheory.T.exists_monomial_basis_abelianByPrimePower` at `:29`) produces $m = n$ and a monomial basis $(b_i)_{i \in \operatorname{Fin} m}$ with $R(h)(b_i) = c(h, i)\,b_{s(h, i)}$. Invertibility of $R(h)$ forces $c(h, i) \ne 0$ (`hc0`, `:31–37`: if $c(h, i) = 0$, applying $R(h^{-1})$ gives $b_i = 0$). Linear independence (`basis_smul_eq_smul_cancel`, `:10–20`) then extracts from $R(1)(b_i) = b_i$ and $R(h_1 h_2)(b_i) = R(h_1)(R(h_2)(b_i))$ the identities $s(1, i) = i$, $c(1, i) = 1$, $s(h_1 h_2, i) = s(h_1, s(h_2, i))$ (making $\sigma_h := s(h, -)$ a permutation with inverse $\sigma_{h^{-1}}$, `:46–50`), and the $1$-cocycle relation $c(h_1 h_2, i) = c(h_1, \sigma_{h_2}(i))\,c(h_2, i)$ (`:38–45`). Because $\theta(1) = 1$ and $\theta$ is multiplicative, $L(h) := M_\theta(\sigma_h, c(h, -)) \in M_m(\mathbb C)$ satisfies $L(1) = I_m$ and $L(h_1 h_2) = L(h_1) L(h_2)$ (`:51–59`), defining a genuine complex representation of $H$, while $M(\sigma_h, c(h, -))$ equals the matrix of $R(h)$ in the basis $b$ (`hM`, `:60–64`).
2. *At "Apply input 2" and passage to $R(H)$ (`IsCharacterBrauerLiftAbelianByPrimePower.lean:66–74`, `RootPowerSumCharpolyMemVirtualCharactersGL.lean:143–159`).* By Lagrange's theorem in the finite group $H$ (`pow_card_eq_one'`), both $R(h)^{|H|} = 1$ and $L(h)^{|H|} = I_m$ hold at $N = |H|$ (`:66–69`), with $(|H| : K) \ne 0$. Theorem 13.4.5.7 (`GlobalTheory.T.trace_lift_monomialMatrix_eq_sum_eigenvalues` at `:70`) plus basis-invariance of the characteristic polynomial (`LinearMap.charpoly_toMatrix` `[Lean]`, `:71`) therefore yields $\operatorname{tr} L(h) = \sum_{\alpha \in \operatorname{roots}(\chi_{\rho(h)})} \theta(\alpha)$, proving `isChar_brauerLift`: $S_1|_H$ satisfies `IsChar ℂ ℂ` on $H$. In `powerSum_roots_charpoly_mem_virt_of_abByP` (`:148–159`), `matrixChar_iff_isChar` turns $L$ into $\rho_{\mathbb C} : H \to \mathrm{GL}_m(\mathbb C)$; evaluating `isChar_brauerLift` at $h^r$ and rewriting $\operatorname{roots}(\chi_{\rho(h^r)}) = \operatorname{roots}(\chi_{\rho(h)})^r$ (`roots_charpoly_pow`, already `[Lean, read]` in §13.4.5) identifies $S_r(h) = S_1(h^r) = \operatorname{tr}(\rho_{\mathbb C}(h)^r) = P_r(\rho_{\mathbb C}(h))$. Then `powerSum_roots_charpoly_complex_mem_virt` (`:109–140`) expresses $P_r$ as an integer polynomial in the exterior-power characters $e_j(\rho_{\mathbb C}(h))$ via Newton's recurrence, placing **$S_r|_H \in \mathrm{Virt}\,\mathbb C\,\mathbb C\,H = R(H)$**! Finally, `powerSum_roots_charpoly_mem_virt_of_split` (`:161–185`) pulls $S_k|_H \in R(H)$ back along $\pi : E \to H$ (`virt_mul_comap_conj_ind_linear` and Frobenius injectivity $x \mapsto x^{p^m}$ on $K$ killing the commuting $p$-power factor $s \in Q$) to obtain $S_k|_E \in R(E)$ for every admissible $E \le \mathrm{GL}_n(F)$, and Lemma 13.10 concludes $S_k \in R(\mathrm{GL}_n(F))$ (`:213–233`).

**Deleted-hypothesis counterexamples and scope remarks.**

1. *Deleting $(|H| : K) \ne 0$ in Theorem 13.4.5.5 (both abelian and non-abelian `AbByP` failures, and why Proposition 13.11 splits off $Q$ first).* `[Expository]` Take $K = \overline{\mathbb F_3}$ ($\operatorname{char} K = 3$) and let $H = C_3 = \langle g \rangle$ act on $K^2$ by $\rho(g) = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. Every hypothesis of Theorem 13.4.5.5 holds except $(|H| : K) = (3 : K) = 0$: $K$ is algebraically closed and $H$ is abelian (`AbByP` with $\ell_0 = 3$, $A = H$). Yet $V = K^2$ has **no** $H$-monomial basis. Indeed, in any monomial basis $(b_0, b_1)$, $\rho(g)$ would have permutation $\sigma \in \mathfrak S_2$; since $\rho(g)^3 = I_2$ and $c(j) \ne 0$, $\sigma^3 = \operatorname{id}$ in $\mathfrak S_2$ forces $\sigma = \operatorname{id}$, making $\rho(g)$ diagonal. Over $\operatorname{char} K = 3$, any diagonal solution to $\lambda^3 = 1$ satisfies $(\lambda - 1)^3 = 0$, hence $\lambda = 1$ and $\rho(g) = I_2$, a contradiction (exhaustively verified over all $|\mathrm{GL}_2(\mathbb F_9)| = 5{,}760$ frames in $\mathbb F_9^2$). In the proof of Theorem 13.4.5.5, the exact step that fails is Maschke's complement (`exists_isCompl`) in the reducible branch: the unique proper nonzero subrepresentation $U = K e_0$ admits no $C_3$-invariant complement because $g(x, 1)^T = (x + 1, 1)^T$ is never proportional to $(x, 1)^T$.

   For a non-abelian `AbByP` specimen inside $\mathrm{GL}_2(\mathbb F_3)$ itself, adjoin $b = \operatorname{diag}(1, 2)$ to get $H' = \langle g, b \rangle \cong \mathfrak S_3$ of order $|H'| = 6 = 0$ in $K$ (`AbByP` via $\ell_0 = 2$ and $A = \langle g \rangle \cong C_3$). Its defining $2$-dimensional representation fails to be monomial on $\langle g \rangle \le H'$ for the same reason. This also illustrates why Proposition 13.11 must apply Schur–Zassenhaus to project an admissible subgroup $E$ onto a $p'$-complement $H$ **before** invoking Theorem 13.4.5.5: on the $3'$-complement $\langle b \rangle \cong C_2$ ($|C_2| = 2 \ne 0$ in $K$), $\operatorname{diag}(1, 2)$ is already monomial.
2. *Deleting injectivity of $\theta$ on $K^\times$ in Theorem 13.4.5.7.* `[Expository]` Take $K = \overline{\mathbb F_3}$, $N = 2$ (so $(N : K) = 2 \ne 0$), and the $2 \times 2$ transposition matrix $M = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ ($\sigma = (0\;1)$, $c = (1, 1)$). Let $\theta_0 : K \to \mathbb C$ be an injective Teichmüller lift with $\theta_0(0) = 0$ and put $\theta(x) = \theta_0(x)^2$. Then $\theta$ is a nontrivial multiplicative monoid homomorphism ($\theta(1) = 1$, $\theta(xy) = \theta(x)\theta(y)$, and $\theta(i) = (\sqrt{-1})^2 = -1 \ne 1$ on $i^2 = -1$ in $\mathbb F_9^\times$), violating **only** injectivity on $K^\times$ since $\theta(-1) = (-1)^2 = 1 = \theta(1)$. Because $\theta(1) = 1$, $M_\theta = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ still satisfies $M^2 = I_2$ and $M_\theta^2 = I_2$. However, $\chi_M(X) = X^2 - 1 = (X - 1)(X + 1)$ has distinct roots $\{1, -1\} = \mu_2(K)$, giving
   $$\operatorname{tr}(M_\theta) = 0 \;\ne\; 2 = 1 + 1 = \theta(1) + \theta(-1).$$
   Here Lemma 13.4.5.6(3) (`bijOn_pow_eq_one`) breaks because $\theta(\mu_2(K)) = \{1\} \subsetneq \{1, -1\} = \mu_2(\mathbb C)$ misses the $-1$-eigenspace of $M_\theta$; simultaneously, Lemma 13.4.5.6(1) (`finrank_eigenspace_monomial_lift`) already breaks in dimension $1$ on $M' = (-1)$ at $\mu = 1$, where $\dim_K \ker(M' - I_1) = 0 \ne 1 = \dim_{\mathbb C}\ker(M'_\theta - \theta(1) I_1)$ (though in dimension $1$ alone $\operatorname{tr} M'_\theta = \theta(c_0)$ trivially equals the single lifted root $\theta(c_0)$, so dimension $m \ge 2$ is minimal to break Theorem 13.4.5.7 itself).
3. *Deleting $(N : K) \ne 0$ in Theorem 13.4.5.7 or algebraic closure in Theorem 13.4.5.5.* `[Expository]`
   - *Dropping $(N : K) \ne 0$:* Over $K = \overline{\mathbb F_2}$ ($\operatorname{char} K = 2$) with a genuine injective Teichmüller lift $\theta : K \to \mathbb C$, take $N = 2$ ($(2 : K) = 0$) and the same swap matrix $M = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. Every other hypothesis of Theorem 13.4.5.7 holds, including $M^2 = I_2$ and $M_\theta^2 = I_2$, yet $\chi_M(X) = X^2 - 1 = (X - 1)^2$ is inseparable with root multiset $\{1, 1\}$ (geometric multiplicity $1 < 2$) while $|\mu_2(K)| = 1 < 2 = |\mu_2(\mathbb C)|$, so $\operatorname{tr}(M_\theta) = 0 \ne 2 = \theta(1) + \theta(1)$.
   - *Dropping `IsAlgClosed K`:* Over the non-algebraically-closed field $K = \mathbb F_3$, the quaternion subgroup $Q_8 = \bigl\langle \begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix}, \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix} \bigr\rangle \le \mathrm{SL}_2(\mathbb F_3)$ has $|Q_8| = 8 \equiv 2 \ne 0$ in $\mathbb F_3$ and satisfies `AbByP` ($\ell_0 = 2$), yet admits **zero** monomial bases over $\mathbb F_3$: the entire monomial subgroup $\operatorname{Mon}_2(\mathbb F_3) \le \mathrm{GL}_2(\mathbb F_3)$ has order $2! \cdot |\mathbb F_3^\times|^2 = 8$ and five involutions ($\cong D_8$), whereas $Q_8$ has a unique involution $-I_2$ (checked directly across all $48$ bases in $\mathrm{GL}_2(\mathbb F_3)$). Adjoining $i^2 = -1$ in $\mathbb F_9 \subset \overline{\mathbb F_3}$ immediately makes $Q_8$ monomial via $P = \begin{pmatrix} 1 & 1 \\ -i & i \end{pmatrix}$.
4. *Classical provenance and the solvable non-`AbByP` boundary.* `[Paper]` Both theorems formalize classical representation theory; neither is a new mathematical theorem of this book. Blichfeldt `[Blichfeldt1904]` (pp. 310–325) initiated the imprimitivity analysis of finite linear groups, Clifford `[Clifford1937]` (Theorems 1–2, pp. 534–537) established the general normal-subgroup weight/isotypic decomposition over arbitrary fields, and Taketa `[Taketa1930]` (Satz (B) and §(III), pp. 31–33) proved that every finite group possessing an abelian normal subgroup with supersolvable quotient—which includes every `AbByP` group, since finite $\ell_0$-groups are nilpotent and hence supersolvable—has all complex representations monomial by the exact dichotomy formalized in `commute_all` and `finrank_eq_one_or_imprimitive`: either the normal abelian subgroup splits into distinct linear weights (giving imprimitivity and induction from a proper subgroup intersecting the abelian normal subgroup), or it acts by scalars and one pulls back a prime-order central subgroup of the quotient to obtain a larger non-central abelian normal image. Taketa `[Taketa1930]` (§(II), p. 32) also showed that `AbByP` cannot be relaxed to arbitrary solvable groups even in characteristic zero: $\mathrm{SL}_2(\mathbb F_3) \cong Q_8 \rtimes C_3$ of order $24$ is solvable ($Q_8$ is non-abelian normal of index $3$, while $Z = \{\pm I_2\}$ has quotient $A_4$, not an $\ell_0$-group), and its faithful $2$-dimensional representation admits no monomial basis because $\mathfrak S_2$ has no element of order $3$ to permute the $Q_8$-eigenlines. Modern textbook expositions of the supersolvable monomial theorem and of Brauer's $p'$-regular eigenvalue lift via the root-of-unity bijection appear in Serre `[SerreLinearReps]`, §7.1 Proposition 19 (p. 55), §8.1 Proposition 24 (p. 61), §8.3 Theorem 14 (p. 64), §8.5 Lemma 4 and Theorem 16 with Exercise 8.10 (pp. 66–67), and §18.1 (pp. 147–149).

**Source map for §13.4.5.1.** All archive paths are relative to `lean/` in `lean.tar.gz` (SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), with `CT/` abbreviating `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/`. Author-level local R3 (`[Lean, read]`) covers the A2 declarations in the first nine rows; pinned Mathlib supplies stay `[Lean]`, independent review of §13.4.5.1 and Lean kernel replay remain `[Open]`, while Lemma 13.10's two integer-descent helpers are read at local R3 in [§13.4.5.2](#13452-integer-descent-of-algebraic-integer-relations-and-integrality-of-virtual-character-pairings) below.

| Declaration / role | Pinned path and lines | Status |
| --- | --- | --- |
| `AbByP.subgroup` and `T` wrapper | `CT/IsAbelianByPrimePowerGroupSubgroup.lean:5–17`, `CT/IsAbelianByPrimePowerGroupSubgroupStatement.lean:6–7` | `[Lean, read]` (Lemma 13.4.5.4(1)) |
| `UnimodularLatticeLemma.main`, `exists_common_eigenvector_of_commute`, `exists_character_eigenvector_of_commute` | `CT/Imports.lean:5–52`, `CT/ExistsCharacterEigenvectorOfCommutingRepresentat.lean:6–16,18–37` | `[Lean, read]` (Lemma 13.4.5.4(2)) |
| `GlobalTheory.BI.commute_all` and `T` wrapper | `CT/CommuteImageAbelianByPrimePowerOfNormalCentral.lean:6–75`, `CT/CommuteImageAbelianByPrimePowerOfNormalCentralStatement.lean:6–7` | `[Lean, read]` (Lemma 13.4.5.4(3)) |
| `invariant_eq_top_of_irreducible`, `finrank_eq_one_or_imprimitive`, `exists_monomial_basis_of_imprimitive` | `CT/InvariantEqTopOfIrreducible.lean:10–17,19–112`, `CT/ExistsMonomialBasisOfImprimitive.lean:8–41` | `[Lean, read]` (Lemma 13.4.5.4(4)) |
| `exists_monomial_basis_of_isCompl`, `CuspGL.exists_monomial_basis_of_abByP`, and `T` wrapper | `CT/ExistsMonomialBasisAbelianByPrimePower.lean:11–37,39–108`, `CT/ExistsMonomialBasisAbelianByPrimePowerStatement.lean:7–8` | `[Lean, read]` (Theorem 13.4.5.5, Input 1) |
| `orbProd`, `GoodRep`, `finrank_eq_card`, `mem_eigenspace_iff`, `MonoEigen.finrank_eigenspace_monomial_lift`, and `T` wrapper | `CT/FinrankEigenspaceMonomialMatrixLift.lean:8–167`, `CT/FinrankEigenspaceMonomialMatrixLiftStatement.lean:7–8` | `[Lean, read]` (Lemma 13.4.5.6(1)) |
| `CuspGL.sum_roots_charpoly_eq_finsum_eigenspace` and `T` wrapper | `CT/SumCharpolyRootsEqFinsumEigenspaceFinrank.lean:8–48`, `CT/SumCharpolyRootsEqFinsumEigenspaceFinrankStatement.lean:7–8` | `[Lean, read]` (Lemma 13.4.5.6(2)) |
| `ncard_pow_eq_one`, `bijOn_pow_eq_one`, `MonoTrace.trace_lift_monomial`, and `T` wrapper | `CT/TraceLiftMonomialMatrixEqSumEigenvalues.lean:10–20,22–40,42–64`, `CT/TraceLiftMonomialMatrixEqSumEigenvaluesStatement.lean:7–8` | `[Lean, read]` (Lemma 13.4.5.6(3), Theorem 13.4.5.7, Input 2) |
| `basis_smul_eq_smul_cancel`, `isChar_brauerLift`, `powerSum_roots_charpoly_mem_virt_of_abByP`, `powerSum_roots_charpoly_mem_virt_of_split` | `CT/IsCharacterBrauerLiftAbelianByPrimePower.lean:10–20,22–74`, `CT/RootPowerSumCharpolyMemVirtualCharactersGL.lean:143–185` | `[Lean, read]` (Proposition 13.11 consumer handoff to $R(H)$) |
| Pinned Mathlib group, representation, eigenspace, and root-of-unity interfaces | `Mathlib/GroupTheory/SchurZassenhaus.lean:277` (`exists_right_complement'_of_coprime`); `Mathlib/GroupTheory/PGroup.lean:309` (`center_nontrivial`); `Mathlib/RepresentationTheory/Subrepresentation.lean:31,55`, `Irreducible.lean:30`, `Semisimple.lean:34`, `Maschke.lean:162,184` (`exists_isCompl` / `IsSemisimpleRepresentation`); `Mathlib/LinearAlgebra/Eigenspace/Triangularizable.lean:63` (`exists_eigenvalue`), `Basic.lean:609` (`mapsTo_maxGenEigenspace_of_comm`), `Pi.lean:90` (`independent_iInf_maxGenEigenspace_of_forall_mapsTo`), `Semisimple.lean:72` (`maxGenEigenspace_eq_eigenspace`), `Zero.lean:202` (`finrank_maxGenEigenspace_eq`); `Mathlib/LinearAlgebra/Semisimple.lean:218` (`isSemisimple_of_squarefree_aeval_eq_zero`); `Mathlib/Algebra/DirectSum/Module.lean:471,512` (`collectedBasis`, `isInternal_submodule_of_iSupIndep_of_iSup_eq_top`); `Mathlib/FieldTheory/Separable.lean:414` (`separable_X_pow_sub_C`); `Mathlib/RingTheory/RootsOfUnity/EnoughRootsOfUnity.lean:33` (`exists_primitiveRoot`); `Mathlib/LinearAlgebra/Matrix/Charpoly/Eigs.lean:101` (`trace_eq_sum_roots_charpoly`); `Mathlib/LinearAlgebra/Charpoly/ToMatrix.lean:43,94` (`charpoly_toMatrix`, `charpoly_toLin'`) | `[Lean]` |

#### 13.4.5.2 Integer descent of algebraic-integer relations and integrality of virtual-character pairings

**Motivation.** The global test of Lemma 13.10 ends with an identity $1=\sum_i r_i a_i$ in which the $a_i$ are induced virtual characters and the coefficients $r_i$ are algebraic integers, not integers: they are the roots of unity $\zeta^{-j}$ of the local witnesses. Green's parametrization needs the unit $1$ in the **integer** span of the $a_i$, because the Möbius recursion of Proposition 13.6 subtracts virtual characters and only integer combinations of virtual characters stay virtual. Two facts convert the algebraic-integer relation into an integer one. The first is purely arithmetic: any relation with algebraic-integer coefficients between integer vectors can be replaced by one with integer coefficients (the retraction of Lemma 13.10's third paragraph). The second is representation-theoretic: the pairing $\sum_{g}u(g)\overline{v(g)}$ of two virtual characters is an integer multiple of $|G|$, so that pairing the relation against a suitable virtual character turns it into a relation between integers. Section 13.4.5 recorded the Lean bodies of both facts as `[Lean]`/`[Open]` at statement level. This subsection reads them and their assembly `one_mem_of_integral_combination`, which is the Lean form of the paragraph of Lemma 13.10 that begins "Write $1=\sum_i r_i a_i$". Everything below is `[Lean, read]` at author-level local R3 unless marked otherwise; the two consumers of the assembly on the (I6) path are named in Remark 3.

**Example 13.4.5.8 (a retraction of integer vectors in $\mathbb Z[\zeta]$).** `[Expository]` Let $\zeta$ be a primitive cube root of unity, so $\zeta^2=-1-\zeta$, and take two coefficients $r_1=\zeta$, $r_2=\zeta^2$. For an integer vector $m=(m_1,m_2)$ the combination $f(m)=\zeta m_1+\zeta^2 m_2=-m_2+(m_1-m_2)\zeta$ is an integer exactly when $m_1=m_2$, and then $f(m)=-m_1$. Thus the lattice $K$ of integer vectors with integer value is the diagonal $\{(t,t)\}$, and the quotient $\mathbb Z^2/K\cong\mathbb Z$ via $m\mapsto m_1-m_2$ is torsion-free: if $n\,m\in K$ with $n\neq0$ then $n(m_1-m_2)=0$, so $m\in K$. A retraction is an integer vector $c=(c_1,c_2)$ with $c_1m_1+c_2m_2=f(m)$ for all $m\in K$, that is, $c_1+c_2=-1$. Any such $c$ works, for instance $(-1,0)$, $(0,-1)$ or $(-2,1)$; the vector $(1,1)$ does not. So a retraction is far from unique, and the theorem below only asserts existence. Given a relation $\zeta m_1+\zeta^2m_2=d$ with $m_i,d\in\mathbb Z$, for example $2\zeta+2\zeta^2=-2$, the retraction $c=(-1,0)$ returns $c\cdot m=-2=d$. The box $-6\le m_i\le 6$ was checked exactly in `check_examples.py` (run directory).

**Example 13.4.5.9 (pairings in $\mathrm{GL}_2(\mathbb F_3)$ and a non-virtual contrast).** `[Expository]` Return to Example 13.9, where $S_4=1+\epsilon+T-\epsilon T$ on $G=\mathrm{GL}_2(\mathbb F_3)$ with $|G|=48$. All four functions are pulled back from $\mathfrak S_4$ and take the same value at $g$ and $-g$, so a sum over $G$ is twice the sum over $\mathfrak S_4$ weighted by class sizes. Pairing $S_4$ against $T$ with the table of Example 13.9,
$$\sum_{g\in G}S_4(g)\overline{T(g)}=2\bigl(1\cdot2\cdot3+6\cdot2\cdot1+3\cdot2\cdot(-1)+8\cdot2\cdot0+6\cdot(-2)\cdot(-1)\bigr)=2\cdot24=48=1\cdot|G|.$$
The proof below reaches the same integer by writing both arguments as differences of genuine characters, $S_4=a_1-a_2$ with $a_1=1+\epsilon+T$, $a_2=\epsilon T$, and $T=b_1-b_2$ with $b_1=T$, $b_2=0$. The four pairings of genuine characters are natural multiples of $|G|$: $\langle a_1,b_1\rangle=1$, $\langle a_1,b_2\rangle=\langle a_2,b_1\rangle=\langle a_2,b_2\rangle=0$, and $m=1-0-0+0=1$. Likewise $\sum_g|S_4(g)|^2=4|G|$, reflecting four distinct irreducible constituents with coefficients $\pm1$. The integrality is a genuine test. On $C_2\times C_2$ the class function $\phi$ equal to half the regular character (Remark 1 of §13.4.5) pairs with the trivial character to $\sum_g\phi(g)=2=\tfrac12|G|$, so $\phi$ is not virtual, in agreement with its half-integer coefficients. These three sums are verified exactly in `check_examples.py`.

**Definition 13.4.5.10 (the Lean objects).** `GlobalTheory.BI.IsChar ℂ ℂ χ` (`AbByPOfComm.lean:5–6`) says that $\chi:G\to\mathbb C$ is the character of some representation $\rho:G\to\mathrm{GL}_n(\mathbb C)$, and `Virt ℂ ℂ G` (`:11–12`) is the additive subgroup generated by such $\chi$; these are the genuine characters and $R(G)$ of Definition 13.4. The normalized pairing `pair a b` (`:21–22`) is $|G|^{-1}\sum_g a(g)\,b(g^{-1})$; the unnormalized sums below use `∑ᶠ` over a `Finite` group and `Nat.card G` for $|G|$. The two statements read here are:

- `T.exists_int_relation_of_isIntegral_relation` (`ExistsIntRelationOfIsIntegralRelationStatement.lean:7–8`, wrapping `CuspGL.exists_int_retraction_of_isIntegral`, `ExistsIntRelationOfIsIntegralRelation.lean:20–22`): for a finite index type $\iota$ and $r:\iota\to\mathbb C$ with every $r_i$ integral over $\mathbb Z$, there is $c:\iota\to\mathbb Z$ such that for **all** $m:\iota\to\mathbb Z$ and $d\in\mathbb Z$, $\sum_i r_i m_i=d$ implies $\sum_i c_im_i=d$. One vector $c$ serves every relation at once; the prose of Lemma 13.10 retracts a single relation.
- `T.virtualCharacter_inner_eq_int_mul_card` (`VirtualCharacterInnerEqIntMulCardStatement.lean:7–8`, wrapping `BI.finsum_mul_star_virt_int`, `VirtualCharacterInnerEqIntMulCard.lean:23–25`): for a finite group $G$ and $a,b\in\mathrm{Virt}(\mathbb C,\mathbb C,G)$ there is $m\in\mathbb Z$ with $\sum_g a(g)\,\overline{b(g)}=m\,|G|$.

Both wrappers are `first | exact @… | exact … | (intros; apply … <;> assumption)` tactic blocks that discharge the `T` statement by the named lemma, so the content is in the two proof files.

**Lemma 13.4.5.11 (a rational algebraic integer is an integer; `exists_int_eq_of_isIntegral_of_mul_eq_int`, `ExistsIntRelationOfIsIntegralRelation.lean:8–18`).** Let $x\in\mathbb C$ be integral over $\mathbb Z$ and suppose $nx=k$ with $n,k\in\mathbb Z$, $n\neq0$. Then $x\in\mathbb Z$.

*Proof.* Since $n\ne0$ in $\mathbb C$ (`:10`), $x$ is the image of the rational number $k/n$ under $\mathbb Q\to\mathbb C$ (`hq`, `:11–13`). Integrality transfers along the injective algebra map $\mathbb Q\to\mathbb C$ (`isIntegral_algebraMap_iff`, `:14`), so $k/n$ is integral over $\mathbb Z$ as an element of $\mathbb Q$. Because $\mathbb Z$ is integrally closed in its fraction field $\mathbb Q$, `IsIntegrallyClosed.isIntegral_iff` (`Mathlib/RingTheory/IntegralClosure/IntegrallyClosed.lean:248`, with the pinned instance making $\mathbb Z$ integrally closed, both `[Lean]`) produces $j\in\mathbb Z$ mapping to $k/n$ (`:15`); then $(j:\mathbb C)=x$ (`:16–18`). $\square$

This is the sentence "a rational algebraic integer is an integer" of Lemma 13.10, and the same fact Serre invokes as $\mathbb Q\cap A=\mathbb Z$ in the proof of his Theorem 18′ [SerreLinearReps, §10.2, p. 75](https://doi.org/10.1007/978-1-4684-9458-7).

**Theorem 13.4.5.12 (integer retraction of algebraic-integer relations; `exists_int_retraction_of_isIntegral`, `ExistsIntRelationOfIsIntegralRelation.lean:20–78`).** Let $\iota$ be finite and $r:\iota\to\mathbb C$ with each $r_i$ integral over $\mathbb Z$. There is $c:\iota\to\mathbb Z$ such that every relation $\sum_i r_im_i=d$ with $m\in\mathbb Z^\iota$, $d\in\mathbb Z$ implies $\sum_ic_im_i=d$.

*Proof.* *Step 1: the evaluation map (`:25–33`).* Let $f:\mathbb Z^\iota\to\mathbb C$ be the $\mathbb Z$-linear map $m\mapsto\sum_i r_i m_i$, built as `Fintype.linearCombination ℤ r` (`Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean:314`, with `Fintype.linearCombination_apply` at `:319`; the archive's `hf` at `:26–28` restates it with the factors in the order $r_i\cdot m_i$). Every value $f(m)$ is integral over $\mathbb Z$ (`hfi`, `:29–33`): a finite sum of products of the integral $r_i$ with the integers $m_i$ (`IsIntegral.sum`, `IsIntegral.mul`, `isIntegral_algebraMap`).

*Step 2: the lattice of integer-valued vectors (`:34–37`).* Let $K\le\mathbb Z^\iota$ be the preimage under $f$ of the image of $\mathbb Z$ in $\mathbb C$ (`K`, the comap of `LinearMap.range (Algebra.linearMap ℤ ℂ)`). Then $m\in K$ if and only if $f(m)$ is an integer (`hK`). In Example 13.4.5.8 this is the diagonal.

*Step 3: $\mathbb Z^\iota/K$ is torsion-free (`:38–49`).* By `Module.IsTorsionFree.of_smul_eq_zero` (`Mathlib/Algebra/Module/Torsion/Free.lean:157`) it suffices to show that $n\cdot[m]=0$ with $n\neq0$ forces $[m]=0$. Lifting $x=[m]$ along the surjection `K.mkQ` (`:44`), the hypothesis says $n\,m\in K$, so $n\,f(m)=k$ for some integer $k$ (`:45–47`). Since $f(m)$ is integral by Step 1, Lemma 13.4.5.11 gives $f(m)\in\mathbb Z$, that is, $m\in K$ (`:48–49`).

*Step 4: a splitting of the quotient (`:50`).* The quotient $\mathbb Z^\iota/K$ is finitely generated (as a quotient of $\mathbb Z^\iota$) and torsion-free over the principal ideal domain $\mathbb Z$, hence free (`Module.free_of_finite_type_torsion_free'`, `Mathlib/LinearAlgebra/FreeModule/PID.lean:387`) and therefore projective (`Module.Projective.of_free`, `Mathlib/Algebra/Module/Projective.lean:161`). The lifting property of projective modules (`Module.projective_lifting_property`, `Projective.lean:91`) applied to the surjection `K.mkQ` and the identity of the quotient gives a $\mathbb Z$-linear $s:\mathbb Z^\iota/K\to\mathbb Z^\iota$ with `K.mkQ ∘ₗ s = id` (`hs`). These three Mathlib facts are used at statement level (`[Lean]`); the chapter does not read their proofs.

*Step 5: the retraction onto $K$ (`:51–64`).* Put $p=\mathrm{id}-s\circ\mathrm{mkQ}:\mathbb Z^\iota\to\mathbb Z^\iota$. For every $m$, $\mathrm{mkQ}(p\,m)=\mathrm{mkQ}(m)-\mathrm{mkQ}(m)=0$, so $p\,m\in K$ (`hp`, `:52–58`); and if $m\in K$ then $\mathrm{mkQ}(m)=0$, so $p\,m=m$ (`hp'`, `:59–64`). Thus $p$ is a linear projection of $\mathbb Z^\iota$ onto $K$.

*Step 6: the integer coefficients (`:65`).* For each $i$, $p(e_i)\in K$ where $e_i$ is the $i$th unit vector (`Pi.single i 1`), so $f(p(e_i))$ is an integer; call it $c_i$ (`choose c hc`).

*Step 7: every relation descends (`:66–78`).* Let $\sum_i r_im_i=d$. Then $f(m)=d$ is an integer, so $m\in K$ (`hm`, `:67`). Writing $m=\sum_i m_ie_i$ (`hdec`, `:68–70`) and using linearity of $f\circ p$, $\sum_ic_im_i=\sum_i m_i\,f(p(e_i))=f(p\,m)$ in $\mathbb C$ (`key`, `:71–76`). Since $m\in K$, $p\,m=m$ and $f(m)=d$ (`:77`), so $\sum_ic_im_i=d$ after casting back to $\mathbb Z$ (`:78`). $\square$

*Comparison with the prose and with Serre.* Lemma 13.10 retracts on the coefficient side: the $\mathbb Z$-module $M$ generated by $1$ and the $r_i$ has torsion-free, hence free, quotient $M/\mathbb Z$, and a lifted basis gives an additive retraction $M\to\mathbb Z$ fixing $1$. Serre's Lemma 5 (p. 75) is the same construction for the ring $A$ of $g$th roots of unity, with the conclusion $(A\otimes V_p)\cap R(G)=V_p$. The archive retracts on the vector side instead: it projects the lattice $\mathbb Z^\iota$ onto the sublattice $K$ of integer-valued combinations. Both routes rest on the single Mathlib fact that a finitely generated torsion-free $\mathbb Z$-module is free, and both need only Lemma 13.4.5.11 from arithmetic. The vector-side version has the advantage that $c$ is independent of the relation.

**Lemma 13.4.5.13 (pairings of genuine characters are natural multiples of $|G|$; `exists_nat_sum_mul_apply_inv_eq_mul_card`, `VirtualCharacterInnerEqIntMulCard.lean:11–19`).** Let $G$ be a finite group and $x,y$ genuine characters. Then $\sum_g x(g)\,y(g^{-1})=n\,|G|$ for some $n\in\mathbb N$.

*Proof.* The second clause of `pair_add_nat_pos_symm` (`FiniteGroupFunctionPairingAddNatPosSymm.lean:22`, proved at `:30–34` from `character_pairing_eq_finrank_hom`, `:7–20`, which rests on Mathlib's `Representation.card_inv_mul_sum_char_mul_char_eq_finrank`, `Mathlib/RepresentationTheory/Character.lean:115`) gives $n\in\mathbb N$ with `pair x y` $=n$, where $n$ is the dimension of the space of intertwiners (`:14`). Unfolding `pair`, converting `∑ᶠ` to a finite sum (`:15–16`), and multiplying through by $|G|\ne0$ (`:17–19`) gives the claim. This lemma and its supplier were read in Section 13.4.13 (Lemma 13.44(2)); only the interface is used here. $\square$

**Theorem 13.4.5.14 (integrality of virtual-character pairings; `finsum_mul_star_virt_int`, `VirtualCharacterInnerEqIntMulCard.lean:23–40`).** Let $G$ be a finite group and $a,b\in\mathrm{Virt}(\mathbb C,\mathbb C,G)$. Then $\sum_g a(g)\,\overline{b(g)}=m\,|G|$ for some $m\in\mathbb Z$.

*Proof.* Equip $G$ with the `Fintype` structure of a finite type (`:27`). Since $b$ is virtual, $\overline{b(g)}=b(g^{-1})$ for all $g$ (`star_virt_eq_inv`, `:28`; this is Lemma 13.28 of Section 13.4.10), and the `∑ᶠ` becomes a finite sum of $a(g)\,b(g^{-1})$ (`:29–30`). Write $a=a_1-a_2$ and $b=b_1-b_2$ with $a_1,a_2,b_1,b_2$ genuine (`mem_virt_iff_sub`, `MemVirtualCharactersIffSubCharacters.lean:7–8`, `:31–32`; read in Section 13.4.11 inside Proposition 13.35). Lemma 13.4.5.13 gives natural numbers $n_{11},n_{12},n_{21},n_{22}$ with $\sum_g a_i(g)\,b_j(g^{-1})=n_{ij}|G|$ (`:33–36`). Take $m=n_{11}-n_{12}-n_{21}+n_{22}$ (`:37`); bilinearity of the sum (`sub_mul`, `mul_sub`, `Finset.sum_sub_distrib`) and `ring` close the identity (`:38–40`). Example 13.4.5.9 is this computation with $n_{11}=1$ and the other three zero. $\square$

**Proposition 13.4.5.15 (the unit descends to the integer span; `one_mem_of_integral_combination`, `OneMemVirtualCharactersOfIntegralCombination.lean:9–53`, wrapper `T.one_mem_virtualCharacters_of_integral_combination`, `…Statement.lean:7–8`).** Let $G$ be a finite group, $S\le\mathrm{Virt}(\mathbb C,\mathbb C,G)$ an additive subgroup, $\iota$ finite, $r_i\in\mathbb C$ integral over $\mathbb Z$ and $s_i\in S$ with $\sum_i r_i\,s_i(g)=1$ for every $g$. Then the constant function $1$ lies in $S$.

*Proof.* This is the third paragraph of the proof of Lemma 13.10, with $a_i=s_i$ and $A$ replaced by the subgroup $S$. Theorem 13.4.5.12 gives integers $c_i$ retracting every relation among the $r_i$ (`:13`). The constant $1$ is the trivial character, hence virtual (`isChar_one`, `AbByPOfComm.lean:27–30`; `:14`), and $\sum_i c_is_i\in S$ (`:15`). Put $f=\sum_ic_is_i-1$, a virtual character (`:16–17`). By Theorem 13.4.5.14 there are integers $m_i$ and $d$ with $\sum_g s_i(g)\overline{f(g)}=m_i|G|$ and $\sum_g\overline{f(g)}=d\,|G|$ (`:19–20`). Pairing the hypothesis $\sum_ir_is_i=1$ against $f$ and cancelling $|G|\neq0$ (`:18`) gives the algebraic-integer relation $\sum_i r_im_i=d$ (`h1`, `:22–28`; the sums over $i$ and $g$ are interchanged at `:26`). The retraction turns it into $\sum_ic_im_i=d$ (`h2`, `:29`). Now expand $\sum_g f(g)\overline{f(g)}$ using $f(g)=\sum_ic_is_i(g)-1$ (`hfg`, `:30–32`): it equals $\sum_ic_i\,m_i|G|-d\,|G|=0$ (`h3`, `:33–41`). The summands are $|f(g)|^2\ge0$ (`Complex.mul_conj`, `:42–47`), so each vanishes (`:48–51`), $f=0$, and $1=\sum_ic_is_i\in S$ (`:52–53`). $\square$

**Remarks.**

1. *Deleted hypotheses.* Without integrality of the $r_i$, Theorem 13.4.5.12 fails: the relation $\tfrac12\cdot2=1$ has no integer $c$ with $2c=1$. Without virtuality of both arguments, Theorem 13.4.5.14 fails, as the half-regular character of $C_2\times C_2$ in Example 13.4.5.9 shows; virtuality of only one argument is also insufficient (pair $\phi$ with $1$ there). The proof of Theorem 13.4.5.14 uses virtuality of $b$ twice: once for $\overline{b(g)}=b(g^{-1})$ and once for the decomposition $b=b_1-b_2$. In Proposition 13.4.5.15 the subgroup $S$ must lie inside $\mathrm{Virt}$ only so that $f$ is virtual; the final membership $1\in S$ then follows from $f=0$, not from any property of $\mathrm{Virt}$. Finiteness of $G$ enters through $|G|\neq0$ and the conversion of `∑ᶠ` to a finite sum.

2. *What the integrality does and does not say.* Theorem 13.4.5.14 is a necessary condition for virtuality and is used here only as such: it is never applied to the lifted power sums $S_k$ directly (Remark 2 of §13.4.5). The integer $m$ is $\sum_\chi u_\chi v_\chi$ for the integer coefficient vectors of $u$ and $v$ in the irreducible basis, but the archive proof avoids the irreducible basis entirely and reaches $m$ through the four dimensions of intertwiner spaces, which is why only Lemma 13.44(2)'s interface is needed.

3. *Consumers and reading levels.* The (I6) consumer is `one_mem_closure_ind_centralByPrime` (`OneMemClosureInducedCentralByPrimePower.lean:13–67`, read in Section 13.4.5): at `:61–63` it extracts from `Submodule.mem_span_set'` a finite family of algebraic integers $r_i$ (elements of the subtype of integral complex numbers, `(r i).2` supplying integrality) and induced virtual characters $s_i$ with $\sum_ir_is_i=1$, and applies Proposition 13.4.5.15 with $S$ the additive closure of the induced functions (`hJV` is $S\le\mathrm{Virt}$). The pairing theorem has three further direct consumers: `ExistsIntCoeffPrimitiveGLCharacter.lean:31` (Lemma 13.44(2), Section 13.4.13), `ExistsLabel.lean:73` (Theorem 13.54, Step 3, Section 13.4.14), and `FinsumSemidirectCosetPairingNeZero.lean:27` (`finsum_coset_pair_ne_zero`, outside the path of this chapter and not read). With this subsection, the two statement-level items of the final paragraph of Section 13.4.5 become author-level local `[Lean, read]`; the Mathlib facts of Step 4 and the integrally-closed instance of Lemma 13.4.5.11 stay `[Lean]` at statement level, except `Character.lean`, whose relevant lines were read in Section 13.4.15. Reading the source and building the book is not a Lean kernel check; different-source secondary review sustained the proofs, Lean mappings, and worked examples of this subsection, and its ledger and attribution sync is incorporated here.

4. *Literature.* The descent from algebraic-integer to integer coefficients is the Roquette and Brauer–Tate simplification of Brauer's induction theorem as presented by Serre: Theorem 18′ and Lemma 5, [SerreLinearReps, §10.2, printed p. 75](https://doi.org/10.1007/978-1-4684-9458-7), with Theorems 19–20 (pp. 78–79) stating the induction theorem itself; Serre attributes the proof of Theorem 18′ to P. Roquette, *Arithmetische Untersuchung des Charakterringes einer endlichen Gruppe*, J. Reine Angew. Math. 190 (1952), 148–168 ([doi:10.1515/crll.1952.190.148](https://doi.org/10.1515/crll.1952.190.148)), and to R. Brauer and J. Tate, *On the characters of finite groups*, Ann. of Math. 62 (1955), 1–7 ([doi:10.2307/2007097](https://doi.org/10.2307/2007097)), of which only the bibliographic records were checked [Paper]. Green's own appeal to Brauer's characterization is Remark 3 of §13.4.5.

**Source map for §13.4.5.2.** All archive paths are relative to `lean/` in `lean.tar.gz` (SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), with `CT/` abbreviating `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/`. The hand calculations are `[Expository]` and were checked exactly in `check_examples.py` in the run directory.

| Declaration / role | Pinned path and lines | Status |
| --- | --- | --- |
| `IsChar`, `Virt`, `pair`, `isChar_one` | `src/Development/AbelianVarietyTheory/Definitions/CommutativeAlgebra/AbByPOfComm.lean:5–12, 21–22, 27–30` | Definitions |
| `exists_int_eq_of_isIntegral_of_mul_eq_int`, `CuspGL.exists_int_retraction_of_isIntegral`, and `T` wrapper | `CT/ExistsIntRelationOfIsIntegralRelation.lean:8–18, 20–78`; `CT/ExistsIntRelationOfIsIntegralRelationStatement.lean:7–8` | `[Lean, read]` (Lemma 13.4.5.11, Theorem 13.4.5.12) |
| `exists_nat_sum_mul_apply_inv_eq_mul_card`, `BI.finsum_mul_star_virt_int`, and `T` wrapper | `CT/VirtualCharacterInnerEqIntMulCard.lean:11–19, 23–40`; `CT/VirtualCharacterInnerEqIntMulCardStatement.lean:7–8` | `[Lean, read]` (Lemma 13.4.5.13, Theorem 13.4.5.14) |
| `BI.one_mem_of_integral_combination` and `T` wrapper | `CT/OneMemVirtualCharactersOfIntegralCombination.lean:9–53`; `CT/OneMemVirtualCharactersOfIntegralCombinationStatement.lean:7–8` | `[Lean, read]` (Proposition 13.4.5.15) |
| Consumer on the (I6) path: `one_mem_closure_ind_centralByPrime` | `CT/OneMemClosureInducedCentralByPrimePower.lean:61–67` | `[Lean, read]` (Section 13.4.5) |
| Inherited interfaces: `star_virt_eq_inv`, `mem_virt_iff_sub`, `pair_add_nat_pos_symm` | `CT/StarVirtualCharacterEqApplyInv.lean:10`; `CT/MemVirtualCharactersIffSubCharacters.lean:7–8`; `CT/FiniteGroupFunctionPairingAddNatPosSymm.lean:7–20, 22–34` | `[Lean, read]` in Sections 13.4.10, 13.4.11, 13.4.13 |
| Other consumers of the pairing theorem | `CT/ExistsIntCoeffPrimitiveGLCharacter.lean:31`; `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabel.lean:73`; `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumSemidirectCosetPairingNeZero.lean:27` | Call sites (the third not read) |
| Pinned Mathlib interfaces | `Mathlib/RingTheory/IntegralClosure/IntegrallyClosed.lean:248` (`IsIntegrallyClosed.isIntegral_iff`); `Mathlib/Algebra/Module/Torsion/Free.lean:157` (`IsTorsionFree.of_smul_eq_zero`); `Mathlib/LinearAlgebra/FreeModule/PID.lean:387` (`free_of_finite_type_torsion_free'`); `Mathlib/Algebra/Module/Projective.lean:91, 161` (`projective_lifting_property`, `Projective.of_free`); `Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean:314, 319` (`Fintype.linearCombination`); `Mathlib/RepresentationTheory/Character.lean:115` | `[Lean]` statement level (`Character.lean` read in Section 13.4.15) |

---

### 13.4.6 The Gram matrix and Fourier expansion of primitive class functions

The invariant-subspace recursion supplies a function on every endomorphism of a finite vector space. Its pairings on the invertible elements serve two purposes. They measure the size of the function, and they determine whether two labels give the same function on the group. The production proof goes through characteristic-polynomial fibers and then through Fourier analysis on a single finite-field torus.

**Example (rank two, by hand) [Expository].** Take $F=\mathbb F_3$, $K=F[i]$ with $i^2=-1$, and $z=1+i$. Since $z^2=-i$ and $z^4=-1$, $z$ generates $K^\times$. Write $\omega=\theta(z)$, a primitive eighth root. Let $R_k$ be the sum of the $k$th powers of the lifted roots and let $\psi_k$ be its invariant-subspace inverse. On a line with eigenvalue $a$ this inverse is $\theta(a)^k$. In rank two the recursion subtracts one such term per invariant line.

| Type | Class size (per label) | $R_k$ | $\psi_k$ |
|---|---:|---|---|
| Scalar $aI$, two choices | 1 | $2\theta(a)^k$ | $-2\theta(a)^k$ |
| One Jordan block with eigenvalue $a$, two choices | 8 | $2\theta(a)^k$ | $\theta(a)^k$ |
| Distinct eigenvalues $1,-1$ | 12 | $1+(-1)^k$ | $0$ |
| Irreducible characteristic polynomial, $j=1,2,5$ | 6 | $\omega^{jk}+\omega^{3jk}$ | $\omega^{jk}+\omega^{3jk}$ |

There are four, one, two and zero invariant lines in the four rows. The centralizers have orders $48$, $3(3-1)$, $(3-1)^2$ and $3^2-1$ respectively. In the last case a commuting map is multiplication by an element of $K$, since the matrix generates the field algebra. The class sizes sum to $48$. The last row labels are representatives of the exponent pairs $(1,3),(2,6),(5,7)$.

Put $t_k(j)=\omega^{jk}+\omega^{3jk}$. The scalar and Jordan contributions to the unnormalized mixed pairing are $(-2+8)2\theta(a)^k\overline{\theta(a)^l}$ for each $a$. At $j=0,4$ this is $3t_k(j)\overline{t_l(j)}$. Each irreducible pair contributes $6t_k(j)\overline{t_l(j)}$, or $3$ times the summand at each of its two roots. Thus the pairing is $3\sum_{j=0}^7 t_k(j)\overline{t_l(j)}$. Summing the four geometric series gives $48(\mathbf 1_{k=l}+\mathbf 1_{3k=l})$, with labels taken modulo eight. Here $\theta(-1)=\omega^4=-1$. The same answer holds for the self-family pairing: the scalar and Jordan contributions there are $(4+8)\theta(a)^k\overline{\theta(a)^l}$. In the order $0,1,2,3,4,5,6,7$, the **normalized Gram matrix** is

$$
\begin{pmatrix}
2&0&0&0&0&0&0&0\\
0&1&0&1&0&0&0&0\\
0&0&1&0&0&0&1&0\\
0&1&0&1&0&0&0&0\\
0&0&0&0&2&0&0&0\\
0&0&0&0&0&1&0&1\\
0&0&1&0&0&0&1&0\\
0&0&0&0&0&1&0&1
\end{pmatrix}.
$$

Multiply by $48$ for the archive pairing. The trivial torus character $k=0$ is nonregular. Both Frobenius indices fix it, so its normalized squared norm is $2$ and the norm-one input to the character argument is unavailable. The Gram formula and expansion still apply. Even this one label exhibits the role of the primary reducible fibers: the scalar and Jordan elements contribute $24$ to its squared norm before normalization.

In rank one over the same field, $\psi_0=R_0$ takes values $(1,1)$ on $(1,-1)$ and $\psi_1=R_1$ takes $(1,-1)$. The two sums of squares are $2$ and the cross sum is $1-1=0$. The unnormalized matrix is $2I_2$, and for $\varphi$ taking values $(u,v)$ the expansion is $2\varphi=(u+v)\psi_0+(u-v)\psi_1$. There are no proper nonzero subspaces and every invertible class is elliptic.

**Definitions.** Let $F=\mathbb F_q$, let $V$ be finite-dimensional, and put $G=\mathrm{GL}(V)$ and $E=\operatorname{End}_F(V)$. Write $P_x=\operatorname{charpoly}(x)$. For $A\subseteq V$, put $H_A=\{h\in E:h(V)\subseteq A,\ h(A)=0\}$. A function $\varphi:E\to\mathbb C$ is primitive if $\sum_{h\in H_A}\varphi(x+h)=0$ whenever $0<A<V$ and $xA\subseteq A$. Class invariance means invariance under $G$-conjugation on all of $E$. The mass $M_\varphi(P)$ sums $\varphi$ over all $x\in E$ with $P_x=P$. A polynomial function $s$ is additive if $s(PQ)=s(P)+s(Q)$ on monic factors. The recursion is
$\psi_s(V,x)=s(P_x)-\sum_{W<V,\ xW\subseteq W}\psi_s(W,x|_W)$.
Write $B(\varphi,\eta)=\sum_{x\in G}\varphi(x)\overline{\eta(x)}$ for the archive's $\mathrm{ipGL}$, linear in its first variable. The normalized Hermitian pairing is $B/|G|$. A conjugacy-class sum for $B$ has weight $|G|/|C_G(x)|$ per representative. A polynomial fiber sum can contain several such classes.

Given a multiplicative monoid map $\theta:\overline F\to\mathbb C$ injective on nonzero elements, let $s_k(P)=\sum_\alpha\theta(\alpha)^k$, over roots with multiplicity, $R_k(x)=s_k(P_x)$ and $\psi_k=\psi_{s_k}(V,\cdot)$. These are defined on $E$. Root multiset addition under monic multiplication makes $s_k$ additive. Transport by a linear isomorphism preserves the recursion, by induction on dimension and the bijection of invariant subspaces.

**Lemma (replacement in the pairing).** For additive $s$ and primitive $\varphi:E\to\mathbb C$, one has $B(\varphi,\psi_s)=B(\varphi,s\circ P)$ in every dimension. Here $s\circ P$ means $x\mapsto s(P_x)$.

*Proof.* For $W<V$, denote the summand of the recursion by $r_W(x)$, extended by zero when $W$ is not stable. The term for $W=0$ is zero since $s(1)=s(1)+s(1)$. For $0<W<V$, let $b(x)=\mathbf 1_G(x)\overline{r_W(x)}$. Translation by $h\in H_W$ preserves stability of $W$, and for stable $W$ it preserves the diagonal blocks of $x$, hence invertibility and restriction to $W$. Therefore $b(x+h)=b(x)$. Translation in the finite set $E$ gives
$|H_W|\sum_{x\in E}\varphi(x)b(x)=\sum_{x\in E}b(x)\sum_{h\in H_W}\varphi(x+h)=0$.
For stable $W$ the inner sum is zero by primitivity, and otherwise $b(x)=0$. The cardinality is positive because $0\in H_W$, and its complex cast is nonzero. This disposes of each correction term. Class invariance and positive ambient dimension are unnecessary for this identity. $\square$

**Proposition (Gram and expansion).** Suppose $d=\dim_F V>0$ and $\theta$ is as in the definitions. Set $N=q^d-1$ and $m_{kl}=\#\{0\le i<d:kq^i\equiv l\pmod N\}$. For all nonnegative integers $k,l$,
$B(\psi_k,R_l)=B(\psi_k,\psi_l)=|G|m_{kl}$.
For every primitive class function $\varphi$ on $E$ and every $x\in G$,
$$
|G|d\,\varphi(x)=\sum_{k=0}^{N-1} B(\varphi,R_k)\psi_k(x).
$$
The statement uses arbitrary finite fields and imposes no regularity condition on $k$. The injectivity of $\theta$ and the full endomorphism hypotheses on $\varphi$ are retained from the producers.

*Proof.* We develop the polynomial and Fourier steps in the order needed by the Gram calculation and the expansion.

**Primitivity of the inverse.** The archive's dimension induction can be seen by summing the recursion over $x+H_A$ for stable $A$. Subspaces contained in $A$ contribute $|H_A|s(P_{x|_A})$ in total. For subspaces disjoint from $A$, fix their image $U\subseteq V/A$. Only quotient-stable $U$ can occur. Its lifts disjoint from $A$ are graphs of maps $U\to A$ after a splitting. For each graph, stability prescribes the restriction of $h:V/A\to A$ to $U$, leaving $|H_A|/q^{\dim A\,\dim U}$ choices. These choices all induce the quotient action on the graph. Counting the $q^{\dim A\,\dim U}$ graphs and summing over $U$ gives $|H_A|s(P_{x_{V/A}})$. For a proper $W$ with $0<W\cap A<W$, the stabilizing translations, if nonempty, form an affine space. Restricting its direction space to $W$ surjects onto $\operatorname{Hom}(W/(W\cap A),W\cap A)$ by extension from the image of $W$ in $V/A$. The fibers have equal size and the smaller-dimensional primitivity sum is zero. The zero subspace contributes zero in both sums. Since $P_x=P_{x|_A}P_{x_{V/A}}$ and all translations have the same characteristic polynomial, the two surviving contributions cancel the leading term. This proves primitivity for additive $s$.

**Polynomial support and the torus.** The condition $P(0)\ne0$ makes the entire fiber invertible by the determinant formula. Thus $B(\varphi,R_l)$ first groups into $M_\varphi(P)\overline{s_l(P)}$ over monic $P$ of degree $d$ with $P(0)\ne0$. An empty fiber has mass zero.

If $P_x=f^m Q$ with $f$ monic irreducible, $m>0$, $Q$ nonconstant and coprime to $f$, choose $A=\ker f(x)^m$. Bézout and Cayley–Hamilton give the primary splitting with complementary kernel $\ker Q(x)$. Both summands are nonzero, since each irreducible divisor of $P_x$ divides every annihilating polynomial, as seen by evaluating on a corresponding eigenvector over a splitting field. On the off-diagonal space $H_A$, the map $u\mapsto ux-xu$ is injective. A commuting $u$ induces an intertwiner from $V/A$ into $A$, which is zero by Bézout for their coprime annihilators. The map is consequently surjective. As $u^2=uxu=0$, conjugation by $1+u$ sends $x$ to $x+ux-xu$. The primitive sum is therefore $|H_A|\varphi(x)$, forcing pointwise vanishing.

The remaining polynomials have the form $P=f^m$ with $f(0)\ne0$. This includes the elliptic classes where $f$ is irreducible of degree $d$ and $m=1$. There the fiber is a single class with centralizer of order $N$, and $\psi_k(x)=R_k(x)$ by the absence of proper nonzero invariant subspaces. The primary powers with $m>1$ retain their full fiber mass. For $T=\mathbb F_{q^d}^{\times}\subset\overline F$, let $f_\alpha$ be the minimal polynomial of $\alpha\in T$, $e_\alpha=\deg f_\alpha$ and $m_\alpha=d/e_\alpha$. The positive integer $e_\alpha$ divides $d$. The roots of $f_\alpha$ are the distinct points in its length-$e_\alpha$ Frobenius orbit. The fiber of $\alpha\mapsto f_\alpha^{m_\alpha}$ over $f^m$ consists precisely of the roots of $f$. Each root occurs $m$ times in $f^m$, so the grouped pairing becomes
$$
B(\varphi,R_l)=\sum_{\alpha\in T}m_\alpha M_\varphi(f_\alpha^{m_\alpha})\overline{\theta(\alpha)^l}.
$$
This is the torus identity for any primitive class function. In particular the torus includes subfield points. Excluding them would lose the primary powers.

**Computing the mass of the inverse.** For monic $P$ let $\mu(P)=M_1(P)/|\mathrm{GL}_{\deg P}(F)|$ in the space of dimension $\deg P$. Use convolution $(a*b)(P)=\sum_{DE=P}a(D)b(E)$ over ordered monic factors, and write $\mathbf 1$ for the constant function on monic polynomials. Counting invariant $W$ together with $x$ implements convolution. In dimensions $\deg D=a$, $\deg E=b$, the two diagonal blocks have polynomials $D,E$ and the off-diagonal block has $q^{ab}$ choices. The number of $a$-planes times $q^{ab}$ is $|\mathrm{GL}_{a+b}(F)|/(|\mathrm{GL}_a(F)||\mathrm{GL}_b(F)|)$ by the stabilizer formula. Thus for a transport-invariant family $\Phi(W,x|_W)$, the normalized mass of its sum over stable $W$ is the convolution of the normalized masses of $\Phi$ with $\mu$. All group orders are positive, including the order one in dimension zero.

Apply the same count with $\Phi$ equal to the number of cyclic vectors for the restriction. For each $x$ every vector generates one stable subspace on which it is cyclic, so the sum over stable subspaces is $q^{\deg P}$. For fixed monic $D$ of degree $a$, pairs $(y,v)$ with $P_y=D$ and $v$ cyclic are in bijection with bases $(v,yv,\ldots,y^{a-1}v)$, since $D$ specifies the last column. This gives normalized mass one, including the empty basis for $a=0$. Hence $\mu(1)=1$ and $\sigma\mu=\mathbf 1*\mu$, where $(\sigma b)(P)=q^{\deg P}b(P)$.

Define $\Lambda_s(f^m)=s(f)$ for monic irreducible $f$ and $m>0$, and set it to zero elsewhere. By unique factorization, $s=\Lambda_s*\mathbf 1$ on monic polynomials. Set $L(P)=\Lambda_s(P)/(q^{\deg P}-1)$ for positive degree and $L(1)=0$. This last value is the zero value used in the archive's totalized division. The multiplier $\sigma$ distributes over convolution and multiplication by $s$ obeys the Leibniz rule for convolution, because degrees and $s$ add on factors. Write $U=s\mu$ pointwise and $W=L*\mu$. Then
$$
\sigma U=(\Lambda_s*\mathbf 1)*\mu+\mathbf 1*U,\qquad
\sigma W=(\Lambda_s*\mathbf 1)*\mu+\mathbf 1*W.
$$
The second identity uses $\sigma L=L+\Lambda_s$. Both functions vanish at $1$. By induction on $\deg P$, the difference satisfies $(q^{\deg P}-1)(U-W)(P)=0$ for $\deg P>0$: in $\mathbf 1*(U-W)$ the other terms have smaller degree. Every such divisor is positive. The recursion and stable-subspace count give $U=A*\mu$ where $A$ is the normalized mass of $\psi_s$. Comparing with $L*\mu$ and isolating the term with second factor $1$ gives $A=L$ by degree induction, since $\mu(1)=1$. In particular
$$
M_{\psi_s}(f^m)=\frac{|G|}{q^d-1}\,s(f)\quad\text{when }\deg(f^m)=d.
$$

**Gram calculation.** Insert this mass in the torus identity for $\psi_k$. The factor $m_\alpha$ repeats each of the $e_\alpha$ roots exactly $d/e_\alpha$ times. Hence
$$
B(\psi_k,R_l)=\frac{|G|}{N}\sum_{i=0}^{d-1}\sum_{\alpha\in T}
  \theta(\alpha)^{kq^i}\overline{\theta(\alpha)^l}.
$$
The multiplicative group of $K=\mathbb F_{q^d}$ is cyclic of order $N$. The integer $N$ is nonzero in $F$ (its image is $-1$) and in $\mathbb C$ (it is positive). A generator maps under $\theta$ to a primitive $N$th root, since injectivity on $T$ preserves its order. Values on $T$ have modulus one. With generator image $\omega$, the inner sum is the geometric series with ratio $\omega^{kq^i-l}$. The ratio-one branch gives $N$ and the other branch divides by a nonzero $1-\omega^{kq^i-l}$ and gives zero. Cancelling $N$ proves the mixed Gram formula. The replacement lemma gives the self-family formula. For a label orbit of length $r$, each reachable label occurs $d/r$ times in the $d$ indices. This is a count on exponents modulo $N$, independent of the earlier orbit length $e_\alpha$ of a field element.

**Why the pairings determine a function.** Fourier inversion recovers each $m_\alpha M_\varphi(f_\alpha^{m_\alpha})$ from $B(\varphi,R_l)$. In fact, multiply the torus identity by $\theta(\beta)^l$ and sum over $0\le l<N$. The ratio $\theta(\beta)\overline{\theta(\alpha)}$ is one exactly when $\beta=\alpha$, by injectivity. Every other geometric sum is zero and the diagonal gives $N$. Thus zero pairings imply zero primary mass, since each admissible $f^m$ has a root in $T$ and the positive integer $m=d/\deg f$ has nonzero complex cast.

To pass from mass zero to pointwise zero on a primary fiber, first consider a primitive class function vanishing on that fiber's semisimple points, the endomorphisms killed by $f$. Such vanishing propagates by induction on the codimension of $A=\ker f(x)$. For a nonsemisimple $x$, the subspace $A$ is proper and nonzero by nilpotence of $f(x)$. Every $x+h$ for $h\in H_A$ has the same characteristic polynomial and has $\ker f(x+h)\supseteq A$. Polynomial evaluations at $x+h$ and $x$ agree on $A$ and modulo $A$. When the kernels of $f$ agree, the kernels of every $f^j$ agree: for $j\ge1$, membership is tested by whether the evaluation of $f^{j-1}$ lands in $A$. Equal kernel dimensions give conjugacy, since on a cyclic block $F[X]/(f^b)$ the dimension for $f^j$ is $\deg(f)\min(j,b)$. Divide by $\deg f>0$ and take successive differences to recover the number of blocks of each size. In the primitive sum, the terms with strictly larger kernel vanish by induction, while the same-kernel terms equal the original value. Their count is positive by $h=0$, so the value is zero.

For a general $\varphi$, take $\pi=\psi_s$ for $s(P)=\deg P$. Its mass on this fiber is $|G|\deg f/N\ne0$. Consequently its value at a semisimple point $x_0$ is nonzero, by the preceding propagation argument. The semisimple points with polynomial $f^m$ form one conjugacy class, since their $F[X]$-module is $(F[X]/(f))^m$. The function $\pi(x_0)\varphi-\varphi(x_0)\pi$ is primitive and vanishes on this class, hence on the entire fiber. Taking the mass and using $M_\varphi(P)=0$ gives $\varphi(x_0)=0$, then $\pi(x_0)\ne0$ gives $\varphi=0$ on the fiber. Together with nonprimary vanishing, this proves the required injectivity on $G$.

**Expansion.** Write $a_k=B(\varphi,R_k)$. If $kq^i\equiv l\bmod N$, reindex the torus identity by $\alpha\mapsto\alpha^{q^i}$. The minimal polynomial and its multiplicity stay the same, so $a_k=a_l$. For fixed $l,i$, multiplication by $q^i$ permutes the residues modulo $N$ because $q$ is coprime to $N$. Summing over $k$ first at each $i$ gives $\sum_{k<N}a_k m_{kl}=d a_l$. The full-endomorphism function $D=|G|d\,\varphi-\sum_{k<N}a_k\psi_k$ is primitive and conjugation-invariant. By the mixed Gram formula $B(D,R_l)=|G|d\,a_l-|G|\sum_{k<N}a_km_{kl}=0$ for all $l$. Injectivity on $G$ proves the expansion there. The factors $|G|$ and $d$ are nonzero in $\mathbb C$. With the normalized pairing, the expansion reads $\varphi=d^{-1}\sum_{k<N}\langle\varphi,\psi_k\rangle_G\psi_k$ on $G$. $\square$

**Remark (use in the chapter).** Proposition 13.6 uses the replacement and diagonal Gram identities in Step 2. A regular label has orbit length $d$, so the normalized squared norm is one. Its Step 7 uses the mixed Gram coefficients to detect a common orbit, and the expansion to turn equality of coefficients into equality on $G$. Proposition 13.8 consumes that orbit distinction through the injective labeling used in its count. The other inputs of those propositions retain their existing status. In particular, the count (I9), parabolic virtual-character preservation (I7), and the existence of the lifting map (I1, read in §13.4.9) remain separate inputs to this reading.

**Remark (classical source).** Green's original Lemma 6.3 gives an inner product for his uniform functions using torus conjugacy. In the proof of Lemma 8.3 he identifies the local multiplicity as $d/s$ for a simplex of degree $s$, and Lemma 7.6 states the distinct-residue condition for the degree-$s$ primary character. The orbit count above is the same finite-field mechanism. The endomorphism mass, convolution, and reconstruction argument written here follows the pinned Lean production path. [Green 1955, pp. 435, 438–439, 442–443](https://doi.org/10.1090/S0002-9947-1955-0072878-2).

**Source map [Lean, read].** The following bodies were read against the archive A2, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Paths start at the archive root.

| Proof step | Archive location |
|---|---|
| Definitions | `src/Development/AbelianVarietyTheory/Definitions/CommutativeAlgebra/InvariantSubspaceMobiusInverseRecEqOfFinrankLt.lean:11–84` |
| Root additivity and transport | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/RootPowerSumCharacterAdditiveAndXSubOnePow.lean:9–20`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/InvariantSubspaceMobiusInverseCharpolyLinearEqui.lean:10–51` |
| Primitivity induction | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsPrimitiveEndClassFunctionInvariantSubspaceMobi.lean:62–199` |
| Pairing replacement | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/InvertibleEndomorphismInnerProductPrimitiveMobiu.lean:10–161` |
| Nonprimary vanishing | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/EqZeroOfNotPrimary.lean:9–123`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsConjEqAddOfIsCoprime.lean:8–84` |
| Polynomial fibers and torus regrouping | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsUnitIffCharpolyCoeffZeroNe.lean:11–69`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/FiniteMonicNatDegree.lean:8–99`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/InvertibleEndInnerProductRootPowerSumEqTorusSum.lean:12–24` |
| Mass and convolution | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/EndomorphismMassMobiusInverseMonicEq.lean:15–52`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/EndomorphismMassMulParabolicInductionTrivial.lean:83–162`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/CharpolyEndomorphismDensityGLRecursion.lean:72–95`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/AdditiveEqPolynomialVonMangoldtConvolutionOne.lean:10–129`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/AdditiveMulEqVonMangoldtConvolution.lean:14–144`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/MonicFactorizationConvolutionCancelOfOne.lean:18–49` |
| Frobenius and orthogonality | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/FrobeniusTorusMinpolyDegreeRootPowerSum.lean:14–124`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/FrobeniusTorusCharacterOrthogonality.lean:9–92` |
| Gram production | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/InvertibleEndInnerProductRootPowerSumMobius.lean:17–96` |
| Fourier injectivity and mass detection | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/EqZeroOfFinsumMulStarPowEqZero.lean:8–68`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/PrimitiveEndClassFunctionZeroOfCharpolyMassZero.lean:18–98`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/PrimitiveEndClassFunctionEqZeroOfPrimary.lean:11–73` |
| Kernel comparison and primary conjugacy | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/KerAevalAddStabilizerNilradicalSocle.lean:10–81`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ConjOfPrimaryFinrankKerPowEq.lean:9–37` |
| Frobenius covariance and expansion | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/InnerProductRootPowerSumEqOfFrobeniusModEq.lean:10–50`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/PrimitiveClassFunctionExpansionRootSums.lean:18–220` |

The norm call is in `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterCuspidalRootSumRegular.lean:101–111`. The orbit calls are in `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCuspidalCharacterOfRegularCharacterGLn.lean:175–225`.

[§13.4.6.1](#13461-counting-invariant-subspaces-and-cyclic-vectors-for-the-gram-matrix) reads the nine direct suppliers for these counts. It gives the three invariant-subspace sums in the primitivity induction, the cyclic-vector and block counts in the density recurrence, and the primary kernel comparison in the expansion.

#### 13.4.6.1 Counting invariant subspaces and cyclic vectors for the Gram matrix

The Gram calculation in [§13.4.6](#1346-the-gram-matrix-and-fourier-expansion-of-primitive-class-functions) groups matrices by characteristic polynomial. Even over $\mathbb F_2$, the identity and a nonidentity unipotent matrix in dimension two have the same polynomial $(X-1)^2$. The identity fixes all three lines and has no cyclic vector. The unipotent matrix fixes one line and has two cyclic vectors. Their contributions to the inverse of the degree function are $2-3=-1$ and $2-1=1$. The Gram calculation retains both contributions, weighted by the sizes of their classes.

##### The lattice on which to invert

Let $F=\mathbb F_q$, let $\dim_F V=n$, and write $P_g=\operatorname{charpoly}(g)$. Give $V$ an $F[X]$-module structure by letting $X$ act as $g$. Write $\mathcal L_g$ for the lattice of $g$-invariant subspaces. If $U\le W$ in this lattice, the interval $[U,W]$ is the invariant-subspace lattice of the induced map on $W/U$. A vector is cyclic in $W$ if its $F[X]$-span is $W$. Write $c(g|_W)$ for the number of such vectors, so $c(g|_0)=1$.

For a finite poset let $\mu_{\mathcal L}$ be the inverse of the incidence function $\zeta(U,W)=1$ for $U\le W$. The defining sum of $\mu_{\mathcal L}$ from either endpoint is $1$ if the endpoints coincide and $0$ otherwise. For the ordinary subspace lattice,
$$
{n\brack a}_q=\prod_{i=0}^{a-1}\frac{q^n-q^i}{q^a-q^i},
\qquad
\mu_{\mathrm{Sub}(V)}(U,W)=(-1)^r q^{r(r-1)/2},\qquad r=\dim_F(W/U).
$$
The ordered-independent-tuple count and Gaussian Pascal recurrence are proved in [§13.4.9.3](#13493-möbius-inversion-of-affine-dimension-sums). By that recurrence the coefficient of $z^a$ in $\prod_{i=0}^{r-1}(1-q^i z)$ is $(-1)^a q^{a(a-1)/2}{r\brack a}_q$. Setting $z=1$ gives $0$ for $r>0$ and $1$ for $r=0$, as required on the interval of subspaces of $W/U$.

The incidence rule on $\mathcal L_g$ gives two inverses.
$$
\begin{aligned}
\psi_s(W,g|_W)&=\sum_{U\le W\text{ in }\mathcal L_g}\mu_{\mathcal L_g}(U,W)\,s(P_{g|_U}),\\
c(g|_W)&=\sum_{U\le W\text{ in }\mathcal L_g}\mu_{\mathcal L_g}(U,W)\,q^{\dim U}.
\end{aligned}
$$
For the first, isolate $U=W$ in $s(P_{g|_W})=\sum_{U\le W}\psi_s(U,g|_U)$. This is the archive recursion. For the second, partition the vectors of $W$ by the unique submodule $F[X]v$ that they generate. Each part consists of the cyclic vectors in its indexing submodule. The inverse map from a pair $(U,v)$ takes the underlying vector. In particular the sum of $c(g|_U)$ over $\mathcal L_g$ is $q^n$. The archive uses this bijection directly.

On a semisimple $F[X]$-module $\bigoplus_f(F[X]/(f))^{b_f}$, invariant subspaces split by the distinct irreducibles $f$. The projections are polynomials in $g$, by Bézout. Within each factor the invariant spaces are precisely the subspaces over the field $F[X]/(f)$. Thus for each profile $(a_f)$ of dimensions over the factor fields there are $\prod_f {b_f\brack a_f}_{q^{\deg f}}$ subspaces. The interval Möbius weights multiply because the defining sums factor. For a general interval put $M=W/U$. Its bottom-to-top weight is zero if $M$ is nonsemisimple. Indeed, induct on $\dim_F M$ and let $S$ be the sum of the simple submodules. It is nonzero and proper in the nonsemisimple case, and all semisimple submodules lie in $S$. Every submodule of $S$ is semisimple by the factor-field description above. The sum of weights over proper submodules of $M$ reduces by induction to the sum over submodules of $S$. This is zero since $S\ne0$. A size-two Jordan block thus gives a three-element invariant chain with bottom-to-top weight zero, whereas the ordinary two-dimensional lattice has weight $q$.

##### Three ways a subspace meets the fixed block

For a $g$-invariant subspace $A$, put $Q=V/A$ and let $\bar g$ act on $Q$. Write $H_A=\operatorname{Hom}_F(Q,A)$ as endomorphisms of $V$ using projection and inclusion. Adding any $h\in H_A$ preserves both $g|_A$ and $\bar g$.

**Contained.** For $W\le A$, stability and restriction are independent of $h$. Inclusion identifies the stable subspaces of $g|_A$ with those of $g$ contained in $A$. Their cumulative inverse sum is $s(P_{g|_A})$, yielding $|H_A|s(P_{g|_A})$ after summing over $h$. The archive implements inclusion by image and preimage, then transports $\psi_s$ along the intertwiner.

**Transversal.** Suppose $W\cap A=0$. Its image $U$ in $Q$ is $\bar g$-stable. Choose a splitting $V=A\oplus Q$ and write $g(a,u)=(g_Aa+B(u),\bar g u)$. Every $W$ above $U$ is the graph of a unique $\tau:U\to A$. Stability under $g+h$ is equivalent to
$$
h|_U=\tau\bar g|_U-g_A\tau-B|_U.
$$
For $a=\dim A$, $u=\dim U$, $b=\dim Q$, there are $q^{au}$ graphs and $q^{a(b-u)}$ choices of $h$ for each. The archive combines the graph parameter and the unrestricted part of $h$ into a single map $Q\to A$ via a projection onto $U$. The quotient identifies the action on the graph with $\bar g|_U$. Sum over $U$ by the inverse recursion to get $|H_A|s(P_{\bar g})$, including the zero graph over $U=0$.

**Mixed.** Fix $W$ with $0<D=W\cap A<W$. Let $\mathcal T$ be the translations $h$ for which $g+h$ stabilizes $W$. Extend each $k:W/D\to D$ to a map $Q\to A$ by using the injection $W/D\hookrightarrow Q$. The resulting endomorphism $L$ belongs to $H_A$ and restricts to the endomorphism induced by $k$ on $W$. Then $h\mapsto h+L$ permutes $\mathcal T$ and adds that endomorphism to $(g+h)|_W$. Each restriction stabilizes $D$. For a primitive function $\phi$ on $\operatorname{End}_F(W)$, sum the translated values over $k$ first. Primitivity at $D$ gives zero for each $h$. With the order reversed, every $k$ gives the same original sum. The number of $k$ is positive since the zero map is included, so the original sum is zero. An empty $\mathcal T$ also gives zero.

In the primitivity induction of §13.4.6, $0<A<V$ and $s$ is additive. The zero subspace has weight $s(1)=0$ and can appear in both pure branches. For proper mixed $W$ the induction hypothesis supplies primitivity on $W$. The two pure contributions cancel the leading term by $P_g=P_{g_A}P_{\bar g}$. The pure-branch identities themselves allow arbitrary $s$.

##### Cyclic vectors, polynomial fibers, and block normalization

**Lemma (cyclic count and mass).** If $g$ is cyclic with characteristic polynomial $P$, then
$$
c(g)=q^n\prod_{\substack{f\mid P\\ f\ \mathrm{monic\ irreducible}}}(1-q^{-\deg f}).
$$
If $g$ has no cyclic vector, $c(g)=0$. For every monic $P$ of degree $n$, the sum of $c(g)$ over its endomorphism fiber is $|\mathrm{GL}_n(F)|$.

*Proof.* A cyclic vector identifies $V$ with $F[X]/(P)$ by $[p]\mapsto p(g)v$. The kernel of the polynomial map is $(P)$ by Cayley–Hamilton and equality of dimensions. Invariant subspaces are ideals indexed by monic divisors $D$ of $P$. The ideal $(D)/(P)$ has dimension $n-\deg D$ and multiplication by $D$ identifies it with $F[X]/(P/D)$. The generators of $V$ itself are the units modulo $P$. Modulo $f^m$, excluding multiples of $f$ leaves $q^{m\deg f}-q^{(m-1)\deg f}$ choices. Multiply by the Chinese remainder theorem. In the incidence calculation, the divisor lattice is a product of chains whose weights over intervals of length at least two vanish. Inverting the vector count therefore gives the same inclusion–exclusion over distinct $f$.

For the mass, the archive counts isomorphisms $e:F[X]/(P)\to V$ of $F$-spaces. Send $e$ to multiplication by $X$ transported by $e$, together with $e(1)$. The reverse map for $(g,v)$ is $[p]\mapsto p(g)v$. This identifies the power basis with $(v,gv,\ldots,g^{n-1}v)$, with the last column determined by $P$. Choosing one reference isomorphism identifies the entire set with $\mathrm{GL}(V)$. For $n=0$, $P=1$ and the zero space has one vector and one automorphism. $\square$

**Lemma (block count).** Fix $W\le V$ of dimension $a$ and set $b=n-a$. Functions $\Phi$ on $\operatorname{End}_F(W)$ and $\Xi$ on $\operatorname{End}_F(V/W)$ satisfy
$$
\sum_{gW\subseteq W}\Phi(g|_W)\Xi(g_{V/W})
=q^{ab}\left(\sum_y\Phi(y)\right)\left(\sum_z\Xi(z)\right).
$$
The group orders satisfy
$$
|\mathrm{GL}_n(F)|=\prod_{i=0}^{n-1}(q^n-q^i)
=q^{n(n-1)/2}\prod_{j=1}^n(q^j-1)
={n\brack a}_q q^{ab}|\mathrm{GL}_a(F)|\,|\mathrm{GL}_b(F)|.
$$

*Proof.* A section of $V\to V/W$ and the corresponding projection onto $W$ give coordinates $(y,z,t)$ for a stabilizing endomorphism, with $t:V/W\to W$ arbitrary. The inverse reads the restriction, quotient and off-diagonal block. Each pair $(y,z)$ has $q^{ab}$ lifts. The first group product counts ordered bases. The first $a$ choices form an ordered basis of their span, giving the Gaussian count times $|\mathrm{GL}_a(F)|$. The remaining factors are $q^n-q^{a+i}=q^a(q^b-q^i)$ for $0\le i<b$. This is the archive's product split, also valid if either block is zero. $\square$

Write $\rho(P)=M_1(P)/|\mathrm{GL}_{\deg P}(F)|$, denoted $\mu(P)$ in §13.4.6. For an ordered factorization $P=DE$, count pairs $(g,W)$ with $P_g=P$, $gW\subseteq W$, and restriction and quotient polynomials $D,E$. Their number is $|\mathrm{GL}_n(F)|\rho(D)\rho(E)$ by the block lemma. The same count allows a weight on the restriction. Using the vector partition and the normalized cyclic mass $1$ gives $q^{\deg P}\rho(P)=(\mathbf1*\rho)(P)$ with ordered monic convolution. This is the input to **Computing the mass of the inverse** in §13.4.6, which gives $M_{\psi_s}(f^m)=|\mathrm{GL}_n(F)|s(f)/(q^n-1)$ for additive $s$ and $\deg(f^m)=n>0$. The torus calculation there converts that mass into the mixed Gram entry. Pairing replacement gives the same entry for the two inverses. In the notation of §13.4.6, both normalized pairings count the indices $0\le i<n$ with $kq^i\equiv l\pmod{q^n-1}$.

##### Primary blocks and the kernel profile

**Lemma (primary classification by kernels).** Let $F$ be any field, let $f\in F[X]$ be irreducible and suppose $f(g)^m=0$. Then $V$ is a sum of $F[X]$-modules $F[X]/(f^{e_i})$ with $e_i>0$, and
$$
K_j:=\dim_F\ker f(g)^j=(\deg f)\sum_i\min(j,e_i).
$$
Two such operators with the same $f$ and the same profile $(K_j)_{j\ge0}$ are conjugate.

*Proof.* The space is finitely generated over $F[X]$, and the annihilator makes it $f$-power torsion. The PID structure theorem supplies cyclic summands. Delete the zero modules indexed by exponent zero. On a block $F[X]/(f^e)$, the image of multiplication by $f^j$ is the kernel of the quotient onto $F[X]/(f^{\min(j,e)})$. Rank–nullity for the two maps gives the dimension $\deg f\min(j,e)$ for the kernel of multiplication. Add across the blocks. Then $(K_{j+1}-K_j)/\deg f$ counts the blocks strictly longer than $j$. Subtract the count at $j+1$ to obtain the number of blocks of length $j+1$. Positivity excludes invisible blocks of length zero. Match indices within each length and transport the $F[X]$-module isomorphism to an intertwiner. For general $g$, factor $P_g$ and split into the primary kernels by Bézout and Cayley–Hamilton. $\square$

In §13.4.6, translations by $H_{\ker f(g)}$ that leave the first kernel unchanged also leave all the higher kernels unchanged. The block matching proves that these terms have the same class-function value. This supplies the conjugacy step in the passage from zero mass to zero function used by the expansion.

##### Two complete counts over the binary field

**Dimension two.** The three lines are generated by $e_1,e_2,e_1+e_2$. The full subspace count is $(1,3,1)$ by dimension, with Möbius weights $1,-1,2$ from zero. The group order is $3\cdot2=6$. Put $D=X-1$, $f=X^2+X+1$, and $t_k=\omega^k+\omega^{2k}$ with $\omega$ the lift of a generator of $\mathbb F_4^\times$. The stable counts include the zero and full spaces.

| Operator | $P_g$ | Class size | Stable counts by dimension | $c(g)$ | $R_k$ | $\psi_k$ |
|---|---|---:|---|---:|---|---|
| $I$ | $D^2$ | 1 | $(1,3,1)$ | 0 | 2 | $2-3=-1$ |
| $J_2(1)$ | $D^2$ | 3 | $(1,1,1)$ | 2 | 2 | $2-1=1$ |
| Multiplication by $[X]$ modulo $f$ | $f$ | 2 | $(1,0,1)$ | 3 | $t_k$ | $t_k$ |

Write $J_r(1)=I+N$ with $Ne_i=e_{i-1}$ for $i>1$ and $Ne_1=0$. For $J_2(1)$ the centralizer consists of the two invertible matrices $I+bN$, and the cyclic vectors are $e_2,e_1+e_2$. In the irreducible row the commuting group is the three units of $\mathbb F_4$, and every nonzero vector is cyclic. The class sizes sum to six. The partitions of the vectors give totals $1+3=4$, $1+1+2=4$ and $1+3=4$. The cyclic masses are $3\cdot2=6$ and $2\cdot3=6$. The $D^2$ kernel profiles from $j=1$ are $(2,2,\ldots)$ and $(1,2,2,\ldots)$, giving lengths $(1,1)$ and $(2)$.

The mixed contribution from $D^2$ is $2(-1+3)=4$. The self-family contribution there is $1+3=4$. Thus both totals are $4+2t_k\overline{t_l}$. For labels $0,1,2$, the root sums are $2,-1,-1$. The normalized Gram matrix is
$$
\frac{1}{6}\begin{pmatrix}12&0&0\\0&6&6\\0&6&6\end{pmatrix}
=\begin{pmatrix}2&0&0\\0&1&1\\0&1&1\end{pmatrix}.
$$
The doubling orbits modulo three are $\{0\}$ and $\{1,2\}$.

**Dimension three.** There are seven lines, one for each nonzero binary vector, and seven planes, one kernel for each nonzero linear functional. The full subspace count is $(1,7,7,1)$ with Möbius weights $1,-1,2,-8$ from zero. The group order is $7\cdot6\cdot4=168=7\cdot4\cdot6\cdot1$. Again let $D=X-1$ and $f=X^2+X+1$. Let $\alpha$ have minimal polynomial $X^3+X+1$ in $\mathbb F_8$. It has order seven. Set $\eta=\theta(\alpha)$ and $t_k(j)=\eta^{jk}+\eta^{2jk}+\eta^{4jk}$. The cubic root orbits are represented by $j=1,3$. The only monic cubics with no binary root are $X^3+X+1$ and $X^3+X^2+1$.

| Operator | $P_g$ | Class size | Stable counts by dimension | $c(g)$ | $R_k$ | $\psi_k$ |
|---|---|---:|---|---:|---|---|
| $I$ | $D^3$ | 1 | $(1,7,7,1)$ | 0 | 3 | $3-7+7=3$ |
| $J_2(1)\oplus 1$ | $D^3$ | 21 | $(1,3,3,1)$ | 0 | 3 | $3-3-(-1+1+1)=-1$ |
| $J_3(1)$ | $D^3$ | 42 | $(1,1,1,1)$ | 4 | 3 | $3-1-1=1$ |
| $1\oplus$ multiplication by $[X]$ modulo $f$ | $Df$ | 56 | $(1,1,1,1)$ | 3 | $1+\omega^k+\omega^{2k}$ | 0 |
| Multiplication by $\alpha^j$, $j=1,3$ | Two irreducible cubics | 24 each | $(1,0,0,1)$ | 7 each | $t_k(j)$ | $t_k(j)$ |

For $J_2(1)\oplus1$ the stable lines are the three in $\ker N$. The stable planes are the three through $\operatorname{im}N$. The plane $\ker N$ is scalar and the other two carry $J_2(1)$. With $Ne_2=e_1$ and $Ne_3=0$, commuting with $N$ gives the invertible centralizer
$$
\left\{\begin{pmatrix}1&u&v\\0&1&0\\0&w&1\end{pmatrix}:u,v,w\in F\right\}.
$$
This group has order eight, giving class size $168/8=21$. For $J_3(1)$, the subspaces form the chain of ideals in $F[X]/(D^3)$. The cyclic vectors lie outside $\ker N^2$ and the centralizer consists of the four units modulo $D^3$. For $Df$, the two simple summands have distinct annihilators. The invariant lattice is the product of two two-element chains, the cyclic vectors have both components nonzero, and the centralizer has order $1\cdot3$. Subtracting the two simple-summand values gives inverse value zero. For each irreducible cubic there are seven cyclic vectors, and the centralizer consists of the seven field units. The class sizes sum to $1+21+42+56+24+24=168$.

The vector partitions total $1+7=8$, $1+3+2\cdot2=8$, $1+1+2+4=8$, $1+1+3+3=8$ and $1+7=8$ in each cubic. The cyclic masses are $42\cdot4=168$ on $D^3$, $56\cdot3=168$ on $Df$, and $24\cdot7=168$ on each cubic. On the three $D^3$ classes the kernel profiles through $j=3$ are $(3,3,3),(2,3,3),(1,2,3)$, with respective lengths $(1,1,1),(2,1),(3)$.

The mixed contribution from $D^3$ is $3(3-21+42)=72$. The self-family contribution there is $9+21+42=72$. The split row gives zero in both. Each cubic contributes $24t_k(j)\overline{t_l(j)}$. Thus the two pairings both equal $8\sum_{j=0}^6t_k(j)\overline{t_l(j)}$, since $t_k(0)=3$ and the nonzero orbits each have three roots. Expand the series using the exponents $2^a,2^b$, with $0\le a,b<3$. A term sums to $56$ if $2^ak\equiv 2^bl\bmod 7$ and to zero otherwise. Every $i$ with $2^ik\equiv l\bmod 7$ accounts for three pairs $(a,b)$ with $a-b\equiv i\bmod 3$. In the order $0,1,2,4,3,5,6$ the normalized Gram matrix is block diagonal with blocks $(3)$ and two $3\times3$ all-ones matrices.

**Translation fibers in the scalar row.** Take $g=I$ in dimension three and $A=\langle e_1\rangle$. A translation on $Q$ is a binary row $(r_1,r_2)$. For $U=0$ the zero graph allows all four rows. Each line $U$ has two graphs and two rows annihilating $U$, giving four pairs. For $U=Q$ there are four graphs and only the zero row. For $s(P)=\deg P$, the weighted transversal sum is $4(0+3\cdot1-1)=8$ and the contained sum is $4(0+1)=4$. For each plane $W$ through $A$, two rows vanish on its image and two restrict nontrivially there. Its mixed sum is $2(-1)+2(1)=0$. The total $12$ cancels the four leading terms of value $3$.

##### Scope and source reading

Dropping cyclicity from the pointwise product already fails for $I$ in dimension two over $\mathbb F_2$. The polynomial $D^2$ gives $4(1-1/2)=2$ in the product, while the actual count is zero. The other class supplies all six pairs in that fiber. Dropping positivity from the block matching leaves the extra exponent in $(2,0)$ invisible to every sum of minima. Dropping primitivity in the mixed argument also fails. On the planes of the translation example the constant function $1$ gives a sum of $4$.

Finite fields are perfect. The torus step uses distinct Frobenius roots of each irreducible and the finite group order. Over the imperfect field $F=\mathbb F_2(t)$, the polynomial $f=X^2-t$ is irreducible since the $t$-valuation of a square is even. Its splitting field has a single distinct root $\beta$, with $f=(X-\beta)^2$. Multiplication by $[X]$ on $F[X]/(f)$ has $\dim_F\ker f(g)=2$. Over the splitting field the operator has one size-two Jordan block. Its ordinary eigenspace at $\beta$ has dimension one and the generalized eigenspace has dimension two. The counting step that distributes multiplicities among distinct Frobenius roots is unavailable here. The PID decomposition and the formula for $\dim_F\ker f(g)^j$ still apply.

**Attribution.** [Paper] Rota records incidence inversion and the ordinary subspace-lattice weight, crediting Philip Hall for the latter. Green describes the primary blocks in §1 and uses finite torus conjugacy and primary multiplicity in Lemmas 6.3 and 8.3. The endomorphism mass argument follows A2. The binary calculations and deletion tests are the book's illustrations. [Rota 1964, Propositions 1–2 and Example 2](https://doi.org/10.1007/BF00531932) · [Green 1955, pp. 405–407, 435, 442–443](https://doi.org/10.1090/S0002-9947-1955-0072878-2)

**Archive reading [Lean, read].** Archive A2 joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Toolchain `leanprover/lean4:v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. File names are relative to `lean/src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/`.

| Export in GlobalTheory.T | Export location | Producer and local proof ranges | Direct call in §13.4.6 |
|---|---|---|---|
| `sum_primitiveEndClassFunction_restrict_mixed_subspace` | `SumPrimitiveEndClassFunctionRestrictMixedSubspacStatement.lean:6–7` | `SumPrimitiveEndClassFunctionRestrictMixedSubspac.lean` · `sum_restrict_eq_zero_of_mixed:34–97`, `exists_comp_eq_of_ker_le:8–15`, `exists_nilRad_extend:17–32` | `IsPrimitiveEndClassFunctionInvariantSubspaceMobi.lean:111` |
| `finsum_mobiusInverseCharpoly_transversal_subspaces` | `FinsumMobiusInverseCharpolyTransversalSubspacesStatement.lean:6–7` | `FinsumMobiusInverseCharpolyTransversalSubspaces.lean` · `finsum_psi_transversal:219–274`, `card_nilRad_eq_card_linearMap_quot:13–22`, `card_invariant_complements_over_eq_card_nilRad:25–190`, `psi_restrict_complement_eq_psi_quotient:193–214` | `IsPrimitiveEndClassFunctionInvariantSubspaceMobi.lean:128` |
| `finsum_mobiusInverseCharpoly_invariant_le` | `FinsumMobiusInverseCharpolyInvariantLeStatement.lean:6–7` | `FinsumMobiusInverseCharpolyInvariantLe.lean` · `finsum_psi_le:10–37` | `IsPrimitiveEndClassFunctionInvariantSubspaceMobi.lean:118` |
| `finsum_card_cyclic_vectors_invariant_subspaces` | `FinsumCardCyclicVectorsInvariantSubspacesStatement.lean:6–7` | `FinsumCardCyclicVectorsInvariantSubspaces.lean` · `finsum_card_cyclic_eq:7–60` | `CharpolyEndomorphismDensityGLRecursion.lean:83` |
| `endomorphismMassOfCharpoly_card_cyclic_vectors` | `EndomorphismMassOfCharpolyCardCyclicVectorsStatement.lean:6–7` | `EndomorphismMassOfCharpolyCardCyclicVectors.lean` · `mass_card_cyclic:112–131`, `CyclicMass.charpoly_mulLeft_root:12–20`, `CyclicMass.map_mk:22–33`, `CyclicMass.cyclic_one:35–49`, `CyclicMass.card_pairs:51–106` | `CharpolyEndomorphismDensityGLRecursion.lean:92` |
| `finsum_subspaceStabilizer_mul_block_functions` | `FinsumSubspaceStabilizerMulBlockFunctionsStatement.lean:6–7` | `FinsumSubspaceStabilizerMulBlockFunctions.lean` · `finsum_stabiliser_mul_blocks:7–92` | `EndomorphismMassMulParabolicInductionTrivial.lean:102` |
| `card_subspaces_mul_generalLinearGroupCard` | `CardSubspacesMulGeneralLinearGroupCardStatement.lean:6–7` | `CardSubspacesMulGeneralLinearGroupCard.lean` · `card_subspaces_mul_glCard:16–36`, `card_GL_eq_prod_range:9–14` | `EndomorphismMassMulParabolicInductionTrivial.lean:153` |
| `primary_endomorphism_cyclic_decomposition_finrank_ker` | `PrimaryEndomorphismCyclicDecompositionFinrankKerStatement.lean:6–7` | `PrimaryEndomorphismCyclicDecompositionFinrankKer.lean` · `primary_structure:104–126`, `finrank_ker_lsmul_pow_quotient:10–51`, `piDropTrivial:53–68`, `kerAevalEquivPi:70–102` | `ConjOfPrimaryFinrankKerPowEq.lean:26–27` |
| `exists_perm_of_sum_min_eq_positive_family` | `ExistsPermOfSumMinEqPositiveFamilyStatement.lean:6–7` | `ExistsPermOfSumMinEqPositiveFamily.lean` · `exists_equiv_of_sum_min_eq:22–47`, `sum_min_succ_eq_add_card:7–11`, `card_gt_eq_card_eq_add_card_gt:13–20` | `ConjOfPrimaryFinrankKerPowEq.lean:34` |

The recursion and conjugation transport use `CharpolyEqFinsumPsi.lean:9–33` and `InvariantSubspaceMobiusInverseCharpolyLinearEqui.lean:10–51`. The basis fibers use `CardSubspacesOfFinrankMulCardBases.lean:7–60`. The pinned Mathlib basis count is `Matrix/GeneralLinearGroup/Card.lean:39–58,74–93`, and the primary torsion theorem is `Algebra/Module/PID.lean:172–228`. Deeper suppliers `LinearMap.exists_extend`, `LinearMap.exists_rightInverse_of_surjective`, `Finset.sum_fiberwise`, `Module.natCard_eq_pow_finrank`, `exists_smul_eq_zero_and_mk_eq`, `lequivProdOfRightSplitExact` remain [Lean], with full source comparison [Open].

Local R3 covers the nine forwarding and production proofs and the explicitly read local helpers. The exact finite example checks have their own evidence record. Same-source review of §13.4.6 applies to its original scope. Review of the new subsection, Lean kernel replay, and declaration reachability from Main are [Open]. [Source ledger](../sources/SOURCES.md#invariant-subspace-counts-for-the-gram-matrix)

### 13.4.7 Parabolic induction and the virtual-character subtraction

The Green candidate is defined by subtracting its values on proper invariant subspaces from a root power sum. A trace in a smaller dimension supplies a value on each subspace, but the sum is a function on the large group. The stabilizer of a single subspace yields a representation whose trace is the whole sum. This puts the subtraction in the integer lattice needed for the norm-one argument.

**First example.** Over $F=\mathbb F_3$, let $\varepsilon$ be the sign character of $F^\times$. In $G=\mathrm{GL}_2(F)$ the stabilizer $P$ of the first coordinate line consists of upper triangular matrices. Inflate the character that reads $\varepsilon$ on the first diagonal entry, and induce to $G$. The group has order $(9-1)(9-3)=48$, the stabilizer has order $2\cdot2\cdot3=12$, and there are four lines. Each fixed line contributes the sign of its eigenvalue. At $I,-I,\operatorname{diag}(1,-1)$, a nonidentity unipotent Jordan block, and an element with irreducible characteristic polynomial, the induced values are respectively $4,-4,0,1,0$. The split element's two fixed lines contribute opposite signs. The Jordan element fixes just its eigenline. For exponent $k=1$ the lift restricts to $\varepsilon$, and the dimension-one Möbius candidate equals $\varepsilon$. At the first four elements the raw root sums are $2,-2,0,2$, so subtraction gives the unsigned dimension-two values $-2,2,0,1$. At the irreducible element the correction is zero. The dimension-two sign reverses all the unsigned values.

**Definitions.** For a finite group $H$, let $R(H)$ be the additive group generated by complex representation characters. Complete reducibility and character orthogonality identify it with the free abelian group on the irreducible characters, embedded in the space of complex class functions. Use the pairing linear in the first variable,

$$
\langle f,h\rangle_H=\frac1{|H|}\sum_{y\in H} f(y)\overline{h(y)}.
$$

The archive's bilinear pairing uses $h(y^{-1})$ in place of $\overline{h(y)}$. These agree for virtual $h$ by unitarizing representations using a group average. The archive's $\mathrm{ipGL}$ is the unnormalized Hermitian sum over the invertible endomorphisms, hence gives $|\mathrm{GL}_n(F)|$ times the normalized pairing in dimension $n$.

For $H\le G$, let $\widetilde f$ extend $f$ by zero. Finite-group induction is

$$
(\operatorname{Ind}_H^G f)(x)=\frac1{|H|}\sum_{t\in G}\widetilde f(t^{-1}xt).
$$

For an $a$-plane $W_0$ in $V=F^n$, put $P=\operatorname{Stab}_{\mathrm{GL}(V)}(W_0)$. A complement gives upper block triangular coordinates. The map $\pi:P\to L=\mathrm{GL}(W_0)\times\mathrm{GL}(V/W_0)$ sends an element to its two diagonal actions. Its kernel $U$, the unipotent radical, has identity diagonal blocks and arbitrary upper-right block. The block diagonal section identifies $L$ with a Levi subgroup. Inflation of $\lambda$ is the composite $\lambda\circ\pi$. The archive uses the restriction map $p\mapsto p|_{W_0}$, which inflates $\alpha\boxtimes 1$ by taking the first component of $\pi$.

**Lemma 13.12 (induction on the lattice and Frobenius reciprocity).** Pullback along a group homomorphism preserves virtual characters. For $H\le G$ finite, induction maps $R(H)$ into $R(G)$, and for class functions $f$ on $H$ and $h$ on $G$,

$$
\langle\operatorname{Ind}_H^G f,h\rangle_G=\langle f,h|_H\rangle_H.
$$

For a Levi class function $\lambda$ this gives

$$
\langle\operatorname{Ind}_P^G(\lambda\circ\pi),h\rangle_G
=\langle\lambda,h_U\rangle_L,\qquad
h_U(\ell)=\frac1{|U|}\sum_{u\in U}h(\dot\ell u).
$$

Here $\dot\ell$ is any lift in $P$. For a character, $h_U$ is the character of the action of $L$ on the $U$-fixed space.

*Proof.* Pullback composes the representation with the homomorphism and then takes its trace. For induction, choose representatives $r_C$ for the cosets $C=tH$. Given an $H$-representation $\sigma$ on $E$, use one copy of $E$ per coset with action

$$
(gv)_C=\sigma(r_C^{-1}g r_{g^{-1}C})v_{g^{-1}C}.
$$

The argument of $\sigma$ lies in $H$ because $g r_{g^{-1}C}H=r_CH$. The group law follows by inserting $r_{g^{-1}C}r_{g^{-1}C}^{-1}$ in the product for a pair of group elements. Only the fixed cosets contribute diagonal blocks to the trace. The block on such a coset contributes $f(r_C^{-1}gr_C)$ for $f=\chi_\sigma$. For the full sum over $t$, replacing $r_C$ by $r_C h_0$ for $h_0\in H$ conjugates the argument by $h_0$, preserving both membership in $H$ and the value of the extended class function. Thus each contributing block occurs $|H|$ times before division. Additivity of extension by zero and summation now carries integer linear combinations of characters into $R(G)$. This is the archive's closure induction under zero, addition and negation.

For reciprocity substitute the induction definition into the pairing and set $x=tyt^{-1}$ in the inner sum. Then $h(x)=h(y)$ and only $y\in H$ survives. The sum over $t$ cancels $|G|^{-1}$, leaving $|H|^{-1}\sum_{y\in H}f(y)\overline{h(y)}$. For the Levi formula group the remaining sum over $P$ by fibers of $\pi$. Each fiber is a coset of $U$, and $|P|=|L||U|$. Changing the lift permutes that fiber. For a representation $\rho$, the operator $|U|^{-1}\sum_{u\in U}\rho(u)$ projects onto the fixed vectors and commutes with $\rho(P)$ by normality. Composing with $\rho(\dot\ell)$ gives the claimed trace. ∎

**Theorem 13.13 (the conditional supply of (I7)).** [Lean, read] Let $F$ be finite, $a,n\ge 0$, and let $\Phi_V:\operatorname{End}_F(V)\to\mathbb C$ be a family on finite-dimensional $F$-spaces. Assume $\Phi_{V'}(e y e^{-1})=\Phi_V(y)$ for every linear isomorphism $e:V\to V'$ and endomorphism $y$. Assume $\alpha:z\mapsto\Phi_{F^a}(z)$ belongs to $R(\mathrm{GL}_a(F))$. Then on $\mathrm{GL}_n(F)$ the function

$$
T_{a,n}\Phi(x)=\sum_{\substack{W\subset F^n,\ \dim W=a\\xW=W}}\Phi_W(x|_W)
$$

is virtual. For $a\le n$ it equals $\operatorname{Ind}_P^G((\alpha\boxtimes1)\circ\pi)$ after identifying $W_0$ with $F^a$.

*Proof.* If $a>n$, the sum is empty. Otherwise choose $W_0$ and an isomorphism $e_0:W_0\to F^a$. A stable subspace of an invertible map is preserved with equality by injectivity and dimension. The restriction $p\mapsto e_0(p|_{W_0})e_0^{-1}$ is therefore a homomorphism to $\mathrm{GL}_a(F)$. Transport identifies the pullback of $\alpha$ with $\beta(p)=\Phi_{W_0}(p|_{W_0})$, so $\beta$ is virtual.

Every $a$-plane is $tW_0$ for some $t$, by extending bases to the ambient space. Two elements $s,t$ give the same plane exactly when $s^{-1}t\in P$. Each fiber of $t\mapsto tW_0$ consequently has $|P|$ elements. The plane $tW_0$ is fixed by $x$ exactly when $t^{-1}xt\in P$. In that case the restriction of $t$ intertwines $(t^{-1}xt)|_{W_0}$ and $x|_{tW_0}$, so the summand equals $\Phi_{tW_0}(x|_{tW_0})$. Otherwise the extended summand is zero. Grouping by fibers cancels $|P|$, giving coefficient one per fixed plane and proving the asserted identity and virtuality. For $a=0$ the sole summand is constant, and for $a=n$ the sole summand is $\Phi_{F^n}(x)$. ∎

**The subtraction in the candidate.** Fix the lift $\theta$ and exponent $k$ of (I6). Let $s(P)$ be the corresponding root power sum, with roots counted with multiplicity, and take $\Phi_V(y)=\psi_s(V,y)$ on all endomorphisms. The recurrence subtracts the lower-dimensional values over all proper stable subspaces. Transport preserves the characteristic polynomial and bijects those subspaces, and the corresponding restricted maps are conjugate. Induction on dimension proves the transport identity. The Lean proof uses induction on the recursion depth followed by specialization to depth $\dim V+1$.

Write $S_d(x)=s(\operatorname{charpoly}x)$ and $\psi_d(x)=\Phi_{F^d}(x)$ on $\mathrm{GL}_d(F)$. Sorting the proper stable subspaces by dimension gives

$$
\psi_d=S_d-\sum_{0\le a<d}T_{a,d}\Phi .
$$

The rank-zero value is $S_0=s(1)=0$ and the outer sum is empty. Assume (I6) through rank $d$. Strong induction supplies virtuality of the unsigned $\psi_a$ for each $a<d$. After the field argument, the actual Lean call passes the family $\Phi$, its transport proof, the dimensions $a,d$, and the witness from the strong induction hypothesis evaluated at $a$ with $a<d$. Theorem 13.13 places each inner sum in $R(\mathrm{GL}_d(F))$. With the leading term supplied by (I6), the subtraction stays in the integer lattice. This step applies to every exponent covered by (I6). The dimension sign $(-1)^{d-1}$ acts by an integer scalar. For $d>0$ and a regular exponent, the existing Gram step gives normalized squared norm one. The signed candidate then has integer coordinates in the orthonormal irreducible basis, and their squares sum to one. Its positive value at the identity selects the positive irreducible, as in Proposition 13.6.

**A rank-three calculation.** Over $\mathbb F_3$ take the $(2,1)$ Levi $\mathrm{GL}_2(F)\times F^\times$ and inflate $\psi_2\boxtimes 1$ from the first example. Here $|G|=26\cdot24\cdot18=11232$ and $|P|=48\cdot2\cdot3^2=864$, so the index is $13$. This is the number $(27-1)/(3-1)$ of planes, counted by nonzero defining forms modulo scalars. At the identity the plane correction is $13(-2)=-26$, the line correction is $13$, and $\psi_3(I)=3-13-(-26)=16$.

For a noncentral check let $xe_1=e_1$, $xe_2=e_2+e_1$, $xe_3=-e_3$. Stable planes are kernels of eigenforms. The $+1$ eigenforms are multiples of the second coordinate form and the $-1$ eigenforms multiples of the third. The two planes are therefore $\langle e_1,e_3\rangle$ and $\langle e_1,e_2\rangle$. Their restrictions are split with eigenvalues $1,-1$ and unipotent Jordan, respectively. The plane correction is $0+1=1$. The Jordan plane thus contributes $864$ identical unit terms before division. The stable lines $\langle e_1\rangle,\langle e_3\rangle$ have total weight $1-1=0$. The raw root sum is $1+1-1=1$, so $\psi_3(x)=0$.

**Remarks.** Green's fixed-flag product weights each fixed flag once by the product of characters on its successive quotients. The two-block specialization with trivial quotient character gives the formula above. Green uses right cosets $Pt$ with conjugation $txt^{-1}$. Inversion gives the convention $tP$, $t^{-1}xt$ used here. [Green1955, p. 410, Theorem 2 and equations (2)–(4)](https://doi.org/10.1090/S0002-9947-1955-0072878-2).

The I7 supply assumes transport invariance and lower-dimensional virtuality. The Green subtraction additionally consumes (I6). Norm and orbit arguments retain (I4)/(I5). Section 13.4.8 supplies the conditional (I9) bound used in Proposition 13.8, and Section 13.4.9 reads the conditional supply of the lift (I1), `CuspGL.TeichEmb.exists_teichmuller`.

**Source map.** Paths are relative to the pinned A2 archive’s `lean/` directory (SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`). R3 marks the bodies used and read here. The two closure clauses on pullback and induction are at lines 84–91 and 98–106 of their file. The Green entry at line 136 calls the cuspidality supplier, which reaches the regular-character consumer through its statement wrapper. The Frobenius pairing calculation above is a textbook derivation.

| Reading | Role | A2 path and lines |
|---|---|---|
| R3 | I7 producer and all its local helpers | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ParabolicInductionTrivialPreservesVirtualCharact.lean:11–289` |
| R3 | Pullback and induction closure clauses, including additivity | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/VirtualCharactersMulComapConjIndLinear.lean:47–106` |
| R3 | Pullback of traces | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterOverSubfieldRestrictClassFunctionOne.lean:6–22` |
| R3 | Ordinary character induction assembly | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterOverSubfieldInducedClassFunction.lean:9–17` |
| R3 | Group sum to coset sum | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/InducedClassFunctionFromSubgroupEqFinsumCosets.lean:7–64` |
| R3 | Coset cocycle, representation and diagonal trace | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterFinsumConjSubgroupFunctionExtendByZer.lean:8–108` |
| R3 | Recursion depth, stable-subspace formula and root-sum definition | `src/Development/AbelianVarietyTheory/Definitions/CommutativeAlgebra/InvariantSubspaceMobiusInverseRecEqOfFinrankLt.lean:24–66` |
| R3 | Transport of the candidate | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/InvariantSubspaceMobiusInverseCharpolyLinearEqui.lean:10–51` |
| R3 | Rank grouping, strong induction and concrete I7 application | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterCuspidalRootSumRegular.lean:19–88` |
| R3 | Regular character consumer, sign, norm and positivity assembly | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterCuspidalRootSumRegular.lean:92–184` |
| R3 | Cuspidality assembly entering regular character consumer | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:18–48` |
| R3 | Choice of exponent and path through cuspidality | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCuspidalCharacterOfRegularCharacterGLn.lean:65–136` |
| Definition | Virtual lattice, extension, induction and inverse pairing | `src/Development/AbelianVarietyTheory/Definitions/CommutativeAlgebra/AbByPOfComm.lean:5–22` |
| Definition | Unnormalized Hermitian sum | `src/Development/AbelianVarietyTheory/Definitions/CommutativeAlgebra/InvariantSubspaceMobiusInverseRecEqOfFinrankLt.lean:83–84` |
| R2 | Coordinate realization of representation traces | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterOverSubfieldOfRepresentation.lean:51` |
| R3 (§13.4.9) | I1 lift existence | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsTeichmullerMapAlgebraicClosureFiniteField.lean:24` |
| R3 (§13.4.8) | I9 counting assembly and named direct producers | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardCuspidalMultisetsTotalDegreeLeStatement.lean:8` |

The R3 entries for the character consumer and cuspidality concern the assembly, using the norm, identity-value and primitive-radical results at their stated interfaces. The present reading invokes `GlobalTheory.BI.irr_of_norm_one` at its interface, together with `CuspGL.extZero_spec`, `CuspGL.psi_one` and `T.finsum_unipotent_radical_eq_zero_of_isPrimitive`. Section 13.4.10 reads the first three. The I4/I5 and I6 production readings are recorded in §§13.4.6 and 13.4.5.

### 13.4.8 Why the cuspidal count exhausts Green's list

A list of cuspidal characters can induce a reducible character. Proposition 13.8 needs one place in a finite counting set for each **multiset** of cuspidal characters, even when the same character occurs several times. A Whittaker functional singles out a constituent that can occupy such a place. Harish–Chandra orthogonality prevents two multisets from using the same place, and the Gelfand–Graev norm bounds the number of places.

Consider the permutation representation of $G_2=\mathrm{GL}_2(\mathbb F_3)$ on the four lines. It comes from the multiset containing two copies of the trivial character of $G_1$. The upper unitriangular subgroup fixes one line and acts regularly on the other three. A nontrivial character of this subgroup therefore occurs once. The trivial summand of the permutation representation has no such functional, so the three-dimensional complement supplies the desired constituent. The whole permutation character has squared norm $2$, since the action has two orbits on ordered pairs of lines. This is the first instance where the count must permit repeated factors.

**Definitions.** Let $g$ be prime, $G_j=\mathrm{GL}_j(\mathbb F_g)$, and fix a nontrivial additive character $\psi$ of $\mathbb F_g$. Write $U_j$ for the upper unitriangular group and $\lambda_j(u)=\psi(\sum_{i=1}^{j-1}u_{i,i+1})$. Use the trivial group and its trivial character in rank zero. For class functions put

$$
 B_H(f,h)=\frac{1}{|H|}\sum_{x\in H}f(x)h(x^{-1}),\qquad
 W_j(f)=\frac{1}{|U_j|}\sum_{u\in U_j}\lambda_j(u)^{-1} f(u).
$$

The bilinear form $B_H$ agrees with the usual Hermitian pairing on pairs of genuine characters. The first superdiagonal adds under multiplication, so $\lambda_j$ is a character. The weighted average defining $W_j$ is the trace of the projection onto the $\lambda_j$-eigenspace. Hence $W_j(\rho)$ is a nonnegative integer for every character $\rho$. Call an irreducible character generic if this integer is positive. Let $\Gamma_j=\operatorname{Ind}_{U_j}^{G_j}\lambda_j$. These conventions give $\Gamma_j(1)=|G_j|/|U_j|$ and $B_{G_j}(f,\Gamma_j)=W_j(f)$. In fact the ordinary induction sum has denominator $|U_j|$, and reindexing the pairing by conjugation cancels its denominator $|G_j|$ and replaces $\lambda_j(u^{-1})$ by $\lambda_j(u)^{-1}$.

A cuspidal entry is a pair $p=(a,\sigma)$ with $a>0$ and $\sigma$ an irreducible character of $G_a$ with zero fixed space for each proper two-block parabolic radical. Write $H_L$ for iterated Harish–Chandra induction along the list $L$ of such entries, with the empty product equal to $1$ on $G_0$. At each two-block step, inflate the tensor product to the upper block parabolic $P$ and induce with denominator $|P|$. This gives a genuine character. The adjoint operation $r_{a,b}$ on characters is trace on invariants under the radical of order $g^{ab}$. Its formula averages over the radical, so cuspidality at the identity gives zero restriction as a character. On central scalars $zI$, every constituent of $H_L$ has central character $\prod_{(a,\sigma)\in L}\omega_\sigma(z)$, with each entry contributing separately. This follows in the induced model because a scalar belongs to $P$ and commutes with every coset representative.

**Lemma 13.14 (existence of a generic constituent).** [Lean, read] Assume the cuspidal Whittaker positivity input $W_a(\sigma)>0$ for every cuspidal entry and the two-block Whittaker product identity

$$
 W_{a+b}(\alpha\circ\beta)=W_a(\alpha)W_b(\beta),
$$

where $\circ$ denotes Harish–Chandra induction. Then every $H_L$ contains a generic irreducible constituent.

**Proof.** Induct on the list, applying the two-block identity to its head and induced tail. The empty list gives $W_0(1)=1$. The resulting product of Whittaker dimensions is positive because every factor is positive.

Write the induced character as a sum of irreducible characters with repetitions. By linearity some term has a positive Whittaker dimension. Its pairing with the induced character counts its occurrences by irreducible orthogonality, so that pairing is also positive.

The two-block supplier organizes the Whittaker sum over double cosets of the unitriangular group and the parabolic. A shuffle placing a first-block coordinate immediately before a second-block coordinate contributes zero by nontrivial additive-character cancellation on the corresponding radical root subgroup. In the surviving shuffle the second block precedes the first, and the intersection is the product of the two block unitriangular groups. The normalized average there is the product displayed above. [§13.4.21](#13421-why-every-non-open-whittaker-cell-vanishes) proves the vanishing and intersection normalization, and [§13.4.22](#13422-the-open-whittaker-cell-and-its-exact-weight) evaluates the open cell. $\square$

**Lemma 13.15 (pairing the induced characters).** [Lean, read] Use the Harish–Chandra restriction formula for a cuspidal product. For $L,L'$ of the same total rank,

$$
 B(H_L,H_{L'})=0
$$

if their multisets differ. If their multisets agree, the pairing is $\prod_p m_p!$, with $m_p$ the multiplicity of $p$ in $L$. In particular the squared norm is $1$ when all entries are distinct.

**Proof.** The restriction formula for the split $a+b$ is a sum over subsets $I$ of the **positions** in $L$ whose ranks sum to $a$, with term $H_{L_I}\boxtimes H_{L_{I^c}}$. One way to understand the formula is to compare the $a$-plane with the input flag. Each input block is split according to the successive intersection dimensions. A split into two positive ranks imposes proper radical invariants on that cuspidal character and contributes zero. An unsplit block is assigned to one side, accounting for the indexed subsets and the two products.

For $L'=(a,\sigma)::K$, reciprocity, the restriction formula, and the pairing on a direct product give

$$
 B(H_L,H_{L'})=\sum_{I} B(H_{L_I},\sigma) B(H_{L_{I^c}},H_K).
$$

The first pairing is zero for two or more entries, by reciprocity at the first split and cuspidality of $\sigma$. The empty subset cannot have rank $a>0$. For a singleton, the first pairing is $1$ exactly when its entry is $(a,\sigma)$ and is $0$ otherwise. Thus the recurrence removes one matching position and pairs the remaining lists. For the empty right list, rank zero forces the left list to be empty and the pairing is $1$. Iteration counts bijections of positions preserving the entries. Unequal multisets admit none, while equal ones give $m_p!$ independent choices for the matching among copies of each $p$. The archived theorem states the vanishing and the multiplicity-free diagonal, and its consumer uses the vanishing alone. The factorial formula follows from the same recurrence. $\square$

**Lemma 13.16 (the generic count).** [Lean, read] Use the two-block Whittaker product identity from Lemma 13.14 and assume the mirabolic restriction identity and twisted derivative formula specified below. In rank $n>0$ the number of generic irreducible characters is at most $g^n-g^{n-1}$.

**Proof.** Set $a_j=W_j(\Gamma_j)$ and $t_j=j(j-1)/2$. Denote by $\delta_j$ the indicator of the identity on $G_j$. The numerical step in the archive applies the mirabolic restriction identity to $\delta_{k+1}$, restricted to $\operatorname{diag}(h,1)$ with $h\in G_k$. In its derivative convention $D_i f$ is a function on $G_i$, obtained by Harish–Chandra restriction to $G_i\times G_{k+1-i}$ followed by Whittaker averaging in the second variable. The identity reads

$$
 \delta_k=\sum_{i=0}^k (D_i\delta_{k+1})\circ\Gamma_{k-i}.
$$

In the derivative average only the identity matrix contributes, and only at $h=1$. Its weight is $g^{-i(k+1-i)-t_{k+1-i}}$, from the radical and the lower-rank Whittaker subgroup. Also $W_i(\delta_i)=g^{-t_i}$, including $i=0$. Apply $W_k$ and the two-block product identity. Since $t_i+i(k+1-i)+t_{k+1-i}=t_{k+1}=t_k+k$, every summand has the same scalar factor:

$$
 g^{-t_k}=g^{-t_{k+1}}\sum_{j=0}^k a_j,
 \qquad \sum_{j=0}^k a_j=g^k.
$$

Subtract the identity for $k=n-1$ from that for $k=n$ to get $a_n=g^n-g^{n-1}$. By reciprocity $a_n=B(\Gamma_n,\Gamma_n)$. Expanding in the orthonormal basis of irreducible characters gives

$$
 a_n=\sum_{\rho\in\operatorname{Irr}(G_n)}W_n(\rho)^2.
$$

The expansion can also be obtained by applying $W_n$ to the class-function expansion of $\Gamma_n$. Each positive integer coefficient contributes at least one to the sum of squares, proving the bound. This argument uses neither a multiplicity-one theorem nor any count of cuspidal labels. $\square$

**Theorem 13.17 (conditional count of cuspidal multisets, input (I9)).** [Lean, read] Let $n>0$ and let $S$ be a finite set of distinct multisets of cuspidal entries of total rank $n$. Under the inputs of Lemmas 13.14–13.16, one has $|S|\le g^n-g^{n-1}$.

**Proof.** Fix the same $\psi$ for every multiset. For each $M\in S$ choose a list of its occurrences and then choose any generic constituent $\rho_M$ of the induced character using Lemma 13.14. If the choices for $M$ and $M'$ agree, write both induced characters as genuine sums, with multiplicities $b_\rho$ and $b'_\rho$. Their pairing is $\sum_\rho b_\rho b'_\rho$, a sum of nonnegative integers with a positive term at the common constituent. Lemma 13.15 forces the lists to be permutations of one another, hence $M=M'$. This works for any choices and even if the central characters agree. The finite set of irreducible characters contains the image. Lemma 13.16 bounds its generic subset as required. In Lean the fixed additive character is `ZMod.stdAddChar`. Its values at $0$ and $1$ differ by injectivity, so it is nontrivial. The list `M.toList` has the same rank sum as $M$, and permutation of two lists is equality of their multiset images. $\square$

**Hand calculation in $\mathrm{GL}_2(\mathbb F_3)$.** The group has order $48$, and $U_2$ has order $3$. Its two nonidentity elements are conjugate. The centralizer of a nonidentity unipotent consists of invertible $aI+bN$, where $N$ is its nonzero nilpotent part, and has order $6$. Therefore the induced character has value $16$ at the identity and $6(-1)/3=-2$ on this unipotent class, using $\psi(1)+\psi(2)=-1$. It vanishes outside those classes. The normalized norm is $16^2/48+(-2)^2/6=6$.

The polynomial labels give three quadratic singleton entries, with exponent orbits $\{1,3\},\{2,6\},\{5,7\}$ modulo $8$. The two linear characters are $1$ and $\epsilon$, the sign on $\mathbb F_3^\times$. The remaining supports are $[1,1]$, $[1,\epsilon]$, and $[\epsilon,\epsilon]$. The double copies give squared norm $2$ each, and the mixed pair has norm $1$. The repeated sign case is the repeated trivial case twisted by $\epsilon\circ\det$, which is trivial on $U_2$. The repeated pairs have trivial central character, and the mixed pair has central character $\epsilon$. On $-I$ the quadratic entries act by $(-1)^k$ for exponent $k$, since $-1$ is the fourth power of a generator of $\mathbb F_9^\times$. Thus both central characters occur on several supports. Orthogonality across supports accounts for all six places and explains why matching central characters alone would be insufficient.

**Hand calculation in $\mathrm{GL}_3(\mathbb F_2)$.** Write $u\in U_3$ using upper entries $u_{12}=a$, $u_{23}=b$, $u_{13}=c$. Then $\lambda_3(u)=(-1)^{a+b}$ and $(u-I)^2=abE_{13}$. There are two regular unipotents in $U_3$, both with weight $+1$. Of the five transvections one has weight $+1$ and four have weight $-1$. A transvection is specified by a nonzero image vector $v$ and a nonzero functional vanishing on $v$, giving $7\cdot3=21$ elements in its conjugacy class. Its centralizer has order $168/21=8$. A regular unipotent has centralizer of order $4$, since every commuting operator is a polynomial in its cyclic nilpotent part and the constant term must be $1$. Induction gives $\Gamma_3$ values $21,-3,1$ on the identity, the transvections, and the regular unipotents, respectively. The norm is

$$
 21^2/168+(-3)^2/8+1^2/4=4.
$$

The four multisets supplied by polynomial labels correspond to $(X+1)^3$, $(X+1)(X^2+X+1)$, $X^3+X+1$, and $X^3+X^2+1$. The two cubics are irreducible because neither has a root in $\mathbb F_2$. The first multiset has three identical entries. Its induced character acts on complete flags and its squared norm is $6$, the number of relative permutations of two flags. Its values on the three unipotent classes above are $21,5,1$. A transvection has three invariant lines in its kernel and three invariant planes containing its image. The image line lies in all three planes, while each of the other two invariant lines determines just the kernel plane. A regular unipotent fixes only its Jordan flag. Hence the Whittaker average for the complete-flag character is $(21+(1-4)5+2)/8=1$. The second multiset has one rank-one and one rank-two entry, with squared norm $1$ by Lemma 13.15. The center is trivial in this field. The norm $4$ counts the available generic constituents with squared Whittaker multiplicities, so the repeated triple still costs only one of the four places.

**Return to Proposition 13.8.** Use the injective cuspidal labeling in every positive rank supplied by Proposition 13.6 and Lemma 13.7. Factor each monic polynomial of degree $d$ with nonzero constant term into monic irreducibles and label its factors with their multiplicities. The resulting support determines the factor multiset by injectivity in each rank and therefore determines the polynomial. These polynomials number $(g-1)g^{d-1}$ by independent choices of their coefficients. A missing degree-$d$ cuspidal character would give a new singleton multiset. If that singleton already came from a polynomial, the polynomial would have a single irreducible factor of degree $d$ with multiplicity one, and its label would give the supposedly missing character. Adjoining the singleton therefore contradicts Theorem 13.17. The argument still depends on the construction of the cuspidal labels, including (I1), and on the named inputs below.

**Reading notes.** The two-block product proof is `GlobalTheory.GLq.WhMul.wh_hcT`. The local reading continues with the shuffle, intersection pairing and non-open producer in [§13.4.21](#13421-why-every-non-open-whittaker-cell-vanishes) and the open-cell producer in [§13.4.22](#13422-the-open-whittaker-cell-and-its-exact-weight). Cuspidal positivity enters as `T.whittakerDimension_pos_of_cuspidal_character`. The pairing recurrence uses `T.harishChandraRestriction_cuspidal_product_sum_subsets`, `T.harishChandra_frobenius_reciprocity` and `T.harishChandraRestrictionTwoBlock_cuspidal_eq_zero`. The cumulative Gelfand–Graev calculation uses `T.mirabolicClassFun_blockDiagonal_eq_sum_derivatives` and `T.bernsteinZelevinskyDerivativeGLn_eq_twisted_sum`. The cuspidal positivity, pairing recurrence and mirabolic inputs just listed are [Lean] at their interfaces, with deeper proof readings [Open] here. The Whittaker idempotent, character decomposition and finiteness, and orthogonality also enter through the interfaces recorded in the source map. Section 13.4.9 reads the lifting input `CuspGL.TeichEmb.exists_teichmuller` at its stated Witt-vector interface.

Green's Lemma 7.7 matches degree-$s$ simplexes with irreducible polynomial labels. His Theorem 13 and the argument opening its proof count partition-valued labels against conjugacy classes. Here the multiset retains only the multiplicity at each cuspidal label, and the proof uses the squared Whittaker multiplicities instead of the full conjugacy-class count. [Green 1955, pp. 439–440](https://doi.org/10.1090/S0002-9947-1955-0072878-2).

**Source map.** Paths start at `lean/` in A2. The archive SHA-256 is `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. R3 covers the indicated proof bodies at the stated interface depth. R2 marks inputs used at statement level.

| Reading | Use | Archive path and lines |
| --- | --- | --- |
| R3 | Proposition 13.8, exhaustion consumer and call at line 125 | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GreenCuspidalCharsByRegularCharsProof.lean:56–168` |
| R3 | I9 wrapper | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardCuspidalMultisetsTotalDegreeLeStatement.lean:8–9` |
| R3 | Theorem 13.17 | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardCuspidalMultisetsTotalDegreeLe.lean:16–61` |
| R3 | Existence wrapper | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGenericConstituentHarishChandraCuspidalStatement.lean:8–9` |
| R3 | Lemma 13.14 | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGenericConstituentHarishChandraCuspidal.lean:20–125` |
| R3 | Two-block product proof using cell inputs | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerDimensionHarishChandraInductionMul.lean:65–184` |
| R3 | Lemma 13.15, vanishing and distinct-entry diagonal | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterPairingHarishChandraCuspidalMackey.lean:19–263` |
| R3 | Common constituent implies nonzero pairing | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraSeriesLabelExistsUniqueGLn.lean:16–71` |
| R3 | Generic count wrapper | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NcardGenericIrreducibleCharactersGLnLeStatement.lean:8–9` |
| R3 | Lemma 13.16, finite sum of squares | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NcardGenericIrreducibleCharactersGLnLe.lean:18–88` |
| R3 | Reciprocity and difference of cumulative sums | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GelfandGraevCharacterGLnNormAndReciprocity.lean:16–91` |
| R3 | Identity indicator and cumulative sum | `src/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockDiagonalWithIdentityGLEqOneIff.lean:17–171` |
| Definitions | Pairing, induction, restriction, and Whittaker conventions | `src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabelDatum.lean:11–75` |
| R2 | Cuspidal Whittaker positivity | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerDimensionPosOfCuspidalCharacterStatement.lean:8–9` |
| R2 | Restriction sum indexed by subsets | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraRestrictionCuspidalProductSumSubsetStatement.lean:8–9` |
| R2 | Cuspidal restriction vanishing | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraRestrictionTwoBlockCuspidalEqZeroStatement.lean:8–9` |
| R2 | Parabolic reciprocity | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraFrobeniusReciprocityStatement.lean:8–9` |
| R2 | Mirabolic restriction identity | `src/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicClassFunBlockDiagonalEqSumDerivativesStatement.lean:7–8` |
| R2 | Twisted derivative formula | `src/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BernsteinZelevinskyDerivativeGLnEqTwistedSumStatement.lean:7–8` |
| R2 | Shuffle double cosets | `src/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueShuffle.lean:104` |
| R2 | Shuffle characterization, file reference | `src/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ShuffleNoDescentIffOpen.lean:25` |
| R2 | Double coset pairing | `src/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardDoubleCosetMulCardInter.lean:81` |
| R2 | Open cell evaluation | `src/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfUniUp.lean:384` |
| R3 (local, §13.4.21) | Non-open cell cancellation | `src/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WhittakerTermEqZero.lean:118` |
| R2 | Idempotence and identity coefficient | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerJacquetIdempotentsPropertiesPrimeFieldStatement.lean:8` |
| R2 | Integral projection traces | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GroupAlgebraTraceIdempotentAndIrreducibleDegreeStatement.lean:8` |
| R2 | Finiteness of irreducibles | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteIrrCharactersAndFinsumCentralIdempotentsEqStatement.lean:8` |
| R2 | Decomposition and expansion | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterDecompositionAndClassFunctionExpansionStatement.lean:8` |
| R2 | Orthogonality | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentOfIrrCharacterOrthogonalCentralStatement.lean:8` |
| R2 | Genuine list product | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraProductListIsCharacterAndPermInvari.lean:74` |
| R2 | Rank-zero Whittaker value | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BernsteinZelevinskyDerivativeHarishChandraProduct.lean:42` |
| R3 (§13.4.9) | I1 lift | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsTeichmullerMapAlgebraicClosureFiniteField.lean:24` |


### 13.4.9 Teichmüller lifts, Frobenius orbits, and choice of labels

> **Reading levels.** The common finite-layer comparison in Proposition 13.23
> is an expository proof using (I4) and (I5). The source table identifies the
> formal proof bodies used here and the interfaces on which they depend. The
> Witt-vector and parameter constructions in Theorem 13.21 and Lemma 13.22
> incorporate the preceding exposition at its stated conditional depth.

**Motivation.** Every matrix $x \in \mathrm{GL}_d(F)$ over a finite field $F$ of characteristic $p$ has eigenvalues in an algebraic closure $\overline{F}$ of characteristic $p$, whereas ordinary complex characters take values in $\mathbb C$ of characteristic $0$. Because $p \cdot 1_{\overline{F}} = 0 \neq p \cdot 1_{\mathbb C}$, **no ring homomorphism $\overline{F} \to \mathbb C$ exists**; addition cannot be preserved across the characteristic barrier. What can be lifted is the **multiplicative structure** alone: every nonzero element of $\overline{F}$ generates a finite subfield of cardinality $q^m = p^{fm}$, so its multiplicative order divides $q^m - 1$, an integer coprime to $p$. Embedding the prime-to-$p$ torsion group $\overline{F}^\times = \bigcup_{m \ge 1} \mu_{q^m - 1}(\overline{F})$ into $\mathbb C^\times$ and extending by $0 \mapsto 0$ turns eigenvalues into complex roots of unity, from which Sections 13.4.4–13.4.7 form the root power sums $s_k$ and their invariant-subspace Möbius inverses $\psi_{s_k}$.

Two structural questions immediately govern how such a lift enters node `P16`:

1. *Existence and zero conventions:* How does the archive construct an injective multiplicative map $\theta_0 : \overline{F} \to \mathbb C$ without hand-picking compatible generators level by level, and why do some interfaces type $\theta_0$ as a bare multiplicative homomorphism (`AlgebraicClosure F →* ℂ`, injective on nonzero elements) while the parameter-label layer requires a zero-preserving embedding (`Fbar p →*₀ ℂ`)?
2. *Non-canonical choice and label permutation:* Choosing $\theta_0$ requires a non-canonical comparison between characteristic-$p$ roots of unity and complex roots of unity. When we replace one valid embedding $\theta_0$ by another $\theta_0'$, the *set* of cuspidal characters of $\mathrm{GL}_d(\mathbb F_g)$ cannot change, yet individual polynomial labels $P \in \mathbb F_g[X]$ and exponent coordinates $k \bmod (g^d - 1)$ can shift! How does arithmetic Frobenius interact with $\theta_0$, how are the resulting parameters wired into `GlobalTheory.ParamLabel`, and what exact group permutes the polynomial labels when the lift changes?

Before proving the general theorems, we compute every piece by hand over $\mathbb F_9 / \mathbb F_3$ (degree $d = 2$, characteristic $3$) and $\mathbb F_{16} / \mathbb F_2$ (degree $d = 4$, characteristic $2$).

**Example 13.18 ($\mathbb F_9 / \mathbb F_3$: zero extension, $3$-adic vs. complex choice, and label permutation on $\mathrm{GL}_2(\mathbb F_3)$).** [Expository]
Take $F = \mathbb F_3$ ($p = g = 3$), $d = 2$, and $K = \mathbb F_9 = \mathbb F_3[\zeta]/(\zeta^2 + \zeta + 2)$ as in Section 13.2.1(4) and Example 13.3. Here $\lvert K \rvert = 9$ and $N = \lvert K^\times \rvert = 3^2 - 1 = 8$.

1. *Characteristic and divisibility:* Since $\gcd(8, 3) = 1$ ($8 \equiv 2 \not\equiv 0 \pmod 3$), $X^8 - 1$ has derivative $8X^7 = 2X^7$ coprime to $X^8 - 1$ over $\mathbb F_3$, so $K^\times \cong C_8$ consists of $8$ distinct $8$-th roots of unity ($\zeta^2 = 2\zeta + 1$, $\zeta^4 = 2 = -1$, $\zeta^8 = 1$). Conversely, complex $3$-power roots of unity such as $e^{2\pi i/3} \in \mathbb C^\times$ never occur in $\theta_0(\overline{\mathbb F}_3^\times)$, because $x^3 = 1$ in characteristic $3$ forces $(x - 1)^3 = x^3 - 1 = 0$, hence $x = 1$.
2. *Zero extension:* Any multiplicative homomorphism $\theta_0 : \mathbb F_9 \to \mathbb C$ that is injective on $\mathbb F_9^\times$ satisfies $\theta_0(-1) = -1 \neq 1$, whence $\theta_0(0) = \theta_0(0 \cdot (-1)) = \theta_0(0)(-1)$ forces $\theta_0(0) = 0$ automatically. In `rootSum θ₀ k P` (`src/Development/AbelianVarietyTheory/Definitions/CommutativeAlgebra/InvariantSubspaceMobiusInverseRecEqOfFinrankLt.lean:65–66`), a zero root of a singular $2 \times 2$ matrix contributes $\theta_0(0)^k = 0^k = 0$ for every $k \ge 1$, while Lean's convention $0^0 = 1$ gives $\theta_0(0)^0 = 1$ so that $s_0(P) = \deg P$ remains additive across singular endomorphisms.
3. *Why the complex choice is non-canonical:* Inside the Witt ring $W_3(\mathbb F_9) \cong \mathbb Z_3[\xi]/(\xi^2 + \xi + 2)$, Hensel's lemma (or `WittVector.teichmuller 3`) singles out a *unique* $8$-th root of unity $\tau_3(\zeta) = (\zeta, 0, 0, \dots)$ reducing to $\zeta \bmod 3$. Passing to $\mathbb C$, however, requires embedding $\mathbb Q(\omega_8)$ ($\omega_8 = e^{2\pi i/8}$, minimal polynomial $\Phi_8(X) = X^4 + 1$). Modulo $3$, $\Phi_8$ splits into two quadratic factors:
   $$X^4 + 1 \equiv (X^2 + X + 2)(X^2 + 2X + 2) \pmod 3,$$
   corresponding to the two prime ideals $\mathfrak p_1 = (3, \omega_8^2 + \omega_8 + 2)$ and $\mathfrak p_2 = (3, \omega_8^2 + 2\omega_8 + 2)$ of $\mathbb Z[\omega_8]$ above $3$, each with residue field $\mathbb F_9$. Each ideal has two $\mathbb F_3$-identifications with $\mathbb F_9$ related by Frobenius $u \mapsto u^3$, giving all $\varphi(8) = 4$ injective multiplicative lifts $\theta_0^{(a)} : \zeta^n \mapsto \omega_8^{an}$ for $a \in (\mathbb Z/8\mathbb Z)^\times = \{1, 3, 5, 7\}$.
4. *Frobenius orbits and label permutation:* Under Frobenius $u \mapsto u^3$, exponents multiply by $3 \bmod 8$: the non-regular exponents $\{0\}$ and $\{4\}$ factor through $\operatorname{Nm}_{\mathbb F_9/\mathbb F_3}(u) = u^4$, while the $6$ regular exponents form the $3$ length-$2$ orbits $\{1, 3\}$, $\{5, 7\}$, and $\{2, 6\}$, matching $P_1(X) = X^2 + X + 2$ (roots $\{\zeta, \zeta^3\}$), $P_2(X) = X^2 + 2X + 2$ (roots $\{\zeta^5, \zeta^7\}$), and $P_3(X) = X^2 + 1$ (roots $\{\zeta^2, \zeta^6\}$). Fix `L.gen 2 = ζ` and compare `L_a` (built with $\theta_0^{(a)}$) against the baseline $L_1$ ($a = 1$) from Section 13.2.1(4). A fixed character $\chi$ with baseline root $x$ acquires the new root $x' = x^{a^{-1}} = x^a$ (since $a^2 \equiv 1 \pmod 8$ for every odd $a$):
   - For $a \in \{1, 3\} = \langle 3 \rangle$ (the Frobenius coset of $\mathfrak p_1$), $\zeta \mapsto \zeta$ or $\zeta^3$, so **all three polynomial labels $(P_1, P_2, P_3)$ stay unchanged**.
   - For $a \in \{5, 7\}$ (the coset of $\mathfrak p_2$; $a = 7$ is complex conjugation $\omega_8 \mapsto \overline{\omega}_8 = \omega_8^7$), $\zeta \mapsto \zeta^5$ or $\zeta^7$ while $\zeta^2 \mapsto \zeta^{10} = \zeta^2$ or $\zeta^{14} = \zeta^6$. Thus **changing the lift by $a \in \{5, 7\}$ swaps $P_1 \leftrightarrow P_2$ and fixes $P_3$**, matching the exchange of elliptic character values $\mp i\sqrt{2} \leftrightarrow \pm i\sqrt{2}$ between the $P_1$ and $P_2$ rows of the table in Section 13.2.1(4) while leaving the real-valued row $P_3$ untouched!

**Example 13.19 ($\mathbb F_{16} / \mathbb F_2$: degree-$4$ subfield strata, regular order-$5$ roots, and label permutation).** [Expository]
Now change both the characteristic and the extension degree: take $F = \mathbb F_2$ ($p = g = 2$), $d = 4$, and $K = \mathbb F_{16} = \mathbb F_2[\alpha]/(\alpha^4 + \alpha + 1)$, of cardinality $16$ and unit group order $N = 2^4 - 1 = 15 = 3 \times 5$.

1. *Characteristic, zero extension, and norm tower:* Because $15$ is odd ($\gcd(15, 2) = 1$), $X^{15} - 1$ is separable over $\mathbb F_2$; by contrast, $-1 \in \mathbb C^\times$ has order $2 = p$ and cannot lie in $\theta_0(\overline{\mathbb F}_2^\times)$ ($x^2 = 1 \implies (x + 1)^2 = 0 \implies x = 1$). Even without $-1$, $\alpha \neq 1$ gives $\theta_0(\alpha) \neq 1$, so $\theta_0(0) = \theta_0(0 \cdot \alpha) = \theta_0(0)\theta_0(\alpha)$ still forces $\theta_0(0) = 0$. Along the subfield tower $\mathbb F_2 \subset \mathbb F_4 \subset \mathbb F_{16}$ ($1 \mid 2 \mid 4$), $(2^1 - 1) = 1 \mid (2^2 - 1) = 3 \mid (2^4 - 1) = 15$; setting $\mathrm{gen}(4) = \alpha$ (order $15$), the norm-compatibility law `gen_norm` (`src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabelDatum.lean:86`) forces $\mathrm{gen}(2) = \alpha^{(15)/3} = \alpha^5$ (order $3$, minimal polynomial $X^2 + X + 1$ over $\mathbb F_2$) and $\mathrm{gen}(1) = \alpha^{15} = 1$.
2. *Three Frobenius orbit-length strata and why regularity is weaker than primitivity:* Arithmetic Frobenius $u \mapsto u^2$ multiplies exponents modulo $15$ by $2$, partitioning $\mathbb Z/15\mathbb Z$ into five orbits:
   - $k = 0$: $\{0\}$ (size $1$, trivial character, root $1$ of $X + 1$);
   - $k \in \{5, 10\}$: orbit $\{5, 10\}$ of **size $2 \lt 4$**, factoring through $\operatorname{Nm}_{\mathbb F_{16}/\mathbb F_4}(u) = u^5$ (roots $\{\alpha^5, \alpha^{10}\}$ of $X^2 + X + 1$). Notice that $5 \cdot 2^1 = 10 \not\equiv 5 \pmod{15}$ passes the $i = 1$ test, yet $5 \cdot 2^2 = 20 \equiv 5 \pmod{15}$ fails `IsRegularChar 2 4` at $i = 2 \lt 4$!
   - $12$ regular exponents forming **three orbits of full length $4$**, which produce the three cuspidal irreducible characters of $\mathrm{GL}_4(\mathbb F_2)$ of degree $\prod_{i=1}^{3}(2^i - 1) = 1 \cdot 3 \cdot 7 = 21$:
     $$\begin{aligned}
     \{1, 2, 4, 8\} &\longleftrightarrow P_1(X) = X^4 + X + 1 \quad (\text{roots }\alpha, \alpha^2, \alpha^4, \alpha^8\text{ of order }15),\\
     \{7, 14, 13, 11\} &\longleftrightarrow P_2(X) = X^4 + X^3 + 1 \quad (\text{roots }\alpha^7, \alpha^{14}, \alpha^{13}, \alpha^{11}\text{ of order }15),\\
     \{3, 6, 12, 9\} &\longleftrightarrow P_3(X) = X^4 + X^3 + X^2 + X + 1 = \Phi_5(X) \quad (\text{roots }\alpha^3, \alpha^6, \alpha^{12}, \alpha^9\text{ of order }5).
     \end{aligned}$$
   Observe the third row: $\alpha^3$ has multiplicative order $5 \lt 15$, so it **does not generate $\mathbb F_{16}^\times$**, yet its minimal polynomial over $\mathbb F_2$ still has degree $4$ (because $2$ has multiplicative order $4$ modulo $5$, so $\mathbb F_2(\alpha^3) = \mathbb F_{16}$), making $\theta_3$ a genuine regular character!
3. *Changing the embedding:* Fix $\zeta_{15} = e^{2\pi i/15} \in \mathbb C^\times$. There are $\varphi(15) = 8$ injective lifts $\theta_0^{(a)} : \alpha^n \mapsto \zeta_{15}^{an}$ indexed by $(\mathbb Z/15\mathbb Z)^\times = \{1, 2, 4, 7, 8, 11, 13, 14\}$, corresponding to the modulo-$2$ factorization of the $15$-th cyclotomic polynomial:
   $$\Phi_{15}(X) = X^8 - X^7 + X^5 - X^4 + X^3 - X + 1 \equiv (X^4 + X + 1)(X^4 + X^3 + 1) \pmod 2.$$
   The Frobenius subgroup $\langle 2 \rangle = \{1, 2, 4, 8\}$ has index $2$ in $(\mathbb Z/15\mathbb Z)^\times$, with non-trivial coset $-\langle 2 \rangle = \{7, 14, 13, 11\}$. At fixed generator $\mathrm{gen}(4) = \alpha$, replacing $a = 1$ by $a \in \{1, 2, 4, 8\}$ fixes $(P_1, P_2, P_3)$, whereas any $a \in \{7, 14, 13, 11\}$ sends $x \mapsto x^{a^{-1}} \in \{x^7, x^{14}, x^{13}, x^{11}\}$, which **swaps $P_1 \leftrightarrow P_2$ and fixes $P_3 = \Phi_5$** (since $3 \cdot 13 = 39 \equiv 9 \in \{3, 6, 12, 9\} \pmod{15}$; indeed no multiplicative automorphism can carry an order-$5$ root of $P_3$ to an order-$15$ root of $P_1$ or $P_2$!).

**Three boundary calculations.** [Expository]

1. In $\mathbb F_3^\times=\{1,2\}$ take $u=2=-1$. Its order is two. For a unital multiplicative map $\theta_0$ injective on units, $\theta_0(2)^2=1$ and $\theta_0(2)\ne1$, so $\theta_0(2)=-1$. Then $0\cdot2=0$ gives $\theta_0(0)=-\theta_0(0)$ and hence $\theta_0(0)=0$. In characteristic three, $X^3-1=(X-1)^3$ and $X^2+X+1=(X-1)^2$. Both have only the root $1$.
2. Over $\mathbb F_2$, let $C=\begin{pmatrix}0&1\\1&1\end{pmatrix}$ and $M=\operatorname{diag}(1,C)$. We have $\det C=1$ and $\det(XI-C)=X^2+X+1$. A root $\xi$ satisfies $\xi^2=\xi+1$ and $\xi^3=1$. Hence $\xi^7=\xi\ne1$, although the whole invariant space has dimension three. The root has degree two and lies in $\mathbb F_{2^{3!}}$ since $2\mid6$. Its order divides $63$. If $\omega(\xi)=\zeta_3$, the root sum on $M$ is $1+\zeta_3+\zeta_3^2=0$ at exponent one and $3$ at exponent zero. At exponent seven the root sum is again $0$, so even on this invertible matrix the period $2^3-1$ fails for the root sum. The proper invariant subspaces are zero, the first coordinate line, and the companion plane. Indeed, the coprime factors of the characteristic polynomial give projections polynomial in $M$, and each summand is simple. At exponent one the recursive values on those subspaces are $0,1,-1$, since the two nonzero summands are simple. Thus the recursive value on $M$ is $0-1-(-1)=0$. At exponent zero the subspace values are $0,1,2$, and the recursive value is $3-1-2=0$.
3. On a one-dimensional space let $T=0$. The characteristic polynomial is $X$ with one root $0$. Lean's natural powers give $0^0=1$, so the root sum is $1$ at exponent zero and $0$ at every positive exponent. The sole proper invariant space is zero, with characteristic polynomial $1$ and recursive value zero. Thus $\psi$ also takes values $1$ and $0$, respectively. Both functions fail to have a positive additive exponent period on all endomorphisms. In particular a zero exponent cannot always be replaced by a positive representative.

---

**Definition 13.5 (Teichmüller lifts, finite-level tori, and parameter-label predicates).** [Lean, read]

1. *Multiplicative vs. zero-preserving Teichmüller maps:* For any finite field $F$, an *(unpointed) multiplicative Teichmüller map* is a monoid homomorphism $\theta_0 : \overline{F} \to^* \mathbb C$ injective on nonzero elements (`∀ x y, x ≠ 0 → y ≠ 0 → θ₀ x = θ₀ y → x = y`, as in `GlobalTheory.T.exists_teichmuller_map_algebraicClosure_finiteField`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsTeichmullerMapAlgebraicClosureFiniteFieldStatement.lean:7`, and `LabelDatum.teich`, `src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabelDatum.lean:82–83`). Over `Fbar g := AlgebraicClosure (ZMod g)` (`src/Formalism/CyclotomicNorms/StatementT.lean:14`, $g$ prime), a *zero-preserving Teichmüller embedding* is an injective `MonoidWithZeroHom` $\omega : \mathrm{Fbar}\,g \to^{*_0} \mathbb C$; for $\iota : (\mathrm{Fbar}\,g)^\times \to^* \mathbb C^\times$, `GlobalTheory.GoodCharsCompare.Ext ι ω` (`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean:308`) states that `(ι u : ℂ) = ω u` for every unit $u \in (\mathrm{Fbar}\,g)^\times$.
2. *Torsion subgroups and norm maps (`LevelCuspCharacters.lean`):* For prime $p$ and $d \in \mathbb N$, `Tor p d := rootsOfUnity (p ^ d - 1) (Fbar p)` (`src/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/LevelCuspCharacters.lean:100`) is the subgroup of $(p^d - 1)$-th roots of unity in $(\mathrm{Fbar}\,p)^\times$; when $d \mid D$, `torNorm p h : Tor p D →* Tor p d` (`:102–108`) raises $u$ to $(p^D - 1)/(p^d - 1)$. Given $\theta : \mathrm{Tor}\,p\,d \to^* \mathbb C^\times$, `torVal θ : Fbar p → ℂ` (`:142–143`) extends $\theta$ by $0$ outside $\mathrm{Tor}\,p\,d$, and `cuspOn θ : Gn p d → ℂ` (`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LabelsCharOne.lean:29–32`, unfolding `cuspChar` at `src/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/LevelCuspCharacters.lean:147–153`) evaluates the explicit primary-eigenvalue character formula on $\mathrm{GL}_d(\mathbb F_p)$.
3. *`ParamLabel` and `GoodCharsCompare` labelings:*
   - Given `L : LabelDatum p`, `GlobalTheory.ParamLabel.LabelsChar L θ x` (`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LabelsCharOne.lean:13–14`) holds for $\theta : \mathrm{Tor}\,p\,d \to^* \mathbb C^\times$ and $x \in \mathrm{Fbar}\,p$ if $x^{p^d - 1} = 1$ and $\theta(u) = \mathrm{thetaOf}(L, d, x, u)$ for every $u \in \mathrm{Tor}\,p\,d$ (recalling from Definition 13.1(2) that `thetaOf L d x z` sends $z = (\mathrm{L.gen}\,d)^n$ to $(\mathrm{L.teich}\,x)^n$).
   - Without fixing finite-field generators, `rootC n := exp(2πi / n)` (`src/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/CuspValueComparison.lean:18`) fixes the standard primitive $n$-th root of unity in $\mathbb C$, and `labelChar ω d x y := ω x ^ sInf {a : ℕ | ω y = rootC (g ^ d - 1) ^ a}` (`:20–21`) pairs $x, y \in \mathrm{Fbar}\,g$ through $\omega : \mathrm{Fbar}\,g \to^{*_0} \mathbb C$ alone.
   - For a multiplicative automorphism $\beta : \mathrm{Fbar}\,g \simeq^* \mathrm{Fbar}\,g$ and polynomials $f, f' \in (\mathbb F_g)[X]$, `GlobalTheory.GoodCharsCompare.Tr β f f'` (`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean:137–138`) means that $f'$ is monic and its multiset of algebraic-closure roots satisfies `rootsBar f' = (rootsBar f).map β`.

**Lemma 13.20 (Torsion order, prime-to-$p$ separability, and zero extension).** [Lean, read] for the finite-order, preimage and `exists_ext` arguments. Automatic zero preservation for the bare multiplicative map is [Expository].

Let $F$ be a finite field of characteristic $p$ and cardinality $q$.

1. Every nonzero $x \in \overline{F}$ generates a finite extension $F(x)/F$ and satisfies $x^n = 1$ for some $n \gt 0$ coprime to $p$; when $F = \mathbb F_g$ ($g$ prime) and $d_x := \deg \operatorname{minpoly}_{\mathbb F_g}(x)$, one has $d_x \gt 0$ and $x^{g^{d_x} - 1} = 1$ (`exists_pow_eq_one_algebraicClosure_of_finite`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsTeichmullerMapAlgebraicClosureFiniteField.lean:9–20`; `dg_pos`, `pow_dg`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:67–68, 204–206`).
2. For every prime $g$ and $d \gt 0$, the integer $g^d - 1 \gt 0$ casts to $-1 \neq 0$ in $\overline{\mathbb F}_g$, so $X^{g^d - 1} - 1$ is separable with exactly $g^d - 1$ distinct roots in $\overline{\mathbb F}_g$; consequently, every injective $\omega : \overline{\mathbb F}_g \to^{*_0} \mathbb C$ restricts to a bijection from $\{y \in \overline{\mathbb F}_g : y^{g^d - 1} = 1\}$ onto $\{z \in \mathbb C : z^{g^d - 1} = 1\}$ (`exists_preimage`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:272–305`).
3. Every multiplicative monoid homomorphism $\theta_0 : \overline{F} \to^* \mathbb C$ injective on $\overline{F} \setminus \{0\}$ automatically satisfies $\theta_0(0) = 0$ and is globally injective on all of $\overline{F}$. Conversely, for every injective unit-group homomorphism $\iota : (\overline{\mathbb F}_g)^\times \to^* \mathbb C^\times$, setting $\omega(0) := 0$ and $\omega(x) := \iota(x)$ for $x \neq 0$ defines an injective $\omega : \overline{\mathbb F}_g \to^{*_0} \mathbb C$ satisfying `Ext ι ω` (`exists_ext`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean:312–351`).

*Proof.* (1) Every $x \in \overline{F}$ is integral over $F$, so $F(x)$ is finite-dimensional over $F$ (`IntermediateField.adjoin.finiteDimensional`, `:12`), hence a finite field (`Module.finite_of_finite F`, `:13`). If $x \neq 0$, then $x \in F(x)^\times$ is an element of a finite group, so $x^n = 1$ for $n = \lvert F(x)^\times \rvert = q^{[F(x):F]} - 1 \gt 0$ (`isOfFinOrder_of_finite`, `:17`), which is congruent to $-1 \pmod p$ and hence coprime to $p$. Over $\mathbb F_g$, $[ \mathbb F_g(x) : \mathbb F_g ] = d_x \gt 0$ gives $x^{g^{d_x}} = x$, and cancelling $x \neq 0$ yields $x^{g^{d_x} - 1} = 1$ (`pow_sub_one_eq_one_of_pow_pow_eq`, `pow_dg`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:197–206`).

(2) In characteristic $g$, $(g^d - 1 : \overline{\mathbb F}_g) = g^d - 1 = 0 - 1 = -1 \neq 0$ (`hnF`, `:278–281`), so `separable_X_pow_sub_C` (`:282–283`) makes $X^{g^d - 1} - 1$ separable with $g^d - 1$ distinct roots in the algebraically closed field $\overline{\mathbb F}_g$ (`:284–287`). Injectivity of $\omega$ sends those $g^d - 1$ roots injectively into the $(g^d - 1)$-th roots of $1$ in $\mathbb C$, which have cardinality at most $g^d - 1$ (`card_nthRoots`, `:294–295`); by the pigeonhole principle (`Finset.eq_of_subset_of_card_le`, `:296–297`), the image is the entire complex group $\mu_{g^d - 1}(\mathbb C)$.

(3) If $p\ne2$, choose $u=-1$. If $p=2$, choose a root of $X^2+X+1$ in $\overline F$. Its values at both zero and one are $1$, so $u$ is a nonidentity unit in either case. Injectivity on nonzero elements gives $\theta_0(u)\ne1$. From $\theta_0(0)=\theta_0(0)\theta_0(u)$ we get $\theta_0(0)=0$. Also $\theta_0(x)\theta_0(x^{-1})=1$ for every $x\ne0$. This proves global injectivity. For the converse, the proof of `exists_ext` begins with the piecewise function at line 316. A product with a zero factor maps to zero. For two nonzero factors, `Units.mk0_mul` turns the required equality into multiplicativity of the original homomorphism. The image of a unit has nonzero complex value, so a collision between zero and a unit is impossible. On two units, equality of complex values gives equality of complex units, then injectivity of the original homomorphism gives equality of the arguments. Agreement on units follows by evaluating the nonzero branch. This proves `Ext` as well as uniqueness of the zero-preserving extension. $\square$

**Theorem 13.21 (Conditional supply of `(I1)` via Witt vectors, and the `LabelDatum` reduction model).** [Lean, read], conditional on Mathlib's Witt-ring domain, $p$-adic comparison, and algebraically-closed lifting instances (`WittVector.instIsDomain`, `WittVector.equiv`, `IsAlgClosed.lift`, [Lean]).

1. *(The `(I1)` producer `exists_teichmuller`)* For every finite field $F$, there exists a multiplicative monoid homomorphism $\theta_0 : \overline{F} \to^* \mathbb C$ injective on nonzero elements (and in fact satisfying $\theta_0(0) = 0$ and global injectivity on $\overline{F}$). *(Lean: `WittVector.teichmuller`, `Mathlib/RingTheory/WittVector/Teichmuller.lean:93`; `GlobalTheory.CuspGL.TeichEmb.exists_teichmuller`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsTeichmullerMapAlgebraicClosureFiniteField.lean:24–77`; statement wrapper `GlobalTheory.T.exists_teichmuller_map_algebraicClosure_finiteField`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsTeichmullerMapAlgebraicClosureFiniteFieldStatement.lean:7–8`.)*
2. *(Inhabiting `LabelDatum g` via algebraic-integer reduction)* For every prime $g$, let $\overline{\mathbb Z} := \mathrm{integralClosure}\,\mathbb Z\,\mathbb C$ (`ZC`), choose a maximal ideal $Q \subset \overline{\mathbb Z}$ lying over $(g) \subset \mathbb Z$ to form a ring homomorphism $\mathrm{red}_g : \overline{\mathbb Z} \to \overline{\mathbb F}_g$, and put $\mathrm{ez}(n) := e^{2\pi i/n} \in \overline{\mathbb Z}$. Then $\mathrm{gen}(d) := \mathrm{red}_g(\mathrm{ez}(g^d - 1))$ has exact multiplicative order $g^d - 1$ for all $d \gt 0$ and satisfies $\mathrm{gen}(de)^{(g^{de}-1)/(g^d-1)} = \mathrm{gen}(d)$ for all $d, e \gt 0$; pairing $\mathrm{gen}$ with *any* `(t, ht)` as in (1) (or with the reduction-inverse lift `teichM g`) constructs a term `datumOf g t ht : LabelDatum g`. *(Lean: `exists_red`, `gen_prim`, `ez_pow`, `teichM`, `datumOf`, `datum`, `src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemRootsBarXSubC.lean:12–220`.)*

*Proof.* **Part 1 (the Witt-vector production body).** First inspect Mathlib's `WittVector.teichmuller` (`Mathlib/RingTheory/WittVector/Teichmuller.lean:44–126`) for any prime $p$ and commutative ring $R$. Set $\tau_p(r) := (r, 0, 0, \dots) \in W_p(R)$ (`teichmullerFun`, `:44–45`). Evaluating the $n$-th Witt polynomial $W_n(X_0, \dots, X_n) = \sum_{i=0}^n p^i X_i^{p^{n-i}}$ at $\tau_p(r)$ kills every $i \gt 0$ term (since $0^{p^{n-i}} = 0$ for $p \gt 0$) and leaves $w_n(\tau_p(r)) = r^{p^n}$ (`ghostComponent_teichmullerFun`, `:62–69`), while ring homomorphisms $f : R \to S$ commute componentwise with $\tau_p$ because $f(0) = 0$ (`map_teichmullerFun`, `:71–75`). To prove $\tau_p(xy) = \tau_p(x)\tau_p(y)$ without assuming $p$ invertible in $R$, Mathlib runs Witt's three-step universal-polynomial argument:

- Over $R_{\mathbb Q} := \mathbb Q[X_r : r \in R]$, $p$ is invertible so the ghost map $W_p(R_{\mathbb Q}) \to (R_{\mathbb Q})^{\mathbb N}$ is bijective (`ghostMap.bijective_of_invertible`), and $(xy)^{p^n} = x^{p^n} y^{p^n}$ in every ghost coordinate proves $\tau_p(xy) = \tau_p(x)\tau_p(y)$ on $R_{\mathbb Q}$ (`teichmuller_mul_aux₁`, `:77–82`);
- Injecting $R_{\mathbb Z} := \mathbb Z[X_r : r \in R] \hookrightarrow R_{\mathbb Q}$ transfers multiplicativity to $R_{\mathbb Z}$ via `WittVector.map_injective` (`teichmuller_mul_aux₂`, `:84–88`, using `Mathlib/RingTheory/WittVector/Basic.lean:260`);
- Surjectivity of tautological evaluation $R_{\mathbb Z} \twoheadrightarrow R$ (`counit_surjective`) descends multiplicativity to arbitrary $R$, while $\tau_p(1) = (1, 0, 0, \dots) = 1_{W_p(R)}$ and $\tau_p(0) = (0, 0, 0, \dots) = 0_{W_p(R)}$ hold coordinate by coordinate (`teichmuller`, `:93–104`; `teichmuller_zero`, `:114–115`), with $0$-th coordinate projection $(\tau_p(r))_0 = r$ (`teichmuller_coeff_zero`, `:106–107`).

Now follow `exists_teichmuller` (`src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsTeichmullerMapAlgebraicClosureFiniteField.lean:24–77`) for a finite field $F$. Let $p := \operatorname{ringChar} F$; since $F$ is finite, $p \neq 0$, so $p$ is prime (`:28–30`), and the injective structure map $F \hookrightarrow \overline{F}$ gives $\overline{F}$ characteristic $p$ and makes it a perfect integral domain (`:31–33`). Form $W := W_p(\overline{F})$ (`:34`):

1. *Domain and characteristic zero (`:35–43`):* Because $\overline{F}$ is a characteristic-$p$ integral domain, $W$ is an integral domain (`IsDomain W`, `:35`, supplied by Mathlib's `WittVector.instIsDomain` at `Mathlib/RingTheory/WittVector/Domain.lean:117`). Composing the inverse of Mathlib's ring isomorphism $W_p(\mathbb Z/p\mathbb Z) \simeq \mathbb Z_p$ (`WittVector.equiv p`, `Mathlib/RingTheory/WittVector/Compare.lean:199`) with functoriality `WittVector.map` along $\mathbb Z/p\mathbb Z \hookrightarrow \overline{F}$ embeds $\mathbb Z_p \hookrightarrow W$ injectively (`:38–42`); since $\mathbb Z_p$ has characteristic $0$, so does $W$ (`hW : CharZero W`, `:43`)!
2. *Injective multiplicative lift into an algebraically closed overfield (`:44–55`):* Let $\Omega := \overline{\operatorname{Frac}(W)}$ (`:44`), which inherits characteristic $0$ via the injective ring map $g : W \hookrightarrow \operatorname{Frac}(W) \hookrightarrow \Omega$ (`:45–50`). Define $\iota := g \circ \tau_p : \overline{F} \to^* \Omega$ (`:51`). If $\iota(x) = \iota(y)$, injectivity of $g$ gives $\tau_p(x) = \tau_p(y)$ in $W$, and reading Witt coordinate $0$ recovers $x = y$ (`hι : Function.Injective ι`, `:52–55`).
3. *Landing inside $\overline{\mathbb Q}^{\,\Omega}$ and lifting to $\mathbb C$ (`:56–76`):* The construction needs only the elements algebraic over $\mathbb Q$. Lines `:56–67` verify that **every image $\iota(x)$ lies in the relative algebraic closure $\overline{\mathbb Q}^{\,\Omega}$ of $\mathbb Q$ in $\Omega$** (`hmem`): if $x = 0$, then $\iota(0) = g(\tau_p(0)) = g(0) = 0$ is algebraic over $\mathbb Q$ (`:59–64`); if $x \neq 0$, Lemma 13.20(1) supplies $n \gt 0$ with $x^n = 1$, whence $\iota(x)^n = \iota(x^n) = 1$ is integral (hence algebraic) over $\mathbb Q$ (`:65–67`). Because $\overline{\mathbb Q}^{\,\Omega}$ is algebraic over $\mathbb Q$ (`:68`) and $\mathbb C$ is algebraically closed of characteristic $0$, `IsAlgClosed.lift` produces a $\mathbb Q$-algebra embedding $\varphi : \overline{\mathbb Q}^{\,\Omega} \hookrightarrow \mathbb C$ (`:69`). Setting $\theta_0(x) := \varphi(\iota(x))$ preserves $1$ and multiplication (`:70–74`), maps $0 \mapsto \varphi(0) = 0$, and is injective because both $\varphi$ and $\iota$ are injective (`:75–76`).

**Part 2 (the reduction model `datumOf` and `teichM`).** In `MemRootsBarXSubC.lean:12–220`, since $(g)$ is maximal in $\mathbb Z$ and $\mathbb Z \hookrightarrow \overline{\mathbb Z}$ is an integral extension, going-up (`Ideal.exists_ideal_over_maximal_of_isIntegral`, `:21–22`) furnishes a maximal ideal $Q \subset \overline{\mathbb Z}$ contracting to $(g)$. The quotient field $\overline{\mathbb Z}/Q$ is algebraic over $\mathbb Z/g\mathbb Z$, so `IsAlgClosed.lift` embeds $\overline{\mathbb Z}/Q \hookrightarrow \overline{\mathbb F}_g$, giving $\mathrm{red}_g : \overline{\mathbb Z} \to \overline{\mathbb F}_g$ (`:23–42`). For $d \gt 0$, $X^{g^d - 1} - 1$ splits into distinct linear factors $\{X - \mathrm{ez}(g^d - 1)^i : 0 \le i \lt g^d - 1\}$ over $\overline{\mathbb Z}$ (`:71–79`) and remains separable over $\overline{\mathbb F}_g$ (`N_ne`, `:46–52, 81–82`), so $\mathrm{red}_g$ injects the $(g^d - 1)$-th roots of unity and $\mathrm{gen}(d) := \mathrm{red}_g(\mathrm{ez}(g^d - 1))$ has exact order $g^d - 1$ (`gen_prim`, `:67–100`). Because $\mathrm{ez}(m k)^k = e^{(2\pi i/(mk))\cdot k} = \mathrm{ez}(m)$ in $\mathbb C$ (`ez_pow`, `:101–116`) and $(g^d - 1) \mid (g^{de} - 1)$ (`N_dvd`, `:117–118`), applying $\mathrm{red}_g$ immediately gives `gen_norm` (`:214–215`), so `datumOf g t ht` (`:209–216`) turns any `(t, ht)` from Part 1 into a `LabelDatum g`! (Lines `:120–208` also construct a standalone lift `teichM g` directly from $\mathrm{red}_g$ by sending $x \neq 0$ of level $x^{g^d - 1} = 1$ to the unique prime-to-$g$ root of unity $\omega \in \overline{\mathbb Z}$ with $\mathrm{red}_g(\omega) = x$, checking uniqueness and multiplicativity on a common multiple level $d d'$ via `lifts_unique` and `lifts_mul`.) $\square$

**Lemma 13.22 (Frobenius equivariance, regular orbits, and argument-by-argument wiring into `ParamLabel`).** [Lean, read] (with item 3's primary-matrix identification `cuspOn_eq_psi` using the conditional primary-formula bridge `GlobalTheory.CuspFormula.cuspVal_eq_psi`, and cuspidality conditional on `isCharacter_cuspidal_rootSum_regular` at the depth of Sections 13.4.4–13.4.7).

1. *(Frobenius equivariance and exact orbit size)* For any multiplicative map $\theta_0 : \overline{F} \to^* \mathbb C$ and any $m \in \mathbb N$, $\theta_0(x^m) = \theta_0(x)^m$; in particular, for arithmetic Frobenius $\mathrm{Frob}_q(x) = x^q$, $\theta_0(\mathrm{Frob}_q^i(x)) = \theta_0(x)^{q^i}$. Over $\mathbb F_g$ ($g$ prime), every $y \in \overline{\mathbb F}_g$ satisfies $y^{g^{d_y}} = y$ and has $d_y = \deg \operatorname{minpoly}_{\mathbb F_g}(y)$ pairwise distinct Frobenius conjugates $y, y^g, \dots, y^{g^{d_y - 1}}$ (`frobenius_orbit_degreeOverPrimeFieldFbar`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:72–138`). Consequently, if $\zeta \in \overline{F}$ has multiplicative order $\lvert F \rvert^d - 1$ ($d \gt 0$) and $\deg \operatorname{minpoly}_F(\zeta^k) = d$, then $k \lvert F \rvert^i \not\equiv k \pmod{\lvert F \rvert^d - 1}$ for all $0 \lt i \lt d$ (`exponent_regular_of_natDegree_minpoly_pow`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExponentRegularOfNatDegreeMinpolyGeneratorPow.lean:8–20`).
2. *(Exact argument wiring into `exists_cusp_of_regular` and `ParamLabel.isCusp_psi`)* In `GlobalTheory.GreenRegular.exists_cusp_of_regular` (`src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCuspidalCharacterOfRegularCharacterGLn.lean:65–226`), given prime $g$, $d \gt 0$, and $[K : \mathbb F_g] = d$:
   - line `:85` calls Theorem 13.21(1) at $F = \mathbb Z/g\mathbb Z$ (`ZMod g`) to obtain $(\theta_0, h\theta_0)$;
   - lines `:86–130` choose $\iota : K \hookrightarrow_{\mathbb F_g} \overline{\mathbb F}_g$ via `IsAlgClosed.lift`, form the injective character $\lambda := (\mathrm{Units.map}\,\theta_0) \circ (\mathrm{Units.map}\,\iota) : K^\times \to^* \mathbb C^\times$ mapping a generator $\gamma \in K^\times$ to a primitive $(g^d - 1)$-th root of unity, represent each $\theta : K^\times \to^* \mathbb C^\times$ as $\lambda^{k(\theta)}$ (`kOf θ`), and translate `IsRegularChar g d θ` into `hreg θ hθ : ∀ i, 0 < i → i < d → ¬ kOf θ * Nat.card (ZMod g) ^ i ≡ kOf θ [MOD Nat.card (ZMod g) ^ d - 1]`;
   - line `:136` invokes `GlobalTheory.ParamLabel.isCusp_psi θ₀ hθ₀ hd (hreg θ hθ)` (`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:18–49`), passing the exact tuple `(θ := θ₀, hθ := hθ₀, {d := d}, {k := kOf θ}, hd, hk := hreg θ hθ)`, which line `:23` forwards to `T.isCharacter_cuspidal_rootSum_regular (ZMod p) θ hθ d k hd hk` while lines `:179, 214` pass `(θ₀, hθ₀)` directly into `(I4)` and `(I5)`!
3. *(Connecting `LabelDatum` and torus parameters to `ParamLabel.isCuspOf_cuspOn`)* Let $p$ be prime, `L : LabelDatum p`, $\iota$ a finite index type of cardinality $d \gt 0$, $\theta : \mathrm{Tor}\,p\,d \to^* \mathbb C^\times$, and $x \in \mathrm{Fbar}\,p$ satisfying `LabelsChar L θ x` and $\deg \operatorname{minpoly}_{\mathbb F_p}(x) = d$. Then:
   - writing $x = (\mathrm{L.gen}\,d)^k$, one has $\mathrm{thetaOf}(L, d, (\mathrm{L.gen}\,d)^k, z) = (\mathrm{L.teich}\,z)^k$ for all $z^{p^d - 1} = 1$ (`thetaOf_gen`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:50–56`);
   - extending `Units.map L.teich` by zero via Lemma 13.20(3) produces an injective $\omega : \mathrm{Fbar}\,p \to^{*_0} \mathbb C$ agreeing with `L.teich` on $\mu_{p^d - 1}(\mathrm{Fbar}\,p)$, under which `cuspOn θ` equals $y \mapsto (-1)^{d-1}\psi(\mathrm{rootSum}\,\omega\,k)(\mathbb F_p^d, y)$ (`cuspOn_eq_psi`, `:70–100`) and satisfies `IsCuspOf L (minpoly (ZMod p) x) (cuspOn θ)` (`isCuspOf_cuspOn`, `:102–153`, wrapped as `isCuspOf_cuspOn_of_green` at `:154–155` and `T.greenCuspidalChar_isCuspidalOfMinpoly_of_param` at `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCuspidalCharIsCuspidalOfMinpolyOfParamStatement.lean:10–11`).
   Moreover, for every $d \gt 0$ and $\theta : \mathrm{Tor}\,p\,d \to^* \mathbb C^\times$, some $x \in \mathrm{Fbar}\,p$ satisfies `LabelsChar L θ x` (`exists_labelsChar_of_pos`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabelsSemisimpleParameterGLFiniteField.lean:12–36`), `LabelsChar` makes $\theta^m = (\theta')^m \iff x^m = (x')^m$ (`Congr.pow_eq_iff`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LabelledCharactersEqAndCongrPrimeToPart.lean:85–118`), and norm composition `torNorm p h` ($d \mid N$) carries label $x$ of $\theta$ to label $x^n$ of $(\theta \circ \mathrm{torNorm})^n$ (`LabelNorm.labels_norm_pow`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFieldCharacterLabelsCompatNormPowInv.lean:40–55`).

*Proof.* (1) $\theta_0(x^m) = \theta_0(x)^m$ is `map_pow`. In `frobenius_orbit_degreeOverPrimeFieldFbar` (`:76–138`), $\mathbb F_g(y)$ has cardinality $g^{d_y}$ (`:82–85`), so $y^{g^{d_y}} = y$ (`:121–123`). Conversely, if $y^{g^k} = y$ for $k \gt 0$, then the $k$-th iterate of Frobenius fixes $\mathbb F_g(y)$ elementwise (`:88–97`), so every element of $\mathbb F_g(y)$ is a root of $X^{g^k} - X$, forcing $g^{d_y} \le g^k$ and $d_y \le k$ (`:98–119`); if $y^{g^i} = y^{g^j}$ with $0 \le i \lt j \lt d_y$, injectivity of Frobenius gives $y^{g^{j-i}} = y$ with $0 \lt j - i \lt d_y$, a contradiction (`:124–137`). In `exponent_regular_of_natDegree_minpoly_pow` (`:8–20`), if $k q^i \equiv k \pmod{q^d - 1}$ with $0 \lt i \lt d$ and $\zeta^{q^d - 1} = 1$, then $(\zeta^k)^{q^i} = \zeta^{k q^i} = \zeta^k$, so $\operatorname{minpoly}_F(\zeta^k) \mid X^{q^i} - X$, forcing $d = \deg \operatorname{minpoly}_F(\zeta^k) \mid i$ and hence $d \le i$, contradicting $i \lt d$.

(2) Each line in `ExistsCuspidalCharacterOfRegularCharacterGLn.lean:85–136` and `GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:18–49` was verified in Proposition 13.6; here `(I1)` is discharged at `:85` by Theorem 13.21(1), and the only properties of $\theta_0$ consumed anywhere in `exists_cusp_of_regular` or `isCusp_psi` are monoid multiplicativity (`map_one`, `map_mul`, `map_pow`) and nonzero injectivity `hθ₀`.

(3) Fix `L : LabelDatum p` and $d = \lvert \iota \rvert \gt 0$. Because `L.gen d` has order $p^d - 1$, every $z$ with $z^{p^d - 1} = 1$ is $(\mathrm{L.gen}\,d)^n$ for some $n$; `Model.thetaOf_gen_pow` (`src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemRootsBarXSubC.lean:224–244`) checks that `thetaOf` does not depend on the representative $n$ modulo $p^d - 1$, giving $\mathrm{thetaOf}(L, d, (\mathrm{L.gen}\,d)^k, (\mathrm{L.gen}\,d)^n) = (\mathrm{L.teich}((\mathrm{L.gen}\,d)^k))^n = (\mathrm{L.teich}((\mathrm{L.gen}\,d)^n))^k = (\mathrm{L.teich}\,z)^k$ (`thetaOf_gen`, `:50–56`). Extending `Units.map L.teich` by zero via `exists_ext` (`:111–119`) yields an injective $\omega : \mathrm{Fbar}\,p \to^{*_0} \mathbb C$ with $\omega(z) = \mathrm{L.teich}(z)$ whenever $z^{p^d - 1} = 1$, so $\theta(u) = \omega(u)^k$ on `Tor p d`. In `cuspOn_eq_psi` (`:70–100`), Lemma 13.20(2) (`exists_preimage`, `:77`) picks $x_1 \in \mu_{p^d - 1}(\mathrm{Fbar}\,p)$ with $\omega(x_1) = \mathrm{rootC}(p^d - 1)^k$, rewrites `torVal θ z = ω z ^ k = labelChar ω d x_1 z` on primary eigenvalues (`:82–93`), and applies `CuspFormula.cuspVal_eq_psi` (`:94`) plus basis reindexing `Fintype.equivFin ι` (`:95–100`). In `isCuspOf_cuspOn` (`:102–153`), writing $x = (\mathrm{L.gen}\,d)^k$ (`:110`) and applying part (1)'s `exponent_regular_of_natDegree_minpoly_pow` (`:129`) feeds `isCusp_psi` (`:128`) for cuspidality; for any root $x_0 = x^{p^j}$ of $\operatorname{minpoly}_{\mathbb F_p}(x)$ (`:131`) and any root $z$ of an irreducible $\operatorname{charpoly}(y)$, cyclic shift invariance $\sum_{i \lt d} (\omega(z)^{p^j})^{k p^i} = \sum_{i \lt d} \omega(z)^{k p^i}$ (`sum_shift`, `:144–145`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:443–470`) identifies the root power sum with $\sum_{i \lt d} \mathrm{thetaOf}(L, d, x^{p^j}, z^{p^i})$ (`:146–152`). Finally, `exists_labelsChar_of_pos` (`:18–35`) uses primitivity of `L.teich (L.gen d)` in $\mu_{p^d - 1}(\mathbb C)$ to solve $\theta(\mathrm{L.gen}\,d) = \mathrm{L.teich}(\mathrm{L.gen}\,d)^k$ and sets $x := (\mathrm{L.gen}\,d)^k$; `Congr.pow_eq_iff` (`:85–118`) evaluates at `L.gen d` and cancels via `L.teich_inj`; and `labels_norm_pow` (`:40–55`) uses `L.gen_norm` so `torNorm` sends $(\mathrm{L.gen}\,N)^k \mapsto (\mathrm{L.gen}\,d)^k$. $\square$

**Proposition 13.23 (Choice of lift, coordinates, and the resulting character).** [Expository] for the common finite layer argument. The formal comparison lemmas used below are [Lean, read] at the scope recorded in the source table.

Let $g$ be prime, $d\ge1$, $F=\mathbb F_g$, and $[K:F]=d$. Write $N=g^d-1$. A lift $\omega$ means an injective zero-preserving multiplicative map from $\overline F$ to $\mathbb C$. Write $\psi_{\omega,k}(V,T)$ for the inverse on invariant subspaces with input $s_{\omega,k}(P)=\sum_{\xi\in\operatorname{roots}(P)}\omega(\xi)^k$, counting roots in $\overline F$ with multiplicity. For an $F$-embedding $\iota:K\hookrightarrow\overline F$ put $\lambda=\omega\circ\iota$ on $K^\times$. There is a unique exponent class $k$ modulo $N$ with $\theta=\lambda^k$. The value assigned to $\theta$ at $T\in\mathrm{GL}_d(F)$ is $(-1)^{d-1}\psi_{\omega,k}(F^d,T)$. This function is independent of the lift, the embedding, and the natural-number representative of $k$. For regular $\theta$, the preceding character theorem identifies it as cuspidal.

*Comparison on a common finite layer.* A lift maps the units of each $\mathbb F_{g^e}$ bijectively onto the $(g^e-1)$-st complex roots of unity by injectivity and equality of cardinalities. Every element of $\overline F^\times$ lies in one of these groups. Conversely each order prime to $g$ divides $g^e-1$ for some $e\ge1$, since $g$ is invertible modulo that order. Thus any two lifts have the same image. The map $\alpha=\omega^{-1}\circ\omega'$ is the unique multiplicative bijection with $\omega\circ\alpha=\omega'$. It preserves multiplicative orders and acts on each finite cyclic layer by a unit power, since it takes a generator to a generator. These are the comparisons in `exists_alpha` and `exists_exp`.

Set $D=d!$, $L=\mathbb F_{g^D}\subset\overline F$, and $B=g^D-1$. Let $R$ be the exponent of $\alpha$ on $L^\times$, a unit modulo $B$. For any $T$-invariant subspace $W$ of dimension $a$, the restriction $T|_W$ is injective and hence bijective. A root $\xi$ of its characteristic polynomial is nonzero and its minimal polynomial divides that characteristic polynomial. Thus $e=\deg\operatorname{minpoly}_F(\xi)$ satisfies $1\le e\le a\le d$. The zero-dimensional restriction has no roots. Since $e\mid d!$, $\xi$ belongs to $\mathbb F_{g^e}\subset L$ and has order dividing $B$. In the primary case the polynomial is a power of one irreducible and $e\mid a$; this is the case in which `root_pow` gives the smaller period $g^a-1$.

Choose natural exponents $k,m$ with $Rm\equiv k\pmod B$. For every root at every restriction,
$$\omega'(\xi)^m=\omega(\xi)^{Rm}=\omega(\xi)^k.$$
Summing over the unchanged multiset gives equality of the polynomial inputs on each restriction. The equality includes an empty multiset and includes exponent zero under the stated congruence.

In Lean, `invariantSubspaceMobiusInverseRec` starts at zero at depth zero. At depth $n+1$ it takes the input at the current characteristic polynomial and subtracts the sum of depth-$n$ values on all proper invariant subspaces. Induct on common depth, simultaneously for all $T|_W$. At depth zero both values vanish. At depth $n+1$ the polynomial inputs agree. A proper invariant subspace for $T|_W$ is itself $T$-invariant and its iterated restriction acts by the same operator as its direct restriction. Every summand agrees by the induction hypothesis. Taking depth $d+1$, the depth defining `psi` on $F^d$, gives $\psi_{\omega',m}(F^d,T)=\psi_{\omega,k}(F^d,T)$.

*Descent to the intrinsic parameter.* Both embeddings of $K$ have image the unique degree-$d$ subfield, and $\iota'=\operatorname{Frob}_g^j\circ\iota$ for some $0\le j\lt d$. Thus $\lambda'=\lambda^{Rg^j}$. If $\theta=(\lambda')^{k'}=\lambda^k$ then $Rg^j k'\equiv k\pmod N$. Choose $m$ with $Rm\equiv k\pmod B$. Since $N\mid B$, cancellation gives $m\equiv g^j k'\pmod N$. To pass from $m$ to $k'$ with the lift $\omega'$ fixed, use (I4) and (I5) of §13.4.6. For a test exponent $l$, the Gram pairing is the order of the group times the number of $0\le i\lt d$ with $mg^i\equiv l\pmod N$. This count equals that for $k'$ because $i\mapsto i+j\bmod d$ permutes the indices and $g^d\equiv1\pmod N$. The primitive class-function expansion uses the same test functions for both exponents. All coefficients agree and the common normalization is nonzero. Hence the functions agree pointwise on $\mathrm{GL}_d(F)$, and the sign is the same in both constructions. With $j=0$ this also proves independence of representatives. For $k=0$ take $m=0$, even if $k'$ was chosen positive. This reasoning includes $N=1$, whose exponent group has one class. The archive's fixed-lift orbit step is in `exists_cusp_of_regular`, lines 206–225. The common-layer comparison applies its formula across different choices.

For the elliptic trace, replacing a root $z$ of an irreducible degree-$d$ characteristic polynomial by $z^{g^j}$ rotates the list in $\sum_{i=0}^{d-1}\theta(z^{g^i})$. With a fixed lift the reverse implication on regular parameters follows from testing equality of GL functions against the second exponent in (I4). Its self-count contains $i=0$, so the first exponent has a Frobenius iterate equal to the second modulo $N$. This is the argument at lines 184–205.

*Explicit generators and polynomial labels.* For a label datum $(\omega,v)$ in degree $d$, the label $x$ denotes the character sending $z=v^n$ to $\omega(x)^n$. Thus $x=v^k$ denotes the $k$-th power of the lift on the layer. Frobenius sends $x$ to $x^g$ and raises the character to its $g$-th power. The regular labels are exactly the roots of degree $d$ by Lemma 13.22. If $\omega'(u)=\omega(u^a)$ on this layer and $v'=v^b$, then $z=(v')^{b^{-1}n}$. Substitution yields
$$\mathrm{thetaOf}(L',d,x',z)=\mathrm{thetaOf}(L,d,(x')^{ab^{-1}},z).$$
A fixed character therefore has $x'=x^{a^{-1}b}$. This power bijection commutes with Frobenius and so transports the polynomial label to $\operatorname{minpoly}_F(x')$. It also compares the elliptic traces in `IsCuspOf` term by term over the corresponding label roots. With the generator fixed, the kernel on primitive polynomial labels is exactly $\langle g\rangle$, since a primitive $x$ satisfies $x^{a^{-1}}=x^{g^j}$ precisely when $a^{-1}\equiv g^j\pmod N$. With norm-compatible generators, the pulled-back character takes on the large generator the original value on the small generator. Its label is the same element viewed in the larger field. In exponent coordinates the multiplier from degree $d$ to degree $D$ is $(g^D-1)/(g^d-1)$.

*Fixed complex reference root and the square.* Let $c_N=\exp(2\pi i/N)$ as in `rootC`. The implicit generator of `labelChar` is $\omega^{-1}(c_N)$. Write $\omega(y)=c_N^n$ and $\omega(x')=c_N^s$. Under $\omega'$ the same elements have logarithms $an$ and $as$, so
$$\mathrm{labelChar}(\omega',d,x',y)=c_N^{a^2sn}
 =\mathrm{labelChar}(\omega,d,\beta(x'),y),\qquad \beta=\alpha\circ\alpha.$$
This is `exists_beta`. The same direction is visible in the recursive formula. The exponent of $x'$ relative to the reference root and $\omega'$ is $as\bmod N$, while the exponent of $\beta(x')$ relative to $\omega$ is $a^2s\bmod N$. With the field embedding fixed, these exponents give the same intrinsic character since $\omega'(y)^{as}=\omega(y)^{a^2s}$ on the degree-$d$ torus. Proposition 13.23 gives equality on the whole general linear group, and `cuspVal_eq_psi` identifies these pointwise values with the two primary formulas. The explicit-generator rule gives the same result because the implicit generator moves by $b=a^{-1}$, so the label of a fixed character moves by $a^{-2}$. In degree one the same pairing transports tame labels on base-field units. Evaluation at the preimage of $c_{g-1}$ recovers the label by injectivity, and inversion of the character sends the label to its inverse.

The map $\beta$ carries the full root orbit of $\operatorname{minpoly}_F(x')$ to that of $\operatorname{minpoly}_F(\beta(x'))$. Factoring a monic polynomial and carrying each orbit with its multiplicity gives the unique monic polynomial with the transported root multiset. This is `Tr`, with inverse given by $\beta^{-1}$. It preserves degrees, divisibility, squarefreeness and the absence of a zero root. The prime-to-$\ell$ part commutes with transport since it uses only multiplicative order and exponentiation.

For an invertible matrix with primary characteristic polynomial, all its distinct roots lie in the torsion layer of the matrix size by `root_pow`. The coefficient outside the sum in `cuspVal` depends only on the matrix, so `exists_beta` compares the summands with that coefficient fixed. On the other branch `cuspVal` is zero for both labels. This gives `cuspVal_congr`. In `isTypeChar_tr` apply it in every diagonal block, transporting the root and polynomial labels and preserving the block representation and its induced character. The displayed direction in `FullGood.change` is from the primed datum to the unprimed datum. Transport the matching base-field labels by the same root bijection. Degree and squarefree conditions survive, equalities of prime-to-$\ell$ parts pull back by injectivity, and both remaining factor conditions follow by divisibility and inverse transport. A forbidden divisor of prescribed degree would pull back to a forbidden divisor of the same degree, while the required large prime-degree irreducible factor maps to another irreducible of that degree.

*The conditional block-formula interface.* The identifier `CuspidalCharacterFormula` is a proposition. For a specified lift and cuspidal block datum it supplies nonzero labels of degree the corresponding block size and expresses the character as the product of the `cuspVal` functions. The proof `typeChar_full_of_torus` takes this proposition as $H$ and uses `Ext` to compare the unit-group lift with the zero-preserving lift. For a fixed block choose a root of its prescribed torus polynomial. Vary the torus element in that block through preimages of all powers of the reference root, with the other blocks at the unit. The proof constructs these test matrices by `exists_block`. The other blocks give identical nonzero factors on both sides, and `torus_coef_ne` gives the nonzero scalar in the active block. After cancellation and use of `sum_period` to extend the test sums to the full block degree, sums of powers for the two complex Frobenius orbits agree. The supplied `mem_orbit_of_sums` gives orbit membership. Injectivity then gives the desired equality of finite-field minimal polynomials. The consumer uses $H$ as input (its block-test inputs and complete line-by-line proof are read in [§13.4.9.4](#13494-block-test-matrices-torus-values-and-the-orbit-criterion-from-power-sums) below). The separate `CuspFormula.cuspVal_eq_psi` bridge compares the primary formula with the recursion on invertible matrices. Its hypothesis on the label is $\omega(x)=c_N^k$ with $x$ in the degree-$d$ torsion layer. In the primary branch, choose a root $y$ of the irreducible factor and write the characteristic polynomial as $P^m$ for $P=\operatorname{minpoly}_F(y)$. The distinct roots are exactly the roots of $P$, and their number is $e=\deg P$. The kernel-dimension input gives the dimension of $\ker P(T)$ as $e$ times the eigenspace dimension, for every root of $P$. Thus the eigenspace dimensions agree. The primary Möbius identity now gives $\psi_{\omega,k}=s_{\omega,k}(P)\prod_{1\le i<t}(1-g^{ei})$, where $t$ is that eigenspace dimension. For a root $z$ of $P$, write $\omega(z)=c_N^n$ using the primary root bound. The term $\mathrm{labelChar}(\omega,d,x,z)$ is $(c_N^k)^n=\omega(z)^k$. The distinct-root sum and the factors therefore agree after inserting the sign $(-1)^{d-1}$. In the nonprimary branch the supplied vanishing theorem for primitive class functions gives zero, matching the definition of `cuspVal`.

**Remarks 13.4.9.**

1. *Comparison with Green (1955) and Witt-vector formalization.* For matrices of fixed size $n$ over $\mathrm{GF}(q)$, Green works inside the finite universal splitting field $\mathfrak F^\ast = \mathrm{GF}(q^{n!})$ ([Green1955, §1, p. 405]). In his proof of Theorem 1 ([Green1955, §3, p. 414]), Green explicitly notes that any two multiplicative isomorphisms $\theta, \phi : M(\mathfrak F^\ast) \hookrightarrow \mathbb C^\times$ satisfy $\theta = \phi^r$ for some integer $r$ (matching Proposition 13.23(1)), and constructs one such $\phi$ by reducing the $(p^a - 1)$-th roots of unity of $\mathbb Q(\zeta_{p^a - 1})$ modulo a prime ideal $\mathfrak p \mid p$ and inverting the reduction map. In the archive, `GlobalTheory.GLq.Model.teichM` (`MemRootsBarXSubC.lean:12–208`, Theorem 13.21(2)) globalizes Green's reduction method to $\overline{\mathbb Z}/Q \hookrightarrow \overline{\mathbb F}_g$ across all degrees at once, whereas the `(I1)` supplier `TeichEmb.exists_teichmuller` (`ExistsTeichmullerMapAlgebraicClosureFiniteField.lean:24–77`, Theorem 13.21(1)) goes in the opposite direction via $p$-typical Witt vectors $W_p(\overline{F})$ ([Hazewinkel2009]; [CommelinLewis2021]) and `IsAlgClosed.lift`, working uniformly for every finite field $F$ without choosing compatible roots of unity in $\mathbb C$ beforehand.
2. *Where the condition $5 \le p$ enters — and where it does not.* Theorem 13.21, Lemma 13.22, and Proposition 13.23 hold for **every** prime ($p = 2, 3$ included, as in Examples 13.18–13.19). In `GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:154–155`, the wrapper `isCuspOf_cuspOn_of_green` takes both `Green` and `5 ≤ p` as unused hypotheses (`fun _ _ _ L _ ... => isCuspOf_cuspOn L θ x hd hL hx`), matching the interface expected by `Labels.series` (`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeToPartFrob.lean:144, 159`). In `PrimeToPartFrob.lean`, the assumption `5 ≤ p` is actually used in `good_iff` (`:92, 133–134`, to ensure the auxiliary prime $\ell = 2$ satisfies $2 \neq p$) and in `GLq.Label.lab_eq` (`src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraSeriesLabelExistsUniqueGLn.lean:78–83`, via `cuspidalCharacter_label_unique_GLn`). Besides `ExistsCuspidalCharacterOfRegularCharacterGLn.lean:85` and `CuspidalCharacterFormula.lean:3`, `(I1)` is also imported by `EqOfIsPrimitiveOfEqOnEllipticFiniteGL.lean:220` (proving primitive irreducible characters of $\mathrm{GL}_d(F)$ are determined by their elliptic values), `PResEmbEx.lean:3`, and `IsIrreducibleTransportRep.lean:5` [Lean].
3. *Scope of the reading.* The primary bridge proof and the conditional block consumer are read at their stated interfaces. The source table names the deeper primary and block inputs. The supply of (I2), (I8), and the deeper hypotheses of §§13.4.4–13.4.8 retain their earlier reading levels here; §13.4.10 reads (I2) and (I8). For singular endomorphisms the termwise common-layer comparison also works when both exponents are positive (zero roots contribute zero), or both are zero. The example with characteristic polynomial $X$ precludes the unrestricted claim with one exponent zero and the other positive.

**Table 13.4.9 (source-to-text map).** Paths are relative to `lean/` in the pinned archive `lean.tar.gz` (SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`), or to Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`.

| Reading | Role in §13.4.9 | Archive / Mathlib path and lines |
|---|---|---|
| R3 / [Lean, read] | `(I1)` statement wrapper `T.exists_teichmuller_map_algebraicClosure_finiteField` | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsTeichmullerMapAlgebraicClosureFiniteFieldStatement.lean:7–8` |
| R3 / [Lean, read] | Finite-order helper and `(I1)` Witt-vector producer `CuspGL.TeichEmb.exists_teichmuller` | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsTeichmullerMapAlgebraicClosureFiniteField.lean:9–77` |
| R3 / [Lean, read] | `WittVector.teichmuller`, ghost components, polynomial reduction, `teichmuller_coeff_zero`, `teichmuller_zero` | `Mathlib/RingTheory/WittVector/Teichmuller.lean:44–126` (commit `0df444a`) |
| R3 / [Lean, read] | Parallel algebraic-integer reduction model `exists_red`, `gen_prim`, `ez_pow`, `teichM`, `datumOf`, `thetaOf_gen_pow`, `thetaOf_norm` | `src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemRootsBarXSubC.lean:12–254` |
| R3 / [Lean, read] | Main-path `(I1)` call site, $\lambda = \theta_0 \circ \iota$, exponent `kOf`, regularity `hreg`, call to `ParamLabel.isCusp_psi` | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCuspidalCharacterOfRegularCharacterGLn.lean:65–225` |
| R3 / [Lean, read] | `ParamLabel.isCusp_psi`, `thetaOf_gen`, `torVal_eq`, `cuspOn_eq_psi` (cond. on `cuspVal_eq_psi`), `isCuspOf_cuspOn`, `isCuspOf_cuspOn_of_green` + wrapper | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:18–156`; `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCuspidalCharIsCuspidalOfMinpolyOfParamStatement.lean:10–11` |
| R3 / [Lean, read] | Regularity of generator-power exponents `CuspGL.exponent_regular_of_natDegree_minpoly_pow` + wrapper | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExponentRegularOfNatDegreeMinpolyGeneratorPow.lean:8–20`; `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExponentRegularOfNatDegreeMinpolyGeneratorPowStatement.lean:7–8` |
| R3 / [Lean, read] | Frobenius orbit size `frobenius_orbit_degreeOverPrimeFieldFbar`, `pow_dg`, `exists_prim`, `labelChar_eq`, `exists_preimage`, `sum_shift` | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:63–305, 443–470` |
| R3 / [Lean, read] | Change-of-embedding automorphisms `exists_alpha`, `exists_exp`, `exists_beta`, polynomial transport `Tr`, `tr_minpoly`, `exists_tr`, `isGood_tr`, `isTypeChar_tr`, zero extension `exists_ext`, and `FullGood.change` | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean:52–85, 126–351`; `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFamilyOfRealised.lean:43–67` |
| R3 / [Lean, read] | `LabelsChar` existence, power/congruence equivalence, and norm compatibility | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabelsSemisimpleParameterGLFiniteField.lean:12–71`; `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LabelledCharactersEqAndCongrPrimeToPart.lean:73–127`; `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFieldCharacterLabelsCompatNormPowInv.lean:15–83` |
| Definitions | `Fbar`, `rootsBar`; `LabelDatum`, `thetaOf`, `IsCuspOf`; `Tor`, `torNorm`, `torVal`, `cuspChar`; `LabelsChar`, `cuspOn`; `rootC`, `labelChar`, `IsTypeChar` | `src/Formalism/CyclotomicNorms/StatementT.lean:14–18`; `src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabelDatum.lean:81–97`; `src/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/LevelCuspCharacters.lean:98–154`; `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LabelsCharOne.lean:13–33`; `src/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/CuspValueComparison.lean:18–46` |
| R2 / [Lean] | Mathlib Witt-vector functoriality, domain, and $p$-adic ring isomorphism (`map_injective`, `instIsDomain`, `equiv`) | `Mathlib/RingTheory/WittVector/Basic.lean:253, 260`; `Mathlib/RingTheory/WittVector/Domain.lean:117`; `Mathlib/RingTheory/WittVector/Compare.lean:199` (commit `0df444a`) |
| Definitions and R3 | `rootSum`, finite-depth recursion, stabilization and `psi_eq` | `src/Development/AbelianVarietyTheory/Definitions/CommutativeAlgebra/InvariantSubspaceMobiusInverseRecEqOfFinrankLt.lean:24–66` |
| R3 / [Lean, read] | Primary root bound and pointwise transport, `root_pow` and `cuspVal_congr` | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean:88–135` |
| Definition and conditional R3 in [§13.4.9.4](#13494-block-test-matrices-torus-values-and-the-orbit-criterion-from-power-sums) | Block formula hypothesis and its consumer, `exists_block`, `torus_coef_ne`, `CuspidalCharacterFormula`, `typeChar_full_of_torus`, and `TorusGood.full` | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean:380–502`; `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFamilyOfRealised.lean:78–91` |
| Conditional R3 | Primary and nonprimary branches of `CuspFormula.cuspVal_eq_psi` | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabel.lean:132–185` |
| R3 / [Lean, read] in [§13.4.9.1](#13491-from-one-eigenspace-to-the-polynomial-kernel) | Primary input `T.finrank_ker_aeval_eq_natDegree_mul_finrank_eigenspace'` | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankKerAevalEqNatDegreeMulFinrankEigenspaceAl.lean:5–147`, forwarding statement `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankKerAevalEqNatDegreeMulFinrankEigenspaceAlStatement.lean:5–6` |
| R3 / [Lean, read] in [§13.4.9.2](#13492-from-invariant-subspaces-to-the-primary-character-value) | Primary input `T.invariantSubspaceMobiusInverseCharpoly_primary_eq` | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantSubspaceMobiusInverseCharpolyPrimaryEq.lean:15–206` and forwarding statement `InvariantSubspaceMobiusInverseCharpolyPrimaryEqStatement.lean:7–8` |
| R2 / [Lean] | Input to the zero branch, `T.classFn_eq_zero_of_charpoly_not_irreducible_pow` | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/EqZeroOfNotPrimaryStatement.lean:6` |
| R3 / [Lean, read] in [§13.4.9.4](#13494-block-test-matrices-torus-values-and-the-orbit-criterion-from-power-sums) | Block-test inputs `exists_matrix`, `charpoly_eq_pow`, `rootsBar_pow`, `finrank_eig`, `cuspVal_eq_torusValue`, `sum_shift`, `sum_period`, `period_of`, `mem_orbit_of_sums` | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:306–529` |
| R3 / [Lean, read] in [§13.4.9.5](#13495-nonvanishing-of-character-times-level-idempotents-for-cuspidal-product-types) | Character projector pairings, block-coinduction realization, recovery from `IdemTie`, and twisted base-level nonvanishing | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffChiIdemMul.lean:1–47`; `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChiIdemMulLvlIdemBaseNeZero.lean:1–455` |
| [Lean] interfaces in §13.4.9.5 | Upstream `IdemTie`, Whittaker multiplicity one and the row consumer | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimPartsAtIffBadAndOff.lean:256–257`; `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspIndProdCharOfIsProdCuspChar.lean:15–29`; `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HarishChandraInputsCombined.lean:41–52` |
| R3 / [Lean, read] in [§13.4.9.6](#13496-from-whittaker-dimension-to-the-twisted-base-level-sum) | Zero-cut dimension, inverse twist, product of local sums and base-level transport | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerSpaceDimParabolicInductionCuspidalEqOne.lean:10–41` and the declarations in the linked source ledger |
| Interfaces consumed from §13.4.6 | Gram and primitive expansion identities (I4)/(I5) | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/InvertibleEndInnerProductRootPowerSumMobiusStatement.lean:7`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/PrimitiveClassFunctionExpansionRootSumsStatement.lean:7` |

### 13.4.9.1 From one eigenspace to the polynomial kernel

In the primary branch of [§13.4.9](#1349-teichmüller-lifts-frobenius-orbits-and-choice-of-labels), the invariant-subspace formula asks for the dimension of a kernel over the original finite field. The root-by-root formula instead sees eigenspaces over the algebraic closure. A characteristic polynomial records the size of each primary part, including any nilpotent thickening. To pass between the two formulas we need the dimension killed by a single application of the irreducible polynomial.

**A thickened companion block over $\mathbb F_2$.** [Expository] Put $f=X^2+X+1$, which has no root in $\mathbb F_2$, and let
$$
C=\begin{pmatrix}0&1\\1&1\end{pmatrix},\qquad
M=\begin{pmatrix}C&I_2\\0&C\end{pmatrix}.
$$
The determinant of $XI_2-C$ is $f$, so $\chi_M=f^2$. Direct multiplication gives $C^2=C+I_2$. The upper off-diagonal block of $M^2$ is $2C=0$, so
$$f(M)=M^2+M+I_4=\begin{pmatrix}0&I_2\\0&0\end{pmatrix}.$$
It sends $(u,v)$ to $(v,0)$. Its kernel consists of the first two coordinates and has dimension $2$ over $\mathbb F_2$. Since $f(M)\ne0$ and $f(M)^2=0$, the primary part is the whole four-dimensional space and the matrix is nonsemisimple.

For either root $a$ in $\mathbb F_4$, write $B_a=C-aI_2=\begin{pmatrix}a&1\\1&1+a\end{pmatrix}$. Its second row is $(1+a)$ times the first, since $a(1+a)=1$. Its kernel is the line through $(1,a)$ and its image is the line through $(1,1+a)$. The eigenvector equations for the same $M$ are $B_av=0$ and $B_au=v$. The two lines meet only in zero, so $v=0$ and $u$ is a multiple of $(1,a)$. The two roots are $a$ and $a+1$, and the calculation applies to both. Thus $\dim_{\mathbb F_2}\ker f(M)=2\cdot1$. The root $a$ has algebraic multiplicity $2$ in $\chi_M$. Also $B_a^2=B_a$ by matrix multiplication and $(M-aI_4)^2=\operatorname{diag}(B_a,B_a)$, whose kernel has dimension $2$. Its powers from exponent $2$ onward have this same kernel, since the even powers are $\operatorname{diag}(B_a,B_a)$ and the odd powers from exponent $3$ have upper off-diagonal block $B_a$. The generalized $a$-eigenspace therefore has dimension $2$, while the ordinary one has dimension $1$.

**Several blocks over $\mathbb F_3$.** [Expository] Now put $f=X^2+1$, with values $1,2,2$ at $0,1,2$, and take the singular matrix
$$
C=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad M=\operatorname{diag}(C,C,0).
$$
Here $C^2=-I_2$ and $\det(XI_2-C)=f$. Hence $\chi_M=Xf^2$ and $f(M)=\operatorname{diag}(0_2,0_2,1)$. Its kernel has precisely the four free coordinates in the first two blocks. For either root $b$ in $\mathbb F_9$, the two rows of $C-bI_2=\begin{pmatrix}-b&-1\\1&-b\end{pmatrix}$ are proportional with factor $b$. Each block contributes the free vector $(s,-bs)$, while the last scalar block $-b$ forces the last coordinate to vanish. The full eigenspace is thus the set of $(s,-bs,t,-bt,0)$ and has dimension $2$. This proves $4=2\cdot2$ by evaluation of the two matrices. Each root has algebraic multiplicity $2$ here, and each generalized eigenspace already equals the ordinary eigenspace because $C$ has distinct eigenvalues after extension.

**Definitions.** For a field $K$ and endomorphism $S$ of a finite-dimensional $K$-space, write $p(S)=\sum_i p_i S^i$ for $p=\sum_i p_iX^i$, with constant terms acting by scalar multiples of the identity. Lean writes this as `aeval S p`. For a finite index set $\iota$ with decidable equality, $M$ acts on $K^{\iota}$ by column multiplication (`Matrix.toLin' M`). Write $M_L$ for the matrix obtained by applying a field embedding $K\to L$ entrywise, using the same index set and basis. The geometric multiplicity at $a\in L$ is $g_M(a)=\dim_L\ker(M_L-aI)$, including zero if $a$ is absent. The generalized eigenspace is the stabilized kernel of $(M_L-aI)^j$, and the algebraic multiplicity is the exponent of $X-a$ in $\chi_{M_L}$. In a splitting field the stabilized kernel has dimension equal to that exponent.

**Lemma (scalar extension preserves the polynomial nullity).** [Lean, read] For any embedding $K\to L$, finite $\iota$ with decidable equality, square $M$ over $K$ and $p\in K[X]$, one has
$$\dim_K\ker p(M)=\dim_L\ker p_L(M_L),$$
where $p_L$ has the embedded coefficients.

*Proof.* For any square matrix $A$ of rank $r$, choose invertible $V,U$ such that $VAU$ is $\operatorname{diag}(I_r,0)$ up to reindexing. This form comes from separate changes of basis in the source and target: choose a basis of the kernel, extend it to the source, and extend the independent images of the extra basis vectors to a target basis. Mapping the equation to $L$ keeps $V$ and $U$ invertible because their determinants map to nonzero determinants. The same diagonal has rank $r$ over $L$. Rank-nullity gives equal nullities since the two coordinate spaces have the same number of basis vectors. For $A=p(M)$, the matrix-to-endomorphism correspondence is an algebra equivalence and preserves all the sums, powers and scalar matrices defining evaluation. Entrywise mapping preserves these operations and maps $p_iI$ to the embedded $p_i$ times $I$. Thus $p(M)_L=p_L(M_L)$, and the nullity result applies. [A2: `FinrankKerAevalEqNatDegreeMulFinrankEigenspaceAl.lean:5–78`.]

**Lemma (coprime polynomial kernels).** [Lean, read] For a finite-dimensional $K$-space with endomorphism $S$ and coprime $p,q\in K[X]$,
$$\ker (pq)(S)=\ker p(S)\oplus\ker q(S).$$
Indeed, from $up+vq=1$, any $w$ killed by $(pq)(S)$ decomposes as $v(S)q(S)w+u(S)p(S)w$. The first summand is killed by $p(S)$ and the second by $q(S)$, since polynomials in $S$ commute. A vector killed by both is zero by the same identity, and both kernels lie in the kernel of the product. Induction extends this to pairwise coprime factors, with the empty product acting as the identity. In particular distinct $X-a$ give a direct sum of ordinary eigenspaces. [A2: `FinrankKerAevalEqNatDegreeMulFinrankEigenspaceAl.lean:80–105`.]

**Theorem (finite-field polynomial kernel descent).** [Lean, read] Let $F$ be any finite field and $L=\overline F$. For every finite index set $\iota$ with decidable equality, every $M\in\operatorname{Mat}_{\iota\times\iota}(F)$, every irreducible $f\in F[X]$, and every $y\in L$ satisfying $f(y)=0$, one has
$$\dim_F\ker f(M)=\deg(f)\,\dim_L\ker(M_L-yI).$$

*Proof.* Scalar extension first gives the dimension of $\ker f_L(M_L)$. Finite fields are perfect: if $|F|=q$ and $d=\deg f$, a root generates a field with $q^d$ elements and is killed by $X^{q^d}-X$. Its minimal polynomial is the monic normalization of $f$, so divides this polynomial of derivative $-1$. Consequently $f_L=c\prod_{a\in R}(X-a)$ with $c\ne0$ and $|R|=d$. Multiplication by $c$ leaves the kernel unchanged. The coprime-kernel lemma gives
$$\dim_F\ker f(M)=\sum_{a\in R}\dim_L\ker(M_L-aI).$$
The monic normalization of $f$ is the minimal polynomial of every $a\in R$ and of $y$. In the normal extension $L/F$, there is an $F$-automorphism $\sigma$ sending $y$ to $a$. Equivalently over the finite field, the roots are the orbit of $y$ under $x\mapsto x^q$. Applying $\sigma$ entrywise sends $M_L-yI$ to $M_L-aI$ because $\sigma$ fixes the original matrix entries. The nullity lemma applied across the field automorphism gives equal dimensions. Coordinatewise $\sigma$ on vectors gives the same comparison by a semilinear bijection. The sum has $d$ equal terms, proving the formula. [A2: `FinrankKerAevalEqNatDegreeMulFinrankEigenspaceAl.lean:107–147`, forwarding declaration in `FinrankKerAevalEqNatDegreeMulFinrankEigenspaceAlStatement.lean:2–6`.]

**Where each hypothesis enters.** The theorem allows singular matrices, the empty matrix, nonmonic $f$, and a root that is absent from $\chi_M$. The proof works over any base field if $f$ is irreducible and separable and the target field is the algebraic closure. For any nonzero polynomial, factor $f_L=c\prod_a(X-a)^{e_a}$ over $L$. The scalar-extension and coprime-kernel lemmas still give the sum of $\dim_L\ker(M_L-aI)^{e_a}$ over the distinct roots. Each term is an ordinary eigenspace when $e_a=1$, and a generalized kernel at a specified power when $e_a>1$. If $e_a$ is the algebraic multiplicity in $\chi_{M_L}$, it gives the whole generalized eigenspace by Cayley–Hamilton and the coprime-kernel decomposition for $\chi_{M_L}$. On that summand $M_L-aI$ is nilpotent and its characteristic polynomial is the corresponding power of $X$; the block diagonal characteristic polynomial then identifies the dimension.

Over $\mathbb F_3$, taking the separable reducible $f=X(X-1)$ and $M=\operatorname{diag}(0,1,1)$ gives $f(M)=0$ and eigenspace dimensions $1$ at $0$ and $2$ at $1$. The sum gives $3$, while the degree times either dimension gives $2$ or $4$.

**Inseparability and the scope of the formula.** [Expository] Separability is needed for the proof by a sum of ordinary eigenspaces. Over $K=\mathbb F_2(t)$ the polynomial $f=X^2-t$ is irreducible because $t$ has odd valuation at $t$ and a square has even valuation. With $M=\begin{pmatrix}0&t\\1&0\end{pmatrix}$ we have $f(M)=0$. In $L$ there is just one distinct root $y$, and $M_L-yI$ has determinant zero and a nonzero entry $1$. Thus the sum of ordinary eigenspace dimensions over distinct roots is $1$ while the polynomial kernel has dimension $2$.

The degree-times-geometric-multiplicity formula itself survives over every field for irreducible $f$. To see this, let $W=\ker f(M)$ and let $E=K[X]/(f)$. Evaluation makes $W$ an $E$-vector space because $f(M)$ kills $W$. If $r=\dim_E W$, then $\dim_K W=dr$, where $d=\deg f$. Extending a $K$-basis of $W$ gives $W_L=\ker f_L(M_L)$ by inclusion and the scalar-extension lemma. Each $y$-eigenvector lies in $W_L$. On $W_L$, an $E$-basis gives $r$ copies of $L[X]/(f_L)$ with $M_L$ acting by multiplication by $X$. In each copy the elements killed by $X-y$ are the multiples of $f_L/(X-y)$ modulo $f_L$. This follows by cancellation in $L[X]$, and the multiples modulo $f_L$ form a one-dimensional space, even at a repeated root. Thus the geometric multiplicity equals $r$.

**Return to the primary consumer.** [Lean, read] In `GlobalTheory.CuspFormula.cuspVal_eq_psi` the prime field is $F=\mathbb Z/g\mathbb Z$, the size of $M$ is positive, and $M$ is invertible. The labelled parameter $x$ satisfies $x^{g^{|\iota|}-1}=1$ and its lifted value is the reference root to the exponent $k$. In the primary branch, the proof chooses a root $y$ of the irreducible characteristic factor, uses the monic normalization $f=\operatorname{minpoly}_F(y)$, and writes $\chi_M=f^m$ with $m>0$. The root $y$ here comes from the matrix factor. The label $x$ is supplied separately. The local function `he` applies the descent theorem to this same $M$ and $f$ at each root $z$.

| Actual use in `ExistsLabel.lean` | What the kernel identity supplies |
|---|---|
| Lines 151–162 | The common left side $\dim_F\ker f(M)$ for $z$ ranging over the distinct roots of $f$. |
| Lines 163–164 | At $z=y$, the premise $\dim_F\ker f(M)=\deg(f)\,g_M(y)$ for the named primary Möbius formula. |
| Lines 173–181 | At each $z$, the same premise. Cancelling the positive $\deg(f)$ gives $g_M(z)=g_M(y)$ for the product attached to that root. |

The product uses $g_M(y)$ as the upper endpoint in $1\le i<g_M(y)$. The exponent $m$ in $\chi_M=f^m$ is the algebraic multiplicity of each root and remains a separate input to the primary formula. The full primary formula `T.invariantSubspaceMobiusInverseCharpoly_primary_eq` is read in [§13.4.9.2](#13492-from-invariant-subspaces-to-the-primary-character-value). Its affine Möbius input `T.mobiusInversion_affine_finrank_subspaces` and its surjective `AdjoinRoot` input `T.exists_surjective_pi_adjoinRoot_ker_eq_range'` are read in [§13.4.9.3](#13493-möbius-inversion-of-affine-dimension-sums) and [§13.4.9.3.1](#134931-the-adjoinroot-quotient-and-its-coordinates), respectively. The nonprimary vanishing branch uses its own input. The lift and coordinate comparison of §13.4.9 and the Whittaker and Bruhat readings retain their own evidence.

**Classical comparison.** [Paper] Green's §1 gives the Frobenius orbits and the block form $U_\lambda(f)$ on the invertible locus. Each part of $\lambda$ is a string of companion blocks joined by identity blocks. Diagonalize each companion block over the splitting field and regroup coordinates by eigenvalue. The identity connectors then give one Jordan string per root for each part. Thus the geometric multiplicity is the number of parts, its algebraic multiplicity is their sum, and the polynomial kernel over $F$ has dimension $\deg(f)$ times the number of parts by scalar extension. For a monic irreducible $f$ absent from the block form, both dimensions are zero. A nonmonic $f$ is equivalent to its monic normalization because the scalar factor is invertible. A singular $M$ reduces to that locus using the stabilized decomposition $\ker M^n\oplus\operatorname{im} M^n$ for $n=\dim_F F^{\iota}$. Indeed, $M$ acts bijectively on the stabilized image, which therefore meets the stabilized kernel in zero. Rank-nullity gives their direct sum. The restriction to the first summand is nilpotent and on the second it is invertible. When $f(0)\ne0$, $f(M)$ is invertible on the nilpotent summand and a nonzero root gives zero eigenspace there. When $f(0)=0$, irreducibility gives a scalar multiple of $X$ and scalar extension gives the result directly. The preceding proof follows the archive's rank and coprime-kernel route. The block-form derivation places the identity in classical linear algebra. [Green 1955, §1, pp. 405–407](https://doi.org/10.1090/S0002-9947-1955-0072878-2)

**Reading record.** Local R3 covers the A2 production file and forwarding declaration, with the pinned Mathlib interfaces indicated in the [source ledger](../sources/SOURCES.md#polynomial-kernel-descent-in-chapter-13). The examples and the inseparable extension are textbook calculations and proofs. The export-derived community dependency list places both the producer and the forwarding declaration in the union of the five `Main` theorem closures. [Community] Local kernel replay and independent review of this section are pending. [Dependency data](https://github.com/james-shore/rh-proof-dependencies/releases/tag/v0.2.1)

### 13.4.9.2 From invariant subspaces to the primary character value

An invariant subspace contributes to the recursive character formula through the action of the **same matrix** on that subspace. A primary matrix can have many such subspaces, even when its characteristic polynomial has only one irreducible factor. The proof groups those subspaces by their images in a quotient on which the irreducible polynomial acts as zero. Cumulative sums on that quotient are affine in dimension. This is where the product in the character value comes from.

**A thickened quadratic block.** [Expository] Take the same $M=\begin{pmatrix}C&I_2\\0&C\end{pmatrix}$ over $\mathbb F_2$ as in §13.4.9.1, with $C=\begin{pmatrix}0&1\\1&1\end{pmatrix}$ and $f=X^2+X+1$. In $K=\mathbb F_2[a]$ with $f(a)=0$, identify a pair $(r,s)$ with $r+sa$. Then $M(u,v)=(au+v,av)$ and $f(M)(u,v)=(v,0)$. The quotient map is $\pi(u,v)=v$. An invariant subspace is stable under $f(M)$ and under $M-f(M)$, which is multiplication by $a$ on both coordinates. It is therefore a $K$-space. A $K$-line with nonzero second coordinate has a nonzero image under $f(M)$ in the first coordinate line, so it cannot be invariant. This gives the complete list below. The ordinary polynomial kernel is $H$ and the kernel of $f(M)^2$ is $V$. Over the splitting field each companion block splits into the distinct eigenvalues $a,a^2$. The identity connector gives one Jordan string of length two at each root. Each ordinary eigenspace has dimension one and each generalized eigenspace has dimension two.

Fix the lift $\omega(a)=\zeta_3$ and exponent $k=1$. The distinct roots are $a,a^2$ and $c=s(f)=\zeta_3+\zeta_3^2=-1$. Write $\Psi(W)$ for the recursive value on the restriction to $W$. Subtract the values on the preceding subspaces from the input at each row.

| Invariant $W$ | Characteristic polynomial | $\pi(W)$ | Input | $\Psi(W)$ |
|---|---|---|---|---|
| $0$ | $1$ | $0$ | $0$ | $0$ |
| $H=K\times\{0\}$ | $f$ | $0$ | $c$ | $c$ |
| $V=K^2$ | $f^2$ | $K$ | $2c$ | $c$ |

The two image fibers have sizes two and one, with sums $c,c$. The target has $K$-dimension one, so the product is empty. The signed value is $(-1)^3c=1$. For the label convention, take the element $x$ of $\mathbb F_{16}^{\times}$ with $\omega(x)=\operatorname{rootC}(15)$, so that the label uses exactly $k=1$.

**A thickened linear block with more than one image line.** [Expository] Over $\mathbb F_3$ let $M=-I_3+N$, where $Ne_2=e_1$ and $Ne_1=Ne_3=0$, and let $f=X+1$. Then $\chi_M=f^3$, $f(M)=N$, $\ker N=H=\langle e_1,e_3\rangle$, and $\ker N^2=V$. These are also the ordinary and generalized kernels at the sole root $-1$. The quotient map $\pi(x_1,x_2,x_3)=(x_2,x_3)$ kills $\langle e_1\rangle$. Invariance under $M$ is equivalent to invariance under $N$. A subspace is invariant if it lies in $H$ or contains $e_1$. Hence the table lists all ten invariant subspaces. The parameter $b$ runs separately over $0,1,2$ in each row where it occurs. Put $B_\infty=\langle(0,1)\rangle$ and $B_b=\langle(1,b)\rangle$. For the fixed $k=1$ and any injective lift, $c=s(f)=\omega(-1)=-1$. The label $x$ with $\omega(x)=\operatorname{rootC}(26)$ lies in $\mathbb F_{27}^{\times}$.

| Invariant $W$ | $\pi(W)$ | Input $\dim(W)c$ | $\Psi(W)$ |
|---|---|---|---|
| $0$ | $0$ | $0$ | $0$ |
| $L=\langle e_1\rangle$ | $0$ | $c$ | $c$ |
| $L_b=\langle e_3+b e_1\rangle$ | $B_\infty$ | $c$ each | $c$ each |
| $H$ | $B_\infty$ | $2c$ | $2c-4c=-2c$ |
| $P_b=\langle e_1,e_2+b e_3\rangle$ | $B_b$ | $2c$ each | $2c-c=c$ each |
| $V$ | $\mathbb F_3^2$ | $3c$ | $3c-(4c-2c+3c)=-2c$ |

Each $P_b$ has just one invariant line, $L$. The fiber over $0$ has two members, that over $B_\infty$ has four, and those over each $B_b$ and the full quotient have one each. The sums are $c$ at zero, $c$ at every line, and $-2c$ at the top. Cumulative sums at dimensions zero, one and two are $c,2c,3c$. The top value is $c(1-3)$. The signed character formula gives $(-1)^2(-2c)=2$. Using three as the product endpoint would instead use the algebraic multiplicity of $-1$.

**Definition and summation lemma.** [Lean, read] Let $F$ be finite with $q=|F|$, $V$ a finite-dimensional $F$-space, $T$ an endomorphism, and $s:F[X]\to\mathbb C$ satisfying $s(PQ)=s(P)+s(Q)$ for monic $P,Q$. This is the archive's meaning of `IsAdditive`. The character parameter used below is $s=s_{\omega,k}$, with $s_{\omega,k}(P)=\sum_z\omega(z)^k$ over the roots of $P$ with multiplicity for monic $P$. Products of monic polynomials concatenate their root multisets. In particular $s(1)=0$ and $s(f^j)=j s(f)$.

At depth zero the archive's recursion returns zero. At depth $r+1$ it returns $s(\chi_T)$ minus the sum of depth-$r$ values on all proper invariant subspaces. Induction on dimension shows that all depths strictly greater than $\dim_F V$ agree, since any proper subspace has smaller dimension. The archive defines $\psi_s(V,T)$ at depth $\dim_F V+1$. For $W$ invariant, set $\Psi(W)=\psi_s(W,T|_W)$. For every invariant $D\le V$,
$$
\sum_{\substack{W\le D\\T(W)\subseteq W}}\Psi(W)=s(\chi_{T|_D}).
$$
Indeed add the proper-subspace sum back to the recurrence on $D$. Subspaces inside $D$ correspond to subspaces of $V$ contained in $D$ by image and preimage along the inclusion. The two restrictions act identically under the induced linear equivalence. Conjugation transports the full recursion because it preserves characteristic polynomials and bijects proper invariant subspaces with their transported restrictions. This proves the reindexing used in `finsum_psi_le`, including the identification of the top restriction with $T$.

**Primary Möbius identity.** [Lean, read] Suppose $f$ is monic irreducible of degree $d$, $m>0$, $\chi_T=f^m$ and $\dim_F\ker f(T)=dt$ for $t\in\mathbb N$. The theorem applies in particular to $T=M$ acting on the original coordinate space $F^\iota$. Then
$$
\psi_s(V,T)=s(f)\prod_{1\le i<t}(1-q^{di}).
$$

*Proof.* The proof uses the named surjective `AdjoinRoot` quotient and the affine subspace Möbius formula of [§13.4.9.3](#13493-möbius-inversion-of-affine-dimension-sums). The quotient construction provides a surjective $F$-linear $\pi:V\to U=K^t$, with $K=F[X]/(f)$, $\alpha=[X]$, $\pi T=\alpha\pi$ and $\ker\pi=\operatorname{im} f(T)$. Its output dimension agrees with $t$ by cancellation of $d>0$ in the supplied kernel-dimension equality. The power basis gives $[K:F]=d$, so $|K|=q^d$. By Cayley–Hamilton $N=f(T)$ satisfies $N^m=0$.

For an arbitrary $F$-subspace $W$, set $\Phi(W)=\operatorname{span}_K\pi(W)$. If $W$ is invariant, each polynomial in $T$ preserves $W$. Since $\pi(p(T)w)=p(\alpha)\pi(w)$ by linearity and iteration, and every $K$-scalar is $p(\alpha)$ for some $p$, the image $\pi(W)$ already is a $K$-subspace. If it is all of $U$, then every $v$ differs from some $w\in W$ by $Nu$. Thus $V=W+NV$. Repeated substitution gives $V=W+N^jV$ because $NW\subseteq W$. At $j=m$ this gives $W=V$. In particular $U\ne0$, since $U=0$ would allow $W=0$ in this argument but $\dim_F V=dm>0$.

Extend $\Psi$ to all $F$-subspaces by $P(W)=0$ on the noninvariant ones and $P(W)=\Psi(W)$ on the invariant ones. For each $K$-subspace $B\le U$ set
$$
G(B)=\sum_{\Phi(W)=B}P(W).
$$
The raw multiplicity in this sum is one term per original $W$. On the invariant locus the multiplicity of $B$ is the number of invariant $W$ with image $B$, which can vary with $B$. The sum retains the individual weights $\Psi(W)$. Also each point of $U$ has $q^{\dim_F\ker\pi}$ vector lifts, a separate count that does not multiply the sum over subspaces.

Fix $A\le U$ and put $D=\pi^{-1}(A)$, an invariant $F$-subspace by the intertwining identity. The span condition $\Phi(W)\le A$ is equivalent to $W\le D$. The fibers $\Phi(W)=B$ for $B\le A$ are disjoint and exhaust precisely the latter subspaces. Removing the zero terms and applying the summation lemma yields $\sum_{B\le A}G(B)=s(\chi_{T|_D})$. In a basis beginning with $D$, the matrix of $T$ is upper block triangular with the restriction and the quotient endomorphism on the diagonal, so $\chi_{T|_D}$ divides $f^m$. It is monic and thus equals $f^j$ for some $0\le j\le m$ by irreducibility, and $dj=\dim_F D$. The restriction $\pi:D\to A$ is onto with kernel $\ker\pi$. Rank-nullity and restriction of scalars give $\dim_F D=\dim_F\ker\pi+d\dim_K A$. Therefore
$$
\sum_{B\le A}G(B)=\frac{\dim_F\ker\pi}{d}s(f)+s(f)\dim_K A.
$$

The named affine Möbius input says that over a finite field of size $Q$, for a space of positive dimension $t$, if $\sum_{B\le A}G(B)=c_0+c\dim A$ for every $A$, then $G(U)=c\prod_{1\le i<t}(1-Q^i)$. Here the intercept records the dimension of the kernel of the quotient map. Inversion at positive rank cancels the constant term and introduces one factor $1-Q^i$ for each $1\le i<t$. Apply this with $Q=q^d$ and $c=s(f)$. At $B=U$ the only invariant contributor is $V$, by nilpotence as above, and $V$ contributes once by surjectivity. Hence $G(U)=\psi_s(V,T)$ and the asserted product follows.

**Identification on the original matrix.** [Lean, read] For `cuspVal_eq_psi` let $g$ be prime, $F=\mathbb Z/g\mathbb Z$, $n=|\iota|>0$, $M$ invertible and $\omega:\overline F\to\mathbb C$ zero-preserving and multiplicative. Fix the original $x,k$ with $x^{g^n-1}=1$ and $\omega(x)=\operatorname{rootC}(g^n-1)^k$. For a primary characteristic polynomial the proof chooses a matrix root $y$ and uses $f=\operatorname{minpoly}_F(y)$. If the primary factor was supplied nonmonic, its leading coefficient raised to $m$ is one by monicity of $\chi_M$, so replacing it by its monic normalization preserves $\chi_M=f^m$. Since $n>0$, $m>0$. The matrix-to-endomorphism map preserves the characteristic polynomial. Use §13.4.9.1 on this $M,f$ at $y$ to supply $t=\dim_{\overline F}\ker(M-yI)$ to the primary identity. At any other root the same formula gives the same $t$. The distinct root set of $\chi_M$ is that of $f$ and has $d$ elements by separability. It follows that the signed formula is
$$
(-1)^{n-1}\psi_{s_{\omega,k}}(V,M)=
(-1)^{n-1}\sum_{f(z)=0}\omega(z)^k
\prod_{1\le i<t}(1-g^{di}).
$$
Here $\omega(z)^k$ is counted once per root. The exponent $m$ is the algebraic multiplicity of each root and hence the dimension of each generalized root space. The integer $t$ is the common ordinary eigenspace dimension, which determines the product endpoint. The archive's sign $(-1)^{n-1}$ is external to the Möbius identity, whose product alone has sign $(-1)^{t-1}$.

Since $f\ne X$ and $d\mid n$, each root $z$ is a unit in the degree-$n$ finite field inside $\overline F$. For $N_0=g^n-1$ there is thus an exponent $a$ with $\omega(z)=\operatorname{rootC}(N_0)^a$. The inherited label comparison gives $\operatorname{labelChar}(\omega,n,x,z)=\omega(x)^a=\omega(z)^k$. The equality follows from the original $x,k$ normalization and commutativity of the product $ka$. This is the termwise identification in `cuspVal_eq_psi`. The choice of a matrix root $y$ leaves this calculation unchanged by the preceding kernel and root-choice results.

For `cuspOn_eq_psi`, retain the additional hypothesis that $\omega$ is injective and that the given torus character $\theta$ on the $(g^n-1)$-torsion units is $z\mapsto\omega(z)^k$ after coercion to $\mathbb C$. The finite-torus preimage statement supplies $x$ with the prescribed lift. Evaluate `cuspOn` on a matrix indexed by $\mathrm{Fin}(n)$ by reindexing it along the equivalence $\iota\simeq\mathrm{Fin}(n)$. The determinant remains nonzero. On each primary root, `torVal_eq` replaces the extended torus character by $\omega(z)^k$, so the reindexed value is `cuspVal` at this $x$. The call to `cuspVal_eq_psi` now applies. The coordinate permutation conjugates the two endomorphisms, and the same recursion invariance transports $\psi_s$ back. The result is the primary evaluation of the character candidate already used in this chapter.

**Hypothesis checks.** [Expository] Over $\mathbb F_3$ fix $M=\operatorname{diag}(1,2)$, $k=0$, and the same sort of zero-preserving multiplicative lift. The only invariant subspaces are zero, the two axes and the full space. Each axis contributes $1$ and the full input is $2$, so $\psi_s(V,M)=0$. With $f=(X-1)(X-2)$ and $m=t=1$, the degree and kernel-dimension premise holds, $\chi_M=f^m$, and the proposed product gives $s(f)=2$. This disproves deletion of irreducibility. With the same matrix and $f=X-1$, $m=2$, $t=1$, all premises except $\chi_M=f^m$ hold, even the degree match $n=dm$. The proposed right side is $1$. Thus dropping the primary equality while retaining the other data also fails. These tests concern the stated formula with its specified $f$.

**Classical attribution and proof reading.** [Paper] Green's primary class $f^\lambda$ has $|\lambda|=m$ and $\ell(\lambda)=t$ by the companion strings of §1 and the ordinary eigenspace comparison above. On this class his $J_n(k)$ in §5, Example (ii), has value $\phi_{\ell(\lambda)-1}(q^d)\sum_{j=0}^{d-1}\theta^{kq^j}(y)$, where $\phi_r(Q)=\prod_{i=1}^r(1-Q^i)$. Taking the multiplicative character from the given lift identifies this with the unsigned primary value. The single-part case of §8, Theorem 14, Remark (1), gives the sign $(-1)^{n-1}$ and irreducibility for a regular exponent. The primary value on invertible matrices is classical. The archive proof supplies it directly from the finite recursion and also treats arbitrary additive inputs on monic polynomials and the endomorphism case $f=X$. [Green 1955, pp. 405–407, 430–431 and 443–444](https://doi.org/10.1090/S0002-9947-1955-0072878-2)

Local R3 covers all six local lemmas and the complete `CuspGL.psi_primary` body in `InvariantSubspaceMobiusInverseCharpolyPrimaryEq.lean:15–206`, with its forwarding theorem and direct consumers recorded alongside the pinned library calls. The affine inversion is read in [§13.4.9.3](#13493-möbius-inversion-of-affine-dimension-sums). The surjective AdjoinRoot construction is read in [§13.4.9.3.1](#134931-the-adjoinroot-quotient-and-its-coordinates). The two matrix calculations have exact finite certificates. Community declaration-level reachability and local proof reading are recorded separately from kernel replay and peer review. [Source ledger](../sources/SOURCES.md#primary-möbius-inversion-in-chapter-13)

### 13.4.9.3 Möbius inversion of affine dimension sums

**Motivation.** In [§13.4.9.2](#13492-from-invariant-subspaces-to-the-primary-character-value), the sum of weights over invariant subspaces with a given image defines a function on the subspaces of the primary quotient. Its cumulative sum below a quotient subspace is affine in that subspace's dimension. The intercept comes from the kernel of the quotient map. Inverting these sums explains why the product in the primary value stops at the dimension over the quotient field.

**Examples.** [Expository] On $U=\mathbb F_2^3$, prescribe $5+2\dim A$ as the cumulative value at every $A\le U$. Let $L_v=\langle v\rangle$ and $P_u=\{x:u\cdot x=0\}$ for nonzero binary vectors $v,u$. Each line has a unique nonzero vector, and each plane is the kernel of a unique nonzero linear functional. The seven binary labels therefore enumerate all lines and all planes. The plane rows list their nonzero vectors, which also label their lines.

| Subspace $A$ | Lines in $A$ | Weight $G(A)$ | Cumulative value |
|---|---|---|---|
| $0$ | none | $5$ | $5$ |
| $L_{001},L_{010},L_{011},L_{100},L_{101},L_{110},L_{111}$ | itself in each case | $7-5=2$ each | $5+2=7$ each |
| $P_{001}$ | $010,100,110$ | $9-(5+3\cdot2)=-2$ | $5+3\cdot2-2=9$ |
| $P_{010}$ | $001,100,101$ | $-2$ | $5+3\cdot2-2=9$ |
| $P_{011}$ | $011,100,111$ | $-2$ | $5+3\cdot2-2=9$ |
| $P_{100}$ | $001,010,011$ | $-2$ | $5+3\cdot2-2=9$ |
| $P_{101}$ | $010,101,111$ | $-2$ | $5+3\cdot2-2=9$ |
| $P_{110}$ | $001,110,111$ | $-2$ | $5+3\cdot2-2=9$ |
| $P_{111}$ | $011,101,110$ | $-2$ | $5+3\cdot2-2=9$ |
| $U$ | all seven | $11-(5+7\cdot2+7(-2))=6$ | $5+7\cdot2+7(-2)+6=11$ |

The two product factors give $G(U)=2(1-2)(1-4)=6$.

On $U=\mathbb F_3^2$, prescribe $-1+3\dim A$. Every nonzero vector is a nonzero multiple of exactly one of the four normalized generators in the table.

| Subspace $A$ | Weight $G(A)$ | Cumulative value |
|---|---|---|
| $0$ | $-1$ | $-1$ |
| $\langle(1,0)\rangle$ | $2-(-1)=3$ | $-1+3=2$ |
| $\langle(1,1)\rangle$ | $3$ | $-1+3=2$ |
| $\langle(1,2)\rangle$ | $3$ | $-1+3=2$ |
| $\langle(0,1)\rangle$ | $3$ | $-1+3=2$ |
| $U$ | $5-(-1+4\cdot3)=-6$ | $-1+4\cdot3-6=5$ |

The one product factor gives $G(U)=3(1-3)=-6$.

**Definition.** Fix a finite field $K$ with $Q=|K|$ and a finite-dimensional $K$-space $U$. For a complex weight $G$ on the subspaces of this same $U$, define $\mathcal ZG(A)=\sum_{B\le A}G(B)$. This is the zeta transform of the subspace poset. Write $\delta_0(B)=1$ for $B=0$ and $0$ otherwise. Every lower interval contains the zero subspace exactly once, so $\mathcal Z\delta_0(A)=1$ for every $A$. Subtracting $c_0\delta_0$ removes the intercept from the cumulative data.

**Lemma (affine dimension inversion).** [Lean, read] Suppose $\mathcal ZG(A)=c_0+c\dim_K A$ for every $A\le U$, with fixed $c_0,c\in\mathbb C$. Then $G(0)=c_0$ and for every $B\le U$ of positive dimension $r$,
$$
G(B)=c\prod_{1\le i<r}(1-Q^i).
$$
In particular, if $n=\dim_K U>0$, this gives the top value with $r=n$. The archive indexes the top product by $\operatorname{Ico}(1,n)$. In complex expressions $Q$ is the image of the integer $|K|$.

**Proof.** Inclusion identifies subspaces of $A$ with the subspaces $B\le A$ of $U$ and preserves dimension. Write $N(n,a)$ for the number of $a$-subspaces of an $n$-dimensional $K$-space, extended by zero for $a>n$. Counting ordered independent $a$-tuples by their spans gives
$$
N(n,a)\prod_{j=0}^{a-1}(Q^a-Q^j)=\prod_{j=0}^{a-1}(Q^n-Q^j)
\qquad (0\le a\le n).
$$
After choosing $j$ vectors, the next vector avoids their span of size $Q^j$. The multiplier on the left counts ordered bases of one $a$-space and is nonzero since $Q\ge2$. For $a=0$ both products equal $1$.

Choose a line $L$ and a complement in an $(n+1)$-space. An $(a+1)$-space containing $L$ is the preimage of an $a$-space in the quotient. One disjoint from $L$ projects isomorphically onto an $(a+1)$-space in the complement. The original subspace is the graph of a linear map from that image to $L$, with $Q^{a+1}$ choices per image. Thus
$$
N(n+1,a+1)=N(n,a)+Q^{a+1}N(n,a+1).
$$
The archive obtains the same recurrence by splitting off the $j=0$ factor in the ordered-tuple product for $N(n+1,a+1)$ and using $N(n,a+1)=N(n,a)(Q^{n-a}-1)/(Q^{a+1}-1)$ for $0\le a\le n$. The latter also gives the zero at $a=n$.

Set $P_a=\prod_{i=1}^{a}(1-Q^i)$ with $P_0=1$, $D_n(a)=N(n,a)P_a$, and $T_n(a)=N(n,a+1)P_a$. Multiplying the recurrence by $P_a$ and using $P_{a+1}=(1-Q^{a+1})P_a$ gives
$$
T_{n+1}(a)=T_n(a)+D_n(a)-D_n(a+1).
$$
Sum over $0\le a\le n$. For $S_n=\sum_{a=0}^{n-1}T_n(a)$, the facts $T_n(n)=0$, $D_n(0)=1$ and $D_n(n+1)=0$ give $S_{n+1}-S_n=1$. Also $S_0=0$, so $S_n=n$. Equivalently, the rank weight $w_Q$ defined by $w_Q(0)=0$ and $w_Q(r)=P_{r-1}$ for $r>0$ satisfies
$$
\sum_{B\le A}w_Q(\dim_K B)=\dim_K A
$$
on every lower interval. This is the layer sum in Lemma 13.26 in [§13.4.10](#13410-from-a-norm-one-virtual-character-to-a-positive-irreducible-character) transported to subspaces of the same $A$.

The weight $H(B)=c_0\delta_0(B)+c\,w_Q(\dim_K B)$ therefore has the prescribed cumulative sums. The sums uniquely determine the weights. Indeed $G(A)-H(A)$ is the difference of the cumulative values at $A$ minus $\sum_{B<A}(G(B)-H(B))$. Induction on dimension gives equality at each $A$, including $0$. The intercept thus contributes only at zero.

**What the hypotheses buy.** [Expository] In dimension one the product is empty and equals $1$, so the top is $c$. In dimension zero the sole subspace is both bottom and top, so the top is $c_0$. The same empty-product expression would give $c$ and fails for $c_0=5,c=2$. In the $\mathbb F_3^2$ example, raise $G(\langle(1,0)\rangle)$ from $3$ to $4$ and lower $G(U)$ from $-6$ to $-7$. The affine equality holds at zero, the three other lines and $U$, and fails only at the changed line. Even with the top cumulative value fixed, omitting one equality can change the inverse at the top.

**The original quotient and sign.** [Lean, read] Use §13.4.9.2 on the original endomorphism $T$ over a finite field $F$ with $q=|F|$. Keep $\chi_T=f^m$, $m>0$, $f$ monic irreducible of degree $d$, and $\dim_F\ker f(T)=dt$. The named surjection `exists_surjective_pi_adjoinRoot_ker_eq_range` supplies $\pi:V\to U=K^t$ with $K=F[X]/(f)$, $\pi T=[X]\pi$ and $\ker\pi=\operatorname{im} f(T)$. The preceding section supplies $t>0$, the actual fiber-weight function $G$, and the cumulative sums with $c=s(f)$ and $c_0=(\dim_F\ker\pi/d)s(f)$ for monic-product additive $s$. Here $Q=q^d$ and $\dim_K U=t$. The ordinary $F$-dimension of $U$ is $dt$, equal to the dimension of $\ker f(T)$ by the stated premise. Each root of $f$ has ordinary eigenspace dimension $t$ over the splitting field and algebraic multiplicity $m$. Each original invariant subspace contributes its own weight to its image fiber. The count of vector lifts under $\pi$ plays no role in the weighted sum.

The top fiber identity of §13.4.9.2 gives $\psi_s(V,T)=s(f)\prod_{1\le i<t}(1-q^{di})$. The product has real sign $(-1)^{t-1}$ and $s(f)$ can be complex. On the invertible primary root-sum specialization of §13.4.9.2, $s(f)=\sum_{f(z)=0}\omega(z)^k$ counts each distinct root once. The separate Green normalization in `cuspVal` and `cuspOn_eq_psi` is $(-1)^{n-1}$ for $n=\dim_F V=dm$. When $T=1$ and $s((X-1)^j)=j$ for all $j\ge0$, the cumulative input on a subspace is just its dimension. This explains the common weight $w_Q$ in §13.4.10. The archive proves the identity case directly by the recursion with just those polynomial values.

**Attribution and reading.** [Paper] Rota's incidence inversion (Propositions 1–2, pp. 344–345) applies to the finite lattice with zero. Example 2 (pp. 351–352) gives its interval Möbius function, crediting Philip Hall and citing Weisner and Delsarte. The affine formula is a specialization of this classical inversion. Green's one-part primary evaluation uses the product with the partition length as endpoint and the quotient field size as base. His single-part specialization also gives the sign of the positive-character normalization. [Rota 1964](https://doi.org/10.1007/BF00531932) · [Green 1955, §5 Example (ii) and §8 Theorem 14, Remark (1)](https://doi.org/10.1090/S0002-9947-1955-0072878-2)

Local R3 covers the affine body and forwarder, the shared weight and layer sum, and their direct production inputs. The original quotient construction is read in [§13.4.9.3.1](#134931-the-adjoinroot-quotient-and-its-coordinates). The identity proof is a parallel consumer of the layer sum. Source reading, declaration-level community evidence, kernel replay and peer review have separate entries in the ledger. [Source ledger](../sources/SOURCES.md#affine-subspace-möbius-inversion-in-chapter-13)

#### 13.4.9.3.1 The AdjoinRoot quotient and its coordinates

**Motivation.** The primary computation sends each $g$-invariant subspace of $V$ to its image in a vector space over $K=F[X]/(f)$. To push the weights forward, we need a surjection defined on all of $V$. Killing the image of $f(g)$ forces $f$ to act as zero and gives a canonical surjection before coordinates are chosen.

**Example 1 (one companion block).** Work over $F=\mathbb F_2$ with $f=X^2+X+1$. Its values at $0$ and $1$ are both $1$, so it is irreducible. Write $\alpha=[X]$ in $K$ and use the ordered basis $1,X$ of $V=F[X]/(f)$. Multiplication by $X$ sends the first basis vector to the second and the second to their sum. Thus
$$
g=\begin{pmatrix}0&1\\1&1\end{pmatrix},\qquad g^2=g+I,\qquad f(g)=0.
$$
The image is zero and the ordinary polynomial kernel is all of $V$. The coordinate map $\pi(a,b)=a+b\alpha$ is bijective and $\pi(g(a,b))=b+(a+b)\alpha=\alpha\pi(a,b)$. Thus $t=1$ and $\dim_F\ker f(g)=2$. The characteristic polynomial is $f$, as is seen by taking the determinant of $XI-g$. Its roots in $K$ are $\alpha,\alpha+1$, each with algebraic multiplicity $1$. By [§13.4.9.1](#13491-from-one-eigenspace-to-the-polynomial-kernel), each ordinary eigenspace over $K$ has dimension $2/2=1$.

**Example 2 (one companion block of exponent two).** Keep the same $F$ and $f$, and take $V=F[X]/(f^2)$ with ordered basis $1,X,X^2,X^3$. Since $f^2=X^4+X^2+1$, the four columns of multiplication by $X$ are $e_2,e_3,e_4,e_1+e_3$, with $e_i$ the coordinate unit vectors. The first basis vector is cyclic and has annihilator $(f^2)$, so the characteristic polynomial is $f^2$ by Cayley–Hamilton and degree. Multiplying the four basis vectors by $f$ gives $u,v,u+v,u$, where $u=(1,1,1,0)$ and $v=(0,1,1,1)$. The first two columns are independent, and
$$
f(g)(a,b,c,d)=(a+c+d)u+(b+c)v.
$$
The image has basis $u,v$. The equations $a+c+d=b+c=0$ describe the kernel, which in this block is also the span of $u,v$. Reduction modulo $f$ is given by
$$
\pi(a,b,c,d)=(a+c+d)+(b+c)\alpha,
$$
using $\alpha^2=1+\alpha$ and $\alpha^3=1$. The first two basis vectors map to $1,\alpha$, so $\pi$ is onto. Its kernel is the span of $u,v$ and $\pi(gw)=\alpha\pi(w)$ because polynomial reduction commutes with multiplication by $X$. Thus $t=1$ and $\dim_F\ker f(g)=2$ again. Each root has algebraic multiplicity $2$ and ordinary eigenspace dimension $1$ by §13.4.9.1. The restriction of $\pi$ to $\ker f(g)$ is zero in this example.

**Definition.** Let $F$ be any field, $V$ a finite-dimensional $F$-vector space, $g$ an $F$-linear endomorphism and $f\in F[X]$ irreducible. Set $d=\deg f$, $N=\operatorname{im} f(g)$, $Q=V/N$, and let $q_V:V\to Q$ be the quotient map. Write $K=F[X]/(f)$ and $\alpha=[X]$. Constant classes embed $F$ in $K$ since $d>0$. The ideal $(f)$ is maximal because $F[X]$ is a principal ideal domain and $f$ is irreducible, so $K$ is a field.

**Lemma (surjective AdjoinRoot coordinates).** [Lean, read] Under these hypotheses there are $t\in\mathbb N$ and a surjective $F$-linear map $\pi:V\to K^t$ such that
$$
\pi(gv)=\alpha\pi(v)\quad(v\in V),\qquad
\ker\pi=N,\qquad \dim_F\ker f(g)=dt.
$$

*Proof.* Evaluation at $g$ sends products to composition. Since $Xf=fX$, we have $g f(g)=f(g)g$, so $g(f(g)v)=f(g)(gv)\in N$. Therefore $g_Q(q_Vv)=q_V(gv)$ defines an $F$-linear endomorphism, since changing $v$ by an element of $N$ changes $gv$ by an element of $N$. Iterating this identity gives $g_Q^j q_V=q_Vg^j$ for all $j\ge0$. Linearity then gives $p(g_Q)q_V=q_Vp(g)$ for every polynomial $p$. With $p=f$ the right side is zero. Surjectivity of $q_V$ gives $f(g_Q)=0$.

More generally, let $H$ be a finite-dimensional $F$-space with endomorphism $h$ satisfying $f(h)=0$. Define $[p]\cdot w=p(h)w$. If $p-p'=af$, then $p(h)-p'(h)=a(h)f(h)=0$. Thus evaluation factors through a unital ring homomorphism $K\to\operatorname{End}_F(H)$. It preserves $1$, sums and products, so the action satisfies the module axioms. For $c\in F$ and $[p]\in K$,
$$
(c[p])\cdot w=[cp]\cdot w=c\bigl([p]\cdot w\bigr).
$$
Constants act by the given $F$-scalars, giving the scalar tower. A finite $F$-spanning set is a finite $K$-spanning set. Take a $K$-basis of size $t$ and let $e:H\to K^t$ be its coordinate isomorphism. The action of $\alpha$ is $h$, so $e(hw)=\alpha e(w)$, and scalar compatibility makes $e$ an $F$-linear isomorphism as well. Division by the monic associate of $f$ gives unique representatives of degree less than $d$. Hence $1,\alpha,\ldots,\alpha^{d-1}$ is an $F$-basis of $K$. Multiplying its elements by the $K$-basis vectors of $H$ gives an $F$-basis and $\dim_F H=dt$.

Apply this construction with $H=Q$ and $h=g_Q$, and set $\pi=e\circ q_V$. Both factors are onto, $e$ is injective, and $e(g_Qq_Vv)=\alpha e(q_Vv)$. These give surjectivity, the kernel $N$ and the intertwining identity. Quotient dimension gives $\dim_F Q+\dim_F N=\dim_F V$, whereas rank–nullity for $f(g)$ gives $\dim_F N+\dim_F\ker f(g)=\dim_F V$. Cancelling $\dim_F N$ gives $\dim_F\ker f(g)=\dim_F Q=dt$. $\square$

**Which object the surjection represents.** The ordinary kernel is $g$-stable by the same commutation relation. It too carries a canonical $K$-action by polynomial evaluation, since $f(g)$ vanishes on it. The quotient $Q$ has the universal property needed here. Every $F$-linear map from $V$ to a $K$-module that intertwines $g$ with multiplication by $\alpha$ kills $N$, and then factors uniquely through a $K$-linear map out of $Q$. This follows by evaluating each polynomial on both sides of the intertwining equality. The kernel sits in $V$ by inclusion, and the canonical composite $\ker f(g)\hookrightarrow V\to Q$ can be zero with both spaces nonzero, as Example 2 shows. Equality of dimensions supplies no identification of these maps. The quotient and its $K$-action are canonical, whereas $\pi$ in coordinates depends on the chosen basis.

**Scope and a deleted hypothesis.** The lemma allows $t=0$. This means $Q=0$, equivalently $f(g)$ is surjective and hence invertible on the finite-dimensional $V$. The target $K^0$ is the zero space and its unique map from $V$ has kernel $V$. For instance $g=0$ and $f=X^2+X+1$ over $\mathbb F_2$ give $f(g)=I$. The field $F$ is arbitrary and $f$ may be nonmonic or inseparable. The endomorphism $g$ may be singular or have several primary components. If irreducibility is dropped, take $f=X^2$, $V=\mathbb F_2[X]/(X^2)$ and let $g$ multiply by $X$. Then $f(g)=0$ and the same quotient-ring action exists. The nonzero class $[X]$ has square zero, which rules out a field and the corresponding vector-space interpretation.

**The same map in the primary formula.** With the finite-field, primary and weight hypotheses of [§13.4.9.2](#13492-from-invariant-subspaces-to-the-primary-character-value), the consumer takes this $\pi$. Its rank $t$ agrees with the input rank by cancellation of $d>0$. The consumer uses $\Phi(W)=\operatorname{span}_K\pi(W)$, with $\Phi(W)=\pi(W)$ for invariant $W$, since polynomial evaluation preserves $W$. It assigns $G(B)$ by summing the original weights of the subspaces in the fiber $\Phi(W)=B$, with zero weight for noninvariant $W$. In particular $\Phi(W)\subseteq A$ exactly when $W\subseteq\pi^{-1}(A)$ for a $K$-subspace $A$. The sums are indexed by subspaces of $V$. The positive rank and affine weight formula are supplied by the primary argument and the preceding subsection.

**Attribution and reading.** Green's §1 gives the finite invertible primary block model. The quotient of each block by the image of $f(g)$ is one copy of $K$, so the number of blocks is the quotient rank in that setting. The general construction uses the classical quotient-ring action and power basis over an arbitrary field. Local R3 covers both A2 AdjoinRoot proof bodies and the forwarding declaration. [Green 1955, pp. 405–407](https://doi.org/10.1090/S0002-9947-1955-0072878-2) · [Source ledger](../sources/SOURCES.md#adjoinroot-image-quotient-in-chapter-13)

### 13.4.9.4 Block test matrices, torus values, and the orbit criterion from power sums

**Motivation.** Suppose a parabolic block representation $\sigma$ of the block-triangular group $\mathrm{blockTri}_{\mathbb F_g}(b) \le \mathrm{GL}_r(\mathbb F_g)$ is known in two ways: on the torus side (`TameCharacterTorusValues.IsLabelledDatum`), its character on block matrices killed by an irreducible torus polynomial is prescribed by torus sums attached to monic irreducible polynomials $\varphi(c)$ of degree $d_c$; on the primary-formula side (`CuspidalCharacterFormula`), its character on all of $\mathrm{blockTri}_{\mathbb F_g}(b)$ is given as the product of `cuspVal` functions attached to unknown degree-$d_c$ root labels $x_0(c) \in \overline{\mathbb F}_g^\times$. How does equality of the group-level character force $x_0(c)$ to lie in the Frobenius orbit of the roots of $\varphi(c)$?

Three constraints shape the test matrices $M \in M_{d_c}(\mathbb F_g)$ needed to read the unknown label off $\chi_\sigma$:

1. *Primary characteristic polynomial $\chi_M = P^k$.* By definition (`CuspValueComparison.lean:25–32`), `cuspVal` vanishes unless $\chi_M$ is a power $P^k$ of a single irreducible polynomial $P \in \mathbb F_g[X]$. Non-primary matrices carry zero information about $x_0(c)$.
2. *Why single regular elliptic blocks ($k = 1$) are not enough alone, and why minimal annihilating power $P^1$ replaces a thickened cyclic block.* When $y \in \mu_{g^d - 1}(\overline{\mathbb F}_g)$ has full degree $e = \deg P = d$ ($k = 1$), a single cyclic block has $\chi_M = \operatorname{minpoly}_{\mathbb F_g}(M) = P$ and $1$-dimensional eigenspaces over $\overline{\mathbb F}_g$. However, recovering the Frobenius orbit of $\omega(x_0(c))$ via polynomial evaluation (`mem_orbit_of_sums`) requires equating the complex power sums $\sum_{i=0}^{d-1} \zeta^{m_0 g^i}$ for **every** exponent $m_0 \in \mathbb N$, including exponents whose preimage $y_0$ lies in a proper subfield $\mathbb F_{g^e} \subsetneq \mathbb F_{g^d}$ ($d = ek$, $k > 1$). On such a sub-torus parameter, one might consider a single cyclic companion block of $P^k$, which has minimal polynomial $P^k$ and minimal ($1$-dimensional) eigenspaces, so its `cuspVal` product $\prod_{1 \le i < 1}(1 - g^{ei})$ is empty. Yet a thickened cyclic block has nontrivial unipotent part when $k > 1$ and is **inadmissible** for `IsLabelledDatum.value`, which applies only when $\operatorname{minpoly}_{\mathbb F_g}(\mathrm{blkMat}_{b,c}(p)) = \operatorname{minpoly}_{\mathbb F_g}(y(c)) = P$ (`TameCharacterTorusValues.lean:44–45`)—minimal exponent $1$ of the annihilating polynomial, i.e., a semisimple torus element. Left multiplication by an element of $\mathrm{GF}(g^d)^\times$ (`exists_matrix`) realizes $\operatorname{minpoly}_{\mathbb F_g}(M) = P$ with $\chi_M = P^k$ ($M \sim C(P)^{\oplus k}$) and ordinary eigenspace dimension $k = d/e$ (`finrank_eig`), producing the nonzero Gaussian factor $(-1)^{d-k}\prod_{i=1}^{k-1}(g^{ei} - 1) \ne 0$ (`cuspVal_eq_torusValue`, `torus_coef_ne`).
3. *Inactive blocks and sub-orbit periodicity.* Setting $y(c) = 1$ ($m(c) = 0$) on every block $c \ne c_0$ gives label-independent nonzero factors that cancel out, while on the active block $c_0$ cancelling the Gaussian prefactor leaves an $e$-term sum, which `period_of` and `sum_period` multiply by $k = d/e$ back into the full $d$-term Frobenius power sum.

This subsection reads `FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:306–530` in full (`exists_matrix`, `charpoly_eq_pow`, `rootsBar_pow`, `finrank_eig`, `cuspVal_eq_torusValue`, `sum_shift`, `sum_period`, `period_of`, `mem_orbit_of_sums`) together with its block assembly in `CuspidalCharacterFormula.lean:380–504` and `GoodFamilyOfRealised.lean:78–92`. All formal statements and proof walkthroughs below are `[Lean, read]` at author-level local R3 unless marked otherwise.

**Example 13.4.9.4.1 (Sub-torus left-multiplication block vs. thickened companion block over $\mathbb F_2$: $g = 2, d = 4, e = 2, k = 2$).** `[Expository]` Let $g = 2$ and $d = 4$, so $N = 2^4 - 1 = 15$, and present $\mathbb F_{16} = \mathbb F_2[u]/(u^4 + u + 1)$ in the ordered $\mathbb F_2$-basis $B = (1, u, u^2, u^3)$. Since $u^3 \ne 1$ and $u^5 = u + u^2 \ne 1$, $u$ has multiplicative order $15$. At the sub-torus exponent $m_0 = 5$, the element $y_0 := u^5 = u + u^2$ satisfies $y_0^2 = u^2 + u^4 = 1 + u + u^2 = y_0 + 1$, so $y_0$ generates $\mathbb F_4^\times \subset \mathbb F_{16}^\times$ with irreducible minimal polynomial $P(X) = X^2 + X + 1$ ($e = \mathrm{dg}(y_0) = 2$, $k = d/e = 2$). Multiplying $1, u, u^2, u^3$ by $y_0 = u + u^2$ modulo $u^4 + u + 1$ gives $u + u^2$, $u^2 + u^3$, $1 + u + u^3$, and $1 + u^2$, so `exists_matrix` produces
$$
M = \mathrm{leftMulMatrix}_B(y_0) =
\begin{pmatrix}
0 & 0 & 1 & 1 \\
1 & 0 & 1 & 0 \\
1 & 1 & 0 & 1 \\
0 & 1 & 1 & 0
\end{pmatrix} \in \mathrm{GL}_4(\mathbb F_2).
$$
Because left multiplication is an injective $\mathbb F_2$-algebra homomorphism and $M \notin \{0, I_4\}$, we have $M^2 + M + I_4 = 0$, $\operatorname{minpoly}_{\mathbb F_2}(M) = P(X)$, and $\chi_M(X) = P(X)^2 = X^4 + X^2 + 1$. Over $\overline{\mathbb F}_2$, at both roots $z \in \{y_0, y_0^2\}$ of $P$, the matrix $M - z I_4$ has rank $2$ and ordinary eigenspace dimension $\dim_{\overline{\mathbb F}_2}\ker(M - z I_4) = k = 2$. Fix an injective lift $\omega : \overline{\mathbb F}_2 \to^{*_0} \mathbb C$ sending $\varphi(u) \mapsto \zeta_{15} := e^{2\pi i/15}$ ($\omega(y_0) = \zeta_{15}^5$) and take the regular label $x = \varphi(u)$ ($\deg \operatorname{minpoly}_{\mathbb F_2}(x) = 4$). Evaluating `cuspVal` directly on $R_M = \{y_0, y_0^2\}$ ($|R_M| = 2$, $g_M(z) = 2$, inner product $\prod_{i=1}^{1}(1 - 2^{2i}) = 1 - 4 = -3$) gives
$$
\mathrm{cuspVal}(\omega, x, M)
= (-1)^{4-1}\bigl(\zeta_{15}^5(-3) + \zeta_{15}^{10}(-3)\bigr)
= 3(\zeta_{15}^5 + \zeta_{15}^{10}) = -3,
$$
matching $\mathrm{torusValue}(2, 4, 2, \zeta_{15}, 5) = (-1)^{4 - 4/2}(2^2 - 1)(\zeta_{15}^5 + \zeta_{15}^{10}) = 3(-1) = -3$ with nonzero Gaussian prefactor $+3$. By contrast, the thickened single companion block $M_{\mathrm{thick}} = \begin{pmatrix} C(P) & I_2 \\ 0 & C(P) \end{pmatrix}$ of [§13.4.9.1](#13491-from-one-eigenspace-to-the-polynomial-kernel) shares $\chi_{M_{\mathrm{thick}}} = P^2$ but has $\operatorname{minpoly}_{\mathbb F_2}(M_{\mathrm{thick}}) = P^2 \ne P$ and $1$-dimensional eigenspaces ($g_{M_{\mathrm{thick}}}(z) = 1$), so $\mathrm{cuspVal}(\omega, x, M_{\mathrm{thick}}) = (-1)^3(\zeta_{15}^5 + \zeta_{15}^{10}) = +1 \ne -3$, and `IsLabelledDatum.value` does not apply to $M_{\mathrm{thick}}$.

Observe also how `period_of` and `sum_period` act at $x = \varphi(u)$: $\zeta_{15} = \omega(x)$ itself has full Frobenius orbit $\{\zeta_{15}, \zeta_{15}^2, \zeta_{15}^4, \zeta_{15}^8\}$ of size $4$ ($\zeta_{15}^{2^2} = \zeta_{15}^4 \ne \zeta_{15}$), yet $5 \cdot 2^2 = 20 \equiv 5 \pmod{15}$ forces $\zeta_{15}^{5 \cdot 2^2} = \zeta_{15}^5$, so $\sum_{i=0}^3 \zeta_{15}^{5 \cdot 2^i} = 2(\zeta_{15}^5 + \zeta_{15}^{10}) = -2$. If $r = 6$ has a second block of size $d_1 = 2$ held at $y(1) = 1$ ($m(1) = 0$, $M_1 = I_2$), that inactive block contributes $\mathrm{torusValue}(2, 2, 1, \zeta', 0) = (-1)^{2-2}(2^1 - 1)(\zeta')^0 = 1 \ne 0$ regardless of $\zeta'$, isolating the active block cleanly. Across $\mu_{15}(\mathbb C)$, the sub-torus test $m_0 = 5$ separates $\zeta_{15}$ ($P_5 = -2$) from the order-$5$ degree-$4$ orbit $\zeta_{15}^3$ ($P_5 = +4$), while the regular test $m_0 = 1$ ($e = 4, k = 1$, empty Gaussian product, signed prefactor $(-1)^{4-1} = -1$) separates $\zeta_{15}$ from its conjugate regular orbit $\zeta_{15}^7$ via the two Gaussian periods $(1 \pm i\sqrt{15})/2$.

**Example 13.4.9.4.2 (Two regular Frobenius orbits with identical $m = 1$ trace, separated by a sub-torus power sum and the punctured-orbit polynomial).** `[Expository]` Over $\mathbb F_5$ ($g = 5, d = 2, N = 5^2 - 1 = 24$), the $8$-th cyclotomic polynomial factors into two degree-$2$ irreducibles $\Phi_8(X) = X^4 + 1 = (X^2 - 2)(X^2 - 3)$ because $2$ and $3$ are nonsquares in $\mathbb F_5$. Under $\omega$, their roots lift to the two regular Frobenius orbits $O_z = \{z, z^5\} = \{\zeta_8, -\zeta_8\}$ ($z = \zeta_8 = e^{2\pi i/8} = \zeta_{24}^3$) and $O_w = \{w, w^5\} = \{\zeta_8^3, -\zeta_8^3\}$ ($w = \zeta_8^3 = \zeta_{24}^9$). Write $P_m(u) = u^m + u^{5m}$. At $m = 0$ both orbits give $2$, and at $m = 1$ (indeed at every odd $m$) **both Frobenius traces vanish identically**:
$$
P_1(z) = \zeta_8 + (-\zeta_8) = 0 = \zeta_8^3 + (-\zeta_8^3) = P_1(w).
$$
Thus testing $m = 1$ alone cannot distinguish $O_z$ from $O_w$. At $m = 2$ ($e = 2, k = 1$ via $\zeta_{24}^2$) or at the degree-$1$ sub-torus exponent $m = 6$ ($y_0 = 2 \in \mathbb F_5^\times$, $e = 1, k = 2$, scalar test matrix $M = 2 I_2$ with prefactor $(-1)^{2-2}(5^1 - 1) = 4 \ne 0$ and `sum_period` multiplier $k = 2$), the two sums separate:
$$
P_2(z) = 2i \ne -2i = P_2(w), \qquad P_6(z) = -2i \ne +2i = P_6(w).
$$
In `mem_orbit_of_sums`, the punctured union of orbits is $S = (O_z \cup O_w) \setminus \{w\} = \{\zeta_8, -\zeta_8, -\zeta_8^3\}$, with annihilating polynomial
$$
Q(X) = (X - \zeta_8)(X + \zeta_8)(X + \zeta_8^3) = X^3 + \zeta_8^3 X^2 - i X - i\zeta_8^3 \in \mathbb C[X].
$$
Summing $Q$ over $O_z$ gives $Q(\zeta_8) + Q(-\zeta_8) = 0 + 0 = 0$: in the monomial decomposition, the odd terms $X^3, -iX$ sum to $0$, the quadratic term $\zeta_8^3 P_2(z) = \zeta_8^3(2i) = -2\zeta_8$ cancels the constant sum $-2i\zeta_8^3 = +2\zeta_8$. Summing $Q$ over $O_w$ kills $w^5 = -\zeta_8^3 \in S$ and leaves $|I_w| \cdot Q(w) = 1 \cdot (w^2 - z^2)(2w) = (-2i)(2\zeta_8^3) = 4\zeta_8 \ne 0$ because $\zeta_8^3 P_2(w) = +2\zeta_8$ reinforces rather than cancels $+2\zeta_8$. Every matrix identity, eigenspace rank, `cuspVal` evaluation, and cyclotomic sum in Examples 13.4.9.4.1–13.4.9.4.2 is checked in exact rational and cyclotomic arithmetic by `verify_readonly.py`.

**Definition 13.4.9.4.3 (Primary `cuspVal`, `torusValue`, labelled torus data, and `CuspidalCharacterFormula`).** `[Lean, read]` Let $g$ be prime (`[Fact g.Prime]`), write $\mathbb F_g = \mathrm{ZMod}\,g$ and $\overline{\mathbb F}_g = \mathrm{Fbar}\,g$, and for $y \in \overline{\mathbb F}_g$ recall $\mathrm{dg}(y) := \deg \operatorname{minpoly}_{\mathbb F_g}(y) > 0$ (`FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:63–68`) and $\mathrm{rootC}(n) := e^{2\pi i/n} \in \mathbb C$ (`CuspValueComparison.lean:18`).

1. *Primary cuspidal value and torus value.* Given $\omega : \overline{\mathbb F}_g \to^{*_0} \mathbb C$, $x \in \overline{\mathbb F}_g$, a finite index type $\iota$ with decidable equality of size $d = |\iota|$, and $M \in M_{\iota \times \iota}(\mathbb F_g)$, `cuspVal ω x M` (`CuspValueComparison.lean:25–32`) equals
   $$
   (-1)^{d-1} \sum_{z \in R_M} \mathrm{labelChar}(\omega, d, x, z) \prod_{i=1}^{g_M(z) - 1} \bigl(1 - g^{|R_M|\,i}\bigr)
   $$
   if $\chi_M = p^k$ for some irreducible $p \in \mathbb F_g[X]$ and $k \in \mathbb N$—where $R_M := (\mathrm{rootsBar}\,\chi_M).\mathrm{toFinset}$ and $g_M(z) := \dim_{\overline{\mathbb F}_g}\ker(\mathrm{toLin}'(M_{\overline{\mathbb F}_g}) - z I)$—and equals $0$ otherwise. For $q, d, e, n \in \mathbb N$ and $\zeta \in \mathbb C$, `torusValue q d e ζ n` (`TameCharacterTorusValues.lean:17–19`) is
   $$
   \mathrm{torusValue}(q, d, e, \zeta, n) := (-1)^{d - \lfloor d/e \rfloor} \Bigl(\prod_{i=1}^{\lfloor d/e \rfloor - 1} (q^{e i} - 1)\Bigr) \sum_{i=0}^{e-1} \zeta^{n q^i}.
   $$
2. *Torus-value vs. primary-value type characters.* For $b : \mathrm{Fin}\,r \to \mathbb N$ and $c \in \mathbb N$, let $d_c := \mathrm{blkSize}(b, c) = |\{a \in \mathrm{Fin}\,r : b(a) = c\}|$ (`TameCharacterTorusValues.lean:33`, `CuspidalCharacterFormula.lean:267–268`).
   - Given $\iota : (\overline{\mathbb F}_g)^\times \to^* \mathbb C^\times$, `IsLabelledDatum ι b fac σ` (`TameCharacterTorusValues.lean:35–49`) holds when `IsCuspDatum b σ` holds, each $\mathrm{fac}(c)$ ($c \in \mathrm{im}(b)$) is monic, irreducible, distinct from $X$, of degree $d_c$, and (`value`, `:42–49`) for every $x, y : \mathbb N \to (\overline{\mathbb F}_g)^\times$, $m : \mathbb N \to \mathbb N$, and $p \in \mathrm{blockTri}_{\mathbb F_g}(b)$ such that $\mathrm{fac}(c)(x(c)) = 0$, $\operatorname{minpoly}_{\mathbb F_g}(\mathrm{blkMat}_{b,c}(p)) = \operatorname{minpoly}_{\mathbb F_g}(y(c))$, and $\iota(y(c)) = \mathrm{rootOfOne}(g, d_c, m(c))$ for all $c \in \mathrm{im}(b)$, one has
     $$
     \chi_\sigma(p) = \prod_{c \in \mathrm{im}(b)} \mathrm{torusValue}\bigl(g, d_c, \mathrm{dg}(y(c)), \iota(x(c)), m(c)\bigr).
     $$
     `TameCharacterTorusValues.IsTypeChar ι s ch` (`:51–55`) asserts existence of $(b, \mathrm{fac}, n, \sigma)$ with `IsLabelledDatum ι b fac σ`, $s = \prod_{c \in \mathrm{im}(b)} \mathrm{fac}(c)$, and $\mathrm{ch} = \chi_{\mathrm{parInd}_b(\sigma)}$.
   - Given $\omega : \overline{\mathbb F}_g \to^{*_0} \mathbb C$, `CuspValueComparison.IsTypeChar ω f ch` (`CuspValueComparison.lean:34–42`) asserts existence of $(b, \varphi, x, n, \rho)$ such that each $\varphi(c)$ ($c \in \mathrm{im}(b)$) is monic irreducible of degree $d_c$ with $x(c) \in \mathrm{rootsBar}(\varphi(c))$, $f = \prod_{c \in \mathrm{im}(b)} \varphi(c)$, `IsCuspDatum b ρ` holds, $\chi_\rho(p) = \prod_{c \in \mathrm{im}(b)} \mathrm{cuspVal}(\omega, x(c), \mathrm{blkMat}_{b,c}(p))$ for **all** $p \in \mathrm{blockTri}_{\mathbb F_g}(b)$, and $\mathrm{ch} = \chi_{\mathrm{parInd}_b(\rho)}$.
3. *The conditional block-character hypothesis.* `GlobalTheory.GoodCharsCompare.CuspidalCharacterFormula` (`CuspidalCharacterFormula.lean:420–425`) is the `Prop` asserting that for every prime $g$, every injective $\omega : \overline{\mathbb F}_g \to^{*_0} \mathbb C$, every $r, n \in \mathbb N$, $b : \mathrm{Fin}\,r \to \mathbb N$, and every $\sigma : \mathrm{blockTri}_{\mathbb F_g}(b) \to \mathrm{GL}_n(\mathbb C)$ satisfying `IsCuspDatum b σ`, there exist $x_0 : \mathbb N \to \overline{\mathbb F}_g$ such that $x_0(c) \ne 0$ and $\mathrm{dg}(x_0(c)) = d_c$ for all $c \in \mathrm{im}(b)$, and $\chi_\sigma(p) = \prod_{c \in \mathrm{im}(b)} \mathrm{cuspVal}(\omega, x_0(c), \mathrm{blkMat}_{b,c}(p))$ for all $p \in \mathrm{blockTri}_{\mathbb F_g}(b)$.

**Lemma 13.4.9.4.4 (Left-multiplication test matrices, primary characteristic polynomial, and semisimple eigenspaces).** `[Lean, read]` Let $g$ be prime and let $\iota$ be a finite index type with decidable equality and cardinality $d = |\iota|$.

1. *Matrix and block-triangular realization (`exists_matrix`, `FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:306–315`; `exists_block`, `CuspidalCharacterFormula.lean:380–412`).* If $d > 0$ and $y \in \overline{\mathbb F}_g$ satisfies $y^{g^d - 1} = 1$, there exists $M \in M_{\iota \times \iota}(\mathbb F_g)$ with $\operatorname{minpoly}_{\mathbb F_g}(M) = \operatorname{minpoly}_{\mathbb F_g}(y)$. Consequently, for any $b : \mathrm{Fin}\,r \to \mathbb N$ and $y : \mathbb N \to \overline{\mathbb F}_g$ satisfying $y(c)^{g^{d_c} - 1} = 1$ for all $c \in \mathrm{im}(b)$, there exists $p \in \mathrm{blockTri}_{\mathbb F_g}(b)$ such that $\operatorname{minpoly}_{\mathbb F_g}(\mathrm{blkMat}_{b,c}(p)) = \operatorname{minpoly}_{\mathbb F_g}(y(c))$ for all $c \in \mathrm{im}(b)$.
2. *Primary characteristic polynomial and root multiset (`charpoly_eq_pow`, `:317–360`; `rootsBar_pow`, `:364–366`).* For any $M \in M_{\iota \times \iota}(\mathbb F_g)$ and $y \in \overline{\mathbb F}_g$ with $\operatorname{minpoly}_{\mathbb F_g}(M) = \operatorname{minpoly}_{\mathbb F_g}(y)$, there exists $k \in \mathbb N$ such that $\chi_M = \operatorname{minpoly}_{\mathbb F_g}(y)^k$; moreover, $\mathrm{rootsBar}(f^k) = k \cdot \mathrm{rootsBar}(f)$ as multisets for every $f \in \mathbb F_g[X]$ and $k \in \mathbb N$.
3. *Semisimple eigenspace dimension (`finrank_eig`, `:368–392`).* If $\operatorname{minpoly}_{\mathbb F_g}(M) = \operatorname{minpoly}_{\mathbb F_g}(y)$ and $\chi_M = \operatorname{minpoly}_{\mathbb F_g}(y)^k$, then for every root $z \in \mathrm{rootsBar}(\operatorname{minpoly}_{\mathbb F_g}(y))$, the endomorphism $T := \mathrm{toLin}'(M_{\overline{\mathbb F}_g})$ satisfies $\dim_{\overline{\mathbb F}_g}\ker(T - z I) = k$.

*Proof.* (1) Since $d > 0$, $g^d - 1 > 0$ (`g_pow_sub_pos`, `:186–187`). By `exists_prim` (`:208–215`), choosing an $\mathbb F_g$-algebra embedding $\varphi : \mathrm{GF}(g^d) \hookrightarrow \overline{\mathbb F}_g$ (`IsAlgClosed.lift`) and a cyclic generator $u$ of $\mathrm{GF}(g^d)^\times$ produces a primitive $(g^d - 1)$-th root of unity $\varphi(u) \in \overline{\mathbb F}_g$ (`:310`). Because $y^{g^d - 1} = 1$, primitivity gives $m \in \mathbb N$ with $\varphi(u)^m = y$ (`:311`). Since $\dim_{\mathbb F_g}\mathrm{GF}(g^d) = d = |\iota|$ (`GaloisField.finrank`), reindexing the standard basis along $\iota \simeq \mathrm{Fin}\,d$ yields an $\mathbb F_g$-basis $B$ of $\mathrm{GF}(g^d)$ indexed by $\iota$ (`:312–313`). Set $M := \mathrm{Algebra.leftMulMatrix}_B(u^m) \in M_{\iota \times \iota}(\mathbb F_g)$ (`:314`). Both $\mathrm{leftMulMatrix}_B : \mathrm{GF}(g^d) \to M_{\iota \times \iota}(\mathbb F_g)$ (`Algebra.leftMulMatrix_injective`) and $\varphi : \mathrm{GF}(g^d) \to \overline{\mathbb F}_g$ are injective $\mathbb F_g$-algebra homomorphisms, and injective algebra maps preserve minimal polynomials (`minpoly.algHom_eq`, `:315`), giving $\operatorname{minpoly}_{\mathbb F_g}(M) = \operatorname{minpoly}_{\mathbb F_g}(u^m) = \operatorname{minpoly}_{\mathbb F_g}(\varphi(u^m)) = \operatorname{minpoly}_{\mathbb F_g}(y)$.

For `exists_block` (`CuspidalCharacterFormula.lean:380–412`), every $c \in \mathrm{im}(b)$ has $d_c > 0$ (`card_blk_pos`, `:270–273`), so `exists_matrix` chooses $M_c \in M_{\iota_c \times \iota_c}(\mathbb F_g)$ on $\iota_c := \{a \in \mathrm{Fin}\,r : b(a) = c\}$ with $\operatorname{minpoly}_{\mathbb F_g}(M_c) = \operatorname{minpoly}_{\mathbb F_g}(y(c))$ (setting $M_c = 0$ outside $\mathrm{im}(b)$, `:384–391`). Define the block-diagonal matrix $A \in M_{r \times r}(\mathbb F_g)$ by $A_{i,j} := (M_{b(i)})_{i,j}$ when $b(j) = b(i)$ and $0$ otherwise (`:392`). Then $A$ is block-triangular (`b i < b j` implies $b(j) \ne b(i)$, `:393`) with $c$-th square block $M_c$ (`:394–397`). Its determinant is $\prod_{c \in \mathrm{im}(b)} \det M_c$ (`:399`). By part (2), $\chi_{M_c} = \operatorname{minpoly}_{\mathbb F_g}(y(c))^{k_c}$ (`:401`); since $y(c)^{g^{d_c} - 1} = 1$ with $g^{d_c} - 1 > 0$, we have $y(c) \ne 0$ (`:402–406`), so $\operatorname{minpoly}_{\mathbb F_g}(y(c))$ has nonzero constant term (`minpoly.coeff_zero_ne_zero`, `:408`) and $\det M_c = (-1)^{d_c} \chi_{M_c}(0) = (-1)^{d_c}(\operatorname{minpoly}_{\mathbb F_g}(y(c))(0))^{k_c} \ne 0$ (`:407–408`). Wrapping $A$ as an invertible matrix in $\mathrm{blockTri}_{\mathbb F_g}(b)$ completes (1) (`:409–411`).

(2) Write $P := \operatorname{minpoly}_{\mathbb F_g}(y)$. Evaluating $P(M) = 0$ (`:321–322`) through entrywise scalar extension $\mathbb F_g \to \overline{\mathbb F}_g$ (`:323–326`) and the algebra equivalence $\mathrm{toLinAlgEquiv}' : M_{\iota \times \iota}(\overline{\mathbb F}_g) \simeq \operatorname{End}_{\overline{\mathbb F}_g}(\overline{\mathbb F}_g^\iota)$ (`:327–330`) yields $P_{\overline{\mathbb F}_g}(T) = 0$ (`hm`, `:319–330`). Next (`key`, `:331–342`), let $q \in \mathbb F_g[X]$ be any monic irreducible divisor of $\chi_M$. Since $\overline{\mathbb F}_g$ is algebraically closed, $q = \operatorname{minpoly}_{\mathbb F_g}(z)$ for some $z \in \overline{\mathbb F}_g$ (`exists_minpoly`, `:58–61, 333`). From $q \mid \chi_M$ and $q(z) = 0$ we get $\chi_M(z) = 0$ (`:334`), so $z$ is a root of $\chi_T = (\chi_M)_{\overline{\mathbb F}_g}$ and therefore an eigenvalue of $T$ (`hasEigenvalue_iff_isRoot_charpoly`, `:335–338`), hence a root of $\operatorname{minpoly}_{\overline{\mathbb F}_g}(T)$ (`hasEigenvalue_iff_isRoot`, `:339`). Because $P_{\overline{\mathbb F}_g}(T) = 0$, $\operatorname{minpoly}_{\overline{\mathbb F}_g}(T)$ divides $P_{\overline{\mathbb F}_g}$, forcing $P(z) = 0$ (`:340–341`); since $P$ is monic and irreducible over $\mathbb F_g$, $q = \operatorname{minpoly}_{\mathbb F_g}(z) = P$ (`:342`). Now strong induction on $n = \deg f$ shows that every monic divisor $f \mid \chi_M$ is a power of $P$ (`gen`, `:343–359`): if $f = 1$, take $k = 0$ (`:349–350`); if $f \ne 1$, $f$ is not a unit (`:351`), so `exists_monic_irreducible_factor` writes $f = Q \cdot t$ with $Q$ monic irreducible and $t$ monic of degree $< n$ (`:352–357`), whereupon the induction hypothesis gives $t = P^k$ and `key` gives $Q = P$, hence $f = P^{k+1}$ (`:358–359`). Applying this to the monic polynomial $\chi_M$ itself yields $\chi_M = P^k$ (`:360`). Finally, `rootsBar_pow` (`:364–366`) is `Polynomial.map_pow` followed by `Polynomial.roots_pow`.

(3) Transporting $P(M) = 0$ as in part (2) gives $P_{\overline{\mathbb F}_g}(T) = 0$ (`:374–385`). Because $\mathbb F_g$ is a perfect field, the irreducible polynomial $P$ is separable (`PerfectField.separable_of_irreducible`), so $P_{\overline{\mathbb F}_g}$ is separable and hence squarefree (`:387`). By `Module.End.isSemisimple_of_squarefree_aeval_eq_zero` (`:386`), $T$ is semisimple, so its ordinary eigenspace at $z$ coincides with its maximal generalized eigenspace (`maxGenEigenspace_eq_eigenspace`, `:388`), whose dimension equals the root multiplicity of $z$ in $\chi_T = (\chi_M)_{\overline{\mathbb F}_g}$ (`LinearMap.finrank_maxGenEigenspace_eq`, `count_roots`, `:388–390`). Rewriting $\mathrm{rootsBar}(\chi_M) = k \cdot \mathrm{rootsBar}(P)$ via part (2) and using that $\mathrm{rootsBar}(P)$ is duplicate-free (`nodup_minpoly`, `:27–30`), any $z \in \mathrm{rootsBar}(P)$ has multiplicity $1$ in $\mathrm{rootsBar}(P)$ and therefore multiplicity $k \cdot 1 = k$ in $\mathrm{rootsBar}(\chi_M)$ (`:391`). $\square$

**Theorem 13.4.9.4.5 (Reduction of primary cuspidal values to torus values; `cuspVal_eq_torusValue`, `FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:393–440`; `torus_coef_ne`, `CuspidalCharacterFormula.lean:413–418`).** `[Lean, read]` Let $g$ be prime, $\omega : \overline{\mathbb F}_g \to^{*_0} \mathbb C$, $\iota$ a finite index type with decidable equality and $d := |\iota| > 0$, $M \in M_{\iota \times \iota}(\mathbb F_g)$, and $x, y \in \overline{\mathbb F}_g$ with $x^{g^d - 1} = 1$, $\operatorname{minpoly}_{\mathbb F_g}(M) = \operatorname{minpoly}_{\mathbb F_g}(y)$, and $\omega(y) = \mathrm{rootC}(g^d - 1)^m$ for some $m \in \mathbb N$. Put $e := \mathrm{dg}(y) > 0$. Then
$$
\mathrm{cuspVal}(\omega, x, M) = \mathrm{torusValue}(g, d, e, \omega(x), m),
$$
and for every $d \in \mathbb N$ and $e > 0$ the scalar prefactor $(-1)^{d - \lfloor d/e \rfloor}\prod_{i=1}^{\lfloor d/e \rfloor - 1}(g^{e i} - 1)$ in $\mathrm{torusValue}$ is nonzero in $\mathbb C$.

*Proof.* Set $P := \operatorname{minpoly}_{\mathbb F_g}(y)$. Lemma 13.4.9.4.4(2) supplies $k \in \mathbb N$ with $\chi_M = P^k$ (`:398`). Taking degrees gives $d = \deg \chi_M = k \deg P = e k$ (`:399–400`); since $d > 0$ and $e > 0$, we have $k > 0$ and $\lfloor d/e \rfloor = k$ (`:401–402`). Because $k \ne 0$, the underlying finite set of roots of $\chi_M$ equals $R_M = (k \cdot \mathrm{rootsBar}(P)).\mathrm{toFinset} = (\mathrm{rootsBar}\,P).\mathrm{toFinset}$, of cardinality $e$ by duplicate-freeness of $\mathrm{rootsBar}(P)$ (`:403–406`). Since $P$ is irreducible and $\chi_M = P^k$, `cuspVal` enters its primary branch (`:407`).

For each $z \in (\mathrm{rootsBar}\,P).\mathrm{toFinset}$, Lemma 13.4.9.4.4(3) identifies $g_M(z) = k$, so the inner product is the $z$-independent factor $\prod_{i=1}^{k-1}(1 - g^{e i})$ (`e1`, `:408–414`, `:430–431`). By `roots_minpoly` (`:152–167`) and `frobenius_orbit_degreeOverPrimeFieldFbar` (`:72–138`), $(\mathrm{rootsBar}\,P).\mathrm{toFinset}$ is the injective image of $\{0, \dots, e-1\}$ under $i \mapsto y^{g^i}$. Since $\omega(y^{g^i}) = \omega(y)^{g^i} = \mathrm{rootC}(g^d - 1)^{m g^i}$ and $x^{g^d - 1} = 1$, `labelChar_eq` (`:249–269`) evaluates $\mathrm{labelChar}(\omega, d, x, y^{g^i}) = \omega(x)^{m g^i}$, giving
$$
\sum_{z \in (\mathrm{rootsBar}\,P).\mathrm{toFinset}} \mathrm{labelChar}(\omega, d, x, z) = \sum_{i=0}^{e-1} \omega(x)^{m g^i}
$$
(`e2`, `:415–421`). Factoring $-1$ from each of the $k - 1$ terms in $\prod_{i=1}^{k-1}(1 - g^{e i})$ gives $(-1)^{k-1}\prod_{i=1}^{k-1}(g^{e i} - 1)$ (`e3`, `:422–425`). Because $1 \le k \le e k = d$, natural-number subtraction satisfies $(d - 1) + (k - 1) = (d - k) + 2(k - 1)$, whence $(-1)^{d-1}(-1)^{k-1} = (-1)^{d-k}$ (`e4`, `:426–429`). Combining `e1`–`e4` yields $\mathrm{torusValue}(g, d, e, \omega(x), m)$ (`:430–439`). Finally, in `torus_coef_ne` (`CuspidalCharacterFormula.lean:413–418`), $(-1)^{d - \lfloor d/e \rfloor} \ne 0$, and for every $1 \le i < \lfloor d/e \rfloor$ we have $e i > 0$ and $g \ge 2$, so $g^{e i} > 1$ in $\mathbb N$ and $(g : \mathbb C)^{e i} - 1 \ne 0$. $\square$

**Lemma 13.4.9.4.6 (Cyclic shift invariance and sub-torus period extension; `sum_shift`, `sum_period`, `period_of`, `FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:443–487`; `exists_dg_mul`, `CuspidalCharacterFormula.lean:24–36`).** `[Lean, read]` Let $g$ be prime.

1. *Shift and period-multiple identities (`sum_shift`, `:443–470`; `sum_period`, `:472–482`).* If $z \in \mathbb C$ and $m, e \in \mathbb N$ satisfy $z^{m g^e} = z^m$, then for all $j, k \in \mathbb N$,
   $$
   \sum_{i=0}^{e-1} (z^{g^j})^{m g^i} = \sum_{i=0}^{e-1} z^{m g^i}
   \qquad\text{and}\qquad
   \sum_{i=0}^{e k - 1} z^{m g^i} = k \sum_{i=0}^{e-1} z^{m g^i}.
   $$
2. *Sub-torus exponent periodicity (`period_of`, `:484–487`) and degree divisibility (`exists_dg_mul`, `CuspidalCharacterFormula.lean:24–36`).* If $d > 0$, $x, y \in \overline{\mathbb F}_g$ satisfy $x^{g^d - 1} = 1$, and $\omega : \overline{\mathbb F}_g \to^{*_0} \mathbb C$ satisfies $\omega(y) = \mathrm{rootC}(g^d - 1)^m$, then $\omega(x)^{m g^{\mathrm{dg}(y)}} = \omega(x)^m$. Moreover, if $y^{g^d - 1} = 1$, then $d = \mathrm{dg}(y) \cdot k$ for $k = d / \mathrm{dg}(y)$.

*Proof.* (1) Raising $z^{m g^e} = z^m$ to the $g^i$-th power gives $z^{m g^{i+e}} = z^{m g^i}$ for all $i \in \mathbb N$ (`hper`, `:445–446`). Induct on $j$ to prove $\sum_{i=0}^{e-1} z^{m g^{i+j}} = \sum_{i=0}^{e-1} z^{m g^i}$ (`shift`, `:447–465`): the case $j = 0$ is immediate (`:451`), and for $j \to j + 1$ expanding $\sum_{i=0}^e z^{m g^{i+j}}$ by peeling off $i = 0$ (`sum_range_succ'`, `:453–455`) and by peeling off $i = e$ (`sum_range_succ`, `:456–458`) gives
$$
\Bigl(\sum_{i=0}^{e-1} z^{m g^{i+1+j}}\Bigr) + z^{m g^j}
= \Bigl(\sum_{i=0}^{e-1} z^{m g^{i+j}}\Bigr) + z^{m g^{e+j}}.
$$
Since $z^{m g^{e+j}} = z^{m g^j}$ by `hper`, cancelling the common rightmost term equates the two $e$-term sums (`:459–465`), and $(z^{g^j})^{m g^i} = z^{m g^{i+j}}$ completes `sum_shift` (`:466–470`). Inducting on $k$ (`:474–482`), $k = 0$ gives $0 = 0$, and splitting $\{0, \dots, e(k+1)-1\} = \{0, \dots, ek-1\} \sqcup \{ek, \dots, ek+e-1\}$ (`Finset.sum_range_add`, `:477`) rewrites the tail block as $\sum_{i=0}^{e-1}(z^{g^{ek}})^{m g^i} = \sum_{i=0}^{e-1} z^{m g^i}$ by `sum_shift` at $j = ek$, yielding $(k+1)\sum_{i=0}^{e-1} z^{m g^i}$.

(2) Since $x^{g^d - 1} = 1$, we have $\omega(x)^{g^d - 1} = 1$. By `pow_eq_of_rootC` (`:241–245`), any congruence of exponents on the primitive complex root $\mathrm{rootC}(g^d - 1)$ transfers to $\omega(x)$ (`:486`), and
$$
\mathrm{rootC}(g^d - 1)^{m g^{\mathrm{dg}(y)}}
= \bigl(\mathrm{rootC}(g^d - 1)^m\bigr)^{g^{\mathrm{dg}(y)}}
= \omega(y)^{g^{\mathrm{dg}(y)}}
= \omega\bigl(y^{g^{\mathrm{dg}(y)}}\bigr)
= \omega(y) = \mathrm{rootC}(g^d - 1)^m
$$
by `frobenius_orbit_degreeOverPrimeFieldFbar` part (1) (`:73, 487`). Finally, if $y^{g^d - 1} = 1$, then $y^{g^d} = y$ (`pow_g_of`, `:191–193`); writing $d = \mathrm{dg}(y) q + r_0$ with $0 \le r_0 < \mathrm{dg}(y)$ and using $y^{g^{\mathrm{dg}(y) q}} = y$ (`pow_pow_dg_mul_eq_self`, `CuspidalCharacterFormula.lean:15–20`) gives $y^{g^{r_0}} = y = y^{g^0}$, whence injective Frobenius orbit indexing below $\mathrm{dg}(y)$ forces $r_0 = 0$ (`exists_dg_mul`, `:24–36`). $\square$

**Theorem 13.4.9.4.7 (Orbit membership from all-exponent Frobenius power sums; `mem_orbit_of_sums`, `FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:489–529`).** `[Lean, read]` In the archive this argument appears in the prime-field setting with `[Fact g.Prime]`. The proof applies to every $g \in \mathbb N$. Let $d > 0$ and $z,w \in \mathbb C$. If
$$
\sum_{i=0}^{d-1} z^{m g^i} = \sum_{i=0}^{d-1} w^{m g^i} \qquad \text{for every } m \in \mathbb N,
$$
then there exists $j \in \mathbb N$ (in fact $0 \le j < d$) such that $w = z^{g^j}$.

*Proof.* Suppose toward a contradiction that $w \ne z^{g^j}$ for all $j \in \mathbb N$ (`:493–494`). First, structural induction on $Q \in \mathbb C[X]$ (`Polynomial.induction_on'`, `:495–503`) lifts the monomial identities to arbitrary complex polynomials:
$$
\sum_{i=0}^{d-1} Q(z^{g^i}) = \sum_{i=0}^{d-1} Q(w^{g^i}) \qquad \forall Q \in \mathbb C[X],
$$
since the equality is $\mathbb C$-linear (`:498`) and on a monomial $Q(X) = a X^n$ it reads $a \sum_{i=0}^{d-1} z^{n g^i} = a \sum_{i=0}^{d-1} w^{n g^i}$, which holds by hypothesis at $m = n$ (`:499–503`).

Now form the finite set $S := \bigl(\{z^{g^i} : 0 \le i < d\} \cup \{w^{g^i} : 0 \le i < d\}\bigr) \setminus \{w\} \subset \mathbb C$ and its monic annihilator $Q(X) := \prod_{a \in S}(X - a) \in \mathbb C[X]$ (`:504–505`). Every $a \in S$ satisfies $Q(a) = 0$ (`:506–509`), whereas $w \notin S$ implies $w - a \ne 0$ for all $a \in S$ and hence $Q(w) \ne 0$ in the integral domain $\mathbb C$ (`:510–513`). Under the contradiction hypothesis, every $z^{g^i}$ ($0 \le i < d$) differs from $w$, so $z^{g^i} \in S$ and $\sum_{i=0}^{d-1} Q(z^{g^i}) = 0$ (`:514–516`). On the right-hand side, every index $0 \le i < d$ with $w^{g^i} \ne w$ belongs to $S$ and contributes $Q(w^{g^i}) = 0$, leaving only the stabilizer subset $I_w := \{0 \le i < d : w^{g^i} = w\}$ (`:517–523`):
$$
0 = \sum_{i=0}^{d-1} Q(w^{g^i}) = |I_w| \cdot Q(w) \quad \text{in } \mathbb C
$$
(`:524`). Because $\mathbb C$ has no zero divisors and $Q(w) \ne 0$, this forces $(|I_w| : \mathbb C) = 0$ (`:525, 528`). Yet $d > 0$ puts $i = 0$ into $\{0, \dots, d-1\}$ with $w^{g^0} = w^1 = w$, so $0 \in I_w$ and $|I_w| \ge 1$ (`:526`); since $\mathbb C$ has characteristic zero, $(|I_w| : \mathbb C) \ne 0$, a contradiction (`:527`). $\square$

**Proposition 13.4.9.4.8 (Conditional upgrade from torus type characters to full primary type characters; `typeChar_full_of_torus`, `CuspidalCharacterFormula.lean:427–502`; `TorusGood.full`, `GoodFamilyOfRealised.lean:78–91`).** `[Lean, read]` Assume `H : CuspidalCharacterFormula`. Let $g$ be prime, $\iota : (\overline{\mathbb F}_g)^\times \to^* \mathbb C^\times$, and $\omega : \overline{\mathbb F}_g \to^{*_0} \mathbb C$ with $\omega$ injective and `Ext ι ω`. Then for every $r \in \mathbb N$, $f \in \mathbb F_g[X]$, and $\mathrm{ch} : \mathrm{GL}_r(\mathbb F_g) \to \mathbb C$,
$$
\mathrm{TameCharacterTorusValues.IsTypeChar}(\iota, f, \mathrm{ch})
\implies
\mathrm{CuspValueComparison.IsTypeChar}(\omega, f, \mathrm{ch}).
$$
Consequently, for any place index type $P$, injectivity of $\iota_v$ and $\omega_v$ ($v \in P$) upgrades a family `TorusGood ι η' τ` (with $\eta'_v(j, \mathrm{true}) = \eta_v(j)$ and $\eta'_v(j, \mathrm{false}) = \eta_v(j)^{-1}$) to `FullGood ω η τ` (`TorusGood.full`).

*Proof.* Unpack $(b, \varphi, n, \sigma, h_L)$ from `TameCharacterTorusValues.IsTypeChar` (`:431`), and apply $H$ to `h_L.cusp` to obtain full-cuspidal labels $x_0 : \mathbb N \to \overline{\mathbb F}_g$ with $x_0(c) \ne 0$, $\mathrm{dg}(x_0(c)) = d_c$, and $\chi_\sigma(p) = \prod_{c \in \mathrm{im}(b)} \mathrm{cuspVal}(\omega, x_0(c), \mathrm{blkMat}_{b,c}(p))$ (`:432`). Retaining $(b, \varphi, n, \sigma)$ and proposing $x_0$ for `CuspValueComparison.IsTypeChar` leaves only root membership $x_0(c_0) \in \mathrm{rootsBar}(\varphi(c_0))$ for each $c_0 \in \mathrm{im}(b)$ (`:433–434`).

For each $c \in \mathrm{im}(b)$, `exists_minpoly` chooses a root $x(c) \in (\overline{\mathbb F}_g)^\times$ of $\varphi(c)$ ($x(c) \ne 0$ because $\varphi(c) \ne X$, `:435–444`). Since both $x(c)$ and $x_0(c)$ are nonzero of degree $d_c$, Lemma 13.20(1) (`pow_dg`) gives $x(c)^{g^{d_c} - 1} = 1$ and $x_0(c)^{g^{d_c} - 1} = 1$ (`:445–452`). Fix $c_0 \in \mathrm{im}(b)$ with $d_0 := d_{c_0} > 0$ (`:453`). To apply Theorem 13.4.9.4.7 (`mem_orbit_of_sums`) to $z := \omega(x(c_0))$ and $w := \omega(x_0(c_0))$ (`:454`), let $m_0 \in \mathbb N$ be arbitrary (`:455`):

1. Lemma 13.20(2) (`exists_preimage`, `:456–461`) chooses $y_0 \in (\overline{\mathbb F}_g)^\times$ with $y_0^{g^{d_0} - 1} = 1$ and $\omega(y_0) = \mathrm{rootC}(g^{d_0} - 1)^{m_0}$. Set $y(c_0) := y_0$, $m(c_0) := m_0$, and $y(c) := 1$, $m(c) := 0$ for $c \ne c_0$ (`:462–469`), and construct $p \in \mathrm{blockTri}_{\mathbb F_g}(b)$ via Lemma 13.4.9.4.4(1) (`exists_block`, `:470–475`) so that $\operatorname{minpoly}_{\mathbb F_g}(\mathrm{blkMat}_{b,c}(p)) = \operatorname{minpoly}_{\mathbb F_g}(y(c))$ for all $c \in \mathrm{im}(b)$.
2. Equating `h_L.value` on $p$ (via `Ext ι ω` and `rootOfOne_eq`, `:476–477`) with $H$'s product rewritten on each block by Theorem 13.4.9.4.5 (`cuspVal_eq_torusValue`, `:478`) yields
   $$
   \prod_{c \in \mathrm{im}(b)} \mathrm{torusValue}\bigl(g, d_c, \mathrm{dg}(y(c)), \omega(x_0(c)), m(c)\bigr)
   = \prod_{c \in \mathrm{im}(b)} \mathrm{torusValue}\bigl(g, d_c, \mathrm{dg}(y(c)), \omega(x(c)), m(c)\bigr).
   $$
3. Splitting off $c = c_0$ (`:479`), every block $c \ne c_0$ has $m(c) = 0$ and $\mathrm{dg}(1) = 1$, so both sides share the common inactive product $\prod_{c \ne c_0}\mathrm{torusValue}(g, d_c, 1, 1, 0)$ (`:481–488`), which is nonzero by `torus_coef_ne` and $\mathrm{dg}(1) \ne 0$ (`:489–491`). Cancelling the inactive product on the right and `torus_coef_ne` at $e_0 := \mathrm{dg}(y_0) > 0$ on the left leaves $\sum_{i=0}^{e_0 - 1} \omega(x_0(c_0))^{m_0 g^i} = \sum_{i=0}^{e_0 - 1} \omega(x(c_0))^{m_0 g^i}$ (`:492–495`).
4. Writing $d_0 = e_0 k$ via Lemma 13.4.9.4.6(2) (`exists_dg_mul`, `:496`) and applying `period_of` and `sum_period` (`:497–500`) multiplies both sides by $k$, giving $\sum_{i=0}^{d_0 - 1} \omega(x(c_0))^{m_0 g^i} = \sum_{i=0}^{d_0 - 1} \omega(x_0(c_0))^{m_0 g^i}$.

Theorem 13.4.9.4.7 now produces $j \in \mathbb N$ with $\omega(x_0(c_0)) = \omega(x(c_0))^{g^j} = \omega(x(c_0)^{g^j})$, injectivity of $\omega$ gives $x_0(c_0) = x(c_0)^{g^j}$, and `mem_roots_minpoly` (`:171–183`) concludes $x_0(c_0) \in \mathrm{rootsBar}(\varphi(c_0))$ (`:501–502`). Finally, `TorusGood.full` (`GoodFamilyOfRealised.lean:78–91`) extends each $\iota_v$ by zero to an injective $\omega'_v$ via Lemma 13.20(3) (`exists_ext`, `:83`), translates `IsCharLabel` to `IsTameLabel` and matches inverse labels via `label_iff`, `label_inv`, and `label_unique` (`CuspidalCharacterFormula.lean:352–379`; `:85, 88–91`), applies `typeChar_full_of_torus H` at each place $v$ (`:87`), and transports $\omega'_v$ to the target $\omega_v$ by `FullGood.change` (`:86`). $\square$

**Remarks.**

1. *Deleted hypotheses and strict controls.* `[Expository]`
   - *Target characteristic zero in Theorem 13.4.9.4.7:* Replace $\mathbb C$ by $\overline{\mathbb F}_2$ ($\operatorname{char}\overline{\mathbb F}_2 = 2$) while keeping $g = 2$ prime, $d = 4 > 0$, and two nonzero $(2^4 - 1)$-th roots of unity $z = 1$ and $w = \alpha \in \mathbb F_4^\times \subset \overline{\mathbb F}_2^\times$ ($\alpha^2 + \alpha + 1 = 0$). For **every** $m \in \mathbb N$, $\sum_{i=0}^3 1^{m \cdot 2^i} = 4 \cdot 1 = 0$ and $\sum_{i=0}^3 \alpha^{m \cdot 2^i} = 2(\alpha^m + \alpha^{2m}) = 0$ in $\overline{\mathbb F}_2$, yet $w = \alpha \notin \{1^{2^j} : j \in \mathbb N\} = \{1\}$: the proof fails at `:527` because $I_w = \{0, 2\}$ has $|I_w| = 2 \equiv 0 \pmod 2$.
   - *Positivity $d > 0$ in Theorem 13.4.9.4.7:* At $d = 0$, both sums over `Finset.range 0` vanish identically for every $m \in \mathbb N$ and every pair $(z, w)$ (say $z = 1, w = -1$), because $0 \notin \mathrm{range}\,0$ makes $I_w = \emptyset$.
   - *Minimal-polynomial hypothesis in Theorem 13.4.9.4.5:* Weakening $\operatorname{minpoly}_{\mathbb F_g}(M) = \operatorname{minpoly}_{\mathbb F_g}(y)$ to $\chi_M = \operatorname{minpoly}_{\mathbb F_g}(y)^k$ breaks `finrank_eig` and `cuspVal_eq_torusValue`, as witnessed by $M_{\mathrm{thick}}$ in Example 13.4.9.4.1 ($\mathrm{cuspVal} = +1 \ne -3 = \mathrm{torusValue}$).
2. *Three orbit-uniqueness arguments in Chapter 13.* The archive proves Frobenius-orbit determination in three ways tailored to available test inputs: Theorem 13.4.9.4.7 (`mem_orbit_of_sums`) assumes power sums for all $m \in \mathbb N$ and bypasses symmetric-polynomial recurrences by evaluating the punctured-orbit polynomial $Q(X)$; `CuspidalLabelPolynomialUniqueAllPrimes` (§13.4.12) recovers elementary symmetric polynomials via Newton's identities from $1 \le m \le d$; and `EqOfIsPrimitiveOfEqOnEllipticFiniteGL` (§13.4.13) works when only **regular** elliptic classes are available, replacing sub-torus tests by Parseval/Vandermonde/modulo-$63$ bounds. Note also that `finrank_eig` (`:368–392`) obtains $g_M(z) = k$ directly from squarefree semisimplicity (`isSemisimple_of_squarefree_aeval_eq_zero`) rather than importing the polynomial-kernel identity of [§13.4.9.1](#13491-from-one-eigenspace-to-the-polynomial-kernel) (which would likewise give $e \cdot g_M(z) = \dim_{\mathbb F_g}\ker P(M) = d = e k$).
3. *Module import cone vs. active declaration closure.* `[Lean, read]` / `[Community]` All three files (`FrobeniusOrbitDegreeOverPrimeFieldFbar.lean`, `CuspidalCharacterFormula.lean`, `GoodFamilyOfRealised.lean`) lie inside `Main.lean`'s $174{,}788$-module import cone (via `ChiIdemMulLvlIdemBaseNeZero.lean:17` $\to$ `GoodCharsGoodFamilyOfProductIrreducible.lean:3`). At the declaration level, `rootsBar_pow` (`:364`) and `sum_shift` (`:443`) are consumed on the active `Main` proof-term path—at `ExistsLabel.lean:159` (`CuspFormula.cuspVal_eq_psi`) and `GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:144` (`ParamLabel.isCuspOf_cuspOn`, called at `ChiIdemMulLvlIdemBaseNeZero.lean:313`)—and both appear in James Shore's `v0.2.1` union of the five `Main` theorem closures. By contrast, `GoodCharsGoodFamilyOfProductIrreducible.lean:82–95` leaves its `Local` and `Global` sections empty because `ChiIdemMulLvlIdemBaseNeZero.lean:310–387` routes type-character cuspidality through `ParamLabel.isCuspOf_cuspOn` instead; accordingly, `CuspidalCharacterFormula` and `TorusGood.full` have neither a producer nor a downstream caller in `lean/src/`, and `exists_matrix`, `charpoly_eq_pow`, `finrank_eig`, `cuspVal_eq_torusValue`, `sum_period`, `period_of`, `mem_orbit_of_sums`, `exists_block`, `torus_coef_ne`, `typeChar_full_of_torus`, and `TorusGood.full` lie outside the `v0.2.1` proof-term closure.
4. *Classical provenance and Mathlib attribution.* `[Paper]` / `[Lean]` Green `[Green1955]` establishes the primary companion-block parametrization in §1 (pp. 405–407), evaluates basic characters on primary classes $(f^\lambda)$ in §5 Example (ii) (pp. 430–431)—explicitly recording both the sub-orbit period identity $T_{d,1}(k : \gamma) = \sum_{i=0}^{d-1}\theta^{q^i k}(\gamma) = (d/d(f))\sum_{i=0}^{d(f)-1}\theta^{q^i k}(\gamma)$ and the factor $\varphi_{\ell(\lambda)-1}(q^{d(f)}) = \prod_{i=1}^{\ell(\lambda)-1}(1 - q^{d(f)i})$, which specializes on the semisimple sub-torus class $\lambda = \{1^k\}$ ($\ell(\lambda) = k$) with the sign $(-1)^{d-1}$ of §7 Lemma 7.5 and §8 Theorem 14 Remark (1) (pp. 438, 443–444) to `torusValue`—and proves simplex-orbit orthogonality in §8 Lemma 8.3 (p. 442). The follow-up audit verified the bibliographic metadata. These page locators await manual verification. Standard textbook treatments of eigenvalues as roots of the minimal polynomial, divisibility of the characteristic polynomial, diagonalizability/semisimplicity from squarefree annihilating polynomials, and generalized-eigenspace multiplicities appear in Axler `[Axler2024]`, §5B (5.27, 5.29, pp. 146–148), §5D (5.62, p. 169), §8B (8.23–8.30, pp. 310–312), and §9C (9.62–9.65, pp. 363–364). In pinned Mathlib (`0df444a`), declaration-level `git blame` credits Anne Baanen (`Algebra.leftMulMatrix`, `leftMulMatrix_injective`, `mathlib3` #6653; ported by Ruben Van de Velde, #3552), Johan Commelin and Junyan Xu (`minpoly.algHom_eq`, `mathlib3` #1449, `mathlib4` #7228), Ruben Van de Velde, Xavier Roblot, and Yongle Hu (`GaloisField`, `finrank`, `card`, `mathlib3` #8692, `mathlib4` #5139, #17192), Junyan Xu (`Polynomial.exists_monic_irreducible_factor`, `mathlib3` #17664; split by Ruben Van de Velde, #18875), Yury G. Kudryashov (`Polynomial.roots_pow`, `mathlib3` `c78ee2b`) and Chris Hughes / Eric Wieser (`count_roots`; split by Riccardo Brasca, #12958), Alexander Bentkamp and Lawrence Wu (`hasEigenvalue_iff_isRoot`, `hasEigenvalue_iff_isRoot_charpoly`, `finrank_maxGenEigenspace_eq`, `mathlib4` #29428, #29478), and Oliver Nash with Junyan Xu (`isSemisimple_of_squarefree_aeval_eq_zero`, `maxGenEigenspace_eq_eigenspace`, `PerfectField.separable_of_irreducible`, `mathlib4` #6182, #9825, #10128, #10808, #17689).

**Source map for §13.4.9.4.** Paths are relative to `lean/` in the pinned A2 archive `lean.tar.gz` (SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), with `DP/` abbreviating `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/` and `DB/` abbreviating `src/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/`. The independent audit confirmed the mathematical claims. Manual verification of the Green page locators and fresh Lean kernel replay remain `[Open]`.

| Declaration / role | Pinned path and lines | Status |
| --- | --- | --- |
| `rootC`, `labelChar`, `cuspVal`, `CuspValueComparison.IsTypeChar`; `rootOfOne`, `torusValue`, `blkSize`, `IsLabelledDatum`, `TameCharacterTorusValues.IsTypeChar` | `DB/CuspValueComparison.lean:18–42`; `DB/TameCharacterTorusValues.lean:14–55` | `[Lean, read]` (Definition 13.4.9.4.3(1)–(2)) |
| `exists_matrix`, `charpoly_eq_pow`, `rootsBar_pow`, `finrank_eig` | `DP/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:306–315, 317–360, 364–366, 368–392` | `[Lean, read]` (Lemma 13.4.9.4.4) |
| `cuspVal_eq_torusValue`; `torus_coef_ne` | `DP/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:393–440`; `DP/CuspidalCharacterFormula.lean:413–418` | `[Lean, read]` (Theorem 13.4.9.4.5) |
| `sum_shift`, `sum_period`, `period_of`; `pow_pow_dg_mul_eq_self`, `exists_dg_mul` | `DP/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:443–470, 472–482, 484–487`; `DP/CuspidalCharacterFormula.lean:15–36` | `[Lean, read]` (Lemma 13.4.9.4.6) |
| `mem_orbit_of_sums` | `DP/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:489–529` | `[Lean, read]` (Theorem 13.4.9.4.7) |
| `exists_block`, `CuspidalCharacterFormula`, `typeChar_full_of_torus`; `TorusGood.full` | `DP/CuspidalCharacterFormula.lean:380–412, 420–425, 427–502`; `DP/GoodFamilyOfRealised.lean:78–91` | `[Lean, read]`, conditional on `H : CuspidalCharacterFormula` (Definition 13.4.9.4.3(3), Proposition 13.4.9.4.8; no producer of `H` in A2) |
| Active `Main`-closure consumers of `rootsBar_pow` and `sum_shift` | `DP/ExistsLabel.lean:159` (`cuspVal_eq_psi`); `DP/GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:144` (`isCuspOf_cuspOn` $\to$ `DP/ChiIdemMulLvlIdemBaseNeZero.lean:313`) | `[Lean, read]` (§13.4.9) |
| Pinned Mathlib interfaces | `Mathlib/LinearAlgebra/Matrix/ToLin.lean:954, 986` (`leftMulMatrix`, `leftMulMatrix_injective`); `Mathlib/FieldTheory/Minpoly/Basic.lean:69` (`minpoly.algHom_eq`); `Mathlib/FieldTheory/Finite/GaloisField.lean:69, 80, 130` (`GaloisField`, `finrank`, `card`); `Mathlib/RingTheory/Polynomial/UniqueFactorization.lean:151` (`exists_monic_irreducible_factor`); `Mathlib/Algebra/Polynomial/Roots.lean:99, 282` (`count_roots`, `roots_pow`); `Mathlib/LinearAlgebra/Eigenspace/Minpoly.lean:95` (`hasEigenvalue_iff_isRoot`), `Charpoly.lean:40` (`hasEigenvalue_iff_isRoot_charpoly`), `Semisimple.lean:72` (`maxGenEigenspace_eq_eigenspace`), `Zero.lean:202` (`finrank_maxGenEigenspace_eq`); `Mathlib/LinearAlgebra/Semisimple.lean:218` (`isSemisimple_of_squarefree_aeval_eq_zero`); `Mathlib/FieldTheory/Perfect.lean:291` (`separable_of_irreducible`) | `[Lean]` statement level |

### 13.4.9.5 Nonvanishing of character-times-level idempotents for cuspidal product types

A central character projector selects a constituent of a finite-group representation. A level projector selects vectors that transform by a prescribed one-dimensional character on a subgroup. Their product survives precisely when the constituent has such vectors. The distinction between two averages matters in the archive. Cuspidality forces the **untwisted** average along every proper parabolic radical to vanish. The **twisted** average at the base level detects a Whittaker line and supplies the nonzero product used by the row comparison.

**Example 13.4.9.5.1 (Two averages in $S_3$).** [Expository] Identify $G=S_3$ with $\mathrm{GL}_2(\mathbb F_2)$ by the permutation action on the three nonzero vectors. Write $s=(12)$, $t=(123)$ and $U=\{1,s\}$, a maximal unipotent subgroup. The standard representation is the sum-zero plane in the three-point permutation representation. Its character $\eta$ has values $2,0,-1$ on the identity, transpositions and three-cycles, respectively. Its restriction to $U$ has a fixed line, since $\eta(1)+\eta(s)=2$. If $e_\eta$ is the central projector and $e_U=(1+s)/2$, direct multiplication gives

$$
e_\eta e_U=\tfrac16(2-t-t^{-1})(1+s).
$$

In particular the identity coefficient is $1/3$. The cuspidal representation here is the sign character $\varepsilon$, with values $1,-1$ on $U$. Its untwisted sum over $U$ is zero, and $e_\varepsilon e_U=0$. For $\psi=\varepsilon|_U$, the weighted sum is $1+1=2$ and $e_\varepsilon(1-s)/2=e_\varepsilon$, whose identity coefficient is $1/6$. Over all of $S_3$, the untwisted sign sum is $3-3=0$ and $e_\varepsilon e_G=0$.

**Example 13.4.9.5.2 (An exact twisted product in $\mathrm{GL}_2(\mathbb F_3)$).** [Expository] The action on the four points of the projective line has scalar kernel. Its image has order $48/2=24$, so it is the full permutation group on the four points. The resulting action on the three partitions into two pairs gives a surjection $\pi:G\to S_3$. Pull back the standard two-dimensional character $\eta$ along $\pi$ to obtain an irreducible rational character $\chi$. Put $u=\begin{pmatrix}1&1\\0&1\end{pmatrix}$ and $U=\langle u\rangle$. On the projective line $u$ fixes infinity and cycles the three finite points. It induces a three-cycle on the pairings, because the only nonidentity elements in the kernel of $S_4\to S_3$ are double transpositions. Thus $\chi|_U=(2,-1,-1)$. Every proper parabolic radical in rank two is conjugate to $U$, so $\chi$ is cuspidal. Its untwisted sum is zero.

Let $\omega^2+\omega+1=0$ and $\psi(u)=\omega$. The weighted sum is $2-\omega-\omega^2=3$. In $\mathbb Q(\omega)[G]$ the coefficient at $g$ of the product of projectors is

$$
(e_\chi e_{U,\psi})_g=\tfrac1{72}\sum_{j=0}^2\omega^{-j}\eta(\pi(u^j g^{-1})).
$$

If $\pi(g)$ is odd, every summand is zero. Otherwise $\pi(g)=\pi(u)^k$ for a unique $0\le k<3$. The character value is $2$ at $j=k$ and $-1$ at the other two indices. The coefficient is $\omega^{-k}/24$. This accounts for all $48$ coefficients, with eight in each of the three nonzero fibers. Setting the twist to $1$ changes each even fiber to $(2-1-1)/72=0$. The same group algebra and central projector therefore give both a vanishing product and a nonvanishing one.

**Definition 13.4.9.5.3 (Character and level projectors).** [Lean] Let $K$ have characteristic zero, let $G$ be finite, let $P\le G$, and let $\psi:P\to K^\times$ be a homomorphism. For a function $\chi:G\to K$ write

$$
e_\chi=\frac{\chi(1)}{|G|}\sum_{g\in G}\chi(g^{-1})g,\qquad e_{P,\psi}=\frac1{|P|}\sum_{h\in P}\psi(h)^{-1}h,\qquad e_X=\sum_{\chi\in X}e_\chi.
$$

These are `chiIdem`, `lvlIdem`, and `idemOf` in `GoodPartHermitianSpec.lean:17–32`. When the characters in $X$ are absolutely irreducible and $K$-valued, $e_X$ is a central idempotent. Over a splitting extension one may also sum over a Galois orbit of irreducibles to obtain a rational projector by descent of its coefficients. The local Lean lemma uses a finite set of $K$-valued absolutely irreducible characters. The trivial twist is abbreviated $e_P=e_{P,1}$.

**Lemma 13.4.9.5.4 (Detecting a surviving constituent).** [Lean, read] The identity coefficient satisfies

$$
(e_\chi e_{P,\psi})_1=\frac{\chi(1)}{|G||P|}\sum_{h\in P}\chi(h)\psi(h)^{-1}.
$$

In particular a nonzero weighted sum and $\chi(1)\ne0$ imply $e_\chi e_{P,\psi}\ne0$ (`chiIdem_mul_lvlIdem_ne_zero`, lines 147–163). The formula itself works for any function $\chi$. For an absolutely irreducible character and an embedding $K\hookrightarrow\mathbb C$, the weighted sum divided by $|P|$ is $\langle\chi|_P,\psi\rangle_P$. In this case the product is nonzero exactly when the multiplicity is positive. For $e_X$, it suffices that one member has positive multiplicity.

*Proof.* In the convolution at $1$, the right factor at $h$ pairs with the left factor at $h^{-1}$. The inverse in the character coefficient therefore disappears. The two cardinalities are nonzero in $K$ and the stated scalar can be cancelled. For the equivalence, extend scalars to $\mathbb C$. The level average acts as the projector onto the $\psi$-eigenspace: left multiplication by $p\in P$ rescales it by $\psi(p)$, and the average fixes vectors already transforming by $\psi$. Its trace is the normalized sum. The central character projector acts by the identity on the corresponding irreducible and by zero on the other irreducibles. Semisimplicity and faithfulness of the regular representation give the equivalence, and multiplication by $e_\chi$ isolates that summand from $e_X$. For an untwisted average this gives $e_\chi e_P=0$ exactly when the restriction has no trivial constituent. $\square$

**Lemma 13.4.9.5.5 (Recovering the type from its coefficients).** [Lean, read] For absolutely irreducible $K$-valued $\phi,\chi$,

$$
\sum_{g\in G}(e_\phi)_g\chi(g)=\begin{cases}\chi(1)&\phi=\chi,\\0&\phi\ne\chi.\end{cases}
$$

Consequently $\sum_g(e_X)_g\chi(g)=\chi(1)$ for $\chi\in X$. Suppose that after embedding $K$ into $\mathbb C$, the coefficients of $e_X$ are also expressed as $\sum_i\tau_i(1)\tau_i(g^{-1})/|G|$ for a finite family of genuine complex characters $\tau_i$. Every embedded $\chi\in X$ then equals one of the $\tau_i$.

*Proof.* `sum_coeff_chiIdem_mul` applies `conv_char` at $1$, reindexes inversion, and multiplies the resulting orthogonality relation by $\phi(1)/|G|$. `sum_coeff_idemOf_mul` interchanges the two finite sums and leaves the single term indexed by $\chi$. For the extraction, `isIrrChar_of_isAbsIrrChar` extends the given irreducible over $\overline K$ along a lift of the chosen embedding. The self-pairing gives intertwiner dimension one and the extension lemma gives irreducibility over $\mathbb C$ (lines 89–101).

Let $\rho$ afford the embedded $\chi$, of dimension $n>0$, and $\sigma_i$ afford $\tau_i$, of dimension $m_i$. Applying the coefficient pairing after embedding and using the character pairing formula gives $n=\sum_i m_i\dim\operatorname{Hom}_G(\sigma_i,\rho)$. Lean casts this equality back to natural numbers. A nonzero summand gives an intertwiner with nonzero image. It surjects onto $\rho$ by irreducibility. The same summand bounds $m_i\le n$, because its intertwiner dimension is at least one. Hence the map is bijective, and equality of characters follows from the isomorphism. This dimension argument allows reducible candidates at the start. The realization of a finite product of candidate characters uses `isChar_prod`, by induction from the trivial character and character multiplication (lines 75–87, 103–145). $\square$

**Definition 13.4.9.5.6 (Cuspidal product type).** [Lean] For a block map $b$ on $\{1,\ldots,r\}$, let $Q_b$ be its block-triangular subgroup with diagonal-block quotient $\prod_c\mathrm{GL}_{d_c}(\mathbb F_p)$. Write $U_b$ for the matrices with identity diagonal blocks in $Q_b$. A monotone $b$ puts the blocks in the standard order. In the archive, `IsCuspDatum` asks for monotonicity, irreducibility, trivial action of $U_b$, and absence of fixed vectors for the internal proper splits of blocks. A character has `IsCuspProdChar` when it is the character of parabolic coinduction from such a datum. A type parameter $s$ indexes blocks by the nonempty fibers `Cyc s.1`, with sizes `cycLen s.1 c`, and supplies a local function `cuspOn (s.2 c)` on each block. The defining formula for `typeChar s` is the normalized conjugation sum of the product of these block functions, extended by zero off the original block subgroup.

**Lemma 13.4.9.5.7 (From regular block labels to a genuine character).** [Lean, read] For a regular parameter $s$ at a prime $p$, $\mathrm{typeChar}(s)$ has `IsCuspProdChar` and is a genuine complex character.

*Proof.* First, `isCusp_cuspOn` chooses a label model and compatible labels. The regularity criterion and Frobenius factorization provide the degree of each block label, and the fiber is nonempty. These are the inputs of `ParamLabel.isCuspOf_cuspOn`, which gives cuspidality of the block function (lines 310–314).

Next, `sum_character_eq_zero_iff` translates a vanishing character sum into zero invariants by the dimension formula for the average (lines 29–39). In `irr_and_sum_of_isCusp`, unpack the simple representation and the vanishing normalized restrictions in the definition of `GLq.IsCusp`. For a two-block cut of size $a$ in rank $d$, the normalizing factor is $p^{-a(d-a)}$ and can be cancelled. The code identifies the filtered matrix sum with the radical subtype sum by checking the four combinations of the row and column blocks. The resulting maximal-radical tests give module cuspidality. The norm-one condition for the simple representation gives intertwiner dimension one, then surjectivity of the representation algebra map gives irreducibility in the form required for the block datum. Applying the fixed-vector criterion once more gives $\sum_{u\in U_c}\chi(u)=0$ for **every nonconstant block map** $c$ within a factor (lines 262–300). Thus the sum over the nonidentity elements of such a radical is $-\chi(1)$, which cancels the identity contribution $\chi(1)>0$.

For the product datum, `blocksHom` projects a triangular matrix to its diagonal blocks via the coordinate equivalence. Its section `diagHom` inserts the blocks, as the entry identities show (lines 173–193). In `exists_isCuspDatum` the external product has norm one, hence is irreducible, and remains irreducible on pullback along the surjective block map. The radical maps to the identity. For an internal split, choose two coordinates in the same block on opposite sides of the cut. On their common factor use the two-valued function given by membership in the cut. Embed its radical into that single factor with identity in the others. Its character sum is the factor's zero sum times the product of the other factors' dimensions. An internal fixed vector would be fixed by this embedded subgroup. The entry check verifies the required inclusion: off that factor the matrix is the identity, and within it changed entries can only cross the cut in the allowed direction (lines 195–260).

Finally, `cycEquiv` enumerates each nonempty fiber of $s.1$ by its size. Equality of underlying coordinates first identifies the fiber and then the index, and every coordinate belongs to the fiber of its label (lines 316–335). If $w$ sorts the labels, the required coordinate equivalence is `cycEquiv.trans w.symm`. This gives the monotone block map and matching fibers used in the preceding construction. Conjugation by the permutation matrix for $w$ bijects the sorted and original block subgroups, hence preserves their cardinalities. In the conjugation sum reindex the running variable by right multiplication by the inverse permutation matrix. Terms inside the subgroup agree entry by entry under the fiber equivalence. Outside they are both zero (lines 337–380).

For the character of the coinduced representation, `character_coind_eq_ind` applies the trace identity multiplied by the subgroup cardinality, interchanges the sums, and inverts the ambient summation variable. For a conjugate $x^{-1}gx$ in the subgroup exactly the inverse of that conjugate survives as the index in the subgroup sum, with character value at $x^{-1}gx$. Otherwise the sum is zero. Division gives the normalized formula for `ind` (lines 41–73). The coinduction witness therefore realizes the type, and `isChar_of_isCuspProdChar` reads its character directly (lines 382–386). $\square$

**Theorem 13.4.9.5.8 (Nonvanishing at the base level).** [Lean, read] In `chiIdem_mul_lvlIdem_base_ne_zero`, take the archive's `RealDat` and `Face`, the family condition `A.fam.Ok s`, the stated level condition `R.toLevCh.Is A.μ0`, the group condition `R.IsGrp F`, and `IdemTie D om`. Then for every $\chi\in A.X$ one has $e_\chi e_{F.P0,F.\psi0}\ne0$. The proof retains the level condition in the interface and uses the level record supplied by the group condition.

*Proof.* The group record identifies $G$ with the model product through the equivalence `pull`. Its coefficient equality and `IdemTie` give the expansion of $e_{A.X}$ by good types. A good parameter is regular in each component. Lemma 13.4.9.5.7 and the finite product lemma make each candidate a genuine character on $G$, by pulling back the local representations along the component projections. Lemma 13.4.9.5.5 then identifies the embedded $\chi$ with one such candidate. The record's bijection of places and residue-field isomorphisms transport each local datum. Reindexing the finite product back along the place equivalences gives `IsProdCuspChar` for $\chi\circ R.eG^{-1}$ after the coefficient embedding. This is `isProdCuspChar_of_idemTie` (lines 397–437).

The base-level interface `GlobalTheory.RealOneVector.typeSum_base_eq_card` takes the level record and these cuspidal product witnesses. It packages the local coinductions in the induced-character interface and calls the Whittaker multiplicity-one supply. The conclusion in the coefficient field is

$$
\sum_{h\in F.P0}\chi(h)F.\psi0(h)^{-1}=|F.P0|.
$$

Thus the normalized twisted average is one. The right-hand side is nonzero in characteristic zero because the subgroup contains the identity. Absolute irreducibility and the coefficient embedding give $\chi(1)\ne0$. Lemma 13.4.9.5.4 now gives the claimed product (lines 439–451). $\square$

**Remarks.**

1. The untwisted sign product in Example 13.4.9.5.1 controls deletion of the nonzero-sum premise with all the other hypotheses intact. To test the group-order denominator, take the trivial character of $C_2$ over $\mathbb F_2$ and $P=\{1\}$. The subgroup sum and $\chi(1)$ are both one. The normalized central projector is undefined in ordinary division. With Lean's field convention $0^{-1}=0$, the displayed coefficient recipe gives the zero element and its product is zero. The coefficient proof uses nonvanishing of the cardinality casts, which characteristic zero supplies.
2. The product in the conclusion is for a single $\chi$. The role of $\mathrm{idemOf}(A.X)$ is coefficient extraction. The twist at base level is part of the input, and the proof uses the Whittaker multiplicity-one interface for it. Example 13.4.9.5.2 shows how the twist can turn exact cancellation into one surviving line on the same subgroup.
3. `HarishChandraInputsCombined.lean:41–52` obtains the `IdemTie` input upstream and passes this nonvanishing to `isot_ne_bot_read`. Both coefficient lemmas, the product-type assembly and the final nonvanishing occur in James Shore's `v0.2.1` union of the five `Main` declaration closures [Community]. The route uses `ParamLabel.isCuspOf_cuspOn`. The conditional `CuspidalCharacterFormula` of §13.4.9.4 has no producer in this chain and its declaration is absent from that list.
4. Schur orthogonality and the central projector are classical [Paper]. See Serre's *Linear Representations of Finite Groups*, §2.5, Proposition 6 (p. 19), and §2.6, Theorem 8 (pp. 21–22). Example 13.4.9.5.2 derives the needed rank-two values from a permutation action. The fixed archive supplies the regular-label route for arbitrary block sizes. [Serre’s text](https://math.mcgill.ca/darmon/courses/23-24/algebra4/Serre.pdf)

The two local bodies in Table 13.4.9 have author-level R3 coverage here. The upstream `IdemTie` producer, deeper Whittaker supply, and pinned Mathlib inputs are cited as [Lean] interfaces. Independent subsection review and fresh kernel replay are [Open].

### 13.4.9.6 From Whittaker dimension to the twisted base-level sum

A parabolically induced representation can have large dimension while a prescribed action of the upper unitriangular group picks out one line. The character records the traces of the individual actions. To recover the dimension of the line from those traces, one has to weight each action by the inverse of the prescribed scalar. In the archive, this calculation takes place first at one residue field, then over the product of the places, and finally on the base-level subgroup of the original finite group.

**Example 13.4.9.6.1 (A principal series over a nonprime field).** [Expository] Write $\mathbb F_4=\{0,1,a,a+1\}$ with $a^2+a+1=0$, and choose a primitive complex cube root $\omega$. Let $K=\mathbb Q(\omega)$ and let $\eta:\mathbb F_4^\times\to K^\times$ send $a$ to $\omega$. For the upper triangular subgroup $B$ of $G=\mathrm{GL}_2(\mathbb F_4)$, induce the character $b\mapsto\eta(b_{11})$. A concrete realization is the space with symbols $[v]$ for nonzero $v\in\mathbb F_4^2$ and relations $[cv]=\eta(c)[v]$. The action sends $[v]$ to $[gv]$. The line $K[(1,0)]$ has stabilizer $B$ and carries the chosen character. Its distinct translates are a direct sum indexed by $G/B$, so this is the induced representation. The two inducing blocks are singletons. The inducing character is one-dimensional, is trivial on the radical of $B$, and has no internal block to split.

Put $e_\infty=[(1,0)]$ and $e_x=[(x,1)]$ for $x\in\mathbb F_4$. On this basis the subgroup $U$ has elements $u(t)=\begin{pmatrix}1&t\\0&1\end{pmatrix}$ that fix $e_\infty$ and send $e_x$ to $e_{x+t}$. The character $\chi$ of the five-dimensional representation therefore has values $(5,1,1,1)$ on $u(0),u(1),u(a),u(a+1)$. Use $\lambda(t)=(-1)^{\operatorname{Tr}_{\mathbb F_4/\mathbb F_2}(t)}$ with $\operatorname{Tr}(t)=t+t^2$. The twist has values $(1,1,-1,-1)$ in that order. Its inverse has the same values. The weighted sum is $5+1-1-1=4$, and the normalized average is $1$. On the affine basis the averaging operator sends $e_x$ to $\lambda(x)w/4$, where $w=e_0+e_1-e_a-e_{a+1}$. It kills $e_\infty$, and its image is $Kw$.

Now use the cut $j=1$ in rank two, deleting the single adjacent entry. The coefficient field, parabolic, inducing representation, nontrivial additive character and subgroup are the same. The resulting character of $U$ is trivial. The projector fixes $e_\infty$ and averages the four affine coordinates onto their constant line. Its rank is $2$, with sum $5+1+1+1=8$ and normalized average $2$. The same rank change results from retaining the adjacent entry and replacing the additive character by the trivial one. This supplies a control for deleting the nondegeneracy requirement.

**Example 13.4.9.6.2 (Two quaternion factors and opposite twists).** [Expository] Over $K=\mathbb Q(i)$, realize $Q_8$ on $K^2$ by
$$
 A=\begin{pmatrix}i&0\\0&-i\end{pmatrix},\qquad
 B=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
The identities $A^2=B^2=-I$ and $BA=-AB$ give the eight matrices $\{\pm I,\pm A,\pm B,\pm AB\}$. The two $A$-eigenlines are exchanged by $B$, so the representation is irreducible. On $H=\langle A\rangle$ the character has values $(2,0,-2,0)$ at $A^0,A^1,A^2,A^3$. For the twists $\lambda_+(A)=i$ and $\lambda_-(A)=-i$, both weighted trace lists are $(2,0,2,0)$. Each sum is $4$ and each normalized average is $1$. The projectors are $\operatorname{diag}(1,0)$ and $\operatorname{diag}(0,1)$, respectively. In particular the inverse weight selects the eigenline with the requested eigenvalue.

On $Q_8\times Q_8$ take the external tensor product and on $H\times H$ take $\lambda_+\boxtimes\lambda_-$. In the ordered tensor basis the four eigenvalue pairs for the two generators are $(i,i),(i,-i),(-i,i),(-i,-i)$. The projector has diagonal $(0,1,0,0)$. The $16$ weighted trace entries are the outer product of $(2,0,2,0)$ with itself, so four entries equal $4$ and the rest are zero. The sum is $16$ and the average is $1$. Holding the first twist fixed and making the second trivial changes the second weighted trace list to $(2,0,-2,0)$. The total becomes $4(2+0-2+0)=0$ and the dimension is zero, since neither eigenvalue of the second generator is $1$. This is a finite-group model for the product and projection steps.

**Definition 13.4.9.6.3 (The Whittaker space of a parabolic induction).** [Lean] Let $k$ be a finite field, $r$ a matrix rank and $G=\mathrm{GL}_r(k)$. Use the monotone block map $b$ and the cuspidal parabolic datum $(V,\sigma)$ of Definition 13.4.9.5.6 over $\mathbb C$. Thus $V$ is finite-dimensional, $\sigma$ is irreducible on $Q_b$, it is inflated from the diagonal blocks, and each internal proper split has zero fixed space on the given datum. Write $\pi=\mathrm{parInd}(b,\sigma)$. The archive uses coinduction, with functions $f:G\to V$ satisfying $f(qg)=\sigma(q)f(g)$ and action $(\pi(g_0)f)(g)=f(gg_0)$. Values on representatives of the right cosets $Q_b g$ determine these functions freely. This gives dimension $[G:Q_b]\dim V$ and agrees with finite-group induction. In particular the term *cuspidal datum* describes the inducing representation.

For a nontrivial additive character $\lambda:k\to\mathbb C^\times$, define the character $\nu$ on the upper unitriangular group $U(k,r)$ by
$$
\nu(u)=\lambda\!\left(\sum_{j=1}^{r-1}u_{j,j+1}\right).
$$
The adjacent entries add under multiplication, since no index lies strictly between $j$ and $j+1$. The restriction to every adjacent root subgroup is $\lambda$. This is the nondegeneracy condition used here, expressed in Lean as $\lambda\ne1$ on the field. In ranks zero and one there are no adjacent roots. The source still quantifies over nontrivial $\lambda$ on the field. The Whittaker space is the simultaneous eigenspace $W_\nu(\pi)=\{v:\pi(u)v=\nu(u)v\ \forall u\in U(k,r)\}$. Equivalently it is the space of intertwiners from the one-dimensional $\nu$-representation, evaluated on its basis vector. The archive's `whDim` is its dimension, and `whCut` omits the adjacent entry crossing a cut. The Levi dimension `leviWh` uses the corresponding eigenspace of $\sigma$ on $Q_b\cap U(k,r)$, with only the adjacent entries within individual blocks.

**Lemma 13.4.9.6.4 (The zero cut supplies dimension one).** [Lean, read] For the data in Definition 13.4.9.6.3, let $N_b(j)$ count subsets of the actual block labels whose blocks contain $j$ coordinates in total. Use the finite-field dimension formula of [§13.4.24](#13424-degenerate-whittaker-eigenspaces-on-parabolic-mackey-cells) and Levi dimension one of [§13.4.25](#13425-why-the-levi-whittaker-space-is-a-line). Then $\dim W_\nu(\pi)=1$.

*Proof.* The formula at $j=0$ gives $\mathrm{whCut}(\lambda,\pi,0)=N_b(0)\mathrm{leviWh}(\lambda,b,\sigma)$. The equality $j=0$ is an allowed input even when $r=0$. Lean uses zero-based coordinates, so a cut can suppress an edge only if $a+1=j$ at a coordinate $a$. At zero every edge is retained. The proof matches the summands of `edgeSum` and hence the defining kernels of the two eigenspaces. The block labels are the image of $b$. If a selected label occurs, any coordinate of that label belongs to the filtered set, so the total size is positive. The empty subset contributes size zero, yielding $N_b(0)=1$. Together with the Levi input this gives $1\cdot1$.

The forwarding declaration `GlobalTheory.T.whittakerSpaceDim_parabolicInduction_cuspidal_eq_one` invokes `GlobalTheory.FinGL.whDim_parInd_eq_one`. Its proof makes these three rewrites at lines 38–41 of `WhittakerSpaceDimParabolicInductionCuspidalEqOne.lean`, using the adjacent-entry and empty-subset proofs at lines 10–36. $\square$

**Lemma 13.4.9.6.5 (Rank and the inverse-weighted trace).** [Lean, read] Let $H$ be a subgroup of a finite group, $\tau$ a finite-dimensional representation over a characteristic-zero field $K$, and $c:H\to K^\times$ a character. The operator afforded by the level idempotent of Definition 13.4.9.5.3 is
$$
 E_c=\frac{1}{|H|}\sum_{h\in H}c(h)^{-1}\tau(h),\qquad
 |H|\operatorname{rank} E_c=\sum_{h\in H}c(h)^{-1}\operatorname{tr}\tau(h)
$$
with ranks and integers cast into $K$. Its image is the $c$-eigenspace, and the weighted sum equals $|H|$ exactly when the projector has rank one.

*Proof.* Under the twisted action $\tau'(h)=c(h)^{-1}\tau(h)$, multiplication of operators follows from the representation and character laws. Let $T=\sum_h\tau'(h)$. Left multiplication by $\tau'(a)$ reindexes the sum by $h\mapsto ah$, hence fixes $T$. This places the image of $T$ in the $\tau'$-invariants. The sum acts there as $|H|$ times the identity. The normalized sum is consequently a projection with that image. Equivalently $T^2=|H|T$, the identity used in `isIdempotentElem_lvlIdem`. In a basis adapted to the image and kernel, the trace of the projection is the image dimension. Trace linearity gives the displayed equality. Characteristic zero makes $|H|$ invertible and the natural-number cast injective.

The local calculation `sum_trace_mul_inv` applies Mathlib's invariant-rank trace formula to $\tau'$ and clears the denominator. Then `sum_unip_eq` restricts a finite $\mathrm{GL}$ representation to $U$, identifies the twisted invariants with the simultaneous eigenspace by cancelling the unit $\nu(u)^{-1}$, and obtains the weighted sum $|U|\dim W_\nu$. The parallel projection calculation `finrank_eq_one_iff` obtains the trace from the explicit group-algebra action. The map `eps_eq_lvlIdem` identifies the alternate `eps` notation with the same group-algebra element: summing over the subgroup extends the coefficients by zero to the ambient group. This is the comparison used by `one_vector_of_multiplicity_one` when ranks are supplied as `M1`. $\square$

**Theorem 13.4.9.6.6 (The conditional base-level calculation).** [Lean, read] Take the archive's `D7` datum $D$, finite group $G$, family $A$ over $K=D.\mathrm{what}_2.\mathrm{LL}$, its `RealDat` $R$ over the number field $K_s$ with the specified $K_s$-algebra structure on $K$, and its face $F$. The coefficient field $K$ has characteristic zero. Let $s=D.\mathrm{what}_2.\mathrm{embLL}:K\hookrightarrow\mathbb C$ and $e=R.\mathrm{eG}:G\xrightarrow{\sim}\prod_{v\in R.\mathrm{Pg}}\mathrm{GL}_r(k_v)$, where $r=D.R.r$ and $k_v$ is the residue field at $v$ of $D.\mathrm{host}.E$. Put $P=F.\mathrm{P0}$ and $c=F.\psi_0$. Assume the following.

1. The level condition `R.grp_levels F` supplies nontrivial complex additive characters $\lambda_v$ and an equality of level records identifying the transported $(P,c)$ with the product of the $U(k_v,r)$ and their adjacent-entry characters $\nu_v$. In particular $e(P)=\prod_v U(k_v,r)$ and $s(c(h))=\prod_v\nu_v(e(h)_v)$ for $h\in P$. Only the base-level part of the record enters the calculation.
2. For each $\chi\in A.X$ assume the witness `IsProdCuspChar` for the function $\chi\circ e^{-1}$ with coefficient embedding $s$. This gives finite-dimensional complex cuspidal data $(b_v,V_v,\sigma_v)$ with $V_v=\mathbb C^{d_v}$ and
$$
 s(\chi(g))=\prod_v\operatorname{tr}\!\left(\pi_v(e(g)_v)\right),\qquad
 \pi_v=\mathrm{parInd}(b_v,\sigma_v).
$$
3. Use the finite-field Mackey dimension formula and the Levi dimension-one theorem at the hypotheses stated in Lemma 13.4.9.6.4.

Then for every $\chi\in A.X$,
$$
 \mathrm{typeSum}(P,c,\chi)=\sum_{h\in P}\chi(h)c(h)^{-1}=|P|\quad\text{in }K.
$$
This is the conclusion of `GlobalTheory.RealOneVector.typeSum_base_eq_card`. If $\chi$ is the trace of a finite-dimensional $K$-representation, its level projector has rank one over $K$. The product witness already gives such a projector on a complex realization of $s\circ\chi$.

*Proof.* **One factor.** By Lemma 13.4.9.6.4 the local eigenspace is one-dimensional. Coinduction is finite-dimensional here because $k_v$ is finite. By `sum_unip_eq` the local weighted trace sum is $|U(k_v,r)|$. In the abstract `GenericMultOne` step the additive characters may start in a field $L$ with an embedding $t:L\hookrightarrow\mathbb C$. Postcomposition by $t$ preserves their nontriviality: an everywhere-one image would, by injectivity, give an everywhere-one original. In the application to the model of the base level, $L=\mathbb C$ and $t$ is the identity.

**All factors.** Write $H_0=\prod_v U(k_v,r)$ and $c_0=\prod_v\nu_v$. Under the equivalence between the product subgroup subtype and the product of its component subtypes, each weighted trace term becomes a product of local weighted trace terms. This uses multiplicativity of the embedding and commutativity of scalars for moving inversion inside the product. Distributivity and the local formula now give
$$
 \sum_{u\in H_0}\prod_v\left(\operatorname{tr}(\pi_v(u_v))\,\nu_v(u_v)^{-1}\right)
 =\prod_v\left(\sum_{u_v\in U(k_v,r)}
       \operatorname{tr}(\pi_v(u_v))\,\nu_v(u_v)^{-1}\right)
 =\prod_v|U(k_v,r)|=|H_0|.
$$
In the abstract step one can descend the sum from $\mathbb C$ to $L$ because $t$ preserves finite sums, inverses and natural-number casts and is injective. The product also has a representation interpretation. The action on the external tensor product is the tensor product of the component actions, so taking the trace in tensor bases multiplies their traces. The normalized product average is the tensor product of the local projections by the same distributivity. Its image is the tensor product of the local lines: simple tensors in those lines have preimages, and the map sends all simple tensors into their tensor product. The Lean calculation uses the scalar products and sums. For an empty place set the product group is trivial and the empty tensor product is $\mathbb C$.

**The named interfaces.** The local dimension theorem supplies `OneGenericVector`. The preceding product calculation is `genericMultOne`. The passage through `genericMultOne_iff` takes the same local coinductions, packages their traces as functions $\theta_v$, and rewrites the finite sum as `lvlSum`. In the reverse direction one chooses each inducing datum from the witness for $\theta_v$ and substitutes its trace into the product formula. This is how `OneWhittakerVector` is derived. For the actual hypothesis `IsProdCuspChar`, the conversion at lines 15–21 of `IsCuspIndProdCharOfIsProdCuspChar.lean` takes $V_v=\mathbb C^{d_v}$ and retains the supplied representations and trace equations.

**Back to the face.** In `oneVector_of_whittaker` the equality of level records specializes the complex sum to `R.levR F false`. Its subgroup is the comap of $P$ by $e^{-1}$, and its character is obtained by composing $c$ with this inverse group map and applying $s$ on units. Thus $e^{-1}$ restricts to a bijection from the model subgroup to $P$. It preserves the order and identifies every complex summand with the image under $s$ of the original summand, including the inverse character factor. Reindex the finite sum, then use injectivity of $s$. This establishes `OneVector` for the family. The last declaration unfolds `typeSum`, converts the canonical natural cardinality to the supplied `Fintype` cardinality, and identifies the two enumerations by subsingleton elimination. The rank statement follows from Lemma 13.4.9.6.5. $\square$

**Reading notes.** The proof uses the pinned Alpöge–Claude A2 archive (SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`). In the separate `exists_goodSet` call, the archive applies the rank criterion in the reverse direction to a representation already supplied by a realization theorem (`ExistsGoodSet.lean:29,44–48`). The coefficient extraction and nonvanishing criterion of §13.4.9.5 consume this base-level identity. At the end of the present proof the only averaging relation is the one with the specified inverse weight. Its local dimension supply enters through the two published sections linked above. Local author-level R3 covers the zero-cut proof, the twisted trace and rank bridge, product of the local sums, the forwarding statements, and the return to the original base-level pair. Independent review and fresh Lean kernel replay for this subsection are [Open]. The named coefficient-field realization supply is opened in [§13.4.9.7](#13497-realizing-a-character-over-its-coefficient-field-from-one-line). For the classical projector, external tensor character and finite induction conventions, see Serre, §2.6 Theorem 8 (p. 21), §3.2 (p. 27), and §3.3 (pp. 28–29). The cited finite-group results are [Paper]. The declaration locations and file hashes are in the source ledger. [Serre’s text](https://math.mcgill.ca/darmon/courses/23-24/algebra4/Serre.pdf) · [Source ledger](../sources/SOURCES.md#chapter-13-whittaker-to-base-level)

### 13.4.9.7 Realizing a character over its coefficient field from one line

The base-level calculation in [§13.4.9.6](#13496-from-whittaker-dimension-to-the-twisted-base-level-sum) gives an equality in the original coefficient field. To build the original `GoodSet`, we also need a representation on a vector space over that field. A character can take values in $K$ while its irreducible representation requires a larger field. The multiplicity-one equality resolves this problem by giving a rank-one idempotent in the split character block whose coefficients already belong to $K$. The image of **right** multiplication by that idempotent in the regular representation is the desired $K$-module.

**Example 13.4.9.7.1 (A reflection line for $S_3$).** [Expository] Work over $\mathbb Q$. Write $G=S_3=\langle r,s\mid r^3=s^2=1,\ srs=r^{-1}\rangle$. The permutation action on the sum-zero plane has character $\chi(1)=2$, $\chi(r)=\chi(r^2)=-1$, and $\chi(r^js)=0$ for $0\le j<3$. Indeed the full permutation trace counts fixed letters and we subtract the constant line. Over $\overline{\mathbb Q}$ the two eigenlines for $r$ on the plane have distinct primitive cube-root eigenvalues and $s$ exchanges them. This gives the irreducible witness required by `IsAbsIrrChar`. Take $P=\{1,s\}$ and $\psi(s)=-1$. The inverse-weighted sum is $2-0=2=|P|$.

In the group algebra write the basis elements as $1,r,s,\ldots$. The central character projector and the sign projector are $z=(2-r-r^2)/3$ and $p=(1-s)/2$. Put $f=zp$ and construct the module as $\mathbb Q[G]f$. The relations $sf=-f$ and $(1+r+r^2)f=0$ reduce all six translates to the span of $f,rf$. These two elements are independent since the coefficients at $1,r$ form the invertible matrix $\frac16\begin{pmatrix}2&-1\\-1&2\end{pmatrix}$. In the resulting basis the generators and the action of $p$ have matrices
$$
 R=\begin{pmatrix}0&-1\\1&-1\end{pmatrix},\qquad
 S=\begin{pmatrix}-1&1\\0&1\end{pmatrix},\qquad
 \frac{I-S}{2}=\begin{pmatrix}1&-1/2\\0&0\end{pmatrix}.
$$
For instance $srf=-r^2f=f+rf$. The traces of $I,R,R^2$ are $2,-1,-1$, and those of $S,RS,R^2S$ are all zero. For $aI+bR+cS+dRS=0$, the lower-left and upper-right entries give $b-d=0$ and $-b+c-d=0$. The diagonal entries then give $a=c$ and $a-b+c=0$, so $3b=0$ and all four coefficients vanish. Thus the action spans the full $2$-by-$2$ matrix algebra. On the full regular module in the order $1,r,r^2,s,rs,r^2s$, the right projector has matrix $\frac16\begin{pmatrix}D&-D\\-D&D\end{pmatrix}$ with $D=3I_3-J_3$ and $J_3$ the all-ones matrix. It kills the two constant triples and the common sum-zero triple in both blocks, and fixes the pairs $(v,-v)$ with coordinate sum of $v$ equal to zero. Its rank is two. The projector $p$ on the realized representation has rank one.

**Example 13.4.9.7.2 (A fixed line for the symmetries of a square).** [Expository] Let $G=D_8=\langle r,s\mid r^4=s^2=1,\ srs=r^{-1}\rangle$ have order eight. The square action on a plane has $r$ acting by a quarter-turn and $s$ by reflection in a coordinate axis. The traces at $1,r,r^2,r^3$ are $2,0,-2,0$, and at every $r^js$ the trace is zero. The two distinct eigenlines of the quarter-turn over $\overline{\mathbb Q}$ are exchanged by the reflection, so the character satisfies `IsAbsIrrChar`. For $P=\langle s\rangle$ take $\psi=1$. The sum is $2+0=2=|P|$. The group-algebra elements are
$$
 z=\frac{1-r^2}{2},\qquad p=\frac{1+s}{2},\qquad
 f=\frac{1+s-r^2-r^2s}{4}.
$$
In the basis $f,rf$ of $\mathbb Q[G]f$, the identities $r^2f=-f$ and $sf=f$ give
$$
 R=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
 S=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
 \frac{I+S}{2}=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$
All translates reduce to these two basis vectors, and their supports are disjoint. The identity and $S$ span the diagonal matrices, while $R$ and $RS$ span the off-diagonal matrices. On the full regular module order the elements as $1,s,r^2,r^2s,r,rs,r^3,r^3s$. Right multiplication preserves each of the two left cosets of $\langle r^2,s\rangle$ in this order. Its matrix is $\operatorname{diag}(Q,Q)$ with
$$
 Q=\frac14\begin{pmatrix}
 1&1&-1&-1\\
 1&1&-1&-1\\
 -1&-1&1&1\\
 -1&-1&1&1
 \end{pmatrix}.
$$
The matrix $Q=uu^{\mathsf T}/4$ for $u=(1,1,-1,-1)^{\mathsf T}$ fixes $u$ and kills its orthogonal complement. This gives rank two for the regular projector. Keeping $\chi$ and replacing $P$ by the trivial subgroup gives sum $2$ for a subgroup of order $1$. Then $f=z$ and the whole four-dimensional matrix block survives, which affords two copies of the character.

**Example 13.4.9.7.3 (A rational quaternion character with Schur index two).** [Expository] Put $G=Q_8$, write $z_0=-1$ for its central involution, and take $K=\mathbb Q$. Over $\mathbb Q(i)$ the generators $a,b$ of order four have matrices
$$
 A=\begin{pmatrix}i&0\\0&-i\end{pmatrix},\qquad
 B=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
They square to $-I$ and anticommute. The distinct $A$-eigenlines are exchanged by $B$. The character $\chi$ takes values $2,-2$ at $1,z_0$, and zero at the six order-four elements. It supplies exactly the algebraic-closure witness in the definition. Its central projector is $z=(1-z_0)/2$. The rational block has basis $z,az,bz,abz$ by disjoint supports, with unit $z$. The other three basis elements square to $-z$ and anticommute in pairs. Multiplication by quaternion conjugation gives the norm $x_0^2+x_1^2+x_2^2+x_3^2$ for a vector with those coordinates. Every nonzero vector has an inverse, so this is the rational quaternion division algebra. Its dimension over its center $\mathbb Q$ is four, giving Schur index two. A rational realization of $\chi$ would have dimension two. By scalar extension $z$ would act as the identity, since on the two-dimensional irreducible witness $z_0$ acts as $-I$. The action of the division block would give a unital injection into $M_2(\mathbb Q)$, hence an isomorphism by dimension. The matrix algebra has nonzero nonunits, a contradiction. The four-dimensional rational block itself has trace $2\chi$, as is seen from the identity, the negative identity and the signed permutations without fixed coordinates afforded by elements of order four.

Here is the premise check for *every* $P\le Q_8$. Any homomorphism $\psi:P\to\mathbb Q^\times$ has values in $\{1,-1\}$. Every nontrivial subgroup contains $z_0$. The proper nontrivial subgroups are the center of order two and the three cyclic subgroups of order four. Thus the possible inverse-weighted sums are as follows.

| $P$ | Values allowed at $z_0$ | Weighted sum | $\lvert P\rvert$ |
|---|---|---|---:|
| $\{1\}$ | No $z_0$ term | $2$ | 1 |
| $\langle z_0\rangle$ | $1$ or $-1$ | $0$ or $4$, respectively | 2 |
| Cyclic of order four | $1$, since $z_0$ is a square | $0$ | 4 |
| $Q_8$ | $1$, since $z_0$ is a square | $0$ | 8 |

For $P=\langle a\rangle$, an extension-field twist with $\psi(a)=i$ has $\psi(z_0)=-1$ and gives the sum $4=|P|$, but the twist then takes values in $\mathbb Q(i)^\times$. Its projector on the two-dimensional witness is $\operatorname{diag}(1,0)$ and its projector in the split group algebra uses those extended coefficients. Over $\mathbb Q$, the sign twist on $\langle z_0\rangle$ gives $p=f=z$, and the right projector retains the entire division block. This illustrates both the required field of the twist and the specific role of multiplicity one. The classical example is Serre’s Exercise 12.3 (printed p. 94). [Serre’s text](https://math.mcgill.ca/darmon/courses/23-24/algebra4/Serre.pdf)

**Definition 13.4.9.7.4 (Absolute character witness and the two idempotents).** [Lean, read] Let $K$ have characteristic zero, $G$ be finite, and $L=\overline K$ with inclusion $\iota:K\hookrightarrow L$. A function $\chi:G\to K$ satisfies `Formalism.L2.DIV.IsAbsIrrChar` if there exist a natural number $d$ and an irreducible $L$-representation $\rho$ on $L^d$ such that $\operatorname{tr}\rho(g)=\iota(\chi(g))$ for every $g$. In particular $d>0$ and $\chi(1)=d$ in $K$, by the trace of the identity and injectivity. For a subgroup $P\le G$ and $\psi:P\to K^\times$, write $[g]$ for the group basis in $K[G]$, and put
$$
 z_\chi=\frac{d}{|G|}\sum_{y\in G}\chi(y^{-1})[y],\qquad
 p_\psi=\frac{1}{|P|}\sum_{h\in P}\psi(h)^{-1}[h],\qquad
 f=z_\chi p_\psi.
$$
The first two elements are `chiIdem` and `lvlIdem` (`GoodPartHermitianSpec.lean:17–30`). The second is the level idempotent of §13.4.9.6. The first is central because the witness gives a class function and $\iota$ is injective. Below we use both the split-block interpretation of $z_\chi$ and the coefficient formula that the Lean proof actually computes.

**Lemma 13.4.9.7.5 (Two trace identities from the witness).** [Lean, read] For an absolute character witness as above, the following identities hold in $K$ for all $a,b\in G$.
$$
\begin{aligned}
 d\sum_{x\in G}\chi(a x b x^{-1})&=|G|\chi(a)\chi(b),\\
 d\sum_{y\in G}\chi(y^{-1})\chi(yb)&=|G|\chi(b).
\end{aligned}
$$

*Proof.* Over $L$, every endomorphism commuting with $\rho$ is scalar. Indeed a commuting operator has an eigenvalue in $L$, and its corresponding nonzero eigenspace is $G$-stable, so it is the entire space. The character pairing
$$
 \langle\alpha,\beta\rangle=\frac{1}{|G|}\sum_{g\in G}\alpha(g)\beta(g^{-1})
$$
of the characters of $W$ and $V$ gives $\dim\operatorname{Hom}_G(V,W)$. The group acts on $\operatorname{Hom}(V,W)$ by $T\mapsto \sigma(g)T\rho(g)^{-1}$. Its character is the product of the two indicated traces, by the tensor description $W\otimes V^\vee$. The averaging projector has image the intertwiners, and its trace gives their dimension. The identity is valid over a characteristic-zero base field and remains valid after mapping its scalars to an extension. Applying it over $L$ to the witness paired with itself gives $\sum_y\chi(y^{-1})\chi(y)=|G|$ after injectivity. In A2 the scalar-commutant dimension is first obtained from `pair_self_of_isIrrChar_algClosed` and `pair_character_eq_finrank`, which use the same Schur and invariant-averaging ingredients.

The operator $T_b=\sum_x\rho(x)\rho(b)\rho(x)^{-1}$ commutes with $\rho(G)$ by reindexing and has trace $|G|\iota(\chi(b))$. Every commuting operator $T$ satisfies $dT=(\operatorname{tr}T)I$. Apply this to $T_b$, multiply by $\rho(a)$ and take traces for the first identity. The operator $Z=\sum_y\iota(\chi(y^{-1}))\rho(y)$ commutes by conjugacy invariance of the coefficients and has trace $|G|$ by the self-pairing. Apply the same scalar equality, multiply by $\rho(b)$ and take traces for the second identity. These computations give the identities over $K$ by injectivity. They are the conjugation and convolution helpers of `ExistsRepRealisingCharOfMultiplicityOne.lean:29–102`. $\square$

**Theorem 13.4.9.7.6 (Conditional realization over the original field).** [Lean, read] Let $K$ be any characteristic-zero field, $G$ a finite group, and $\chi:G\to K$ satisfy `IsAbsIrrChar`. Let $P\le G$ and $\psi:P\to K^\times$ be a homomorphism. Suppose
$$
 \sum_{h\in P}\chi(h)\psi(h)^{-1}=|P|\quad\text{in }K.
$$
Then there are $n>0$ and a representation $\tau$ on $K^{\operatorname{Fin}(n)}$, the coordinate space of functions $\operatorname{Fin}(n)\to K$, with $\operatorname{tr}\tau(g)=\chi(g)$ for every $g$ and with surjective $K$-algebra map $K[G]\to\operatorname{End}_K(K^{\operatorname{Fin}(n)})$ extending $\tau$. In fact $n=\chi(1)$ as an equality in $K$, and one can take coordinates on the left ideal $K[G]f$ of Definition 13.4.9.7.4. This is the conclusion of `GlobalTheory.MultOneRealised.exists_rep_of_mult_one` at line 121, exported by `GlobalTheory.T.exists_rep_realising_char_of_multiplicity_one`.

*Proof.* **The idempotent in the original algebra.** Put $N=|G|$, $M=|P|$, $A_0=d/(NM)$ and $w(h)=\psi(h)^{-1}$. The coefficient of $[g]$ in $z_\chi p_\psi$ is
$$
 c(g)=A_0\sum_{h\in P}w(h)\chi(hg^{-1}),
$$
since the term $[y][h]=[g]$ requires $y=gh^{-1}$. This is the actual coefficient used to define $f$ at lines 173–176. To see the source calculation of idempotence, the inner sum in the coefficient of $f^2$ is
$$
 \sum_{y\in G}\chi(hy^{-1})\chi\bigl(k(y^{-1}g)^{-1}\bigr)
 =\sum_{u\in G}\chi(u^{-1})\chi(uhkg^{-1})
 =\frac{N}{d}\chi(hkg^{-1}).
$$
Here $u=yh^{-1}$, and cyclic invariance of the trace moves the last factor $y$ in $kg^{-1}y$ to the front. The last equality is the second identity of Lemma 13.4.9.7.5. Therefore the coefficient is $A_0^2(N/d)\sum_{h,k\in P}w(h)w(k)\chi(hkg^{-1})$. For fixed $h$, reindex by $m=hk$ and use $w(h)w(k)=w(m)$. The factor $M$ from summing over $h$ gives $A_0^2(N/d)M=A_0$. This proves $f^2=f$ without using the multiplicity-one equality. A2 performs the coefficient comparison after the embedding and pulls it back by injectivity (lines 188–229).

**The same image has trace $\chi$ over $K$.** Left multiplication by $[t]$ is the regular action $L_t$. Right multiplication $R_f:x\mapsto xf$ commutes with it by associativity. Thus $W=K[G]f$ is a $G$-stable direct summand of the regular module with complement $\ker R_f$. On $W$ the projector is the identity and on its kernel it is zero. Consequently $\operatorname{tr}_W(L_t|_W)=\operatorname{tr}_{K[G]}(L_tR_f)$. In the group basis the diagonal coefficient at $[x]$ is $c(x^{-1}t^{-1}x)$, since $txg=x$ precisely for $g=x^{-1}t^{-1}x$. Hence
$$
\begin{aligned}
 \operatorname{tr}_{K[G]}(L_tR_f)
 &= A_0\sum_{h\in P}w(h)\sum_{x\in G}\chi(hx^{-1}tx)\\
 &= A_0\frac{N}{d}\chi(t)\sum_{h\in P}w(h)\chi(h)
 = \chi(t).
\end{aligned}
$$
The second equality uses the first trace identity and reindexing by $x^{-1}$. The last uses the assumed equality in $K$. In particular the dimension of this $K$-space is exactly $d$, since at $t=1$ its trace is its dimension and natural-number casts are injective. In Lean the coefficient trace is at lines 106–116 and the sum evaluation at 230–250. The image and its coordinate representation are obtained at 251–266 through `isChar_trace_mul_idempotent`. That helper restricts $\rho(t)e$ to $\operatorname{im}e$ for a commuting projector $e$. Its image lies there and $e$ fixes the image, so the restriction is exactly the action on the subrepresentation. The basis transport in `isChar_and_isIrrChar_of_rep` uses `Module.finBasis` and sends each operator to its conjugate by the coordinate isomorphism. Trace is preserved and the underlying module is the same image.

**What scalar extension does to this image.** Over $L$, Maschke's theorem and the split matrix decomposition give one block $\operatorname{End}_L(U)$ for each irreducible $U$. The element $z_\chi$ acts as identity in the block of $\rho$ and as zero in every other block. To see this, its action on each $U$ is scalar by centrality and Schur's lemma. The scalar can be read from its trace $d\langle\chi_U,\iota\chi\rangle$, which is $d$ on the block of $\rho$ and zero otherwise by the intertwiner pairing. In the $\rho$ block, $p_\psi$ acts by the inverse-weighted projector onto the $\iota\psi$-eigenspace. Its trace, hence its rank, is one by the assumed equality and the criterion of §13.4.9.6. Because $R_f$ splits over $K$, extending the direct sum of image and kernel gives $L\otimes_K W=L[G]f_L$, where $f_L$ is the same element with its coefficients mapped to $L$. In the selected block let $q=\rho(p_\psi)$ and $E=\operatorname{im}q$. The left ideal $\operatorname{End}_L(L^d)q$ identifies with $\operatorname{Hom}_L(E,L^d)$ by restriction to $E$, with inverse $B\mapsto Bq$. Left multiplication acts on the target $L^d$. Since $\dim_L E=1$, the left ideal contains exactly one copy of $\rho$. The rank-one assertion concerns $q$ in the matrix block, while the right multiplication projector has rank $d$ on the regular module.

**Why the original action is onto.** Give $W$ its coordinates using the aforementioned basis. The intertwiner pairing applied to $\tau$ over $K$, with values mapped to $L$, has self-pairing one because the trace is exactly $\chi$. Thus $\dim_K\operatorname{End}_{K[G]}W=1$, as in lines 267–274. The identity spans this commutant, so every $K$-linear endomorphism of $W$ is also linear over the commutant. Since $W$ is finite-dimensional over $K$, it is finite over its commutant, and it is semisimple as a $K[G]$-module by Maschke. The finite form of Jacobson density then represents every endomorphism of $W$ over the commutant by a single element of $K[G]$. In the density proof, for a finite list of vectors regard that list as a point of a finite tuple module. Project equivariantly onto the cyclic submodule generated by the tuple, using semisimplicity. The projection is a matrix of commutant operators. Acting by the proposed endomorphism coordinatewise commutes with that projection, so the image of the tuple lies in the cyclic submodule. One group-algebra element therefore acts as prescribed on the list. Choose a spanning list over the commutant to obtain equality everywhere. The A2 helper `asAlgebraHom_surjective_of_finrank_intertwiningMap_eq_one` uses this Mathlib density theorem and rules out the zero space because it would have a zero-dimensional commutant. The final lines 275–280 give surjectivity and positive coordinate dimension. $\square$

**Remark 13.4.9.7.7 (The Schur index and the direct supply to `exists_goodSet`).** [Expository] The $K$-block $K[G]z_\chi$ becomes the single matrix block $M_d(L)$. It is central simple over $K$: a proper nonzero two-sided ideal would stay proper and nonzero over $L$, and the center is one-dimensional because it is defined by the linear equations of commutation and has that dimension over $L$. Before the level hypothesis, this block may have a division-algebra factor. Under the hypothesis, its action on $K[G]f$ is surjective onto $M_d(K)$, and it has dimension $d^2$ by scalar extension. Thus this action is an isomorphism. Equivalently the Schur index, the square root of the dimension of the central division algebra in its matrix description, is one. The quaternion calculation shows why the central idempotent alone can leave a larger module. The classical block and Schur-index conventions are in Serre, §2.6 Theorem 8 (printed p. 21) and §12.2 (pp. 92–94). The proof above follows the A2 coefficient and trace calculation. [Serre’s text](https://math.mcgill.ca/darmon/courses/23-24/algebra4/Serre.pdf)

[Lean, read] In `GlobalTheory.GoodSetOfChars.exists_goodSet` (`ExistsGoodSet.lean:20–53`), the inputs are a finite set $X$ of functions $G\to K$, a witness of `IsAbsIrrChar` for each member, and **one** original pair `P0` with subgroup `P0.H` and character `P0.chi`. Its sum premise is for every $\chi\in X$ on that pair. Line 29 calls the exported theorem for each $s\in X$ with these very arguments. Lines 30–43 keep the index type $X$, choose the original-field coordinate representations, use $n_s>0$ for nontriviality, use surjectivity for the field `irr`, and use equality of trace functions for injectivity and for the membership equivalence. Lines 44–48 apply the earlier trace-to-rank criterion on the same pair and identify `lvlIdem` with `eps`, yielding `M1 T P0`. Lines 49–53 use the trace at the identity for the dimension factor in each `eS` and obtain `eG T = idemOf X` by summing the character idempotents. The original-field `GoodSet`, its rank-one statement and its aggregate idempotent identity are the direct outputs of this call. One can see the preceding handoff in `PassIn3OfRows.lean:21–30`. The separate absolute-character premise there is `hOk.ok2.irr`, and `typeSum_base_eq_card` supplies the sum for the same family `A3.A.X` and base pair `(F.P0, F.ψ0)`. The application calls `exists_goodFamily_given_characters_multiplicityOne`, whose producer calls `exists_goodSet` on that data at `ExistsGoodFamilyGivenCharactersMultiplicityOne.lean:75`. Its immediate packaging uses the same spaces and actions and carries the same rank-one statement to `IndefiniteEpsilonOperator.M1`.

**Reading notes.** The pinned Alpöge–Claude A2 archive has SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Local author-level R3 covers the realization body, the named trace, pairing and surjectivity helpers and the direct consumer. The split-block interpretation is classical exposition of the same image. The Whittaker and level-transport inputs retain their prior scope. Same-source initial review, different-source adjudication and a fresh Lean kernel replay for this realization reading are [Open]. [Source ledger](../sources/SOURCES.md#chapter-13-multiplicity-one-realization)

The three family conversions are proved in [§13.4.9.8](#13498-from-a-surjective-action-to-the-same-goodfamily).

### 13.4.9.8 From a surjective action to the same GoodFamily

[§13.4.9.7](#13497-realizing-a-character-over-its-coefficient-field-from-one-line) ends with representations over the original field $K$. Their group-algebra actions are onto, their traces give the required character set, and each has a one-dimensional cut at the original pair $(P_0,\psi_0)$. The next consumer asks about stable subspaces, scalar self-intertwiners and the rank of an operator written as a sum over $P_0$. A group-algebra preimage of a rank-one map lets the action send a chosen nonzero vector anywhere. A self-intertwiner must commute with every endomorphism. And the two descriptions of the level cut agree on each term. Together these facts let us use the same spaces and actions in the next assembly.

#### Two representations at one level

**Example 13.4.9.8.1 (A plane and its reflection line).** [Expository] Let $K=\mathbb Q(\zeta)$ with $\zeta^2+\zeta+1=0$, and let $G=D_8\times C_3$. Use $r,s$ for the dihedral generators, with $r^4=s^2=1$ and $srs=r^{-1}$, and $z$ for the central generator of order three. Use one pair $P_0=\langle s,z\rangle$ and $\psi_0(s^a z^j)=\zeta^j$. On $K^2$ put
$$
 R=\tau_2(r)=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
 \qquad S=\tau_2(s)=\begin{pmatrix}1&0\\0&-1\end{pmatrix},
 \qquad \tau_2(z)=\zeta I.
$$
Indeed $R^2=-I$, $S^2=I$ and $SRS=-R=R^{-1}$, while $\zeta I$ is central and has order three. Write $[g]$ for a group-algebra basis element and $E_{ij}$ for a matrix unit. The four elements
$$
 a_{11}=\frac{[1]+[s]}2,\qquad a_{22}=\frac{[1]-[s]}2,\qquad
 a_{21}=[r]a_{11},\qquad a_{12}=-[r]a_{22}
$$
act as $E_{11},E_{22},E_{21},E_{12}$, respectively. Their linear span maps onto $M_2(K)$. For instance, take $w=e_1+e_2$, $v=e_1+2e_2$ and $\phi(x_1,x_2)=x_1$. The rank-one map $x\mapsto\phi(x)v$ has matrix $E_{11}+2E_{21}$ and preimage $a_{11}+2a_{21}$. It takes $w$ to $v$. For arbitrary nonzero $w=w_1e_1+w_2e_2$, choose $w_i\ne0$. The map $\sum_k v_k w_i^{-1}E_{ki}$ takes $w$ to $v$ for every $v$. Hence a stable subspace containing $w$ is the whole space. Also, a map commuting with $S$ is diagonal, since $1$ and $-1$ are distinct. Commuting with $R$ forces the two diagonal entries to agree, so the commutant is $KI$. The matrix-unit argument remains valid over the algebraic closure and gives an irreducible coordinate witness there for the trace $\chi_2$.

In the group-algebra definition the only nonzero terms are the six elements $s^a z^j$ for $a=0,1$ and $j=0,1,2$. Each coefficient before division by six is $\zeta^{-j}$. In the operator definition the same coefficient comes from $\psi_0((s^a z^j)^{-1})$. Thus both actions of the level cut are
$$
 \frac16\sum_{a=0}^1\sum_{j=0}^2\zeta^{-j}\zeta^j S^a
 =\frac{I+S}{2}=E_{11}.
$$
Both ranges are $Ke_1$, of rank one. The inverse-weighted trace uses $\chi_2(s^a z^j)=\zeta^j\operatorname{tr}(S^a)$, with traces $2,0$ for $a=0,1$. It sums to $3(2+0)=6$. The inverse matters here. With forward weights the factor $\sum_{j=0}^2\zeta^{2j}$ is zero, so that sum of operators would be zero.

**Example 13.4.9.8.2 (A nontrivial line with the same twist).** [Expository] Keep $K,G,P_0,\psi_0$ exactly as above. On $K$ define $\tau_1(r)=\tau_1(s)=1$ and $\tau_1(z)=\zeta$. The group-algebra action is the linear functional on coefficients $\sum_{i,a,j}c_{i,a,j}[r^i s^a z^j]\mapsto\sum_{i,a,j}c_{i,a,j}\zeta^j$, acting by multiplication. It hits every scalar via $c[1]$, so its image is $\operatorname{End}_K(K)$. Take $w=2$, $v=3$ and $\phi(x)=x$. The normalized rank-one map $x\mapsto(\phi(w))^{-1}\phi(x)v=3x/2$ has preimage $(3/2)[1]$ and sends $2$ to $3$. Every self-intertwiner is multiplication by its value at $1$, and a stable subspace is either $0$ or $K$. The line stays irreducible over the algebraic closure. At level $P_0$ both sums are $(1/6)\sum_{a,j}\zeta^{-j}\zeta^j=1$ times the identity, of rank one. The inverse-weighted trace sum is therefore $6$. With forward weights the operator is zero here as well.

Take $X=\{\chi_1,\chi_2\}$ with $\chi_i=\operatorname{tr}\tau_i$. The traces at $1$ are $1$ and $2$, so the character map is injective. These explicit spaces, indexed by their characters, give a `GoodSet` with the original `M1`. The calculation also verifies all the target family properties on these very spaces. It gives two different ambient dimensions with a one-dimensional cut in each.

#### Definitions and the three conversions

**Definition 13.4.9.8.3 (The two family interfaces).** For a representation $\tau$ on a $K$-space $W$, let $A_\tau:K[G]\to\operatorname{End}_K(W)$ be the $K$-algebra map extending $[g]\mapsto\tau(g)$. The source `PrimeDegreeVariant.GoodSet` consists of a finite decidable index type `T.S`, nonzero finite-dimensional $K$-spaces $T.W(s)$ and actions $\tau_s=T.\mathrm{tau}(s)$. Its field `irr` asserts that every $A_{\tau_s}$ is surjective. Its field `inj` asserts that the functions $\chi_s(g)=\operatorname{tr}\tau_s(g)$ determine $s$. The target property `TransferLatticeStatement.IsGood` for a family on given spaces has four clauses. Each space is nonzero. Each $G$-stable subspace of $W_s$ is $0$ or $W_s$. Each linear self-intertwiner of $\tau_s$ equals $cI_{W_s}$ for some $c\in K$. Finally equality of trace functions implies equality of indices. Here a self-intertwiner $f$ satisfies $f\tau_s(g)=\tau_s(g)f$ for every $g$.

For the level pair use $H\le G$ and $\psi:H\to K^\times$. The two records `PrimeDegreeVariant.Pair K G` and `IndefiniteEpsilonOperator.Pair G K` store the same subgroup and unit-valued homomorphism. Write $\widetilde h\in G$ for the element underlying $h\in H$. With $d_H=|H|$ viewed in $K$, the two definitions are
$$
\begin{aligned}
 \varepsilon(H,\psi)&=d_H^{-1}\sum_{x\in G}
 \begin{cases}
   \psi(\widehat x)^{-1}[x],&x\in H,\\
   0,&x\notin H,
 \end{cases}\\
 \operatorname{epOp}(\tau,(H,\psi))&=
 d_H^{-1}\sum_{h\in H}\psi(h^{-1})\,\tau(\widetilde h).
\end{aligned}
$$
Here $\widehat x$ is $x$ considered as an element of $H$ in the first branch, and unit coefficients are viewed as scalars. The archive uses the cardinality $\operatorname{Nat.card}(H)$ on both sides. The source `nS T (H,ψ) s` is $\dim_K\operatorname{im} A_{\tau_s}(\varepsilon(H,\psi))$. The target `epSp` is the range of `epOp`, and `nOf` is its $K$-dimension. The respective versions of `M1` require $n_S=1$ or $n_{\rm Of}=1$ for every $s$ at the given pair. These definitions use the field-valued twist for `IndefiniteEpsilonOperator.M1`. `TransferLatticeStatement` also has an integral-unit `M1`, with its own `epP` and `nS`.

**Lemma 13.4.9.8.4 (From group elements to the algebra action).** [Lean, read] Let $K$ be a field and $G$ any group. If a subspace $U\le W$ is stable under all $\tau(g)$, then $A_\tau(a)U\subseteq U$ for each $a\in K[G]$. If a linear $f$ commutes with all $\tau(g)$, then $f$ commutes with each $A_\tau(a)$.

*Proof.* A group-algebra element is a finite linear combination of basis elements, even for infinite $G$. On $[g]$ the assertions are the given stability and commutation. For a sum the endomorphisms add, and stability is preserved because $U$ is a subspace. Commutation is additive by distributivity of composition. For a scalar multiple the endomorphism is multiplied by that scalar, which preserves stability and commutation because the maps are $K$-linear. These are the three induction clauses in `asAlg_mem` and `asAlg_comm` at lines 31–43 of the producer. $\square$

**Lemma 13.4.9.8.5 (Surjectivity forces irreducibility and a scalar commutant).** [Lean, read] Under the hypotheses of the previous lemma, assume $A_\tau$ is onto. Every stable subspace is $0$ or $W$, and every linear self-intertwiner equals $cI_W$ for some $c\in K$.

*Proof of `irr_of_surj`.* Let $U$ be stable. If $U\ne0$, choose a nonzero $w\in U$. Choose $\phi\in W^\vee$ with $\phi(w)\ne0$. One can extend $w$ to a basis and use its coordinate functional. For every $v\in W$ the linear map
$$
 B_v:x\longmapsto \phi(w)^{-1}\phi(x)\,v
$$
sends $w$ to $v$. Its image is $Kv$, with rank one for $v\ne0$. Surjectivity supplies $a_v$ with $A_\tau(a_v)=B_v$. By Lemma 13.4.9.8.4 the image of $w$ under this action belongs to $U$. Hence $v\in U$ for all $v$, giving $U=W$. The source uses `Module.forall_dual_apply_eq_zero_iff` and the rank-one map `φ.smulRight v` scaled by $(\phi(w))^{-1}$. [Pinned Mathlib dual separation](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Dual/Lemmas.lean#L196-L210)

*Proof of `scalar_of_surj`.* Algebra-action commutation from Lemma 13.4.9.8.4 and surjectivity put $f$ in the center of $\operatorname{End}_K(W)$. In finite positive dimension this is the center of the full matrix algebra. In a basis $(e_i)$, commutation with $E_{ii}$ implies $f(e_i)\in Ke_i$, so $f(e_i)=c_i e_i$. Applying $fE_{ij}=E_{ij}f$ to $e_j$ gives $c_i e_i=c_j e_i$, so the diagonal entries all coincide. Conversely scalar maps commute with all linear maps. The basis argument also works for an arbitrary nonzero vector space, with $E_{ij}:x\mapsto e_j^\vee(x)e_i$ and finite support for each vector. On the zero space the unique endomorphism is $0I_W$. The Lean proof calls `Module.End.mem_center_iff`. Its Mathlib proof picks one basis vector $e_i$ and commutes $f$ with $x\mapsto e_i^\vee(x)v$ for every $v$. Evaluation at $e_i$ gives $f(v)=e_i^\vee(f(e_i))v$. $\square$ [Pinned Mathlib center proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/FreeModule/Basic.lean#L192-L204)

The source lemmas at lines 45–61 and 63–71 work over every field, with arbitrary group and vector-space dimension. Nonzero dimension enters the family through `T.ntW`, so the stable-subspace conclusion there is irreducibility. Scalar uniqueness likewise holds on a nonzero space. For comparison, Serre’s complex version of Schur’s lemma extracts a scalar from an eigenvalue of the self-intertwiner. Here the full endomorphism action supplies the stronger commutation premise over the given field. The dual-coordinate calculation is the one in Axler’s Proposition 3.114. [Serre, §2.2 Proposition 4, printed p. 13](https://math.mcgill.ca/darmon/courses/23-24/algebra4/Serre.pdf) · [Axler, 4th ed., §3F, printed p. 106](https://linear.axler.net/LADR4e.pdf)

**Lemma 13.4.9.8.6 (Equality of the level operators on each original space).** [Lean, read] For any field $K$, finite $G$, `GoodSet` $T$, original pair $(H,\psi)$ and $s\in T.S$, one has
$$
 \operatorname{epOp}(\tau_s,(H,\psi))=A_{\tau_s}(\varepsilon(H,\psi)).
$$
Consequently `nOf (T.tau s) ⟨H, ψ⟩ = nS T ⟨H, ψ⟩ s`.

*Proof.* Apply $A_{\tau_s}$ to the definition of $\varepsilon$. It preserves scalar multiplication and finite sums, so $d_H^{-1}$ remains the same scalar in front of the sum. For $x\notin H$ the summand is zero and stays zero. The inclusion $H\hookrightarrow G$ enumerates the remaining terms exactly once. In Lean its image finset is built by mapping the full subtype finset into the full group finset. `Finset.sum_subset` drops the zeros, and `Finset.sum_map` returns the sum over the subtype. For the term at $h\in H$, $A_{\tau_s}([\widetilde h])=\tau_s(\widetilde h)$ and the coefficient from $\varepsilon$ is $\psi(h)^{-1}$. The coefficient in `epOp` is $\psi(h^{-1})$. Since $\psi$ is a homomorphism into units, $\psi(h^{-1})=\psi(h)^{-1}$ in $K^\times$ and the coerced scalars agree. This compares the sums term by term with the same denominator, representation and subgroup element. Equality of the linear maps gives equality of their ranges inside $T.W(s)$, hence equality of dimensions and transfer of `M1` on that index. This is `nOf_eq_nS` at lines 12–27. $\square$

If $d_H$ is zero in positive characteristic, Lean’s totalized inverse gives zero for both operators, and the equality still holds. When $d_H$ is a unit, the common average is the projection onto $\{v:\tau_s(h)v=\psi(h)v\text{ for all }h\in H\}$ by the inverse-twist calculation of [§13.4.9.6](#13496-from-whittaker-dimension-to-the-twisted-base-level-sum). The characteristic-zero finite-group setting of the assembly supplies both the relevant cardinality inverses and the trace-to-natural-rank interpretation used upstream. The equality itself uses the definitions alone. Serre’s Theorem 8 gives the classical character-weighted projection over $\mathbb C$. Here the average is on the subgroup, with its one-dimensional character, and we compare two definitions over $K$. [Serre, §2.6, printed p. 21](https://math.mcgill.ca/darmon/courses/23-24/algebra4/Serre.pdf)

#### What fails without surjectivity

**Example 13.4.9.8.7 (One cut line in a reducible space).** [Expository] Keep the same field, group and pair as in the two examples. On $W=K^2$ let $\sigma(r)=\sigma(s)=I$ and $\sigma(z)=\operatorname{diag}(\zeta,\zeta^2)$. These operators satisfy the group relations. The image is the diagonal algebra. Every group element acts diagonally, and $I$ and $\sigma(z)$ span the diagonals since $\zeta\ne\zeta^2$. The commutant is exactly the diagonal algebra as well, by the two distinct eigenvalues of $\sigma(z)$. In particular $E_{11}$ is a nonscalar self-intertwiner. The proper subspace $Ke_1$ is stable. The rank-one map $E_{21}$ sends $e_1$ to $e_2$ and lies outside the image.

The singleton index set is finite and decidable, $W$ is a nonzero finite-dimensional $K$-space, and the trace map from the index set is injective. Put $X=\{\operatorname{tr}\sigma\}$ for the exact character-image equivalence. On this same index and pair both level operators give
$$
 \frac16\sum_{a=0}^1\sum_{j=0}^2
 \operatorname{diag}(1,\zeta^j)=\operatorname{diag}(1,0).
$$
Both ranges have rank one, and the inverse-weighted trace sum is $6$. Thus all the remaining local family data, including the same base-level `M1`, hold after deleting the surjectivity field. The stable-subspace and scalar clauses fail. This is a deletion from the conversion input. The trace here equals the sum of two distinct linear characters and fails the separate absolute-character hypothesis of the upstream theorem. In fact any coordinate witness over the closure would have dimension two by the trace at $1$. The traces at $r$ and $s$ are both $2$, so both operators would be identities. Their orders divide four and two, respectively, and each is diagonalizable in characteristic zero. Two eigenvalues of modulus one sum to $2$ only when both are $1$, as seen by viewing the roots of unity in $\mathbb C$. The witness would therefore factor through $C_3$, whose generator has an eigenline over the closure.

#### Conditional assembly and its consumer

**Theorem 13.4.9.8.8 (GoodFamily at the given base level).** [Lean, read] Let $K$ be any characteristic-zero field and $G$ a finite group. Let $X$ be a finite set of functions $G\to K$. Assume each $\chi\in X$ has `IsAbsIrrChar`, meaning that there is an irreducible coordinate representation over the algebraic closure of $K$ whose trace is the image of $\chi$. Fix one subgroup $P_0\le G$ and one homomorphism $\psi_0:P_0\to K^\times$. Assume that for every $\chi\in X$,
$$
 \sum_{h\in P_0}\chi(\widetilde h)\psi_0(h)^{-1}=|P_0| \quad\text{in }K .
$$
Then there exist a finite index set $S$, finite-dimensional $K$-spaces $W_s$ and representations $\tau_s$ on them such that the family satisfies all four clauses of `IsGood` and
$$
 \forall \chi:G\to K,\quad
 \bigl(\chi\in X\ \Longleftrightarrow\ \exists s\in S,\ \operatorname{tr}\tau_s(-)=\chi\bigr).
$$
The family satisfies $n_{\rm Of}(\tau_s,(P_0,\psi_0))=1$ for every $s\in S$. The empty family is allowed when $X$ is empty. The assembly can take exactly the index type, spaces and representations of the original `GoodSet` returned by `exists_goodSet` for these inputs.

*Proof.* Invoke [§13.4.9.7](#13497-realizing-a-character-over-its-coefficient-field-from-one-line), in the form `GlobalTheory.GoodSetOfChars.exists_goodSet`, on $X$ and the original pair. It supplies $T$, the trace-membership equivalence, the source `M1 T ⟨P0, ψ0⟩` and the aggregate algebra idempotent identity. The first three are the inputs used here. Choose $S=T.S$, $W_s=T.W(s)$ and $\tau_s=T.\mathrm{tau}(s)$, with the given group, module and finite-dimensional structures. Nontriviality comes from `T.ntW`. Apply `irr_of_surj` and `scalar_of_surj` to `T.irr s` for the second and third clauses. The trace function `TransferLatticeStatement.charOf` is definitionally the trace used by `T.inj`, so that field supplies the fourth clause.

For each $\chi\in X$, the old equivalence gives an $s$ with $\chi=\operatorname{tr}\tau_s(-)$, and symmetry gives the requested orientation. Conversely a family trace belongs to $X$ by the reverse implication of the old equivalence applied to that very index. For each $s$, Lemma 13.4.9.8.6 identifies the new rank with the old rank, which equals one by the original `M1`. These are the two directions and final rewrite at lines 82–87. The exported Statement at lines 7–8 forwards `GlobalTheory.GoodFamilyOfChars.exists_goodFamily` to `GlobalTheory.T.exists_goodFamily_given_characters_multiplicityOne`. $\square$

**Remark 13.4.9.8.9 (The direct return to the row-side package).** [Lean, read] `GlobalTheory.passIn3_of_rows` uses the field `D.what₂.LL`, the set `A3.A.X` and the pair `(F.P0, F.ψ0)`. At `PassIn3OfRows.lean:23`, `hOk.ok2.irr` supplies the absolute-character witnesses. At lines 27–28 the separately supplied `typeSum_base_eq_card` gives the inverse-weighted sums at that pair. Lines 29–30 unpack the Statement. Lines 33–34 use its very same $S,W_s,\tau_s$ and install `hgood`, `hchars` and `hm1` in the `isGood`, `chars` and `m1` fields of `CxPassIn3` (`NearConstantMultiplicities.lean:25–29`). The later `ColumnMultSum.columnMult` and `multiplicity_linearCharacter_eq_characterSum` calls at lines 32 and 38 supply the separate rank comparison at $(F.P1,F.\psi_1)$. The row test `ratMuP_of_rowTest` and those later supplies retain their named hypotheses.

**Reading notes.** This is a local author-level R3 reading of the Alpöge–Claude A2 proof, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The proofs of the three conversions and the examples explain the pinned declarations. The earlier realization and Whittaker inputs retain their existing review scopes. Same-source initial review, different-source adjudication and fresh Lean kernel replay for this subsection are [Open]. [Declaration ledger](../sources/SOURCES.md#chapter-13-good-family-conversion)

### 13.4.10 From a norm-one virtual character to a positive irreducible character

> **Reading levels.** `R3` / [Lean, read] for the last steps of `CuspGL.isChar_psi_rootSum_of_regular`
> (`IsCharacterCuspidalRootSumRegular.lean:119–184`), the simplicity branch of `ParamLabel.isCusp_psi`
> (`GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:22–38`), the degree step of `exists_cusp_of_regular`
> (`ExistsCuspidalCharacterOfRegularCharacterGLn.lean:137–142`), and the production proofs of (I2)
> `CuspGL.psi_one` and of (I8) `BI.irr_of_norm_one`, `CuspGL.star_virt_eq_inv` and `CuspGL.extZero_spec`,
> down to the interfaces listed in Table 13.4.10. The deeper inputs named in the last rows of that table are
> `R2` / [Lean]. The inputs (I1), (I3)–(I7) and (I9) are used at the reading levels recorded in
> §§13.4.5–13.4.9 and are not reopened here. Paths are relative to `lean/` in the pinned `lean.tar.gz`
> (SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`). Mathlib paths are at commit
> `0df444a360eaa60ab8c11dca51a86af692955474`.

**Motivation.** Let $F=\mathbb F_q$, $d>0$ and $G=\mathrm{GL}_d(F)$. For a regular exponent $k$ write
$\psi_k(x)=\psi_{s_k}(F^d,x)$ for the Möbius inverse of Definition 13.3. Steps 1 and 2 of Proposition 13.6
supply two facts. First, $\psi_k$ is an integer combination of irreducible characters, by (I6) and (I7)
(§§13.4.5 and 13.4.7). Second, $\sum_{x\in G}\lvert\psi_k(x)\rvert^2=\lvert G\rvert$, by (I3)–(I5) (§13.4.6).
The candidate $\psi_k$ has norm one as a virtual character. Its sign is positive in odd dimension and negative in even dimension. The archive uses three ingredients to certify the signed candidate.

1. *A lattice fact.* In the lattice $R(G)$ with its orthonormal basis of irreducible characters, a vector
   of length one is plus or minus a basis vector.
2. *A sign.* A genuine character takes the value $\dim V>0$ at the identity. So the sign is decided by
   $\psi_k(1)$. At the identity every subspace is invariant, and the recursion becomes a count over the
   whole subspace lattice.
3. *An interface.* `BI.IsChar` asks for a matrix representation $G\to\mathrm{GL}_n(\mathbb C)$ with the
   given trace, while `IsCusp` asks for a simple object of the category `FDRep ℂ G`. The archive passes
   from one to the other through Mathlib's norm criterion, which needs
   $\overline{\chi(x)}=\chi(x^{-1})$.

The two examples show each ingredient at work. They also show that the norm condition and the positivity of
the degree each do real work.

**Example 13.24 ($\mathrm{GL}_1(\mathbb F_q)$ and the empty case).** [Expository; the cases $q=2,3,5,7$ are
checked by `check_positive_sign.py`, see Table 13.4.10] Take $d=1$, so $G=F^\times$ and $V=F$. The only proper
subspace of $V$ is $0$, where the recursion gives $\psi(0,\cdot)=s_k(1)=0$. Hence for $x\in F^\times$
$$\psi_k(x)=s_k(X-x)-\psi(0,\cdot)=\theta_0(x)^k .$$
Since $x^{q-1}=1$, the value $\theta_0(x)$ is a $(q-1)$-st root of unity, and $\psi_k$ is the linear
character $x\mapsto\theta_0(x)^k$. Every exponent is regular, because the condition of Lemma 13.5(iv) is
empty when $d=1$.

- *Value at $1$.* Both subspaces are invariant under $1$, and $\psi_k(1)=s_k(X-1)-\psi(0,1)=1-0=1$. This
  is the empty product $\prod_{1\le i<1}(1-q^i)$ of (I2). The sign $(-1)^{d-1}$ is $+1$.
- *Norm.* $\sum_{x\in F^\times}\theta_0(x)^k\,\overline{\theta_0(x)^k}=q-1=\lvert G\rvert$, because
  $\lvert\theta_0(x)\rvert=1$.
- *Inverse and conjugate.* $\theta_0(x)\theta_0(x^{-1})=\theta_0(1)=1$ and $\lvert\theta_0(x)\rvert=1$ give
  $\overline{\theta_0(x)^k}=\theta_0(x^{-1})^k$. So Mathlib's sum $\sum_x\chi(x)\chi(x^{-1})$ is
  $\sum_x1=q-1$, and the one-dimensional representation $\rho_k(x)=(\theta_0(x)^k)$ gives a simple object
  $\mathrm{FDRep.of}\,\rho_k$.
- *Norm one leaves the sign open.* The function $-\psi_k$ also lies in $R(G)$ and has the same norm
  $q-1$. Its value at $1$ is $-1$, and no representation has dimension $-1$. Two candidates have norm
  one, and only the value at $1$ separates them.
- *The empty case $d=0$.* Here $V=0$ and $\mathrm{GL}_0(F)=\{1\}$, and $\psi(0,1)=s_k(1)=0$. The candidate
  is the zero function. Its norm is $0\ne1=\lvert\mathrm{GL}_0(F)\rvert$, and its value at $1$ is $0$, not
  the empty product $1$. This is why (I2) assumes $\dim V>0$, and why the consumer and `IsCusp` assume
  $d>0$.
- *Outside the group.* At the singular endomorphism $x=0$ of $V$ the recursion gives $\theta_0(0)^k$. This
  is $1$ for $k=0$, by Lean's convention $0^0=1$, and $0$ for $k>0$. The value never enters the argument
  below, which evaluates $\psi_k$ only at invertible arguments (Remark 13.4.10(2)).

**Example 13.25 ($\mathrm{GL}_2(\mathbb F_3)$ with a regular and a nonregular exponent).** [Expository;
every number below is checked in exact arithmetic in $\mathbb Q(\zeta_8)$ by `check_positive_sign.py`]
Keep the notation of Example 13.3: $q=3$, $\mathbb F_9=\mathbb F_3[\zeta]$ with $\zeta^2+\zeta+2=0$, and
$\theta_0(\zeta^n)=\omega^n$ with $\omega=e^{2\pi i/8}$. Then $\theta_0(1)=1$ and
$\theta_0(2)=\theta_0(\zeta^4)=-1$. The group has order $(9-1)(9-3)=48$.

*(a) The identity value by counting subspaces.* The space $V=\mathbb F_3^2$ has one zero subspace,
$(9-1)/(3-1)=4$ lines and one plane, all invariant under $1$. The recursion gives $\psi(0,1)=0$ and
$\psi(L,1)=s_k(X-1)-0=1$ on each line $L$, and then
$$\psi_k(1)=s_k\bigl((X-1)^2\bigr)-\bigl(\psi(0,1)+4\,\psi(L,1)\bigr)=2-4=-2=1-q .$$
In the notation of Lemma 13.26 this is $\sum_{W}\omega_3(\dim W)=0+4\cdot1+1\cdot(-2)=2=\dim V$. The
counts come from Lemma 13.26(1) with every factor displayed: $N_1\,(3-1)=9-1$ gives $N_1=4$, and
$N_2\,(9-1)(9-3)=(9-1)(9-3)$ gives $N_2=1$. The value $-2$ is the same for all $k$. With the sign,
$\tau_k(1)=(-1)^{2-1}(-2)=2=3-1>0$.

*(b) Values.* By the class computation of Example 13.3(2), $\tau_k=-\psi_k$ takes the following values. Here
$a\in\mathbb F_3^\times$, and an elliptic element has the roots $\zeta^j,\zeta^{3j}$ with $j\in\{1,2,5\}$.

| Type | Number of elements | Value of $\tau_k$ |
|---|---:|---|
| scalar $aI$ | $1+1$ | $2\theta_0(a)^k$ |
| one Jordan block, eigenvalue $a$ | $8+8$ | $-\theta_0(a)^k$ |
| $\mathrm{diag}(1,2)$ and its conjugates | $12$ | $0$ |
| elliptic, $j=1,2,5$ | $6+6+6$ | $-(\omega^{jk}+\omega^{3jk})$ |

The counts add up to $2+16+12+18=48$.

*(c) The regular exponent $k=1$.* Here $\omega+\omega^3=i\sqrt2$, $\omega^2+\omega^6=0$ and
$\omega^5+\omega^7=-i\sqrt2$. So $\tau_1$ takes the elliptic values $-i\sqrt2$, $0$ and $i\sqrt2$ for
$j=1,2,5$, and
$$\sum_{x\in G}\lvert\tau_1(x)\rvert^2=2\cdot4+16\cdot1+12\cdot0+6\,(2+0+2)=48 .$$
This agrees with the Gram count $m_{11}=\#\{i<2:3^i\equiv1\pmod 8\}=1$ of §13.4.6. The inverse of an
elliptic element of type $j=1$ has the roots $\zeta^{-1}=\zeta^7$ and $\zeta^{-3}=\zeta^5$, so it has type
$j=5$. Its value $i\sqrt2$ is the conjugate of $-i\sqrt2$, as Lemma 13.28 predicts, and Mathlib's sum
$\sum_x\tau_1(x)\tau_1(x^{-1})$ is also $48$. By Theorem 13.31, $\tau_1$ is an irreducible character of
degree $2$. The unsigned function $\psi_1=-\tau_1$ has norm one as well, but its value at $1$ is $-2$. Norm
one does not make $\psi_1$ a character. The sign $(-1)^{d-1}$, read off from the identity value, is needed.

*(d) The nonregular exponent $k=0$.* Now $\theta_0(a)^0=1$, and $\tau_0$ takes the values $2,-1,0,-2$ on the
four types. Thus
$$\sum_{x\in G}\lvert\tau_0(x)\rvert^2=2\cdot4+16\cdot1+12\cdot0+18\cdot4=96=2\cdot48,$$
in agreement with $m_{00}=2$. Let $\mathrm{St}(x)$ be the number of $x$-invariant lines minus one; its values
on the four types are $3,0,1,-1$. So $\tau_0=\mathrm{St}-1$. The function $\mathrm{St}$ is the permutation
character on the four lines minus the trivial character, with squared norm $(2\cdot9+0+12+18)/48=1$, so it
is irreducible. The coordinates of $\tau_0$ in the irreducible basis are $+1$ at $\mathrm{St}$ and $-1$ at the
trivial character. Their squares sum to $2$. So $\tau_0$ is a virtual character with positive degree $2$
that is not a character. Positivity of the degree without norm one does not suffice. The exponent $k=4$
behaves in the same way, with $\tau_4=(\mathrm{St}-1)\cdot(\mathrm{sgn}\circ\det)$ (Example 13.3(4)).

The example only fixes what the symbols mean. The general statements are proved below.

**Definition 13.6 (two character predicates, three pairings, and a zero extension).** Let $H$ be a finite
group.

1. *Coordinate characters* (`BI.IsChar`, `BI.IsIrrChar`, `BI.Virt`, `AbByPOfComm.lean:5–12`). A function
   $\chi:H\to\mathbb C$ is a *character* if $\chi(h)=\operatorname{tr}\rho(h)$ for some $n\ge0$ and some
   representation $\rho$ of $H$ on $\mathbb C^n$ (in Lean, `Representation ℂ H (Fin n → ℂ)`). It is an
   *irreducible character* if moreover $\rho$ is irreducible in Mathlib's sense
   `Representation.IsIrreducible`: the subrepresentations form a simple order, so $\mathbb C^n\ne0$ and no
   subrepresentation lies strictly between $0$ and $\mathbb C^n$ (`Mathlib/RepresentationTheory/Irreducible.lean:30–31`).
   $R(H)$ is the additive subgroup of $\mathbb C^H$ generated by the characters.
2. *Categorical irreducibility* (`GLq.IsIrr`, `LabelDatum.lean:19–20`). For $H=\mathrm{GL}_d(\mathbb F_g)$ the
   predicate `IsCusp` (`LabelDatum.lean:64–65`) asks instead for an object $V$ of `FDRep ℂ H` that is simple
   in the sense of `CategoryTheory.Simple` and has character $\chi$.
3. *Three pairings.* The Hermitian sum $\sum_h\varphi(h)\overline{\varphi'(h)}$ appears in (I8). Restricted
   to the units of $\operatorname{End}_F(F^d)$, it is the archive's `ipGL`
   (`InvariantSubspaceMobiusInverseRecEqOfFinrankLt.lean:83–84`). Mathlib's criterion uses the sum
   $\sum_h\chi(h)\chi(h^{-1})$. The archive's `BI.pair` is $\lvert H\rvert^{-1}\sum_ha(h)b(h^{-1})$
   (`AbByPOfComm.lean:21–22`). For virtual characters the three agree up to the factor
   $\lvert H\rvert$ once Lemma 13.28 is known.
4. *Zero extension* (`extZero`, `InvariantSubspaceMobiusInverseRecEqOfFinrankLt.lean:86–87`). For
   $\chi:\mathrm{GL}_d(F)\to\mathbb C$ and $g\in\operatorname{End}_F(F^d)$, the value $\mathrm{extZero}\,\chi\,g$
   is the sum of $\chi(x)$ over the matrices $x$ whose linear map $\iota x=\operatorname{toLin'}x$ is $g$.

**Lemma 13.26 (subspace count and a $q$-binomial identity).** [Lean, read] Let $F$ have $q$ elements, let
$\dim V=n$, and let $N_a$ be the number of $a$-dimensional subspaces of $V$. Put $\omega_q(0)=0$ and
$\omega_q(a)=\prod_{i=1}^{a-1}(1-q^i)$ for $a\ge1$.

1. For $0\le a\le n$, $N_a\prod_{i=0}^{a-1}(q^a-q^i)=\prod_{i=0}^{a-1}(q^n-q^i)$
   (`SubspaceNumber.card_subspaces_mul`, `CardSubspacesOfFinrankMulCardBases.lean:32–60`).
2. $\sum_{a=1}^{n}N_a\,\omega_q(a)=n$; equivalently $\sum_{W\le V}\omega_q(\dim W)=n$
   (`QBinomialSum.sum_gaussian_mul_prod`, `SumGaussianMulProd.lean:63–91`; `sum_oneValue_finrank`,
   `InvariantSubspaceMobiusInverseOneProdIco.lean:13–43`).

*Proof.* (1) Send a linearly independent $a$-tuple in $V$ to its span. The fibre over an $a$-dimensional $W$
is the set of linearly independent $a$-tuples in $W$, that is, of ordered bases of $W$ (`card_fibre`,
`:7–30`). Mathlib's `card_linearIndependent` (`Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Card.lean:39–41`)
counts $\prod_{i<a}(q^m-q^i)$ linearly independent $a$-tuples in a space of dimension $m\ge a$: the
$(i+1)$-st vector must avoid the $q^i$ vectors spanned by the first $i$. Use $m=a$ for each fibre and $m=n$
for the total.

(2) Put $A_{n,a}=\prod_{i<a}(q^n-q^i)$ and $D_a=A_{a,a}$. The factors of $D_a$ are $q^i(q^{a-i}-1)$ with
$q\ge2$, so $D_a\ne0$ (`den_ne`, `:15–21`; the input is $q^{j+1}-1\ne0$ for every $j$, `:66–71`). Write
$[n,a]=A_{n,a}/D_a$; by (1), $N_a=[n,a]$. Splitting off the factor $i=0$ and pulling $q$ out of the other
factors gives $A_{n+1,a+1}=(q^{n+1}-1)q^aA_{n,a}$ (`prod_succ_succ`, `:7–13`), and $A_{n,a+1}=A_{n,a}(q^n-q^a)$.
Hence
$$[n+1,a+1]=[n,a]\,\frac{q^{n+1}-1}{q^{a+1}-1},\qquad
[n,a]+q^{a+1}[n,a+1]=[n,a]\Bigl(1+\frac{q^{n+1}-q^{a+1}}{q^{a+1}-1}\Bigr)=[n+1,a+1].$$
Set $P_a=\prod_{i=1}^{a}(1-q^i)$, $c_n(a)=[n,a]P_a$ and $t_n(a)=[n,a+1]P_a$. The sum in (2) is
$S(n)=\sum_{a=0}^{n-1}t_n(a)$. Because $P_{a+1}=P_a(1-q^{a+1})$, the Pascal rule above becomes
$$t_{n+1}(a)=t_n(a)+c_n(a)-c_n(a+1)$$
(`key`, `:34–52`). Sum over $0\le a\le n$. The extra term $t_n(n)$ is zero, because $A_{n,n+1}$ contains
the factor $q^n-q^n$. The differences telescope to $c_n(0)-c_n(n+1)=1-0$. So $S(n+1)=S(n)+1$ with $S(0)=0$
(`sum_eq`, `:23–61`). Finally, the sum over all subspaces groups by dimension, and the term $a=0$ vanishes
because $\omega_q(0)=0$ (`sum_oneValue_finrank`, `InvariantSubspaceMobiusInverseOneProdIco.lean:13–43`). $\square$

**Lemma 13.27 (input (I2): the value at the identity).** [Lean, read] Let $s:F[X]\to\mathbb C$ satisfy
$s((X-1)^j)=j$ for all $j\ge0$. Then $\psi_s(V,1)=\omega_q(\dim V)$ for every finite-dimensional $V$
(`psi_one_eq_oneValue`, `InvariantSubspaceMobiusInverseOneProdIco.lean:45–72`). In particular, if
$\dim V=n>0$,
$$\psi_s(V,1)=\prod_{i=1}^{n-1}(1-q^i)=(-1)^{n-1}\prod_{i=1}^{n-1}(q^i-1),\qquad
(-1)^{n-1}\psi_s(V,1)=\prod_{i=1}^{n-1}(q^i-1)\ge1$$
(`psi_one`, `:74–77`; statement wrapper `T.invariantSubspaceMobiusInverse_one_prod_Ico`,
`InvariantSubspaceMobiusInverseOneProdIcoStatement.lean:6–7`). The hypothesis holds for $s=s_k$ by
Lemma 13.4(1). Additivity of $s$ is not used.

*Proof.* Use strong induction on $n=\dim V$. The characteristic polynomial of $1_V$ is $(X-1)^n$, so the
leading term of the recursion is $n$ (`:55–57`). Every subspace $W$ is invariant under $1$, the restriction
of $1_V$ to $W$ is $1_W$, and $\dim W<n$ when $W\ne V$ (`:58–65`). By `psi_eq` and the induction hypothesis,
$$\psi_s(V,1)=n-\sum_{W<V}\omega_q(\dim W).$$
By Lemma 13.26(2) the sum over all $W\le V$ is $n$, and its term $W=V$ is $\omega_q(n)$. So the displayed sum
is $n-\omega_q(n)$, and $\psi_s(V,1)=\omega_q(n)$ (`:66–72`). For $n=0$ both sides vanish. For the sign, each
factor $1-q^i$ with $1\le i\le n-1$ is $-(q^i-1)$, and $q^i-1\ge q-1\ge1$. $\square$

**Lemma 13.28 (inverse equals conjugate).** [Lean, read] Let $H$ be a finite group and $\chi\in R(H)$. Then
$\overline{\chi(h)}=\chi(h^{-1})$ for every $h\in H$ (`CuspGL.star_virt_eq_inv`,
`StarVirtualCharacterEqApplyInv.lean:10–24`).

*Proof.* Both sides are additive in $\chi$ and change sign with $\chi$. By induction over the generators of
$R(H)$ (`AddSubgroup.closure_induction`, `:15–24`) it suffices to treat $\chi=\operatorname{tr}\rho$. Let $B$
be the matrix of $\rho(h)$ in a basis and $C$ that of $\rho(h^{-1})$, and put $N=\lvert H\rvert$. Then
$B^N=1$ and $CB=1$ (`character_inv`, `CentralIdempotentIrreducibleCharacterProps.lean:12–19`). Average the
standard Hermitian form over the powers of $B$:
$$K=\sum_{j=0}^{N-1}(B^j)^{\dagger}B^j .$$
The term $j=0$ is the identity and the other terms are positive semidefinite, so $K$ is positive definite and
invertible. Shifting the index and using $B^N=1$ gives $B^{\dagger}KB=K$. Hence $B^{-1}=K^{-1}B^{\dagger}K$,
and
$$\operatorname{tr}C=\operatorname{tr}\bigl(K^{-1}B^{\dagger}K\bigr)=\operatorname{tr}B^{\dagger}=\overline{\operatorname{tr}B}$$
(`trace_inv_of_pow_eq_one`, `src/Formalism/LocalToGlobal/Divisibility/ProjLemmas.lean:699–729`). $\square$

**Lemma 13.29 (input (I8): integral expansion and norm one).** [Lean, read] Let $H$ be a finite group and
$\varphi\in R(H)$.

1. There are integers $c_\chi$, almost all zero and indexed by the irreducible characters $\chi$ as
   functions, with $\varphi=\sum_\chi c_\chi\chi$ and
   $\sum_{h}\varphi(h)\overline{\varphi(h)}=\bigl(\sum_\chi c_\chi^2\bigr)\lvert H\rvert$
   (`BI.virt_expand`, `VirtualCharacterIrreducibleExpansionNormSq.lean:67–98`; statement wrapper
   `T.virtualCharacter_irreducible_expansion_normSq`).
2. If $\sum_h\varphi(h)\overline{\varphi(h)}=\lvert H\rvert$, then $\varphi$ or $-\varphi$ is an irreducible
   character.
3. If, in addition, $\varphi$ is a character, then $\varphi$ is irreducible and $\varphi(1)$ is a positive
   integer.

Parts (2) and (3) are `BI.irr_of_norm_one` (`IrreducibleOfVirtualCharacterNormOne.lean:57–87`; statement
wrapper `T.irreducible_of_virtualCharacter_norm_one`).

*Proof.* (1) Proposition 13.35 in [§13.4.11](#13411-why-virtual-characters-have-integral-coefficients) constructs the integer coefficient family from virtuality.
For the norm, replace
$\overline{\varphi(h)}$ by $\varphi(h^{-1})$ using Lemma 13.28 (`:82`) and expand both factors. The orthogonality
relation $\sum_h\chi(h)\chi'(h^{-1})=\lvert H\rvert$ if $\chi=\chi'$, and $0$ otherwise, for irreducible
$\chi,\chi'$ (`:49–63`), comes from Mathlib. On the diagonal, Schur's lemma gives a one-dimensional space of
intertwiners (`pair_self_of_isIrrChar_algClosed`, `FiniteGroupFunctionPairingSelfIrreducibleAlgClos.lean:6–20`).
Distinct characters come from non-isomorphic representations, which are orthogonal
(`pair_eq_zero_of_isIrrChar_ne`, `FiniteGroupFunctionPairingEqZeroOfDistinctIrredu.lean:7–26`). The double sum
collapses to $\sum_\chi c_\chi^2\,\lvert H\rvert$ (`:84–98`).

(2) Cancel $\lvert H\rvert\ne0$ in (1). Since $\mathbb Z\to\mathbb C$ is injective, $\sum_\chi c_\chi^2=1$ in
$\mathbb Z$ (`IrreducibleOfVirtualCharacterNormOne.lean:59–65`). Every nonzero $c_\chi$ has $c_\chi^2\ge1$, so at most one coefficient is nonzero. The sum is
not $0$, so exactly one is, and it is $\pm1$ (`finsupp_eq_single_of_sum_sq_eq_one`, `:10–39`). Thus
$\varphi=\pm\chi$ for an irreducible $\chi$.

(3) An irreducible $\rho$ on $\mathbb C^n$ makes $\mathbb C^n$ a simple module over the group algebra. A simple
module is nonzero, so $n>0$, and $\chi(1)=\operatorname{tr}1=n$ (`exists_pos_nat_apply_one_of_isIrrChar`,
`:41–55`). If $\varphi=\chi$ we are done. If $\varphi=-\chi$ and $\varphi$ is a character, then $\varphi(1)$ is
the dimension $m$ of its representation (`isChar_restrict_conj_one`,
`IsCharacterOverSubfieldRestrictClassFunctionOne.lean:6–22`). So $m=-n$ and $m+n=0$ in $\mathbb N$,
contradicting $n>0$ (`:79–87`). $\square$

**Lemma 13.30 (`extZero_spec`: the bookkeeping identity).** [Lean, read] Let $F$ be finite, $d\ge0$ and
$\chi:\mathrm{GL}_d(F)\to\mathbb C$. Write $\iota x=\operatorname{toLin'}x$ for the linear map of a matrix. Line
numbers refer to `GeneralLinearFunctionExtendZeroEndProperties.lean`.

1. $\mathrm{extZero}\,\chi\,(\iota x)=\chi(x)$ for $x\in\mathrm{GL}_d(F)$ (`:23–31`).
2. $\mathrm{extZero}\,\chi\,g=0$ if $g$ is not a unit of $\operatorname{End}_F(F^d)$ (`:33–41`).
3. $\mathrm{ipGL}(\varphi,\varphi')=\sum_{x\in\mathrm{GL}_d(F)}\varphi(\iota x)\overline{\varphi'(\iota x)}$ for all
   $\varphi,\varphi':\operatorname{End}_F(F^d)\to\mathbb C$ (`:43–51`).
4. If $\chi$ is a class function, then $\mathrm{extZero}\,\chi$ is invariant under conjugation by every linear
   automorphism of $F^d$ (`:53–85`).

The four parts are bundled as `extZero_spec` (`GeneralLinearFunctionExtendZeroEndProperties.lean:87–90`).

*Proof.* The map $\iota$ is injective (`:11–12`), and its image is exactly the set of units of
$\operatorname{End}_F(F^d)$ (`:14–21`). So the fibre of $\iota$ over $\iota x$ is $\{x\}$, which gives (1), and
the fibre over a non-unit is empty, which gives (2). For (3), `ipGL` sums over the units, which form the range
of the injective map $\iota$, and the sum can be reindexed along $\iota$. For (4), a unit $g=\iota y$
conjugated by $e$ is $\iota(EyE^{-1})$ for the matrix $E$ of $e$, and a non-unit stays a non-unit. $\square$

Only part (3) is used in this section. It is used twice, at `IsCharacterCuspidalRootSumRegular.lean:140` and
at `GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:33`, and at both places the function $\chi$ is a
placeholder ($\psi$ itself, respectively the zero function), since part (3) does not involve $\chi$. Part (3)
turns the Gram norm of Step 2, a sum over the invertible endomorphisms of $F^d$, into a sum over the finite
group $\mathrm{GL}_d(F)$, where `Virt`, `IsChar` and `FDRep` live. Parts (1), (2) and (4), the zero extension
proper, are not used on this path (Remark 13.4.10(4)).

**Theorem 13.31 (from a norm-one virtual character to a positive irreducible character).** [Lean, read],
part (B) conditional on (I3)–(I7) at their recorded reading levels.

*(A) General form.* Let $H$ be a finite group and $\varphi\in R(H)$ with
$\sum_{h\in H}\lvert\varphi(h)\rvert^2=\lvert H\rvert$. Exactly one of $\varphi$ and $-\varphi$ is a character,
namely the one with positive value at $1$, and it is irreducible. If $\varphi(1)$ is a natural number, then
$\varphi$ is the character of an irreducible representation $\rho$ of $H$ on $\mathbb C^n$ with
$n=\varphi(1)>0$, and $\mathrm{FDRep.of}\,\rho$ is a simple object of `FDRep ℂ H` with character $\varphi$.

*(B) The instance in Proposition 13.6.* Let $F$ be a finite field with $q$ elements, $\theta_0$ multiplicative
and injective on nonzero elements as in (I1), $d>0$, and $k$ regular in the sense of Lemma 13.5(iv). Put
$\psi(x)=\psi_{s_k}(F^d,\iota x)$ on $G=\mathrm{GL}_d(F)$ and $\tau=(-1)^{d-1}\psi$. Then:

1. $\tau\in R(G)$ and $\sum_{x\in G}\tau(x)\overline{\tau(x)}=\lvert G\rvert$;
2. $\tau(1)=\prod_{i=1}^{d-1}(q^i-1)\ge1$;
3. $\tau$ is an irreducible character, and $\psi$ is a character exactly when $d$ is odd;
4. for $F=\mathbb Z/g\mathbb Z$, the representation $\rho$ with character $\tau$ gives a simple object
   $\mathrm{FDRep.of}\,\rho$ with character $\tau$. This is the `IsIrr` clause of `IsCusp τ`.

*Proof.* (A) By Lemma 13.29(2) there is an irreducible character $\chi$ with $\varphi=\pm\chi$, and
$\chi(1)=n>0$ by Lemma 13.29(3). The value of a character at $1$ is a natural number, its dimension. So $-\chi$,
whose value at $1$ is $-n$, is not a character. This proves the first claim. If $\varphi(1)=m\in\mathbb N$ and
$\varphi=-\chi$, then $m+n=0$, which is impossible. So $\varphi=\chi$ and $m=n>0$. Write
$\chi=\operatorname{tr}\rho$ with $\rho$ on $\mathbb C^n$. Mathlib's `FDRep.simple_iff_char_is_norm_one`
(`Mathlib/RepresentationTheory/FinGroupCharZero.lean:121–128`) says that, over an algebraically closed field of
characteristic zero and for a finite group, $\mathrm{FDRep.of}\,\rho$ is simple if and only if
$\sum_h\chi(h)\chi(h^{-1})=\lvert H\rvert$. Lemma 13.28 gives $\chi(h^{-1})=\overline{\chi(h)}$, so this is the
hypothesis.

(B) We follow `IsCharacterCuspidalRootSumRegular.lean:92–184`.

*Norm* (`:98–118`, Step 2 of Proposition 13.6). By (I3), (I5) and (I4),
$\mathrm{ipGL}(\psi_{s_k},\psi_{s_k})=\lvert G\rvert\cdot\#\{0\le i<d:kq^i\equiv k\pmod{q^d-1}\}$, and regularity
reduces the set to $\{0\}$.

*Virtuality* (`:124–131`). $\psi\in R(G)$ by Step 1 of Proposition 13.6, and $\tau=(-1)^{d-1}\cdot\psi$ is an
integer multiple of it.

*Norm on the group* (`:132–143`). Since $(-1)^{d-1}\,\overline{(-1)^{d-1}}=1$, the products
$\tau\overline\tau$ and $\psi\overline\psi$ agree pointwise. Lemma 13.30(3) turns
$\mathrm{ipGL}(\psi_{s_k},\psi_{s_k})=\lvert G\rvert$ into $\sum_{x\in G}\tau(x)\overline{\tau(x)}=\lvert G\rvert$. The
same identity holds for $-\tau$. This proves (1).

*Degree* (`:144–165`). Lemma 13.27 with $s=s_k$ and $\dim F^d=d>0$ (`:146–148`) gives
$\psi(1)=\prod_{1\le i<d}(1-q^i)$. Write $(-1)^{d-1}=\prod_{1\le i<d}(-1)$ and multiply factor by factor. This gives
$\tau(1)=\prod_{1\le i<d}(q^i-1)$ as the image of a natural number; the subtraction is exact in $\mathbb N$ because
$q^i\ge1$ (`:149–158`). The product is positive because $q\ge2$ (`:159–165`). This proves (2).

*Case split* (`:166–184`). By Lemma 13.29(2), $\tau$ or $-\tau$ is an irreducible character. In the second
case $-\tau$ is a character, and Lemma 13.29(3) applied to $-\tau$ gives $n>0$ with $-\tau(1)=n$. Then
$n+\prod_{1\le i<d}(q^i-1)=0$ in $\mathbb N$, a contradiction. Hence $\tau$ is an irreducible character, and in
particular `IsChar τ` holds. When $d$ is even, $\psi(1)=-\tau(1)<0$ excludes a character. For odd $d$, $\psi=\tau$. This proves (3). For example, at $q=2$, $d=3$, $k=1$, the residues $1,2,4$ modulo $7$ are distinct and $\psi(1)=(1-2)(1-4)=3$. It is part (A) with $\varphi=\tau$.

*The `FDRep` interface* (`GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:22–38`). `isCusp_psi` calls the
theorem through its statement wrapper (`:23`) and keeps only `IsChar τ` and the Gram norm. It extracts
$\rho$ on $\mathbb C^n$ (`:27`), forms $\mathrm{FDRep.of}\,\rho$ with character $\tau$ (`:28–31`), and applies
Mathlib's criterion (`:32`). It then rewrites the Gram norm as a finite sum over
$\mathrm{GL}_d(\mathbb Z/g\mathbb Z)$ by Lemma 13.30(3) (`:33`). The summands match because
$\tau(x^{-1})=\overline{\tau(x)}$, by Lemma 13.28 applied to $\tau\in R(G)$ (`:26`), and because
$((-1)^{d-1})^2=1$ (`:34–38`). This proves (4). The irreducibility returned by (I8) is not used here; the
simplicity of $\mathrm{FDRep.of}\,\rho$ is derived again from the norm. $\square$

The degree clause of Proposition 13.6(2) is the same computation in a separate proof term
(`ExistsCuspidalCharacterOfRegularCharacterGLn.lean:137–142`). It applies Lemma 13.27 through its statement
wrapper (`:138`) and multiplies by $(-1)^{d-1}=\prod_{1\le i<d}(-1)$ factor by factor (`:139–142`).

**Remarks 13.4.10.**

1. *Integrality is essential.* Over $\mathbb Q$ the lattice fact fails. In $\mathrm{GL}_2(\mathbb F_3)$ take
   $\varphi=\tfrac35\,\mathrm{St}+\tfrac45\,\mathrm{Ind}_B^G(1\otimes\mathrm{sgn})$, a combination of two of the
   orthonormal irreducible characters listed in Example 13.3(5). It has norm $\tfrac9{25}+\tfrac{16}{25}=1$ and
   degree $\tfrac35\cdot3+\tfrac45\cdot4=5$, a positive integer, but it is not $\pm$ an irreducible character. In
   the archive the integrality of $\psi_k$ comes from (I6) and (I7).
2. *The boundary between $\mathrm{GL}$ and $\operatorname{End}$.* The function $\psi_{s_k}(F^d,\cdot)$ is defined on
   all of $\operatorname{End}_F(F^d)$. This section evaluates it only at units: the Gram norm sums over units
   (`ipGL`), the identity is a unit, and Lemma 13.30(3) moves the sum to the matrix group. The character
   statements are statements about $\mathrm{GL}_d(F)$. On singular endomorphisms the recursion depends on Lean's
   conventions $\theta_0(0)=0$ and $0^0=1$ (Example 13.24 and Remark 13.4.9(3)). Nothing here asserts
   character-like behaviour there. This is the boundary adopted in §13.4.9.
3. *Green's argument.* Green defines the degree of a character $\chi$ as $\chi(1)$, "even if $\chi$ is not a
   proper character", and records $J_d(k)(1)=\varphi_{d-1}(q)=(1-q)(1-q^2)\cdots(1-q^{d-1})$
   [Green1955, p. 437], the value of Lemma 13.27. His Lemma 7.5 states that the degree of $I_s^k[\lambda]$ has
   the sign of $(-1)^{(s-1)v}=(-1)^{n-v}$, and his Lemma 7.6 that $\lVert I_s^k[\lambda]\rVert=1$ if
   $k,kq,\dots,kq^{s-1}$ are $s$ distinct residues modulo $q^s-1$ (p. 438). He then writes
   $(g^\lambda)=(-1)^{(s-1)v}I_s^k[\lambda]$ and, after "The lemmas in this section allow us to deduce",
   states in Theorem 12 that $(g^\lambda)$ is an irreducible character of degree
   $(-1)^{(s-1)v}\varphi_{sv}(q)\{\lambda:q^s\}$ (p. 439). For $v=1$ and $\lambda=\{1\}$ this is
   $(-1)^{s-1}J_s(k)$, of degree $\prod_{i=1}^{s-1}(q^i-1)$: the archive's $\tau$. Green states the generalized-character criterion in his introduction (p. 402) and uses it at Theorem 12. Lemma 13.29 and Theorem 13.31(A) give the archive's argument. Green
   obtains integrality from his Theorem 1 and Brauer's characterization (Remarks 13.4.4(1)); the archive
   obtains it from (I6) and (I7).
4. *Where the zero extension and the inverse-conjugate identity are used.* On the path of
   Proposition 13.6, `extZero_spec` enters only through part (3) of Lemma 13.30, twice. Lemma 13.28 enters inside
   (I8) (`VirtualCharacterIrreducibleExpansionNormSq.lean:82`) and in `isCusp_psi`
   (`GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:26, 38`). The zero extension proper, parts (1), (2) and
   (4), is used elsewhere in the archive. Examples are the converse statement `exists_regular`
   (`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabel.lean:49–58`), which concerns an
   irreducible character whose zero extension is primitive and takes parts (1), (3) and (4) at `:58`, and the files
   `IsPrimitiveExtendZeroOfSumUnipotentRadical.lean:40, 84`, `ExistsIntCoeffPrimitiveGLCharacter.lean:26` and
   `EqOfIsPrimitiveOfEqOnEllipticFiniteGL.lean:46–47, 148` in `…/Proofs/CharacterTheory/`. This section only
   locates these calls; Section 13.4.13 reads the files in `…/Proofs/CharacterTheory/` and Section 13.4.14 reads
   `exists_regular` [Lean, read]. The zero extension of a function on $\mathrm{GL}_d(F)$ is unrelated to
   the convention $\theta_0(0)=0$ for a Teichmüller map in Lemma 13.20(3).
5. *A second proof of Lemma 13.26(2).* [Expository] Count the linear maps $F^n\to F^m$ by their kernels. A map
   with $a$-dimensional image is given by its kernel, of codimension $a$ ($[n,a]$ choices), and an injective map
   from the $a$-dimensional quotient into $F^m$ ($\prod_{i<a}(q^m-q^i)$ choices). So
   $q^{mn}=\sum_{a=0}^{n}[n,a]\prod_{i=0}^{a-1}(q^m-q^i)$ for every $m\ge0$. Both sides are polynomials in
   $x=q^m$ that agree at infinitely many points, so
   $x^n=\sum_{a=0}^{n}[n,a](x-1)(x-q)\cdots(x-q^{a-1})$. Differentiate at $x=1$. The term $a=0$ is constant, and
   the term $a\ge1$ contributes $[n,a]\prod_{i=1}^{a-1}(1-q^i)$. The result is Lemma 13.26(2). The archive's proof is
   the telescoping recurrence given above.
6. *Two irreducibility predicates.* `BI.IsIrrChar` uses `Representation.IsIrreducible`, while `IsCusp` uses
   `CategoryTheory.Simple` in `FDRep ℂ G`. The archive does not prove the two equivalent on this path.
   Lemma 13.29 uses the first only to know that the degree is positive. `isCusp_psi` then obtains the second
   directly from the norm, through Mathlib. The norm identity is used twice, once for each predicate.

**Table 13.4.10 (source-to-text map).** Paths in the third column are relative to `lean/` in the pinned
archive (SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`), unless they start with
`Mathlib/` (commit `0df444a360eaa60ab8c11dca51a86af692955474`). The prefix `CT/` stands for
`src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/`.

| Reading | Role in §13.4.10 | Path and lines |
|---|---|---|
| R3 / [Lean, read] | Norm, virtuality, sign, degree and case split in `isChar_psi_rootSum_of_regular` | `CT/IsCharacterCuspidalRootSumRegular.lean:92–184` |
| R3 / [Lean, read] | `isCusp_psi`: `FDRep.of ρ`, Mathlib criterion, Gram rewrite, inverse-conjugate matching | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:18–38` |
| R3 / [Lean, read] | Degree clause of Proposition 13.6 | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCuspidalCharacterOfRegularCharacterGLn.lean:137–142` |
| R3 / [Lean, read] | (I2): `oneValue`, `sum_oneValue_finrank`, `psi_one_eq_oneValue`, `psi_one`; wrapper | `CT/InvariantSubspaceMobiusInverseOneProdIco.lean:10–77`; `CT/InvariantSubspaceMobiusInverseOneProdIcoStatement.lean:6–7` |
| R3 / [Lean, read] | $q$-binomial identity: `prod_succ_succ`, `den_ne`, `sum_eq`, `sum_gaussian_mul_prod` | `CT/SumGaussianMulProd.lean:7–91` |
| R3 / [Lean, read] | Subspace count: `card_fibre`, `card_subspaces_mul`; wrapper | `CT/CardSubspacesOfFinrankMulCardBases.lean:7–60`; `CT/CardSubspacesOfFinrankMulCardBasesStatement.lean:6–7` |
| R3 / [Lean, read] | (I8): `finsupp_eq_single_of_sum_sq_eq_one`, `exists_pos_nat_apply_one_of_isIrrChar`, `irr_of_norm_one`; wrapper | `CT/IrreducibleOfVirtualCharacterNormOne.lean:10–87`; `CT/IrreducibleOfVirtualCharacterNormOneStatement.lean:7–8` |
| R3 / [Lean, read] | Integer expansion and norm formula `virt_expand`; wrapper | `CT/VirtualCharacterIrreducibleExpansionNormSq.lean:14–98`; `CT/VirtualCharacterIrreducibleExpansionNormSqStatement.lean:7–8` |
| R3 / [Lean, read] | Characters as sums of irreducibles, differences, orthogonality, degree of a character | `CT/IsCharacterOverSubfieldInductionIrreducible.lean:7–50`; `CT/MemVirtualCharactersIffSubCharacters.lean:7–24`; `CT/FiniteGroupFunctionPairingSelfIrreducibleAlgClos.lean:6–20`; `CT/FiniteGroupFunctionPairingEqZeroOfDistinctIrredu.lean:7–26`; `CT/IsCharacterOverSubfieldRestrictClassFunctionOne.lean:6–22` |
| R3 / [Lean, read] | Inverse equals conjugate: `star_virt_eq_inv`, `character_inv`, `trace_inv_of_pow_eq_one`; wrapper | `CT/StarVirtualCharacterEqApplyInv.lean:10–24`; `src/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CentralIdempotentIrreducibleCharacterProps.lean:12–19`; `src/Formalism/LocalToGlobal/Divisibility/ProjLemmas.lean:699–729`; `CT/StarVirtualCharacterEqApplyInvStatement.lean:7–8` |
| R3 / [Lean, read] | `extZero_spec` and its four parts; wrapper | `CT/GeneralLinearFunctionExtendZeroEndProperties.lean:11–90`; `CT/GeneralLinearFunctionExtendZeroEndPropertiesStatement.lean:7–8` |
| Definitions | `IsChar`, `IsIrrChar`, `Virt`, `pair`; `IsClassFn`, `psi`, `psi_eq`, `rootSum`, `glCard`, `ipGL`, `extZero`; `GLq.IsIrr`, `IsCusp` | `src/Development/AbelianVarietyTheory/Definitions/CommutativeAlgebra/AbByPOfComm.lean:5–22`; `src/Development/AbelianVarietyTheory/Definitions/CommutativeAlgebra/InvariantSubspaceMobiusInverseRecEqOfFinrankLt.lean:14–15, 24–66, 72, 83–87`; `src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabelDatum.lean:17–20, 64–65` |
| [Lean] (Mathlib; statement and proof read) | `FDRep.simple_iff_char_is_norm_one`, with `simple_iff_end_is_rank_one` | `Mathlib/RepresentationTheory/FinGroupCharZero.lean:90–128` |
| [Lean] (Mathlib; statements read) | `Representation.char_one`, `card_inv_mul_sum_char_mul_char_eq_finrank`, `char_orthonormal`, `FDRep.scalar_product_char_eq_finrank_equivariant`; `IsIrreducible`, `irreducible_iff_isSimpleModule_asModule`, `finrank_intertwiningMap_self`; `card_linearIndependent` | `Mathlib/RepresentationTheory/Character.lean:64, 115, 134, 211`; `Mathlib/RepresentationTheory/Irreducible.lean:30–35, 81`; `Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Card.lean:39–41` |
| R3 / [Lean, read] | Constituent extraction and zero/sum supply | [§13.4.11](#13411-why-virtual-characters-have-integral-coefficients) for the proof bodies and named trace and Schur inputs. |
| R3 in [§13.4.13](#13413-elliptic-character-formulas-and-determination-of-cuspidal-characters-on-regular-elliptic-elements) and [§13.4.14](#13414-converse-regular-label-existence-exists_regular) | Other consumers of the zero extension and of Lemmas 13.28–13.29 | `CT/IsPrimitiveExtendZeroOfSumUnipotentRadical.lean:40, 84`; `CT/ExistsIntCoeffPrimitiveGLCharacter.lean:26`; `CT/EqOfIsPrimitiveOfEqOnEllipticFiniteGL.lean:46–47, 148` (`R3` in §13.4.13); `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabel.lean:49–128` (`R3` in §13.4.14) |
| Our check | `check_positive_sign.py`: Examples 13.24–13.25, Lemma 13.26 and the identity in Remark 13.4.10(5) in exact arithmetic | not in the repository; see `sources/SOURCES.md`, Part I §7 |

### 13.4.11 Why virtual characters have integral coefficients

Lemma 13.29 uses the norm on a lattice. Its integral coordinates originate in representation theory: direct sums add traces, and removing an invariant subspace leaves a quotient whose trace accounts for the remainder. We first compute two lattices explicitly.

**Example 13.32 ($C_3$).** [Expository] Write $C_3=\langle t\rangle$ and $\omega=e^{2\pi i/3}$. All classes have size one. The matrix of $t$ satisfies $X^3-1=0$, which has simple roots $1,\omega,\omega^2$. Every eigenline is invariant, so an irreducible must be one-dimensional. Each root gives one such representation:

| Character | $1$ | $t$ | $t^2$ |
|---|---:|---:|---:|
| $\chi_0$ | $1$ | $1$ | $1$ |
| $\chi_1$ | $1$ | $\omega$ | $\omega^2$ |
| $\chi_2$ | $1$ | $\omega^2$ | $\omega$ |

The pairing of rows $j,k$ is $\frac13(1+\omega^{j-k}+\omega^{2(j-k)})$. It is one on the diagonal and zero elsewhere since $1+\omega+\omega^2=0$. The regular action permutes its three basis vectors with no fixed vector of the basis for $t$ or $t^2$. Its character $(3,0,0)$ is the sum of the three rows. Subtracting $2\chi_0$ gives $(1,-2,-2)$ with coefficients $(-1,1,1)$ and normalized squared norm $(1+4+4)/3=3$.

The function $f=(3\chi_0+4\chi_1)/5$ has values $7/5$, $(3+4\omega)/5$ and $(3+4\omega^2)/5$. The last two squared moduli are both $(9+16+12(\omega+\omega^2))/25=13/25$. Thus the squared norm is $(49+13+13)/75=1$. Its row pairings are $(3/5,4/5,0)$. A genuine character has integer eigenvalue multiplicities and a virtual character has differences of those multiplicities, so $f$ lies outside the lattice.

**Example 13.33 ($S_3$).** [Expository] The identity, transpositions and three-cycles have class sizes $1,3,2$. In the permutation action on $\mathbb C^3$ the traces count fixed coordinates, giving $(3,1,0)$. The constant line affords the trivial character, and its invariant complement $W=\{(x_1,x_2,x_3):x_1+x_2+x_3=0\}$ has trace row $\sigma=(2,0,-1)$. A three-cycle has eigenvalues $1,\omega,\omega^2$ on $\mathbb C^3$, so $W$ has the last two eigenlines. A transposition conjugates the cycle to its inverse and exchanges those lines. Thus $W$ is irreducible.

| Character | $1$ | $(12)$ | $(123)$ |
|---|---:|---:|---:|
| $\mathbf 1$ | $1$ | $1$ | $1$ |
| $\epsilon$ (sign) | $1$ | $-1$ | $1$ |
| $\sigma$ | $2$ | $0$ | $-1$ |

The three squared norms are $(1+3+2)/6$, $(1+3+2)/6$ and $(4+0+2)/6$. The cross pairings are $(1-3+2)/6$, $(2+0-2)/6$ and $(2+0-2)/6$. These orthonormal rows span the three-dimensional space of class functions. Schur orthogonality would put any additional irreducible character perpendicular to all three rows, so the table is complete.

Pairing the regular character $(6,0,0)$ with the rows gives coefficients $(1,1,2)$. Subtracting twice the permutation character gives $(0,-2,0)=\epsilon-\mathbf 1$, with squared norm $3\cdot4/6=2$. Subtracting the permutation character and the sign character from the regular character gives $\sigma$, of degree two and norm one. Finally $h=(2\mathbf 1+2\epsilon+\sigma)/3=(2,0,1)$ has squared norm $(4+0+2)/6=1$ and positive integer degree two. Its three coefficients $(2/3,2/3,1/3)$ exhibit the failure of the norm and degree test without virtuality.

**Definition 13.7 (fields of representation and of values).** [Lean, read] Let $\iota:K\hookrightarrow L$ be a field embedding. The predicate `IsChar K L a` has a witness $\rho$ on $K^n$, with $a(g)=\iota(\operatorname{tr}_K\rho(g))$ for all $g$. The predicate `IsIrrChar K L a` requires an irreducible witness over $K$. The predicate $f\in\mathrm{Virt}(K,L,H)$ is membership in the additive subgroup of $L^H$ generated by genuine characters. Over $K=L=\mathbb C$ this is $R(H)$ from Definition 13.6. [Source map](#source-map-for-the-integral-expansion).

In an extended basis of $L\otimes_K V$, the matrix entries of the action are the images under $\iota$ of their original entries, so its trace is the image of the original trace. The archive first transports coordinates over $K$ and then maps trace values into $L$. Irreducibility can be lost under extension of scalars: multiplication by $X$ on $\mathbb Q[X]/(X^2+X+1)$ affords an irreducible rational representation of $C_3$, since the polynomial has no rational root. Over $\mathbb C$ it splits into the $\chi_1$ and $\chi_2$ eigenlines.

**Lemma 13.34 (direct sum and constituent extraction).** [Lean, read] For fields $K\hookrightarrow L$ and a group $H$, zero and sums of genuine characters are genuine. Every nonzero genuine character $a$ has the form $\eta+b$, where $\eta$ has an irreducible witness over $K$ and $b$ is genuine over $K$.

*Proof.* The wrapper `T.isCharacterOverSubfield_zero_and_add` forwards to `BI.isChar_zero_and_add`. The unique action on $K^0$ has zero trace. For witnesses $\rho,\sigma$ on $K^n,K^m$, concatenate tuples by the coordinate isomorphism $e:K^n\times K^m\to K^{n+m}$. The product operators $D_g=\rho(g)\oplus\sigma(g)$ satisfy $D_1=1$ and $D_gD_h=D_{gh}$ block by block. Conjugating by $e$ preserves these identities and preserves trace. The two diagonal blocks contribute $\operatorname{tr}\rho(g)+\operatorname{tr}\sigma(g)$, and $\iota$ preserves their sum. The resulting action is a witness of dimension $n+m$, including when either summand has dimension zero.

For the decomposition, a nonzero trace function requires a nonzero witness space $V$. Choose a nonzero invariant subspace $S$ of least dimension, using $V$ itself as a candidate. If $T$ is a nonzero invariant subspace of $S$, its image under inclusion is invariant in $V$ and has dimension $\dim T$. Minimality gives $\dim S\le\dim T$. Since $T\subseteq S$, equality holds and $T=S$. Thus $S$ is irreducible.

For any injective intertwiner $j:U\to V$, equivariance gives $\rho(g)j(u)=j(\sigma(g)u)$. The range is invariant, so $Q=V/j(U)$ inherits a representation. Inclusion and projection give a short exact sequence with commuting actions. The archive invokes `T.linear_map_short_exact_commute` to get $\operatorname{tr}\rho(g)=\operatorname{tr}\sigma(g)+\operatorname{tr}\rho_Q(g)$. In a basis of $j(U)$ extended to one of $V$, the action has block upper triangular form, and the two diagonal blocks are the actions on $U$ and $Q$.

To certify these traces under the archive predicates, choose a basis of each space $E$, identifying it with $K^{\dim E}$ by $u$. The operators $u\rho_E(g)u^{-1}$ define an action with unchanged traces. Taking preimages along $u$ carries invariant subspaces of the transported action to invariant subspaces of $E$. Taking preimages along $u^{-1}$ is inverse. Both operations preserve inclusion, giving an order isomorphism that preserves irreducibility. This proves the two projections of `T.isCharacterOverSubfield_of_representation` after applying $\iota$. Use the quotient assertion with $j:S\hookrightarrow V$, the irreducible projection for $S$ and the genuine projection for $V/S$. The transported trace equation is exactly `BI.exists_irrChar_add`. $\square$

**Complete reducibility over $\mathbb C$.** [Expository] For a finite group, take any linear projection $p$ onto an invariant subspace $S$. The average $P=|H|^{-1}\sum_g\rho(g)p\rho(g^{-1})$ commutes with the action by reindexing. Each summand has image in $S$ and acts on $S$ as the identity. Therefore $P$ is a projection with invariant kernel, and $V=S\oplus\ker P$. Induction decomposes $V$ into irreducibles. The archive's quotient argument obtains the character decomposition through exact trace additivity, which also works for a nonsplit sequence. [Etingof et al., Theorem 3.1, pp. 33–34](https://arxiv.org/pdf/0901.0827).

**Proposition 13.35 (integral expansion from virtuality).** [Lean, read] Let $H$ be finite and $f:H\to\mathbb C$. If $f\in\mathrm{Virt}(\mathbb C,\mathbb C,H)$, there is a finitely supported integer family $(c_\chi)_\chi$, indexed by distinct irreducible character functions, with $f=\sum_\chi c_\chi\chi$. Conversely any such sum is virtual. Given the complex Schur orthogonality input of Lemma 13.29, the coefficients are unique and equal to $\frac1{|H|}\sum_g f(g)\overline{\chi(g)}$.

*Proof.* The differences $a-b$ of genuine characters contain $0$ and every genuine character $a=a-0$. By Lemma 13.34, addition takes $(a-b)+(c-d)$ to $(a+c)-(b+d)$ with both terms genuine. Negation exchanges the summands. The generated subgroup in turn contains every such difference. This is `mem_virt_iff_sub`, whose line 9 consumes both projections of `T.isCharacterOverSubfield_zero_and_add`.

For a genuine character, induct on its degree. Degree zero gives the empty sum. For a nonzero character $a$ of degree $n$, Lemma 13.34 gives $a=\eta+b$. Evaluation at the identity gives $n=\eta(1)+b(1)$ in $\mathbb N$ by injectivity of the natural-number map to $\mathbb C$. The constituent has positive degree, so $b$ has smaller degree. Add one to the coefficient of $\eta$ in the finite expansion of $b$. This is the singleton update in the archive and counts repeated occurrences of the same character function. Apply the induction to both terms in $f=a-b$ and subtract the coefficient families. The new support lies in the finite union of the old supports. The converse follows from closure under integer multiples and addition. Orthogonality isolates each coefficient by pairing with its row. $\square$

**Remarks.** The difference $[\rho]-[\sigma]$ belongs to the additive Grothendieck group of representations. Trace sends it to $\chi_\rho-\chi_\sigma$. Complete reducibility gives additive multiplicity coordinates and complex Schur orthogonality makes the trace coordinates unique. Taking the complex span permits arbitrary complex coordinates, as in the two norm-one examples. The existence of integral coefficients in Proposition 13.35 is proved before taking any pairing.

Lemma 13.29(1) uses Proposition 13.35 to obtain its coefficient family and then computes its norm. For Theorem 13.31(B), (I6) and (I7) supply virtuality for $\psi$ and hence for $\tau=(-1)^{d-1}\psi$. The archive passes the family and norm identity from `virt_expand` to `irr_of_norm_one`. The norm-one and positive-degree results of §13.4.10 then select the positive irreducible character. Green states the analogous generalized-character test in his introduction. [Green 1955, p. 402](https://doi.org/10.1090/S0002-9947-1955-0072878-2).

#### Source map for the integral expansion

Paths start at the extracted Lean project root. Joined archive SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. R3 covers the indicated bodies using the named interfaces.

| Reading | Declaration or handoff | Full archive path and lines |
|---|---|---|
| Definitions | `IsChar`, `IsIrrChar`, `Virt` | `src/Development/AbelianVarietyTheory/Definitions/CommutativeAlgebra/AbByPOfComm.lean:5–12` |
| R3 | Zero and sum, including the product action | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterOverSubfieldZeroAndAdd.lean:6–40` and `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterOverSubfieldZeroAndAddStatement.lean:6–7` |
| R3 | Minimal subrepresentation and constituent extraction | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsIrrCharAdd.lean:8–45,47–65` and `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsIrrCharAddStatement.lean:6–7` |
| R3 | Invariant range and quotient trace | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsCharacterQuotientOfInjectiveIntertwining.lean:8–22` and `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsCharacterQuotientOfInjectiveIntertwiningStatement.lean:6–7` |
| R3 | Coordinate action, trace and subspace transport | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterOverSubfieldOfRepresentation.lean:10–48,51–67` and `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterOverSubfieldOfRepresentationStatement.lean:6–7` |
| Already read in §13.4.10 | Difference and induction consumers, finite support and norm handoff | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/MemVirtualCharactersIffSubCharacters.lean:7–24`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterOverSubfieldInductionIrreducible.lean:32–50`, `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/VirtualCharacterIrreducibleExpansionNormSq.lean:14–46,67–76` and `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IrreducibleOfVirtualCharacterNormOne.lean:57–65` |
| R2 / [Lean] | Short exact trace production `GlobalTheory.trace_eq_add_of_shortExact` through its interface | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/LinearMapShortExactCommuteStatement.lean:5–6` |
| [Lean], Mathlib interfaces | `trace_conj'`, `trace_prodMap'`, `Submodule.finrank_map_subtype_eq`, `Submodule.eq_top_of_finrank_eq`. Deeper Schur inputs `Representation.char_orthonormal`, `card_inv_mul_sum_char_mul_char_eq_finrank` and `finrank_intertwiningMap_self` | Mathlib pin `0df444a360eaa60ab8c11dca51a86af692955474`. For the last three interfaces see `Mathlib/RepresentationTheory/Character.lean:115,134` and `Mathlib/RepresentationTheory/Irreducible.lean:81`. |

---

### 13.4.12 Naming laws, `PM.greenCuspidal`, and label well-definedness across consumers

**Motivation.** Section 13.4.1 showed how `green_of_regular` (`SumRangeEqRoots.lean:225`) converts `GreenRegularCharacters` into the polynomial-labeled predicate `GlobalTheory.GLq.Green` (`LabelDatum.lean:108`), and Sections 13.4.4–13.4.11 opened the Möbius-inverse, Teichmüller-lift, positive-sign, and virtual-integrality machinery behind `GreenRegularCharacters`. Yet Remark 5 of Section 13.4.4 left two load-bearing main-path junctions unopened:

1. *The coordinate-free naming laws on the local Langlands side (`UpperTheory.Zero.LLC.nameLaws`, `NameLaws.lean:78, 81`).* In Chapter 12 (`P15`), depth-zero supercuspidal representations of $\mathrm{GL}_n(E_w)$ are probed along varying unramified extensions $D/E_w$ whose residue fields $K$ are abstract degree-$n$ extensions of $\mathbb F_g$ with **no** distinguished primitive root or Teichmüller lift. How does the archive attach a Frobenius orbit of regular characters $\theta : K^\times \to \mathbb C^\times$ to a simple cuspidal module $\tau$, prove that two regular names of the same $\tau$ lie in one $\mathrm{Gal}(K/\mathbb F_g)$-orbit, extract the central character $\tau(c I_n) = \theta(c)\,\mathrm{id}$, and transport names across bare ring isomorphisms $e : K \xrightarrow{\sim} K'$?
2. *The representation-level polynomial parametrization on the automorphic side (`PositivityTheory.Stage1.PM.greenCuspidal`, `HarishChandraModules.lean:12`, `GreenCuspidal.lean:303`).* In `EveryCharacterOfLiteratureOfVWin.lean:397–402, 668, 728`, `GlobalTheory.Published.GreenCuspidal` (`GreenCuspidalIff.lean:8`) is definitionally equal to `GlobalTheory.GLq.Green`, **but it is not supplied by `green_of_regular`**. Instead, `PM.greenCuspidal` builds a representation-level `CuspParam` (`GreenAll.cuspParam_all`, `LabelMapNonempty.lean:122`) directly on `FDRep (Gn g d) ℂ` and feeds three distinct downstream consumers: squarefree generic Harish-Chandra series (`GreenSeries.green_series`, `ProdFactorsOfMonic.lean:243`), arbitrary-generator cuspidal parametrizations (`cuspParam_of_green`, `CuspParamOfGreenParametrisation.lean:106`), and central Hecke idempotent permutations (`exists_perm_deg`, `exists_perm`, and `eSer_eq`, `AdmissibleLabelWeightsOfGreenCuspidalParametrisa.lean:50, 89, 233`).

Reading both production chains alongside their actual consumers exposes a clean structural division of labor. On the local Langlands side, orbit uniqueness is proved **not** by quoting injectivity of `GreenRegularCharacters`, but by an $L^2$-Parseval support bound on $K^\times$ (`UpperTheory.Zero.LLC.pin`, `PairCheckThreeTwo.lean:177`) supplemented at the four small pairs $(g,n)\in\{(2,2),(3,2),(2,4),(2,6)\}$ by a Fourier shift-invariance test. On the automorphic side, **existence (+ degree)**, **injectivity**, and **exhaustion** of polynomial labels draw on genuinely different supplies — Newton's symmetric-polynomial identities give injectivity for *all* $q \ge 2$ without touching exhaustion or $g \ge 5$, and `green_series` explicitly discards the exhaustion clause at `ProdFactorsOfMonic.lean:251`.

#### Worked examples

**Example 13.36 ($\mathbb F_8 / \mathbb F_2$ on $\mathrm{GL}_3(\mathbb F_2)$: odd-degree positivity, minimal generic `Pin` slack, ring-model transport, and fixed `rootC` vs. generator re-choice).** [Expository; verified in exact cyclotomic arithmetic over $\mathbb Q(\zeta_{21})$ across all $168$ matrices of $\mathrm{GL}_3(\mathbb F_2)$ by `verify_green_label_laws.py`] Set $g = 2$, $d = 3$, and $N = 2^3 - 1 = 7$, so $\lvert\mathrm{GL}_3(\mathbb F_2)\rvert = (8 - 1)(8 - 2)(8 - 4) = 168$ and every cuspidal character has degree $(2 - 1)(2^2 - 1) = 3$. Because $d = 3$ is odd, Theorem 13.31(3) (§13.4.10) says that the unsigned invariant-subspace Möbius inverse $\psi_{s_k}$ is already a genuine positive character $\tau_k = (-1)^{3-1}\psi_{s_k} = +\psi_{s_k}$ when $k \not\equiv 0 \pmod 7$ (whereas at the non-regular exponent $k = 0$, $\psi_{s_0} = \mathbf 1 - \chi_{(2,1)} + \mathrm{St}$ has positive value $1 - 6 + 8 = 3$ at $I_3$ yet normalized squared norm $1^2 + (-1)^2 + 1^2 = 3$).

1. *Regular Frobenius orbits and minimal generic `Pin` slack.* Multiplication by $g = 2$ modulo $7$ partitions $(\mathbb Z/7\mathbb Z)\setminus\{0\}$ into two regular orbits of length $3$, corresponding to the two monic irreducible cubics over $\mathbb F_2$:
   $$A = \{1, 2, 4\} \longleftrightarrow P_1(X) = X^3 + X + 1, \qquad B = \{3, 6, 5\} \longleftrightarrow P_2(X) = X^3 + X^2 + 1.$$
   Fixing $\zeta_7 = e^{2\pi i/7}$, the two Gaussian periods are
   $$\eta_1 = \zeta_7 + \zeta_7^2 + \zeta_7^4 = \frac{-1 + i\sqrt{7}}{2}, \qquad \eta_2 = \zeta_7^3 + \zeta_7^6 + \zeta_7^5 = \overline{\eta_1} = \frac{-1 - i\sqrt{7}}{2},$$
   with $\eta_1 + \eta_2 = -1$, $\eta_1 \eta_2 = 2$, and $\lvert\eta_1 - \eta_2\rvert^2 = \lvert i\sqrt{7}\rvert^2 = 7$. In $\mathbb F_8^\times$, the proper-subfield locus $D = \{z \in \mathbb F_8^\times : \deg_{\mathbb F_2}(z) \neq 3\}$ is just $\mathbb F_2^\times = \{1\}$, of cardinality $\#D = \mathrm{bd}(2, 3) = 2^{3/3} - 1 = 1$. Thus $(g, n) = (2, 3)$ sits at the sharpest non-exceptional threshold of `PinNum.two_bd`:
   $$2 n \cdot \mathrm{bd}(2, 3) + 1 = 2 \cdot 3 \cdot 1 + 1 = 7 < 8 = 2^3.$$
   Indeed, for a root $u$ of $P_1$, the orbit-sum difference $\mathrm{dif}(z) = \sum_{a \in A} \theta_1(z)^a - \sum_{b \in B} \theta_1(z)^b$ (where $\theta_1(u) = \zeta_7$) vanishes at $z = 1 \in D$, equals $\eta_1 - \eta_2 = i\sqrt{7}$ on $\{u, u^2, u^4\}$, and equals $\eta_2 - \eta_1 = -i\sqrt{7}$ on $\{u^3, u^6, u^5\}$. Its $L^2$ sum is $0 + 6 \cdot 7 = 42 = 7 \cdot (3 + 3) = \lvert\mathbb F_8^\times\rvert(\#A + \#B)$, whereas if $\mathrm{dif}$ vanished outside $D = \{1\}$ the Cauchy–Schwarz bound on $D$ could reach at most $\lvert\mathrm{dif}(1)\rvert^2 \le (3 + 3)^2 = 36 < 42$. On $\mathrm{GL}_3(\mathbb F_2)$, the $48$ elliptic matrices split into $24$ of characteristic polynomial $P_1$ (where $\tau_{\{1,2,4\}} = \eta_1$ and $\tau_{\{3,6,5\}} = \eta_2$) and $24$ of characteristic polynomial $P_2$ (where the two values swap).
2. *Coordinate-free ring-model transport (`NameLaws` Clauses 4, 2, 3).* Compare the two concrete models $K = \mathbb F_2[u]/(u^3 + u + 1)$ and $K' = \mathbb F_2[w]/(w^3 + w^2 + 1)$. Since $(w^{-1})^3 + w^{-1} + 1 = w^{-3}(1 + w^2 + w^3) = 0$ and $w^{-1} = w^6 = w^2 + w$, there are three bare ring isomorphisms $e : K \xrightarrow{\sim} K'$, determined by $e(u) \in \{w^6, w^5, w^3\}$ (automatically $\mathbb F_2$-linear because $\mathbb Z/2\mathbb Z$ has a unique ring homomorphism into any ring, `RingHom.ext_zmod`). Take $e(u) = w^6 = w^2 + w$, and let $\tau$ be the simple cuspidal module with character $\tau_{\{1,2,4\}}$, named over $K$ by $\theta_1(u) = \zeta_7$. Over $K'$, Clause 1 (`hNex`) supplies a regular name $\theta' : (K')^\times \to \mathbb C^\times$ of the **same** $\tau$, for instance $\theta'_6(w) = \zeta_7^6$. Pulling back along $e$ via Clause 4 (`hNtr`) shows that $\theta'_6 \circ e$ also names $\tau$ over $K$; explicitly, $(\theta'_6 \circ e)(u) = \theta'_6(w^6) = \zeta_7^{36} = \zeta_7 = \theta_1(u)$, while choosing $\theta'_3(w) = \zeta_7^3$ or $\theta'_5(w) = \zeta_7^5$ pulls back to $\theta_1^2$ or $\theta_1^4$ in the same Frobenius orbit $\{1, 2, 4\}$ (Clause 2, `hNuniq`). Consequently Clause 3 (`hNchar`) identifies $\chi_{\tau'} = \chi_\tau$ whenever $\tau'$ is named over $K'$ by any $\theta' \in \{\theta'_3, \theta'_6, \theta'_5\}$, without fixing primitive generators of $K^\times$ or $(K')^\times$.
3. *Fixed `rootC 7` vs. explicit generator re-choice, and Newton recovery at $j = 1, 2, 3$.* Compare two conventions on $K = \mathbb F_2[u]/(u^3 + u + 1)$:
   - Under `labelChar` (§13.4.9, Proposition 13.23), where the archive's canonical complex $7$th root `rootC 7` is kept fixed and only the Teichmüller embedding is changed by $\iota' = \iota^a$ ($a \in (\mathbb Z/7\mathbb Z)^\times$), a root parameter $x$ moves to $x' = x^{a^{-2}}$. Because $(\mathbb Z/7\mathbb Z)^{\times 2} = \{1^2, 2^2, 3^2\} \bmod 7 = \{1, 4, 2\} = \langle 2 \rangle$, the exponent $a^{-2} \bmod 7$ lies in the Frobenius group $\langle 2 \rangle$ for **every** $a \in (\mathbb Z/7\mathbb Z)^\times$! Thus every change of Teichmüller lift with fixed `rootC 7` acts trivially on the polynomial labels $\{P_1, P_2\}$.
   - Under two `LabelDatum 2` structures $L = (\iota, \mathrm{gen})$ and $L' = (\iota^a, \mathrm{gen}^b)$ with independent generator choices $\mathrm{gen}(3) = u$ and $\mathrm{gen}'(3) = u^b$ ($a, b \in (\mathbb Z/7\mathbb Z)^\times$), matching the same elliptic trace $\iota'(x')^{m'} = \iota(x)^m$ on $z = u^m = (u^b)^{b^{-1}m}$ gives $(x')^{a b^{-1}} = x$, i.e. $x' = x^{a^{-1} b}$ (`GoodCharsCompare.exists_beta`, §13.4.9). Taking $a = 1, b = 3$ ($\mathrm{gen}'(3) = u^3$, root of $P_2$) sends $u \mapsto u^3$ and **swaps** $P_1 \leftrightarrow P_2$: the same $3$-dimensional cuspidal module $W$ (with trace $\eta_1$ on $P_1$-matrices) has $L$-label $P_1$ and $L'$-label $P_2$, linked by the transposition $\sigma(P_2) = P_1$ of `exists_perm_deg`.
   - Finally, `hasCuspLabel_unique` recovers $P_1$ from $W$ alone by evaluating $\chi_W$ on elliptic matrices with eigenvalues $u^j$ for $j = 1, 2, 3$ (each $j \le 3$ is regular modulo $7$ by `reg_small_lemma_4`, since $u, u^2$ have roots in $P_1$ and $u^3$ in $P_2$). For $W = W(P_1)$, the three traces give the complexified power sums $(p_1, p_2, p_3) = (\eta_1, \eta_1, \eta_2)$ of $\{\iota(u), \iota(u^2), \iota(u^4)\} = \{\zeta_7, \zeta_7^2, \zeta_7^4\}$ (since $(-1)^{3-1} = +1$), whereas $W(P_2)$ gives $(\eta_2, \eta_2, \eta_1)$. Newton's identities (`MvPolynomial.mul_esymm_eq_sum`) recover the elementary symmetric values
     $$e_1 = p_1 = \eta_1, \qquad e_2 = \frac{e_1 p_1 - p_2}{2} = \frac{\eta_1^2 - \eta_1}{2} = \eta_2, \qquad e_3 = \frac{e_2 p_1 - e_1 p_2 + p_3}{3} = \frac{2 - (\eta_2 + 2) + \eta_2}{3} = 1,$$
     pinning down the multiset $\{\zeta_7, \zeta_7^2, \zeta_7^4\}$ and, by injectivity of $\iota$, the polynomial $P_1$.

**Example 13.37 ($\mathbb F_{25} / \mathbb F_5$ on $\mathrm{GL}_2(\mathbb F_5)$ and $\mathrm{GL}_3(\mathbb F_5)$, with the $(3, 2)$ and $(2, 6)$ boundary checks for `Pin`).** [Expository; verified in exact cyclotomic arithmetic over $\mathbb Q(\zeta_{24})$ by `verify_green_label_laws.py`] Set $g = 5$ — the smallest prime meeting the $5 \le g$ threshold of `eSer_eq` — with $d = 2$ and $N = 5^2 - 1 = 24$. Realize $\mathbb F_{25} = \mathbb F_5[v]/(v^2 + 2v + 3)$ ($v^2 = 3v + 2$); then $v$ has multiplicative order $24$, its norm $v^{1+5} = v^6 = 3$ generates $\mathbb F_5^\times$, and we take norm-compatible generators $\mathrm{gen}(2) = v$, $\mathrm{gen}(1) = 3$, with $\iota(v) = \zeta_{24} = e^{2\pi i/24}$ and $\iota(3) = \zeta_{24}^6 = i$.

1. *The $10$ regular Frobenius orbits in $\mathbb F_{25}^\times$ and cuspidal characters of $\mathrm{GL}_2(\mathbb F_5)$.* Modulo $24$, multiplication by $5$ fixes the $4$ multiples of $6$, namely $\{0, 6, 12, 18\}$ corresponding to $D = \mathbb F_5^\times$ ($\#D = \mathrm{bd}(5, 2) = 4$, where $2 \cdot 2 \cdot 4 + 1 = 17 < 25 = 5^2$). The remaining $20$ residues split into $10$ regular orbits $\{t, 5t \bmod 24\}$, parametrizing the $10$ monic irreducible quadratics over $\mathbb F_5$ and the $10$ orthonormal cuspidal characters $\tau_P$ of degree $5 - 1 = 4$ on $\mathrm{GL}_2(\mathbb F_5)$ (order $480$):

   | Orbit $\{t, 5t \bmod 24\}$ | Root order in $\mathbb F_{25}^\times$ | Monic irreducible $P(X) = (X - v^t)(X - v^{5t}) \in \mathbb F_5[X]$ | Image under $x \mapsto x^7$ |
   |---|---:|---|---|
   | $\{1, 5\}$ | $24$ | $P_A(X) = X^2 + 2X + 3$ | $P_B(X) = X^2 + X + 2$ ($\{7, 11\}$) |
   | $\{7, 11\}$ | $24$ | $P_B(X) = X^2 + X + 2$ | $P_A(X) = X^2 + 2X + 3$ ($\{1, 5\}$) |
   | $\{13, 17\}$ | $24$ | $X^2 + 3X + 3$ | $X^2 + 4X + 2$ ($\{19, 23\}$) |
   | $\{19, 23\}$ | $24$ | $X^2 + 4X + 2$ | $X^2 + 3X + 3$ ($\{13, 17\}$) |
   | $\{2, 10\}$ | $12$ | $X^2 + X + 4$ | $X^2 + 2X + 4$ ($\{14, 22\}$) |
   | $\{14, 22\}$ | $12$ | $X^2 + 2X + 4$ | $X^2 + X + 4$ ($\{2, 10\}$) |
   | $\{3, 15\}$ | $8$ | $X^2 + 2$ | $X^2 + 3$ ($\{9, 21\}$) |
   | $\{9, 21\}$ | $8$ | $X^2 + 3$ | $X^2 + 2$ ($\{3, 15\}$) |
   | $\{4, 20\}$ | $6$ | $X^2 + 4X + 1$ | **fixed** ($\{4, 20\}$, since $28 \equiv 4 \pmod{24}$) |
   | $\{8, 16\}$ | $3$ | $P_C(X) = X^2 + X + 1$ | **fixed** ($\{8, 16\}$, since $56 \equiv 8 \pmod{24}$) |

   *(For instance, on $\{3, 15\}$, $v^2 = 3v + 2$ gives $v^3 = v + 1$ and $v^{15} = (v + 1)^5 = v^5 + 1$; since $v + v^5 = -2 \equiv 3 \pmod 5$ and $v^6 = 3$, we have $v^3 + v^{15} \equiv 3 + 2 \equiv 0 \pmod 5$ and $v^3 v^{15} = v^{18} = 3^3 \equiv 2 \pmod 5$, giving $X^2 + 2$, while $\{9, 21\}$ gives $X^2 + 3$.)*

2. *Contrast between `rootC 24` invariance and generator re-choice $v' = v^7$.* Because $(\mathbb Z/24\mathbb Z)^\times = \{1, 5, 7, 11, 13, 17, 19, 23\} \cong (\mathbb Z/2\mathbb Z)^3$ has exponent $2$, $a^{-2} \equiv 1 \pmod{24}$ for **every** $a \in (\mathbb Z/24\mathbb Z)^\times$: changing the Teichmüller lift while keeping `rootC 24` fixed (`labelChar`) fixes *every single one* of the $10$ quadratic labels! Now keep $\iota$ fixed ($a = 1$) and switch to the norm-compatible generator system $\mathrm{gen}'(2) = v' := v^7$, $\mathrm{gen}'(1) = (v^7)^6 = 3^3 \equiv 2 \pmod 5$ ($b_2 = 7 \in (\mathbb Z/24\mathbb Z)^\times$, $b_1 = 3 \in (\mathbb Z/4\mathbb Z)^\times$). A fixed cuspidal module $W$ with $L$-root $x \in \mathbb F_{25}^\times$ has $L'$-root $x' = x^7$ (since $7^{-1} \equiv 7 \pmod{24}$). Because $7t \equiv t \pmod{24} \iff 4 \mid t$, the non-primitive regular orbits $\{8, 16\}$ ($P_C(X) = X^2 + X + 1$, order $3$) and $\{4, 20\}$ ($X^2 + 4X + 1$, order $6$) are **fixed**, whereas the remaining $8$ quadratics swap in four $2$-cycles: $P_A(X) = X^2 + 2X + 3 \leftrightarrow P_B(X) = X^2 + X + 2$, $X^2 + 3X + 3 \leftrightarrow X^2 + 4X + 2$, $X^2 + X + 4 \leftrightarrow X^2 + 2X + 4$, and $X^2 + 2 \leftrightarrow X^2 + 3$. In degree $1$, $x_1 \mapsto x_1^3$ swaps $X + 2 = X - 3 \leftrightarrow X + 3 = X - 2$. At $j = 1, 2$ (`reg_small_lemma_4`), the elliptic traces $-( \iota(x)^j + \iota(x^5)^j )$ on matrices with eigenvalues $v, v^2$ recover $p_1 = \iota(x) + \iota(x)^5$ and $p_2 = \iota(x)^2 + \iota(x)^{10}$, from which $e_1 = p_1$ and $e_2 = \frac{1}{2}(p_1^2 - p_2) = \iota(x)^6$ uniquely separate all $10$ orbits.

3. *Comparing `green_series` and `eSer_eq` on the same character of $\mathrm{GL}_3(\mathbb F_5)$.* Consider the degree-$3$ squarefree monic polynomial
   $$f(X) = (X + 2)\,P_A(X) = (X + 2)(X^2 + 2X + 3) \in \mathrm{sqSet}(5, 3).$$
   - In `GreenSeries.green_series` (`ProdFactorsOfMonic.lean:243–351`), which unpacks **only existence + degree and injectivity** of `PM.greenCuspidal` (discarding exhaustion at `:251`), the Levi block $(1, 2)$ carries $\chi_{X+2} \boxtimes \tau_{P_A}$ of degree $1 \cdot 4 = 4$. Since $[\mathrm{GL}_3(\mathbb F_5) : P_{1,2}] = \frac{(125 - 1)(125 - 5)(125 - 25)}{4 \cdot (24 \cdot 20) \cdot 25} = 31$, parabolic induction produces a generic character $\tau_L(f) = \mathrm{hc}_{1,2}(\chi_{X+2} \boxtimes \tau_{P_A})$ of degree $31 \cdot 4 = 124$, satisfying `degHcL`:
     $$\tau_L(f)(1) \cdot \mathrm{torusCard}(5, f) = 124 \cdot (5^1 - 1)(5^2 - 1) = 124 \cdot 96 = 11{,}904 = (5 - 1)(5^2 - 1)(5^3 - 1).$$
   - In `eSer_eq` (`AdmissibleLabelWeightsOfGreenCuspidalParametrisa.lean:233–250`), which consumes **all three clauses** (existence, injectivity, and exhaustion) together with $5 \le g$, compare $L = (\iota, \mathrm{gen})$ against $O := \mathrm{greenLab}(L')$ for $L' = (\iota, \mathrm{gen}')$. Under $O$, the **exact same** $124$-dimensional induced character and the **exact same** central Harish-Chandra series idempotent in $\mathbb C[\mathrm{GL}_3(\mathbb F_5)]$ are indexed not by $f$, but by $f'(X) = (X + 3)\,P_B(X) = (X + 3)(X^2 + X + 2)$. Because $\sigma_1(X + 3) = X + 2$ and $\sigma_2(P_B) = P_A$, the multiplicative extension $\operatorname{ext}\sigma$ (`AdmissibleLabelWeights…:116`) sends $f' \mapsto (X + 2)P_A = f$, and `eSer_eq` certifies $\mathrm{eSerO}(O, 3, f') = \mathrm{eSerC}(L, 3, \operatorname{ext}\sigma(f')) = \mathrm{eSerC}(L, 3, f)$.

4. *Why `Pin` needs a shift test at $(3, 2)$ and $(2, 6)$.* At $(g, n) = (3, 2)$, $N = 3^2 - 1 = 8$ and $\#D = \lvert\mathbb F_3^\times\rvert = 2$, so $2 n \cdot \#D = 2 \cdot 2 \cdot 2 = 8 = g^n - 1$: the pure Parseval bound $g^n - 1 \le \#D(\#A + \#B)$ is an **equality** and cannot by itself rule out two disjoint regular orbits $A, B$ whose difference vanishes outside $D$! `PairCheckThreeTwo.exc` breaks the tie with the shift $e = 2$ (divisible by $3^{2/2} - 1 = 2$): any character of $\mathbb F_9^\times$ raised to the $8$th power is $1$, and for the generator $\eta_0$ of $\widehat{\mathbb F_9^\times}$, $\eta_0^2\rvert_D \equiv 1$ because $z^2 = 1$ on $\mathbb F_3^\times$. By `PinChar.mul_mem`, if $\mathrm{dif}(A, B) = 0$ outside $D$, then $\mathrm{dif}(A, B) \cdot \eta_0^2 = \mathrm{dif}(A, B)$ everywhere on $\mathbb F_9^\times$, forcing both $A$ and $B$ to be closed under $+2 \bmod 8$ (`Cl 3 2 8 2 t`). Yet the three regular orbits modulo $8$ are $\{1, 3\}$, $\{5, 7\}$, and $\{2, 6\}$, and shifting by $+2 \bmod 8$ sends $3 \mapsto 5 \notin \{1, 3\}$, $7 \mapsto 1 \notin \{5, 7\}$, and $6 \mapsto 0 \notin \{2, 6\}$: **zero** regular orbits survive! Even more instructively, at $(g, n) = (2, 6)$ ($N = 63$, $\mathrm{bd}(2, 6) = (2^3 - 1) + (2^2 - 1) = 10$, $e = 21$), shifting modulo $63$ by $+21$ eliminates $8$ of the $9$ regular orbits of size $6$ and leaves the **single** surviving orbit $\{7, 14, 28, 56, 49, 35\}$ (the six primitive $9$th roots of unity in $\mathbb F_{64}^\times$, which form the union of the two cosets $7 + 21\mathbb Z$ and $14 + 21\mathbb Z$ modulo $63$); hence any two surviving regular orbits coincide, again contradicting $A \cap B = \emptyset$ (`Pair 2 6 63 21`).

---

#### Definitions

**Definition 13.8 (Coordinate-free naming predicates, representation-level cuspidal parametrizations, and `GreenSeriesSt`).** [Lean, read] Let $g$ be a prime (`Fact g.Prime`) and $n, d \ge 1$.

1. *Coordinate-free naming on the local Langlands side (`src/Development/AutomorphicArithmetic/Foundations/LocalLanglands/RecTTransport.lean:23–25, 99–124`).* Fix a finite field extension $K$ of $\mathbb F_g = \mathrm{ZMod}\,g$ of degree $\dim_{\mathbb F_g} K = n$, a multiplicative character $\theta : K^\times \to \mathbb C^\times$, and a finite-dimensional complex representation $\tau : \mathrm{FDRep}(\mathrm{GL}_n(\mathbb F_g), \mathbb C)$:
   - `Names g n θ τ` (`:23–25`) holds if for every matrix $y \in \mathrm{GL}_n(\mathbb F_g)$ whose characteristic polynomial is irreducible over $\mathbb F_g$ and every root $z \in K^\times$ of $\operatorname{charpoly}(y)$,
     $$\chi_\tau(y) = (-1)^{n-1} \sum_{j=0}^{n-1} \theta\!\left(z^{g^j}\right).$$
   - `Pin` (`:99–106`) asserts, for every prime $g$, $n > 0$, degree-$n$ extension $K/\mathbb F_g$, and regular $\theta : K^\times \to \mathbb C^\times$ (`IsRegularChar g n θ`, §13.3.1): **(i)** there exists $z \in K^\times$ with $\deg\operatorname{minpoly}_{\mathbb F_g}(z) = n$ and $\sum_{j < n} \theta(z^{g^j}) \neq 0$; and **(ii)** if $\theta' : K^\times \to \mathbb C^\times$ is also regular and $\sum_{j < n}\theta(z^{g^j}) = \sum_{j < n}\theta'(z^{g^j})$ for every $z \in K^\times$ of minimal-polynomial degree $n$, then $\theta' = \theta^{g^j}$ for some $j < n$.
   - `NameLaws` (`:108–117`) asserts four clauses for all such $(g, n, K)$: **(1) existence (`hNex`):** every cuspidal $\tau$ (`IsCusp τ.character`) admits a regular $\theta$ with `Names g n θ τ`; **(2) orbit uniqueness (`hNuniq`):** if regular $\theta, \theta'$ both name $\tau$, then $\theta' = \theta^{g^j}$ for some $j < n$; **(3) character determination (`hNchar`):** if cuspidal $\tau, \tau'$ are named by regular $\theta$ and by $\theta^{g^j}$ ($j \in \mathbb N$), then $\chi_{\tau'} = \chi_\tau$; and **(4) ring-isomorphism transport (`hNtr`):** for any ring isomorphism $e : K \simeq^{+*} K'$ into another $\mathbb F_g$-extension $K'$ and any $\theta' : (K')^\times \to \mathbb C^\times$, `Names g n θ' τ` implies `Names g n (θ'.comp (Units.map e)) τ`, and regularity of $\theta'$ implies regularity of $\theta' \circ e$.
   - `NameCentral` (`:119–124`) asserts that if $\tau$ is simple (`CategoryTheory.Simple τ`) and `Names g n θ τ` holds for a regular $\theta$, then every scalar matrix $c I_n$ ($c \in \mathbb F_g^\times$) acts on $\tau$ by $\theta(\iota_{K}(c))\,\mathrm{id}_\tau$.

2. *Representation-level cuspidal labels and `GreenCuspidal` (`src/Formalism/PadicSubsetSums/CentralIdempotents/IsConstituent.lean:135–214` and `src/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/GreenCuspidalIff.lean:8`).*
   - A **label convention** `C : LabelConv F` (`IsConstituent.lean:135–146`) over a finite field $F$ of cardinality $q$ packages an algebraically closed extension $\bar F$, an injective multiplicative lift $\iota : \bar F^\times \hookrightarrow \mathbb C^\times$, and norm-compatible cyclic generators $\mathrm{gen}(d) \in \bar F^\times$ of order $q^d - 1$ ($\mathrm{gen}(1) = \mathrm{gen}(d)^{(q^d-1)/(q-1)}$ for $d \ge 1$). Every `L : LabelDatum g` induces `conv L : LabelConv (ZMod g)` (`GreenCuspidal.lean:60–114`).
   - For a finite-dimensional complex module $W$ of $\mathrm{GL}_d(F)$, `HasCuspLabel C W P` (`IsConstituent.lean:148–157`) asserts that $P$ is monic, irreducible, different from $X$, and of degree $d$. It also asserts the trace formula $\chi_W(y)=(-1)^{d-1}\sum_{a<d}\iota(r)^{m q^a}$ for every root $r$ of $P$, every $y$ with irreducible characteristic polynomial, every root $z$ of that characteristic polynomial, and each $m$ with $\mathrm{gen}(d)^m=z$. The clauses of `CuspParam` impose simplicity and module cuspidality separately.
   - `CuspParam F C` (`IsConstituent.lean:183–191`) quantifies over $d\ge1$. It gives (A) a unique full label and the degree $\prod_{i=1}^{d-1}(q^i-1)$ for each simple cuspidal module, (B) a simple cuspidal realization of each legal label, and (C) an isomorphism whenever two simple cuspidal modules share a full label. The constructor `PendTie.greenO` takes this proposition as input and returns `LabelMap F C`, whose fields are specified in Definition 13.11(4).
   - `GlobalTheory.Published.GreenCuspidal : Prop` (`GreenCuspidalIff.lean:8`) is defined literally as `GlobalTheory.GLq.Green` (`LabelDatum.lean:108`, Definition 13.1).
   - `GlobalTheory.Published.GreenSeriesSt : Prop` (`GreenSeriesSt.lean:7–9`) asserts that for every prime $g$, `L : LabelDatum g`, and $N \ge 1$, there is an assignment $f \mapsto \tau(f)$ on squarefree degree-$N$ monic polynomials $f \in \mathrm{sqSet}(g, N)$ ($f(0) \neq 0$) such that each $\tau(f)$ is an irreducible generic character of $\mathrm{GL}_N(\mathbb F_g)$ (`IsIrr` and `IsGeneric`), $\tau(f)(1)\cdot\mathrm{torusCard}(g, f) = \prod_{i=1}^N (g^i - 1)$, and $\tau(f) = \tau(f') \implies f = f'$.

---

#### Lemmas and conditional main theorem

**Lemma 13.38 (Elliptic Parseval pinning `UpperTheory.Zero.LLC.pin` and the central scalar law `nameCentral`).** [Lean, read] *Both `Pin` (`PairCheckThreeTwo.lean:177–179`) and `NameCentral` (`NameCentral.lean:54–108`) hold unconditionally in the archive (using only Mathlib finite-field, character-orthogonality, and matrix-trace lemmas).*

*Proof.* Fix a prime $g$, $n > 0$, and a degree-$n$ extension $K/\mathbb F_g$, so $\lvert K^\times\rvert = g^n - 1$ (`card_unitsK`, `PairCheckThreeTwo.lean:47–49`).

*Step 1: Proper-subfield locus $D$ and numerical bounds (`PinFld.lean:54–194`, `PinNum.lean:7–253`).* Let $D := \{z \in K^\times : \deg\operatorname{minpoly}_{\mathbb F_g}(z) \neq n\}$. If $z \in D$, its minimal polynomial divides $X^{g^d} - X$ where $d = \deg\operatorname{minpoly}_{\mathbb F_g}(z)$ strictly divides $n$; picking a prime $p \mid (n/d)$, we have $d \mid (n/p)$ and hence $z^{g^{n/p} - 1} = 1$ (`pow_of_deg`, `PinFld.lean:54–94`). Therefore $D$ is contained in $\bigcup_{p \mid n} \{z \in K^\times : z^{g^{n/p} - 1} = 1\}$; since a polynomial of degree $g^{n/p} - 1$ over the field $K$ has at most $g^{n/p} - 1$ roots,
$$\#D \le \mathrm{bd}(g, n) := \sum_{p \in \mathrm{primeFactors}(n)} \left(g^{n/p} - 1\right) \le 2 g^{\lfloor n/2 \rfloor}$$
(`exists_D`, `PinFld.lean:96–138`; `bd_le`, `PinNum.lean:16–45`, bounding the largest prime-divisor term $g^{\lfloor n/2\rfloor} - 1$ plus at most $\lfloor n/2\rfloor$ smaller powers $\le g^{\lfloor n/2\rfloor - 1}$). Elementary induction in `PinNum.lean` then establishes two strict inequalities:
- `one_bd` (`:240–253`): $n \cdot \mathrm{bd}(g, n) + 1 < g^n$ for **every** $g \ge 2$ and $n \ge 1$;
- `two_bd` (`:211–238`, via `big` at `:47–209`): $2 n \cdot \mathrm{bd}(g, n) + 1 < g^n$ for every prime $g$ and $n \ge 1$ **except** the four pairs $(g, n) \in \{(2, 2), (3, 2), (2, 4), (2, 6)\}$.

*Step 2: Parseval vs. $L^\infty$ support inequality (`PinChar.lean:10–109`).* For disjoint subsets $A, B \subseteq \operatorname{Hom}(K^\times, \mathbb C^\times)$, define $\mathrm{dif}(A, B)(z) := \sum_{\chi \in A} \chi(z) - \sum_{\chi \in B} \chi(z)$ (`:33–35`). Every unit character takes values on the unit circle ($\lvert\chi(z)\rvert = 1$, `norm_char`, `:10–21`), and character orthogonality on the finite abelian group $K^\times$ gives $\sum_{z \in K^\times} \chi_1(z)\overline{\chi_2(z)} = \lvert K^\times\rvert\,\delta_{\chi_1, \chi_2}$ (`sum_mul_conj`, `:22–31`). Because $A \cap B = \emptyset$, expanding $\sum_{z \in K^\times} \lvert\mathrm{dif}(A, B)(z)\rvert^2$ kills all cross terms and yields exact Parseval norm (`parseval`, `:52–85`):
$$\sum_{z \in K^\times} \lvert\mathrm{dif}(A, B)(z)\rvert^2 = (g^n - 1)\,(\#A + \#B).$$
If $\mathrm{dif}(A, B)(z) = 0$ for every $z \notin D$ and $\#A + \#B > 0$, then the entire $L^2$ mass sits on $D$, where the triangle inequality bounds each summand by $\lvert\mathrm{dif}(A, B)(z)\rvert \le \#A + \#B$. Hence $(g^n - 1)(\#A + \#B) \le \#D \cdot (\#A + \#B)^2$; canceling $\#A + \#B > 0$ gives (`card_le`, `:87–109`):
$$g^n - 1 \le \#D \cdot (\#A + \#B).$$

*Step 3: Proof of `Pin.1` and `Pin.2` (`PairCheckThreeTwo.lean:51–179`).* For a regular character $\theta$, its Frobenius orbit $A = \mathrm{cj}(\theta) := \{\theta^{g^j} : j < n\}$ has cardinality $\#A = n$ (`card_cj`, `PinFld.lean:147–153`).
- Applying Step 2 with $B = \emptyset$: if $\sum_{j < n}\theta(z^{g^j}) = 0$ for all $z \notin D$, then $g^n - 1 \le n\,\#D \le n\,\mathrm{bd}(g, n)$, contradicting `one_bd` ($n\,\mathrm{bd}(g, n) + 1 < g^n$). This proves `Pin.1` (`main` first branch, `PairCheckThreeTwo.lean:104–120`).
- Suppose next that regular $\theta, \theta'$ have identical orbit sums outside $D$, and assume for contradiction that $\theta' \notin \mathrm{cj}(\theta)$. Then $A = \mathrm{cj}(\theta)$ and $B = \mathrm{cj}(\theta')$ are **disjoint** orbits of size $n$ (`disj_cj`, `PinFld.lean:176–194`), so $\#A + \#B = 2n$ and $\mathrm{dif}(A, B)$ vanishes outside $D$. Whenever $(g, n) \notin \{(2, 2), (3, 2), (2, 4), (2, 6)\}$, Step 2 gives $g^n - 1 \le 2n\,\#D \le 2n\,\mathrm{bd}(g, n)$, contradicting `two_bd` (`PairCheckThreeTwo.lean:121–150`).
- At the four exceptional pairs $(2, 2), (3, 2), (2, 4), (2, 6)$, `exc` (`:51–99`) chooses a generator $\eta_0$ of the cyclic dual group $\operatorname{Hom}(K^\times, \mathbb C^\times)$ (`exists_gen_char`, `PinFld.lean:9–52`) and sets $e := 1, 2, 3, 21$ respectively. In each case $(g^{n/p} - 1) \mid e$ for every prime $p \mid n$, so $\eta_0^e(z) = 1$ on $D$ by `pow_of_deg`. Since $\mathrm{dif}(A, B)(z) = 0$ outside $D$, we have $\mathrm{dif}(A, B)(z)\,\eta_0^e(z) = \mathrm{dif}(A, B)(z)$ for **all** $z \in K^\times$! Taking the inner product against $\chi \cdot \eta_0^e$ for $\chi \in A$ (`mul_mem`, `PinChar.lean:110–133`) gives $\langle \mathrm{dif}(A, B), \chi \cdot \eta_0^e\rangle = \langle \mathrm{dif}(A, B)\,\eta_0^e, \chi \cdot \eta_0^e\rangle = \langle \mathrm{dif}(A, B), \chi\rangle = 1 \neq 0$, which forces $\chi \cdot \eta_0^e \in A$ (since elements of $B$ have inner product $-1$ and others $0$). Writing $\theta = \eta_0^t$ and $\theta' = \eta_0^{t'}$, both $t$ and $t'$ satisfy `Reg g n (g^n-1) t ∧ Cl g n (g^n-1) e t` (shift closure under $+e \bmod (g^n - 1)$). Finite kernel evaluation (`pairCheck_two_two`, `pairCheck_three_two`, `pairCheck_two_four`, `pairCheck_two_six`, `:29–41`) verifies `Pair`: for $(2, 2), (3, 2), (2, 4)$ no regular exponent is $+e$-closed, while for $(2, 6)$ only the single orbit $\{7, 14, 28, 56, 49, 35\} \bmod 63$ is $+21$-closed, so in all four cases $t' \equiv t g^j \pmod{g^n - 1}$, proving `Pin.2`.

*Step 4: Proof of `nameCentral` from `Pin.1` (`NameCentral.lean:15–108`).* Let $\tau$ be simple and named by a regular $\theta : K^\times \to \mathbb C^\times$, and let $c \in \mathbb F_g^\times$. Because $c I_n$ lies in the center of $\mathrm{GL}_n(\mathbb F_g)$, $\tau(c I_n)$ is a $\mathrm{GL}_n(\mathbb F_g)$-equivariant endomorphism of the simple module $\tau$; over the algebraically closed field $\mathbb C$, Schur's lemma (`schur_scalar`, `:15–24`) gives $\tau(c I_n) = \alpha\,\mathrm{id}_\tau$ for some scalar $\alpha \in \mathbb C$. Choose an $\mathbb F_g$-basis $b$ of $K$, so left multiplication on $K$ defines an injective homomorphism $L : K^\times \to \mathrm{GL}_n(\mathbb F_g)$ whose characteristic polynomial on $x \in K^\times$ equals the algebra characteristic polynomial of $x$ (`charpoly_lmul`, `:26–34`). By `Pin.1`, pick $z \in K^\times$ with $\deg\operatorname{minpoly}_{\mathbb F_g}(z) = n$ and $S := \sum_{j < n}\theta(z^{g^j}) \neq 0$. Scaling by $c \in \mathbb F_g^\times$ preserves minimal-polynomial degree (`natDegree_smul`, `:36–52`), so both $L(z)$ and $L(c z) = (c I_n)\,L(z)$ have irreducible degree-$n$ characteristic polynomials with roots $z$ and $c z$. On the one hand, $\tau(L(c z)) = \tau(c I_n)\,\tau(L(z)) = \alpha\,\tau(L(z))$ has trace $\alpha\,\chi_\tau(L(z)) = \alpha\,(-1)^{n-1} S$. On the other hand, `Names` applied to $L(c z)$ and $(c z)^{g^j} = c\,z^{g^j}$ ($c \in \mathbb F_g^\times$) gives
$$\chi_\tau(L(c z)) = (-1)^{n-1} \sum_{j < n} \theta(c)\,\theta\!\left(z^{g^j}\right) = \theta(c)\,(-1)^{n-1} S.$$
Since $(-1)^{n-1} S \neq 0$, canceling it yields $\alpha = \theta(c)$, i.e. $\tau(c I_n) = \theta(c)\,\mathrm{id}_\tau$. $\square$

**Lemma 13.39 (Small-exponent regularity and Newton power-sum label uniqueness for all $q \ge 2$).** [Lean, read] *Let $F$ be any finite field of cardinality $q \ge 2$, let $C : \mathrm{LabelConv}\,F$, and let $d \ge 1$.*

1. *(`reg_small_lemma_4`, `CuspidalLabelUnique.lean:278–309`; `natDegree_minpoly_gen_pow`, `CuspidalLabelPolynomialUniqueAllPrimes.lean:53–101`.) For every integer $1 \le j \le d$, the power $\mathrm{gen}(d)^j \in \bar F^\times$ is regular over $F$, so its minimal polynomial over $F$ is monic irreducible of degree $d$ and occurs as the characteristic polynomial of an elliptic matrix $y_j \in \mathrm{GL}_d(F)$ (`exists_elliptic`, `CuspidalLabelUnique.lean:209–242`).*
2. *(`hasCuspLabel_unique`, `CuspidalLabelUnique.lean:360–406`, and `LabelUniqueAll.label_eq`, `CuspidalLabelPolynomialUniqueAllPrimes.lean:103–153`.) On a module $W$ of $\mathrm{GL}_d(F)$, $\mathrm{HasCuspLabel}\,C\,W\,P$ and $\mathrm{HasCuspLabel}\,C\,W\,P'$ imply $P = P'$ (and if $\mathrm{HasCuspLabel}\,C\,W'\,P'$ holds with $\chi_W = \chi_{W'}$, transporting $P'$ to $W$ via `hasCuspLabel_of_character` likewise gives $P = P'$; at character level over $\mathbb F_g$, `IsCuspOf L P χ` and `IsCuspOf L P' χ` imply $P = P'$). No restriction $q \ge 5$ and no cuspidal exhaustion hypothesis are used.*

*Proof.* (1) Suppose $(\mathrm{gen}(d)^j)^{q^e} = \mathrm{gen}(d)^j$ for some $1 \le e < d$. Because $\mathrm{gen}(d)$ has multiplicative order $q^d - 1$, this means $j q^e \equiv j \pmod{q^d - 1}$. In `reg_small_lemma_4` (`CuspidalLabelUnique.lean:278–309`), if $2 e > d$, multiplying both sides by $q^{d - e}$ and using $q^d \equiv 1 \pmod{q^d - 1}$ gives $j q^{d - e} \equiv j \pmod{q^d - 1}$ with $1 \le d - e$ and $2(d - e) \le d$ (equivalently, in `natDegree_minpoly_gen_pow`, `CuspidalLabelPolynomialUniqueAllPrimes.lean:65–101`, $e_0 := \deg\operatorname{minpoly}_{\mathbb F_g}(\mathrm{gen}(d)^j)$ properly divides $d$, so $2 e_0 \le d$ directly). Thus we have an integer $e'$ with $1 \le e'$ and $2 e' \le d$ such that $(q^d - 1) \mid j(q^{e'} - 1) > 0$. Since $q \ge 2$ and $d \le 2(d - e') \le 2^{d - e'} \le q^{d - e'}$, we have $d q^{e'} \le q^d$, whence
$$0 < j\!\left(q^{e'} - 1\right) \le d\!\left(q^{e'} - 1\right) = d q^{e'} - d \le q^d - d < q^d - 1,$$
contradicting $(q^d - 1) \mid j(q^{e'} - 1)$ (`small_lt_lemma_3`, `:244–276`). Hence the $d$ Frobenius conjugates $(\mathrm{gen}(d)^j)^{q^a}$ ($a < d$) are pairwise distinct (`regular_iff_degree`, `:118–177`), giving a degree-$d$ monic irreducible minimal polynomial realized as the characteristic polynomial of an elliptic matrix $y_j \in \mathrm{GL}_d(F)$ (`exists_elliptic`, `:209–242`).

(2) Let $r, r' \in \bar F^\times$ be roots of $P$ and $P'$ (`exists_root`, `:179–207`), and set $u_a := \iota(r^{q^a})$, $v_a := \iota((r')^{q^a}) \in \mathbb C$ for $0 \le a < d$. Evaluating $\chi_W(y_j) = \chi_{W'}(y_j)$ via `HasCuspLabel` at $k = j$ for each $1 \le j \le d$ and canceling $(-1)^{d-1} \neq 0$ equates the first $d$ power sums:
$$\sum_{a=0}^{d-1} u_a^j = \sum_{a=0}^{d-1} v_a^j \qquad (1 \le j \le d).$$
Specializing Mathlib's multivariate Newton recurrence `MvPolynomial.mul_esymm_eq_sum` (`Mathlib/RingTheory/MvPolynomial/Symmetric/NewtonIdentities.lean:225`) over the characteristic-zero field $\mathbb C$ expresses $m \cdot e_m(u_0, \dots, u_{d-1})$ for each $1 \le m \le d$ inductively in terms of $e_0, \dots, e_{m-1}$ and the power sums $p_1, \dots, p_m$ (`esymm_eq_of_psum_eq`, `CuspidalLabelPolynomialUniqueAllPrimes.lean:17–27`; `multiset_eq_of_psum_lemma_5`, `CuspidalLabelUnique.lean:311–358`). Dividing by $m \neq 0$ in $\mathbb C$ gives $e_m(u) = e_m(v)$ for all $1 \le m \le d$, hence $\prod_{a < d} (X - u_a) = \prod_{a < d} (X - v_a)$ in $\mathbb C[X]$. Evaluating at $X = u_0 = \iota(r)$ gives $0 = \prod_{a < d} (\iota(r) - \iota((r')^{q^a}))$, so $\iota(r) = \iota((r')^{q^a})$ for some $a < d$. Injectivity of $\iota : \bar F^\times \hookrightarrow \mathbb C^\times$ implies $r = (r')^{q^a}$; since $P$ and $P'$ are monic irreducible over $F$ and $(r')^{q^a}$ is a root of $P'$, we conclude $P = \operatorname{minpoly}_F(r) = \operatorname{minpoly}_F((r')^{q^a}) = P'$. $\square$

**Theorem 13.40 (Conditional main theorem: coordinate-free `nameLaws`, representation-level `PM.greenCuspidal`, convention re-choice, and consumer ledger).** [Lean, read] *Let $g$ be prime, inheriting `PM.greenRegularCharacters` (`GreenCuspidalCharsByRegularCharsProof.lean:137`), `isCharacter_cuspidal_rootSum_regular`, `(I1)`–`(I2)`, and `(I4)`–`(I9)` at the conditional depths established in Sections 13.4.4–13.4.11.*

- **(A) Coordinate-free naming laws and local Langlands wiring (`NameLaws.lean:78–123`, `CentralUnit.lean:39–202`, `ParUniq.lean:15–53`).** *`UpperTheory.Zero.LLC.nameLaws` holds (consuming only `PM.greenRegularCharacters` and Lemma 13.38). Downstream in the depth-zero local Langlands chain for Chapter 12 (`P15`), `parEx` consumes Clauses 1, 4, 2 of `nameLaws` together with `nameCentral` (proving that the local parameter `TypeAt y V` is independent of the auxiliary unramified extension $D$), while `parUniq` consumes Clauses 1 and 3 (proving uniqueness and injectivity of the cuspidal Weil–Deligne parameter).*
- **(B) Representation-level parametrization and its Green character laws.** Use **(U1)**, converse regular-exponent existence (§13.4.14), **(U2)**, determination by regular elliptic values (§13.4.13), **(U3)**, cuspidality from all standard maximal radical sums ([§13.4.16](#13416-cuspidality-from-unipotent-radical-sums), Theorem 13.64), and **(U4)**, the central-idempotent package (§13.4.15). These inputs have conditional local R3 scope. With the root-sum, primitivity, elliptic and identity-value suppliers in the proof, `GreenAll.cuspParam_all C` proves `CuspParam K C` for any finite field $K$ and convention $C$. Specialize to $K=\mathbb F_g$, with $g$ prime, and $C=\mathrm{conv}(L)$ for any `LabelDatum g`. Then for each $d\ge1$, `PM.greenCuspidal` gives a family $P\mapsto\tau(P)$ of functions on $\mathrm{GL}_d(\mathbb F_g)$ with three laws.
  1. **Existence and degree.** For each legal $P$, `IsCuspOf L P (τ P)` and $\tau(P)(1)=\prod_{i=1}^{d-1}(g^i-1)$.
  2. **Injectivity.** For legal $P,P'$, equality $\tau(P)=\tau(P')$ implies $P=P'$.
  3. **Exhaustion.** For every $\chi$ satisfying `IsCusp`, there is a legal $P$ with $\chi=\tau(P)$.

- **(C) Re-choice well-definedness and downstream `GreenCuspidal` consumers.** *Changing the residue-field model $e : K \xrightarrow{\sim} K'$ pulls regular Frobenius orbits back via $\theta' \mapsto \theta' \circ e$ while fixing the character $\chi_\tau$ (Part A). Changing a concrete datum $L = (\iota, \mathrm{gen})$ to $L' = (\iota^a, \mathrm{gen}^b)$ ($a, b \in (\mathbb Z/(g^d - 1)\mathbb Z)^\times$) moves a label root by $x' = x^{a^{-1} b}$ (`exists_beta`, §13.4.9; specializing to $x' = x^{a^{-2}}$ when `rootC` is held fixed so $b \equiv a^{-1}$), and more generally between **any** abstract `(C, O : LabelMap (ZMod g) C)` and `L : LabelDatum g`, `exists_perm_deg` / `exists_perm` (`AdmissibleLabelWeights…:50–114`) constructs a degree-preserving bijection $\sigma$ on prime labels such that `IsCuspOf L (σ (O.lab d V)) V.character` for every simple cuspidal module $V$ of rank $d$. Across the three main-path consumers of `PM.greenCuspidal`:*
  1. `GreenSeries.green_series` *(`ProdFactorsOfMonic.lean:243–351`, supplying `green_series_st_of_literature` at `EveryCharacterOfLiteratureOfVWin.lean:401, 728, 790`) **discards exhaustion** (`:251`), consuming only **existence + degree and injectivity** (plus named Mackey/Whittaker interfaces `[Lean]`) to prove `GreenSeriesSt` for all primes $g$.*
  2. `cuspParam_of_green` *(`CuspParamOfGreenParametrisation.lean:106–138`) **discards `h2`** (`:110`), combining **existence + degree, exhaustion, and Lemma 13.39 (`LabelUniqueAll.label_eq`)** to construct `CuspParam` for arbitrary `(t, ζ)` (`IsGenSys ζ`), aligning `eSerC = eSerO` in `ExistsGreenCuspidalLabellingSameGenerators.lean:33` and `ExistsTameGeneratorsGreenCuspidalLabelling.lean:40`.*
  3. `exists_perm_deg`, `exists_perm`, and `eSer_eq` *(`AdmissibleLabelWeights…:50–250`, fed by `green_cuspidal_of_literature` at `EveryCharacterOfLiteratureOfVWin.lean:397, 668`) consume **all three clauses** (existence, injectivity, and exhaustion) at `:56` to build $\sigma$ for all primes $g$, and then invoke the named series-label uniqueness interface `harishChandraSeriesLabel_exists_unique_GLn` (`[Lean]`, requiring $5 \le g$) at `:239` to transport central Harish-Chandra idempotents via $\mathrm{eSerO}(O, r, f) = \mathrm{eSerC}(L, r, \operatorname{ext}\sigma(f))$.*

*Proof.* **Part (A) (`NameLaws.lean:11–123`).** Unpack `⟨τF, hτ1, hτ2, hτ3⟩ := PM.greenRegularCharacters g n hn K hK` (`:81`) and `hpin := UpperTheory.Zero.LLC.pin` (`:90`, Lemma 13.38).
- *Helper 1 (`exists_elt`, `:11–36`):* Given any $z \in K^\times$ with $\deg\operatorname{minpoly}_{\mathbb F_g}(z) = n$, the power basis of $\mathbb F_g[z] = K$ transports left multiplication by $z$ via `Algebra.leftMulMatrix` to a matrix $y \in \mathrm{GL}_n(\mathbb F_g)$ whose characteristic polynomial equals $\operatorname{minpoly}_{\mathbb F_g}(z)$, which is irreducible with root $z$.
- *Helper 2 (`regular_pow`, `:37–76`):* Since $\lvert K^\times\rvert = g^n - 1$, Fermat/Lagrange gives $\theta^{g^n} = \theta$ (`pow_period`, `:37–49`), so $\theta^{g^j} = \theta^{g^{j \bmod n}}$ (`pow_mod`, `:57–61`) and $\theta^{g^j}$ remains regular whenever $\theta$ is regular (`:62–76`).
- *Clause 2 (`huniq`, `:87–94`):* Suppose regular $\theta, \theta'$ both satisfy `Names g n _ τ`. For every $z \in K^\times$ of minimal-polynomial degree $n$, `exists_elt` produces an elliptic $y \in \mathrm{GL}_n(\mathbb F_g)$ with root $z$, so $(-1)^{n-1}\sum_{j < n}\theta(z^{g^j}) = \chi_\tau(y) = (-1)^{n-1}\sum_{j < n}\theta'(z^{g^j})$. Canceling $(-1)^{n-1} \neq 0$ and applying `hpin.2` (Lemma 13.38) yields $j < n$ with $\theta' = \theta^{g^j}$.
- *Clause 1 (`hNex`, `:102–103`) and Clause 3 (`hNchar`, `:94–100, 104–105`):* By exhaustion `hτ3`, for every cuspidal $\tau$ there is a regular $\theta_0$ with `τ.character = τF θ_0`; since `(hτ1 θ_0 hθ_0).2.2` gives the elliptic trace formula for `τF θ_0`, $\theta_0$ names $\tau$, proving Clause 1. Next, the key internal step `hchar` (`:94–100`) shows that **any** regular $\theta$ naming a cuspidal $\tau$ satisfies `τ.character = τF θ`: pick $\theta_0$ from `hτ3` with `τ.character = τF θ_0`; then both $\theta$ and $\theta_0$ name $\tau$, so `huniq` (`hpin.2`) gives $\theta_0 = \theta^{g^j}$ for some $j < n$, and the **reverse** orbit implication `(hτ2 θ θ_0 hθ hθ_0).mpr ⟨j, hj, hθ_0⟩` gives `τF θ = τF θ_0 = τ.character` (note that `hτ2.mp` is never invoked!). If now cuspidal $\tau, \tau'$ are named by regular $\theta$ and $\theta^{g^j}$ ($j \in \mathbb N$), reducing $j \bmod n$ via `pow_mod` and `regular_pow` makes $\theta^{g^{j \bmod n}}$ regular, `hchar` gives `τ.character = τF θ` and `τ'.character = τF (θ^{g^{j \bmod n}})`, and `hτ2.mpr` equates them, proving Clause 3.
- *Clause 4 (`hNtr`, `:106–123`):* Let $e : K \simeq^{+*} K'$ be a bare ring isomorphism. By `RingHom.ext_zmod` (`Mathlib/Data/ZMod/Basic.lean:1096`), $e$ automatically commutes with `algebraMap (ZMod g) _` (`:108–109`), turning $e$ into an $\mathbb F_g$-algebra equivalence $e_A : K \simeq_A K'$. Thus any root $z \in K^\times$ of irreducible $\operatorname{charpoly}(y)$ maps to a root $e(z) \in (K')^\times$ of the same polynomial over $\mathbb F_g$, and `e(z^{g^j}) = e(z)^{g^j}` transports the elliptic sum of $\theta'$ on $K'$ to that of $\theta' \circ e$ on $K$; similarly $(\theta' \circ e)^{g^i} = (\theta' \circ e)^{g^j}$ pushes forward along surjective `Units.map e` to $(\theta')^{g^i} = (\theta')^{g^j}$, giving $i = j$.
- *Downstream wiring into `parEx` and `parUniq`:* In `CentralUnit.lean:76–77`, `parEx` instantiates `nameLaws` on the residue fields of two auxiliary unramified extensions $D_1, D_2$ of degree $n$: Clause 1 names the finite-level cuspidal Bushnell–Kutzko type, `nameCentral` (`:133`) identifies its central restriction on residue units with $\theta\rvert_{\mathbb F_g^\times}$ so it glues to the uniformizer action, and when comparing $D_1$ with $D_2$ along a residue isomorphism (`:188–189`), Clause 4 (`hNtr`) pulls the second regular name back to the first residue field where Clause 2 (`hNuniq`) places both names in one Frobenius orbit, proving well-definedness of `TypeAt y V`. In `ParUniq.lean:27–53`, if two representations share the same `TypeAt` parameter, `parUniq` unpacks Clause 1 (`:29`) to name their depth-zero cuspidal types, matches Frobenius orbits of regular characters on residue units and central uniformizers, and invokes Clause 3 (`hNchar`, `:46`) to deduce equality of cuspidal characters and equivalence of representations. Both feed `GoodMap.lean:144` → `CuspEx.lean:168` → `RecTExists.lean:20` (Chapter 12, `P15`).

**Part (B).** Write $h_A,h_B,h_C$ for the three clauses of `GreenAll.cuspParam_all C`, in the order of Definition 13.8. Theorem 13.60 proves this assembly and its return to the label map. The character family chooses a simple cuspidal module $\sigma(P)$ with full label $P$ from $h_B$ for each legal $P$, and sets $\tau(P)=\chi_{\sigma(P)}$ there and zero otherwise (`GreenCuspidal.lean:272–278`).
1. **Existence and degree.** The realization in $h_B$ uses regularity of a generator exponent for a root of $P$, the signed root-sum character and its norm, and primitivity followed by **(U3)** (`ExistsCuspidalWithLabel.lean:76–104`). Elliptic evaluation gives the full label. The already cuspidal module has zero standard fixed spaces, so taking the trace of the radical average gives the required zeros at the Levi identity. The elliptic formula converts to `thetaOf` in the $L$ convention (`GreenCuspidal.lean:146–166,198–256`). The degree comes from $h_A$, which uses **(U1)** and the identity-value formula (`CuspidalParametrization.lean:50–71`).
2. **Injectivity.** The equality of characters transports the full label $P'$ to $\sigma(P)$ by rewriting its trace clause (`hasCuspLabel_of_character`, `GreenCuspidal.lean:258–266`). The unique-label clause of $h_A$, supplied by Lemma 13.39, equates $P$ and $P'$ (`:286–290`).
3. **Exhaustion.** Choose a simple module $V$ with character $\chi$. For each $0<a<d$, `res_eq_zero_iff` identifies the restriction zero at the Levi identity with the $U_a$-sum zero by cancelling $g^{-a(d-a)}$. The direct production call to **(U3)** at `GreenCuspidal.lean:170` gives module cuspidality. The existing-module clause $h_A$ gives $P$ via **(U1)**. Apply $h_C$ to the two full labels on $V$ and $\sigma(P)$, using **(U2)** and **(U4)** to obtain the isomorphism. Its character equality gives $\chi=\tau(P)$ (`:291–301`).

**Part (C) (Convention re-choice and the three `GreenCuspidal` consumers).**
1. *`GreenSeries.green_series` (`ProdFactorsOfMonic.lean:243–351`):* Given `hG : GreenCuspidal`, line `:251` writes `obtain ⟨τ, h1, h2, -⟩ := hG.green g L d hd`, **explicitly dropping the third (exhaustion) component**. To each squarefree degree-$N$ monic polynomial $f \in \mathrm{sqSet}(g, N)$ ($f(0) \neq 0$), `Q f` orders the distinct monic irreducible factors $P_1, \dots, P_r$ of $f$ (`Prod.lean`), attaches the cuspidal characters $\tau_{d_i}(P_i)$ from `h1`, and forms the parabolically induced character $\mathrm{hcL}(Q(f), N)$. Using the named Whittaker and Mackey interfaces `[Lean]` (`wh_cusp_eq_one`, `wh_hcT`, `ip_hcL_cusp`, `hc_degree`), `whHcL` (`:112–137`) shows that $\mathrm{hcL}(Q(f), N)$ has Whittaker dimension $1$, while `genericOfWh` (`:67–98`) shows that for *distinct* prime factors (`Pairwise Ne` from squarefreeness of $f$) the Mackey self-pairing is $1$, so $\mathrm{hcL}(Q(f), N)$ is **irreducible and generic**! Its degree satisfies `degHcL` (`:139–187`) by multiplying the cuspidal degrees $\prod_{j < d_i}(g^j - 1)$ from `h1` against $[\mathrm{GL}_N(\mathbb F_g) : P_{d_1,\dots,d_r}]$. Finally, if $\mathrm{hcL}(Q(f), N) = \mathrm{hcL}(Q(f'), N)$, `labelsOfEq` (`:189–241`, using Mackey intertwining `ip_hcL_cusp` and **injectivity `h2`** on each cuspidal block) proves that the multisets of prime factors coincide; since $f$ and $f'$ are monic and squarefree, $f = \prod P_i = f'$. Wrapped via `PositivityTheory.Prw.greenSeriesSt_of` (`BridgesAut.lean:49`), this supplies `green_series_st_of_literature` (`EveryCharacterOfLiteratureOfVWin.lean:401, 728, 790`).
2. *`cuspParam_of_green` (`CuspParamOfGreenParametrisation.lean:106–138`):* Given any embedding $t : \overline{\mathbb F_g}^\times \hookrightarrow \mathbb C^\times$ and norm-compatible generator system $\zeta$ (`IsGenSys ζ`), `datum t hζ` (`:20–27`) packages `(t, ζ)` into a `LabelDatum g`. Line `:110` unpacks `obtain ⟨τ, hτ, -, hall⟩ := hG g (datum t ht ζ hζ) d hd` — **dropping `h2`** — and proves the three-clause proposition `CuspParam (ZMod g) (convC t ht ζ hζ)` (`:112–138`): for clause 1 (`:113–123`), given a simple cuspidal $V$, the finite cuspidal bridge and **exhaustion `hall`** (`:114`) supply $Q$ with $\chi_V = \tau(Q)$, `hasCuspLabel_iff` (`:70–93`, applied at `:116–117`) gives `HasCuspLabel`, **Lemma 13.39 (`LabelUniqueAll.label_eq`, `:111, :118`)** gives uniqueness, and evaluating at $1$ (`:120–123`) gives the degree; for clause 2 (`:124–129`), `hτ P` unpacks a simple realization $V$ for each legal $P$ and converts its character properties via the finite cuspidal bridge and `hasCuspLabel_iff`; for clause 3 (`:130–138`), two simple cuspidal modules $V, W$ sharing full label $P$ map via `hall` and `LabelUniqueAll.label_eq` (`:132–135`) to the same character $\tau(Q) = \tau(Q')$, and `nonempty_iso_of_character` (`:95–104`, called at `:136`) upgrades character equality to `Nonempty (V ≅ W)`. This feeds `exists_greenLab` (`ExistsGreenCuspidalLabellingSameGenerators.lean:33`) and `exists_tame_generators_cuspidal_labelling` (`ExistsTameGeneratorsGreenCuspidalLabelling.lean:40`).
3. *`exists_perm_deg`, `exists_perm`, and `eSer_eq` (`AdmissibleLabelWeightsOfGreenCuspidalParametrisa.lean:50–250`):* Let $C : \mathrm{LabelConv}(\mathrm{ZMod}\,g)$, $O : \mathrm{LabelMap}(\mathrm{ZMod}\,g)\,C$, and $L : \mathrm{LabelDatum}\,g$. In `exists_perm_deg` (`:50–87`), line `:56` unpacks **all three clauses** `⟨τ, h1, h2, h3⟩ := hG g L d hd`:
   - For each legal $L$-label $P$, $h_1$ supplies a simple realization $W(P)$ of $\tau(P)$, and the named finite cuspidal bridge makes $W(P)$ cuspidal. Map $P$ to $O.\mathrm{lab}(d,W(P))$, which is legal by `lab_spec`. If two images agree, `lab_inj` gives a module isomorphism and hence equal characters. Then $h_2$ equates the original labels. The legal degree-$d$ labels on the two sides form the same finite set, so the injection is a bijection $e$.
   - For any simple cuspidal $V$, $h_3$ applied via the finite cuspidal bridge gives a legal $P$ with $\chi_V=\tau(P)$. The proof calls `iso_of_char` for $V$ and $W(P)$, then `lab_iso` to get $O.\mathrm{lab}(d,V)=e(P)$. Thus $\sigma=e^{-1}$ carries this abstract label to $P$ and gives `IsCuspOf L (σ (O.lab d V)) V.character`.
   The degreewise inverses assemble by evaluating each at the degree of its input (`exists_perm`, `:89–100`). The map `ext σ` extends the change to the product of normalized irreducible factors. The proof `exists_labelO` (`:210–231`) extracts an abstract label from a given character decomposition. At `:239`, `eSer_eq` uses `harishChandraSeriesLabel_exists_unique_GLn` ([Lean], with $5 \le g$) to identify its transported product with the prescribed concrete label. It follows by summing the same central idempotents that for every monic polynomial $f$ of degree $r$ with $f(0) \neq 0$,
   $$\mathrm{eSerO}(O, r, f) = \mathrm{eSerC}\!\left(L, r, \operatorname{ext}\sigma(f)\right). \qquad \square$$

---

#### Remarks

1. *Comparison with Green (1955), §§7–8 (`[Green1955]`, printed pp. 437–445).* In Green's paper, a degree-$k$ Frobenius orbit in $\mathbb F_{q^k}^\times$ is called a *$k$-simplex* $\mathfrak f$ (`Definition 7.3`, p. 438; roots of a monic irreducible polynomial $f \in \mathbb F_q[X]$ of degree $k$ are dual to $k$-simplexes via `Lemma 7.6`, pp. 439–440). Green defines the *primary irreducible* (cuspidal) character $(-1)^{k-1} J_k(1) = (-1)^{k-1} I_k^1[\{1\}]$ in `Theorem 12` (p. 439) and `Lemma 7.7` (p. 441): it vanishes on every class whose characteristic polynomial involves two or more distinct irreducible factors, whereas on any elliptic element of irreducible degree-$k$ characteristic polynomial $g$ with root $\xi \in \mathbb F_{q^k}^\times$ it takes the Frobenius-orbit sum $(-1)^{k-1}\sum_{j < k}\theta(\xi^{q^j})$ (generally nonzero even when $g$ differs from the label polynomial; see Example 13.42 in [§13.4.13](#13413-elliptic-character-formulas-and-determination-of-cuspidal-characters-on-regular-elliptic-elements)). In `Theorem 13` (pp. 441–442) and `§8` (`Lemma 8.3`, `Theorem 14`, pp. 443–444), Green constructs all irreducible characters of $\mathrm{GL}_n(\mathbb F_q)$ by forming parabolic "compound characters" $\chi_1 \circ \dots \circ \chi_h$ indexed by partition-valued functions $\nu(\mathfrak f)$ with $\sum_{\mathfrak f} k(\mathfrak f)\lvert\nu(\mathfrak f)\rvert = n$. Notice how `GreenSeries.green_series` (`ProdFactorsOfMonic.lean:243`) carves out the exact **squarefree generic slice** of Green's Theorem 14 where every $\nu(\mathfrak f)$ has size $0$ or $1$: when the cuspidal blocks $P_1, \dots, P_r$ are pairwise distinct (`f ∈ sqSet g N`), the parabolic compound character $\tau(P_1) \circ \dots \circ \tau(P_r) = \mathrm{hcL}(Q(f), N)$ is **already irreducible** without needing Green's $S$-function decomposition of repeated blocks, and requires only existence + degree and injectivity of cuspidal labels!
2. *Why `NameLaws` avoids `LabelDatum` (`[BushnellKutzko1993]`).* In Bushnell–Kutzko's classification of depth-zero supercuspidal representations of $\mathrm{GL}_n(E_w)$ (`[BushnellKutzko1993]`, Chs. 5–6), a maximal unramified elliptic torus $E'/E_w$ inside $\mathrm{GL}_n(E_w)$ embeds $\mathcal O_{E'}^\times / (1 + \mathfrak p_{E'}) \cong K^\times$ into $\mathrm{GL}_n(\mathbb F_g)$ only up to $\mathrm{GL}_n(\mathbb F_g)$-conjugacy and $\mathrm{Gal}(K/\mathbb F_g)$-automorphisms, and two models $D_1, D_2$ of the degree-$n$ unramified extension have canonically isomorphic residue fields only up to Frobenius twists. By phrasing `Names`, `Pin`, `NameLaws`, and `NameCentral` directly over an arbitrary degree-$n$ extension $K/\mathbb F_g$ without a chosen cyclic generator, `CentralUnit.parEx` (`CentralUnit.lean:188–189`) can compare $D_1$ and $D_2$ along any bare ring isomorphism $e : K_1 \xrightarrow{\sim} K_2$ (`RingHom.ext_zmod`) and absorb the ambiguity into a single $\mathrm{Gal}(K_1/\mathbb F_g)$-orbit via `hNtr` and `hNuniq`.
3. *Where $g \ge 5$ does — and does not — enter.* Neither `NameLaws` (Lemma 13.38 and Theorem 13.40(A)), nor `PM.greenCuspidal` (Lemma 13.39 and Theorem 13.40(B)), nor `GreenSeries.green_series`, nor `cuspParam_of_green`, nor the permutation construction `exists_perm_deg` / `exists_perm` uses any lower bound on the prime $g$: both the Parseval-plus-shift argument of `Pin` and the small-exponent Newton identity of `hasCuspLabel_unique` / `LabelUniqueAll.label_eq` hold for **every** prime $g \ge 2$ (including $g = 2, 3$). The hypothesis $5 \le g$ enters the idempotent comparison `eSer_eq` at the named series-label uniqueness call (`AdmissibleLabelWeightsOfGreenCuspidalParametrisa.lean:239`).

**Table 13.4.12 (source-to-text map for §13.4.12; full file SHA-256s in `SOURCE-MAP.md`).**

| Reading / tag | Declaration(s) | Archive or Mathlib path and lines | Role in §13.4.12 |
|---|---|---|---|
| Definitions / `[Lean, read]` | `Names`, `Pin`, `NameLaws`, `NameCentral`; `LabelConv`, `HasCuspLabel`, `CuspParam`, `LabelMap`, `eSerO`; `GreenCuspidal`; `GreenSeriesSt` | `src/Development/AutomorphicArithmetic/Foundations/LocalLanglands/RecTTransport.lean:23–25, 99–124`; `src/Formalism/PadicSubsetSums/CentralIdempotents/IsConstituent.lean:135–191`; `…/GaloisConjCentralIdempotent.lean:25–36`; `src/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoeffZeroNeOfMonicIrr.lean:32–35`; `src/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/GreenCuspidalIff.lean:8–11`; `src/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/GreenSeriesSt.lean:7–9` | Definition 13.8 |
| R3 / `[Lean, read]` | `bd`, `bd_le`, `big`, `two_bd`, `one_bd`; `exists_gen_char`, `pow_of_deg`, `exists_D`, `cj`, `card_cj`, `sum_cj`, `disj_cj`; `norm_char`, `sum_mul_conj`, `dif`, `parseval`, `card_le`, `mul_mem`; `Reg`, `Cl`, `Pair`, `pairCheck_*`, `exc`, `main`, `UpperTheory.Zero.LLC.pin` | `src/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinNum.lean:7–253`; `…/PinFld.lean:9–194`; `…/PinChar.lean:10–133`; `…/PairCheckThreeTwo.lean:8–179` | Lemma 13.38 (Steps 1–3) |
| R3 / `[Lean, read]` | `schur_scalar`, `charpoly_lmul`, `natDegree_smul`, `UpperTheory.Zero.LLC.nameCentral` | `src/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/NameCentral.lean:15–108` | Lemma 13.38 (Step 4) |
| R3 / `[Lean, read]` | `exists_elt`, `pow_period`, `pow_mod`, `regular_pow`, `UpperTheory.Zero.LLC.nameLaws`; consumers `parEx` and `parUniq` | `src/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/NameLaws.lean:11–123`; `…/CentralUnit.lean:39–202`; `…/ParUniq.lean:15–53` | Theorem 13.40(A) |
| R3 / `[Lean, read]` | `regular_iff_degree`, `exists_root`, `exists_elliptic`, `reg_small_lemma_4`, `multiset_eq_of_psum_lemma_5`, `hasCuspLabel_unique`; `esymm_eq_of_psum_eq`, `natDegree_minpoly_gen_pow`, `LabelUniqueAll.label_eq` | `src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalLabelUnique.lean:118–406`; `src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CuspidalLabelPolynomialUniqueAllPrimes.lean:17–159` | Lemma 13.39 |
| R3 / `[Lean, read]` | `PM.greenCuspidal`; `conv`, `res_eq_zero_iff`, `isCuspidal_of_isCusp`, `thetaOf_gen_pow`, `isCuspOf_character`, `hasCuspLabel_of_character`, `green`, `greenCuspidal`; `exists_label`, `iso_of_label`, `cuspParam_all`, `greenLab`; `exists_cuspidal_label`; `finrank_of_simple_cuspidal` | `src/Development/WeilBound/CoreStatements/StandardPublishedResults/StandardTheoremStatements/HarishChandraModules.lean:12–13`; `src/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/GreenCuspLabels/GreenCuspidal.lean:12–304`; `src/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/LabelMapNonempty.lean:18–132`; `src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCuspidalWithLabel.lean:57–135`; `…/CuspidalParametrization.lean:22–72` | Theorem 13.40(B) |
| R3 / `[Lean, read]` | Consumers `genericOfWh`, `whHcL`, `degHcL`, `labelsOfEq`, `GreenSeries.green_series`, `greenSeriesSt_of`; `datum`, `hasCuspLabel_iff`, `cuspParam_of_green`; `iso_of_char`, `exists_perm_deg`, `exists_perm`, `ext`, `exists_labelO`, `eSer_eq`; top literature wiring | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdFactorsOfMonic.lean:67–351`; `src/Development/WeilBound/CoreStatements/AbelianHeightsDuality/PublishedTheoremStatements/BridgesAut.lean:49–50`; `src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CuspParamOfGreenParametrisation.lean:20–138`; `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdmissibleLabelWeightsOfGreenCuspidalParametrisa.lean:33–250`; `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:397–402, 668, 728, 790` | Theorem 13.40(C) |
| Inherited `R3` | `PM.greenRegularCharacters`, `isCharacter_cuspidal_rootSum_regular`, `(I1)`–`(I2)`, `(I4)`–`(I9)`, `exponent_regular_of_natDegree_minpoly_generator_pow`, `exists_beta`, `labelChar`, virtual integral expansion | Sections 13.4.1 and 13.4.4–13.4.11 | Consumed by citation without re-proof |
| `[Lean]` (Mathlib, pin `0df444a`) | `Multiset.esymm`, `MvPolynomial.esymm`, `MvPolynomial.psum`; `MvPolynomial.mul_esymm_eq_sum`; `RingHom.ext_zmod` | `Mathlib/RingTheory/MvPolynomial/Symmetric/Defs.lean:70, 195, 344`; `Mathlib/RingTheory/MvPolynomial/Symmetric/NewtonIdentities.lean:225`; `Mathlib/Data/ZMod/Basic.lean:1096` | Lemma 13.39 and Theorem 13.40(A) |
| Conditional R3 / `[Lean, read]` | **(U1)** `exists_regular`; **(U2)** `cuspElliptic_statement`; **(U3)** `cuspidal_of_unipotent_sums_vanish` and its body `isCuspidal_of_sum_char`; **(U4)** `central_idempotent_properties` and `zIdemOrthogonal_holds` | §§13.4.13–15 and [§13.4.16](#13416-cuspidality-from-unipotent-radical-sums), with the U3 call sites at `ExistsCuspidalWithLabel.lean:94` and `GreenCuspidal.lean:170` | Inputs to Theorem 13.40(B) |
| R2 / `[Lean]` named interfaces | Mackey/Whittaker `ip_hcL_cusp`, `wh_cusp_eq_one`, `wh_hcT`, `hc_degree`; the finite cuspidal bridge; `harishChandraSeriesLabel_exists_unique_GLn` ($5 \le g$); remaining `LocalCentralUnits` $p$-adic type supplies | `ProdFactorsOfMonic.lean:44,72,128,146`; `AdmissibleLabelWeightsOfGreenCuspidalParametrisa.lean:62,78,239` | Depth of this subsection. §§13.4.17–20 document subsequent Mackey and Whittaker readings. |
| Our check | `verify_green_label_laws.py`: 2,728 exact assertions covering all 29 archive files, `PinNum`/`PairCheckThreeTwo` bounds, and Examples 13.36–13.37 | Run certificate (`sources/SOURCES.md`) | Exact computational verification |

---

### 13.4.13 Elliptic character formulas and determination of cuspidal characters on regular elliptic elements

**Motivation.** In Section 13.4.12 (Theorem 13.40(B)), the representation-level parametrization `PM.greenCuspidal` rested on two character-theoretic interfaces on $\mathrm{GL}_d(F)$ that were retained at statement level (`R2 / [Lean]`): **(U1)** converse regular-orbit existence `GlobalTheory.CuspFormula.exists_regular` (`ExistsLabel.lean:49`), and **(U2)** elliptic character determination `GlobalTheory.CuspGL.cuspElliptic_statement` (`IrrCharEqOneOfSubsingleton.lean:45`). At first sight one might assume that **(U2)** simply quotes **(U1)**: if every cuspidal character is already known to be a signed single-orbit root sum $(-1)^{d-1}\sum_{i=0}^{d-1}\theta(z^{q^i})$, then two cuspidal characters agreeing on elliptic classes have identical orbit sums and hence coincide.

Reading the pinned production chain of `cuspElliptic_statement` reveals the **exact opposite dependency direction**: `cuspElliptic_statement` does **not** import or invoke `exists_regular` at all — instead, `ExistsLabel.lean:22` imports `EqOfIsPrimitiveOfEqOnEllipticFiniteGL` in reverse! Without knowing single-orbit concentration, how can the archive evaluate an arbitrary cuspidal character $\chi$ on elliptic conjugacy classes and prove that elliptic traces determine $\chi$ everywhere on $\mathrm{GL}_d(F)$ for **every** finite field $F$ ($q = \lvert F\rvert \ge 2$) and **every** rank $d \ge 0$?

The formal proof proceeds in four self-contained stages that expose two distinct tiers of the elliptic character formula:

1. *From standard unipotent blocks to endomorphism-ring primitivity (`isPrimitive_of_isCuspChar`, Lemma 13.43).* Matrix-level cuspidality `CuspElliptic.IsCuspChar` assumes only that $\chi$ vanishes when summed over each **standard** upper-right unipotent radical `unipBlock d a` ($0 < a < d$). Three elementary linear-algebra and representation-theory lemmas — the bijection $u \mapsto u - 1$ onto the subspace nilradical `nilRad(lowSub F d a)`, vanishing of the characteristic-zero averaging idempotent $P_H = \lvert H\rvert^{-1}\sum_{u \in H}\rho(u)$ from $\operatorname{tr}(P_H) = 0$, and invariance $\operatorname{charpoly}(g + h) = \operatorname{charpoly}(g)$ along $h \in \mathrm{nilRad}(A)$ (which keeps singular stabilizer maps non-invertible!) — upgrade subgroup vanishing to full nilradical vanishing `IsPrimitive (extZero χ)` across `Module.End F (Fin d → F)`.
2. *Integer Gram vectors and the degree-and-sign law (`exists_int_coeff_of_isPrimitive` and `sum_coef_mul_eq_pair`, Lemma 13.44).* Pairing `extZero χ` against the virtual root-power-sum functions $R_k$ (`(I6)`, §13.4.5) attaches a Frobenius-invariant integer vector $(a_k)_{0 \le k < q^d - 1} \in \mathbb Z^{q^d - 1}$ satisfying $\sum_{k=0}^{q^d-2} a_k b_k = d\,\langle \chi, \chi'\rangle_{\mathrm{GL}_d(F)}$ and, by evaluating at the identity via `(I2)` (§13.4.10),
   $$d\,\chi(1) = \left(\sum_{k=0}^{q^d-2} a_k\right)\prod_{i=1}^{d-1}\left(1 - q^i\right).$$
   Because $\chi(1) > 0$ and $\prod_{i=1}^{d-1}(1 - q^i)$ has sign $(-1)^{d-1}$, **every** cuspidal character's integer vector has total sum $\sum_{k=0}^{q^d-2} a_k$ strictly of sign $(-1)^{d-1}$.
3. *Two-tier elliptic character formula (`character_elliptic_eq_coeff_sum_lemma` vs. `exists_regular`, Theorem 13.46(A)).* On any elliptic element $x \in \mathrm{GL}_d(F)$ whose irreducible characteristic polynomial has root $\zeta^j$ ($\omega = \theta_0(\zeta)$ a primitive $(q^d - 1)$-st root of unity in $\mathbb C$), the invariant-subspace Möbius inverse $\psi_{s_k}(x)$ collapses to its top term $\sum_{i=0}^{d-1}\omega^{j q^i k}$, and Frobenius invariance $a_{k q^i \bmod (q^d-1)} = a_k$ folds the $d$ conjugates into the **unconditional-on-`exists_regular` discrete Fourier formula**
   $$\chi(x) = \sum_{k=0}^{q^d-2} a_k\,\omega^{j k}.$$
   When the named `R2 [Lean]` input `exists_regular` (`ExistsLabel.lean:49`) is adjoined, $a_k$ concentrates with value $(-1)^{d-1}$ on a single regular Frobenius orbit $\{k_0 q^i \bmod (q^d - 1) : 0 \le i < d\}$, turning the Fourier sum into Green's signed Galois-orbit formula $\chi(x) = (-1)^{d-1}\sum_{i=0}^{d-1}\theta(z^{q^i})$ and yielding the central-twist law $\chi(c x) = \theta(c)\,\chi(x)$ ($c \in F^\times$).
4. *Orthogonal integer separation modulo $q^d - 1$ (`orthogonal_int_vectors_not_agree_on_regular`, Lemma 13.45).* If two distinct cuspidal characters $\chi \neq \chi'$ agreed on all elliptic elements, their difference vector $c_k = a_k - b_k \in \mathbb Z$ would satisfy $\sum_{k=0}^{N-1} c_k^2 = 2d$ ($N = q^d - 1$), would have its zero-frequency sum compressed by the **same-sign law** $(\sum a_k)(\sum b_k) > 0$ to $\lvert\sum_{k=0}^{N-1} c_k\rvert \le d - 1$, and would have vanishing discrete Fourier transform on every regular residue $j \bmod N$. Parseval's identity refutes this immediately for **every** pair $(q, d)$ ($q \ge 2, d \ge 2$, **including** $(2, 2)$ and $(3, 2)$!) except $(2, 4)$ ($N = 15$) and $(2, 6)$ ($N = 63$), which are eliminated by Vandermonde annihilation and modulo-$63$ Fourier inversion.

Throughout this subsection we do **not** re-prove `nameLaws` (§13.4.12), Green virtuality `(I6)`/`(I7)` or virtual integral expansions (§§13.4.5, 13.4.7, 13.4.11), or positive-degree sign selection `(I8)` (§13.4.10), and we keep `GlobalTheory.CuspFormula.exists_regular` (`ExistsLabel.lean:49`) explicitly as a named `R2 [Lean]` input. Its production proof is read at `R3` in [§13.4.14](#13414-converse-regular-label-existence-exists_regular) (Theorem 13.54), which removes the hypothesis of Theorem 13.46(A2).

#### Worked examples

**Example 13.41 ($\mathrm{GL}_2(\mathbb F_2) \cong \mathfrak S_3$: genuine elliptic matrices, unipotent-block and nilradical vanishing, trivial central twist, and the sign $(-1)^{2-1} = -1$).** [Expository; verified in exact cyclotomic arithmetic over $\mathbb Q(\zeta_3)$ across all $16$ matrices of $M_2(\mathbb F_2)$ by `verify_elliptic_character.py`] Set $q = 2$, $d = 2$, and $N = 2^2 - 1 = 3$, so $\lvert M_2(\mathbb F_2)\rvert = 16$ and $\lvert\mathrm{GL}_2(\mathbb F_2)\rvert = (4 - 1)(4 - 2) = 6$.

1. *Explicit elliptic matrices and conjugacy class size.* Over $\mathbb F_2$, the unique monic irreducible quadratic is $P(X) = X^2 + X + 1$. Its companion matrix and inverse (equal to its Frobenius square in $\mathbb F_2[y] \cong \mathbb F_4$) are
   $$y = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}, \qquad y^2 = y^{-1} = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}, \qquad y^3 = I_2.$$
   The centralizer of $y$ inside $\mathrm{GL}_2(\mathbb F_2)$ is the embedded field torus $\mathbb F_2[y]^\times = \{I_2, y, y^2\} \cong \mathbb F_4^\times$ of order $2^2 - 1 = 3$, so the unique elliptic conjugacy class $C(y) = \{y, y^2\}$ has size $\lvert\mathrm{GL}_2(\mathbb F_2)\rvert / \lvert\mathbb F_4^\times\rvert = 6/3 = 2$. The remaining $4$ invertible matrices have split characteristic polynomial $X^2 + 1 = (X + 1)^2$ and form the central identity class $\{I_2\}$ (size $1$) and the unipotent involution class $C(u_0) = \left\{\begin{pmatrix}1&1\\0&1\end{pmatrix}, \begin{pmatrix}1&0\\1&1\end{pmatrix}, \begin{pmatrix}0&1\\1&0\end{pmatrix}\right\}$ (size $3$).
2. *Regular Frobenius orbit vs. the alternating character (and why $\det$ is not cuspidal here).* Realize $\mathbb F_4 = \mathbb F_2[\alpha]/(\alpha^2 + \alpha + 1)$ and fix $\theta_0(\alpha) = \omega_3 := e^{2\pi i/3}$ ($\omega_3^2 + \omega_3 + 1 = 0$). Modulo $N = 3$, the residue $k = 0$ is fixed by $\times 2 \bmod 3$ ($\deg_{\mathbb F_2}(\alpha^0) = 1$), whereas $k = 1, 2$ form a **single** regular Frobenius orbit $\{1, 2\} \bmod 3$, giving the pair of conjugate regular characters $\theta_1(\alpha) = \omega_3$ and $\theta_2(\alpha) = \theta_1(\alpha^2) = \omega_3^2$. Because $\mathbb F_2^\times = \{1\}$, every matrix in $\mathrm{GL}_2(\mathbb F_2)$ has determinant $1$, so $\det \equiv \mathbf 1$ is the trivial character! Instead, $\mathrm{GL}_2(\mathbb F_2)$ permutes the $3$ projective lines $\mathbb P^1(\mathbb F_2) = \{\langle(1,0)\rangle, \langle(0,1)\rangle, \langle(1,1)\rangle\}$ as $\mathfrak S_3$: its unique cuspidal irreducible character (of degree $q - 1 = 1$, noted by Green `[Green1955]`, §8 Remark 3, pp. 444–445 as $-I_2^1[1]$) is the **alternating sign character** $\epsilon$, taking $\epsilon(I_2) = +1$, $\epsilon(u_0) = -1$ on the $3$ transpositions, and $\epsilon(y) = \epsilon(y^2) = +1$ on the $2$ elliptic $3$-cycles.
3. *Unipotent-block vanishing (`Lemma 13.43`), integer Gram vector, central twist, and the sign $(-1)^{2-1} = -1$.*
   - At $a = 1$, `lowSub(F_2, 2, 1)` is the coordinate line $A = \mathbb F_2 e_0$, whose stabilizer $\mathrm{stab}(A)$ consists of the $8$ upper-triangular matrices in $M_2(\mathbb F_2)$. The standard unipotent radical `unipBlock 2 1` is $H = \{I_2, u_0\}$, mapped bijectively by $u \mapsto u - I_2$ onto $\mathrm{nilRad}(A) = \left\{\begin{pmatrix}0&0\\0&0\end{pmatrix}, \begin{pmatrix}0&1\\0&0\end{pmatrix}\right\}$. Since $\epsilon(I_2) + \epsilon(u_0) = 1 + (-1) = 0$, the $1 \times 1$ averaging idempotent is $P_H = \frac{1}{2}(1 + (-1)) = 0$, killing $\epsilon(g) + \epsilon(g u_0) = 0$ on the $2$ invertible elements $g \in \{I_2, u_0\} = \mathrm{stab}(A) \cap \mathrm{GL}_2(\mathbb F_2)$; on the $6$ singular upper-triangular matrices $g = \begin{pmatrix}d_1 & b \\ 0 & d_2\end{pmatrix}$ ($d_1 d_2 = 0$), `charpoly_block` gives $\operatorname{charpoly}(g + N) = X^2 - (d_1 + d_2)X$, so both $g$ and $g + \begin{pmatrix}0&1\\0&0\end{pmatrix}$ are singular and $\operatorname{extZero}\epsilon(g) + \operatorname{extZero}\epsilon(g + N) = 0 + 0 = 0$.
   - Pairing $\epsilon$ against $R_k$ ($k = 0, 1, 2$) over $\mathrm{GL}_2(\mathbb F_2)$ (where $(X + 1)^2$ has root sum $1 + 1 = 2$ and $X^2 + X + 1$ has root sum $\alpha^k + \alpha^{2k} \mapsto \omega_3^k + \omega_3^{2k}$) gives
     $$a_0 = \frac{1\cdot 2 + 3(-1)\cdot 2 + 2(1)\cdot 2}{6} = 0, \qquad a_1 = a_2 = \frac{1\cdot 2 + 3(-1)\cdot 2 + 2(1)(\omega_3 + \omega_3^2)}{6} = \frac{2 - 6 - 2}{6} = -1.$$
     Thus $a = (0, -1, -1) \in \mathbb Z^3$, satisfying $\sum_{k=0}^2 a_k^2 = 2 = d$ and the degree-and-sign law $d\,\epsilon(I_2) = 2 = (0 - 1 - 1)(1 - 2)$.
   - For $k_0 = 1$, the unsigned Möbius function $\psi_{s_1}$ takes $\psi_{s_1}(I_2) = 1 - 2 = -1$, $\psi_{s_1}(u_0) = 2 - 1 = +1$ ($u_0$ stabilizes the single $\mathbb F_2$-line $\mathbb F_2 e_0$ with eigenvalue $1$), and $\psi_{s_1}(y) = \omega_3 + \omega_3^2 = -1$. Multiplying by the root-sum sign $(-1)^{d-1} = (-1)^{2-1} = -1$ flips all three values to
     $$\epsilon(I_2) = +1, \qquad \epsilon(u_0) = -1, \qquad \epsilon(y) = (-1)^{2-1}\!\left(\theta_1(\alpha) + \theta_1(\alpha^2)\right) = -(\omega_3 + \omega_3^2) = +1 = \sum_{k=0}^2 a_k\,\omega_3^k.$$
   - The center $Z(\mathrm{GL}_2(\mathbb F_2)) = \{I_2\}$ is trivial, matching $\epsilon(1 \cdot x) = \theta_1(1)\epsilon(x) = 1 \cdot \epsilon(x)$, and the Parseval separation bound of Lemma 13.45 has strict slack $(d - 1)^2 + 4 d^2(2^1 - 2) = 1 < 12 = 2 \cdot 2 \cdot (2^2 - 1)$.

**Example 13.42 ($\mathrm{GL}_2(\mathbb F_3)$: three elliptic classes, explicit $2 \times 2$ matrix idempotent $P_U = 0$, central twist by $-I_2$, self-conjugate elliptic class $C(y_3)$, and sign $(-1)^{2-1} = -1$).** [Expository; verified in exact cyclotomic arithmetic over $\mathbb Q(\zeta_8)$ across all $81$ matrices of $M_2(\mathbb F_3)$ and $48$ matrices of $\mathrm{GL}_2(\mathbb F_3)$ by `verify_elliptic_character.py`] Set $q = 3$, $d = 2$, and $N = 3^2 - 1 = 8$, so $\lvert M_2(\mathbb F_3)\rvert = 81$, $\lvert\mathrm{GL}_2(\mathbb F_3)\rvert = (9 - 1)(9 - 3) = 48$, and the center is $Z = \{\pm I_2\} \cong \mathbb F_3^\times$. Realize $\mathbb F_9 = \mathbb F_3[\zeta]/(\zeta^2 + \zeta + 2)$ ($\zeta^2 = 2\zeta + 1$, multiplicative order $8$, with $\zeta^4 = 2 \equiv -1 \pmod 3$), and fix $\theta_0(\zeta) = \omega_8 := e^{2\pi i/8}$, so $\omega_8^2 = i$, $\omega_8^4 = -1$, and $\omega_8 + \omega_8^3 = i\sqrt{2}$.

1. *The three genuine elliptic conjugacy classes and the three regular Frobenius orbits.* Modulo $8$, multiplication by $q = 3$ fixes the $2$ non-regular residues $D = \{0, 4\}$ ($\mathbb F_3^\times = \{1, \zeta^4\} = \{1, -1\}$) and partitions the remaining $6$ residues into **three** regular orbits of size $2$:
   $$\{1, 3\} \longleftrightarrow P_1(X) = X^2 + X + 2, \qquad \{5, 7\} \longleftrightarrow P_2(X) = X^2 + 2X + 2, \qquad \{2, 6\} \longleftrightarrow P_3(X) = X^2 + 1.$$
   Taking the companion matrix $y_1$ of $P_1$ in the power basis $(1, \zeta)$ of $\mathbb F_9/\mathbb F_3$ yields explicit representatives for all three elliptic classes:
   $$y_1 = \begin{pmatrix} 0 & 1 \\ 1 & 2 \end{pmatrix}, \qquad y_2 = -y_1 = y_1^5 = \begin{pmatrix} 0 & 2 \\ 2 & 1 \end{pmatrix}, \qquad y_3 = y_1^2 = \begin{pmatrix} 1 & 2 \\ 2 & 2 \end{pmatrix}.$$
   Each $y_r$ has centralizer $\mathbb F_3[y_r]^\times = \mathbb F_3[y_1]^\times \cong \mathbb F_9^\times$ of order $8$, so each elliptic conjugacy class $C(y_r)$ has size $48/8 = 6$ ($18$ elliptic matrices in total; the $5$ non-elliptic classes are $\{I_2\}$ of size $1$, $\{-I_2\}$ of size $1$, unipotent $C(u_1)$ and $-C(u_1)$ with $u_1 = \begin{pmatrix}1&1\\0&1\end{pmatrix}$ of size $8$ each, and split regular semisimple $C(\operatorname{diag}(1, 2))$ of size $12$). Moreover, in the basis $(1, \zeta)$, the Frobenius involution $\mathrm{Frob}_3(\zeta) = \zeta^3 = 2 + 2\zeta$ is represented by $g = \begin{pmatrix}1 & 2 \\ 0 & 2\end{pmatrix} \in \mathrm{GL}_2(\mathbb F_3)$ ($g^2 = I_2$), which satisfies
   $$g\,y_1\,g^{-1} = y_1^3 \qquad \text{and} \qquad g\,y_3\,g^{-1} = y_1^6 = -y_3 = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}.$$
   Thus multiplication by the central element $-I_2$ **interchanges** $C(y_1) \leftrightarrow C(y_2)$ while mapping $C(y_3)$ **onto itself** ($-y_3 \sim y_3$).
2. *Explicit $2 \times 2$ cuspidal representations and $P_U = 0$ (`char_coset_sum_eq_zero`).* All three cuspidal irreducible representations of $\mathrm{GL}_2(\mathbb F_3)$ have degree $q - 1 = 2$ and can be realized explicitly over $\mathbb Q(\omega_8)$: sending the generators $u_1 = \begin{pmatrix}1&1\\0&1\end{pmatrix}$ and $s = \begin{pmatrix}0&2\\2&0\end{pmatrix}$ to $\rho_{P_1}(u_1) = \frac{1}{2}\begin{pmatrix}-1+i & 1+i \\ -1+i & -1-i\end{pmatrix}$ and $\rho_{P_1}(s) = \frac{i}{\sqrt{2}}\begin{pmatrix}i & 1 \\ -1 & -i\end{pmatrix}$ (with $s u_1 = \begin{pmatrix}0&2\\2&2\end{pmatrix} \in C(y_1)$ of trace $-i\sqrt{2}$) defines $\rho_{P_1}$, twisting by $\det : \mathrm{GL}_2(\mathbb F_3) \to \{\pm 1\}$ gives $\rho_{P_2} = \det \otimes \rho_{P_1}$, and letting $\mathrm{GL}_2(\mathbb F_3)$ permute the $3$ pairings of $\mathbb P^1(\mathbb F_3)$ via $\mathrm{PGL}_2(\mathbb F_3) \cong \mathfrak S_4 \twoheadrightarrow \mathfrak S_3$ defines $\rho_{P_3}$. On the standard unipotent radical $U = \{I_2, u_1, u_1^2\} = \mathrm{unipBlock}(2, 1)$, direct matrix addition gives $\rho_{P_r}(I_2) + \rho_{P_r}(u_1) + \rho_{P_r}(u_1^2) = \begin{pmatrix}0&0\\0&0\end{pmatrix}$, so the averaging idempotent $P_U = \frac{1}{3}\sum_{u \in U}\rho_{P_r}(u)$ vanishes identically as a $2 \times 2$ matrix, and every nilradical sum over $\mathrm{stab}(\mathrm{lowSub}(\mathbb F_3, 2, 1))$ ($27$ upper-triangular matrices: $12$ units and $15$ singular) equals $0$.
3. *Complete character values, central twists by $-I_2$, sign $(-1)^{2-1} = -1$, and integer Gram vectors.* Writing $\theta_k(\zeta^m) = \omega_8^{k m}$ for $k \in \{1, 5, 2\}$, the central scalar on $-I_2$ ($-1 = \zeta^4$) is $\theta_k(-1) = \omega_8^{4k} = (-1)^k$, giving $-1, -1, +1$ for $\tau_{P_1}, \tau_{P_2}, \tau_{P_3}$:

   | Cuspidal character | Orbit | $I_2$ ($1$) | $-I_2$ ($1$) | $u_1$ ($8$) | $-u_1$ ($8$) | $\operatorname{diag}(1,2)$ ($12$) | $y_1$ ($6$, $P_1$) | $y_2 = -y_1$ ($6$, $P_2$) | $y_3 = y_1^2$ ($6$, $P_3$) |
   |---|---|---:|---:|---:|---:|---:|---:|---:|---:|
   | $\tau_{P_1}$ | $\{1, 3\}$ | $2$ | $-2$ | $-1$ | $1$ | $0$ | $-i\sqrt{2}$ | $+i\sqrt{2}$ | $0$ |
   | $\tau_{P_2}$ | $\{5, 7\}$ | $2$ | $-2$ | $-1$ | $1$ | $0$ | $+i\sqrt{2}$ | $-i\sqrt{2}$ | $0$ |
   | $\tau_{P_3}$ | $\{2, 6\}$ | $2$ | $2$ | $-1$ | $-1$ | $0$ | $0$ | $0$ | $+2$ |

   Check every sign and central twist term by term:
   - *Sign $(-1)^{2-1} = -1$ at $I_2$ and on elliptic classes:* At $I_2$, the unsigned subspace Möbius value is $\psi_{s_k}(I_2) = 1 - 3 = -2$, negated by $(-1)^{2-1} = -1$ to $\tau_{P_r}(I_2) = +2$. On $y_1$ (roots $\zeta, \zeta^3$), the raw orbit sum of $\theta_1$ is $\omega_8 + \omega_8^3 = +i\sqrt{2}$, negated by $(-1)^{2-1} = -1$ to $\tau_{P_1}(y_1) = -i\sqrt{2}$; on $y_3$ (roots $\zeta^2, \zeta^6$), the raw orbit sum of $\theta_2$ is $\omega_8^4 + \omega_8^{12} = -1 + (-1) = -2$, negated by $(-1)^{2-1} = -1$ to $\tau_{P_3}(y_3) = +2$!
   - *Central twist $\tau_{P_r}(-x) = \theta_{k_r}(-1)\,\tau_{P_r}(x)$ and non-vanishing off the label class:* For $\tau_{P_1}$ ($k_1 = 1$, $\theta_1(-1) = -1$), $\tau_{P_1}(y_2) = \tau_{P_1}(-y_1) = -\tau_{P_1}(y_1) = +i\sqrt{2} = -(\omega_8^5 + \omega_8^7)$: in particular, $\tau_{P_1}$ is **nonzero** on the elliptic class $C(y_2)$ even though $\operatorname{charpoly}(y_2) = P_2 \neq P_1$! By contrast, on the self-conjugate elliptic class $C(y_3)$ ($-y_3 \sim y_3$), the central-twist law $\tau_{P_1}(-y_3) = -\tau_{P_1}(y_3)$ together with class invariance $\tau_{P_1}(-y_3) = \tau_{P_1}(y_3)$ **forces** $\tau_{P_1}(y_3) = 0$ (and likewise $\tau_{P_2}(y_3) = 0$), matching $-(\omega_8^2 + \omega_8^6) = -(i - i) = 0$. For $\tau_{P_3}$ ($k_3 = 2$, $\theta_2(-1) = +1$), $\tau_{P_3}(-x) = +\tau_{P_3}(x)$ on every conjugacy class, and $\tau_{P_3}(y_1) = \tau_{P_3}(y_2) = -(\omega_8^2 + \omega_8^6) = 0$.
   - *Integer Gram vectors and Parseval separation slack:* Pairing $\tau_{P_1}, \tau_{P_2}, \tau_{P_3}$ against $R_0, \dots, R_7$ over $\mathrm{GL}_2(\mathbb F_3)$ yields
     $$a^{(1)} = (0, -1, 0, -1, 0, 0, 0, 0), \quad a^{(2)} = (0, 0, 0, 0, 0, -1, 0, -1), \quad a^{(3)} = (0, 0, -1, 0, 0, 0, -1, 0),$$
     satisfying $\sum_{k=0}^7 a^{(r)}_k a^{(s)}_k = 2\,\delta_{rs}$, $d\,\tau_{P_r}(I_2) = 4 = (-2)(1 - 3)$ (all three vectors have negative sum $-2$), and for any pair $r \neq s$ the difference $c = a^{(r)} - a^{(s)}$ has $\sum_{k=0}^7 c_k^2 = 4 = 2d$ and $\sum_{k=0}^7 c_k = (-2) - (-2) = 0$ ($\lvert\sum c_k\rvert \le d - 1 = 1$). Consequently Lemma 13.45 separates all cuspidal characters of $\mathrm{GL}_2(\mathbb F_3)$ purely by the numerical Parseval inequality $(2 - 1)^2 + 4 \cdot 2^2 \cdot (3^1 - 2) = 17 < 32 = 2 \cdot 2 \cdot (3^2 - 1)$, without needing the extra shift check that `Pin` required at $(3, 2)$ in Example 13.37(4)!

---

#### Definitions

**Definition 13.9 (Matrix-level cuspidality predicates, low-index unipotent blocks, and `CuspElliptic.Statement`).** [Lean, read] Let $F$ be a finite field of cardinality $q = \lvert F\rvert \ge 2$ and let $d \in \mathbb N$.

1. *The `CuspElliptic` interface (`src/Formalism/UnipotentAdelicQuotients/CuspEllipticValues.lean:7–26`).* For a finite group $G$ and a function $\chi : G \to \mathbb C$:
   - `CuspElliptic.IsChar χ` (`:7–9`) asserts the existence of $n \in \mathbb N$ and a matrix group homomorphism $\rho : G \to^* \mathrm{GL}(\mathrm{Fin}\,n, \mathbb C)$ such that $\chi(g) = \operatorname{tr}(\rho(g))$ for all $g \in G$.
   - `CuspElliptic.IsIrrChar χ` (`:10–13`) means `CuspElliptic.IsChar χ` together with unit $L^2$-norm $\sum_{g \in G} \chi(g)\,\overline{\chi(g)} = \lvert G\rvert$.
   - For $G = \mathrm{GL}(\mathrm{Fin}\,d, F)$ and $a \in \mathbb N$, the **standard upper-right unipotent block** `CuspElliptic.unipBlock d a` (`:15–17`) is the subset
     $$\mathrm{unipBlock}(d, a) := \left\{u \in \mathrm{GL}_d(F) : \forall\,i, j \in \mathrm{Fin}\,d,\; u_{i j} = \delta_{i j} \;\lor\; (i < a \le j)\right\}.$$
   - `CuspElliptic.IsCuspChar χ` (`:18–20`) means `CuspElliptic.IsIrrChar χ` together with $\sum_{u \in \mathrm{unipBlock}(d, a)} \chi(u) = 0$ for every proper block size $0 < a < d$.
   - `CuspElliptic.Statement : Prop` (`:22–26`) asserts that for every finite field $F$, every $d \in \mathbb N$, and any $\chi, \chi' : \mathrm{GL}_d(F) \to \mathbb C$ satisfying `IsCuspChar χ` and `IsCuspChar χ'`, if $\chi(x) = \chi'(x)$ for every $x \in \mathrm{GL}_d(F)$ whose characteristic polynomial $\operatorname{charpoly}(x) \in F[X]$ is irreducible, then $\chi = \chi'$.
2. *Coordinate-subspace nilradicals (`ExistsStandardUnipotentRadicalBijOnNilradical.lean:11–15`).* Set $\mathrm{lowSub}(F, d, a) := \{v \in F^d : v_i = 0 \text{ for all } a \le i < d\}$ (the $F$-subspace spanned by the first $a$ standard basis vectors). Recall from Definition 13.3 (§13.4.4, `InvariantSubspaceMobiusInverseRecEqOfFinrankLt.lean:17–20`) that for any submodule $A \le F^d$, $\mathrm{stab}(A) = \{g \in \operatorname{End}_F(F^d) : g(A) \subseteq A\}$, $\mathrm{nilRad}(A) = \{h \in \operatorname{End}_F(F^d) : \operatorname{im}(h) \subseteq A \text{ and } h\rvert_A = 0\}$, and `IsPrimitive f` means $\sum_{h \in \mathrm{nilRad}(A)} f(g + h) = 0$ for every proper subspace $0 < \dim_F A < d$ and every $g \in \mathrm{stab}(A)$.
3. *Exact alignment with §13.4.12's representation-level predicates (`IsConstituent.lean:148–192`, `CuspidalParametrization.lean:22–48`).* For a finite field $K$, a convention $C : \mathrm{LabelConv}\,K$, a representation $\tau : \mathrm{FDRep}\,\mathbb C\,(\mathrm{GL}(\mathrm{Fin}\,d, K))$, and $P \in K[X]$, recall that `HasCuspLabel C τ P` (`IsConstituent.lean:148–160`) records the polynomial conditions ($P$ monic irreducible of degree $d$ with $P \neq X$) and the elliptic trace identity $\chi_\tau(\gamma) = (-1)^{d-1}\sum_{i=0}^{d-1} C.\iota(x)^{m\,\lvert K\rvert^i}$ whenever $P(x) = 0$ and $\gamma \in \mathrm{GL}_d(K)$ has irreducible characteristic polynomial with root $z = C.\mathrm{gen}(d)^m$, while simplicity (`Simple τ`) and module-level cuspidality (`IsCuspidal K τ`) are passed as separate hypotheses into `CuspParam K C : Prop` (`:183–192`), `exists_label`, and `iso_of_label` (`LabelMapNonempty.lean:18, 83`), bridged to `CuspElliptic.IsCuspChar τ.character` by `isCuspChar_character` (`CuspidalParametrization.lean:22`).

---

#### Lemmas and conditional main theorem

**Lemma 13.43 (Elementary block-matrix and trace-zero idempotent lemmas: `isPrimitive_of_isCuspChar`).** [Lean, read] *Let $F$ be a finite field and $d \in \mathbb N$. Inheriting `extZero_spec` (`GeneralLinearFunctionExtendZeroEndProperties.lean:87`, §13.4.10):*

1. *(`exists_unip_bijOn_nilRad`, `ExistsStandardUnipotentRadicalBijOnNilradical.lean:62–159`.) For $a \le d$, $\dim_F \mathrm{lowSub}(F, d, a) = a$, $\mathrm{unipBlock}(d, a)$ is a subgroup $H \le \mathrm{GL}_d(F)$, and $u \mapsto \operatorname{toLin}'(u) - 1$ is a bijection from $H$ onto $\mathrm{nilRad}(\mathrm{lowSub}(F, d, a))$ with inverse $f \mapsto 1 + \operatorname{toMatrix}'(f)$.*
2. *(`char_coset_sum_eq_zero`, `CharacterCosetSumEqZeroOfSubgroupSum.lean:10–44`.) For any group $G$, genuine complex character $\chi : G \to \mathbb C$ (`BI.IsChar ℂ ℂ χ`), finite subgroup $H \le G$ with $\sum_{u \in H} \chi(u) = 0$, and $x \in G$, every left coset sum vanishes: $\sum_{u \in H} \chi(x u) = 0$.*
3. *(`charpoly_eq_restrict_mul_mapQ` and `charpoly_block`, `CharpolyBlockAndInvariantUnderStabilizerNilradic.lean:10–55`.) For any finite-dimensional $F$-vector space $V$, submodule $A \le V$, $g \in \mathrm{stab}(A)$, and $h \in \mathrm{nilRad}(A)$, we have $g + h \in \mathrm{stab}(A)$ and*
   $$\operatorname{charpoly}(g + h) = \operatorname{charpoly}\!\left(g\rvert_A\right)\cdot\operatorname{charpoly}\!\left(\bar g_{V/A}\right) = \operatorname{charpoly}(g).$$
4. *(`isPrimitive_extZero_of_sum_unipotent`, `IsPrimitiveExtendZeroOfSumUnipotentRadical.lean:12–100`, and `isPrimitive_of_isCuspChar`, `IrrCharEqOneOfSubsingleton.lean:34–43`.) Every $\chi : \mathrm{GL}_d(F) \to \mathbb C$ satisfying `CuspElliptic.IsCuspChar χ` has `IsPrimitive (extZero χ)`.*

*Proof.* **(1)** Projection onto the last $d - a$ coordinates $\{i \in \mathrm{Fin}\,d : a \le i\}$ is surjective with kernel $\mathrm{lowSub}(F, d, a)$, so rank-nullity gives $\dim_F \mathrm{lowSub}(F, d, a) = d - (d - a) = a$ (`finrank_lowSub_of_le`, `:62–71`). Evaluating on standard basis vectors $\mathrm{Pi.single}\,j\,1$ shows that $\operatorname{toLin}'(N) \in \mathrm{nilRad}(\mathrm{lowSub}(F, d, a))$ if and only if $N_{i j} = 0$ whenever $i \ge a$ or $j < a$, i.e. $N_{i j} = 0 \lor (i < a \le j)$ (`toLin'_mem_nilRad_lowSub_iff`, `:87–120`). Thus $u \in \mathrm{unip}(\mathrm{lowSub}(F, d, a)) \iff \operatorname{toLin}'(u) - 1 \in \mathrm{nilRad} \iff u \in \mathrm{unipBlock}(d, a)$ (`:130–139`), which is closed under $1$, multiplication $(u - 1)v + (v - 1)$, and inversion (`unip`, `:14–45`). Injectivity of $u \mapsto \operatorname{toLin}'(u) - 1$ follows from injectivity of $\operatorname{toLin}'$ and subtraction (`:140`); for surjectivity (`:141–158`), any $f \in \mathrm{nilRad}$ maps $F^d$ into $\mathrm{lowSub}$ and vanishes on $\mathrm{lowSub}$, so its matrix $N = \operatorname{toMatrix}'(f)$ satisfies $N^2 = 0$, giving $(1 + N)(1 - N) = (1 - N)(1 + N) = 1$, i.e. $u := \langle 1 + N, 1 - N\rangle \in H$ with $\operatorname{toLin}'(u) - 1 = f$.

**(2)** Unpack a witness representation $\rho : G \to^* \operatorname{End}_{\mathbb C}(\mathbb C^n)$ with $\chi(g) = \operatorname{tr}(\rho(g))$, and form the group-algebra average $P_H := \lvert H\rvert^{-1}\sum_{u \in H} \rho(u) \in \operatorname{End}_{\mathbb C}(\mathbb C^n)$ (`:16`). Reindexing $v \mapsto u^{-1}v$ for each $u \in H$ gives $\sum_{v \in H} \rho(u)\rho(v) = \sum_{v \in H}\rho(v)$, whence $P_H^2 = \lvert H\rvert^{-1}\sum_{u \in H}\lvert H\rvert^{-1}\sum_{v \in H}\rho(u v) = P_H$, i.e. `IsIdempotentElem P_H` (`:17–32`). By linearity of trace, $\operatorname{tr}(P_H) = \lvert H\rvert^{-1}\sum_{u \in H}\chi(u) = 0$ (`:33–36`). Over a characteristic-zero field, an idempotent endomorphism of a free finite-rank module has trace equal to the rank of its image, so Mathlib's `IsIdempotentElem.trace_eq_zero_iff` (`Mathlib/LinearAlgebra/Trace.lean:340`) forces $P_H = 0$ (`:36`)! Multiplying on the left by $\rho(x)$ and taking traces yields $\sum_{u \in H}\chi(x u) = \operatorname{tr}\!\left(\rho(x)\sum_{u \in H}\rho(u)\right) = \operatorname{tr}(\rho(x)\cdot \lvert H\rvert P_H) = 0$ (`:37–44`).

**(3)** Choose an $F$-basis $b_A$ of $A$ and lift an $F$-basis $b_Q$ of $V/A$ along a linear section of $V \twoheadrightarrow V/A$ to build a direct-sum basis $b$ of $V$ (`charpoly_eq_restrict_mul_mapQ`, `:14–21`). Because $g(A) \subseteq A$, the matrix of $g$ in $b$ is block upper-triangular $\begin{pmatrix}M_{11} & M_{12} \\ 0 & M_{22}\end{pmatrix}$ with $M_{11} = [g\rvert_A]_{b_A}$ and $M_{22} = [\bar g_{V/A}]_{b_Q}$ (`:22–31`), so `Matrix.charpoly_fromBlocks_zero₂₁` (`Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean:187`) gives $\operatorname{charpoly}(g) = \operatorname{charpoly}(g\rvert_A)\operatorname{charpoly}(\bar g_{V/A})$ (`:32–34`). Now let $h \in \mathrm{nilRad}(A)$ (`charpoly_block`, `:36–55`): since $h(V) \subseteq A$, $g + h \in \mathrm{stab}(A)$; since $h\rvert_A = 0$, $(g + h)\rvert_A = g\rvert_A$; and since $h(V) \subseteq A = \ker(V \twoheadrightarrow V/A)$, $\overline{g + h}_{V/A} = \bar g_{V/A}$. Applying the block formula to both $g + h$ and $g$ gives $\operatorname{charpoly}(g + h) = \operatorname{charpoly}(g)$.

**(4)** Given `CuspElliptic.IsCuspChar χ`, converting matrix traces via `matrixChar_iff_isChar` (`MatrixTraceIffIsCharacterOverSubfieldComplex.lean:7`, choosing a basis of $\mathbb C^n$) gives `BI.IsChar ℂ ℂ χ` (`IrrCharEqOneOfSubsingleton.lean:36`). Let $B \le F^d$ be any subspace with $0 < a := \dim_F B < d$, and let $A := \mathrm{lowSub}(F, d, a)$ and $H := \mathrm{unipBlock}(d, a)$ from (1). First check $\sum_{h \in \mathrm{nilRad}(A)} \operatorname{extZero}\chi(g + h) = 0$ for every $g \in \mathrm{stab}(A)$ (`finsum_nilRad_extZero_eq_zero`, `IsPrimitiveExtendZeroOfSumUnipotentRadical.lean:33–70`), unpacking **Clauses 1 and 2** of `extZero_spec` (`:40`):
- *Case 1 ($g$ is a unit in $\operatorname{End}_F(F^d)$, `:41–54`):* Since `LinearMap.toMatrix'` is an algebra equivalence $\operatorname{End}_F(F^d) \simeq_F \mathrm{Mat}_d(F)$, invertibility of $g$ makes $\operatorname{toMatrix}'(g)$ a unit (`:42–46`), producing $x \in \mathrm{GL}_d(F)$ with $g = \operatorname{toLin}'(x)$ (`:47`). Since left multiplication by $x$ is a bijection on $\mathrm{nilRad}(A)$ (`x⁻¹ h ∈ nilRad A` because $h(F^d) \subseteq A$ and $g(A) = A \implies x^{-1}(A) \subseteq A$), composing with the bijection $u \mapsto \operatorname{toLin}'(u) - 1$ of (1) reindexes $h = \operatorname{toLin}'(x)(\operatorname{toLin}'(u) - 1) = \operatorname{toLin}'(x u) - g$ over $u \in H$. Clause 1 of `extZero_spec` rewrites $\operatorname{extZero}\chi(\operatorname{toLin}'(x u)) = \chi(x u)$, and (2) gives $\sum_{u \in H}\chi(x u) = 0$.
- *Case 2 ($g$ is **not** a unit in $\operatorname{End}_F(F^d)$, `:55–70`):* On finite-dimensional $F^d$, non-invertibility of $g$ means $\ker(g) \neq 0$, so $0$ is an eigenvalue and $\operatorname{eval}_0(\operatorname{charpoly}(g)) = 0$. For **every** $h \in \mathrm{nilRad}(A)$, (3) gives $\operatorname{charpoly}(g + h) = \operatorname{charpoly}(g)$, so $\operatorname{eval}_0(\operatorname{charpoly}(g + h)) = 0$ and $g + h$ is also non-invertible! Clause 2 of `extZero_spec` therefore gives $\operatorname{extZero}\chi(g + h) = 0$ **term by term**, so the sum is $0$.

Finally, because $\dim_F B = a = \dim_F A$, extending bases of $B$ and $A$ to bases of $F^d$ produces $e \in \mathrm{GL}(F^d)$ mapping $A$ onto $B$ (`exists_linearEquiv_mem_iff_of_finrank_eq`, `:12–31`). Conjugation $f \mapsto e^{-1} f e$ maps $\mathrm{stab}(B)$ into $\mathrm{stab}(A)$ and bijects $\mathrm{nilRad}(B)$ onto $\mathrm{nilRad}(A)$, while **Clause 4** of `extZero_spec` (conjugation invariance of `extZero χ`, since $\chi$ is a class function) identifies $\operatorname{extZero}\chi(g_B + h_B) = \operatorname{extZero}\chi(e^{-1}g_B e + e^{-1}h_B e)$, reducing $B$ to $A$ (`:83–100`). $\square$

**Lemma 13.44 (Regular-root characterization, integer Gram vectors, and the degree-and-sign and inner-product laws).** [Lean, read] *Let $F$ be a finite field of cardinality $q = \lvert F\rvert \ge 2$ and let $d \ge 1$.*

1. *(`regular_iff_natDegree_and_exists_elliptic`, `RegularIffNatDegreeAndExistsEllipticGL.lean:8–85`.) Let $z \in \bar F$ satisfy $z^{q^d - 1} = 1$. Then $(\forall\,1 \le e < d,\;z^{q^e} \neq z)$ holds if and only if $\deg\operatorname{minpoly}_F(z) = d$; under this condition, there exists $x \in \mathrm{GL}_d(F)$ with $\operatorname{charpoly}(x) = \operatorname{minpoly}_F(z)$.*
2. *(`finsum_mul_star_virt_int` and `exists_int_coeff_of_isPrimitive`, `VirtualCharacterInnerEqIntMulCard.lean:11–40`, `FiniteGroupFunctionPairingAddNatPosSymm.lean:7–54`, `ExistsIntCoeffPrimitiveGLCharacter.lean:17–67`.) Assume `(I2)` (§13.4.10), `(I5)` (§13.4.6), and `(I6)` (§13.4.5), and fix an injective multiplicative lift $\theta_0 : \bar F^\times \hookrightarrow \mathbb C^\times$ (extended by $\theta_0(0) = 0$). For every genuine character $\chi : \mathrm{GL}_d(F) \to \mathbb C$ with `IsPrimitive (extZero χ)`, there exists a sequence $a : \mathbb N \to \mathbb Z$ such that $\mathrm{ipGL}(\mathrm{extZero}\,\chi, R_k) = a_k\,\lvert\mathrm{GL}_d(F)\rvert$ for all $k \in \mathbb N$ and*
   $$d\,\chi(1) = \left(\sum_{k=0}^{q^d-2} a_k\right) \prod_{i=1}^{d-1}\left(1 - q^i\right).$$
3. *(`sum_coef_mul_eq_pair` and `torus_orthogonality`, `EqOfIsPrimitiveOfEqOnEllipticFiniteGL.lean:33–100`, `FrobeniusTorusCharacterOrthogonality.lean:9–92`.) Assuming in addition `(I4)` (§13.4.6) and `(I8)` (`star_virt_eq_inv`, §13.4.10), if $\chi, \chi' : \mathrm{GL}_d(F) \to \mathbb C$ are genuine characters with `IsPrimitive (extZero χ)` and `IsPrimitive (extZero χ')` and integer sequences $a, b : \mathbb N \to \mathbb Z$ as in (2), then*
   $$\sum_{k=0}^{q^d-2} a_k\,b_k = d\,\langle \chi, \chi'\rangle_{\mathrm{GL}_d(F)} := \frac{d}{\lvert\mathrm{GL}_d(F)\rvert}\sum_{x \in \mathrm{GL}_d(F)} \chi(x)\,\overline{\chi'(x)}.$$

*Proof.* **(1)** Fix an algebraic closure $\bar F$; for any $e \ge 1$, the roots of $X^{q^e} - X$ in $\bar F$ form the unique subfield $E_e := \mathrm{GaloisField}(p, f e)$ of cardinality $q^e$ ($q = p^f$), which is an $F$-extension of degree $e$ (`pow_card_pow_eq_iff_natDegree_minpoly_dvd`, `:12–23`). If $z^{q^e} = z$, $F(z)$ embeds as an $F$-subalgebra into $E_e$, so $\deg\operatorname{minpoly}_F(z) = [F(z) : F]$ divides $[E_e : F] = e$ (`:24–29`); conversely, if $m := \deg\operatorname{minpoly}_F(z)$ divides $e$, then $z \in F(z)$ satisfies $z^{q^m - 1} = 1$ ($z \neq 0$ since $z^{q^d - 1} = 1$), hence $(q^m - 1) \mid (q^e - 1)$ gives $z^{q^e} = z$ (`:30–37`). Applying this at $e = d$ to $z^{q^d} = z$ shows $m \mid d$, so $m = d$ is equivalent to $m \nmid e$ for all $1 \le e < d$, i.e. $z^{q^e} \neq z$ for all $1 \le e < d$ (`:65–79`). When $m = d$, `PowerBasis.equivOfMinpoly` identifies $F[z] \cong F^d$ and transports left multiplication by $z \in F[z]^\times$ to $x \in \mathrm{GL}_d(F)$ whose characteristic polynomial equals $\operatorname{charpoly}_{F[z]/F}(z) = \operatorname{minpoly}_F(z)$ by `Algebra.charpoly_leftMulMatrix` (`Mathlib/LinearAlgebra/Matrix/Charpoly/Minpoly.lean:75`; `exists_GL_charpoly_eq_minpoly`, `:39–60`).

**(2)** For any two genuine characters $\alpha, \beta$ on a finite group $G$, `character_pairing_eq_finrank_hom` (`FiniteGroupFunctionPairingAddNatPosSymm.lean:7–20`, via Mathlib's `FDRep.scalar_product_char_eq_finrank_equivariant` and `star_virt_eq_inv`) equates $\sum_{g \in G} \alpha(g)\,\overline{\beta(g)} = \dim_{\mathbb C}\operatorname{Hom}_G(V_\beta, V_\alpha) \cdot \lvert G\rvert \in \mathbb N \cdot \lvert G\rvert$. Writing any two virtual characters $u, v \in \mathrm{Virt}(\mathbb C, \mathbb C, G)$ as differences $u = \alpha_1 - \alpha_2$, $v = \beta_1 - \beta_2$ (`mem_virt_iff_sub`, §13.4.11) expands $\sum_{g \in G} u(g)\,\overline{v(g)}$ into four natural multiples of $\lvert G\rvert$, giving an integer multiple $m\,\lvert G\rvert$ (`finsum_mul_star_virt_int`, `VirtualCharacterInnerEqIntMulCard.lean:23–40`). Specializing to $G = \mathrm{GL}_d(F)$, $u = \chi$, and $v(x) = R_k(\operatorname{charpoly}(x))$ — which lies in $\mathrm{Virt}(\mathbb C, \mathbb C, \mathrm{GL}_d(F))$ by `(I6)` (`rootPowerSum_charpoly_mem_virtualCharacters_GL`, §13.4.5) — and rewriting the $\mathrm{GL}_d(F)$-sum as `ipGL (extZero χ) R_k` via `extZero_spec` Clause 3 produces $a_k \in \mathbb Z$ with $\mathrm{ipGL}(\mathrm{extZero}\,\chi, R_k) = a_k\,\lvert G\rvert$ (`ExistsIntCoeffPrimitiveGLCharacter.lean:28–37`). Substituting this into the primitive expansion `(I5b)` (`expand_primitive`, §13.4.6) at the identity endomorphism $1 \in \operatorname{End}_F(F^d)$,
$$\lvert G\rvert\,d\,\chi(1) = \sum_{k=0}^{q^d-2} \left(a_k\,\lvert G\rvert\right)\psi_{s_k}(1),$$
rewriting $\psi_{s_k}(1) = \prod_{i=1}^{d-1}(1 - q^i)$ for every $k$ by `(I2)` (`psi_one`, §13.4.10), and canceling $\lvert G\rvert \neq 0$ gives the degree-and-sign identity (`:41–67`).

**(3)** Set $N := q^d - 1$. Expanding both `extZero χ` and `extZero χ'` via `(I5b)` inside $\lvert G\rvert\,d^2\,\mathrm{ipGL}(\mathrm{extZero}\,\chi, \mathrm{extZero}\,\chi')$ and substituting $\mathrm{ipGL}(\mathrm{extZero}\,\chi, R_k) = a_k\lvert G\rvert$ and $\mathrm{ipGL}(\mathrm{extZero}\,\chi', R_\ell) = b_\ell\lvert G\rvert$ yields a double sum of $a_k b_\ell\,\mathrm{ipGL}(\psi_{s_k}, \psi_{s_\ell})$ (`EqOfIsPrimitiveOfEqOnEllipticFiniteGL.lean:51–68`). By the Gram identity `(I4)` (`invertibleEndomorphism_innerProduct_primitive_mobiusInverse`, §13.4.6) combined with character orthogonality on the cyclic torus of order $N$ (`torus_orthogonality`, `FrobeniusTorusCharacterOrthogonality.lean:66–92`),
$$\mathrm{ipGL}\!\left(\psi_{s_k}, \psi_{s_\ell}\right) = \lvert G\rvert \sum_{j=0}^{d-1} \mathbf 1_{\,k \equiv \ell q^j \pmod N}.$$
Meanwhile, `(I5)` (`ipGL_rootSum_eq_of_modEq`, §13.4.6) gives $b_{\ell q^j \bmod N} = b_\ell$; thus for each $0 \le k < N$ and each $0 \le j < d$, multiplication by $q^j$ modulo $N$ (coprime to $N$) hits a unique $\ell \in \{0, \dots, N-1\}$ with $\ell q^j \equiv k \pmod N$, contributing $b_\ell = b_k$ (`:69–91`). Summing the $d$ identical copies of $\sum_{k=0}^{N-1} a_k b_k$ and canceling $\lvert G\rvert^2 d \neq 0$ leaves $\sum_{k=0}^{N-1} a_k b_k = d\,\langle \chi, \chi'\rangle_G$ (`:92–100`). $\square$

**Lemma 13.45 (Parseval separation of orthogonal same-sign integer vectors and finite-Fourier elimination of $(2, 4)$ and $(2, 6)$).** [Lean, read] *(`orthogonal_int_vectors_not_agree_on_regular`, `OrthogonalIntVectorsNotAgreeOnRegular.lean:21–61`.) Let $q \ge 2$ and $d \ge 1$ be integers, set $N := q^d - 1$, and let $\omega \in \mathbb C$ be a primitive $N$-th root of unity. There do **not** exist integer sequences $a, b : \mathbb N \to \mathbb Z$ satisfying simultaneously:*
$$\sum_{k=0}^{N-1} a_k^2 = d, \qquad \sum_{k=0}^{N-1} b_k^2 = d, \qquad \sum_{k=0}^{N-1} a_k b_k = 0, \qquad \left(\sum_{k=0}^{N-1} a_k\right)\!\left(\sum_{k=0}^{N-1} b_k\right) > 0,$$
*and $\sum_{k=0}^{N-1} a_k \omega^{j k} = \sum_{k=0}^{N-1} b_k \omega^{j k}$ for every regular residue $0 \le j < N$ ($\forall\,1 \le e < d,\; N \nmid j(q^e - 1)$).*

*Proof.* Assume such $a, b$ exist and set $c_k := a_k - b_k \in \mathbb Z$ and $\widehat c(j) := \sum_{k=0}^{N-1} c_k \omega^{j k}$. Expanding $\sum_{k=0}^{N-1} (a_k - b_k)^2 = d - 0 + d$ gives $\sum_{k=0}^{N-1} c_k^2 = 2d$ (`:27–31`). Because $\lvert z\rvert \le z^2$ for every $z \in \mathbb Z$, we have $\lvert\sum_{k=0}^{N-1} a_k\rvert \le \sum_{k=0}^{N-1} a_k^2 = d$ and $\lvert\sum_{k=0}^{N-1} b_k\rvert \le d$ (`abs_sum_le_sum_sq_int`, `:13–19`). Since the two integer sums $S_a := \sum_{k < N} a_k$ and $S_b := \sum_{k < N} b_k$ have **strictly positive product** $S_a S_b > 0$, they are nonzero integers of the **same sign** satisfying $1 \le \lvert S_a\rvert, \lvert S_b\rvert \le d$; subtracting two integers in $[1, d]$ (or in $[-d, -1]$) gives (`:32–38`)
$$\left\lvert\sum_{k=0}^{N-1} c_k\right\rvert = \lvert S_a - S_b\rvert \le d - 1.$$
If $d = 1$, every residue $0 \le j < N$ is vacuously regular ($\neg\,\exists\,e,\,1 \le e < 1$), so $\widehat c(j) = 0$ for all $0 \le j < N$ and Parseval below gives $2(q - 1) = 0$, contradicting $q \ge 2$ (`:56–60`). Assume $d \ge 2$.

*Step 1: Discrete Parseval bound on the non-regular locus (`parsevalSep_bound`, `ParsevalBoundIntegerVectorSmallFourierSupport.lean:8–112`; `card_nonregular_residues_le`, `CardNonregularResiduesModPowSubOneLe.lean:8–64`).* Orthogonality $\sum_{j=0}^{N-1} \omega^{j(k - \ell)} = N\,\delta_{k, \ell}$ (`parsevalSep_orth`, `:8–33`) gives the exact Parseval identity (`parsevalSep_identity`, `:35–58`):
$$\sum_{j=0}^{N-1} \lvert\widehat c(j)\rvert^2 = N \sum_{k=0}^{N-1} c_k^2 = 2 d N.$$
By hypothesis, $\widehat c(j) = 0$ unless $j = 0$ or $j \in B := \{1 \le j < N : \exists\,1 \le e < d,\; N \mid j(q^e - 1)\}$. At $j = 0$, $\lvert\widehat c(0)\rvert^2 = \lvert\sum_{k < N} c_k\rvert^2 \le (d - 1)^2$. At any $j \in B$, since $\lvert c_k\rvert \le c_k^2$ for $c_k \in \mathbb Z$, the triangle inequality gives $\lvert\widehat c(j)\rvert \le \sum_{k < N}\lvert c_k\rvert \le \sum_{k < N} c_k^2 = 2d$, so $\lvert\widehat c(j)\rvert^2 \le 4 d^2$ (`:78–104`). Meanwhile, if $N \mid j(q^e - 1)$ with $1 \le e < d$, setting $g_0 := \gcd(e, d) < d$ and picking a prime $p \mid (d/g_0)$ gives $N \mid j(q^{d/p} - 1)$, i.e. $j$ is one of the $(q^{d/p} - 2)$ nonzero multiples of $N/(q^{d/p} - 1)$ in $\{1, \dots, N - 1\}$ (`CardNonregularResiduesModPowSubOneLe.lean:15–56`). Union-bounding over prime divisors of $d$ gives $\lvert B\rvert \le \sum_{p \mid d}(q^{d/p} - 2)$ (`:57–64`) and hence
$$2 d\left(q^d - 1\right) \le (d - 1)^2 + 4 d^2 \sum_{p \in \mathrm{primeFactors}(d)} \left(q^{d/p} - 2\right).$$

*Step 2: Numerical elimination of all $(q, d) \notin \{(2, 4), (2, 6)\}$ (`sep_numerical_ineq`, `SeparationNumericalIneqCuspidalGL.lean:8–118`).* First, `sepIneq_sum_lt` (`:13–32`) injects $p \mapsto d/p$ from $\mathrm{primeFactors}(d)$ into $\{0, \dots, \lfloor d/2\rfloor\}$ (since $d/(d/p) = p$ and $p \ge 2 \implies d/p \le \lfloor d/2\rfloor$) and applies `Nat.geomSum_lt` ($q \ge 2$) to bound $S := \sum_{p \mid d}(q^{d/p} - 2) \le \sum_{p \mid d} q^{d/p} < Q := q^{\lfloor d/2\rfloor + 1}$. Next, `sep_numerical_ineq` (`:68–118`) splits on $d \ge 11$ versus $1 \le d \le 10$ (`:70`):
- For $d \ge 11$ (`sepIneq_large`, `:34–60`), write $d = (\lfloor d/2\rfloor + 1) + k$ with $k \ge 5$; induction gives $4 k + 5 \le 2^k$ (`sepIneq_four_mul_add_five_le`, `:8–11`), whence $2 d + 1 \le 4 k + 5 \le 2^k \le q^k =: R \le Q$ (`:40–44, 56`) and $(d - 1)^2 + 4 d^2 S \le (d - 1)^2 + 4 d^2 Q < 2 d(2 d + 1)Q - 2 d \le 2 d(Q R - 1) = 2 d(q^d - 1)$ (`:57–60`).
- For $1 \le d \le 10$ (`:72–118`), substitute $q = 2 + t$ ($t \in \mathbb N$, with $t \ge 1$ when $d \in \{4, 6\}$ under $\neg(q = 2 \land (d = 4 \lor d = 6))$, `:86`), evaluate $\mathrm{primeFactors}(d)$ explicitly for each $d \in \{1, \dots, 10\}$ (`:73–82`), cast $(2 + t)^k - c$ to $\mathbb Z$ (`sepIneq_sub`, `:62–66`), and discharge each `interval_cases` goal by polynomial `nlinarith` (`:96–117`): in particular, $(2, 2)$ gives $1 < 12$, $(3, 2)$ gives $17 < 32$, $d = 4$ gives $9 + 64(q^2 - 2) < 8(q^4 - 1)$ for all $q \ge 3$ (leaving $137 \ge 120$ at $q = 2$), and $d = 6$ gives $25 + 144(q^3 + q^2 - 4) < 12(q^6 - 1)$ for all $q \ge 3$ (leaving $1177 \ge 756$ at $q = 2$).

*Step 3: Elimination of $(q, d) = (2, 4)$, $N = 15$ (`no_norm_eight_of_fourier_vanishing_order_fifteen`, `NoNormEightOfFourierVanishingOrderFifteen.lean:8–58`).* Here $\sum_{k=0}^{14} c_k^2 = 8$, and every $j \in \{0, \dots, 14\}$ not divisible by $5$ is regular ($15 \nmid j(2^2 - 1) = 3j$). When $5 \mid j$, $\omega^{3j} = (\omega^{15})^{j/5} = 1$; hence $(\omega^{3j} - 1)\widehat c(j) = 0$ for **every** $0 \le j < 15$ (`:18–26`). Reindexing $(\omega^{3j} - 1)\sum_{k=0}^{14} c_k \omega^{j k} = \sum_{k=0}^{14} (c_{(k+12)\bmod 15} - c_k)(\omega^j)^k = 0$ across the $15$ pairwise distinct evaluation points $1, \omega, \dots, \omega^{14}$ and invoking Mathlib's Vandermonde annihilation theorem `Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero` (`Mathlib/LinearAlgebra/Vandermonde.lean:248`) forces $c_{(k+12)\bmod 15} = c_k$, i.e. $c$ has period $3$ (`:27–49`). Summing over the five period-$3$ blocks gives $8 = \sum_{k=0}^{14} c_k^2 = 5(c_0^2 + c_1^2 + c_2^2)$, impossible in $\mathbb Z$ (`:50–58`).

*Step 4: Elimination of $(q, d) = (2, 6)$, $N = 63$ (`no_norm_twelve_order_sixtythree`, `NoNormTwelveOrderSixtythree.lean:8–218`).* Here $\sum_{k=0}^{62} c_k^2 = 12$, and $\widehat c(j) = 0$ whenever $21 \nmid j$ and $9 \nmid j$ (since $2^3 - 1 = 7$ and $2^2 - 1 = 3$). By discrete Fourier inversion $\frac{1}{63}\sum_{j=0}^{62}\omega^{-j m}\widehat c(j) = c_m$ (`fourier_inv_sixtythree`, `:22–45`):
- Since $(\omega^{-21 j} - 1)\widehat c(j)$ vanishes on multiples of $3$ (and every $j$ with $21 \mid j$ or $9 \mid j$ is a multiple of $3$!), $c_{n + 21} = c_n$ for all $n < 42$ (`apply_add_21_eq_of_fourier_vanish_order_63`, `:87–105`), reducing $12 = 3\sum_{k=0}^{20} c_k^2 \implies \sum_{k=0}^{20} c_k^2 = 4$ (`:126–136, 170–171`).
- Since $(\omega^{-7 j} - 1)(\omega^{-3 j} - 1)\widehat c(j)$ vanishes both when $9 \mid j$ ($\omega^{-63(j/9)} = 1$) and when $21 \mid j$ ($\omega^{-63(j/21)} = 1$), expanding the four shifts yields $c_{m+10} - c_{m+3} - c_{m+7} + c_m = 0$ (`mixed_diff_sixtythree`, `:47–85`), so $c_{m+7} - c_m$ depends **only on $m \bmod 3$** (`hD`, `:114–125`).
Write $(x, y, z) := (c_7 - c_0, c_8 - c_1, c_9 - c_2)$; by period $21$, $x + y + z = (c_7 - c_0) + (c_{14} - c_7) + (c_{21} - c_{14}) = 0$ (`:178–183`). For each $0 \le b < 7$, as $m$ runs over $\{b, b + 7, b + 14\}$, $m \bmod 3$ permutes $\{0, 1, 2\}$, so
$$x^2 + y^2 + z^2 = (c_{b+7} - c_b)^2 + (c_{b+14} - c_{b+7})^2 + (c_b - c_{b+14})^2 \le 3\left(c_b^2 + c_{b+7}^2 + c_{b+14}^2\right)$$
by $(c_b + c_{b+7} + c_{b+14})^2 \ge 0$ (`hcol`, `:146–169`). Summing over $0 \le b < 7$ gives $7(x^2 + y^2 + z^2) \le 3\sum_{k=0}^{20} c_k^2 = 12$; substituting $z = -x - y$ gives $14(x^2 + x y + y^2) \le 12$ (`:172–190`). Because $4(x^2 + x y + y^2) = (2x + y)^2 + 3 y^2 \ge 0$ for $x, y \in \mathbb Z$, this forces $x = y = z = 0$, so $c_{b+7} = c_b$ everywhere and $4 = \sum_{k=0}^{20} c_k^2 = 3\sum_{b=0}^6 c_b^2$, impossible in $\mathbb Z$ (`:191–218`). $\square$

**Theorem 13.46 (Accurately conditioned elliptic character formulas, `cuspElliptic_statement`, and payment to §13.4.12's representation-level consumers).** [Lean, read] *Let $F$ be a finite field of cardinality $q = \lvert F\rvert \ge 2$, inheriting `(I1)` (§13.4.9), `(I2)` (§13.4.10), `(I3b)` (§13.4.4), `(I4)`–`(I6)` (§§13.4.5–13.4.6), `(I8)` (`irr_of_norm_one`, `star_virt_eq_inv`, `extZero_spec`, §13.4.10), virtual integral expansions (§13.4.11), and Mathlib's finite-group Schur/orthonormality interfaces (`[Lean]`).*

- **(A) Two-tier elliptic character formula on $\mathrm{GL}_d(F)$ ($d \ge 1$).** *Fix an injective multiplicative lift $\theta_0 : \bar F^\times \hookrightarrow \mathbb C^\times$ and a primitive $(q^d - 1)$-st root of unity $\zeta \in \bar F^\times$ with $\omega := \theta_0(\zeta)$, and let $\chi : \mathrm{GL}_d(F) \to \mathbb C$ satisfy `CuspElliptic.IsCuspChar χ`:*
  1. **Direct Frobenius-invariant Fourier formula (without `exists_regular`; `character_elliptic_eq_coeff_sum_lemma`, `EqOfIsPrimitiveOfEqOnEllipticFiniteGL.lean:127–210`).** *The integer Gram sequence $(a_k)_{k \ge 0}$ of Lemma 13.44 satisfies $a_{k q^i \bmod (q^d - 1)} = a_k$, $\sum_{k=0}^{q^d-2} a_k^2 = d$, $\operatorname{sgn}(\sum_{k=0}^{q^d-2} a_k) = (-1)^{d-1}$, and for every elliptic matrix $x \in \mathrm{GL}_d(F)$ whose irreducible characteristic polynomial equals $\operatorname{minpoly}_F(\zeta^j)$ ($\deg\operatorname{minpoly}_F(\zeta^j) = d$),*
     $$\chi(x) = \sum_{k=0}^{q^d-2} a_k\,\omega^{j k}.$$
  2. **Signed single-orbit root-sum formula and central twist (explicitly conditioned on the named `R2 [Lean]` input `GlobalTheory.CuspFormula.exists_regular`, `ExistsLabel.lean:49`).** *Assume in addition `exists_regular`. Then there exists a regular exponent $k_0 \in \{0, \dots, q^d - 2\}$ ($\forall\,1 \le e < d,\; (q^d - 1) \nmid k_0(q^e - 1)$) such that $\chi = (-1)^{d-1}\psi_{s_{k_0}}$ on $\mathrm{GL}_d(F)$, i.e. $a_k = (-1)^{d-1}$ on the $d$-element Frobenius orbit $\{k_0 q^i \bmod (q^d - 1) : 0 \le i < d\}$ and $a_k = 0$ elsewhere. Writing $\theta(z) := \theta_0(z)^{k_0}$ on the embedded degree-$d$ field units $\mathbb F_{q^d}^\times = \langle \zeta\rangle$, every elliptic element $x \in \mathrm{GL}_d(F)$ with eigenvalue $z \in \mathbb F_{q^d}^\times$ satisfies*
     $$\chi(x) = (-1)^{d-1} \sum_{i=0}^{d-1} \theta\!\left(z^{q^i}\right),$$
     *and every central scalar $c \in F^\times \subseteq \mathbb F_{q^d}^\times$ satisfies $\chi(c x) = \theta(c)\,\chi(x)$ on elliptic classes (and on all of $\mathrm{GL}_d(F)$ via Schur's lemma as in `nameCentral`, Lemma 13.38).*
- **(B) Elliptic determination of cuspidal characters (`GlobalTheory.CuspGL.cuspElliptic_statement : CuspElliptic.Statement`, `IrrCharEqOneOfSubsingleton.lean:45–52` — proved without `exists_regular`).** *Under the hypotheses of Part (A1) alone (without invoking `exists_regular`), `CuspElliptic.Statement` holds for **every** finite field $F$ and **every** $d \ge 0$: if $\chi, \chi' : \mathrm{GL}_d(F) \to \mathbb C$ satisfy `CuspElliptic.IsCuspChar` and $\chi(x) = \chi'(x)$ whenever $\operatorname{charpoly}(x) \in F[X]$ is irreducible, then $\chi = \chi'$ on all of $\mathrm{GL}_d(F)$.*
- **(C) Payment to §13.4.12's representation-level consumers (`LabelMapNonempty.lean:18–127`, `CuspidalParametrization.lean:50–72`).** *Let $K$ be a finite field, $C : \mathrm{LabelConv}\,K$, and $d \ge 1$:*
  1. *In `LabelMapNonempty.iso_of_label` (`:83–120` — the **unique** consumer of `cuspElliptic_statement` in the archive, at `:94`), given simple cuspidal representations $\tau, \tau' : \mathrm{FDRep}\,\mathbb C\,(\mathrm{GL}(\mathrm{Fin}\,d, K))$ sharing `HasCuspLabel C τ P` and `HasCuspLabel C τ' P`, expressing any root $z \in \bar K^\times$ of an irreducible $\operatorname{charpoly}(\gamma)$ ($\gamma \in \mathrm{GL}_d(K)$) as $C.\mathrm{gen}(d)^m$ equates $\chi_\tau(\gamma) = \chi_{\tau'}(\gamma)$ on all elliptic elements; Part (B) (`cuspElliptic_statement`) upgrades elliptic agreement to global character equality $\chi_\tau = \chi_{\tau'}$ on $\mathrm{GL}_d(K)$, which **(U4)** (`zIdemOrthogonal_holds`, `:108–120`; read at `R3` in [§13.4.15](#13415-central-idempotent-orthogonality-zidemorthogonal_holds-and-the-representation-level-bridge-to-pmgreencuspidal)) upgrades to $\tau \cong \tau'$. Consequently, interface **(U2)** of Table 13.4.12 is discharged to conditional `R3 [Lean, read]`.*
  2. *In `LabelMapNonempty.exists_label` (`:18–81`) and `finrank_of_simple_cuspidal` (`CuspidalParametrization.lean:50–72`), the bridges `isIrrChar_of_norm_one` (`IrrCharEqOneOfSubsingleton.lean:26–32`), `isPrimitive_of_isCuspChar` (Lemma 13.43(4)), and `regular_iff_natDegree_and_exists_elliptic` (Lemma 13.44(1)) supply all surrounding hypotheses to **(U1)** `exists_regular` (`ExistsLabel.lean:49`), leaving **(U1)** as the sole remaining character-formula `R2 [Lean]` input on the exhaustion and representation-degree legs of `cuspParam_all` $\to$ `PM.greenCuspidal` (discharged at `R3` by Theorem 13.54 in §13.4.14).*

*Proof.* **Part (A1) (`EqOfIsPrimitiveOfEqOnEllipticFiniteGL.lean:127–210`).** By `isIrrChar_of_norm_one` (`IrrCharEqOneOfSubsingleton.lean:26–32`, combining `matrixChar_iff_isChar` with `(I8)` `irr_of_norm_one`), `CuspElliptic.IsIrrChar χ` implies `BI.IsIrrChar ℂ ℂ χ`, and Lemma 13.43(4) gives `IsPrimitive (extZero χ)`. Lemma 13.44(2)–(3) supplies $a : \mathbb N \to \mathbb Z$ with $\sum_{k=0}^{m-1} a_k^2 = d\,\langle \chi, \chi\rangle_G = d$ ($m := q^d - 1$, using Schur self-pairing $\langle \chi, \chi\rangle_G = 1$) and $\operatorname{sgn}(\sum_{k=0}^{m-1} a_k) = (-1)^{d-1}$ since $\chi(1) > 0$. Now let $x \in \mathrm{GL}_d(F)$ satisfy $\operatorname{charpoly}(x) = \operatorname{minpoly}_F(\zeta^j)$ of degree $d$. Applying `(I5b)` (`expand_primitive`) at the unit $\operatorname{toLin}'(x)$ and Clause 1 of `extZero_spec` gives $\lvert G\rvert\,d\,\chi(x) = \sum_{k=0}^{m-1} (a_k\lvert G\rvert)\,\psi_{s_k}(\operatorname{toLin}'(x))$ (`:150–155`). Because $\operatorname{charpoly}(x)$ is irreducible, `(I3b)` (`psi_of_irreducible_charpoly`, §13.4.4) kills all proper invariant-subspace terms of $\psi_{s_k}$ and evaluates $\psi_{s_k}(\operatorname{toLin}'(x)) = R_k(\operatorname{minpoly}_F(\zeta^j)) = \sum_{i=0}^{d-1} \omega^{j q^i k}$ (`:156–169`). Exchanging the sums over $0 \le k < m$ and $0 \le i < d$, since $\gcd(q^i, m) = 1$, multiplication by $q^i \bmod m$ permutes $\{0, \dots, m - 1\}$ (`sum_range_apply_mul_mod_eq_of_coprime`, `:109–125`), and `(I5)` (`ipGL_rootSum_eq_of_modEq`) gives $a_{k q^i \bmod m} = a_k$ (`:183–188`). Therefore each of the $d$ inner sums over $k$ equals $\sum_{k=0}^{m-1} a_k \omega^{j k}$ (`:178–193`); adding the $d$ identical copies and canceling $\lvert G\rvert\,d \neq 0$ yields $\chi(x) = \sum_{k=0}^{m-1} a_k \omega^{j k}$ (`:194–210`).

**Part (A2) (`LabelMapNonempty.lean:22–81`).** Adjoining the named `R2 [Lean]` interface `GlobalTheory.CuspFormula.exists_regular` (`ExistsLabel.lean:49`) to `isIrrChar_of_norm_one` and `isPrimitive_of_isCuspChar` produces a regular exponent $k_0$ with $\chi(x) = (-1)^{d-1}\psi_{s_{k_0}}(\operatorname{toLin}'(x))$ for all $x \in \mathrm{GL}_d(F)$ (`LabelMapNonempty.lean:22–23`). On any elliptic $x$ whose irreducible characteristic polynomial $Q$ has root $z = \zeta^j \in \mathbb F_{q^d}^\times$, `(I3b)` again collapses $\psi_{s_{k_0}}(\operatorname{toLin}'(x))$ to $R_{k_0}(Q) = \sum_{i=0}^{d-1} \theta_0(z^{q^i})^{k_0} = \sum_{i=0}^{d-1} \theta(z^{q^i})$ (`:60–65`), giving the signed single-orbit root sum. For $c \in F^\times$, scaling $x \mapsto c x$ scales its eigenvalues $z^{q^i} \mapsto (c z)^{q^i} = c\,z^{q^i}$ ($c^q = c$), factoring out $\theta(c)$ term by term (`NameCentral.lean:36–108`, Lemma 13.38).

**Part (B) (`IrrCharEqOneOfSubsingleton.lean:12–52` and `EqOfIsPrimitiveOfEqOnEllipticFiniteGL.lean:213–302`).** Split on whether $d = 0$:
- *Degenerate rank $d = 0$ (`irrChar_eq_one_of_subsingleton`, `IrrCharEqOneOfSubsingleton.lean:12–24`):* When $d = 0$, $\mathrm{GL}_0(F)$ is a subsingleton $\{1\}$ of cardinality $1$. For any `CuspElliptic.IsIrrChar χ` with matrix witness of rank $n \in \mathbb N$, $\chi(1) = n$ and unit norm reads $n^2 = 1$, forcing $n = 1$ and $\chi(x) = \chi(1) = 1 = \chi'(x)$ (`:46–49`).
- *Positive rank $d > 0$ (`eq_of_isPrimitive_of_eq_on_elliptic`, `EqOfIsPrimitiveOfEqOnEllipticFiniteGL.lean:213–302`):* By `isIrrChar_of_norm_one` and Lemma 13.43(4), both $\chi$ and $\chi'$ satisfy `BI.IsIrrChar ℂ ℂ` and `IsPrimitive (extZero _)`. Assume for contradiction that $\chi \neq \chi'$ (`:222`). By `(I1)` (`TeichEmb.exists_teichmuller`, §13.4.9), choose an injective multiplicative lift $\theta_0 : \bar F^\times \hookrightarrow \mathbb C^\times$, and pick a generator $\zeta$ of the cyclic group $\{z \in \bar F^\times : z^{q^d - 1} = 1\}$ so $\omega := \theta_0(\zeta)$ is a primitive $(q^d - 1)$-st root of unity in $\mathbb C$ (`:223–251`). Let $a, b : \mathbb N \to \mathbb Z$ be the integer Gram sequences of $\chi, \chi'$ from Lemma 13.44(2). Because $\chi$ and $\chi'$ are distinct irreducible characters, Schur orthogonality (`finiteGroupFunctionPairing_self_irreducible_algClos` and `finiteGroupFunctionPairing_eq_zero_of_distinct_irredu`, §13.4.10) gives $\langle \chi, \chi\rangle_G = \langle \chi', \chi'\rangle_G = 1$ and $\langle \chi, \chi'\rangle_G = 0$, so Lemma 13.44(3) yields $\sum_{k=0}^{N-1} a_k^2 = d$, $\sum_{k=0}^{N-1} b_k^2 = d$, and $\sum_{k=0}^{N-1} a_k b_k = 0$ (`:253–269`). By Lemma 13.44(2) and positivity of degrees $\chi(1), \chi'(1) \in \mathbb Z_{>0}$ (`isCharacterOverSubfield_restrict_classFunction_one`, §13.4.10), both $\sum_{k=0}^{N-1} a_k$ and $\sum_{k=0}^{N-1} b_k$ carry the exact sign of $\prod_{i=1}^{d-1}(1 - q^i)$, hence $(\sum_{k=0}^{N-1} a_k)(\sum_{k=0}^{N-1} b_k) > 0$ (`:270–284`). Finally, for every regular residue $0 \le j < N$, $\zeta^j$ satisfies $(\zeta^j)^{q^e} \neq \zeta^j$ for $1 \le e < d$, so Lemma 13.44(1) (`regular_iff_natDegree_and_exists_elliptic`) supplies an elliptic matrix $x_j \in \mathrm{GL}_d(F)$ with $\operatorname{charpoly}(x_j) = \operatorname{minpoly}_F(\zeta^j)$ of degree $d$ (`:285–297`). Part (A1) together with the hypothesis $\chi(x_j) = \chi'(x_j)$ gives $\sum_{k=0}^{N-1} a_k \omega^{j k} = \chi(x_j) = \chi'(x_j) = \sum_{k=0}^{N-1} b_k \omega^{j k}$ for every regular $j$, contradicting Lemma 13.45 (`:298–302`).

**Part (C) (`LabelMapNonempty.lean:18–127` and `CuspidalParametrization.lean:50–72`).**
1. In `iso_of_label` (`LabelMapNonempty.lean:83–120`), fix a root $x \in \bar K^\times$ of $P$ (`:89`). For any $\gamma \in \mathrm{GL}_d(K)$ with irreducible $\operatorname{charpoly}(\gamma)$, $\det(\gamma) \neq 0$ rules out $\operatorname{charpoly}(\gamma) = X$ (`:97–101`), so any root $z \in \bar K^\times$ of $\operatorname{charpoly}(\gamma)$ satisfies $z^{\lvert K\rvert^d - 1} = 1$ (`:102–103`) and hence $z = C.\mathrm{gen}(d)^m$ for some $m \in \mathbb N$ (`:104–105`). Applying the elliptic trace clauses of `h : HasCuspLabel C τ P` and `h' : HasCuspLabel C τ' P` at $(x, \gamma, z, m)$ equates $\chi_\tau(\gamma) = (-1)^{d-1}\sum_{i < d} C.\iota(x)^{m\,\lvert K\rvert^i} = \chi_{\tau'}(\gamma)$ (`:106`). Passing `isCuspChar_character τ hs hc` and `isCuspChar_character τ' hs' hc'` into `cuspElliptic_statement` (`:94–95`, Part B) produces `heq : τ.character = τ'.character` on all of $\mathrm{GL}_d(K)$. Lines `:107–120` then deduce `zIdem τ = zIdem τ'` from `heq` (`finrank` at $1$ and values at $\gamma^{-1}$) and invoke **(U4)** `zIdemOrthogonal_holds` to conclude `Nonempty (τ ≅ τ')`.
2. In `exists_label` (`:18–81`, and identically at the start of `finrank_of_simple_cuspidal`, `CuspidalParametrization.lean:54–57`), `h := isCuspChar_character τ hs hc` is converted by `isIrrChar_of_norm_one` (`:23`) and `isPrimitive_of_isCuspChar` (`:23`, Lemma 13.43(4)) into the exact premises of `exists_regular`, producing a regular $k$ with $\chi_\tau = (-1)^{d-1}\psi_{s_k}$; line `:36` then invokes `regular_iff_natDegree_and_exists_elliptic` (Lemma 13.44(1)) to certify $\deg\operatorname{minpoly}_K(C.\mathrm{gen}(d)^k) = d$, and lines `:51–81` verify `HasCuspLabel C τ (minpoly K (C.gen d ^ k))` by reindexing $C.\iota(z^{\lvert K\rvert^i})^k = C.\iota(x_0^{\lvert K\rvert^i})^m$ on $z = C.\mathrm{gen}(d)^m$ and $x_0 = C.\mathrm{gen}(d)^k$. $\square$

---

#### Remarks

1. *Classical provenance: Green (1955) and S. I. Gelfand (1970).* In Green's original paper `[Green1955]`, cuspidal ("primary irreducible") characters $(-1)^{d-1} I_d^1[\{1\}]$ are constructed first as explicit virtual combinations of characters induced from centralizers (Theorem 12, p. 439, and Lemma 7.7, p. 441), so single-orbit concentration is built into their definition before completeness of the full character table (Theorem 14, p. 444) proves exhaustion; Green explicitly records the smallest case $\mathrm{GL}(2, 2) \cong \mathfrak S_3$ and its linear cuspidal character $-I_2^1[1]$ in §8 Remark 3 (pp. 444–445, matching our Example 13.41). S. I. Gelfand `[Gelfand1970]` (*Mat. Sb.* **83(125)** (1970), 15–41; *Math. USSR-Sb.* **12**(1) (1970), 13–39, assuming $q > 2$ in §0) placed the intrinsic characterization of cuspidal ("analytical") representations via unipotent-radical vanishing (§3, Proposition 3.2 and Theorem 3.3) alongside the regular elliptic root-sum formula and Frobenius-orbit equivalence of constructed cuspidal parameters (§6, (6.1)), without stating an independent regular-elliptic uniqueness theorem for arbitrary cuspidal characters. Notice how the archive proves that determination theorem directly for all $q \ge 2$: it uses Green's invariant-subspace Möbius basis $\psi_{s_k}$ (`(I4)`–`(I6)`) to expand unipotent-vanishing characters into integer Fourier modes $a_k$ and separates them by Parseval before `exists_regular` is ever proved.
2. *Why $(2, 2)$ and $(3, 2)$ are exceptions in §13.4.12's `Pin` (`PairCheckThreeTwo.lean`) yet pass automatically in Lemma 13.45 (`SeparationNumericalIneqCuspidalGL.lean`).* Both §13.4.12 (`Pin.2`) and Lemma 13.45 bound the discrete Fourier energy of an integer vector supported on non-regular residues modulo $q^d - 1$, and both isolate $(2, 4)$ ($N = 15$) and $(2, 6)$ ($N = 63$). Why did `Pin.2` also have to treat $(2, 2)$ and $(3, 2)$ by hand, whereas `sep_numerical_ineq` handles $(2, 2)$ ($1 < 12$) and $(3, 2)$ ($17 < 32$) with room to spare? Because `Pin.2` works purely on the torus $K^\times$ without knowing the ambient $\mathrm{GL}_d(F)$ identity value `(I2)`, so it treats the $j = 0$ residue uniformly alongside all other residues in $D$ with the worst-case bound $\lvert\mathrm{dif}(1)\rvert \le 2d$ (which actually vanishes for two orbit indicator vectors, though `PinChar.card_le` bounds every point of $D$ uniformly by $(2d)^2 = 16$!). By contrast, `orthogonal_int_vectors_not_agree_on_regular` works with **arbitrary** orthogonal norm-$d$ integer vectors $a, b$ (not yet known to lie in $\{0, \pm 1\}$), so on nonzero non-regular residues $j \in B$ it still pays $(2d)^2 = 4 d^2$, **but** at $j = 0$ the degree-and-sign law $d\,\chi(1) = (\sum a_k)\prod_{i=1}^{d-1}(1 - q^i)$ forces $S_a$ and $S_b$ to have the **same sign**, compressing $\lvert\widehat c(0)\rvert^2 = (S_a - S_b)^2$ from $(2d)^2 = 16$ down to $(d - 1)^2 = 1$ at $d = 2$! At $(2, 2)$ ($B = \emptyset$) that drops the upper bound from $16$ to $1 < 12$, and at $(3, 2)$ ($\lvert B\rvert = 1$, $j = 4$) from $32$ to $1 + 16 = 17 < 32$.
3. *Where all four clauses of `extZero_spec` do work.* In Section 13.4.10 (Remark 13.4.10(4) and the `proof-map` note), the positive-sign path `isChar_psi_rootSum_of_regular` needed only Clause 3 of `extZero_spec` (equating unit-sum pairings on $\operatorname{End}_F(F^d)$ with $\mathrm{GL}_d(F)$-pairings). Lemma 13.43(4) and Theorem 13.46(A1) explain why `GeneralLinearFunctionExtendZeroEndProperties.lean` proved all **four** clauses: `finsum_nilRad_extZero_eq_zero` uses **Clause 1** on invertible cosets and **Clause 2** (vanishing on singular endomorphisms, combined with `charpoly_block`) on singular stabilizer elements, while `isPrimitive_extZero_of_sum_unipotent` and `character_elliptic_eq_coeff_sum_lemma` use **Clause 4** (conjugation invariance on $\operatorname{End}_F(F^d)$) to transport nilradicals across arbitrary proper subspaces and expand primitive class functions.

**Table 13.4.13 (source-to-text map for §13.4.13; full per-file byte SHA-256s in `SOURCE-MAP.md`).** Paths are relative to `lean/` in the pinned archive (`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`); `CT/` denotes `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/`.

| Reading / tag | Declaration(s) | Archive or Mathlib path and lines | Role in §13.4.13 |
|---|---|---|---|
| Definitions / `[Lean, read]` | `IsChar`, `IsIrrChar`, `unipBlock`, `IsCuspChar`, `CuspElliptic.Statement`; `lowSub`, `unip` | `src/Formalism/UnipotentAdelicQuotients/CuspEllipticValues.lean:7–26`; `CT/ExistsStandardUnipotentRadicalBijOnNilradical.lean:11–15` | Definition 13.9 |
| R3 / `[Lean, read]` | `finrank_lowSub_of_le`, `toLin'_mem_nilRad_lowSub_iff`, `exists_unip_bijOn_nilRad`; `char_coset_sum_eq_zero`; `charpoly_eq_restrict_mul_mapQ`, `charpoly_block`; `exists_linearEquiv_mem_iff_of_finrank_eq`, `finsum_nilRad_extZero_eq_zero`, `isPrimitive_extZero_of_sum_unipotent`; `matrixChar_iff_isChar`, `isPrimitive_of_isCuspChar` (+ `*Statement.lean` wrappers) | `CT/ExistsStandardUnipotentRadicalBijOnNilradical.lean:62–159`; `CT/CharacterCosetSumEqZeroOfSubgroupSum.lean:10–44`; `CT/CharpolyBlockAndInvariantUnderStabilizerNilradic.lean:10–55`; `CT/IsPrimitiveExtendZeroOfSumUnipotentRadical.lean:12–100`; `CT/MatrixTraceIffIsCharacterOverSubfieldComplex.lean:7–28`; `CT/IrrCharEqOneOfSubsingleton.lean:34–43` | Lemma 13.43 |
| R3 / `[Lean, read]` | `pow_card_pow_eq_iff_natDegree_minpoly_dvd`, `exists_GL_charpoly_eq_minpoly`, `regular_iff_natDegree_and_exists_elliptic`; `character_pairing_eq_finrank_hom`, `pair_add_nat_pos_symm`, `finsum_mul_star_virt_int`; `exists_int_coeff_of_isPrimitive`; `torus_orthogonality`, `sum_coef_mul_eq_pair` (+ `*Statement.lean` wrappers) | `CT/RegularIffNatDegreeAndExistsEllipticGL.lean:8–85`; `CT/FiniteGroupFunctionPairingAddNatPosSymm.lean:7–54`; `CT/VirtualCharacterInnerEqIntMulCard.lean:11–40`; `CT/ExistsIntCoeffPrimitiveGLCharacter.lean:17–67`; `CT/FrobeniusTorusCharacterOrthogonality.lean:9–92`; `CT/EqOfIsPrimitiveOfEqOnEllipticFiniteGL.lean:33–100` | Lemma 13.44 |
| R3 / `[Lean, read]` | `abs_sum_le_sum_sq_int`, `orthogonal_int_vectors_not_agree_on_regular`; `parsevalSep_orth`, `parsevalSep_identity`, `parsevalSep_bound`; `card_nonregular_residues_le`; `sepIneq_sum_lt`, `sepIneq_large`, `sep_numerical_ineq`; `no_norm_eight_of_fourier_vanishing_order_fifteen`; `fourier_inv_sixtythree`, `mixed_diff_sixtythree`, `apply_add_21_eq_of_fourier_vanish_order_63`, `no_norm_twelve_order_sixtythree` (+ `*Statement.lean` wrappers) | `CT/OrthogonalIntVectorsNotAgreeOnRegular.lean:13–61`; `CT/ParsevalBoundIntegerVectorSmallFourierSupport.lean:8–112`; `CT/CardNonregularResiduesModPowSubOneLe.lean:8–64`; `CT/SeparationNumericalIneqCuspidalGL.lean:8–117`; `CT/NoNormEightOfFourierVanishingOrderFifteen.lean:8–58`; `CT/NoNormTwelveOrderSixtythree.lean:8–218` | Lemma 13.45 |
| R3 / `[Lean, read]` | `sum_range_apply_mul_mod_eq_of_coprime`, `character_elliptic_eq_coeff_sum_lemma`, `eq_of_isPrimitive_of_eq_on_elliptic`; `irrChar_eq_one_of_subsingleton`, `isIrrChar_of_norm_one`, `cuspElliptic_statement`; consumer calls in `exists_label`, `iso_of_label`, `finrank_of_simple_cuspidal` | `CT/EqOfIsPrimitiveOfEqOnEllipticFiniteGL.lean:109–302`; `CT/IrrCharEqOneOfSubsingleton.lean:12–32, 45–52`; `src/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/LabelMapNonempty.lean:18–127`; `src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalParametrization.lean:50–72` | Theorem 13.46(A)–(C) |
| `[Lean, read]` (Mathlib, pin `0df444a`) | `IsIdempotentElem.trace_eq_zero_iff`; `Matrix.charpoly_fromBlocks_zero₂₁`; `Algebra.charpoly_leftMulMatrix`; `Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero` | `Mathlib/LinearAlgebra/Trace.lean:340`; `Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean:187`; `Mathlib/LinearAlgebra/Matrix/Charpoly/Minpoly.lean:75`; `Mathlib/LinearAlgebra/Vandermonde.lean:248` | Lemmas 13.43(2)–(3), 13.44(1), and 13.45(Step 3) |
| Inherited `R3` | `(I1)` `TeichEmb.exists_teichmuller`, `(I2)` `psi_one`, `(I3b)` `psi_of_irreducible_charpoly`, `(I4)`–`(I6)` (`ipGL` Gram, `expand_primitive`, `ipGL_rootSum_eq_of_modEq`, `rootPowerSum_charpoly_mem_virtualCharacters_GL`), `(I8)` (`irr_of_norm_one`, `star_virt_eq_inv`, `extZero_spec`), `mem_virt_iff_sub`, `nameCentral`, `PM.greenCuspidal` | Sections 13.4.4–13.4.12 | Consumed by citation without re-proof |
| R2 / `[Lean]` named interfaces | **(U1)** `GlobalTheory.CuspFormula.exists_regular` (`ExistsLabel.lean:49`; read at `R3` in §13.4.14); **(U4)** `zIdemOrthogonal_holds` (`LabelMapNonempty.lean:108`; read at `R3` in [§13.4.15](#13415-central-idempotent-orthogonality-zidemorthogonal_holds-and-the-representation-level-bridge-to-pmgreencuspidal)); deeper monomial-basis/trace-comparison inputs inside `(I6)` (§13.4.5); Mathlib `FDRep.scalar_product_char_eq_finrank_equivariant` / `char_orthonormal` (read at `R3` in §13.4.15) | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabel.lean:49`; `src/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/LabelMapNonempty.lean:108` | Retained as named statement-level inputs here; Theorem 13.46(A2) is conditioned explicitly on `exists_regular` (hypothesis removed by Theorem 13.54 in §13.4.14), whereas Theorem 13.46(A1) & (B) do **not** depend on `exists_regular` |
| Our check | `verify_elliptic_character.py` (`85725745…daf2`): 6,210 exact assertions covering all 39 archive files, Examples 13.41–13.42 over $\mathbb Q(\zeta_3)$ and $\mathbb Q(\zeta_8)$, and `sep_numerical_ineq` + $N \in \{15, 63\}$ Fourier bounds | Run certificate (`sources/SOURCES.md`) | Exact computational verification |

### 13.4.14 Converse regular-label existence: `exists_regular`

**Motivation.** After Section 13.4.13 one character-theoretic interface of the representation-level parametrization `PM.greenCuspidal` was still held at statement level: **(U1)** `GlobalTheory.CuspFormula.exists_regular` (`ExistsLabel.lean:49`). It is the converse of Proposition 13.6. There a regular exponent $k$ modulo $N := q^d - 1$ (that is, $k q^i \not\equiv k \pmod N$ for $0 < i < d$) was given, and the signed invariant-subspace Möbius inverse $(-1)^{d-1}\psi_{s_k}$ was shown to be an irreducible character of $\mathrm{GL}_d(F)$. Here an irreducible character $\chi$ whose zero extension is primitive is given, and a regular $k$ with $\chi = (-1)^{d-1}\psi_{s_k}$ has to be *found*. Section 13.4.12 uses the answer twice, in the exhaustion leg `exists_label` and in the degree formula $\dim W(P) = \prod_{i=1}^{d-1}(q^i - 1)$ of `finrank_of_simple_cuspidal` (Theorem 13.40(B), items 3 and 1). Section 13.4.13 used it once more, as the hypothesis of Theorem 13.46(A2).

Three statements about labels must be kept apart. The archive proves them in different files, and its consumers take them separately.

- **(Q1) A label exists for a given character.** For every irreducible $\chi$ with `IsPrimitive (extZero χ)` there is some regular $k$ with $\chi = (-1)^{d-1}\psi_{s_k}$. This is `exists_regular`, the subject of this subsection. The quantifiers are $\forall \chi\ \exists k$. Nothing is said about how many $k$ work, or about which regular $k$ occur.
- **(Q2) The label is unique up to Frobenius.** If $(-1)^{d-1}\psi_{s_k} = (-1)^{d-1}\psi_{s_{k'}}$ with $k, k'$ regular, then $k' \equiv k q^i \pmod N$ for some $i < d$. At character level this is the orbit equivalence of Proposition 13.6, Step 7, which pairs both sides with $R_{k'}$ and applies `(I4)`. For polynomial labels it is `hasCuspLabel_unique` and `LabelUniqueAll.label_eq` (Lemma 13.39). For modules, two simple cuspidal modules with the same label are isomorphic by `iso_of_label`, which combines Theorem 13.46(B) with **(U4)**. We only cite these results.
- **(Q3) Every regular label is realized.** For every regular $k$ the function $(-1)^{d-1}\psi_{s_k}$ is an irreducible character (`isCharacter_cuspidal_rootSum_regular`, Proposition 13.6, Step 3). We only cite this result, but it enters the proof of (Q1) at the last step.

The proof of (Q1) is arithmetic on the Gram vector. Lemma 13.44 attaches to $\chi$ the integer vector $a = (a_l)_{l \bmod N}$ with $a_l = \langle \chi, R_l\rangle_G$, which is Frobenius-invariant and satisfies $\sum_l a_l^2 = d$. If $a$ has a nonzero entry $a_k$ at a regular residue $k$, Schur orthogonality against the irreducible character $(-1)^{d-1}\psi_{s_k}$ forces $\chi = (-1)^{d-1}\psi_{s_k}$. The difficulty is to exclude a Gram vector supported on non-regular residues. Example 13.48(5) shows that Frobenius invariance, length $d$, the sign law, norm one, positive degree and primitivity do not exclude it. Integrality of a second family of pairings does. The elementary symmetric functions $e_s$ of the $k$-th powers of the lifted eigenvalues are virtual characters (Lemma 13.50); this is the load-bearing new proof of this subsection, and its classical counterpart is the stability of $R(G)$ under the $\lambda$-operations. On primary classes $d\,e_s$ is a sum of root power sums (Lemma 13.51), so pairing with $\chi$ gives $d \mid \sum_{\lvert I\rvert = s} a_{k\sum_{i \in I} q^i}$. An orbit-stabilizer argument on subsets of $\mathbb Z/d$ turns this into $s \mid a_l$ whenever the period of $l$ divides $d/s$ (Lemma 13.52). A non-regular residue in the support then carries more squared length than $d$ (Lemma 13.53).

The label is a statement about the Gram vector, which is indexed by exponents. It does not say on which elliptic elements $\chi$ lives. On an elliptic $x$ with eigenvalue $\xi$ the conclusion gives $\chi(x) = (-1)^{d-1}\sum_{i<d}\theta_0(\xi)^{k q^i}$. This is a sum of $d$ roots of unity, and in general it is nonzero also when $\operatorname{charpoly}(x)$ is not the label polynomial. Example 13.48(6) counts the zero and nonzero values on $\mathrm{GL}_2(\mathbb F_3)$.

We do **not** re-prove: Lemma 13.44 (integer Gram vectors, degree-and-sign law, inner-product law), the integrality of pairings of virtual characters (`virtualCharacter_inner_eq_int_mul_card`, Lemma 13.44(2)), `(I2)`, `(I5)`, the Frobenius covariance of Section 13.4.6, Green virtuality `(I6)`, `(I8)`, Lemmas 13.28 and 13.30, the realization (Q3), and the elliptic formulas and elliptic determination of Theorem 13.46. Everything read at `R3` here is listed in Table 13.4.14.

#### Worked examples

**Example 13.47 ($\mathrm{GL}_2(\mathbb F_2) \cong \mathfrak S_3$: the one regular orbit, an eigenvalue cancellation, and the esymm divisibility).** [Expository; exact arithmetic over $\mathbb Q(\zeta_3)$ in `verify_regular_label_existence.py`] Keep the notation of Example 13.41: $q = d = 2$, $N = 3$, $\mathbb F_4 = \mathbb F_2[\alpha]$, $\theta_0(\alpha) = \omega_3$, the classes $\{I_2\}$, $C(u_0)$ (the three transpositions of $\mathbb P^1(\mathbb F_2)$) and $C(y)$ (the two $3$-cycles), the Steinberg character $\mathrm{St} = (2, 0, -1)$ and the sign character $\epsilon = (1, -1, 1)$ on these classes, with Gram vector $a = (a_0, a_1, a_2) = (0, -1, -1)$.

1. *Residues.* Multiplication by $2$ on $\mathbb Z/3$ fixes $0$ and swaps $1$ and $2$. The orbit $\{1, 2\}$ is the only regular one. For $q = 2$ the length condition alone excludes non-regular support, because a Gram vector supported on $\{0\}$ would need $a_0^2 = 2$.
2. *The cancellation behind $R_1$.* The class function $R_1 = s_1 \circ \operatorname{charpoly}$ takes the values $(2, 2, \omega_3 + \omega_3^2) = (2, 2, -1)$, and
   $$R_1 = \operatorname{Ind}_B^G \mathbf 1 - \epsilon = \mathbf 1 + \mathrm{St} - \epsilon,$$
   where $B$ is the upper triangular subgroup and $\operatorname{Ind}_B^G \mathbf 1 = \mathbf 1 + \mathrm{St}$ is the permutation character of $G$ on the three lines. Thus $R_1$ is a virtual character but not a character. At the level of eigenvalues, let $x(g) = \{\theta_0(\alpha_1), \theta_0(\alpha_2)\}$ be the lifted roots of $\operatorname{charpoly}(g)$, let $A(g)$ be the eigenvalues of the $3 \times 3$ permutation matrix of $g$, and let $B(g) = \{\epsilon(g)\}$. Then $x(g) + B(g) = A(g)$ as multisets:

   | $g$ | $x(g)$ | $B(g)$ | $A(g)$ |
   |---|---|---|---|
   | $I_2$ | $\{1, 1\}$ | $\{1\}$ | $\{1, 1, 1\}$ |
   | $u_0$ | $\{1, 1\}$ | $\{-1\}$ | $\{1, 1, -1\}$ |
   | $y$ | $\{\omega_3, \omega_3^2\}$ | $\{1\}$ | $\{1, \omega_3, \omega_3^2\}$ |

   This is the kind of decomposition $\varphi = \chi_A - \chi_B$ that Step 3 of Lemma 13.50 produces for an arbitrary virtual character, here for $\varphi = R_1$, $\chi_A = \mathbf 1 + \mathrm{St}$ and $\chi_B = \epsilon$. In particular $R_1(g^j) + p_j(B(g)) = p_j(A(g))$ for all $g$ and all $j \ge 1$, where $p_j$ is the $j$-th power sum.
3. *Solving for $e_2$.* Step 4 of Lemma 13.50 computes $e_2(x(g)) = e_2(A(g)) - e_1(x(g))\,e_1(B(g)) - e_0(x(g))\,e_2(B(g))$. Here $e_2(B) = 0$, $e_2(A)$ is the character of $\Lambda^2(\mathbf 1 + \mathrm{St})$, namely $\mathrm{St} + \epsilon = (3, -1, 0)$, and $e_1(x)\,e_1(B) = R_1\,\epsilon = \epsilon + \mathrm{St} - \mathbf 1 = (2, -2, -1)$. Hence $e_2(x) = \mathbf 1$. The characters $\mathrm{St}$ and $\epsilon$ cancel, and what remains is $\theta_0(\det)^1 = \mathbf 1$, since $\det \equiv 1$ on $\mathrm{GL}_2(\mathbb F_2)$.
4. *The esymm divisibility.* All three classes are primary. Lemma 13.51 reads $2 e^{(k)}_1 = R_k + R_{2k}$ and $2 e^{(k)}_2 = R_{3k} = R_0$. Pairing with $\epsilon$ gives $a_k + a_{2k} = 2\langle \epsilon, e^{(k)}_1\rangle$ and $a_0 = 2\langle \epsilon, \mathbf 1\rangle = 0$. For $k = 1$, $a_1 + a_2 = -2 = 2\langle \epsilon, \mathbf 1 + \mathrm{St} - \epsilon\rangle$.
5. *Conclusion.* The coefficient $a_1 = -1$ at the regular residue $1$ is nonzero, and $\epsilon = (-1)^{2-1}\psi_{s_1}$ (Example 13.41). The orthogonality sum of Step 6 of Theorem 13.54 is $\sum_g \epsilon(g)\,\epsilon(g^{-1}) = (-1)^{2-1} a_1 \lvert G\rvert = 6$. The only elliptic class is $C(y)$, whose characteristic polynomial $X^2 + X + 1$ is the label, so $\mathrm{GL}_2(\mathbb F_2)$ cannot show values off the label class. The next example does.

**Example 13.48 ($\mathrm{GL}_2(\mathbb F_3)$: three regular orbits, a principal-series cancellation, a non-virtual impostor, and values off the label class).** [Expository; exact arithmetic over $\mathbb Q(\zeta_8)$ in `verify_regular_label_existence.py`] Keep the notation of Example 13.42: $q = 3$, $d = 2$, $N = 8$, $\mathbb F_9 = \mathbb F_3[\zeta]$ with $\zeta^2 + \zeta + 2 = 0$, $\theta_0(\zeta) = \omega_8$, the eight classes $I_2$, $-I_2$, $u_1$, $-u_1$, $\operatorname{diag}(1, 2)$, $y_1$, $y_2$, $y_3$ of sizes $1, 1, 8, 8, 12, 6, 6, 6$, the cuspidal characters $\tau_{P_1}, \tau_{P_2}, \tau_{P_3}$ with Gram vectors $a^{(1)}, a^{(2)}, a^{(3)}$, and the quadratic character $\mathrm{sgn} := \theta_0 \circ \det$ ($\theta_0(-1) = \omega_8^4 = -1$).

1. *Residues and periods.* Multiplication by $3$ on $\mathbb Z/8$ fixes $0$ and $4$ and has the three regular orbits $\{1, 3\}$, $\{5, 7\}$ and $\{2, 6\}$. Lemma 13.52 with $s = 2$, $e = 1$ predicts $2 \mid a_0$ and $2 \mid a_4$ for the Gram vector of every primitive irreducible character, and indeed $a^{(r)}_0 = a^{(r)}_4 = 0$ for $r = 1, 2, 3$. Unlike the case $q = 2$, length alone does not decide this: $b_0 = b_4 = \pm 1$ gives $b_0^2 + b_4^2 = 2 = d$.
2. *The cancellation behind $R_1$.* Let $B$ be the upper triangular subgroup and let $\pi := \operatorname{Ind}_B^G(\mathbf 1 \otimes \mathrm{sgn})$ be induced from $\begin{pmatrix} a & b \\ 0 & c\end{pmatrix} \mapsto \theta_0(c)$. It is irreducible of degree $4$ with values $4, -4, 1, -1, 0, 0, 0, 0$ on the eight classes, and
   $$R_1 = \pi - \tau_{P_1}.$$
   On the eight classes the right side is $4 - 2$, $-4 + 2$, $1 + 1$, $-1 - 1$, $0$, $0 + i\sqrt 2$, $0 - i\sqrt 2$, $0$, which are the values of $R_1$. The cuspidal character of the orbit $\{1, 3\}$ enters with coefficient $-1 = (-1)^{d-1}$, and this is $a^{(1)}_1 = -1$. Directly from the character table,
   $$48\,\langle \tau_{P_1}, R_1\rangle = 2 \cdot 2 + (-2)(-2) + 8(-1)(2) + 8(1)(-2) + 0 + 6(-i\sqrt 2)\overline{(i\sqrt 2)} + 6(i\sqrt 2)\overline{(-i\sqrt 2)} + 0 = 4 + 4 - 16 - 16 - 12 - 12 = -48.$$
3. *The esymm identity holds on primary classes only.* For every $x$, $e^{(k)}_2(x) = \theta_0(\det x)^k = \mathrm{sgn}(x)^k$. On primary classes Lemma 13.51 reads $2 e^{(k)}_2 = R_{4k}$ and $2 e^{(k)}_1 = R_k + R_{3k}$. For example, on $y_1$ (roots $\zeta$ and $\zeta^3$), $2 e^{(1)}_2(y_1) = 2\omega_8^4 = -2 = \omega_8^4 + \omega_8^{12} = R_4(y_1)$. On the non-primary class of $\operatorname{diag}(1, 2)$ the identity fails: $2 e^{(1)}_2 = 2\,\mathrm{sgn}(2) = -2$, whereas $R_4 = \theta_0(1)^4 + \theta_0(-1)^4 = 2$. The failure does no harm because a primitive class function vanishes on non-primary classes (`classFn_eq_zero_of_charpoly_not_irreducible_pow`, used in Step 3 of the proof of Theorem 13.54), and indeed $\tau_{P_r}(\operatorname{diag}(1, 2)) = 0$.
4. *Integer pairings.* For $s = 1$, $\langle \tau_{P_1}, e^{(1)}_1\rangle = \langle \tau_{P_1}, R_1\rangle = -1$ and $a^{(1)}_1 + a^{(1)}_3 = -2 = 2 \cdot (-1)$. For $s = 2$, $\langle \tau_{P_1}, \mathrm{sgn}\rangle = 0$ (an irreducible character of degree $2$ against a linear character), so $a^{(1)}_4 = 2 \cdot 0$. The certificate checks $\sum_{\lvert I\rvert = s} a_{k\sum_{i \in I} 3^i} = 2\,\langle \chi, e^{(k)}_s\rangle$ for every $k < 8$, every $s \le 2$ and every cuspidal $\chi$.
5. *A non-virtual impostor.* For the non-regular exponents, $-\psi_{s_0} = \mathrm{St} - \mathbf 1$ and $-\psi_{s_4} = (\mathrm{St} - \mathbf 1)\,\mathrm{sgn}$ are virtual characters of norm $2$. Put
   $$\varphi_b := -\tfrac12\left(\psi_{s_0} + \psi_{s_4}\right) = \tfrac12\left(\mathrm{St} - \mathbf 1\right)\left(\mathbf 1 + \mathrm{sgn}\right).$$
   Then $\varphi_b$ is a primitive class function with $\langle \varphi_b, \varphi_b\rangle = 1$ and $\varphi_b(1) = 2$, and its Gram vector is $b = -(e_0 + e_4)$, that is, $b_0 = b_4 = -1$ and $b_l = 0$ otherwise. This vector is Frobenius-invariant, $\sum_l b_l^2 = 2 = d$, and $d\,\varphi_b(1) = 4 = (\sum_l b_l)(1 - 3)$. So $\varphi_b$ passes every test that Lemma 13.44 places on the Gram vector of a cuspidal character, and yet it is not $\pm\psi_{s_k}$ for any regular $k$. It is not a virtual character, since $\langle \varphi_b, \mathbf 1\rangle = -\tfrac12$. Accordingly it fails the esymm divisibility, because $\sum_{\lvert I\rvert = 2} b_{1 \cdot (1 + 3)} = b_4 = -1$ is odd (equivalently, $2\langle \varphi_b, \mathrm{sgn}\rangle = -1$), and it fails the period divisibility $2 \mid b_0$. It is the integrality supplied by Lemma 13.50, not the bookkeeping on Gram vectors, that pushes the support onto regular residues.
6. *Values off the label class.* By Theorem 13.46(A2), which Theorem 13.54(C) makes unconditional, a cuspidal $\tau$ with label orbit $\{k, 3k\}$ takes on an elliptic $x$ with eigenvalue $\zeta^j$ the value
   $$\tau(x) = -\left(\omega_8^{kj} + \omega_8^{3kj}\right) = -\omega_8^{kj}\left(1 + \omega_8^{2kj}\right),$$
   which vanishes exactly when $\omega_8^{2kj} = -1$, that is, when $kj \equiv 2 \pmod 4$. In the table of Example 13.42 there are $3 \times 12 = 36$ pairs $(\tau, x)$ with $x$ elliptic and $\operatorname{charpoly}(x)$ different from the label of $\tau$. The $12$ pairs in $\tau_{P_1} \times C(y_2)$ and $\tau_{P_2} \times C(y_1)$ have value $\pm i\sqrt 2 \neq 0$. The other $24$, namely $\tau_{P_1} \times C(y_3)$, $\tau_{P_2} \times C(y_3)$ and $\tau_{P_3} \times (C(y_1) \cup C(y_2))$, have value $0$. These zeros come from two roots of unity cancelling, and they are unrelated to the label. For $q = 5$, with $\zeta$ a generator of $\mathbb F_{25}^\times$ and $\theta_0(\zeta) = \omega_{24}$, the regular exponent $k = 3$ (orbit $\{3, 15\}$ modulo $24$) gives the value $-(\omega_{24}^{9} + \omega_{24}^{45}) = -\omega_{24}^{9}(1 + \omega_{24}^{12}) = 0$ on the label class itself, whose elements have eigenvalues $\zeta^3$ and $\zeta^{15}$; the general criterion for $d = 2$ and odd $q$ is $kj \equiv (q+1)/2 \pmod{q + 1}$, and here $3 \cdot 3 \equiv 3 \pmod 6$. This is why `HasCuspLabel` (Definition 13.8(2)) prescribes $\chi_\tau$ on every elliptic class by the orbit formula instead of imposing a support condition, and why `exists_label` needs the full identity $\chi = (-1)^{d-1}\psi_{s_k}$ rather than only $a_k \neq 0$.

**Example 13.49 ($(q, d) = (2, 4)$: the orbit-stabilizer bookkeeping of Lemma 13.52 on $2$-subsets of $\mathbb Z/4$).** [Expository; checked by `verify_regular_label_existence.py`] Here $N = 15$, and the residues $l$ with $l \cdot 2^2 \equiv l \pmod{15}$ are $l \in \{0, 5, 10\}$, all of the form $l = 5k = k(1 + 2^2)$. Take $s = 2$, $e = 2$. The six $2$-subsets $I \subseteq \mathbb Z/4$ and their exponents $\sum_{i \in I} 2^i$ are
$$\{0, 2\} \mapsto 5, \quad \{1, 3\} \mapsto 10, \quad \{0, 1\} \mapsto 3, \quad \{1, 2\} \mapsto 6, \quad \{2, 3\} \mapsto 12, \quad \{0, 3\} \mapsto 9.$$
Under translation by $\mathbb Z/4$ the first two form one orbit $O$ with stabilizer $\{0, 2\} = \mathrm{killed}(4, 2)$ of order $2$. The remaining four form one orbit with trivial stabilizer, and their exponents $3k, 6k, 12k, 9k \equiv 3k \cdot 2^i \pmod{15}$ lie in one Frobenius orbit, so by invariance they all carry the coefficient $a_{3k}$. The hypothesis $4 \mid \sum_{\lvert I\rvert = 2} a_{k\sum_{i \in I} 2^i}$ therefore reads $4 \mid a_{5k} + a_{10k} + 4 a_{3k}$. Since $10k \equiv 5k \cdot 2$ gives $a_{10k} = a_{5k}$, this is $4 \mid 2 a_{5k}$, that is, $2 \mid a_{5k}$, as Lemma 13.52 asserts for $s = 2$. Lemma 13.53 then excludes a nonzero coefficient at a residue of period $2$: $a_{5} \neq 0$ would force $a_{5}^2 \ge 4$, and the two residues $5$ and $10$ of its orbit alone would contribute $2 \cdot 4 = 8 > 4 = d$ to $\sum_l a_l^2$. The residue $0$ has period $1$, and the case $s = 4$ of the hypothesis is $4 \mid a_0$ directly.

---

#### Definitions

**Definition 13.10 (esymm class functions, periods, killed subgroups, and the predicates of the third consumer).** [Lean, read] Let $F$ be a finite field with $q = \lvert F\rvert$ elements, $d \ge 1$, $N := q^d - 1$, $G := \mathrm{GL}_d(F)$, and let $\theta_0 : \bar F \to \mathbb C$ be multiplicative and injective on $\bar F^\times$ (the hypothesis `hθ` of `exists_regular`: $\theta_0 x = \theta_0 y$ with $x, y \neq 0$ forces $x = y$). Write $s_k := $ `rootSum θ₀ k`, so $s_k(f) = \sum_\alpha \theta_0(\alpha)^k$ over the roots of $f$ in $\bar F$ with multiplicity, and $R_k := s_k \circ \operatorname{charpoly}$.

1. *Esymm class functions (`ExistsLabel.lean:38–41`).* For $x \in G$ let $E_k(x)$ be the multiset of the $\theta_0(\alpha)^k$, where $\alpha$ runs over the roots of $\operatorname{charpoly}(x)$ in $\bar F$ with multiplicity, so that $\lvert E_k(x)\rvert = d$. For $s \in \mathbb N$ put $e^{(k)}_s(x) := e_s(E_k(x))$, the $s$-th elementary symmetric function (`Multiset.esymm`, `Mathlib/RingTheory/MvPolynomial/Symmetric/Defs.lean:70`). Thus $e^{(k)}_0 = 1$, $e^{(k)}_1 = R_k$, $e^{(k)}_d = \theta_0(\det)^k$, and $e^{(k)}_s = 0$ for $s > d$.
2. *Regular residues and periods.* A residue $k$ is regular if $k q^i \not\equiv k \pmod N$ for $0 < i < d$; this is the predicate `Reg (Nat.card F) d k` (`OrthSubrepresentation.lean:150`). Green calls such $k$ *$d$-primitive* and their Frobenius orbits $\{k, kq, \dots, kq^{d-1}\}$ *$d$-simplexes* (`[Green1955]`, display (42), p. 439). The *period* of $l$ is the least $e \ge 1$ with $l q^e \equiv l \pmod N$; it divides $d$ (`hmod`, `ExistsRegularExponentOfSumSqEq.lean:39–46`).
3. *Killed subgroups (`DvdOfPeriodOfDvdSumPowersetCard.lean:10–88`).* For $s e = d$ put $\mathrm{killed}(d, s) := \{x \in \mathbb Z/d : s x = 0\}$. It equals $\{e j : 0 \le j < s\}$ (`killed_eq_image`), has $s$ elements (`card_killed`), and satisfies $\sum_{x \in \mathrm{killed}(d, s)} q^{x} = \sum_{j < s}(q^e)^j$ (`sum_killed`), where exponents use the representative $x \in \{0, \dots, d - 1\}$. Every subgroup $H \le \mathbb Z/d$ equals $\mathrm{killed}(d, \lvert H\rvert)$ (`mem_iff_mem_killed`).
4. *The predicates of the third consumer (`ResEmbCompat.lean:108–111`, `OrthSubrepresentation.lean:150, 184–190`).* `CuspChar` asserts the following. For every finite field $F$, every multiplicative $\theta$ with `Inj θ`, every $m > 0$, and every irreducible representation $\kappa$ of $\mathrm{GL}_m(F)$ on a finite-dimensional complex space with `FinCusp κ`, there is $k$ with `Reg (Nat.card F) m k` and $\operatorname{tr}\kappa(x) = \mathrm{cusp}\,\theta\,m\,k\,x$ for all $x$, where $\mathrm{cusp}\,\theta\,m\,k\,x := (-1)^{m-1}\psi_{s_k}(\operatorname{toLin}'x)$ (through `psiG`). These are literally the two conclusions of `exists_regular`.

---

#### Lemmas and the main theorem

**Lemma 13.50 (elementary symmetric functions of eigenvalue powers are virtual characters: `esymm_mem_virt`).** [Lean, read] *Let $G$ be a finite group, let $\varphi \in \mathrm{Virt}(\mathbb C, \mathbb C, G)$ be a virtual character, and let $x : G \to \mathrm{Multiset}\,\mathbb C$ satisfy, for all $g \in G$ and all $j \ge 1$,*
$$\varphi(g^j) = \sum_{z \in x(g)} z^j .$$
*Then $g \mapsto e_s(x(g))$ is a virtual character of $G$ for every $s \in \mathbb N$ (`GlobalTheory.EsymmVirt.esymm_mem_virt`, `EsymmMemVirtualCharactersOfPowerSumEigenvalues.lean:110–129`; wrapper `T.esymm_mem_virtualCharacters_of_powerSum_eigenvalues`, `EsymmMemVirtualCharactersOfPowerSumEigenvaluesStatement.lean:7`).*

*In the application (`CuspFormula.esymm_mem_virt`, `ExistsLabel.lean:38–47`), $G = \mathrm{GL}_d(F)$, $\varphi = R_k$, which is virtual by `(I6)` (`T.rootPowerSum_charpoly_mem_virtualCharacters_GL`, `:42`), and $x(g) = E_k(g)$. The hypothesis holds because the roots of $\operatorname{charpoly}(g^j)$ are the $j$-th powers of the roots of $\operatorname{charpoly}(g)$ (`T.roots_charpoly_pow_eq_map_pow`, `:43–44`, whose proof `RootsCharpolyPowEqMapPow.lean:10–79` was read in Section 13.4.5). Hence $R_k(g^j) = \sum_\alpha \theta_0(\alpha^j)^k = \sum_{z \in E_k(g)} z^j$, and every $e^{(k)}_s$ is a virtual character of $\mathrm{GL}_d(F)$.*

*Proof.* The argument is the classical one behind the $\lambda$-operations on $R(G)$ (Remark 1), carried out on multisets in four steps.

*Step 1: the generating function and the addition formula (`esymm_cons_succ`, `coeff_prod_one_add`, `esymm_add`, `:16–37`).* For a multiset $S$ of complex numbers, $e_{n+1}(a :: S) = e_{n+1}(S) + a\,e_n(S)$, by splitting the $(n+1)$-subsets of $a :: S$ according to whether they contain $a$ (`Multiset.powersetCard_cons`, `Mathlib/Data/Multiset/Powerset.lean:260`). Induction on $S$ then gives $\prod_{a \in S}(1 + aT) = \sum_n e_n(S)\,T^n$ in $\mathbb C[T]$. The product of the generating functions of $S$ and $S'$ is the generating function of $S + S'$, and comparing coefficients gives
$$e_n(S + S') = \sum_{i=0}^{n} e_i(S)\,e_{n-i}(S').$$

*Step 2: equal power sums give equal elementary symmetric functions (`esymm_eq_of_psum_eq`, `:39–56`).* Suppose $p_j(S) = p_j(S')$ for all $j \ge 1$; we show $e_n(S) = e_n(S')$ by strong induction on $n$. For $n = 0$ both sides are $1$. For $n \ge 1$ Newton's identity in multiset form (`multiset_newton_psum`, `MultisetPowerSumNewtonIdentity.lean:28`, read in Section 13.4.5) reads
$$p_n(S) = (-1)^{n+1} n\, e_n(S) - \sum_{0 < i < n} (-1)^i e_i(S)\, p_{n-i}(S).$$
Write it for $S$ and for $S'$. The power sums agree by hypothesis and $e_i(S) = e_i(S')$ for $0 < i < n$ by induction (`h3`), so subtracting the two identities (`linear_combination h2 - h1 + h n hn + h3`) gives $(-1)^{n+1} n\,(e_n(S) - e_n(S')) = 0$. The factor $(-1)^{n+1} n$ is nonzero in $\mathbb C$ (`h4`) and cancels. This declaration is distinct from the `esymm_eq_of_psum_eq` for $d$-tuples read with Lemma 13.39 (`CuspidalLabelPolynomialUniqueAllPrimes.lean:17`), which goes through Mathlib's multivariate Newton identity. Here the division by $n$ happens pointwise in $\mathbb C$, never in $R(G)$.

*Step 3: a virtual character is a difference of eigenvalue multisets (`exists_multisets`, `:74–108`).* For every $\varphi \in \mathrm{Virt}(\mathbb C, \mathbb C, G)$ there are $A, B : G \to \mathrm{Multiset}\,\mathbb C$ such that $g \mapsto e_s(A(g))$ and $g \mapsto e_s(B(g))$ are virtual characters for all $s$, and $\varphi(g^j) + p_j(B(g)) = p_j(A(g))$ for all $g$ and all $j \ge 1$. First, the constant empty multiset is admissible (`h0`, `:78–87`): $e_0(\varnothing) = 1$ is the trivial character, which is virtual by the last clause of `virt_mul_comap_conj_ind_linear` (linear characters are virtual) applied to the trivial homomorphism (`one_mem_virt`, `:60–61`), and $e_{s}(\varnothing) = 0$ for $s \ge 1$. Then induct over the additive closure that defines $\mathrm{Virt}$ (`AddSubgroup.closure_induction`, `:88`).
- *A genuine character $\varphi$ (`:89–95`).* Realize it by a matrix representation $\rho : G \to \mathrm{GL}_n(\mathbb C)$ (`matrixChar_iff_isChar`, read in Section 13.4.13). Take $A(g) :=$ the roots of $\operatorname{charpoly}(\rho(g))$ and $B(g) := \varnothing$. Then $e_s(A(\cdot))$ is the character of the $s$-th exterior power, represented by the compound matrix (`isChar_esymm_roots_charpoly`, `IsCharacterEsymmRootsCharpoly.lean:70`, read in Section 13.4.5), hence virtual (`isChar_mem_virt_complex`, which is `AddSubgroup.subset_closure`). Finally $\varphi(g^j) = \operatorname{tr}\rho(g)^j = p_j(A(g))$ by `Matrix.trace_eq_sum_roots_charpoly` and the power rule for roots (`CharpolyPow.roots_charpoly_pow`).
- *Zero (`:96`).* Take $A = B = \varnothing$.
- *Sums (`:97–103`).* For $\varphi + \varphi'$ take $A + A'$ and $B + B'$. By the addition formula of Step 1, $e_s(A(g) + A'(g)) = \sum_{i \le s} e_i(A(g))\,e_{s-i}(A'(g))$ is a sum of products of virtual characters, hence virtual, because $\mathrm{Virt}$ is closed under products (first clause of `virt_mul_comap_conj_ind_linear`, read in Section 13.4.5; `esymm_add_mem_virt`, `:63–72`). Power sums are additive.
- *Negatives (`:104–108`).* For $-\varphi$ exchange $A$ and $B$.

*Step 4: solving for $e_s(x(g))$ (`esymm_mem_virt`, `:110–129`).* Fix $A, B$ for $\varphi$ as in Step 3. For every $g$, the multisets $x(g) + B(g)$ and $A(g)$ have the same power sums, since $p_j(x(g)) + p_j(B(g)) = \varphi(g^j) + p_j(B(g)) = p_j(A(g))$. By Step 2, $e_n(x(g) + B(g)) = e_n(A(g))$ for all $n$ (`he`, `:115–117`). Expand the left side by Step 1 and isolate the term $e_s(x(g))\,e_0(B(g)) = e_s(x(g))$:
$$e_s(x(g)) = e_s(A(g)) - \sum_{i=0}^{s-1} e_i(x(g))\, e_{s-i}(B(g)) \qquad (\text{`:120–126`}).$$
By strong induction on $s$ (`:118`), each $e_i(x(\cdot))$ with $i < s$ is already virtual, and $e_{s-i}(B(\cdot))$ and $e_s(A(\cdot))$ are virtual by Step 3. Closure of $\mathrm{Virt}$ under products, sums and differences (`sub_mem`, `sum_mem`, `:127–129`) finishes the induction. $\square$

**Lemma 13.51 (the esymm identity on primary classes: `natDegree_mul_esymm_roots_pow`).** [Lean, read] *Let $F$ be finite, $\theta_0$ as above, $f \in F[X]$ monic irreducible, $m \in \mathbb N$, and $n := \deg(f^m)$. For all $k, s \in \mathbb N$,*
$$n \cdot e_s\left(\{\theta_0(\alpha)^k : \alpha \text{ a root of } f^m \text{ with multiplicity}\}\right) = \sum_{I \subseteq \{0, \dots, n-1\},\ \lvert I\rvert = s} s_{k\sum_{i \in I} q^i}\left(f^m\right)$$
*(`NatDegreeMulEsymmRootsPow.lean:36–59`; wrapper `T.natDegree_mul_esymm_roots_pow'`, `NatDegreeMulEsymmRootsPowStatement.lean:7`). In particular, if $x \in \mathrm{GL}_d(F)$ has $\operatorname{charpoly}(x) = f^m$, then $d\,e^{(k)}_s(x) = \sum_{\lvert I\rvert = s} R_{k\sum_{i \in I} q^i}(x)$.*

*Proof.* Let $\alpha \in \bar F$ be any root of $f^m$. As $f$ is monic irreducible with $f(\alpha) = 0$, $f = \operatorname{minpoly}_F(\alpha)$, the roots of $f$ are $\alpha, \alpha^q, \dots, \alpha^{q^{\deg f - 1}}$ without repetition (`roots_minpoly_eq_map_range`, `FrobeniusTorusMinpolyDegreeRootPowerSum.lean:33`, read in Section 13.4.6), and $\alpha^{q^{\deg f}} = \alpha$ (`minpoly_natDegree_dvd_iff_pow`, `:14`). The roots of $f^m$ are those of $f$ taken $m$ times (`Polynomial.roots_pow`, `Mathlib/Algebra/Polynomial/Roots.lean:282`). Since $i \mapsto \alpha^{q^i}$ has period $\deg f$, the multiset $m \cdot \{\alpha^{q^i} : i < \deg f\}$ equals $\{\alpha^{q^i} : i < m \deg f = n\}$ (`map_range_mul_of_periodic`, `roots_pow_eq_map_range`, `:10–34`). Hence
$$e_s\left(\{\theta_0(\alpha^{q^i})^k\}_{i < n}\right) = \sum_{\lvert I\rvert = s} \prod_{i \in I} \theta_0(\alpha)^{k q^i} = \sum_{\lvert I\rvert = s} \theta_0(\alpha)^{k\sum_{i \in I} q^i}$$
(`Finset.esymm_map_val`, `Mathlib/RingTheory/MvPolynomial/Symmetric/Defs.lean:73`, and `Finset.prod_pow_eq_pow_sum`; `key`, `:41–52`). The left side does not depend on the root $\alpha$ chosen. Summing the identity over the $n$ roots $\alpha$ of $f^m$ with multiplicity gives $n \cdot e_s(\dots)$ on the left and $\sum_{\lvert I\rvert = s}\sum_\alpha \theta_0(\alpha)^{k\sum_{i \in I} q^i} = \sum_{\lvert I\rvert = s} s_{k\sum_{i \in I} q^i}(f^m)$ on the right (`h2`, `Multiset.sum_map_sum`, `:53–59`). $\square$

**Lemma 13.52 (from the esymm divisibility to period divisibility: `dvd_of_period_of_dvd_sum_powersetCard`).** [Lean, read] *Let $q \ge 2$, $d \ge 1$, $N := q^d - 1$, and let $a : \mathbb N \to \mathbb Z$ be Frobenius-invariant: $k q^i \equiv l \pmod N$ implies $a_k = a_l$. Assume*
$$d \ \Big|\ \sum_{I \subseteq \{0, \dots, d-1\},\ \lvert I\rvert = s} a_{k\sum_{i \in I} q^i} \qquad \text{for all } k, s \in \mathbb N.$$
*Then $s \mid a_l$ for all $s, e, l$ with $s e = d$ and $l q^e \equiv l \pmod N$ (`DvdOfPeriodOfDvdSumPowersetCard.lean:184–280`; wrapper `T.dvd_of_period_of_dvd_sum_powersetCard'`, `DvdOfPeriodOfDvdSumPowersetCardStatement.lean:5`). Its only input outside Mathlib is the orbit-sum lemma `card_dvd_sum_of_invariant_of_card_stabilizer_dvd` (`CardDvdSumOfInvariantOfCardStabilizerDvd.lean:5–34`): if a finite additive group $\Gamma$ acts on a finite set $X$ and $h : X \to \mathbb Z$ is $\Gamma$-invariant with $\lvert\mathrm{Stab}_\Gamma(x)\rvert \mid h(x)$ for all $x$, then $\lvert\Gamma\rvert \mid \sum_{x \in X} h(x)$.*

*Proof.* *The orbit-sum lemma.* Group the sum by orbits (`Finset.sum_fiberwise` over `AddAction.orbitRel`, `:10–12`). On the orbit of $x$ the function is constant equal to $h(x)$ (`hconst`), so the orbit contributes $\lvert\Gamma x\rvert\,h(x)$ (`hcard`). Orbit-stabilizer, $\lvert\Gamma\rvert = \lvert\Gamma x\rvert \cdot \lvert\mathrm{Stab}(x)\rvert$ (`hG`, `:30–32`, through `AddAction.orbitEquivQuotientStabilizer`, `Mathlib/GroupTheory/GroupAction/Quotient.lean:174`, and `AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup`, `Mathlib/GroupTheory/Coset/Card.lean:52–53`), together with $\lvert\mathrm{Stab}(x)\rvert \mid h(x)$ gives $\lvert\Gamma\rvert \mid \lvert\Gamma x\rvert\,h(x)$ (`:33–34`).

*Set-up.* The theorem is proved by strong induction on $s$, with $e$ and $l$ generalized (`Nat.strong_induction_on`, `:191`). Fix $s e = d$ and $l$ with $l q^e \equiv l \pmod N$. Write $q^e = m + 1$ with $m \ge 1$. Then $N = (\sum_{j < s}(m + 1)^j)\,m$ by `geom_sum_mul_add` (`Mathlib/Algebra/Ring/GeomSum.lean:109`), and $N \mid l(q^e - 1) = l m$ gives $\sum_{j < s}(m + 1)^j \mid l$, that is,
$$l = k \sum_{j=0}^{s-1}(q^e)^j = k \sum_{x \in \mathrm{killed}(d, s)} q^{x} \qquad \text{for some } k \in \mathbb N$$
(`exists_eq_mul_geom`, `:163–178`; `sum_killed`, `:64–68`). Let $\Gamma := \mathbb Z/d$ act by translation on the set $X$ of subsets of $\mathbb Z/d$, and put $h(I) := a_{k\sum_{x \in I} q^x}$ if $\lvert I\rvert = s$ and $h(I) := 0$ otherwise (`:196–197`).

*Invariance of $h$ (`hmod`, `hhinv`, `:198–206`).* Since $q^d \equiv 1 \pmod N$, we have $q^{(x + g) \bmod d} \equiv q^{x + g} \pmod N$ (`pow_mod_modEq`, `:90–95`), so $(\sum_{x \in I} q^x)\,q^g \equiv \sum_{y \in g + I} q^y \pmod N$ (`sum_vadd_modEq`, `:97–103`). Frobenius invariance of $a$ gives $h(g + I) = h(I)$.

*The total sum (`htot`, `:207–210`).* Under the bijection between $s$-subsets of $\{0, \dots, d-1\}$ and $s$-subsets of $\mathbb Z/d$ (`sum_finset_zmod`, `:137–161`), the hypothesis at $(k, s)$ says $d \mid \sum_{I \in X} h(I)$.

*The orbit of the killed subgroup (`hon`, `:251–261`).* Let $O$ be the orbit of $\mathrm{killed}(d, s)$. Every $I \in O$ has $\lvert I\rvert = s$ and, by invariance, $h(I) = h(\mathrm{killed}(d, s)) = a_l$. Hence $\sum_{I \in O} h(I) = \lvert O\rvert\,a_l$.

*The other orbits (`hoff`, `:212–250`).* Apply the orbit-sum lemma to $h' := h \cdot \mathbf 1_{X \setminus O}$, which is invariant because $O$ is. Let $I \notin O$ with $\lvert I\rvert = s$, let $H := \mathrm{Stab}_\Gamma(I)$, and write $d = \lvert H\rvert\,e'$ (`card_stabilizer_dvd`, `:114–117`). For $x \in I$ we have $x + \mathrm{killed}(d, \lvert H\rvert) = x + H \subseteq I$ (`vadd_killed_subset`, `:105–112`), so $\lvert H\rvert \le s$. If $\lvert H\rvert = s$, then $I = x + \mathrm{killed}(d, s) \in O$, which is excluded (`:245–250`). So $\lvert H\rvert < s$. The element $e' \in \mathbb Z/d$ lies in $H = \mathrm{killed}(d, \lvert H\rvert)$, hence $e' + I = I$ and $(k\sum_{x \in I} q^x)\,q^{e'} \equiv k\sum_{x \in I} q^x \pmod N$ (`:239–244`). The induction hypothesis at $s' = \lvert H\rvert < s$, with $e'$ and $l' = k\sum_{x \in I} q^x$, gives $\lvert H\rvert \mid a_{l'} = h(I)$ (`:238`). Thus $\lvert\mathrm{Stab}(I)\rvert \mid h'(I)$ for every $I$, trivially when $h'(I) = 0$, and the orbit-sum lemma gives $d \mid \sum_I h'(I)$.

*Conclusion (`:262–280`).* Subtracting, $d \mid \lvert O\rvert\,a_l$ (`h1`). By orbit-stabilizer $d = \lvert O\rvert \cdot \lvert\mathrm{Stab}(\mathrm{killed}(d, s))\rvert$ (`hG`, `:268–270`), and $\lvert O\rvert \neq 0$ (`hO0`), so $\lvert\mathrm{Stab}(\mathrm{killed}(d, s))\rvert \mid a_l$. Finally $\mathrm{Stab}(\mathrm{killed}(d, s))$ has exactly $s$ elements (`le_card_stabilizer_killed`, `:119–135`): it contains the subgroup $\mathrm{killed}(d, s)$, and by `vadd_killed_subset` at $x = 0$ it is contained in it. Hence $s \mid a_l$. $\square$

**Lemma 13.53 (length $d$ forces a regular support: `exists_regular_exponent_of_sum_sq_eq`).** [Lean, read] *Let $q \ge 2$, $d \ge 1$, $N := q^d - 1$, and let $a : \mathbb N \to \mathbb Z$ be Frobenius-invariant with $\sum_{k=0}^{N-1} a_k^2 = d$ and with $s \mid a_l$ whenever $s e = d$ and $l q^e \equiv l \pmod N$. Then there is $k$ with $a_k \neq 0$ and $k$ regular (`ExistsRegularExponentOfSumSqEq.lean:5–84`; wrapper `T.exists_regular_exponent_of_sum_sq_eq'`, `ExistsRegularExponentOfSumSqEqStatement.lean:5`). The proof shows more: every $k$ with $a_k \neq 0$ is regular.*

*Proof.* Since $\sum_k a_k^2 = d > 0$, some $a_k \neq 0$ (`:18–22`); the proof keeps this $k$ and shows that it is regular (`:23`). Suppose $k q^i \equiv k$ for some $0 < i < d$, and let $e$ be the least such exponent, so that $0 < e < d$ (`Nat.find`, `:24–30`). Then $k q^{e m} \equiv k$ for all $m$ (`hmul`, `:31–38`). Writing $d = e\lfloor d/e\rfloor + (d \bmod e)$ and using $k q^d \equiv k$, one gets $k q^{d \bmod e} \equiv k$, and minimality of $e$ forces $d \bmod e = 0$ (`hmod`, `:39–46`). Put $s := d/e$, so $s \ge 2$ (`:47–52`). By hypothesis $s \mid a_k$, hence $a_k^2 \ge s^2$ (`hsq`, `:53–55`). On the other hand the residues $k q^i \bmod N$ for $0 \le i < e$ are pairwise distinct: if $k q^i \equiv k q^j$ with $i < j < e$, multiplying by $q^{e-j}$ gives $k q^{i + e - j} \equiv k$ with $0 < i + e - j < e$, against minimality (`key`, `hinj`, `:56–68`). Each of them carries the coefficient $a_k$ by invariance, so
$$e\,a_k^2 = \sum_{i < e} a_{k q^i \bmod N}^2 \le \sum_{l < N} a_l^2 = d = e\,s$$
(`hle2`, `heq`, `:69–80`), hence $a_k^2 \le s$. With $a_k^2 \ge s^2$ and $s \ge 2$ this is impossible (`nlinarith`, `:81–84`). $\square$

**Theorem 13.54 (existence of a regular label: `GlobalTheory.CuspFormula.exists_regular`, its exact supply to the consumers, and the consequences for §§13.4.12–13.4.13).** [Lean, read] *Let $F$ be a finite field with $q = \lvert F\rvert \ge 2$ elements, $d \ge 1$, $N := q^d - 1$, $G := \mathrm{GL}_d(F)$, and let $\theta_0 : \bar F \to \mathbb C$ be multiplicative and injective on $\bar F^\times$ (`(I1)`, Section 13.4.9, supplies one). The theorem inherits, at the reading levels recorded where they are read: `(I2)` (Section 13.4.10); `(I3)` and `(I4)` (used only in part (C)(1)), `(I5)` and the Frobenius covariance `ipGL_rootSum_eq_of_modEq` (Section 13.4.6); `(I6)` (Section 13.4.5); `(I8)` together with Lemmas 13.28 and 13.30 (Section 13.4.10); Lemma 13.44 (Section 13.4.13); vanishing of primitive class functions off primary classes (`classFn_eq_zero_of_charpoly_not_irreducible_pow`, whose proof `EqZeroOfNotPrimary.lean` is read in Section 13.4.6); the realization (Q3) (Proposition 13.6); and the Schur relations for irreducible characters, `pair_self_of_isIrrChar_algClosed` and `pair_eq_zero_of_isIrrChar_ne` (Section 13.4.10; the second rests on Mathlib's `Representation.char_orthonormal`).*

- **(A) Statement (`ExistsLabel.lean:49–54`).** *Let $\chi : G \to \mathbb C$ be an irreducible character (`IsIrrChar ℂ ℂ χ`) with `IsPrimitive (extZero χ)`. Then there is a regular $k \in \mathbb N$ such that for all $x \in G$*
  $$\chi(x) = (-1)^{d-1}\,\psi_{s_k}\left(\operatorname{toLin}'(x)\right).$$
- **(B) Exact supply to the three call sites.** *`exists_regular` is called exactly three times in the archive:*
  1. *`LabelMapNonempty.exists_label` (`LabelMapNonempty.lean:18–81`), the exhaustion leg of Theorem 13.40(B), item 3. The call at `:22–23` takes $\theta_0 = $ `C.ι` with `C.ι_inj`, $\chi = $ `τ.character`, irreducibility from `isIrrChar_of_norm_one _ h.1` and primitivity from `isPrimitive_of_isCuspChar _ h` (Lemma 13.43(4)), where `h := isCuspChar_character τ hs hc`. **Both conclusions are used.** The regularity `hreg` gives $\deg\operatorname{minpoly}_K(C.\mathrm{gen}(d)^k) = d$ at `:35–41`, through Lemma 13.44(1), and the identity `hchar` gives the elliptic clause of `HasCuspLabel C τ (minpoly K (C.gen d ^ k))` at `:51–81`.*
  2. *`finrank_of_simple_cuspidal` (`CuspidalParametrization.lean:50–71`), the degree in Theorem 13.40(B), item 1. The call at `:55–56` has the same arguments for an arbitrary lift $\theta$ and **discards the regularity** (`obtain ⟨k, -, hk⟩`). Only the value of the identity at $x = 1$ is used (`:57`), together with `(I2)` and the additivity of $s_k$ (`:61–62`) and the sign identity $(-1)^{d-1}\prod_{i=1}^{d-1}(1 - q^i) = \prod_{i=1}^{d-1}(q^i - 1)$ (`:63–67`), to obtain $\dim\tau = \prod_{i=1}^{d-1}(q^i - 1)$. Any $k$, regular or not, would serve here.*
  3. *`UpperTheory.Gal.InertialTypesAlt.cuspChar : CuspChar` (`PCuspChar.lean:55–83`; Definition 13.10(4)). Irreducibility comes from `T.isCharacterOverSubfield_of_representation` (`hc.2 hirr`, `:59, 79`; Section 13.4.11). Primitivity is built from `FinCusp κ` (`hprim`, `:60–78`): for each $0 < a < m$, Lemma 13.43(1) supplies $H = \mathrm{unipBlock}(m, a)$; `rad_le` (`:40–53`) shows that the unipotent radical of the two-block parabolic `stdBlocks ![a, m - a]` lies in $H$; an $H$-fixed vector is therefore fixed by that radical and vanishes by `FinCusp κ` (`hfix`, `:72–73`); `sum_char_eq_zero` gives $\sum_{u \in H}\operatorname{tr}\kappa(u) = 0$ (`:74–78`); and the statement wrapper of Lemma 13.43(4), `T.isPrimitive_extendZero_of_sum_unipotentRadical`, converts these vanishing sums into `IsPrimitive (extZero χ)` (`:62`). **Both conclusions are used verbatim**, as `Reg (Nat.card F) m k` and as the trace formula `cusp θ m k x` (`:79–83`). The predicate `CuspChar` is consumed in turn by `lblOf_holds` (`TypeOfLblHolds.lean:111–112`), which we do not read.*
- **(C) Consequences for Sections 13.4.12–13.4.13.** *(1) With $k$ as in (A), the Gram vector of $\chi$ is $a_l = (-1)^{d-1}$ for $l$ in the Frobenius orbit $\{k q^i \bmod N : i < d\}$, which has $d$ elements, and $a_l = 0$ otherwise. One may take $k < N$. (2) Theorem 13.46(A2), the signed single-orbit root sum and the central twist, holds without its hypothesis, relative to the inputs listed above. (3) Interface **(U1)** of Tables 13.4.12 and 13.4.13 is discharged to conditional `R3 [Lean, read]`. The interfaces **(U3)** and **(U4)** of Table 13.4.12 are not affected by §13.4.14 (**`(U4)`** is read at `R3` in [§13.4.15](#13415-central-idempotent-orthogonality-zidemorthogonal_holds-and-the-representation-level-bridge-to-pmgreencuspidal)).*

*Proof of (A).* We follow `ExistsLabel.lean:55–128`.

*Step 0: bookkeeping (`:55–62`).* $\chi$ is a genuine character (`isCharacter_of_isIrreducibleCharacter_complex`, which drops irreducibility; `EqOfIsPrimitiveOfEqOnEllipticFiniteGL.lean:22–24`), hence a virtual character (`hv`). From Lemma 13.30 (`T.generalLinearFunctionExtendZeroEnd_properties`, `:58`) we use part (1), $\operatorname{extZero}\chi(\operatorname{toLin}'x) = \chi(x)$ (`hval`); part (3), $\mathrm{ipGL}(\varphi, \varphi') = \sum_{x \in G}\varphi(\operatorname{toLin}'x)\,\overline{\varphi'(\operatorname{toLin}'x)}$ (`hip`); and part (4), which makes `extZero χ` a class function (`hc`, `:59`) because $\chi$ is one (`T.isCharacterOverSubfield_restrict_classFunction_one`, Section 13.4.10). Moreover $\dim_F F^d = d$ (`hr`), $\lvert G\rvert \neq 0$ in $\mathbb C$ (`hg`, `generalLinearGroupCardComplex_finiteField_ne_zero`, `EqOfIsPrimitiveOfEqOnEllipticFiniteGL.lean:27–29`), and $q \ge 2$ (`hq`).

*Step 1: the Gram vector and its length (`:63–65`).* Lemma 13.44(2) (`T.exists_int_coeff_primitive_GL_character`) gives $a : \mathbb N \to \mathbb Z$ with $\mathrm{ipGL}(\operatorname{extZero}\chi, R_k) = a_k\,\lvert G\rvert$ for all $k$ (`ha`). Lemma 13.44(3) (`sum_coef_mul_eq_pair`) with $\chi' = \chi$ and $b = a$ gives $\sum_{k < N} a_k^2 = d \cdot \mathrm{pair}(\chi, \chi)$, and Schur's lemma over $\mathbb C$ gives $\mathrm{pair}(\chi, \chi) = 1$ (`T.finiteGroupFunctionPairing_self_irreducible_algClosed`). Hence $\sum_{k < N} a_k^2 = d$ (`haa`).

*Step 2: Frobenius invariance (`hinv`, `:66–70`).* If $k q^i \equiv l \pmod N$, the Frobenius covariance (`T.innerProduct_rootPowerSum_eq_of_frobenius_modEq`, lemma `CuspGL.ipGL_rootSum_eq_of_modEq`, Section 13.4.6), applied to the primitive class function `extZero χ` on $F^d$ with $\dim F^d = d > 0$, gives $a_k\,\lvert G\rvert = a_l\,\lvert G\rvert$, hence $a_k = a_l$.

*Step 3: the esymm divisibility (`hdvd`, `:71–99`).* Fix $k$ and $s$. By Lemma 13.50 in the form stated after it, $e^{(k)}_s$ is a virtual character, so the integrality of pairings of virtual characters (`T.virtualCharacter_inner_eq_int_mul_card`, Lemma 13.44(2)) gives $m \in \mathbb Z$ with $\sum_{x \in G}\chi(x)\,\overline{e^{(k)}_s(x)} = m\,\lvert G\rvert$ (`hm`, `:73`). We claim
$$\Big(\sum_{\lvert I\rvert = s} a_{k\sum_{i \in I} q^i}\Big)\,\lvert G\rvert = d \cdot m\,\lvert G\rvert \qquad (\text{`key`, `:76–97`}).$$
Expand each $a_{k\sum_{i \in I} q^i}\,\lvert G\rvert$ by `ha` and part (3) of Lemma 13.30, interchange the two sums (`Finset.sum_comm`), and compare the summands at each $x \in G$. On the left the summand is $\chi(x)\,\overline{\sum_{\lvert I\rvert = s} R_{k\sum_{i \in I} q^i}(x)}$. If $\operatorname{charpoly}(x) = f^{m'}$ is primary, with $f$ monic irreducible and $m' > 0$ (`hx`, `:86–94`), then Lemma 13.51 with $\deg f^{m'} = d$ turns the inner sum into $d\,e^{(k)}_s(x)$. Otherwise `classFn_eq_zero_of_charpoly_not_irreducible_pow`, applied to the primitive class function `extZero χ` (`:95–97`), gives $\chi(x) = \operatorname{extZero}\chi(\operatorname{toLin}'x) = 0$, and both summands vanish. Summing over $x$, the left side equals $d\sum_x \chi(x)\,\overline{e^{(k)}_s(x)} = d\,m\,\lvert G\rvert$. Cancelling $\lvert G\rvert$ proves $d \mid \sum_{\lvert I\rvert = s} a_{k\sum_{i \in I} q^i}$ (`:98–99`).

*Step 4: a nonzero regular coefficient (`:100–102`).* Lemma 13.52, with Steps 2 and 3 as hypotheses, gives $s \mid a_l$ whenever $s e = d$ and $l q^e \equiv l \pmod N$. Lemma 13.53, with Steps 1 and 2 and this divisibility, produces $k$ with $a_k \neq 0$ and $k$ regular (`hk0`, `hk`). This $k$ is the label.

*Step 5: $(-1)^{d-1}\psi_{s_k}$ is an irreducible character (`:103–110`).* By (Q3) (`T.isCharacter_cuspidal_rootSum_regular`), $\chi' := (-1)^{d-1}\psi_{s_k} \circ \operatorname{toLin}'$ is a genuine character (`h'`) and $\mathrm{ipGL}(\psi_{s_k}, \psi_{s_k}) = \lvert G\rvert$ (`hn`). Since the two signs cancel (`hsq`), $\sum_x \chi'(x)\,\overline{\chi'(x)} = \lvert G\rvert$, and `(I8)` in the form of Lemma 13.29(3) (`T.irreducible_of_virtualCharacter_norm_one`, second clause, for the genuine character $\chi'$) gives `IsIrrChar ℂ ℂ χ'` (`hi'`).

*Step 6: $\chi = \chi'$ by orthogonality (`:111–128`).* Suppose $\chi \neq \chi'$. Distinct irreducible characters are orthogonal: $\mathrm{pair}(\chi, \chi') = \lvert G\rvert^{-1}\sum_x \chi(x)\,\chi'(x^{-1}) = 0$ (`T.finiteGroupFunctionPairing_eq_zero_of_distinct_irreducible`, the wrapper of `pair_eq_zero_of_isIrrChar_ne`, Section 13.4.10). As $\lvert G\rvert^{-1} \neq 0$, the sum vanishes (`:115–117`). On the other hand `(I5)` (`T.invertibleEndomorphismInnerProduct_primitive_mobiusInverse`), applied to the additive function $s_k$ (`T.rootPowerSumCharacter_additive_and_X_sub_one_pow`, first clause) and the primitive `extZero χ`, gives $\mathrm{ipGL}(\operatorname{extZero}\chi, \psi_{s_k}) = \mathrm{ipGL}(\operatorname{extZero}\chi, R_k) = a_k\,\lvert G\rvert$ (`h1`, `:113–114`). By Lemma 13.28 (`T.star_virtualCharacter_eq_apply_inv`), $\chi'(x^{-1}) = \overline{\chi'(x)}$ for the virtual character $\chi'$, so
$$\sum_{x \in G}\chi(x)\,\chi'(x^{-1}) = (-1)^{d-1}\sum_{x \in G}\operatorname{extZero}\chi(\operatorname{toLin}'x)\,\overline{\psi_{s_k}(\operatorname{toLin}'x)} = (-1)^{d-1}\,a_k\,\lvert G\rvert \qquad (\text{`h2`, `:118–126`}).$$
This is nonzero because $a_k \neq 0$ and $\lvert G\rvert \neq 0$ (`:128`), a contradiction. Hence $\chi = \chi'$. $\square$

*Proof of (B).* The three call sites were read at the lines given in the statement: `LabelMapNonempty.lean:18–81`, `CuspidalParametrization.lean:50–71` and `PCuspChar.lean:40–83`. A search of the archive's `src/` tree for `CuspFormula.exists_regular` returns exactly these three calls and the definition. The other declarations named `exists_regular` in the archive belong to unrelated namespaces. `CuspFormula.exists_label` (`ExistsLabel.lean:187–202`), in the same file, does not call `exists_regular`: it turns a regular $k$ into a root $x$ with $\theta_0(x) = \mathrm{rootC}^k$ and $\deg\operatorname{minpoly}(x) = d$, and it is not used in this subsection. $\square$

*Proof of (C).* (1) By `(I4)`, $\mathrm{ipGL}(\psi_{s_k}, R_l) = \lvert G\rvert \cdot \#\{i < d : k q^i \equiv l \pmod N\}$, and part (3) of Lemma 13.30 identifies $\mathrm{ipGL}$ with the pairing on $G$. For regular $k$ the residues $k q^i$ with $i < d$ are pairwise distinct: if $k q^i \equiv k q^j$ with $i < j < d$, multiplying by $q^{d-j}$ gives $k q^{i + d - j} \equiv k$ with $0 < i + d - j < d$. So the count is $1$ on the orbit and $0$ elsewhere. Reducing $k$ modulo $N$ changes neither the regularity condition nor $\psi_{s_k}$ on $G$. Both $\psi_{s_k}$ and $\psi_{s_{k \bmod N}}$ are primitive by `(I3)`, since $s_k$ is additive, so both vanish off primary classes. On a primary class the eigenvalues lie in $\mathbb F_{q^{\deg f}}^\times$ with $\deg f \mid d$, so they have order dividing $N$. (2) Theorem 13.46(A2) obtained $\chi = (-1)^{d-1}\psi_{s_{k_0}}$ from `exists_regular` (`LabelMapNonempty.lean:22–23`), and its remaining steps used only `(I3b)` and Lemma 13.38. (3) follows from (A), (B) and the reading levels of the inherited inputs. $\square$

---

#### Remarks

1. *Classical provenance: Adams operations and Serre's Exercises 9.2–9.4.* Lemma 13.50 is the finite-group case of a classical fact. Serre `[SerreLinearReps]`, Chapter 9, Exercise 9.3 (p. 69), sets $\psi^k(f)(s) := f(s^k)$ for a class function $f$, introduces the generating series $\sigma_T(\chi)$ and $\lambda_T(\chi)$ of the symmetric and exterior powers of a representation $\rho$ with character $\chi$, asks for $\sigma_T(\chi)(s) = 1/\det(1 - \rho(s)T)$ and $\lambda_T(\chi)(s) = \det(1 + \rho(s)T)$, and deduces Newton-type formulas that express $n\,\lambda^n(\chi)$ through $\psi^1(\chi), \dots, \psi^n(\chi)$ and lower $\lambda$'s. Part (b) concludes that $R(G)$ is stable under every $\psi^k$. Exercise 9.2 is the classical form of `(I8)`: an element of $R(G)$ is an irreducible character if and only if it has norm one and its degree is not negative. Exercise 9.4(a) adds that $\psi^n(\chi)$ is irreducible when $n$ is prime to $\lvert G\rvert$. Serre's formulas recover the $\psi^k$ from the $\lambda$'s with integer coefficients. The opposite recursion, which Lemma 13.50 needs, divides by $n$. The archive avoids this division inside $R(G)$: Step 2 divides pointwise in $\mathbb C$, and Step 4 then has integer coefficients once $\varphi$ is written as $\chi_A - \chi_B$ in Step 3. In the language of $\lambda$-rings (the $\lambda$-ring $R(G)$ is the subject of `[AtiyahTall1969]`, which we cite as a bibliographic pointer only and have not read), Lemma 13.50 says that the $\lambda$-operations of the $\lambda$-ring $R(G)$ are computed by elementary symmetric functions of any multiset-valued function whose power sums reproduce the Adams images of a virtual character. In the application $R_k(g) = R_1(g^k)$, so $R_k = \psi^k(R_1)$, and Serre's Exercise 9.3(b) would derive `(I6)` for every $k$ from the case $k = 1$. The archive instead proves `(I6)` uniformly in $k$ (Proposition 13.11).
2. *Green's route to (Q1): completeness by counting.* In `[Green1955]` the cuspidal characters occur among the primary irreducible characters of Theorem 12 (p. 439). That every irreducible character, in particular every cuspidal one, is in Green's list is part of Theorem 13 (stated on p. 439). It is proved by counting on p. 440: Lemmas 1.1 and 7.7 give exactly as many of the constructed characters as conjugacy classes, so it suffices to show that they are irreducible and distinct, and then there can be no others. Theorem 14 (pp. 443–444) collects the classification. In Green's account, (Q1) is therefore a consequence of the completeness of the whole character table. `exists_regular` proves (Q1) without counting classes or knowing the rest of the character table. It uses the Gram vector of the one character $\chi$, the integrality of its pairings with the esymm virtual characters, and the realization (Q3) for the single exponent it finds.
3. *Why Lemma 13.52 needs its orbit-stabilizer detour.* For $d$ prime the lemma is almost trivial. The only subgroups of $\mathbb Z/d$ are $0$ and $\mathbb Z/d$, every $s$-subset with $0 < s < d$ has trivial stabilizer and an orbit of size $d$, and the only nontrivial case $s = d$, $e = 1$ is the hypothesis at $s = d$ itself, $d \mid a_{k(1 + q + \dots + q^{d-1})}$. For composite $d$ (Example 13.49) subsets with intermediate stabilizers occur, and their coefficients are controlled only through the induction hypothesis at the smaller $s' = \lvert\mathrm{Stab}(I)\rvert$. This is why the formal proof is a strong induction on $s$ with $e$ and $l$ generalized (`:191`).
4. *How Sections 13.4.13 and 13.4.14 divide the work.* Both sections start from the Gram vector of Lemma 13.44 and use it for different statements. Section 13.4.13 proves determination: two cuspidal characters that agree on elliptic classes coincide (Theorem 13.46(B)). Its proof uses Parseval separation and no esymm divisibility. This section proves existence (Q1), using esymm divisibility and no Parseval separation. `ExistsLabel.lean:22` imports `EqOfIsPrimitiveOfEqOnEllipticFiniteGL` only for three helpers: `isCharacter_of_isIrreducibleCharacter_complex`, `generalLinearGroupCardComplex_finiteField_ne_zero`, and the inner-product law `sum_coef_mul_eq_pair` of Lemma 13.44(3), used at `:56`, `:61` and `:64`. The file does not mention `eq_of_isPrimitive_of_eq_on_elliptic` or `cuspElliptic_statement`. Conversely, Theorem 13.46(A2) is a corollary of Theorem 13.54. Nothing in the two sections is circular.
5. *What stays at statement level.* Within §13.4.14 itself, the interfaces **(U3)** and **(U4)** (the latter subsequently read at `R3` in [§13.4.15](#13415-central-idempotent-orthogonality-zidemorthogonal_holds-and-the-representation-level-bridge-to-pmgreencuspidal)) and the Mackey and Whittaker interfaces of Table 13.4.12 stay at statement level; on the path of the third consumer, `FinCusp`, `sum_char_eq_zero`, `CuspMax.mem_unipRad_iff_entries`, `CuspMax.unipRad_ne_bot_iff`, and the consumer `lblOf_holds` with the inertial-type chain behind it; and the deeper monomial-basis and trace-comparison inputs inside `(I6)`, which remain the named `[Lean]` / `[Open]` items of Section 13.4.5. Of the other theorems of `ExistsLabel.lean`, `cuspVal_eq_psi` (`:132–185`) was read in Section 13.4.9, and `CuspFormula.exists_label` (`:187–202`) is off the path of this subsection. Reading the source and building the book is not a Lean kernel check. The `R3` tag records that the prose was checked against the pinned proof text, and every inherited input keeps the reading level recorded where it is read.

**Table 13.4.14 (source-to-text map for §13.4.14; per-file byte SHA-256s in `SOURCE-MAP.md`).** Paths are relative to `lean/` in the pinned archive (`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`); `DP/` denotes `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/` and `CT/` denotes `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/`.

| Reading / tag | Declaration(s) | Archive or Mathlib path and lines | Role in §13.4.14 |
|---|---|---|---|
| Definitions / `[Lean, read]` | `killed`, `mem_killed`, `killed_eq_image`, `val_mul`, `injOn_mul`, `card_killed`, `sum_killed`, `mem_iff_mem_killed`; `Reg`, `psiG`, `cusp`; `CuspChar` | `DP/DvdOfPeriodOfDvdSumPowersetCard.lean:10–88`; `src/Development/AbelianVarietyTheory/Definitions/Divisors/OrthSubrepresentation.lean:150, 184–190`; `src/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/ResEmbCompat.lean:108–111` | Definition 13.10 |
| R3 / `[Lean, read]` | `esymm_zero'`, `esymm_cons_succ`, `coeff_prod_one_add`, `esymm_add`, `esymm_eq_of_psum_eq`, `one_mem_virt`, `esymm_add_mem_virt`, `exists_multisets`, `EsymmVirt.esymm_mem_virt`; `CuspFormula.esymm_mem_virt` (+ wrapper); `isChar_mem_virt_complex` | `DP/EsymmMemVirtualCharactersOfPowerSumEigenvalues.lean:13–129`; `DP/EsymmMemVirtualCharactersOfPowerSumEigenvaluesStatement.lean:7`; `DP/ExistsLabel.lean:38–47`; `CT/VirtualCharactersMulComapConjIndLinear.lean:11–13` | Lemma 13.50 |
| R3 / `[Lean, read]` | `map_range_mul_of_periodic`, `roots_pow_eq_map_range`, `natDegree_mul_esymm_roots_pow` (+ wrapper) | `DP/NatDegreeMulEsymmRootsPow.lean:10–59`; `DP/NatDegreeMulEsymmRootsPowStatement.lean:7` | Lemma 13.51 |
| R3 / `[Lean, read]` | `card_dvd_sum_of_invariant_of_card_stabilizer_dvd`; `pow_mod_modEq`, `sum_vadd_modEq`, `vadd_killed_subset`, `card_stabilizer_dvd`, `le_card_stabilizer_killed`, `sum_finset_zmod`, `exists_eq_mul_geom`, `dvd_of_period_of_dvd_sum_powersetCard` (+ wrapper) | `DP/CardDvdSumOfInvariantOfCardStabilizerDvd.lean:5–34`; `DP/DvdOfPeriodOfDvdSumPowersetCard.lean:90–280`; `DP/DvdOfPeriodOfDvdSumPowersetCardStatement.lean:5` | Lemma 13.52 |
| R3 / `[Lean, read]` | `exists_regular_exponent_of_sum_sq_eq` (+ wrapper) | `DP/ExistsRegularExponentOfSumSqEq.lean:5–84`; `DP/ExistsRegularExponentOfSumSqEqStatement.lean:5` | Lemma 13.53 |
| R3 / `[Lean, read]` | `GlobalTheory.CuspFormula.exists_regular`; helpers `isCharacter_of_isIrreducibleCharacter_complex`, `generalLinearGroupCardComplex_finiteField_ne_zero`; call sites in `LabelMapNonempty.exists_label`, `finrank_of_simple_cuspidal`, `InertialTypesAlt.cuspChar` (with `blk_two`, `blk_lt_iff`, `rad_le`) | `DP/ExistsLabel.lean:49–128`; `CT/EqOfIsPrimitiveOfEqOnEllipticFiniteGL.lean:22–29`; `src/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/LabelMapNonempty.lean:18–81`; `src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalParametrization.lean:50–71`; `src/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PCuspChar.lean:15–83` | Theorem 13.54 |
| `[Lean]` (Mathlib, pin `0df444a`) | `Multiset.esymm`, `Finset.esymm_map_val`; `Multiset.powersetCard_cons`; `Polynomial.roots_pow`; `geom_sum_mul_add`; `MulAction.orbitEquivQuotientStabilizer` (additive form); `Subgroup.card_eq_card_quotient_mul_card_subgroup` (additive form); `Representation.char_orthonormal` | `Mathlib/RingTheory/MvPolynomial/Symmetric/Defs.lean:70, 73`; `Mathlib/Data/Multiset/Powerset.lean:260`; `Mathlib/Algebra/Polynomial/Roots.lean:282`; `Mathlib/Algebra/Ring/GeomSum.lean:109`; `Mathlib/GroupTheory/GroupAction/Quotient.lean:174`; `Mathlib/GroupTheory/Coset/Card.lean:52–53`; `Mathlib/RepresentationTheory/Character.lean:134` | Lemmas 13.50–13.52, Theorem 13.54 (Step 6) |
| Inherited `R3` | `(I2)`, `(I3)`, `(I4)`, `(I5)`, Frobenius covariance `ipGL_rootSum_eq_of_modEq`, `(I6)` (with `isChar_esymm_roots_charpoly`, `multiset_newton_psum`, `roots_charpoly_pow`, `virt_mul_comap_conj_ind_linear`, `matrixChar_iff_isChar`, `roots_minpoly_eq_map_range`, `minpoly_natDegree_dvd_iff_pow`), `(I8)`, Lemmas 13.28 and 13.30, `classFn_eq_zero_of_charpoly_not_irreducible_pow`, `isCharacter_cuspidal_rootSum_regular`, Lemma 13.44, `T.isCharacterOverSubfield_of_representation`, `isIrrChar_of_norm_one`, `isPrimitive_of_isCuspChar`, `isPrimitive_extZero_of_sum_unipotent` | Sections 13.4.4–13.4.13 | Cited without re-proof |
| Statement level / `[Lean]` | **(U3)**, **(U4)** (read at `R3` in [§13.4.15](#13415-central-idempotent-orthogonality-zidemorthogonal_holds-and-the-representation-level-bridge-to-pmgreencuspidal)) and the Mackey and Whittaker interfaces (Table 13.4.12); `FinCusp`, `sum_char_eq_zero`, `CuspMax.mem_unipRad_iff_entries`, `CuspMax.unipRad_ne_bot_iff`, `lblOf_holds`; deeper inputs inside `(I6)` (Section 13.4.5) | `LabelMapNonempty.lean:108`; `PCuspChar.lean:44, 68, 74`; `src/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/TypeOfLblHolds.lean:111–112` | Named inputs kept here; **(U1)** itself is discharged by Theorem 13.54, and **(U4)** by Theorem 13.60 |
| Our check | `verify_regular_label_existence.py`: 28,301 exact assertions covering the 44 cited archive files and their declaration lines, Examples 13.47–13.49 over $\mathbb Q(\zeta_3)$ and $\mathbb Q(\zeta_8)$, primitivity on $\operatorname{End}(\mathbb F_q^2)$, and the $\mathbb Z/d$ orbit bookkeeping for $(d, q) \in \{(4, 2), (6, 2), (4, 3)\}$ | Run certificate (`sources/SOURCES.md`, Part I §7) | Exact computational check (not a Lean kernel check) |

---

### 13.4.15 Central idempotent orthogonality `zIdemOrthogonal_holds` and the representation-level bridge to `PM.greenCuspidal`

**Motivation.** Sections 13.4.13 and 13.4.14 discharged the two character-theoretic obligations **(U2)** (`cuspElliptic_statement`, Theorem 13.46(B)) and **(U1)** (`exists_regular`, Theorem 13.54) on the representation-level parametrization path `cuspParam_all` $\to$ `PM.greenCuspidal` (Theorem 13.40(B)). On the exhaustion leg of `PM.greenCuspidal`, given a degree-$d$ prime polynomial label $P \in K[X]$ and two simple cuspidal complex representations $\tau, \tau' : \mathrm{FDRep}\,\mathbb C\,(\mathrm{GL}(\mathrm{Fin}\,d, K))$ both satisfying `HasCuspLabel C τ P` and `HasCuspLabel C τ' P`, Theorem 13.46(C)(1) produces global character equality on the finite group $\Gamma := \mathrm{GL}(\mathrm{Fin}\,d, K)$:
$$\chi_\tau(\gamma) = \chi_{\tau'}(\gamma) \qquad (\forall\,\gamma \in \Gamma).$$
Yet `CuspParam` (`IsConstituent.lean:183`), `LabelMap` (`GaloisConjCentralIdempotent.lean:25`), and `PM.greenCuspidal` (`GreenCuspidal.lean:301`) cannot stop at equality of complex-valued functions $\Gamma \to \mathbb C$: they require a **module isomorphism** `Nonempty (τ ≅ τ')` in the category `FDRep ℂ Γ`!

In `LabelMapNonempty.iso_of_label` (`src/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/LabelMapNonempty.lean:83–121`), the passage from `heq : τ.character = τ'.character` (`:94`) to `Nonempty (τ ≅ τ')` does **not** quote a black-box character-determines-module theorem. Instead, lines `:107–120` run a four-step algebraic contradiction inside the complex group algebra $\mathbb C[\Gamma] := \mathrm{MonoidAlgebra}\,\mathbb C\,\Gamma$ and the endomorphism ring $\operatorname{End}_{\mathbb C}(\tau)$, starting from the actual call site at line `:108`:

1. Assume for contradiction the **exact non-isomorphism precondition** `hn : ¬ Nonempty (τ ≅ τ')` (`:107`), and call **(U4)** `zIdemOrthogonal_holds _ τ τ' hs hs' hn` (`:108`) to obtain orthogonality of their primitive central idempotents in $\mathbb C[\Gamma]$:
   $$\mathrm{zIdem}(\tau) \cdot \mathrm{zIdem}(\tau') = 0.$$
2. Evaluate `heq` at $1 \in \Gamma$ via `FDRep.char_one` to equate dimensions $\dim_{\mathbb C}\tau = \dim_{\mathbb C}\tau'$ (`:109–111`), and evaluate `heq` at $\gamma^{-1}$ for every $\gamma \in \Gamma$ to deduce coefficientwise equality $\mathrm{zIdem}(\tau) = \mathrm{zIdem}(\tau')$ (`:112–115`).
3. Rewrite $\mathrm{zIdem}(\tau') \leftarrow \mathrm{zIdem}(\tau)$ in (1) and apply idempotence `(zIdemIdemCentral_holds _ τ hs).1` ($\mathrm{zIdem}(\tau) \cdot \mathrm{zIdem}(\tau) = \mathrm{zIdem}(\tau)$, `:116`) to force $\mathrm{zIdem}(\tau) = 0$ in $\mathbb C[\Gamma]$.
4. Apply the self-action clause `GlobalTheory.T.central_idempotent_properties.2.2.1 _ τ τ hs hs ⟨Iso.refl _⟩` (`:117`) to obtain $\tau(\mathrm{zIdem}(\tau)) = 1_{\tau} \in \operatorname{End}_{\mathbb C}(\tau)$; rewriting $\mathrm{zIdem}(\tau) = 0$ gives $0 = 1_{\tau}$ (`:118`), which contradicts `zero_ne_one` because simplicity of $\tau$ entails `Nontrivial τ := (isIrr_of_simple τ).1` (`:119–120`).

Reading this 14-line consumer immediately clarifies what a self-contained textbook account of **(U4)** must prove and keep distinct:
- Three levels of inequality sit side by side: distinct polynomial labels $P \neq P'$ in $K[X]$, distinct character functions $\chi_\tau \neq \chi_{\tau'}$ in $\Gamma \to \mathbb C$, and categorical non-isomorphism `¬ Nonempty (τ ≅ σ)` in `FDRep ℂ Γ` (as opposed to bare object inequality $\tau \neq \sigma$, which already occurs for conjugate matrix realizations of the *same* cuspidal label!).
- `iso_of_label` consumes **three** of the four conjuncts of `GlobalTheory.T.central_idempotent_properties : St.ZIdemFacts` (`SupportExistsAll.lean:29–35` — idempotence, non-isomorphic orthogonality, and Kronecker-delta operator action, while the fourth conjunct $\sum_i \mathrm{zIdem}(V_i) = 1$ supplies completeness) plus `isIrr_of_simple` (`IsoIffIntertwiningHolds.lean:49`).
- Behind `CentralIdempotentProperties.lean:13–67`, the archive splits the proof of `ZIdemFacts` into **three clean supplier branches** over the algebraically closed characteristic-zero field $\mathbb C$: (A) the categorical-to-module bridge equating `CategoryTheory.Simple τ` with submodule irreducibility `IsIrr τ.ρ` and `Nonempty (τ ≅ σ)` with linear intertwining equivalences (`SimpleIffIrreducible.lean`, `Basics.lean`); (B) Schur's central-character homothety `schur_scalar` (`IRRCentralIdempotent.lean:27–60`, using `Module.End.exists_eigenvalue` over `IsAlgClosed ℂ`) paired with Mathlib's bilinear inverse character inner product `Representation.char_orthonormal` (`Character.lean:134`, using `GroupAlgebra.average` over `Invertible (Nat.card Γ : ℂ)` and Schur's lemma `Irreducible.lean:68–85`) inside `centralIdemAct` (`CentralIdempotentAction.lean:17–65`); and (C) Maschke's semisimple representation-faithfulness theorem `sepIrr` (`SeparableIrreducible.lean:66–94`, via minimal left ideals of $\mathbb C[\Gamma]$ and `IsSemisimpleModule.sSup_simples_eq_top`), which lifts operator identities on all simple `FDRep ℂ Γ` modules directly to identities in $\mathbb C[\Gamma]$ (`eq_of_act`, `:30–33`).

The worked tables track central characters and primitive central idempotents in $\mathrm{GL}_2(\mathbb F_2)$ and $\mathrm{GL}_2(\mathbb F_3)$. The production reading of **(U4)** connects to `cuspParam_all`, `PM.greenCuspidal`, and `PendTie.greenO`. The assembly uses the established readings of **(U1)** (§13.4.14), **(U2)** (§13.4.13), and **(U3)** ([§13.4.16](#13416-cuspidality-from-unipotent-radical-sums)). The downstream Mackey, Whittaker, and series-uniqueness inputs are recorded below.

#### Worked examples

**Example 13.55 ($\mathrm{GL}_2(\mathbb F_2) \cong \mathfrak S_3$: complete class algebra, central characters, primitive central idempotents, and negative controls).** [Expository; exact arithmetic over $\mathbb Q(\zeta_3)$ verified in `verify_zidem_supply.py`] Let $\Gamma := \mathrm{GL}_2(\mathbb F_2)$ ($\lvert\Gamma\rvert = 6$). Keep the representatives $I_2 = \begin{pmatrix}1&0\\0&1\end{pmatrix}$, $u_0 = \begin{pmatrix}1&1\\0&1\end{pmatrix}$, and $y = \begin{pmatrix}0&1\\1&1\end{pmatrix}$ ($\operatorname{charpoly}(y) = X^2 + X + 1$) of Examples 13.41 and 13.47.

1. *Conjugacy classes and class-sum multiplication in $Z(\mathbb C[\Gamma])$.* The three conjugacy classes $C_1 = \{I_2\}$ (size $1$), $C_u = C(u_0)$ (size $3$, order-$2$ transvections), and $C_y = C(y)$ (size $2$, order-$3$ elliptic elements) are all self-inverse ($C^{-1} = C$). Writing $\mathbf C_X := \sum_{g \in C_X} g \in \mathbb C[\Gamma]$ for the class sums, $\mathbf C_1 = 1_{\mathbb C[\Gamma]}$ is the unit and direct matrix multiplication gives the commutative class-algebra multiplication laws
   $$\mathbf C_u^2 = 3\mathbf C_1 + 3\mathbf C_y, \qquad \mathbf C_y^2 = 2\mathbf C_1 + \mathbf C_y, \qquad \mathbf C_u \mathbf C_y = \mathbf C_y \mathbf C_u = 2\mathbf C_u.$$
2. *Complete character table, central characters $\omega_\tau$, and `zIdem` projectors.* Permuting the three $\mathbb F_2$-lines of $\mathbb F_2^2$ yields the trivial character $\mathbf 1$, the cuspidal sign character $\epsilon = \tau_{X^2+X+1}$ ($\dim 1$), and the $2$-dimensional Steinberg representation $\mathrm{St}$ on $\{(x_0, x_1, x_2) \in \mathbb C^3 : x_0 + x_1 + x_2 = 0\}$ ($\sum_\tau (\dim\tau)^2 = 1^2 + 1^2 + 2^2 = 6 = \lvert\Gamma\rvert$). On each simple module $\tau$, the class sum $\mathbf C_X$ commutes with $\Gamma$ and therefore acts by the **central character scalar** (`schur_scalar`, Lemma 13.58(1))
   $$\omega_\tau(\mathbf C_X) = \frac{\lvert C_X\rvert}{\dim_{\mathbb C}\tau}\,\chi_\tau(X),$$
   while Definition 13.11(2) assigns the group-algebra element $e_\tau := \mathrm{zIdem}(\tau) = \frac{\dim_{\mathbb C}\tau}{6}\sum_{\gamma \in \Gamma}\chi_\tau(\gamma^{-1})\,\gamma$:

   | Irreducible $\tau$ | Type / label | $\dim\tau$ | $\chi_\tau(I_2, u_0, y)$ | $\omega_\tau(\mathbf C_1, \mathbf C_u, \mathbf C_y)$ | Primitive central idempotent $e_\tau = \mathrm{zIdem}(\tau) \in \mathbb C[\Gamma]$ |
   |---|---|---|---|---|---|
   | $\mathbf 1$ | Principal series, $(X+1)^2$ | $1$ | $(1, 1, 1)$ | $(1, 3, 2)$ | $\frac{1}{6}(\mathbf C_1 + \mathbf C_u + \mathbf C_y)$ |
   | $\epsilon$ | Cuspidal, $P = X^2 + X + 1$ | $1$ | $(1, -1, 1)$ | $(1, -3, 2)$ | $\frac{1}{6}(\mathbf C_1 - \mathbf C_u + \mathbf C_y)$ |
   | $\mathrm{St}$ | Principal series, $(X+1)^2$ | $2$ | $(2, 0, -1)$ | $(1, 0, -1)$ | $\frac{1}{3}(2\mathbf C_1 - \mathbf C_y)$ |

3. *Direct convolution check of orthogonality, idempotence, and completeness.* Using (1),
   $$e_\epsilon \cdot e_{\mathrm{St}} = \frac{1}{18}\left(\mathbf C_1 - \mathbf C_u + \mathbf C_y\right)\!\left(2\mathbf C_1 - \mathbf C_y\right) = \frac{1}{18}\Big(2\mathbf C_1 - 2\mathbf C_u + 2\mathbf C_y - \mathbf C_y + 2\mathbf C_u - (2\mathbf C_1 + \mathbf C_y)\Big) = 0,$$
   $$e_{\mathrm{St}}^2 = \frac{1}{9}\left(4\mathbf C_1 - 4\mathbf C_y + (2\mathbf C_1 + \mathbf C_y)\right) = \frac{1}{9}\left(6\mathbf C_1 - 3\mathbf C_y\right) = \frac{1}{3}\left(2\mathbf C_1 - \mathbf C_y\right) = e_{\mathrm{St}},$$
   and similarly $e_{\mathbf 1}^2 = e_{\mathbf 1}$, $e_\epsilon^2 = e_\epsilon$, $e_{\mathbf 1} e_\epsilon = e_{\mathbf 1} e_{\mathrm{St}} = 0$, while $e_{\mathbf 1} + e_\epsilon + e_{\mathrm{St}} = \frac{1 + 1 + 4}{6}\mathbf C_1 + \frac{1 - 1 + 0}{6}\mathbf C_u + \frac{1 + 1 - 2}{6}\mathbf C_y = \mathbf C_1 = 1_{\mathbb C[\Gamma]}$. On the $2 \times 2$ matrix model of $\mathrm{St}$, $\mathrm{St}(e_{\mathrm{St}}) = \frac{1}{3}(2 I_2 - \omega_{\mathrm{St}}(\mathbf C_y) I_2) = I_2$ whereas $\mathrm{St}(e_\epsilon) = \frac{1}{6}(1 - 0 - 1)I_2 = 0$.
4. *Negative controls (merging central characters, dropping $\tau \not\cong \tau'$, and dropping $\dim\tau$).*
   - *(a) Merging to the group center $Z(\Gamma)$ or to a non-cuspidal Harish-Chandra series:* Because $Z(\mathrm{GL}_2(\mathbb F_2)) = \{I_2\}$ is trivial, every irreducible representation of $\Gamma$ has the **same** $Z(\Gamma)$-central character $\zeta_0(I_2) = 1$, whose central-character projector is $e_{Z} = \mathbf C_1 = e_{\mathbf 1} + e_\epsilon + e_{\mathrm{St}}$: it fails completely to separate the cuspidal $\epsilon$ from $\mathbf 1$ and $\mathrm{St}$ ($e_Z e_\epsilon = e_\epsilon \neq 0$, $e_Z e_{\mathrm{St}} = e_{\mathrm{St}} \neq 0$). Likewise, the Harish-Chandra series idempotent for the non-squarefree label $(X + 1)^2$ is $e_{\mathrm{HC},(X+1)^2} = e_{\mathbf 1} + e_{\mathrm{St}} = \frac{1}{6}(5\mathbf C_1 + \mathbf C_u - \mathbf C_y)$: it is orthogonal to $e_\epsilon$, but merges the two non-isomorphic constituents $\mathbf 1 \not\cong \mathrm{St}$ ($e_{\mathrm{HC}} e_{\mathbf 1} = e_{\mathbf 1} \neq 0$).
   - *(b) Dropping the non-isomorphism / distinct-label precondition:* Take $\tau = (\mathbb C, \epsilon)$ (labeled by $k = 1$ in the Frobenius orbit $\{1, 2\} \bmod 3$) and $\tau' = (\Lambda^2 \mathrm{St}, \det \circ \rho_{\mathrm{St}})$ (labeled by $k' = 2$, same polynomial $P = X^2 + X + 1$). As objects of `FDRep ℂ Γ` they have different underlying vector spaces, yet $\tau \cong \tau'$; without `¬ Nonempty (τ ≅ τ')`, $\mathrm{zIdem}(\tau)\cdot\mathrm{zIdem}(\tau') = e_\epsilon^2 = e_\epsilon \neq 0$.
   - *(c) Dropping the degree normalization $\dim_{\mathbb C}\tau$:* Omitting the factor $\dim_{\mathbb C}\mathrm{St} = 2$ in $e_{\mathrm{St}}$ gives $e_{\mathrm{raw}} := \frac{1}{6}\sum_{\gamma}\chi_{\mathrm{St}}(\gamma^{-1})\gamma = \frac{1}{2}e_{\mathrm{St}}$, which fails idempotence ($e_{\mathrm{raw}}^2 = \frac{1}{2}e_{\mathrm{raw}} \neq e_{\mathrm{raw}}$) and acts on $\mathrm{St}$ as $\frac{1}{2}I_2 \neq I_2$, breaking both lines `:116` and `:117` of `iso_of_label`.

**Example 13.56 ($\mathrm{GL}_2(\mathbb F_3)$: all eight conjugacy classes and primitive central idempotents, and exact negative controls for central-character merging and $\gamma^{-1}$ inversion).** [Expository; exact arithmetic over $\mathbb Q(\zeta_8)$ verified across all $48^2$ group pairs in `verify_zidem_supply.py`] In Example 13.55, $\mathrm{GL}_2(\mathbb F_2)$ had only **one** cuspidal label, trivial center $Z(\Gamma) = \{I_2\}$, and real-valued characters on self-inverse classes. Pass now to $G := \mathrm{GL}_2(\mathbb F_3)$ ($\lvert G\rvert = 48$, $q = 3$, $d = 2$, $N = 8$), keeping the notation of Examples 13.42 and 13.48: $\mathbb F_9 = \mathbb F_3[\zeta]$ with $\zeta^2 + \zeta + 2 = 0$, $\theta_0(\zeta) = \omega_8 = e^{2\pi i/8}$, $i = \omega_8^2$, and $i\sqrt 2 = \omega_8 + \omega_8^3$ ($(i\sqrt 2)^2 = -2$). There are three degree-$2$ monic irreducible polynomials over $\mathbb F_3$:
$$P_1(X) = X^2 + X + 2 \;\;(\text{orbit }\{1,3\}), \qquad P_2(X) = X^2 + 2X + 2 \;\;(\text{orbit }\{5,7\}), \qquad P_3(X) = X^2 + 1 \;\;(\text{orbit }\{2,6\}).$$

1. *The eight conjugacy classes and the non-self-inverse elliptic pair.* The $48$ matrices of $G$ partition into $8$ conjugacy classes ($1 + 1 + 8 + 8 + 12 + 6 + 6 + 6 = 48$) represented by $I_2$, $-I_2$, $u_1 = \begin{pmatrix}1&1\\0&1\end{pmatrix}$, $-u_1 = \begin{pmatrix}2&2\\0&2\end{pmatrix}$, $s_0 = \begin{pmatrix}1&0\\0&2\end{pmatrix}$, $y_1 = \begin{pmatrix}0&1\\1&2\end{pmatrix}$ ($\operatorname{charpoly} P_1$, order $8$), $y_2 = -y_1 = y_1^5 = \begin{pmatrix}0&2\\2&1\end{pmatrix}$ ($\operatorname{charpoly} P_2$, order $8$), and $y_3 = y_1^2 = \begin{pmatrix}1&2\\2&2\end{pmatrix}$ ($\operatorname{charpoly} P_3$, order $4$). Crucially, since $y_1^{-1} = y_1^7$ has eigenvalues $\zeta^{-1}, \zeta^{-3} = \zeta^7, \zeta^5$ (roots of $P_2$), **inversion swaps the two order-$8$ elliptic classes** while fixing the other six:
   $$C(y_1)^{-1} = C(y_2), \qquad C(y_2)^{-1} = C(y_1), \qquad C(X)^{-1} = C(X) \;\;\text{for } X \in \{I_2, -I_2, u_1, -u_1, s_0, y_3\}.$$
2. *Complete $8 \times 8$ character and central-character table.* Besides the three degree-$2$ cuspidal representations $\tau_{P_1}, \tau_{P_2} = \tau_{P_1}\otimes\mathrm{sgn}, \tau_{P_3}$, $G$ has five non-cuspidal irreducibles: $\mathbf 1$ ($\dim 1$), $\mathrm{sgn} = \theta_0 \circ \det$ ($\dim 1$), $\mathrm{St}$ ($\dim 3$), $\mathrm{St}\otimes\mathrm{sgn}$ ($\dim 3$), and the irreducible principal series $\pi = \operatorname{Ind}_B^G(\mathbf 1 \otimes \mathrm{sgn})$ ($\dim 4$), with $\sum_\tau (\dim\tau)^2 = 1^2 + 1^2 + 3^2 + 3^2 + 4^2 + 2^2 + 2^2 + 2^2 = 48$:

   | $\tau$ | $\dim$ | $I_2\,(1)$ | $-I_2\,(1)$ | $u_1\,(8)$ | $-u_1\,(8)$ | $s_0\,(12)$ | $y_1\,(6)$ | $y_2\,(6)$ | $y_3\,(6)$ | $\omega_\tau(\mathbf C_{I_2}, \mathbf C_{-I_2}, \mathbf C_{u_1}, \mathbf C_{-u_1}, \mathbf C_{s_0}, \mathbf C_{y_1}, \mathbf C_{y_2}, \mathbf C_{y_3})$ |
   |---|---|---|---|---|---|---|---|---|---|---|
   | $\mathbf 1$ | $1$ | $1$ | $1$ | $1$ | $1$ | $1$ | $1$ | $1$ | $1$ | $(1, 1, 8, 8, 12, 6, 6, 6)$ |
   | $\mathrm{sgn}$ | $1$ | $1$ | $1$ | $1$ | $1$ | $-1$ | $-1$ | $-1$ | $1$ | $(1, 1, 8, 8, -12, -6, -6, 6)$ |
   | $\mathrm{St}$ | $3$ | $3$ | $3$ | $0$ | $0$ | $1$ | $-1$ | $-1$ | $-1$ | $(1, 1, 0, 0, 4, -2, -2, -2)$ |
   | $\mathrm{St}\otimes\mathrm{sgn}$ | $3$ | $3$ | $3$ | $0$ | $0$ | $-1$ | $1$ | $1$ | $-1$ | $(1, 1, 0, 0, -4, 2, 2, -2)$ |
   | $\pi$ | $4$ | $4$ | $-4$ | $1$ | $-1$ | $0$ | $0$ | $0$ | $0$ | $(1, -1, 2, -2, 0, 0, 0, 0)$ |
   | $\tau_{P_1}$ | $2$ | $2$ | $-2$ | $-1$ | $1$ | $0$ | $-i\sqrt 2$ | $i\sqrt 2$ | $0$ | $(1, -1, -4, 4, 0, -3i\sqrt 2, 3i\sqrt 2, 0)$ |
   | $\tau_{P_2}$ | $2$ | $2$ | $-2$ | $-1$ | $1$ | $0$ | $i\sqrt 2$ | $-i\sqrt 2$ | $0$ | $(1, -1, -4, 4, 0, 3i\sqrt 2, -3i\sqrt 2, 0)$ |
   | $\tau_{P_3}$ | $2$ | $2$ | $2$ | $-1$ | $-1$ | $0$ | $0$ | $0$ | $2$ | $(1, 1, -4, -4, 0, 0, 0, 6)$ |

   Observe how $\omega_{\tau_{P_1}}$ and $\omega_{\tau_{P_2}}$ agree on **all six** self-inverse classes $(1, -1, -4, 4, 0, \dots, 0)$ and are separated solely by $\mp 3i\sqrt 2$ versus $\pm 3i\sqrt 2$ on the elliptic pair $(\mathbf C_{y_1}, \mathbf C_{y_2})$.
3. *All eight primitive central idempotents $e_\tau = \mathrm{zIdem}(\tau) \in \mathbb C[G]$.* Because $\chi_\tau(\gamma^{-1})$ evaluates $\chi_\tau(y_2)$ when $\gamma \in C(y_1)$ and $\chi_\tau(y_1)$ when $\gamma \in C(y_2)$, the coefficient of $\mathbf C_{y_1}$ in $e_{\tau_{P_1}}$ is $\frac{2}{48}\chi_{\tau_{P_1}}(y_2) = +\frac{i\sqrt 2}{24}$ (not $-\frac{i\sqrt 2}{24}$!):
   $$\begin{aligned}
   e_{\mathbf 1} &= \frac{1}{48}\left(\mathbf C_{I_2} + \mathbf C_{-I_2} + \mathbf C_{u_1} + \mathbf C_{-u_1} + \mathbf C_{s_0} + \mathbf C_{y_1} + \mathbf C_{y_2} + \mathbf C_{y_3}\right),\\
   e_{\mathrm{sgn}} &= \frac{1}{48}\left(\mathbf C_{I_2} + \mathbf C_{-I_2} + \mathbf C_{u_1} + \mathbf C_{-u_1} - \mathbf C_{s_0} - \mathbf C_{y_1} - \mathbf C_{y_2} + \mathbf C_{y_3}\right),\\
   e_{\mathrm{St}} &= \frac{1}{16}\left(3\mathbf C_{I_2} + 3\mathbf C_{-I_2} + \mathbf C_{s_0} - \mathbf C_{y_1} - \mathbf C_{y_2} - \mathbf C_{y_3}\right),\\
   e_{\mathrm{St}\otimes\mathrm{sgn}} &= \frac{1}{16}\left(3\mathbf C_{I_2} + 3\mathbf C_{-I_2} - \mathbf C_{s_0} + \mathbf C_{y_1} + \mathbf C_{y_2} - \mathbf C_{y_3}\right),\\
   e_\pi &= \frac{1}{12}\left(4\mathbf C_{I_2} - 4\mathbf C_{-I_2} + \mathbf C_{u_1} - \mathbf C_{-u_1}\right),\\
   e_{\tau_{P_1}} &= \frac{1}{24}\left(2\mathbf C_{I_2} - 2\mathbf C_{-I_2} - \mathbf C_{u_1} + \mathbf C_{-u_1} + i\sqrt 2\,\mathbf C_{y_1} - i\sqrt 2\,\mathbf C_{y_2}\right),\\
   e_{\tau_{P_2}} &= \frac{1}{24}\left(2\mathbf C_{I_2} - 2\mathbf C_{-I_2} - \mathbf C_{u_1} + \mathbf C_{-u_1} - i\sqrt 2\,\mathbf C_{y_1} + i\sqrt 2\,\mathbf C_{y_2}\right),\\
   e_{\tau_{P_3}} &= \frac{1}{24}\left(2\mathbf C_{I_2} + 2\mathbf C_{-I_2} - \mathbf C_{u_1} - \mathbf C_{-u_1} + 2\mathbf C_{y_3}\right).
   \end{aligned}$$
   Adding all eight rows gives $\frac{1+1+9+9+16+4+4+4}{48}\mathbf C_{I_2} = \mathbf C_{I_2} = 1_{\mathbb C[G]}$, with every off-identity column canceling identically; acting with $e_{\tau_{P_1}}$ on $\tau_{P_1}$ and $\tau_{P_2}$ via $\omega_\tau$ gives
   $$\tau_{P_1}(e_{\tau_{P_1}}) = \frac{2\cdot 1 - 2(-1) - (-4) + 4 + i\sqrt 2(-3i\sqrt 2) - i\sqrt 2(3i\sqrt 2)}{24}I_2 = \frac{12 + 6 + 6}{24}I_2 = I_2,$$
   $$\tau_{P_2}(e_{\tau_{P_1}}) = \frac{12 + i\sqrt 2(3i\sqrt 2) - i\sqrt 2(-3i\sqrt 2)}{24}I_2 = \frac{12 - 6 - 6}{24}I_2 = 0,$$
   and hence $e_{\tau_{P_1}} \cdot e_{\tau_{P_2}} = 0$ in $\mathbb C[G]$.
4. *Exact negative controls on $\mathrm{GL}_2(\mathbb F_3)$.*
   - *(a) Merging by $Z(G)$-central characters:* In $p$-adic or finite reductive representation theory, "central character" often refers to the character of the **group center** $Z(G) = \{\pm I_2\} \cong \mathbb F_3^\times$, rather than the full center $Z(\mathbb C[G])$ of the group algebra. Here $Z(G)$ has only two characters $\zeta_\pm(-I_2) = \pm 1$, with central-character idempotents $e_{Z,\pm} := \frac{1}{2}(\mathbf C_{I_2} \pm \mathbf C_{-I_2})$. Summing the rows above reveals
     $$e_{Z,-} = e_{\tau_{P_1}} + e_{\tau_{P_2}} + e_\pi, \qquad e_{Z,+} = e_{\mathbf 1} + e_{\mathrm{sgn}} + e_{\mathrm{St}} + e_{\mathrm{St}\otimes\mathrm{sgn}} + e_{\tau_{P_3}}.$$
     Replacing `zIdem` by the $Z(G)$-central-character projector $e_{Z,-}$ merges **two distinct cuspidal labels** $P_1 \neq P_2$ ($\tau_{P_1}(-I_2) = \tau_{P_2}(-I_2) = -2$) *and* the non-cuspidal principal series $\pi$ ($\pi(-I_2) = -4$): $e_{Z,-} e_{\tau_{P_1}} = e_{\tau_{P_1}} \neq 0$ and $e_{Z,-} e_{\tau_{P_2}} = e_{\tau_{P_2}} \neq 0$!
   - *(b) Merging Galois-conjugate cuspidals over $\mathbb Q$ (why splitting over $\mathbb C$ is essential):* Even if one projects out $\pi$ and keeps only the rational cuspidal block of odd central character, the primitive central idempotent in $\mathbb Q[G]$ is the Galois sum
     $$e_{\mathrm{cusp},-} := e_{\tau_{P_1}} + e_{\tau_{P_2}} = \frac{1}{12}\left(2\mathbf C_{I_2} - 2\mathbf C_{-I_2} - \mathbf C_{u_1} + \mathbf C_{-u_1}\right) \in \mathbb Q[G],$$
     whose elliptic terms $\pm i\sqrt 2(\mathbf C_{y_1} - \mathbf C_{y_2})$ cancel completely! While $e_{\mathrm{cusp},-} e_\pi = 0$ and $e_{\mathrm{cusp},-}^2 = e_{\mathrm{cusp},-}$, it acts as $+I_2$ on **both** $\tau_{P_1}$ and $\tau_{P_2}$, so over $\mathbb Q$ (without adjoining $i\sqrt 2 \in \mathbb C$) it cannot separate $P_1$ from $P_2$.
   - *(c) Dropping $\gamma^{-1}$ inversion in `zIdem`:* Because $\chi_{\tau_{P_1}}(y_1) = -i\sqrt 2$ is non-real and $C(y_1)^{-1} = C(y_2)$, forming $\widetilde e(\tau_{P_1}) := \frac{2}{48}\sum_{\gamma \in G}\chi_{\tau_{P_1}}(\gamma)\,\gamma$ flips the signs of $\mathbf C_{y_1}$ and $\mathbf C_{y_2}$, producing $\widetilde e(\tau_{P_1}) = e_{\tau_{P_2}}$ — which acts as **$0$** on $\tau_{P_1}$ and as **$I_2$** on the contragredient $\tau_{P_2}$!
   - *(d) Dropping $\tau \not\cong \tau'$ or `IsCuspidal`:* Conjugating the $2 \times 2$ matrices of $\tau_{P_1}$ by $T = \begin{pmatrix}0&1\\1&0\end{pmatrix}$ (corresponding to choosing $k' = 3$ instead of $k = 1$ in $\{1, 3\}$ for the same label $P_1$) gives a distinct homomorphism $\rho'_{P_1} \neq \rho_{P_1}$ with $\tau \cong \tau'$ and $e_\tau e_{\tau'} = e_{\tau_{P_1}} \neq 0$; conversely, dropping `IsCuspidal` on the non-squarefree Harish-Chandra label $(X - 1)^2$ allows $\mathbf 1 \not\cong \mathrm{St}$ to share the same polynomial label while $e_{\mathbf 1} e_{\mathrm{St}} = 0$.

#### Definitions

**Definition 13.11 (Simplicity, non-isomorphism, primitive central idempotent `zIdem`, `ZIdemFacts`, and `LabelMap`).** [Lean, read] Let $\Gamma$ be a finite group (`[Group Γ] [Finite Γ]`, or `[Fintype Γ] [DecidableEq Γ]`).

1. **Categorical simplicity, submodule irreducibility, and non-isomorphism (`FiniteDimensionalHcSpace.lean:15–16`, `SupportExistsAll.lean:12–14`).** An object $\tau \in \mathrm{FDRep}\,\mathbb C\,\Gamma$ consists of a finite-dimensional $\mathbb C$-vector space $\tau.V$ (coerced to `τ`) with a group representation $\tau.\rho : \mathrm{Representation}\,\mathbb C\,\Gamma\,\tau$. Categorical simplicity is `CategoryTheory.Simple τ`; concrete submodule irreducibility of a representation $\rho : \mathrm{Representation}\,\mathbb C\,\Gamma\,V$ is
   $$\mathrm{IsIrr}(\rho) \;:\Longleftrightarrow\; \mathrm{Nontrivial}\,V \;\land\; \forall\,W : \mathrm{Submodule}\,\mathbb C\,V,\; (\forall\,\gamma \in \Gamma,\,\forall\,w \in W,\; \rho(\gamma)w \in W) \longrightarrow (W = \bot \lor W = \top).$$
   Two objects $\tau, \sigma \in \mathrm{FDRep}\,\mathbb C\,\Gamma$ are **isomorphic** iff `Nonempty (τ ≅ σ)`, and satisfy the **orthogonality precondition** iff `¬ Nonempty (τ ≅ σ)`.
2. **Primitive central idempotent over $\mathbb C$ (`FiniteDimensionalHcSpace.lean:18–27`, `IsConstituent.lean:130–132`, `GaloisIrreducibility.lean:388–391`).** Fix `[Fintype Γ]`. The **central idempotent candidate** attached to $\tau \in \mathrm{FDRep}\,\mathbb C\,\Gamma$ (or directly to $\rho : \mathrm{Representation}\,\mathbb C\,\Gamma\,V$, with `zIdem τ = centralIdem τ.ρ` by `rfl`, `:27`) is the element of the complex group algebra $\mathbb C[\Gamma] := \mathrm{MonoidAlgebra}\,\mathbb C\,\Gamma$ defined with **base field $\mathbb C$**, **degree-over-group-order scalar $\frac{\dim_{\mathbb C}\tau}{\lvert\Gamma\rvert}$**, and **inverted argument $\gamma^{-1}$**:
   $$\mathrm{zIdem}(\tau) := \sum_{\gamma \in \Gamma} \mathrm{MonoidAlgebra.single}\,\gamma\!\left(\frac{\dim_{\mathbb C}\tau}{\lvert\Gamma\rvert}\,\chi_\tau\!\left(\gamma^{-1}\right)\right) \in \mathbb C[\Gamma],$$
   where $\chi_\tau(\gamma) = \tau.\mathrm{character}\,\gamma = \operatorname{tr}_{\mathbb C}(\tau.\rho(\gamma))$ and $\lvert\Gamma\rvert = \mathrm{Fintype.card}\,\Gamma$ in $\mathbb C$.
3. **The four-part central-idempotent package `St.ZIdemFacts` (`SupportExistsAll.lean:29–35`, proved by `GlobalTheory.T.central_idempotent_properties`, `CentralIdempotentPropertiesStatement.lean:6`).** For every finite group $\Gamma$:
   - *(Clause `1`: idempotence and centrality, re-exported as `zIdemIdemCentral_holds`, `IsoIffIntertwiningHolds.lean:51–52`):* For simple $\tau$, $\mathrm{zIdem}(\tau) \cdot \mathrm{zIdem}(\tau) = \mathrm{zIdem}(\tau)$ and $\mathrm{zIdem}(\tau) \cdot x = x \cdot \mathrm{zIdem}(\tau)$ for all $x \in \mathbb C[\Gamma]$.
   - *(Clause `2.1`: non-isomorphic orthogonality, re-exported as `zIdemOrthogonal_holds`, `IsoIffIntertwiningHolds.lean:54–56`):* For simple $\tau, \sigma$ satisfying `¬ Nonempty (τ ≅ σ)`, $\mathrm{zIdem}(\tau) \cdot \mathrm{zIdem}(\sigma) = 0$ in $\mathbb C[\Gamma]$.
   - *(Clause `2.2.1`: identity action on isomorphic simples):* For simple $\tau,\sigma$ and `Nonempty (τ ≅ σ)`, the action of $\mathrm{zIdem}(\tau)$ on $\sigma$ is the identity. The zero action on nonisomorphic simples is proved separately by Lemma 13.58(3).
   - *(Clause `2.2.2`: completeness over isomorphism classes):* For a finite family $(V_i)$ of simples with $V_i\cong V_j$ implying $i=j$ and with every simple module isomorphic to some $V_i$, the sum of their $\mathrm{zIdem}(V_i)$ equals $1$.
4. **Representation-level label map `LabelMap K C` (`GaloisConjCentralIdempotent.lean:25–36`, `PendTie.lean:70–84`).** The record has a polynomial assignment `lab d V` on every rank and module, and `lab_iso` makes this assignment invariant under module isomorphism. For $d\ge1$ and simple cuspidal $V$, `lab_spec` gives monicity, irreducibility, inequality to $X$, and degree $d$. For two simple cuspidal modules of the same positive rank, `lab_inj` gives an isomorphism from equal labels. In rank one, `lab_one` gives $X-x$ for a simple module and $x\in K^\times$ when the trace on each $y$ with determinant $\mathrm{gen}(1)^m$ equals $\iota(x)^m$ for every such $m$. The constructor takes `CuspParam K C` as an argument.

#### Lemmas and conditional main theorem

**Lemma 13.57 (Categorical simplicity and intertwining isomorphisms in `FDRep ℂ Γ`: `simpleIffIrr`, `nonempty_iso_iff_equiv`, and `isIrreducible_of`).** [Lean, read] *Let $\Gamma$ be a finite group and let $\tau, \sigma \in \mathrm{FDRep}\,\mathbb C\,\Gamma$.*

1. *(`nonempty_iso_iff_intertwiner`, `SimpleIffIrreducible.lean:11–34`, and `nonempty_iso_iff_equiv`, `CentralIdempotentProperties.lean:13–20`.) The following are equivalent:*
   $$\mathrm{Nonempty}(\tau \cong \sigma) \;\Longleftrightarrow\; \left(\exists\,e : \tau \simeq_{\mathbb C} \sigma,\; \forall\,\gamma \in \Gamma,\,\forall\,v \in \tau,\; e(\tau.\rho(\gamma)v) = \sigma.\rho(\gamma)(e\,v)\right) \;\Longleftrightarrow\; \mathrm{Nonempty}\!\left(\mathrm{Representation.Equiv}\,\tau.\rho\,\sigma.\rho\right).$$
2. *(`simple_iff_isIrr` and `simpleIffIrr`, `SimpleIffIrreducible.lean:35–121`; `Basics.lean:14–138`; `isIrreducible_of`, `IRRCentralIdempotent.lean:11–25`.) $\mathrm{CategoryTheory.Simple}\,\tau$ holds if and only if $\mathrm{IsIrr}(\tau.\rho)$ holds (yielding `isIrr_of_simple`, `IsoIffIntertwiningHolds.lean:49`), and for any representation $\rho : \mathrm{Representation}\,\mathbb C\,\Gamma\,V$, $\mathrm{IsIrr}(\rho)$ implies Mathlib's `Representation.IsIrreducible ρ` (`SimpleModule ℂ[Γ] ρ.asModule`).*

*Proof.* **(1)** In `FDRep ℂ Γ` (`Action (FGModuleCat ℂ) (Monoid.of Γ)`), a morphism $f : \tau \to \sigma$ consists of a $\mathbb C$-linear map $f.\mathrm{hom}.\mathrm{hom} : \tau \to_{\mathbb C} \sigma$ satisfying the equivariance identity $(f.\mathrm{hom} \circ \tau.\rho(\gamma))(v) = (\sigma.\rho(\gamma) \circ f.\mathrm{hom})(v)$ (`Action.Hom.comm`, `Basics.lean:14–35`). An isomorphism $i : \tau \cong \sigma$ bundles mutually inverse equivariant linear maps into $e : \tau \simeq_{\mathbb C} \sigma$ (`SimpleIffIrreducible.lean:14–22`); conversely, any equivariant linear equivalence $e : \tau \simeq_{\mathbb C} \sigma$ satisfies equivariance of $e^{-1}$ by applying $e^{-1}$ to $e(\tau.\rho(\gamma)(e^{-1}w)) = \sigma.\rho(\gamma)w$, building an explicit `Iso` in `FDRep ℂ Γ` (`:23–34`). Wrapping $(e, \text{comm})$ into `LinearEquiv.mk` over $\mathbb C[\Gamma]$ via `Representation.IntertwiningMap` identifies that existential with `Nonempty (Representation.Equiv τ.ρ σ.ρ)` (`CentralIdempotentProperties.lean:13–20`).

**(2)** Given a $\Gamma$-invariant subspace $W \le \tau$ (`∀ γ, ∀ w ∈ W, τ.ρ γ w ∈ W`), `basicsRes` restricts $\tau.\rho$ to an object $W_{\mathrm{FD}} \in \mathrm{FDRep}\,\mathbb C\,\Gamma$ and `basicsIncl` defines the equivariant inclusion $\iota_W : W_{\mathrm{FD}} \to \tau$, which is a monomorphism in `FDRep ℂ Γ` because its underlying linear map `W.subtype` is injective (`basics_mono_of_inj`, `Basics.lean:42–60`; `SimpleIffIrreducible.lean:51–63`). Conversely, any monomorphism $m : U \to \tau$ in `FDRep ℂ Γ` has injective underlying linear map: the kernel $K := \ker(m.\mathrm{hom}.\mathrm{hom})$ is $\Gamma$-invariant (`:44–49`), and `cancel_mono m` applied to $\iota_K$ vs. $0 : K_{\mathrm{FD}} \to U$ forces $\iota_K = 0$, hence $K = \bot$ (`basics_inj_of_mono`, `Basics.lean:62–80`).
- *($\Rightarrow$, `:38–78`):* Assume `Simple τ`. Since `Simple.not_isZero` rules out $\tau = 0$, $\tau$ is `Nontrivial` (`:39–43`). For any $\Gamma$-invariant $W \le \tau$, `Simple.mono_isIso_iff_nonzero` applied to the monomorphism $\iota_W$ says that either $\iota_W = 0$ (giving $W = \bot$) or $\iota_W$ is an isomorphism (so `W.subtype` is surjective, giving $W = \top$).
- *($\Leftarrow$, `:79–116`):* Assume `IsIrr τ.ρ`. From `Nontrivial τ` we have $1_\tau \neq 0$, so `¬ IsZero τ`. Given any monomorphism $m : U \to \tau$ with $m \neq 0$, its image $W := \operatorname{range}(m.\mathrm{hom}.\mathrm{hom}) \le \tau$ is $\Gamma$-invariant and nonzero (`m ≠ 0`), so `IsIrr` forces $W = \top$, i.e. $m.\mathrm{hom}.\mathrm{hom}$ is surjective as well as injective (`basics_inj_of_mono`), hence a linear equivalence whose inverse is $\Gamma$-equivariant, making $m$ an isomorphism in `FDRep ℂ Γ` (`Simple.mk`, `:81–116`).

Finally, a $\mathbb C[\Gamma]$-submodule $M \le \rho.\mathrm{asModule}$ restricts via `Submodule.restrictScalars ℂ` to a $\mathbb C$-subspace closed under $\mathrm{MonoidAlgebra.single}\,\gamma\,1 \cdot m = \rho(\gamma)m$, so `IsIrr ρ` forces $M = \bot \lor M = \top$ in the lattice of $\mathbb C[\Gamma]$-submodules (`OrderIso.isSimpleOrder_iff`, `IRRCentralIdempotent.lean:11–25`), which is Mathlib's `Representation.IsIrreducible ρ`. $\square$

**Lemma 13.58 (Central-character homothety and Schur character orthonormality: `schur_scalar`, `centralIdemAct`, and `zIdem_act`).** [Lean, read] *Let $\Gamma$ be a finite group (`[Fintype Γ]`).*

1. *(`schur_scalar`, `IRRCentralIdempotent.lean:27–60`.) Let $W$ be a finite-dimensional $\mathbb C$-vector space, let $\sigma : \mathrm{Representation}\,\mathbb C\,\Gamma\,W$ satisfy `IsIrr σ`, and let $c : \Gamma \to \mathbb C$ be a class function ($\forall\,g, k \in \Gamma,\; c(k g k^{-1}) = c(g)$). Then there exists a scalar $\mu \in \mathbb C$ such that*
   $$\sum_{g \in \Gamma} c(g)\,\sigma(g) = \mu \cdot 1_W \in \operatorname{End}_{\mathbb C}(W).$$
2. *(`Representation.char_orthonormal`, pinned Mathlib `Mathlib/RepresentationTheory/Character.lean:97–143`, resting on `Invariants.lean:36–120` and `Irreducible.lean:64–85`.) For any field $k$ with `[IsAlgClosed k]` and `[Invertible (Nat.card Γ : k)]` (in particular $k = \mathbb C$ via `CharZero ℂ`) and any finite-dimensional irreducible $k$-representations $\sigma, \rho$ of $\Gamma$, the bilinear inverse character inner product satisfies*
   $$\frac{1}{\lvert\Gamma\rvert}\sum_{g \in \Gamma} \chi_\sigma(g)\,\chi_\rho\!\left(g^{-1}\right) = \begin{cases} 1, & \text{if }\mathrm{Nonempty}(\mathrm{Representation.Equiv}\,\sigma\,\rho), \\ 0, & \text{otherwise.} \end{cases}$$
3. *(`asAlgebraHom_centralIdem` and `centralIdemAct`, `CentralIdempotentAction.lean:9–65`; `zIdem_act`, `CentralIdempotentProperties.lean:22–29`.) For any simple objects $\tau, \sigma \in \mathrm{FDRep}\,\mathbb C\,\Gamma$ (with `[DecidableEq Γ]`),*
   $$\sigma.\rho.\mathrm{asAlgebraHom}\!\left(\mathrm{zIdem}(\tau)\right) = \begin{cases} 1_\sigma, & \text{if }\mathrm{Nonempty}(\tau \cong \sigma), \\ 0, & \text{if }\neg\,\mathrm{Nonempty}(\tau \cong \sigma). \end{cases}$$

*Proof.* **(1)** Set $T := \sum_{g \in \Gamma} c(g)\,\sigma(g) \in \operatorname{End}_{\mathbb C}(W)$ (`:32`). For every $k \in \Gamma$, conjugating each summand and reindexing $h \mapsto k^{-1} h k$ along the bijection `Equiv.conj k` gives (`:33–45`)
$$T \circ \sigma(k) = \sum_{g \in \Gamma} c(g)\,\sigma(g k) = \sum_{h \in \Gamma} c\!\left(k h k^{-1}\right)\sigma(k h) = \sum_{h \in \Gamma} c(h)\,\sigma(k)\sigma(h) = \sigma(k) \circ T.$$
Because `IsIrr σ` makes $W$ `Nontrivial`, finite-dimensionality of $W$ together with `IsAlgClosed ℂ` supplies an eigenvalue $\mu \in \mathbb C$ of $T$ (`Module.End.exists_eigenvalue`, pinned Mathlib `Mathlib/LinearAlgebra/Eigenspace/Triangularizable.lean:63`, invoked at `:48`). Its eigenspace $E_\mu := \ker(T - \mu \cdot 1_W) \le W$ is nonzero (`eigenspace_ne_bot_iff`, `:49`) and $\Gamma$-invariant: if $w \in E_\mu$ ($T w = \mu w$), then $T(\sigma(k)w) = \sigma(k)(T w) = \sigma(k)(\mu w) = \mu\,\sigma(k)w$ (`:50–54`). By `IsIrr σ`, $E_\mu = \top$, so $T w = \mu w$ for every $w \in W$, i.e. $T = \mu \cdot 1_W$ (`:55–60`).

**(2)** Let $\mathrm{linHom}(\rho, \sigma)$ be the $\Gamma$-representation $g \mapsto (f \mapsto \sigma(g) \circ f \circ \rho(g^{-1}))$ on $\operatorname{Hom}_k(V_\rho, V_\sigma)$. In `Character.lean:98–101` (`char_linHom`), naturality of tensor-hom contraction identifies $\chi_{\mathrm{linHom}(\rho, \sigma)}(g) = \chi_\rho(g^{-1})\,\chi_\sigma(g)$. Next, `card_inv_mul_sum_char_eq_finrank` (`:104–111`) rewrites $\lvert\Gamma\rvert^{-1}\sum_{g \in \Gamma}\chi_\pi(g)$ as the trace of the idempotent projection $\pi.\mathrm{asAlgebraHom}(\mathrm{GroupAlgebra.average}\,k\,\Gamma)$, where `average k Γ := ⅟(Nat.card Γ : k) • ∑ g, of k Γ g` (`Invariants.lean:36`, requiring `[Invertible (Nat.card Γ : k)]`), whose range is the invariant subspace $\pi.\mathrm{invariants}$, giving $\lvert\Gamma\rvert^{-1}\sum_{g \in \Gamma}\chi_\pi(g) = \dim_k(\pi.\mathrm{invariants})$ (cast into $k$; note that when $\operatorname{char} k = 0$ as for $k = \mathbb C$, the cast $\mathbb N \to k$ is injective, whereas `char_orthonormal` itself holds in $k$ whenever $\lvert\Gamma\rvert \in k^\times$). Specializing to $\pi = \mathrm{linHom}(\rho, \sigma)$ and identifying $(\mathrm{linHom}(\rho, \sigma)).\mathrm{invariants} \simeq_k \mathrm{IntertwiningMap}\,\rho\,\sigma$ (`invariantsEquivIntertwiningMap`, `Invariants.lean:107`) gives (`card_inv_mul_sum_char_mul_char_eq_finrank`, `Character.lean:115–120`)
$$\frac{1}{\lvert\Gamma\rvert}\sum_{g \in \Gamma} \chi_\rho\!\left(g^{-1}\right)\chi_\sigma(g) = \left(\dim_k \mathrm{IntertwiningMap}\,\rho\,\sigma : k\right).$$
Finally, Schur's lemma (`Irreducible.lean:64–85`) evaluates that dimension: every nonzero $f \in \mathrm{IntertwiningMap}\,\rho\,\sigma$ has $\ker f = \bot$ and $\operatorname{range} f = \top$, hence is bijective (`bijective_or_eq_zero`, `:64`); thus if $\rho \not\simeq \sigma$, $\mathrm{IntertwiningMap}\,\rho\,\sigma$ is `Subsingleton` (`{0}`, `:68`, dimension $0$), whereas if $e : \rho \simeq \sigma$, precomposition with $e$ identifies $\mathrm{IntertwiningMap}\,\rho\,\sigma \simeq_k \mathrm{IntertwiningMap}\,\sigma\,\sigma \simeq_k k$ because over `[IsAlgClosed k]` every self-intertwiner has an eigenvalue $\lambda$ making $f - \lambda\cdot 1$ non-bijective and hence $0$ (`algebraMap_intertwiningMap_bijective_of_isAlgClosed` and `finrank_intertwiningMap_self`, `:74–85`, dimension $1$, `Character.lean:134–143`).

**(3)** Expanding `MonoidAlgebra.sum_single_index`, `asAlgebraHom_centralIdem` (`CentralIdempotentAction.lean:9–15`) rewrites $\sigma.\rho.\mathrm{asAlgebraHom}(\mathrm{centralIdem}\,\tau.\rho) = \sum_{g \in \Gamma} c(g)\,\sigma.\rho(g)$ with $c(g) := \frac{\dim_{\mathbb C}\tau}{\lvert\Gamma\rvert}\chi_\tau(g^{-1})$. Because $(k g k^{-1})^{-1} = k g^{-1} k^{-1}$ and characters are conjugation-invariant (`Representation.char_conj`, `Character.lean:90`), $c$ is a class function (`:20–24`). By Lemma 13.57(2) and (1), $\sum_{g \in \Gamma} c(g)\,\sigma.\rho(g) = \mu \cdot 1_\sigma$ for some $\mu \in \mathbb C$ (`:25`). Taking $\operatorname{tr}_{\mathbb C}$ on both sides (`:33–48`) yields
$$\mu \cdot \left(\dim_{\mathbb C}\sigma : \mathbb C\right) = \operatorname{tr}_{\mathbb C}(\mu \cdot 1_\sigma) = \sum_{g \in \Gamma} \frac{\dim_{\mathbb C}\tau}{\lvert\Gamma\rvert}\chi_\tau\!\left(g^{-1}\right)\chi_\sigma(g) = \left(\dim_{\mathbb C}\tau : \mathbb C\right)\cdot\left(\frac{1}{\lvert\Gamma\rvert}\sum_{g \in \Gamma}\chi_\sigma(g)\,\chi_\tau\!\left(g^{-1}\right)\right).$$
Rewriting the inner product by (2) (`rw [Representation.char_orthonormal σ ρ]`, `:49`, noting symmetry of `Nonempty (Equiv _ _)` via `Equiv.symm`, `:51–55`):
- If `¬ Nonempty (Equiv τ.ρ σ.ρ)`, the right-hand side is $0$, so $\mu \cdot (\dim_{\mathbb C}\sigma : \mathbb C) = 0$; since $\sigma$ is `Nontrivial` (`IsIrr`) and $\mathbb C$ has **characteristic zero** (`Nat.cast_ne_zero`, `:28–31`), $(\dim_{\mathbb C}\sigma : \mathbb C) \neq 0$, forcing $\mu = 0$ and $\mu \cdot 1_\sigma = 0$ (`:59–64`).
- If $e : \mathrm{Equiv}\,\tau.\rho\,\sigma.\rho$, the inner product is $1$ and $e.\mathrm{toLinearEquiv}.\mathrm{finrank\_eq}$ gives $\dim_{\mathbb C}\tau = \dim_{\mathbb C}\sigma$ (`:57`), so $\mu \cdot (\dim_{\mathbb C}\sigma : \mathbb C) = 1 \cdot (\dim_{\mathbb C}\sigma : \mathbb C)$; canceling $(\dim_{\mathbb C}\sigma : \mathbb C) \neq 0$ (`mul_right_cancel₀`, `:58`) forces $\mu = 1$ and $\mu \cdot 1_\sigma = 1_\sigma$.

Translating `Nonempty (Equiv τ.ρ σ.ρ)` to `Nonempty (τ ≅ σ)` via Lemma 13.57(1) and `zIdem τ = centralIdem τ.ρ` gives `zIdem_act` (`CentralIdempotentProperties.lean:22–29`). $\square$

**Lemma 13.59 (Maschke semisimple faithfulness and the full central-idempotent laws: `sepIrr`, `eq_of_act`, `zIdemFacts`, and `zIdemOrthogonal_holds`).** [Lean, read] *Let $\Gamma$ be a finite group (`[Fintype Γ] [DecidableEq Γ]`).*

1. *(`sepIrr`, `SeparableIrreducible.lean:13–94`, resting on pinned Mathlib `Maschke.lean:115–170` and `SimpleModule/Basic.lean:351`.) If $x \in \mathbb C[\Gamma]$ annihilates every simple representation — $\forall\,W \in \mathrm{FDRep}\,\mathbb C\,\Gamma,\; \mathrm{CategoryTheory.Simple}\,W \longrightarrow W.\rho.\mathrm{asAlgebraHom}(x) = 0$ — then $x = 0$ in $\mathbb C[\Gamma]$. Equivalently (`eq_of_act`, `CentralIdempotentProperties.lean:30–33`), $x = y$ in $\mathbb C[\Gamma]$ whenever $W.\rho.\mathrm{asAlgebraHom}(x) = W.\rho.\mathrm{asAlgebraHom}(y)$ for every simple $W \in \mathrm{FDRep}\,\mathbb C\,\Gamma$.*
2. *(`zIdemFacts`, `CentralIdempotentProperties.lean:35–67`; `central_idempotent_properties`, `CentralIdempotentPropertiesStatement.lean:6`; `zIdemIdemCentral_holds` and `zIdemOrthogonal_holds`, `IsoIffIntertwiningHolds.lean:51–56`.) All four clauses of `St.ZIdemFacts` (Definition 13.11(3)) hold for $\Gamma$. In particular, for any simple $\tau, \sigma \in \mathrm{FDRep}\,\mathbb C\,\Gamma$ satisfying the exact non-isomorphism precondition `¬ Nonempty (τ ≅ σ)`,*
   $$\mathrm{zIdem}(\tau) \cdot \mathrm{zIdem}(\sigma) = 0 \qquad \text{in }\mathbb C[\Gamma].$$

*Proof.* **(1)** View $A := \mathbb C[\Gamma]$ as a left module over itself. Because $\mathbb C$ has characteristic zero, $(\lvert\Gamma\rvert : \mathbb C) \neq 0$ is invertible in $\mathbb C$, so Mathlib's Maschke theorem (`MonoidAlgebra.Submodule.instIsSemisimpleModule`, `Mathlib/RepresentationTheory/Maschke.lean:168`, which averages any $\mathbb C$-linear projection onto a $\mathbb C[\Gamma]$-submodule $N$ into a $\mathbb C[\Gamma]$-equivariant complement via `equivariantProjection`, `:115–166`) equips $A$ with `IsSemisimpleModule A A`, meaning that $A = \top$ equals the supremum of its simple left $A$-submodules (`IsSemisimpleModule.sSup_simples_eq_top`, `Mathlib/RingTheory/SimpleModule/Basic.lean:351–353`).

For any left ideal $N : \mathrm{Submodule}\,A\,A$, `leftRep N` (`SeparableIrreducible.lean:13–29`) equips the underlying $\mathbb C$-subspace $N_0 := N.\mathrm{restrictScalars}\,\mathbb C$ (finite-dimensional over $\mathbb C$ as a subspace of $\mathbb C[\Gamma] \cong \mathbb C^{\lvert\Gamma\rvert}$, `:37–39`) with the left $\Gamma$-action $\gamma \cdot \langle n, hn\rangle := \langle \mathrm{single}\,\gamma\,1 \cdot n, \dots\rangle$, and `asAlgebraHom_leftRep` (`:30–35`) checks by `MonoidAlgebra.induction_on` that for every $a \in A$ and $n \in N$, $((\mathrm{leftRep}\,N).\mathrm{asAlgebraHom}\,a)\langle n, hn\rangle = \langle a \cdot n, N.\mathrm{smul\_mem}\,a\,hn\rangle$. Moreover, if `IsSimpleOrder N` holds in `Submodule A A`, then `isIrr_leftRep` (`:41–64`) shows `IsIrr (leftRep N)`: $N_0$ is `Nontrivial` because $N \neq \bot$ (`:44–50`), and any $\Gamma$-invariant $\mathbb C$-subspace $U \le N_0$ is closed under left multiplication by every $a \in A$ (`MonoidAlgebra.induction_on`, `:53–58`), lifting to an $A$-submodule $U' \le N \le A$; simplicity of $N$ forces $U' = \bot$ or $U' = N$, hence $U = \bot \lor U = \top$ (`:59–64`). By Lemma 13.57(2), $W_N := \mathrm{FDRep.of}(\mathrm{leftRep}\,N)$ is therefore `CategoryTheory.Simple` (`:82`).

Now let $x \in A$ annihilate every simple $W \in \mathrm{FDRep}\,\mathbb C\,\Gamma$. Define the right-annihilator submodule (`:71–78`)
$$J := \{n \in A : \forall\,a \in A,\; x \cdot (a \cdot n) = 0\} \in \mathrm{Submodule}\,A\,A.$$
For every simple left ideal $N \le_A A$ and every $n \in N$, $a \in A$, we have $a \cdot n \in N$, so applying the hypothesis to the simple object $W_N$ at $\langle a \cdot n, \dots\rangle$ via `asAlgebraHom_leftRep` gives $x \cdot (a \cdot n) = 0$, i.e. $N \le J$ (`:79–88`). Taking the `sSup` over all simple left ideals $N$ via `IsSemisimpleModule.sSup_simples_eq_top` yields $\top \le J$ (`:89–91`). In particular $1_A \in J$, so evaluating at $a = 1_A$ gives $x = x \cdot (1_A \cdot 1_A) = 0$ (`:92–94`). Applying `sepIrr` to $x - y$ immediately yields `eq_of_act` (`CentralIdempotentProperties.lean:30–33`).

**(2)** In `CentralIdempotentProperties.lean:35–67`, Lemma 13.58(3) (`zIdem_act`) and `eq_of_act` prove all four clauses of `ZIdemFacts` in rapid succession because $\varphi_W := W.\rho.\mathrm{asAlgebraHom} : \mathbb C[\Gamma] \to_{\mathbb C} \operatorname{End}_{\mathbb C}(W)$ is a $\mathbb C$-algebra homomorphism (`map_mul`, `map_one`, `map_sum`):
- *Idempotence (`:38–42`):* On every simple $W$, $\varphi_W(\mathrm{zIdem}(\tau)^2) = \varphi_W(\mathrm{zIdem}(\tau))^2$, which equals $1_W^2 = 1_W$ if $\tau \cong W$ and $0^2 = 0$ if $\tau \not\cong W$, matching $\varphi_W(\mathrm{zIdem}(\tau))$ in both cases (`split_ifs`).
- *Centrality (`:43–49`):* On every simple $W$ and $x \in \mathbb C[\Gamma]$, $\varphi_W(\mathrm{zIdem}(\tau)x) = \varphi_W(\mathrm{zIdem}(\tau))\varphi_W(x)$ and $\varphi_W(x\,\mathrm{zIdem}(\tau)) = \varphi_W(x)\varphi_W(\mathrm{zIdem}(\tau))$ both equal $\varphi_W(x)$ when $\tau \cong W$ ($1_W \circ \varphi_W(x) = \varphi_W(x) \circ 1_W$) and both equal $0$ when $\tau \not\cong W$.
- *Orthogonality (`:51–58`):* Let $\tau, \sigma$ be simple with `h : ¬ Nonempty (τ ≅ σ)`. For **any** simple $W$, it is impossible that both $\tau \cong W$ and $\sigma \cong W$ (otherwise transitivity `iτ.trans iσ.symm` constructs an isomorphism $\tau \cong \sigma$, contradicting `h` at `:57`!). Therefore at least one of $\varphi_W(\mathrm{zIdem}(\tau)), \varphi_W(\mathrm{zIdem}(\sigma))$ is $0$, so $\varphi_W(\mathrm{zIdem}(\tau)\cdot\mathrm{zIdem}(\sigma)) = 0 = \varphi_W(0)$ for every simple $W$, whence `eq_of_act` gives $\mathrm{zIdem}(\tau)\cdot\mathrm{zIdem}(\sigma) = 0$.
- *Action (`:60`) and completeness (`:61–67`):* Clause `2.2.1` is `zIdem_act` itself. Given a complete irredundant family $(V_i)_{i \in \iota}$ of simple objects and any simple $W$, unpack $i_0 \in \iota$ with $W \cong V_{i_0}$; irredundancy forces $W \not\cong V_j$ for every $j \neq i_0$ (`:66`), so $\varphi_W(\sum_{i \in \iota}\mathrm{zIdem}(V_i)) = \sum_{i \in \iota}\varphi_W(\mathrm{zIdem}(V_i)) = 1_W = \varphi_W(1_{\mathbb C[\Gamma]})$, and `eq_of_act` yields $\sum_{i \in \iota}\mathrm{zIdem}(V_i) = 1_{\mathbb C[\Gamma]}$. $\square$

**Theorem 13.60 (Module isomorphism from shared cuspidal labels `iso_of_label`, discharge of **(U4)**, and exact return to `PM.greenCuspidal` and `LabelMap`).** [Lean, read] *Let $K$ be a finite field, $C : \mathrm{LabelConv}\,K$, $d \ge 1$, and $\Gamma := \mathrm{GL}(\mathrm{Fin}\,d, K)$, inheriting **(U2)** `GlobalTheory.CuspGL.cuspElliptic_statement` (§13.4.13, Theorem 13.46(B)) and **(U1)** `GlobalTheory.CuspFormula.exists_regular` (§13.4.14, Theorem 13.54) together with the representation-level existence and uniqueness supplies read in §13.4.12 (`exists_cuspidal_label`, `hasCuspLabel_unique`, `finrank_of_simple_cuspidal`).*

- **(A) Shared cuspidal label implies module isomorphism (`LabelMapNonempty.iso_of_label`, `LabelMapNonempty.lean:83–121`).** *Let $\tau, \tau' \in \mathrm{FDRep}\,\mathbb C\,\Gamma$ be simple (`hs : Simple τ`, `hs' : Simple τ'`) and cuspidal (`hc : IsCuspidal τ`, `hc' : IsCuspidal τ'`), and suppose both satisfy `HasCuspLabel C τ P` and `HasCuspLabel C τ' P` for the same polynomial $P \in K[X]$. Then `Nonempty (τ ≅ τ')` holds; equivalently, under the contrapositive precondition `¬ Nonempty (τ ≅ τ')`, $\tau$ and $\tau'$ cannot share a cuspidal polynomial label. Interface **(U4)** of Tables 13.4.12–13.4.14 is thereby discharged to conditional `R3 [Lean, read]`.*
- **(B) Parametrization and label map.** With the inherited root-sum realization, norm, primitivity and elliptic evaluation, the identity-value formula, and Lemma 13.39, `GreenAll.cuspParam_all C` proves `CuspParam K C`. It gives a unique full label and the degree for each simple cuspidal module ($h_A$), a simple cuspidal realization for each legal label ($h_B$), and an isomorphism for two simple cuspidal modules with the same full label ($h_C$). The realization consumes **(U3)**. The map `GreenAll.greenLab C` satisfies Definition 13.11(4). Its field proofs use already cuspidal modules, with $h_A$ for the label and $h_C$ for the isomorphism.
- **(C) The character family.** For $K=\mathbb F_g$ with $g$ prime and $C=\mathrm{conv}(L)$ for any `LabelDatum g`, the family chosen from $h_B$ satisfies all three laws of Theorem 13.40(B). Existence uses the forward averaging implication and the full label, and degree uses $h_A$. Injectivity uses the uniqueness in $h_A$ after transporting the full label across character equality. Exhaustion uses **(U3)** to recover module cuspidality, $h_A$ to find the label, and $h_C$ to identify the module with the chosen realization.

*Proof.* **Part (A) (`LabelMapNonempty.lean:83–121`).** Lines `:86–106` establish global character equality `heq : τ.character = τ'.character` from `h : HasCuspLabel C τ P`, `h' : HasCuspLabel C τ' P`, and **(U2)** `GlobalTheory.CuspGL.cuspElliptic_statement` (`:94`), as already read in Theorem 13.46(C)(1). Now follow lines `:107–120` step by step:
1. Introduce `by_contra hn` (`:107`), where `hn : ¬ Nonempty (τ ≅ τ')`.
2. Call `h1 := zIdemOrthogonal_holds _ τ τ' hs hs' hn` (`:108`, Lemma 13.59(2)), giving `h1 : zIdem τ * zIdem τ' = 0` in $\mathbb C[\Gamma]$.
3. Evaluate the character equality at the identity and rewrite by `FDRep.char_one` to obtain equality of the dimensions as complex coefficients (`hd1`, `LabelMapNonempty.lean:109–111`).
4. Unfold `zIdem`. The equality of the complex dimension coefficients and the equality of the traces at every $\gamma^{-1}$ give coefficientwise equality of the two idempotents (`:112–115`).
5. Rewrite `← hz` and `(zIdemIdemCentral_holds _ τ hs).1` (`zIdem τ * zIdem τ = zIdem τ`, Lemma 13.59(2)) inside `h1`, reducing `h1` to `zIdem τ = 0` (`:116`).
6. Invoke `h2 := GlobalTheory.T.central_idempotent_properties.2.2.1 _ τ τ hs hs ⟨Iso.refl _⟩` (`:117`, Lemma 13.58(3) at the reflexive isomorphism `Iso.refl τ`), giving `τ.ρ.asAlgebraHom (zIdem τ) = 1` in $\operatorname{End}_{\mathbb C}(\tau)$. Rewriting `h1` (`zIdem τ = 0`) and `map_zero` turns `h2` into `(0 : Module.End ℂ τ) = 1` (`:118`).
7. By Lemma 13.57(2) (`isIrr_of_simple τ`, `IsoIffIntertwiningHolds.lean:49`), simplicity `hs` gives `Nontrivial τ` (`:119`), on which $\operatorname{End}_{\mathbb C}(\tau)$ is nontrivial ($0(v) = 0 \neq v = 1(v)$ for $v \neq 0$), so `zero_ne_one h2` closes the contradiction (`:120`).

**Part (B).** The tuple in `LabelMapNonempty.lean:122–126` gives $h_A$ from `exists_label`, `cuspidal_label_unique`, and `finrank_of_simple_cuspidal`. Both existence for a given module and the degree calculation use **(U1)**. For $h_B$, line 126 calls `GlobalTheory.T.exists_cuspidal_with_label`, which delegates to `exists_cuspidal_label`. That producer first realizes the signed root-sum character and uses its norm for simplicity. At `ExistsCuspidalWithLabel.lean:94–104`, primitivity gives all the standard radical-sum zeros by Lemma 13.65 and the sign preserves them. The wrapper `GlobalTheory.T.cuspidal_of_unipotent_sums_vanish` applies **(U3)** from [§13.4.16](#13416-cuspidality-from-unipotent-radical-sums). Elliptic evaluation finishes the full label. The isomorphism clause $h_C$ is Part (A).

`GreenAll.greenLab` supplies the whole tuple to `PendTie.greenO` (`LabelMapNonempty.lean:130–131`). Its polynomial choice uses the full label predicate, with fallback $X$. Transport of the predicate along isomorphisms gives `lab_iso`. From the witness given by $h_A$, `lab_spec` keeps only the four polynomial conditions. For `lab_inj`, the proof takes the full witnesses for both modules, rewrites with the given label equality, and applies $h_C$. For `lab_one`, the determinant condition gives the trace clause for $X-x$, and rank-one cuspidality is vacuous, so uniqueness in $h_A$ gives the chosen polynomial (`PendTie.lean:17–84`).

**Part (C).** Choose $\sigma(P)$ from $h_B$ and write $\tau(P)=\chi_{\sigma(P)}$ on legal labels. The forward average supplies the character-level restriction zeros and $h_A$ supplies the dimension, which is the value at the identity. Character equality transports the elliptic trace clause and label uniqueness in $h_A$ then gives injectivity. For exhaustion, `res_eq_zero_iff` gives all radical-sum zeros for the simple witness $V$. The archive invokes the actual **(U3)** body `CuspIff.isCuspidal_of_sum_char` at `GreenCuspidal.lean:170`. Then $h_A$ finds its label $P$ and $h_C$ compares $V$ with $\sigma(P)$. The proof takes characters of the resulting isomorphism at line 301. $\square$

| Conclusion | Input | Call site |
|---|---|---|
| Simple cuspidal realization of a legal label | Regular root-sum realization, primitivity, **(U3)**, elliptic evaluation | `LabelMapNonempty.lean:126`, `ExistsCuspidalWithLabel.lean:76–134` |
| Label and degree of a given simple cuspidal module | **(U1)**, elliptic evaluation, label uniqueness, identity value | `LabelMapNonempty.lean:18–81,122–125`, `CuspidalParametrization.lean:50–71` |
| Isomorphism from a shared full label | **(U2)** then **(U4)** | `LabelMapNonempty.lean:83–120` |
| Chosen characters satisfy existence and degree | $h_B$, forward averaging, elliptic trace conversion, degree in $h_A$ | `GreenCuspidal.lean:146–166,222–256,272–285` |
| Chosen characters distinguish legal labels | Transport of the trace clause, uniqueness in $h_A$ | `GreenCuspidal.lean:258–266,286–290` |
| Every cuspidal character occurs | All standard sums and **(U3)**, then $h_A$ and $h_C$ | `GreenCuspidal.lean:168–173,291–301` |
| Chosen polynomials classify given simple cuspidal modules up to isomorphism | $h_A$ for witnesses, $h_C$ for the isomorphism | `PendTie.lean:70–84` |

The published Examples 13.61–13.62 show both directions of the Levi-identity bridge. The sign line over $\mathbb F_2$ has radical traces $(1,-1)$ and the pair-partition plane over $\mathbb F_3$ has $(2,-1,-1)$. In each case the zero sum gives zero coinvariants by **(U3)**. The companion simple modules have traces $(2,0)$ and $(3,0,0)$, yielding a one-dimensional fixed space in each case. The $35$-dimensional induced module over $\mathbb F_2$ in [§13.4.16](#13416-cuspidality-from-unipotent-radical-sums) has sums $0,32,0$ for the cuts $1+3$, $2+2$, and $3+1$. Its middle fixed space has dimension $32/16=2$. It exhibits the need for the full family of cuts in the realization and exhaustion implications. The isomorphism step uses the full elliptic labels as in Part (A).

---

#### Remarks

1. *Comparison with Serre (`[SerreLinearReps]`, §§2.5–2.6 and §§6.1–6.3).* In Jean-Pierre Serre's *Linear Representations of Finite Groups* (`[SerreLinearReps]`, GTM 42, 1977), §2.6 Theorem 8 (printed pp. 21–22) constructs the canonical projection onto the $W_i$-isotypic component of an arbitrary complex representation $(V, \rho)$ as $p_i = \frac{n_i}{g}\sum_{t \in G}\chi_i(t)^*\rho(t)$ ($n_i = \dim W_i$, $g = \lvert G\rvert$, using $\chi_i(t)^* = \chi_i(t^{-1})$ from §2.1 Proposition 1), and §6.2 Propositions 10–11 (pp. 48–49) together with §6.3 Propositions 12–13 and Exercise 6.4 (p. 50) interpret $\mathbb C[G] \xrightarrow{\sim} \prod_i \operatorname{End}_{\mathbb C}(W_i)$ via Artin–Wedderburn: the center $Z(\mathbb C[G])$ has dimension equal to the number $h$ of conjugacy classes, the algebra homomorphisms $\omega_i : Z(\mathbb C[G]) \to \mathbb C$ of §6.3 Proposition 12 (p. 50) send each class sum $\mathbf C_X$ to the homothety scalar $\omega_i(\mathbf C_X) = \frac{\lvert C_X\rvert}{n_i}\chi_i(X)$ (matching Lemma 13.58(1) and Examples 13.55–13.56), and the primitive central idempotents $p_i = \frac{n_i}{g}\sum_{s \in G}\chi_i(s^{-1})\,s$ of §6.3 Exercise 6.4 (p. 50; precisely our `zIdem`) form a basis of $Z(\mathbb C[G])$ satisfying $p_i^2 = p_i$, $p_i p_j = 0$ ($i \neq j$), $\sum_i p_i = 1$, and $\omega_i(p_j) = \delta_{i j}$. Notice how the archive bypasses constructing the full Artin–Wedderburn product isomorphism $\mathbb C[\Gamma] \simeq \prod_i \mathrm{Mat}_{n_i}(\mathbb C)$: `eq_of_act` (`CentralIdempotentProperties.lean:30–33`) needs **only** the injectivity half $\bigcap_W \ker\varphi_W = 0$ (`sepIrr`, proved in 29 lines from Maschke's `sSup_simples_eq_top`), which suffices to lift $\varphi_W(\mathrm{zIdem}(\tau)\mathrm{zIdem}(\sigma)) = 0$ directly to $\mathbb C[\Gamma]$!
2. *Two formal routes to `zIdem` multiplication inside the archive: Maschke faithfulness vs. direct character convolution.* Besides `CentralIdempotentProperties.lean` (which lies on the active import chain of `LabelMapNonempty.lean`), the archive contains a second, purely combinatorial proof in `IRRCentralIdempotent.lean:61–168` and `IRRCentralIdemOrthogonal.lean:5–28` (alongside a matrix-representation counterpart in `CentralIdempotentIrreducibleCharacterProps.lean:12–91` and `SimpleRepCentralIdempotentMulEqZeroOfNe.lean:65–74`). There, `sum_of_mul_sum_of` (`:71–83`) expands $(\sum_g f_1(g)g)(\sum_h f_2(h)h) = \sum_x (\sum_g f_1(g)f_2(g^{-1}x))x$ in $\mathbb C[\Gamma]$; `conv_char` (`:61–70`) evaluates the character convolution $\sum_{g \in \Gamma}\chi_\tau(g^{-1})\chi_\sigma((g^{-1}x)^{-1})$ by applying `centralIdemAct` to the operator $\sigma(\mathrm{centralIdem}(\tau))\circ\sigma(x^{-1})$ and taking traces, giving $\frac{\lvert\Gamma\rvert}{\dim\tau}\chi_\tau(x^{-1})$ if $\tau \cong \sigma$ and $0$ otherwise; and `centralIdem_mul` (`:85–123`) obtains $\mathrm{centralIdem}(\tau)^2 = \mathrm{centralIdem}(\tau)$ and $\mathrm{centralIdem}(\tau)\mathrm{centralIdem}(\sigma) = 0$ **without invoking Maschke's theorem or `sepIrr` at all**! Why then did `CentralIdempotentProperties.lean` still bring in `sepIrr`? Because `St.ZIdemFacts` also bundles **completeness** $\sum_{i \in \iota} \mathrm{zIdem}(V_i) = 1_{\mathbb C[\Gamma]}$ (Clause `2.2.2`, `:61–67`): pairwise convolution alone cannot exclude a hypothetical phantom ideal in $\mathbb C[\Gamma]$ annihilated by all simple modules, whereas `sepIrr` kills that possibility in one stroke.
3. *Where each field and normalization hypothesis enters — four sharp failure modes.* Tracking the exact lines of Lemmas 13.58–13.59 and Theorem 13.60(A) shows that none of the four ingredients of $\mathrm{zIdem}(\tau) = \sum_\gamma \frac{\dim_{\mathbb C}\tau}{\lvert\Gamma\rvert}\chi_\tau(\gamma^{-1})\gamma$ over $\mathbb C$ is redundant (`verify_zidem_supply.py`):
   - *(i) Characteristic not dividing $\lvert\Gamma\rvert$ (`Invertible (Nat.card Γ : k)`):* Needed both to form `GroupAlgebra.average` (`Invariants.lean:36`) and to make $k[\Gamma]$ semisimple in Maschke's theorem (`Maschke.lean:115, 168`). Over $k = \mathbb F_2$ on $C_2 = \{1, s\}$, $\lvert C_2\rvert = 2 = 0$ in $\mathbb F_2$, the only simple $\mathbb F_2[C_2]$-module is the trivial $1$-dimensional module, and $x = 1 + s \in \mathbb F_2[C_2]$ is nonzero yet acts as $1 + 1 = 0$ on every simple module and satisfies $(1 + s)^2 = 0$ (`SepIrr` fails on the Jacobson radical!).
   - *(ii) Algebraic closure (`IsAlgClosed ℂ`):* Needed both in `schur_scalar` (`Module.End.exists_eigenvalue`, `IRRCentralIdempotent.lean:48`) and in Schur's dimension-one endomorphism lemma $\dim_k \mathrm{IntertwiningMap}\,\sigma\,\sigma = 1$ (`Irreducible.lean:74–85`). Over $k = \mathbb R$ on $C_3 = \{1, t, t^2\}$, the $2$-dimensional rotation representation $V$ is irreducible over $\mathbb R$ with $\chi_V = (2, -1, -1)$ and $\operatorname{End}_{\mathbb R[C_3]}(V) \cong \mathbb C$ of $\mathbb R$-dimension $2$; the naive formula $e_{\mathbb R} := \frac{\dim_{\mathbb R}V}{\lvert C_3\rvert}\sum_g \chi_V(g^{-1})g = \frac{2}{3}(2\cdot 1 - t - t^2)$ gives $e_{\mathbb R}^2 = 2 e_{\mathbb R} \neq e_{\mathbb R}$ (over non-split fields the denominator must be $\lvert\Gamma\rvert\dim_k\operatorname{End}_{k[\Gamma]}(V)$, and as Example 13.56(4b) showed on $\mathrm{GL}_2(\mathbb F_3)$, working over $\mathbb Q$ merges $\tau_{P_1}$ and $\tau_{P_2}$ into $e_{\mathrm{cusp},-}$).
   - *(iii) Dimension coefficients.* `centralIdemAct` cancels a nonzero dimension coefficient in the Schur average. In `iso_of_label` the coefficients are equal directly by evaluating equal characters at the identity, and the proof rewrites by that equality in the group algebra.
   - *(iv) The factor $\dim_{\mathbb C}\tau$ and the inverse $\gamma^{-1}$:* Dropping $\dim_{\mathbb C}\tau$ scales $e_\tau$ by $(\dim\tau)^{-1}$, breaking idempotence whenever $\dim\tau > 1$ (Example 13.55(4c)); dropping $\gamma^{-1}$ conjugates $e_\tau$ to $e_{\tau^\vee}$, projecting onto the contragredient module $\tau^\vee$ and annihilating $\tau$ whenever $\chi_\tau$ is non-real (Example 13.56(4c)).
4. *The idempotent argument in `PendTie`.* The passage from equality of idempotents to a contradiction also occurs in `LzTieC.rep_inj` and `eSerO_eq_sum`. These proofs consume the abstract fields `L.idem_orth`, `L.idem_idem`, and `L.idem_ne` of the input data (`PendTie.lean:179–185,250–258`). The concrete call to `zIdemOrthogonal_holds` for a shared cuspidal label is in `LabelMapNonempty.lean:108`.
5. *Scope of the production readings.* **(U3)** uses the real wrapper on the label-realization path and its body on the character-exhaustion path. Both consume the criterion in [§13.4.16](#13416-cuspidality-from-unipotent-radical-sums). The separate wrapper `GlobalTheory.T.harish_chandra_character` delegates to `FinGLChar.hcChar` (`HarishChandraCharacterStatement.lean:6–7`, `HarishChandraCharacter.lean:26–92`). Its outputs are the induced character identity and parabolic class invariance of the block character product. The restriction-at-identity bridge of `green` is `res_eq_zero_iff` (`GreenCuspidal.lean:146–156`). The downstream Mackey and Whittaker inputs are at statement level in this subsection, with subsequent local readings in §§13.4.17–20. The series-uniqueness input still requires $5\le g$. The deeper suppliers and the inertial-type path through `FinCusp` and `lblOf_holds` retain the levels specified in their respective subsections. Kernel replay is [Open].

**Table 13.4.15 (source-to-text map for §13.4.15; full per-file byte SHA-256s in `SOURCE-MAP.md`).** Paths are relative to `lean/` in the pinned archive (`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`); `FTHC/` denotes `src/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/`, `BD/` denotes `src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/`, and `CI/` denotes `src/Formalism/PadicSubsetSums/CentralIdempotents/`.

| Reading / tag | Declaration(s) | Archive or Mathlib path and lines | Role in §13.4.15 |
|---|---|---|---|
| Definitions / `[Lean, read]` | `IsIrr`, `zIdem`, `centralIdem`, `zIdem_eq_centralIdem`; `SimpleIffIrr`, `SchurScalar`, `CentralIdemAct`, `SepIrr`, `ZIdemFacts`; `IsCuspidal`, `zIdem`, `CuspParam`; `LabelMap` (`lab_spec`, `lab_inj`); `RepIso` | `FTHC/FiniteDimensionalHcSpace.lean:15–27`; `FTHC/SupportExistsAll.lean:12–35`; `CI/IsConstituent.lean:42, 130–132, 183–195`; `CI/GaloisConjCentralIdempotent.lean:25–43`; `CI/HCDisjointO.lean:11–12` | Definition 13.11 |
| R3 / `[Lean, read]` | `nonempty_iso_iff_intertwiner`, `simple_iff_isIrr`, `simpleIffIrr` (+ wrapper); `nonempty_iso_iff_equiv`; `basicsLin`, `basicsMk`, `basicsRes`, `basicsIncl`, `basics_mono_of_inj`, `basics_inj_of_mono`, `simple_irreducible`; `isIrreducible_of`; `isIrr_of_simple` | `BD/SimpleIffIrreducible.lean:11–121`; `BD/SimpleIffIrreducibleStatement.lean:6`; `BD/CentralIdempotentProperties.lean:13–20`; `src/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HarishChandraLabels/Basics.lean:14–138`; `src/Formalism/PadicSubsetSums/StableGradedCounts/IRRCentralIdempotent.lean:11–25`; `FTHC/IntertwiningIsomorphisms/IsoIffIntertwiningHolds.lean:49` | Lemma 13.57 |
| R3 / `[Lean, read]` | `schur_scalar`; `asAlgebraHom_centralIdem`, `centralIdemAct`; `zIdem_act`; parallel convolution route `conv_char`, `sum_of_mul_sum_of`, `centralIdem_mul`, `central_idempotent_holds`, `central_idempotents_orthogonal` | `src/Formalism/PadicSubsetSums/StableGradedCounts/IRRCentralIdempotent.lean:27–168`; `…/IRRCentralIdemOrthogonal.lean:5–28`; `BD/CentralIdempotentAction.lean:9–65`; `BD/CentralIdempotentProperties.lean:22–29` | Lemma 13.58 & Remark 2 |
| R3 / `[Lean, read]` | `leftRep`, `leftRep_apply`, `asAlgebraHom_leftRep`, `finiteDimensional_leftIdeal`, `isIrr_leftRep`, `sepIrr` (+ wrapper); `eq_of_act`, `zIdemFacts` (+ wrapper `central_idempotent_properties`); `zIdemIdemCentral_holds`, `zIdemOrthogonal_holds` | `BD/SeparableIrreducible.lean:13–94`; `BD/SeparableIrreducibleStatement.lean:6`; `BD/CentralIdempotentProperties.lean:30–67`; `BD/CentralIdempotentPropertiesStatement.lean:6`; `FTHC/IntertwiningIsomorphisms/IsoIffIntertwiningHolds.lean:51–56` | Lemma 13.59 |
| R3 / `[Lean, read]` | `iso_of_label`, `cuspParam_all`, `greenLab`; `pickPoly`, `pickPoly_spec`, `greenO` (`lab_spec`, `lab_inj`), `LzTieC.rep_inj`, `eSerO_eq_sum`; `GreenCuspidal.green`, `greenCuspidal`, `PM.greenCuspidal` | `FTHC/LabelMapNonempty.lean:83–132`; `src/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean:17–85, 125–280`; `FTHC/GreenCuspLabels/GreenCuspidal.lean:268–304`; `src/Development/WeilBound/CoreStatements/StandardPublishedResults/StandardTheoremStatements/HarishChandraModules.lean:12–13` | Theorem 13.60 & Remark 4 |
| `[Lean, read]` (Mathlib, pin `0df444a`) | `char_one`, `char_conj`, `char_linHom`, `card_inv_mul_sum_char_eq_finrank`, `card_inv_mul_sum_char_mul_char_eq_finrank`, `Representation.char_orthonormal`, `FDRep.char_one`, `FDRep.char_iso`; `GroupAlgebra.average`, `invariantsEquivIntertwiningMap`; `bijective_or_eq_zero`, `algebraMap_intertwiningMap_bijective_of_isAlgClosed`, `finrank_intertwiningMap_self`; `equivariantProjection`, `instIsSemisimpleModule`; `IsSemisimpleModule.sSup_simples_eq_top`; `Module.End.exists_eigenvalue` | `Mathlib/RepresentationTheory/Character.lean:64, 90, 98–143, 163, 172`; `Mathlib/RepresentationTheory/Invariants.lean:36, 107`; `Mathlib/RepresentationTheory/Irreducible.lean:64–85`; `Mathlib/RepresentationTheory/Maschke.lean:115, 168`; `Mathlib/RingTheory/SimpleModule/Basic.lean:351–353`; `Mathlib/LinearAlgebra/Eigenspace/Triangularizable.lean:63` | Lemmas 13.58–13.59 & Theorem 13.60 |
| Inherited `R3` | **(U1)** `CuspFormula.exists_regular` + `exists_label` (§13.4.14); **(U2)** `CuspGL.cuspElliptic_statement` (§13.4.13); `exists_cuspidal_label`, `hasCuspLabel_unique`, `finrank_of_simple_cuspidal` (§13.4.12) | Sections 13.4.12–13.4.14 | Cited without re-proof |
| Inherited conditional R3 / `[Lean, read]` | **(U3)** wrapper and `CuspIff.isCuspidal_of_sum_char` | `BD/CuspidalOfUnipotentSumsVanishStatement.lean:8–12`; `BD/CuspidalOfUnipotentSumsVanish.lean:94–177`; calls at `BD/ExistsCuspidalWithLabel.lean:94` and `FTHC/GreenCuspLabels/GreenCuspidal.lean:170` | [§13.4.16](#13416-cuspidality-from-unipotent-radical-sums) and Theorem 13.60(B)–(C) |
| Statement level / `[Lean]` | Mackey/Whittaker `mackey_cuspidal`, `ip_hcL_cusp`, `wh_cusp_eq_one`, `wh_hcT`, `hc_degree`; `harishChandraSeriesLabel_exists_unique_GLn` ($5 \le g$) | `FTHC/IntertwiningIsomorphisms/IsoIffIntertwiningHolds.lean:73`; `ProdFactorsOfMonic.lean:44,72,128,146`; `AdmissibleLabelWeightsOfGreenCuspidalParametrisa.lean:239` | Scope here. §§13.4.17–20 document subsequent readings. |
| Our check | `verify_zidem_supply.py` (`06ff02a2…54da`): 20,516 exact assertions covering all 32 archive files, complete $\mathrm{GL}_2(\mathbb F_2)$ and $\mathrm{GL}_2(\mathbb F_3)$ class/character/idempotent tables and negative controls over $\mathbb Q(\zeta_3)$ and $\mathbb Q(\zeta_8)$, $\mathbb R[C_3]$ / $\mathbb F_2[C_2]$ field failures, and §13.4.13's `sep_numerical_ineq` | Run certificate (`sources/SOURCES.md`, Part I §7) | Exact computational check (not a Lean kernel check) |

### 13.4.15.1 Polynomial labels, central characters, and their projectors

#### Motivation

A polynomial, a character function, a central character, and a central idempotent are four different objects. The first labels a simple cuspidal module; the second records its traces; the third records scalar actions of the group-algebra center; the fourth is an element of that center. Keeping their types explicit resolves the convention-rechoice step in Theorem 13.40(C)(2) and the comparison with Serre in Remark 1 above. We use the established parametrization, not a new proof of Green's theorem.

#### Two examples

In Example 13.55, $G=\mathrm{GL}_2(\mathbb F_2)$ has class sums $C_1,C_u,C_y$ of sizes $1,3,2$. The sign module $E$ has character values $(1,-1,1)$, central-character values $\omega_E(C_1,C_u,C_y)=(1,-3,2)$, and central idempotent $p_E=(C_1-C_u+C_y)/6$. These are respectively a function on $G$, a homomorphism on $Z(\mathbb C[G])$, and an element of $\mathbb C[G]$. The Steinberg module has $\omega_{\mathrm{St}}(C_1,C_u,C_y)=(1,0,-1)$; hence $\omega_E(p_E)=1$ and $\omega_{\mathrm{St}}(p_E)=0$. The polynomial $X^2+X+1$ labels the cuspidal $E$, not the scalar $-3$ or the element $p_E$. The common principal-series label of the trivial and Steinberg modules does not contradict `lab_inj`: its hypotheses require cuspidality.

Example 13.56 makes the inverse in the projector formula visible. Over $\mathbb F_3$, let $P_1=X^2+X+2$ and $P_2=X^2+2X+2$, with the convention and class representatives $y_1,y_2$ fixed there. Put $a=i\sqrt2$, so $a^2=-2$. The simple cuspidals $V_1,V_2$ have character values $(-a,a)$ and $(a,-a)$ on $(y_1,y_2)$, while inversion exchanges these classes. Their central characters take values $(-3a,3a)$ and $(3a,-3a)$ on the corresponding class sums. Thus

$p_{V_1}=(2C_I-2C_{-I}-C_u+C_{-u}+aC_{y_1}-aC_{y_2})/24$.

The evaluations are $\omega_{V_1}(p_{V_1})=(12+6+6)/24=1$ and $\omega_{V_2}(p_{V_1})=(12-6-6)/24=0$. Omitting inversion gives $p_{V_2}$ instead. Both modules have the same character on the group center $\{\pm I\}$, but different characters of the full algebra center. These are the existing low-rank examples, not a classification inferred from finite tests.

#### Definitions and indices

Fix a finite field $K$, a convention $C:\mathrm{LabelConv}\,K$, and $d\ge1$. Set $G_d=\mathrm{GL}_d(K)$. A legal polynomial $P\in K[X]$ is monic irreducible, satisfies $P\ne X$, and has degree $d$. A full witness `HasCuspLabel C V P` adds the regular elliptic trace formula of Definition 13.8; simplicity and cuspidality of $V$ are separate assumptions. The proposition `CuspParam K C` quantifies over every positive $d$ and has three clauses: (A) each simple cuspidal $V$ has a unique full label and dimension $\prod_{r=1}^{d-1}(|K|^r-1)$; (B) each legal $P$ has a simple cuspidal realization; (C) two such modules with the same full label are isomorphic. It has no additional chosen-module argument.

The record `LabelMap K C` has exactly five fields. `lab d V` is a polynomial for every rank and module. `lab_iso` respects isomorphism without a cuspidality assumption. For positive-rank simple cuspidal modules, `lab_spec` gives the four polynomial conditions and `lab_inj` turns equality of labels into an isomorphism. Finally, `lab_one` identifies the rank-one label as $X-x$ under its prescribed generator-power trace hypothesis, with $x\ne0$. In `PendTie.greenO`, `lab` chooses a full label when one exists and defaults to $X$ otherwise. `lab_spec` alone does not assert the full trace clause; the constructor recovers full witnesses from (A) when proving `lab_inj`. There is no `param` field. [Lean, read: `GaloisConjCentralIdempotent.lean:25–36`; `PendTie.lean:17–84`.]

For the next lemma fix one finite group $G$ (in the application, one fixed $G_d$). Choose one simple complex module $W_j$ per isomorphism class, indexed by a finite set $J$, and put $n_j=\dim W_j$. The index $j$ labels all simple $G$-modules, not only cuspidals or polynomial degrees. Write $\chi_j:G\to\mathbb C$ and let $\bar\rho_j:\mathbb C[G]\to\operatorname{End}_{\mathbb C}(W_j)$ be the extended action. Define

$p_j=\mathrm{zIdem}(W_j)=\frac{n_j}{|G|}\sum_{s\in G}\chi_j(s^{-1})s\in Z(\mathbb C[G])$.

The central character $\omega_j:Z(\mathbb C[G])\to\mathbb C$ is characterized by $\bar\rho_j(z)=\omega_j(z)1_{W_j}$. For an arbitrary module $V$, denote the operator $\bar\rho_V(p_j)$ by $\Pi_j^V$. This notation distinguishes Serre's group-algebra element $p_j$ in Exercise 6.4 from the projection operator denoted $p_j$ in his Theorem 8. For a conjugacy class $X$, $\omega_j(C_X)=|X|\chi_j(x)/n_j$, where $x\in X$. A polynomial label indexes this construction only after a simple cuspidal realization at fixed rank and convention has been chosen. Isomorphic realizations give the same character and the same idempotent. [Lean, read: `IsConstituent.lean:130–157`; `CentralIdempotentProperties.lean:22–29`.]

#### Lemma: evaluation and action

For all $j,k\in J$, $\omega_k(p_j)=\delta_{kj}$, and $\bar\rho_k(p_j)=\delta_{kj}1_{W_k}$. Consequently $p_jp_k=\delta_{jk}p_j$ and $\sum_{j\in J}p_j=1$. On any finite-dimensional complex $G$-module $V$, $\Pi_j^V$ is the projection onto its $W_j$-isotypic summand. In particular, neither $\chi_j(x)$ nor $\omega_j(z)$ is a group-algebra idempotent.

Proof. Centrality makes $\bar\rho_k(p_j)$ a scalar operator $\mu1_{W_k}$. Taking its trace gives

$\mu n_k=\frac{n_j}{|G|}\sum_{s\in G}\chi_j(s^{-1})\chi_k(s)$.

Character orthogonality makes the right side zero for nonisomorphic modules and $n_j$ for isomorphic modules. In the latter case $n_j=n_k$; in both cases $n_k\ne0$, so cancellation gives the asserted scalar. This is the actual route of `centralIdemAct`, including dimension cancellation, followed by `zIdem_act`. To deduce the identities in the algebra, apply every simple action to their two sides and use `eq_of_act`. Completeness uses both the absence of repeated isomorphism classes and the exhaustion of all simple modules; a list of cuspidals alone would not suffice. Finally Maschke decomposition expresses $V$ as a direct sum of simple modules, and the scalar action selects exactly the indicated summands. [Lean, read: `CentralIdempotentAction.lean:17–64`; `CentralIdempotentProperties.lean:22–67`. The last formulation is also [Paper], Serre, §2.6 Theorem 8, pp. 21–22; §6.3 Propositions 12–13 and Exercise 6.4, p. 50.]

#### Proposition: the convention-rechoice consumer

Assume the established `Published.GreenCuspidal` assertion. Let $g$ be prime, let $t:\overline{\mathbb F_g}\to\mathbb C$ be multiplicative and injective on nonzero elements, and let $\zeta$ be a norm-compatible generator system (`IsGenSys ζ`). Then `cuspParam_of_green` proves `CuspParam (ZMod g) (convC t ht ζ hζ)`, with the three clauses above. Its proof uses the finite cuspidal bridge and label uniqueness at their existing reading levels; it does not assume a chosen function assigning a module to every polynomial.

Proof. Fix $d\ge1$. Package $t,\zeta$ into `datum t ht ζ hζ` and unpack the Green family as `⟨τ, hτ, -, hall⟩`, explicitly dropping family injectivity. Here $\tau(P)$ is a character function, `hτ` supplies its labeled cuspidal realization and identity value, and `hall` is exhaustion.

For (A), start with a given simple cuspidal $V$. The finite cuspidal bridge gives character-level cuspidality; `hall` supplies a legal $Q$ with $\chi_V=\tau(Q)$. Transport `hτ Q` along this equality and use `hasCuspLabel_iff` to obtain its full label. `LabelUniqueAll.label_eq` gives uniqueness on that same character. Evaluation at the identity gives the dimension formula. These are lines 113–123, not an application of the character-isomorphism lemma.

For (B), start instead with a legal $P$. Unpack the simple module witness inside `hτ P`. The finite cuspidal bridge gives module cuspidality and `hasCuspLabel_iff` gives the full label (lines 124–129).

For (C), let simple cuspidals $V,W$ have the same full label $P$. Exhaustion supplies $Q,Q'$ with $\chi_V=\tau(Q)$ and $\chi_W=\tau(Q')$. Applying label uniqueness on each character gives $P=Q$ and $P=Q'$. Hence $\chi_V=\chi_W$, and only now `nonempty_iso_of_character` gives an isomorphism (lines 130–137, call at 136). This proves the three clauses. The consumers remain `exists_greenLab` and `exists_tame_generators_cuspidal_labelling`, as in Theorem 13.40(C)(2). [Lean, read: `CuspParamOfGreenParametrisation.lean:20–27,70–138`.]

#### Notes on scope and attribution

The different production `LabelMapNonempty.iso_of_label` first uses (U2) to equate characters, hence dimensions and coefficients of their `zIdem` elements. Under a hypothetical nonisomorphism, (U4) makes these equal idempotents orthogonal, so their common value is zero; its identity action on the nonzero simple module is a contradiction (`LabelMapNonempty.lean:83–120`). `PendTie.greenO` then uses (A) and (C) to build the actual five fields. This explains the connection between the two corrections without conflating their proof routes.

All A2 locators use joined archive SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`; the corrected eigenvalue supplier is Mathlib `Mathlib/LinearAlgebra/Eigenspace/Triangularizable.lean:63–66` at `0df444a360eaa60ab8c11dca51a86af692955474`. A2 is the work of Levent Alpöge with Claude. The classical projections and center correspondence are Serre's exposition of finite-group representation theory, not new mathematics here. This book's contribution is the typed exposition and correction, by Hongmin Li with OpenAI GPT assistance, consuming the earlier reconnection and its subsequent review. Local [Lean, read] records source reading, not a fresh Lean kernel run. The established U3/Green proofs and all deeper inputs retain their previous levels; §13.4.16 is unchanged and its independent final review and kernel replay remain [Open]. [Source record](../sources/SOURCES.md#chapter-13--typed-labels-and-central-projectors-local-correction-2026-12-01).


### 13.4.16 Cuspidality from unipotent radical sums

A regular root sum can furnish the character of a simple representation. To use it as a cuspidal character one needs a further test: does any vector survive after passing to coinvariants under the radical of a proper parabolic? Over the complex numbers the trace of a single average gives the dimension of these coinvariants. For finite general linear groups one needs one average for each maximal parabolic type.

#### Examples

**Example 13.61 ($\mathrm{GL}_2(\mathbb F_2)$).** The action on the three nonzero vectors is faithful, and the group has order $(4-1)(4-2)=6$, so it is the full permutation group. The sole standard cut is $1+1$, with radical $\{1,u\}$ for $u=I+E_{12}$. On $e_1,e_2,e_1+e_2$, $u$ fixes the first vector and interchanges the last two. On the sign line the traces are $1,-1$. The sum is zero, and both the fixed space and the coinvariant quotient vanish because $u-1$ acts by $-2$. In the sum-zero plane of the permutation module, the vectors $(2,-1,-1),(0,1,-1)$ give eigenvalues $1,-1$ for $u$. The traces are $2,0$, so the sum is $2$ and the fixed space and quotient both have dimension $1$. The sum-zero plane is simple: any nonzero vector has unequal coordinates, subtracting its transposition gives a nonzero coordinate difference, and all its translates span the plane.

**Example 13.62 ($\mathrm{GL}_2(\mathbb F_3)$).** On the projective line $\infty,0,1,2$ the radical is translation by $t\in\mathbb F_3$. It fixes $\infty$, and nonzero translations cycle the other points. The kernel of the projective action consists of scalars: fixing the coordinate lines forces a diagonal matrix, and fixing the line of $(1,1)$ forces equal diagonal entries. The image has order $(9-1)(9-3)/2=24$, so it is the full permutation group on four letters. On the three pair partitions $\infty 0\mid 12,\ \infty 1\mid 20,\ \infty 2\mid 01$, translation by $1$ is a three-cycle and the permutation swapping $0,1$ is a transposition. The image on partitions is the full group on three letters. The sum-zero plane of this action is simple by the coordinate-difference argument. Subtracting the constant line from the partition permutation module gives traces $2,-1,-1$. The sum is zero. In the full module the invariants are constant and the quotient identifies the three partition basis vectors. The sum-zero plane therefore has zero invariants and zero coinvariants, since the differences span the plane.

On the four-point sum-zero space the traces are $3,0,0$, obtained from $4,1,1$ by subtracting the constant line. The sum is $3$. The fixed line is spanned by $(3,-1,-1,-1)$, and the differences of the three finite-point basis vectors span the two-dimensional subspace killed in the coinvariant quotient. The quotient has dimension $3-2=1$, also given by $3/3$. This representation is simple by the same coordinate-difference argument. Every proper parabolic in either example stabilizes a line, and all lines are conjugate.

#### Definition and averaging lemma

Let $K$ be a finite field of size $q$, $G=\mathrm{GL}_d(K)$, and $(V,\rho)$ a finite-dimensional complex representation with character $\chi$. For $0<a<d$ let $U_a$ consist of the matrices $\begin{pmatrix}I_a&X\\0&I_{d-a}\end{pmatrix}$. These form the radical of the standard parabolic stabilizing the first $a$ coordinates. Multiplication adds $X$, so $|U_a|=q^{a(d-a)}$. Equivalently this is the product of the commuting root subgroups $\{I+tE_{ij}:t\in K\}$ for $i\le a<j$ in one-based indexing. The sum in the test runs over all choices of entries together.

A proper parabolic $P$ is the stabilizer of a flag with at least one nonzero proper intermediate subspace. Its radical $U_P$ acts trivially on each successive quotient. In an adapted basis these are block upper triangular matrices with identity diagonal blocks. The archive uses a surjection $b:\mathrm{Fin}(d)\to\mathrm{Fin}(s)$ onto $s\ge2$ ordered blocks. Its predicate `IsCuspidal` says every vector fixed by the corresponding set `unip K b` is zero. `parab` imposes block upper triangularity on both the matrix and its inverse, and `unip` also requires identity diagonal blocks. [Lean, read] (`IsConstituent.lean:11–14,23–44`).

**Lemma 13.63 (Trace and coinvariants).** For a finite subgroup $U$, the canonical map from the fixed space $V^U$ to the quotient $V_U=V/\langle\rho(u)v-v:u\in U,\ v\in V\rangle$ is an isomorphism and

$$
|U|^{-1}\sum_{u\in U}\chi(u)=\dim_{\mathbb C}V^U=\dim_{\mathbb C}V_U.
$$

*Proof.* Let $A=|U|^{-1}\sum_{u\in U}\rho(u)$. Left multiplication permutes the summands, so $Av$ is fixed, and $A$ acts as the identity on fixed vectors. In the decomposition into image and kernel, its trace is therefore the image dimension. Right multiplication shows that $A$ kills each difference $\rho(u)v-v$. Conversely, $v-Av$ is an average of differences and equals $v$ if $v\in\ker A$. Thus the difference span is exactly the kernel and the natural map from the image to the quotient is an isomorphism. If $U=U_P$, this isomorphism respects the Levi quotient action because $P$ normalizes $U$. $\square$

The direct Lean input `eq_zero_of_sum_char` (`CuspidalOfUnipotentSumsVanish.lean:73–92`) restricts the representation along the subgroup inclusion. It turns the ambient indicator sum into a sum over the subgroup subtype, makes the complex cast of its order invertible, and applies Mathlib's `Representation.card_inv_mul_sum_char_eq_finrank`. The resulting zero finite rank forces the invariant submodule to be bottom. Mathlib obtains the identity by taking the trace of the averaging projection (`RepresentationTheory/Character.lean:102–108` and `Invariants.lean:126–149`). The quotient identification above translates the fixed-vector statement into coinvariants.

#### Criterion and proof

**Theorem 13.64 (Finite general linear cuspidality criterion).** For a finite-dimensional complex representation of $G$ the following are equivalent.

1. $\sum_{u\in U_a}\chi(u)=0$ for every $0<a<d$.
2. $V_{U_P}=0$ for every proper parabolic $P$.
3. $V^{U_P}=0$ for every proper parabolic $P$.

The implication from (1) to (3) is **(U3)**, conditional on the full family of sums. The production interface `GlobalTheory.T.cuspidal_of_unipotent_sums_vanish` is [Lean, read] at R3 (`CuspidalOfUnipotentSumsVanishStatement.lean:8–12`). The other implications use Lemma 13.63. No simplicity hypothesis is needed, and the tests are vacuous for $d\le 1$.

*Proof.* The lemma identifies (2) and (3), and (3) implies (1) by testing the standard maximal parabolics. For the forward implication fix a coordinate block map $b$ and let $S=b^{-1}(0)$. Its size $a$ is positive by surjectivity and strictly less than $d$ because block $1$ is nonempty. Choose a permutation $\sigma$ sending $S$ to the first $a$ coordinates and let $p$ be its permutation matrix. For $x\in p^{-1}U_ap$ the entries off the identity are supported on rows in $S$ and columns outside $S$. These entries lie strictly above the block diagonal. The inverse has the same pattern since the off-diagonal part squares to zero. Thus $p^{-1}U_ap\subseteq\mathrm{unip}(K,b)$. If $v$ is fixed by the latter radical, for $u\in U_a$ one has $\rho(u)\rho(p)v=\rho(p)\rho(p^{-1}up)v=\rho(p)v$. By the $a$-th zero and Lemma 13.63, $\rho(p)v=0$. Applying $\rho(p^{-1})$ gives $v=0$. Any flag becomes a coordinate flag in an adapted basis, which transports the conclusion by conjugation. $\square$

The statement wrapper delegates to `GlobalTheory.CompanionTheory.TyFin.CuspIff.isCuspidal_of_sum_char`. Its file `CuspidalOfUnipotentSumsVanish.lean` constructs the subgroup and proves its membership predicate at `:12–55`. At `:99–123` the first fiber gives $a$, and an equal-cardinality bijection of subtypes extends to the required permutation. At `:124–129` the indicator sum yields vanishing of the standard fixed space. `pm_conj` (`:57–71`) computes the matrix entries after conjugation. Lines `:131–166` prove the inclusion, using inverse closure for the inverse condition in `parab`, and `:167–177` transport the vector and apply the inverse operator.

**Lemma 13.65 (Direct supply from primitivity).** If $\phi$ on the endomorphisms of $K^d$ satisfies `IsPrimitive`, then $\sum_{u\in U_a}\phi(u)=0$ for every $0<a<d$. [Lean, read] (`FinsumUnipotentRadicalEqZeroStatement.lean:7–8` and `FinsumUnipotentRadicalEqZero.lean:10–26`).

*Proof.* For a nonzero proper subspace $D$ the defining condition says $\sum_{N\in\mathfrak n_D}\phi(g+N)=0$ for each endomorphism $g$ preserving $D$, where $\mathfrak n_D$ consists of maps into $D$ that kill $D$. Take $D$ to be the span of the first $a$ coordinates and $g=I$. Then $N$ has only its top right block free and $I+N$ has inverse $I-N$. The map $N\mapsto I+N$ is a bijection onto $U_a$, with inverse $u\mapsto u-I$. In Lean the bijection comes from `exists_standardUnipotentRadical_bijOn_nilradical`. The inequalities rule out bottom and top via dimension, and `finsum_mem_eq_of_bijOn` changes variables. $\square$

#### Return to the label constructions

For a legal polynomial $P$, `exists_cuspidal_label` chooses a root and expresses it as a power of the prescribed generator. Its degree gives regularity of the exponent. The inherited root-sum result gives an actual representation with character $\chi=(-1)^{d-1}\phi$ on invertible matrices, with $\phi$ the invariant-subspace Möbius inverse attached to the additive root-power sum. The norm computation gives simplicity (`ExistsCuspidalWithLabel.lean:63–93`). At `:94–104` the proof obtains primitivity from the inherited Möbius-inverse theorem, applies Lemma 13.65, converts the set sum to an ambient indicator sum, and distributes $(-1)^{d-1}$. Theorem 13.64 then gives cuspidality. The elliptic trace formula for the label is supplied at `:105–134`. The wrapper `GlobalTheory.T.exists_cuspidal_with_label` delegates to this producer, and `GreenAll.cuspParam_all` uses the wrapper as its second component (`ExistsCuspidalWithLabelStatement.lean:8–10`, `LabelMapNonempty.lean:122–126`).

`green` chooses the family from that second component. For each chosen witness, `res_eq_zero_iff` identifies the Levi restriction at the identity with the vanishing of the standard radical sum, after cancelling $q^{-a(d-a)}$. `isCusp_character` proves the vanishing from fixed-vector vanishing (`GreenCuspidal.lean:146–167,272–285`). Injectivity transports the trace clause across a character equality and applies label uniqueness to the chosen witness (`:258–266,286–290`). In exhaustion, `isCuspidal_of_isCusp` converts the input restriction zeros into the standard sums and directly calls the same production body as the U3 wrapper (`:169–175,291–301`). The first parametrization clause gives the label and the third gives the isomorphism used to equate characters. The third clause consumes U4 as in Theorem 13.60(A).

`GreenAll.greenLab` passes the full parametrization to `PendTie.greenO` (`LabelMapNonempty.lean:130–131`). The supplied parametrization includes the U3 realization proof. The individual map field proofs use the first and third clauses on modules already supplied with cuspidality. `lab_spec` retains only the four polynomial conditions. `lab_inj` recovers the full label witnesses and applies the third clause to a common label (`PendTie.lean:70–84`).

#### Failure when a maximal block type is omitted

Take $W=\mathbb F_2^4$ and the sign line $\epsilon$ of $\mathrm{GL}_2(\mathbb F_2)$ from Example 13.61. Induce $\epsilon\otimes\epsilon$ from the stabilizer of a two-plane $S_0$, through its actions on $S_0$ and $W/S_0$. This gives one line over each two-plane $S$, with stabilizer acting on that fiber by the product of the two signs. There are $(15\cdot14)/(3\cdot2)=35$ fibers.

For the radical of a line $L$, an invariant vector must have a component at each orbit representative $S$ fixed by the stabilizer of $S$ in that radical. Write its elements as $I+N$, with image of $N$ contained in $L$ and $N|_L=0$. If $L\subset S$, choose $N$ nonzero on $S/L$. The action is a transvection on $S$ and the identity on the quotient. If $L$ is outside $S$, choose nonzero $N$ killing $S+L$. The action is the identity on $S$ and a transvection on the quotient. Either way a stabilizer element acts by $-1$, killing the invariant component. The cut $a=1$ therefore gives zero. The cut $a=3$ also gives zero: the duality $g\mapsto (g^{-1})^{\mathsf T}$ exchanges lines and hyperplanes and sends each two-plane to its annihilator. It exchanges the two actions on the fibers with their contragredients, leaving their product of signs unchanged. For $a=2$ at $S_0$ the fiber at $S_0$ is fixed pointwise. Thus testing both extreme cuts misses a nonzero coinvariant space. By Maschke every simple summand passes the two extreme tests, and at least one fails at $a=2$. Exact enumeration gives the three unnormalized sums $0,32,0$ for the induced module. The middle radical has order $16$, so the missed coinvariant space has dimension $2$.

#### Remarks

The finite field controls the radical and its order. The averaging and the inference from trace zero to dimension zero take place over $\mathbb C$. A virtual character can cancel fixed dimensions across its summands, so the preceding realization as an actual representation matters. For the classical setting see Gel'fand's treatment of analytic representations in §13.4.13, `[Gelfand1970]`, English translation pp. 13–39. [DOI record](https://doi.org/10.1070/SM1970v012n01ABEH000907)

Archive A2 is pinned at SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The reading covers the local production bodies and consumers cited here. Earlier sections supply the named Möbius-inverse, character realization, and labeling inputs at their recorded reading levels.

The U3 wrapper itself quantifies over a finite field `K`. Its application in the prime-field Green-series chain supplies actual cuspidal characters for the Mackey calculation in §13.4.17 and the Whittaker average in [§13.4.18](#13418-whittaker-averages-and-the-degree-of-a-green-series).

### 13.4.17 Mackey orthogonality for cuspidal induction

Two induced representations can share a constituent only if their inducing data intertwine in some relative position of the two parabolic flags. Two planes in four dimensions, for example, can coincide, meet in a line, or be complementary. For two identical rank-two cuspidal factors, the first and last positions each contribute one. The middle position contributes zero because it detects a proper unipotent radical.

**Cuspidal data.** Let $k$ be a finite field, $V=k^n$ with $n\geq 0$, and $G=\mathrm{GL}(V)$. For a flag $0=F_0\subsetneq F_1\subsetneq\cdots\subsetneq F_r=V$, write $P$ for its stabilizer, $a_i$ for the dimensions of the successive quotients, and $U_P$ for the kernel of the map to $L_F=\prod_i\mathrm{GL}(F_i/F_{i-1})$. Choose an irreducible finite-dimensional complex representation $A_i$ of each factor. It is **cuspidal** if the invariant space under every proper parabolic radical of that factor is zero, equivalently if the corresponding averaging operator is zero. Write $A$ for the external tensor product inflated to $P$, and $R_FA=\operatorname{Ind}_P^G A$. For another such flag and datum use $E,Q,b_j,B_j,B$. The averaging identity is Lemma 13.63 of [§13.4.16](#13416-cuspidality-from-unipotent-radical-sums). The empty datum gives the trivial representation in rank zero. For characters use $\langle f,h\rangle_H=|H|^{-1}\sum_{x\in H}f(x^{-1})h(x)$, conjugate-linear in the first variable.

**Lemma (relative position and normalized pairing).** For any inflated representations, let $H_x=P\cap x^{-1}Qx$ and $B^x(h)=B(xhx^{-1})$. Then
$\langle R_FA,R_EB\rangle_G=\sum_{x\in Q\backslash G/P}\langle A|_{H_x},B^x\rangle_{H_x}$.
The double cosets are indexed by the nonnegative integer matrices $m_{ij}$ with row sums $a_i$ and column sums $b_j$.

*Proof.* In $\mathbb C[G]\otimes_{\mathbb C[Q]}B$, the summands supported on $Px^{-1}Q$ are $P$-submodules. On each the map $p\otimes v\mapsto px^{-1}\otimes v$ identifies $\operatorname{Ind}_{H_x}^{P}B^x$ with the summand: the tensor relation follows from $hx^{-1}=x^{-1}(xhx^{-1})$, and representatives modulo $H_x$ give exactly the distinct cosets modulo $Q$ in the support. Apply Frobenius reciprocity at $P$ and at $H_x$ (for the second application, interchange the two arguments by conjugate symmetry). In the character-sum proof the normalization follows from $|QxP||H_x|=|Q||P|$: the fiber over $qxp$ of multiplication is precisely the pairs $(qxh^{-1}x^{-1},hp)$ for $h\in H_x$.

Put $D_j=x^{-1}E_j$ and $I_{ij}=F_i\cap D_j$. Choose a complement $V_{ij}$ of $I_{i-1,j}+I_{i,j-1}$ in $I_{ij}$. By induction on $i+j$, $I_{ij}=\bigoplus_{u\le i,v\le j}V_{uv}$. Indeed the predecessor spaces intersect in $I_{i-1,j-1}$, and the chosen complement extends their sum. Thus the dimensions $m_{ij}=\dim V_{ij}$ are the second differences of the intersection dimensions. Two families with identical dimensions admit an isomorphism between corresponding summands, which preserves $F$ and carries one translated flag to the other. This gives the same double coset. Conversely, split each row quotient into coordinate subspaces of the prescribed sizes and assemble their columns to obtain a translated flag. This constructs every matrix, with a permutation representative in bases adapted to $F,E$. $\square$

**Theorem (cuspidal Mackey formula).** For the cuspidal data above, $\langle R_FA,R_EB\rangle_G$ equals the number of bijections $\pi:\{1,\ldots,r\}\to\{1,\ldots,s\}$ for which $a_i=b_{\pi(i)}$ and $A_i\simeq B_{\pi(i)}$ after block transport. Thus it is zero for unequal multisets of types (dimension, character), and is $\prod_t m_t!$ for equal multisets, with $m_t$ the multiplicity of type $t$.

*Proof.* If a row has at least two nonzero cells, use the proper flag in that row given by the ordered nonzero $V_{ij}$. Extend its radical $T$ by the identity outside the row. Its off-diagonal entries strictly decrease the column index, hence $T\le P\cap x^{-1}U_Qx$. In the numerator of the pairing on $H_x$, average again over replacements $h\mapsto th$ with $t\in T$. The character of $B^x$ is constant under these replacements. The average of $\chi_A(h^{-1}t^{-1})$ is the trace of $A(h^{-1})$ times the averaging operator on $A$. That operator is zero by cuspidality of $A_i$. Thus the entire summand vanishes. If a column splits, use its proper flag instead. Its radical strictly decreases the row index, so it lies in $U_P\cap x^{-1}Qx$. Now $A$ is trivial there and the averaging operator for $B^x$ is zero. This accounts for every split relative position on either side.

Otherwise every row and column has exactly one nonzero cell, giving a size-preserving bijection $\pi$. Block diagonals identify the two Levi quotients of $H_x$ with the same product, up to $\pi$ and transport. The map onto the product is surjective because block diagonal elements give a section. The two characters factor through this map, whose fibers have constant size, so the normalized pairing factors into normalized character pairings on the blocks. By Schur orthogonality each factor is one for an isomorphism and zero otherwise. Choices of block identification differ by inner conjugation. Each admissible matching supplies exactly one coset. Each type of multiplicity $m_t$ gives $m_t!$ independent matchings between its positions, with the empty matching counted once in rank zero. $\square$

The Levi subgroups are conjugate precisely when their block sizes admit a bijection. In one direction use a block permutation. In the other, the natural module for either embedded Levi is a direct sum of the natural irreducible block modules, so the dimensions of its simple summands are preserved by conjugacy. For a self-pairing, the block permutations preserving the labelled data form a product of symmetric groups on the repeated types. Between two orderings of the same data these permutations act freely and transitively on the matching bijections by composition. Permutations within a block are absorbed by the parabolics. By complex semisimplicity a zero pairing excludes a common constituent and a self-pairing of one proves irreducibility.

**Example (the two line positions in $\mathrm{GL}_2(\mathbb F_2)$).** The action on three lines identifies this group of order six with $S_3$. The sign $\epsilon$ is cuspidal since the radical of a line stabilizer $B$ has order two, and the sign values on it are $1,-1$. All line stabilizers are conjugate. With $w$ the basis swap the two double cosets are $B$ and $BwB$, since $B$ exchanges the two lines other than its fixed line. The intersection orders are $2,1$ and coset sizes $2,4$. Both terms for $R=\operatorname{Ind}_B^G 1$ paired with itself are one. The rank-one types are identical, the stabilizer is $S_2$, and the norm squared is two. Independently the permutation character values at the identity, transposition and three-cycle are $3,1,0$, giving $(9+3)/6=2$.

For the full-rank datum $\epsilon$ itself, there is a single coset, with intersection $G$ and trivial block stabilizer, and the norm squared is one. The mixed pairing $\langle\epsilon,R\rangle$ has one coset of size six and intersection $B$. Its term is $(1-1)/2=0$, or $(3-3)/6$ on the full group. Replacing only $\epsilon$ by the trivial irreducible character leaves the same split cell and changes its value to $(1+1)/2=1$. Thus an extra term appears even between nonconjugate Levi types.

**Example (a repeated rank-two cuspidal factor).** In $\mathrm{GL}_4(\mathbb F_2)$ let $W=\langle e_1,e_2\rangle$ and $P$ stabilize $W$. Induce $\epsilon\boxtimes\epsilon$ from $W,V/W$ to obtain $X$. Here $|P|=2^4\cdot6^2=576$ and $|G|=15\cdot14\cdot12\cdot8=20160$. The relative positions are $d=\dim(W\cap x^{-1}W)=2,1,0$. Their matrices have diagonal entries $d$ and off-diagonal entries $2-d$. The orbit sizes are $1,18,16$. For the middle orbit choose the intersection line in $W$ and image line in $V/W$ in $3\cdot3$ ways. Modulo the intersection, the lift is the graph of one of two maps from the image line into the one-dimensional quotient of $W$. Complements of $W$ are graphs of the $16$ maps $V/W\to W$. Thus the intersection orders are $576,32,36$ and the double coset sizes are $576,10368,9216$.

For $d=2$ take $x=1$. The local sign product squares to one on all $576$ terms. For $d=1$ take the swap of $e_2,e_3$. The transvection $e_2\mapsto e_2+e_1$ acts by a transposition on the lines in $W$ and trivially on $V/W$. It acts trivially on the other plane $\langle e_1,e_3\rangle$ and its quotient. Left multiplication by this transvection cancels the $32$ terms in $16$ pairs. For $d=0$ take the swap of the two planes. The intersection is the block diagonal group of order $36$. The two local sign products agree by exchanging the two factors, so the term is one. The matching stabilizer is $S_2$ and $\langle X,X\rangle=1+0+1=2$. With both rank-two factors replaced by the trivial character, the same three terms are $1,1,1$, including the extra $32/32$ in the split cell.

**Formal production and consumption.** [Lean, read] `mackey_cuspidal` (`IsoIffIntertwiningHolds.lean:73`) asserts the intertwiner dimension in `FiniteDimensionalHcSpace.lean:75`. Its producer `MackeyFormulaAll.lean:222` uses permutation representatives, rank cuts for their uniqueness, and the normalized sum in `MackeyInnerProduct.lean:149`. The proof that split cells vanish (`MackeyFormulaAll.lean:82–117,190–205`) calls the subgroup average in `CuspidalVanishing.lean:172`. Matching cells (`MackeyFormulaAll.lean:128–147,175–188`) use the diagonal quotient and a Schur pairing per block. The archive's `CuspIso` includes both a coordinate equivalence and an intertwiner after transport. The simultaneous flag proof gives the same count using adapted bases.

[Lean, read] `ip_hcL_cusp` (`CharacterPairingHarishChandraCuspidalMackey.lean:259–263`) has its own producer over a prime field. Its list entries pair a positive rank with a character function on the standard group of that rank. It concludes zero for lists unrelated by permutation and self-pairing one for lists with distinct entries. In the producer at `:178–252`, reciprocity peels off the head $(a,\psi)$ of the second list. The restriction supplier `HarishChandraRestrictionCuspidalProductSumSubset.lean:226` sums over subsets of positions of total rank $a$. Its induction examines the cut $i$ of the first head of rank $e$ in the two-block Mackey formula. Proper cuts $0<i<e$ kill the averaged head, while the endpoints put it wholly on one side or the other. For the pairing with $\psi$, a selected subset with two or more positions is itself a proper induction and vanishes by reciprocity and the proper two-block restriction of $\psi$. An empty subset has rank zero, below $a$. A singleton contributes one exactly when its character equals $\psi$. The complementary positions pair with the tail. Iteration counts all matchings of positions from the empty-list unit. The formal theorem exports the zero and distinct-entry cases. The list path puts inversion on the second character, whereas the representation path puts it on the first. Changing variables by inversion exchanges the arguments, and for actual characters the paired value is a real integer.

| Original consumer | Use |
|---|---|
| `IsoIffIntertwiningHolds.lean:76,82–88` | `HCLabelO_mirror` uses the support-uniqueness and square-free conclusions. A common constituent forces a matching, and a square-free self-pairing gives irreducibility. The square-free dimension input is supplied separately. |
| `CharacterPairingHarishChandraCuspidalMackeyStatement.lean:8–9` | Root wrapper for the list conclusions. |
| `ProdFactorsOfMonic.lean:189–219,333` | `labelsOfEq` forces a permutation by a nonzero pairing. `green_series` uses the distinct-entry norm to obtain irreducibility. |
| `DetCharacterLabelRootOfHarishChandraConstituent.lean:171,194` | The nonzero pairings in both rank branches force a permutation retaining the rank-one determinant type. |
| `ThetaLabelRootOfHarishChandraConstituent.lean:102` | The forced permutation retains the rank-one type furnished by the character of $\mathrm{GL}_1$. |
| `CardCuspidalMultisetsTotalDegreeLe.lean:54` | Orthogonality gives disjointness of constituent sets for different multisets. |

**Attribution and scope.** The finite-group argument uses the double-coset decomposition named for George W. Mackey. Howlett and Lehrer study the associated induced-cuspidal intertwining theory. The Lean production is from the Alpöge–Claude archive A2, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc` with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The flag argument and examples are this book's exposition. Earlier Green existence, the radical-sum criterion in [§13.4.16](#13416-cuspidality-from-unipotent-radical-sums), and character formulas are inputs at their recorded scope. See [§13.4.18](#13418-whittaker-averages-and-the-degree-of-a-green-series) for the Whittaker average and the degree of list induction. General series label existence and uniqueness retain their earlier status. [Source record](../sources/SOURCES.md#chapter-13-13417--mackey-orthogonality-for-cuspidal-induction)

### 13.4.18 Whittaker averages and the degree of a Green series

A parabolically induced character has two useful measurements. Its value at the identity gives the dimension of the induced space. Its average against a nondegenerate character of the upper unitriangular subgroup counts Whittaker functionals. In the squarefree construction of §13.4.12, the first measurement supplies the degree formula and the second makes the irreducible representation furnished by §13.4.17 generic. Both computations start with the supplied cuspidal degrees.

#### Worked examples

**Rank two over $\mathbb F_2$.** The action on the three nonzero vectors identifies $G_2$ with $S_3$. Its sign character $\sigma$ has values $1,-1$ on the two elements of $U_2$. The nonidentity element fixes one nonzero vector and exchanges the other two. The ordinary radical average is zero, so $\sigma$ is cuspidal. With the additive character $t\mapsto(-1)^t$, the Whittaker average is $(1+1)/2=1$. The single factor $X^2+X+1$ has torus factor $3$, and the degree identity is $1\cdot3=(2-1)(4-1)$. Using the trivial character of $U_2$ gives zero.

The repeated list of two trivial rank-one characters induces the permutation character on the three lines, with values $3,1$ on $U_2$. Its Whittaker average is $(3-1)/2=1$ and its degree identity for $(X+1)^2$ is $3\cdot1^2=3$. The untwisted average is $2$, although each rank-one average is $1$. Whittaker multiplication can therefore fail for a trivial twist.

For a repeated factor with a nonunit torus factor, take the two trivial rank-one characters over $\mathbb F_3$. On the four projective lines their induced character has values $4,1,1$ on the upper root group. Each nonidentity translation fixes just the line at infinity. If $\zeta$ is a primitive cube root of unity, the average is $(4+\zeta^{-1}+\zeta^{-2})/3=1$. For $(X-1)^2$ the degree formula is $4\cdot2^2=16=(3-1)(9-1)$. Replacing the multiset of factors by its underlying set would give $4\cdot2=8$.

**Rank three over $\mathbb F_2$.** Let $u(a,b,c)$ be the upper unitriangular matrix with entries $a,b,c$ in positions $(1,2),(2,3),(1,3)$. Put $H=\operatorname{Ind}_{P_{2,1}}^{G_3}(\sigma\boxtimes 1)$, with inflation understood. Its value is a sum over stable planes, weighted by the sign of the action on the three nonzero vectors of each plane. Let $J$ be the permutation character on complete flags, induced from three trivial rank-one characters.

At the identity there are seven planes and three lines in each plane, so $H(1)=7$ and $J(1)=21$. For a transvection write $u=1+T$. The stable planes are the three containing $\operatorname{im}T$. The plane $\ker T$ contributes sign $+1$ and three lines. The other two each contribute sign $-1$ and one line. For a regular unipotent the only stable plane and line are $\ker T^2$ and $\ker T$. Its action on the plane is a transvection. Indeed a vector outside $\ker T^2$ generates a three-dimensional cyclic space under $T$, so cannot lie in a stable plane. The full values on $U_3$ follow.

| Type | Count | $H(u)$ | $J(u)$ | Sum of $(-1)^{a+b}$ | Sum of $(-1)^a$ |
|---|---:|---:|---:|---:|---:|
| Identity | 1 | 7 | 21 | 1 | 1 |
| Transvection | 5 | $-1$ | 5 | $-3$ | 1 |
| Regular unipotent | 2 | $-1$ | 1 | 2 | $-2$ |

The regular elements have $a=b=1$ since the only potentially nonzero entry of $T^2$ is $ab$. The sum of either nontrivial weight over all eight triples is zero. The nondegenerate averages are $(7+3-2)/8=1$ for $H$ and $(21-15+2)/8=1$ for $J$. For the factors $X^2+X+1$ and $X+1$ the degree identity is $7\cdot3\cdot1=21$. For the three positions of $(X+1)^3$ it is $21\cdot1^3=21=(2-1)(4-1)(8-1)$. The nontrivial degenerate character $(-1)^a$ is trivial on the $(2,3)$ root subgroup and gives $(21+5-2)/8=3$ for $J$. The constant functions in the flag representation give a trivial constituent, so average one does not imply irreducibility.

#### Definitions

For a finite field $F$ of cardinality $q$, let $G_n=\mathrm{GL}_n(F)$ and let $U_n$ be its upper unitriangular subgroup. Take $G_0=U_0=\{1\}$. For an additive character $\psi:(F,+)\to\mathbb C^\times$ put

$$
\lambda_{n,\psi}(u)=\psi\left(\sum_{i=1}^{n-1}u_{i,i+1}\right),\qquad
W_{n,\psi}(\chi)=\frac{1}{|U_n|}\sum_{u\in U_n}\lambda_{n,\psi}(u)^{-1}\chi(u).
$$

The first superdiagonal adds under multiplication, so $\lambda_{n,\psi}$ is a character. For $n\ge2$, nondegeneracy means nontriviality on every subgroup $1+F E_{i,i+1}$. A nontrivial $\psi$ has this property. In ranks zero and one the sum is empty. The GreenSeries contracts use $F=\mathbb F_g=\mathrm{ZMod}\,g$ and $g$ prime. The archive's wh uses the inverse-weight average. The finite-group projection and parabolic index computations apply over every finite field. More generally, weighting each adjacent entry by a nonzero element of $F$ gives a diagonal conjugate of this character. Indeed the adjacent ratios of a diagonal matrix can be prescribed recursively, so conjugation rescales those entries as desired.

Write $A_n(q)=\prod_{j=1}^n(q^j-1)$ and $A_0(q)=1$. Denote the two-block parabolic by $P_{a,b}$ and its radical by $R_{a,b}$. For $a+b=n$, put

$$
\operatorname{res}_{a,b}\chi(x,y)=q^{-ab}\sum_{r\in R_{a,b}}\chi(\operatorname{diag}(x,y)r).
$$

For a representation this is the character of $R_{a,b}$-invariants under the diagonal block group. A cuspidal character here is irreducible, of positive rank $d$, with $\operatorname{res}_{a,d-a}\chi(1,1)=0$ for each $0<a<d$. Define $D_m\chi(x)=W_{n-m,\psi}(\operatorname{res}_{m,n-m}\chi(x,-))$. The derivative index $m$ denotes the rank left over. A list of rank and function pairs $((d_i,\chi_i))$ has total rank $n=\sum_i d_i$. Write $H_L$ for its iterative Harish–Chandra product, with $H_{[]}=1$ in rank zero.

#### Lemmas and proofs

**The Whittaker projection.** For any finite-dimensional complex $G_n$-module $V$, the average on its character equals the dimension of the $\lambda_{n,\psi}$-eigenspace in $V$. Set $P=|U_n|^{-1}\sum_u\lambda_{n,\psi}(u)^{-1}\rho(u)$. For $v\in U_n$, setting $w=vu$ in the sum for $\rho(v)P$ gives $\rho(v)P=\lambda_{n,\psi}(v)P$. On vectors already transforming by $\lambda_{n,\psi}$, $P$ acts identically. Thus $P$ is a projection onto that eigenspace. Its trace equals its rank in an image and kernel basis. Linearity of trace gives $W_{n,\psi}(\chi_V)$. An equivariant functional $\ell:V\to\mathbb C_{\lambda_{n,\psi}}$ satisfies $\ell P=\ell$, and every functional on the image extends equivariantly by composition with $P$. For an irreducible $V$, Frobenius reciprocity and semisimplicity identify this dimension with the multiplicity of $V$ in $\operatorname{Ind}_{U_n}^{G_n}\lambda_{n,\psi}$.

**The identity value of Harish–Chandra induction.** For $a,b\ge0$, the induction sum $\operatorname{hc}_{a,b}$ is the sum over conjugators $y$ with $y^{-1}xy\in P_{a,b}$, applying $\alpha$ and $\beta$ to the diagonal blocks and dividing by $|P_{a,b}|$. At $1$, every conjugator in the defining sum contributes $\alpha(1)\beta(1)$ and the denominator is $|P_{a,b}|$. Fixing the two invertible diagonal blocks leaves $q^{ab}$ choices for the rectangular block. Counting invertible matrices column by column gives

$$
|G_n|=\prod_{j=0}^{n-1}(q^n-q^j)=q^{n(n-1)/2}A_n(q).
$$

After $j$ independent columns the next must avoid a span of cardinality $q^j$. In $|G_{a+b}|/(|G_a||G_b|q^{ab})$ the powers of $q$ cancel since the exponent for $a+b$ exceeds the two exponents for $a,b$ by $ab$. Therefore

$$
\operatorname{hc}_{a,b}(\alpha,\beta)(1)A_a(q)A_b(q)= A_{a+b}(q)\alpha(1)\beta(1).
$$

These factors are nonzero. Applying the two-block identity to the head and the tail, starting at the empty list, gives

$$
H_L(1)=A_n(q)\prod_i\frac{\chi_i(1)}{A_{d_i}(q)}.
$$

This identity uses only the defining function sum and allows arbitrary inputs, zero ranks, and repetitions.

**Cuspidal average from the derivative expansion.** [Lean, read] Fix a prime $g$, any nontrivial $\psi$ on $\mathbb F_g$, a rank $d>0$ and a class function $\chi$ on $G_d$. The mirabolic block-diagonal expansion applies since conjugation invariance under $G_d$ implies invariance under its mirabolic subgroup. At the identity it expresses $\chi(1)$ as the sum of the identity values of $\operatorname{hc}_{m,d-1-m}(D_m\chi,\Gamma_{d-1-m})$ over $0\le m<d$. Here $\Gamma_r$ is induced from $\lambda_{r,\psi}$ and has degree $|G_r|/|U_r|=A_r(g)$, as all strictly upper entries of $U_r$ are free. In each term the two-block index cancels $A_{d-1-m}(g)$. Since $A_{d-1}(g)/A_m(g)=\prod_{j=m+1}^{d-1}(g^j-1)$, the resulting expansion is

$$
\chi(1)=\sum_{m=0}^{d-1}D_m\chi(1)\prod_{j=m+1}^{d-1}(g^j-1).
$$

If $\chi$ is cuspidal, the radical average projects onto the invariant subspace, whose dimension is zero at each proper cut. Thus the entire restriction character vanishes there, and $D_m\chi(1)=0$ for $0<m<d$. For $m=0$ the radical is trivial and $D_0\chi(1)=W_{d,\psi}(\chi)$. Consequently $\chi(1)=A_{d-1}(g)W_{d,\psi}(\chi)$. With the supplied degree $A_{d-1}(g)$, cancellation gives $W_{d,\psi}(\chi)=1$. This is the implication exported by wh_cusp_eq_one, including rank one with an empty product.

**The list average and exact Green degree.** [Lean, read] Fix any prime $g$ and any nontrivial $\psi$ as above. Let $L$ be any list of cuspidal characters satisfying $\chi_i(1)=A_{d_i-1}(g)$. The two-block Whittaker multiplication of §13.4.8 gives $W_{n,\psi}(H_L)=1$. The empty list has average $1$. In the head step the head and induced tail are both class functions. Averaging the tensor first in the tail variable multiplies the head function by the tail average, which is $1$ by induction. Averaging the head gives $1$ by the cuspidal lemma. This argument includes repeated entries.

For the degree statement take any $f\in\mathbb F_g[X]$ and a list $Q=((P_i,(d_i,\chi_i)))$ whose polynomial multiset equals the normalized factor multiset of $f$. Assume $d_i=\deg P_i$ and $\chi_i(1)=A_{d_i-1}(g)$ at each position. A normalized factor is irreducible and has positive degree. Thus $A_{d_i}(g)=\chi_i(1)(g^{d_i}-1)$. In the list degree identity all factors $\chi_i(1)$ are nonzero and cancel. This yields

$$
H_L(1)\operatorname{torusCard}(g,f)=A_n(g),\qquad
\operatorname{torusCard}(g,f)=\prod_i(g^{d_i}-1).
$$

Here $L$ is the list obtained by forgetting the polynomials and $n$ is its total rank. The proof retains one factor per occurrence. The theorem degHcL requires the multiset, ranks and identity-value hypotheses just stated. The empty list gives $1=1$.

#### Remarks and consumers

Fix a prime $g$, a label datum as in §13.4.12 and $N>0$. For a squarefree monic $f$ of degree $N$ and nonzero constant term, each factor $P$ of rank $d$ supplies $\tau_d(P)$ from the existence clause of Green, including its cuspidality and its degree $A_{d-1}(g)$. Distinct factors give distinct dependent pairs by injectivity at equal rank. The inherited Mackey self-pairing and character decomposition then give a simple module with the induced character. Choose the standard additive character, nontrivial because its value at $1$ is a primitive $g$-th root. The level levGen uses no gap and includes every adjacent edge with coefficient $1$. Its coefficients equal those of the averaging idempotent by the unitriangular membership test and the adjacent-entry sum, with the out-of-range final entry set to zero. Its nonzero projected image supplies the genericity witness. The degree branch uses the independently proved identity and passes to natural numbers via $\chi_V(1)=\dim V$. Label recovery uses the inherited support argument.

| Interface | Producer and consumer in the archive | Output used |
|---|---|---|
| Nondegenerate level and projection | ProdFactorsOfMonic.lean:21–63,67–100, called at :337 | Adjacent-root character, inverse coefficients on the unitriangular subgroup, and a nonzero vector in the image |
| Cuspidal average | WhittakerDimensionCuspidalGreenDegreeEqOne.lean:42–79, called at ProdFactorsOfMonic.lean:133 | Average one given cuspidality and the supplied degree |
| List average | ProdFactorsOfMonic.lean:102–137, using WhittakerDimensionHarishChandraInductionMul.lean:65–184, called at ProdFactorsOfMonic.lean:338–343 | Average one, then nonzero on the simple character via the character equality |
| List degree | HarishChandraProductListDegree.lean:18–37,54–114, consumed at ProdFactorsOfMonic.lean:152 | Identity-value product with the full $A_{d_i}(g)$ for each position |
| Factor degree | ProdFactorsOfMonic.lean:139–187, called at :344–350 | Cancellation using the supplied block degrees, followed by the integer dimension identity |
| Published interface | ProdFactorsOfMonic.lean:243–351 via BridgesAut.lean:49–50 | GreenSeriesSt uses genericity and degree together with inherited irreducibility and label injectivity |

A list average of one for an actual character means exactly one constituent occurrence contributes a Whittaker space of dimension one. The projection formula also works for degenerate characters. The mirabolic and multiplicative identities used here require the stated nontrivial additive twist, with explicit failures in the examples. In particular the rank of the projection and the degree of the induced representation measure different spaces.

**Reading scope.** [Lean, read] covers the local proof bodies and the pinned Mathlib column count and projection trace. The expansion uses mirabolicConjInvariant_eq_sum_induced_derivatives, mirabolicInduction_blockDiag_eq_harishChandra_gelfandGraev, and isClassFunction_bernsteinZelevinskyDerivative, whose local prime-field productions are read in [§13.4.19](#13419-fourier-decomposition-on-the-finite-mirabolic-group) and [§13.4.20](#13420-block-diagonal-mirabolic-induction-and-the-gelfandgraev-factor). The cuspidal-list average uses the Whittaker multiplication of §13.4.8, with the non-open and open cells read in [§13.4.21](#13421-why-every-non-open-whittaker-cell-vanishes) and [§13.4.22](#13422-the-open-whittaker-cell-and-its-exact-weight). Green treats parabolic product degrees in Lemma 2.7 and gives the simplex degree formula in Lemma 7.4. The derivative proof follows the Alpöge–Claude archive. [Green (1955), Lemmas 2.7 and 7.4](https://doi.org/10.1090/S0002-9947-1955-0072878-2)

### 13.4.19 Fourier decomposition on the finite mirabolic group

The degree formula of §13.4.18 comes from an identity at every mirabolic element. In the last-row convention the last row is fixed, while the column above its final entry is free. Fourier analysis in that column has two kinds of coefficients. The zero row gives an ordinary average, and the nonzero rows give induction from a smaller mirabolic stabilizer.

#### Worked examples

**Rank two over $\mathbb F_2$.** Take the permutation character $J_2$ on the three lines. The mirabolic is $U_2=\{1,u\}$ with $u=1+E_{12}$. The values are $(3,1)$ because $u$ fixes only its image line. For $\psi(t)=(-1)^t$, the derivative at remaining rank one is $(3+1)/2=2$, and at remaining rank zero it is $(3-1)/2=1$. Both inducing subgroups are $U_2$. The respective weights are $1$ and $(-1)^{u_{12}}$, giving terms $(2,2)$ and $(1,-1)$ on $(1,u)$. Their sum is $(3,1)$. The nonzero untwisted radical average witnesses the proper-cut contribution.

**Rank three over $\mathbb F_2$.** Take the permutation character $J_3$ on complete flags. An element of the mirabolic has upper-left block $h\in G_2$ and last column $v\in\mathbb F_2^2$ above the diagonal. The identity fixes $7\cdot3=21$ flags. For a transvection $1+T$, the stable planes are the three containing $\operatorname{im}T$. The plane $\ker T$ has three fixed lines and each other plane has one, giving five flags. For a regular unipotent the sole flag is $\ker T\subset\ker T^2$: any vector outside $\ker T^2$ generates a three-dimensional space, and the only fixed line is $\ker T$. For $h$ of order three, $1-h$ is invertible, so translation in the column conjugates $(h,v)$ to $(h,0)$. In that splitting the unique stable line is the fixed space and the unique stable plane is the irreducible summand. They are complementary, giving zero flags.

For $h=1$ the column values are $21,5,5,5$. For $h$ of order two, set $L=\operatorname{im}(h-1)=\ker(h-1)$. The square of $(h,v)$ has upper column $(h-1)v$, so the element is a transvection for $v\in L$ and regular unipotent otherwise. The rank-two derivative is the column mean, taking values $9,3,0$ when the order of $h$ is $1,2,3$. For the other derivatives, write $(a,b,c)=(u_{12},u_{23},u_{13})$ in $U_3$. There is one identity, five transvections, and two regular elements with $a=b=1$. The sums of the weights $(-1)^b$ on these three sets are $1,1,-2$, and those of $(-1)^{a+b}$ are $1,-3,2$. The resulting rank-one and rank-zero derivatives are $(21+5-2)/8=3$ and $(21-15+2)/8=1$.

Both lower-rank terms induce from $U_3$. A coset represented by $(k,0)$ corresponds to the nonzero row $r=e_2k^{-1}$ and is fixed exactly when $rh=r$. The rank-one term weighs it by $(-1)^{rv}$, with coefficient three. The rank-zero weight has the additional factor $-1$ for $h$ of order two, because $k^{-1}hk=1+E_{12}$, and factor $+1$ for $h=1$. For $h=1$, summing the three nonzero row weights gives $3$ at $v=0$ and $-1$ elsewhere by cancellation. For $h$ of order two, the single fixed nonzero row annihilates $L$, so its weight is $+1$ on $L$ and $-1$ elsewhere. For order three there is no fixed nonzero row. This gives every term at every element.

| Case | Count | Rank two | Rank one | Rank zero | $J_3$ |
|---|---:|---:|---:|---:|---:|
| $h=1$, $v=0$ | 1 | 9 | 9 | 3 | 21 |
| $h=1$, $v\ne0$ | 3 | 9 | $-3$ | $-1$ | 5 |
| $h$ of order two, $v\in L$ | 6 | 3 | 3 | $-1$ | 5 |
| $h$ of order two, $v\notin L$ | 6 | 3 | $-3$ | 1 | 1 |
| $h$ of order three | 8 | 0 | 0 | 0 | 0 |

#### Definitions

Let $F=\mathbb F_q$, $G_a=\mathrm{GL}_a(F)$ and $U_b$ be upper unitriangular, with $G_0=U_0=\{1\}$. For $n\ge1$ let $P_n$ stabilize the last row $e_n$. For $0\le m<n$ and $b=n-m$ put

$$
R_m^{(n)}=\left\{\begin{pmatrix}h&B\\0&u\end{pmatrix}:h\in G_m,\ B\in F^{m\times b},\ u\in U_b\right\}\subseteq P_n.
$$

The projection $\pi_m$ to $h$ has kernel of size $q^{mb}|U_b|=q^{mb+b(b-1)/2}$. For an additive character $\psi$ of $F$ set $\lambda_m(x)=\psi(\sum_{j=m+1}^{n-1}x_{j,j+1})$ on this subgroup. The lower-right projection is a homomorphism and the adjacent entries add, so $\lambda_m$ is a character. Its weight is trivial on the rectangle. For $f:P_n\to\mathbb C$ define

$$
D_m^{(n)}f(h)=\frac1{q^{mb}|U_b|}\sum_{B,u}
 f\left(\begin{smallmatrix}h&B\\0&u\end{smallmatrix}\right)
 \psi\left(-\sum_{i=1}^{b-1}u_{i,i+1}\right).
$$

Writing the rectangular block as $hC$ recovers the radical average of §13.4.18, followed by the inverse-weight Whittaker average. For $H\le K$ define

$$
I_H^K(\alpha)(x)=\frac1{|H|}\sum_{y\in K:\ y^{-1}xy\in H}\alpha(y^{-1}xy).
$$

For class functions $\alpha$ the summands are constant on each fixed coset $yH$ for the left action of $x$. Each such coset has $|H|$ representatives.

#### Lemma and proof

**Mirabolic derivative decomposition.** For every finite field $F$, every nontrivial complex additive character $\psi$, every $n\ge1$ and every complex class function $f$ on $P_n$, the derivatives $D_m^{(n)}f$ are class functions on $G_m$ for all $0\le m<n$, and for every $x\in P_n$,

$$
f(x)=\sum_{m=0}^{n-1} I_{R_m^{(n)}}^{P_n}\big((D_m^{(n)}f\circ\pi_m)\lambda_m\big)(x).
$$

The class-function assertion holds for the trivial additive character as well. On the prime-field archive path the input is defined on $G_n$ and conjugation invariance is required only under $P_n$ on $P_n$. Every class function on $P_n$ extends by zero to such an input, and all values used lie on $P_n$. [Lean, read] for the two named production bodies below in the prime-field scope.

**Class invariance.** Conjugation by $\operatorname{diag}(y,1_b)\in P_n$ replaces $(h,B,u)$ by $(yhy^{-1},yB,u)$. The rectangle change is bijective and the weight is fixed. Summing gives $D_m^{(n)}f(yhy^{-1})=D_m^{(n)}f(h)$, so each inducing function is a class function.

**One column.** Write $n=k+1$, $k\ge1$. In $P_n$ the multiplication of pairs is $(h,v)(a,w)=(ha,v+hw)$. Define

$$
\widehat f(h,r)=q^{-k}\sum_v f(h,v)\psi(-rv),\qquad
f(h,v)=\sum_r\widehat f(h,r)\psi(rv).
$$

To prove inversion, for a nonzero column $z$ the functional $r\mapsto rz$ is surjective. Translation by a row with $\psi(rz)\ne1$ gives $\sum_r\psi(rz)=0$. At $z=0$ the sum is $q^k$. Substitution proves inversion. The same surjectivity for a nonzero row shows that distinct rows give distinct characters on the columns, hence they give all $q^k$ characters. This argument permits a nontrivial kernel of $\psi$ on the field.

Conjugation by $(1,w)$ sends $(h,v)$ to $(h,v+(1-h)w)$. Accordingly the coefficient equals itself times $\psi(r(1-h)w)$ for every $w$. If $rh\ne r$, the functional of $w$ is surjective and the coefficient is zero. Conjugation by $(a,0)$ and change of variables give

$$
\widehat f(a^{-1}ha,ra)=\widehat f(h,r).
$$

The zero row gives $D_k^{(n)}f(h)$. The nonzero rows form one orbit by extension of a nonzero row to a basis. The stabilizer of $e_k$ is $P_k$. Put $K=P_k\ltimes F^k\subset P_n$ and $T(h)=\widehat f(h,e_k)$ for $h\in P_k$. Covariance makes $T$ a class function there. The function $\theta(h,v)=\psi(e_kv)$ on $K$ is a character by $e_k h=e_k$.

The cosets of $K$ have representatives $(a,0)$, indexed bijectively by $r=e_k a^{-1}\ne0$. A coset is fixed by $(h,v)$ exactly when $a^{-1}ha\in P_k$, equivalently $rh=r$. Its term in the induction of $(T\circ p)\theta$, with $p:K\to P_k$ the upper-left projection, is $T(a^{-1}ha)\psi(e_k a^{-1}v)=\widehat f(h,r)\psi(rv)$. Thus the induction sum equals the entire nonzero part of Fourier inversion, and

$$
f(h,v)=D_k^{(n)}f(h)+I_K^{P_n}((T\circ p)\theta)(h,v).
$$

**Recursion.** For $m<k$, the inverse image of $R_m^{(k)}$ under $p$ is $R_m^{(n)}$, since adding the last column extends both the rectangle and the unitriangular block. On that inverse image the weight in rank $n$ is the rank-$k$ weight multiplied by $\theta$. The fibre over a fixed point of $G_m$ has $q^k$ times as many elements as in rank $k$. The two inverse weights in the nested averages multiply, and the denominators multiply by the same factor $q^k$. Therefore $D_m^{(k)}T=D_m^{(n)}f$.

For $L\le P_k$ and $\alpha$ on $L$, induction from $p^{-1}(L)$ to $K$ of the pullback times $\theta$ gives $(I_L^{P_k}(\alpha)\circ p)\theta$. Each conjugator downstairs has $q^k$ lifts, the character is invariant under conjugation, and the denominator is $q^k|L|$. Induction through $K$ is transitive. Indeed, for $H\le K\le P_n$ expand both sums. Every total conjugator $z$ with $z^{-1}xz\in H$ has $|K|$ factorizations $z=ya$ with $a\in K$, and each has $y^{-1}xy\in K$. This cancels the intermediate denominator and gives $I_H^{P_n}$. Applying the rank-$k$ formula to $T$ now gives all terms $m<k$. The zero Fourier coefficient supplies $m=k$, since $R_k^{(n)}=P_n$ and its weight is trivial.

The induction starts at $P_1=\{1\}$ with $D_0^{(1)}f(1)=f(1)$. In any positive rank the $m=0$ term is the full Whittaker average on $U_n$ times the induction of its positive-weight character. The $m=n-1$ term is the inflated untwisted column average with $U_1=\{1\}$. They coincide in rank one and occur only once there. At ambient rank zero the final row is absent. If the mirabolic convention is extended to the trivial group in rank zero, the empty sum gives zero even for the constant-one function, so the asserted range begins at rank one.

#### Remarks and consumers

**Dropping hypotheses.** In the rank-two example the trivial additive twist gives two coefficients equal to two and both weights trivial, so the proposed right side is four throughout. To test class invariance, take the indicator of a single element $(h,0)$ of $P_3(\mathbb F_2)$ with $h$ of order two. Its rank-two derivative takes $1/4$ at $h$ and zero at another conjugate in $G_2$. Each induction sum is conjugation invariant by reindexing its outer sum even for arbitrary input, so the expansion cannot equal that indicator either.

**Additive-character convention.** Conjugation by $\operatorname{diag}((-1)^{n-j})_{j=1}^n$ in $P_n$ reverses every adjacent-entry sign. For class-function inputs the derivative and induced term are unchanged by replacing $\psi$ with $\psi^{-1}$. The proof keeps the inverse averaging weight and the positive inducing weight to display the normalization and fibre factors.

**Consumer contract.** MirabolicClassFunBlockDiagonalEqSumDerivatives.lean:22–27 specializes at $\operatorname{diag}(h,1)$ for $h\in G_{n-1}$, invoking the decomposition and derivative class invariance. Its separate comparison, mirabolicInduction_blockDiag_eq_harishChandra_gelfandGraev, identifies each term with $\operatorname{hc}_{m,n-1-m}(D_m^{(n)}f,\Gamma_{n-1-m})(h)$ by the block-diagonal calculation in [§13.4.20](#13420-block-diagonal-mirabolic-induction-and-the-gelfandgraev-factor) [Lean, read] in the prime-field scope. At $h=1$, the established §13.4.18 degree contract gives the coefficient $\prod_{j=m+1}^{n-1}(q^j-1)$, with the empty product at the top rank. In the prime-field archive path this feeds wh_cusp_eq_one with the supplied cuspidal degree. The separate GreenSeries degree proof, Mackey input and Chapter 9 mirabolic dimension bound have their earlier scopes.

**Archive and literature.** In A2 (joined SHA-256 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc), under lean/src/Development/AbelianVarietyTheory/Proofs/FlagMeasures/, MirabolicConjInvariantEqSumInducedDerivativesStatement.lean:7 is supplied by MirabolicConjInvariantEqSumInducedDerivatives.lean:112–133, with base calculation at :96–110. IsClassFunctionBernsteinZelevinskyDerivativeStatement.lean:7 is supplied by IsClassFunctionBernsteinZelevinskyDerivative.lean:122–166. The direct Fourier argument follows this archive production.

Bernstein and Zelevinsky, *Induced representations of reductive p-adic groups I*, §§3.2 and 3.5, pp. 450–452, give the last-column functors and filtration over a nonarchimedean local field. Gan, Gross and Prasad, *Restrictions of representations of classical groups: examples*, §4, Proposition 4.2, p. 121, give the finite-field representation statement. Their $E_{n-1}$ is $P_n$, their $R_i$ is $R_m^{(n)}$ at $i=m$, and their order $n-i$ is $n-m$. Their character on the lower unitriangular block extends trivially across the rectangle. For a complex representation, the inverse-weight average computes the trace on the corresponding character space of the kernel of $\pi_m$: the average of the operators projects to that space by reindexing, and it commutes with embedded $G_m$ by conjugation. The finite-group filtration splits over $\mathbb C$ by semisimplicity, and irreducible characters span all complex class functions. The direct proof works at the function level and gives the normalization explicitly. [Bernstein–Zelevinsky (1977)](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/) · [Gan–Gross–Prasad (2012)](https://www.numdam.org/book-part/AST_2012__346__111_0/)

### 13.4.20 Block-diagonal mirabolic induction and the Gelfand–Graev factor

The expansion of §13.4.19 takes place in the mirabolic group. To read it on the embedded general linear group, evaluate each summand at $\operatorname{diag}(h,1)$. Mirabolic conjugation can introduce a nonzero last column. On the support of the summand the coordinate of that column used by the character vanishes. The remaining induction is inside the smaller general linear group, where the lower diagonal block supplies the Gelfand–Graev factor.

#### Worked examples

Take $F=\mathbb F_3$ and $\psi(t)=\zeta^t$ with $\zeta^2+\zeta+1=0$ and $\zeta\ne1$. Write $J_s=sI_2+E_{12}$ for $s=1,2$. Both matrices are invertible and nonsemisimple, and both differ from the identity. Use $k=2$, $\rho_0(1)=1$, $\rho_1(1)=2$, $\rho_1(2)=3$, and $\rho_2\equiv5$.

Here $|G_2|=(9-1)(9-3)=48$, $|G_1|=2$ and $|G_0|=1$. The condition that $A^{-1}J_sA$ be triangular says that $A$ sends the first coordinate line to a $J_s$-stable line. The unique such line is the eigenspace $\ker(J_s-sI_2)$. Hence the triangular conjugates arise exactly from

$$
A=\begin{pmatrix}a&b\\0&d\end{pmatrix},
\qquad A^{-1}J_sA=\begin{pmatrix}s&d/a\\0&s\end{pmatrix}.
$$

There are $2\cdot3\cdot2=12$ such matrices, with $d/a=1,2$ occurring six times each. Each $A$ has nine mirabolic lifts. Thus $|P_3|=432$. The three inducing group orders at $i=0,1,2$ are $27$, $54=2\cdot3^2\cdot3$, and $432$. The respective smaller inducing group orders are $3,6,48$, the parabolic orders are $48,12,48$, and the unitriangular orders for the Gelfand–Graev factors are $3,1,1$.

**Example 1. The unipotent Jordan block $h=J_1$.** At $i=0$ the support consists of $12\cdot9$ conjugators. The last adjacent entry is zero because the second entry of $A^{-1}(J_1-I_2)v$ vanishes for triangular $A$ and any column $v$. The mirabolic numerator is $54\zeta+54\zeta^2=-54$, giving $-54/27=-2$. The right factor is $\Gamma_2(J_1)=(6\zeta+6\zeta^2)/3=-2$. The outer numerator is $48(-2)$ by conjugation invariance, and its denominator is $48$. At $i=1$ the same $108$ conjugators contribute, with weight $1$ from the last adjacent entry. The value is $108\cdot2/54=4$. On the right the quotient scalar is $1$, so $\Gamma_1(1)=2/1$ and the value is $12\cdot2\cdot2/12=4$. At $i=2$ the weight is $1$ everywhere, so the two values are $432\cdot5/432$ and $48\cdot5/48$, using $\Gamma_0(1)=1/1$.

**Example 2. The Jordan block $h=J_2$ of eigenvalue $2$.** At $i=0$ unitriangular support is empty because of the eigenvalue $2$. The zero numerators are divided by $27$ on the left and by $3$ (inner) and $48$ (outer) on the right. At $i=1$ the $108$ lifts of triangular conjugators all have bottom-block first diagonal entry $2$, so the mirabolic numerator over $54$ is zero. On the right the $12$ triangular conjugators give quotient scalar $2$, with $\Gamma_1(2)=0/1$. The numerator is $12\cdot3\cdot0$ over $12$. At $i=2$ all weights are $1$, giving $432\cdot5/432=48\cdot5/48$ with $\Gamma_0(1)=1/1$.

#### Definitions

Keep $R_i^{(n)}$, $\pi_i$, $\lambda_i$ and $I_H^K$ from §13.4.19. With $i+b=k$ define

$$
Q_{i,b}=\left\{\begin{pmatrix}a&B\\0&d\end{pmatrix}:a\in G_i,\ d\in G_b,\ B\in F^{i\times b}\right\}.
$$

Write $\sigma_m(u)=\sum_{j=1}^{m-1}u_{j,j+1}$ for $u\in U_m$, with empty sum zero, and set $\Gamma_m=I_{U_m}^{G_m}(\psi\circ\sigma_m)$. The adjacent entries add under multiplication in $U_m$, giving a character, nontrivial on every simple-root subgroup when $\psi$ is nontrivial and $m\ge2$. The same definition makes sense for the trivial additive character. In rank zero $\Gamma_0(1)=1$, and in rank one $\Gamma_1$ is the regular character of $G_1$.

The Harish–Chandra product $\operatorname{hc}_{i,b}(\alpha,\beta)$ is induction from $Q_{i,b}$ of $(a,B,d)\mapsto\alpha(a)\beta(d)$. The functions are multiplied on the Levi quotient before induction. The denominator is $|Q_{i,b}|=q^{ib}|G_i||G_b|$. We extend the block condition defining $R_i^{(k)}$ to $i=k$, where it gives $G_k$ with trivial weight.

#### Lemma and proof

**Block-diagonal comparison.** For every finite field $F$, every complex additive character $\psi$ of $F$, all integers $0\le i\le k$, every complex class function $\rho$ on $G_i$, and every $h\in G_k$,

$$
I_{R_i^{(k+1)}}^{P_{k+1}}\big((\rho\circ\pi_i)\lambda_i\big)
  (\operatorname{diag}(h,1))
=\operatorname{hc}_{i,k-i}(\rho,\Gamma_{k-i})(h).
$$

[Lean, read] for the prime-field body named below.

**Delete the last column.** Write the conjugator as $y=\left(\begin{smallmatrix}A&v\\0&1\end{smallmatrix}\right)$ with $A\in G_k$ and $v\in F^k$. For $T=A^{-1}hA$, $w=A^{-1}v$ and $X=y^{-1}\operatorname{diag}(h,1)y$, the equation $\operatorname{diag}(h,1)y=yX$ gives

$$
X=\begin{pmatrix}T&(T-I_k)w\\0&1\end{pmatrix}.
$$

Deleting the last row and column preserves and reflects membership in the inducing subgroup: $X\in R_i^{(k+1)}$ exactly when $T\in R_i^{(k)}$. The deleted row already has identity entries and every entry above it in the deleted column is free in the subgroup equations. The top-left $i$-block is unchanged. When $i<k$ and the support condition holds, the last row of $T$ equals the last row of $I_k$. Therefore $((T-I_k)w)_k=0$. This kills the extra adjacent entry $X_{k,k+1}$ in the weight, and every earlier term belongs to $T$. When $i=k$ both adjacent sums are empty, also for $k=0$.

Each $A$ has $q^k$ columns, so the numerator is $q^k$ times the corresponding numerator for induction from $R_i^{(k)}$ to $G_k$. The projection $P_{k+1}\to G_k$ has $q^k$ points over every element, and $R_i^{(k+1)}$ is the inverse image of $R_i^{(k)}$. Hence the denominator has exactly the same factor $q^k$. Cancel to obtain $I_{R_i^{(k)}}^{G_k}((\rho\circ\pi_i)\lambda_i)(h)$.

**Induce through the parabolic.** Put $b=k-i$, $Q=Q_{i,b}$ and $R=R_i^{(k)}$. The projection $Q\to G_i\times G_b$ is a surjective homomorphism by block multiplication. Every diagonal pair has exactly $q^{ib}$ lifts because its upper rectangle is arbitrary and the determinant is the product of the two diagonal determinants. The subgroup $R$ is the inverse image of $G_i\times U_b$, of order $q^{ib}|G_i||U_b|$, with $|U_b|=q^{b(b-1)/2}$ counting the freely chosen upper entries. All group orders are positive since the groups contain their identities, including for empty blocks.

For $z\in Q$ with blocks $(a,d)$, conjugation by $p\in Q$ with blocks $(s,t)$ gives $(s^{-1}as,t^{-1}dt)$. Its contribution is zero unless $t^{-1}dt\in U_b$, and on the support the weight is $\rho(a)\psi(\sigma_b(t^{-1}dt))$, using class invariance of $\rho$. Summation over the rectangle and over $s\in G_i$ contributes $q^{ib}|G_i|$. Dividing by $|R|$ leaves $\rho(a)\Gamma_b(d)$.

To pass to $G_k$, expand both inductions. Each total conjugator $u$ carrying $h$ into $R$ has exactly $|Q|$ factorizations $u=y p$ with $p\in Q$, because each $p$ gives one $y=u p^{-1}$ with $y^{-1}hy=p(u^{-1}hu)p^{-1}\in Q$. This cancels the outer $|Q|$ and proves induction in stages. The Lean proof likewise reindexes $y\mapsto yp$ for each $p\in Q$ and then sums over $p$.

At $i=0<k$ the smaller inducing group is $U_k$, giving $\rho(1)\Gamma_k(h)$. At $0<i=k$ the large inducing group is all of $P_{k+1}$ and the answer is $\rho(h)\Gamma_0(1)=\rho(h)$. At $i=k=0$ all groups are trivial and both sides give $\rho(1)$. The proof includes trivial $\psi$. The nontriviality premise belongs to the separate derivative expansion.

#### Remarks and consumers

**Failure tests.** In Example 1 at $i=0$, erase the mirabolic twist while keeping $\Gamma_2$. The left becomes $108/27=4$ and the right stays $-2$. Erasing both twists gives the comparison for trivial $\psi$. Dividing the original mirabolic numerator by $3$ with the nine lifts still present gives $-54/3=-18$. On the right at $i=1$, dividing the parabolic numerator by the Levi order $4$ gives $48/4=12$ instead of $4$. Class invariance is required for the intermediate formula as written. At $i=k=2$, take the indicator of $J_1$ itself. The intermediate induction gives $6/48=1/8$ at $J_1$, since centralizing triangular matrices have $a=d$, whereas the indicator takes value one. For the full raw-sum comparison one can average $\rho$ by conjugation in $G_i$ first. The sums are unchanged by reindexing the outer conjugators by right multiplication with a diagonal lift of each element of $G_i$.

**Consumers.** MirabolicClassFunBlockDiagonalEqSumDerivatives.lean:22–27 applies §13.4.19 with positive rank $k+1$, mirabolic conjugacy invariance and $\psi\ne1$. Its range gives $i\le k$ and derivative class invariance supplies the premise on $\rho=D_i f$. The comparison then applies at every $h\in G_k$. ClassFunctionDegreeEqSumDerivatives.lean:69–93 starts with an ordinary class function in positive rank and the same nontriviality premise. It restricts the conjugacy condition, takes $h=1$ and uses the degree calculation of §13.4.18.

**Archive and classical provenance.** GlobalTheory.GLm.indR_diag1_eq_hc_gg is at Proofs/FlagMeasures/MirabolicInductionBlockDiagEqHarishChandraGelfan.lean:630–648 in Alpöge–Claude A2, SHA-256 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The Lean base field is $\mathbb Z/g\mathbb Z$ for $g$ prime. The arbitrary finite-field result follows from the matrix proof. [Lean, read] at local R3 covers the comparison and its direct support and counting inputs. The book supplies the finite-sum exposition and hand calculations.

Bernstein–Zelevinsky §§3.2 and 3.5, pp. 450–452, give the local-field mirabolic functors and derivative filtration. Gan–Gross–Prasad §4, Proposition 4.2, p. 121, gives the finite-field filtration, attributing it to Bernstein–Zelevinsky. In the proof of Corollary 4.3, pp. 121–122, they restrict each induced graded piece using $G_{n-1}R_i=P_n$ to obtain the Harish–Chandra product with $E[n-1-i]$. Here $n=k+1$ and $E[k-i]=\Gamma_{k-i}$, with the same regular rank-one and trivial rank-zero conventions. The restriction step applies to an inflated $G_i$ module tensored with the generic character of the unitriangular tail. Its trace uses the positive inducing weight. Irreducible characters span the complex class functions on $G_i$. The corollary itself specializes the derivatives to those of a parabolic product of irreducible cuspidals. The matrix proof shows directly why the restriction step works and also permits the trivial additive character. [Bernstein–Zelevinsky (1977)](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/) · [Gan–Gross–Prasad (2012)](https://www.numdam.org/book-part/AST_2012__346__111_0/)

### 13.4.21 Why every non-open Whittaker cell vanishes

The Whittaker average of a parabolically induced function in [§13.4.8](#1348-why-the-cuspidal-count-exhausts-greens-list) divides into double-coset contributions. A cell can have many terms with nonzero weight and still contribute zero. In rank two over $\mathbb F_2$, the two upper unitriangular matrices in the identity-cell sum have the same diagonal blocks and opposite Whittaker weights. In higher rank the matrix entry that produces cancellation depends on the cell.

**Definitions.** Let $K=\mathbb F_q$, $n=a+b$ with $a,b\ge0$, $G=\mathrm{GL}_n(K)$, and $U=U_n(K)$ the upper unitriangular group. Let $P=P_{a,b}$ stabilize the first coordinate $a$-space and let $\pi:P\to\mathrm{GL}_a(K)\times\mathrm{GL}_b(K)$ take the two diagonal blocks. Its kernel is the upper-right rectangular unipotent subgroup. Rank zero groups contain one element. Use indices $1,\ldots,n$. Write $E_{ij}$ for the matrix unit in row $i$, column $j$. For an additive character $\psi:K\to\mathbb C^\times$, put

$$

s(u)=\sum_{r=1}^{n-1}u_{r,r+1},\qquad
\lambda(u)=\psi(s(u)),\qquad
\operatorname{Wh}_{m,\psi}(f)=\frac{1}{|U_m|}\sum_{u\in U_m}\psi(s(u))^{-1}f(u).

$$

An empty sum is zero. The first superdiagonal of a product in $U$ is the sum of those of its factors, so $\lambda$ is a character.

**Lemma (cell parameters).** The double cosets $U\backslash G/P$ have unique representatives $w_\sigma$, with $w_\sigma e_j=e_{\sigma(j)}$ and $\sigma$ increasing inside each block. Put $A$ at positions in $\sigma(\{1,\ldots,a\})$ and $B$ elsewhere. The words with $a$ letters $A$ and $b$ letters $B$ parametrize all cells. The open word is $B^bA^a$. Every other word contains an adjacent $AB$.

**Proof.** Write $V_r=\langle e_1,\ldots,e_r\rangle$. For an $a$-space $W$, record the $a$ indices $r$ where $\dim(W\cap V_r)$ increases. At each such $r$ choose a vector in $W\cap V_r$ with coefficient one at $e_r$. These vectors form a basis by their distinct last nonzero indices. Make them the corresponding columns of an upper unitriangular matrix $u$ and use standard columns at other indices. Then $W=u w_\sigma V_a$, where $\sigma$ lists the recorded indices and then their complement in increasing order within each list. The dimension profile is invariant under $U$, giving uniqueness, since $G/P$ is the Grassmannian of $a$-spaces. The open chart $W\cap V_b=0$ consists exactly of the spaces with pivot positions $b+1,\ldots,n$. A word with no adjacent $AB$ has all its $B$ letters before all its $A$ letters, because after any $A$ its successor, if present, must also be $A$.

**Proposition (vanishing on every non-open cell).** For every finite field $K$, every nontrivial additive character $\psi$ of $K$, every pair of nonnegative ranks $a,b$, every non-open shuffle $\sigma$, and every function $\Phi:\mathrm{GL}_a(K)\times\mathrm{GL}_b(K)\to\mathbb C$, set $I_\sigma=U\cap w_\sigma P w_\sigma^{-1}$. Then

$$

S_\sigma=\sum_{x\in I_\sigma}\lambda(x)^{-1}\Phi(\pi(w_\sigma^{-1}xw_\sigma))=0.

$$

The same statement holds for any permutation admitting indices $i\le a\lt j$ with $\sigma(j)=\sigma(i)+1$. This stronger form is the local Lean producer's contract.

**Proof.** For a shuffle choose the first adjacent $AB$, at positions $r,r+1$. For the stronger statement take $r=\sigma(i)$ from the given witness. Take $i=\sigma^{-1}(r)$ and $j=\sigma^{-1}(r+1)$. The root subgroup $v(t)=1+tE_{r,r+1}$ for $t\in K$ lies in $I_\sigma$, since $w_\sigma^{-1}v(t)w_\sigma=1+tE_{ij}$ lies in $\ker\pi$. The character on the $U$ side restricts to $\psi(t)$ and the inflated Levi data on the $P$ side are invariant under the root subgroup. Choose $t$ with $\psi(t)\ne1$. Over an extension field $t=1$ may fail to witness the discrepancy.

Extend the summand by zero to $G$ and call it $F$. Right multiplication by $v(t)$ adds $t$ times column $r$ to column $r+1$. It preserves membership in $U$ in both directions, with inverse $v(-t)$. On $U$ it adds $t$ to $s(x)$ because the only affected first-superdiagonal entry is in row $r$, where $x_{rr}=1$. After conjugation it adds $t$ times column $i$ to column $j$. The lower-left and top-left blocks stay fixed because $j\gt a$. On the parabolic support the bottom entries of column $i$ are zero, so the bottom-right block stays fixed too. Both diagonal blocks on this support are invertible by block triangularity. Therefore $F(xv(t))=\psi(t)^{-1}F(x)$ for every $x\in G$, including outside the support. Right translation permutes $G$ and $I_\sigma$. Summation gives $S_\sigma=\psi(t)^{-1}S_\sigma$, and cancellation in $\mathbb C$ gives zero. The support contains the whole root subgroup. With $\Phi=1$, every supported summand has nonzero weight.

**Normalization and the product.** Write $\mathrm{HC}_{a,b}(\Phi)$ for the induction sum of the inflated function, given by
$$
\mathrm{HC}_{a,b}(\Phi)(x)=\frac{1}{|P|}\sum_{y\in G}\widetilde\Phi(y^{-1}xy),
$$
where $\widetilde\Phi$ equals $\Phi\circ\pi$ on $P$ and is zero elsewhere. When $\Phi$ is separately a class function in both variables, the numerator $S_\sigma$ is unchanged if $w_\sigma$ is replaced by $y=u_0w_\sigma p_0$ in the same cell. Make the substitution $x\mapsto u_0xu_0^{-1}$ and use conjugation invariance of $\lambda$ on $U$ and of $\Phi\circ\pi$ on $P$. Above $u_0w_\sigma p_0$, the fiber of $(u,p)\mapsto uw_\sigma p$ consists precisely of $(u_0h,w_\sigma^{-1}h^{-1}w_\sigma p_0)$ for $h\in I_\sigma$. Thus

$$

\operatorname{Wh}_{n,\psi}(\mathrm{HC}_{a,b}(\Phi))
=\sum_\sigma\frac{|Uw_\sigma P|}{|U||P|}S_\sigma
=\sum_\sigma\frac{S_\sigma}{|I_\sigma|}.

$$

The identity lies in each intersection, so the denominators are positive. The Lean producer gives zero for the numerator, and its consumer multiplies by the reciprocal. The evaluation in [§13.4.22](#13422-the-open-whittaker-cell-and-its-exact-weight) gives the remaining term, $\operatorname{Wh}_{a,\psi}(x\mapsto\operatorname{Wh}_{b,\psi}(\Phi(x,-)))$. In particular for $\Phi(x,y)=\alpha(x)\beta(y)$ this is $\operatorname{Wh}_{a,\psi}(\alpha)\operatorname{Wh}_{b,\psi}(\beta)$, the product used in the cuspidal-list induction. The cuspidal degree argument in [§13.4.18](#13418-whittaker-averages-and-the-degree-of-a-green-series) uses the mirabolic decomposition in [§13.4.19](#13419-fourier-decomposition-on-the-finite-mirabolic-group) and the Harish–Chandra comparison in [§13.4.20](#13420-block-diagonal-mirabolic-induction-and-the-gelfandgraev-factor).

**Hand calculation in $\mathrm{GL}_2(\mathbb F_2)$.** Use $(a,b)=(1,1)$, $\psi(t)=(-1)^t$ and $\Phi=1$. The word $AB$ has $w=1$ and $I=\{1,1+E_{12}\}$. The upper-right kernel acts trivially on both Levi blocks and the weights are $1,-1$. The normalized contribution is $(1-1)/2=0$. For $BA$, the swap takes the root to the lower triangle, so $I=\{1\}$ and the contribution is $1$. Since $|G|=6$ and $|U|=|P|=2$, the cell sizes are $2,4$. Directly, induction of $1$ counts fixed lines. The identity fixes three, and $1+E_{12}$ fixes only the kernel line of $E_{12}$. The Whittaker average is $(3-1)/2=1$. With trivial $\psi$ it becomes $(3+1)/2=2$, whereas the product of rank-one averages is still $1$. The non-open numerator becomes $2$ and gives the extra $1$.

**Hand calculation in $\mathrm{GL}_3(\mathbb F_3)$.** Let $\zeta=e^{2\pi i/3}$ and $\psi(t)=\zeta^t$. Write $u=1+xE_{12}+yE_{13}+zE_{23}$. Use the constant character on the rank-one factor and the permutation character on the four lines of $\mathbb F_3^2$ on the rank-two factor. On the latter's upper unitriangular subgroup the character is $f(0)=4$, $f(1)=f(2)=1$, because a nonidentity transvection has one invariant line. The weight is $\zeta^{-(x+z)}$. Conjugation has entries $(w_\sigma^{-1}uw_\sigma)_{ij}=u_{\sigma(i),\sigma(j)}$. The lower-left zero condition gives the complete table.

| Split | Word | Permutation in one-line notation | Support restriction | Rank-two upper entry | Selected root | Intersection size |
|---|---|---|---|---|---|---|
| $(1,2)$ | $ABB$ | $(1,2,3)$ | none | $z$ | $E_{12}$ | $27$ |
| $(1,2)$ | $BAB$ | $(2,1,3)$ | $x=0$ | $y$ | $E_{23}$ | $9$ |
| $(1,2)$ | $BBA$ | $(3,1,2)$ | $y=z=0$ | $x$ | open | $3$ |
| $(2,1)$ | $AAB$ | $(1,2,3)$ | none | $x$ | $E_{23}$ | $27$ |
| $(2,1)$ | $ABA$ | $(1,3,2)$ | $z=0$ | $y$ | $E_{12}$ | $9$ |
| $(2,1)$ | $BAA$ | $(2,3,1)$ | $x=y=0$ | $z$ | open | $3$ |

For $ABB$ and $ABA$ right translation adds $t$ to $x$ alone. For $BAB$ it adds $t$ to $z$ and $tx=0$ to $y$. For $AAB$ it adds $t$ to $z$ and $tx$ to $y$, relabelling the free $y$ and fixing the Levi entry $x$. On either identity cell the numerator is $3(4+\zeta^{-1}+\zeta^{-2})(1+\zeta^{-1}+\zeta^{-2})=0$. On either middle cell it is $(4+1+1)(1+\zeta^{-1}+\zeta^{-2})=0$. The open numerators are $4+\zeta^{-1}+\zeta^{-2}=3$, so for either split the full average is $0/27+0/9+3/3=1$. The parabolic has $2\cdot48\cdot9=864$ elements. The three cell sizes are $864,2592,7776$, summing to $11232=|\mathrm{GL}_3(\mathbb F_3)|$. With trivial $\psi$, the numerators are $54,18,6$. The full average is $6$ and the product of the two block averages is $2$.

**Remarks on coverage and source scope.**

| Range | Exhaustion and conclusion |
|---|---|
| $a,b>0$ | Exactly $\binom{a+b}{a}-1$ non-open cells. Every word containing an adjacent $AB$ has the required root and vanishes for all $\Phi$ and nontrivial $\psi$. |
| $a=0$ or $b=0$ | One open word, with $P=G$, $I=U$ and no cross-block root. The product reduces to multiplication by the value on the rank-zero block. |
| $n=0,1$ | Only endpoint splits occur. The Whittaker average is evaluation at the identity. |
| $n=2$, positive blocks | One non-open cell, the identity cell, for every $q$. |
| Trivial $\psi$, positive blocks | With $\Phi=1$ every non-open numerator is the intersection size and every normalized term is $1$. |
| Arbitrary $\Phi$ | Cell cancellation holds. The assembly by double-coset representatives uses separate conjugation invariance. |

[Lean, read] The Alpöge–Claude archive A2 (SHA-256 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc) gives the prime-field proof in **Proofs/FlagMeasures/WhittakerTermEqZero.lean:118–149**, relative to **lean/src/Development/AbelianVarietyTheory/**. The lemma `supFrom_of_col` (70–90) gives the change of the superdiagonal sum. The vanishing proof expands the column identities, reindexes by right multiplication and cancels in $\mathbb C$. The adjacent-pair criterion is **Proofs/FlagMeasures/ShuffleNoDescentIffOpen.lean:8–72**. The consumer is **Proofs/InertiaEigenvalues/WhittakerDimensionHarishChandraInductionMul.lean:131–184**. Its non-open branch obtains $i\lt a\le j$ and $\sigma(j)=\sigma(i)+1$ in zero-based indexing. Its open branch calls **OpenCell.openCell**. The source reading is local R3. The finite-field proof received same-source initial review. [Source ledger](../sources/SOURCES.md#p16-the-two-block-whittaker-average). The proof above covers arbitrary finite fields. The archived declaration uses $\mathbb Z/p\mathbb Z$ for prime $p$.

The top-order case $k=a+b$ of Gan–Gross–Prasad (2012), §4, Proposition 4.1 gives literature precedent for the product. Only $i=a$ contributes because derivative orders above the rank give zero (equivalently, the filtration ranges over $0\le i\le a$ and $0\le k-i\le b$). Their derivative of order $m$ for rank $m$ is the quotient for the same upper unitriangular character $\psi_m$. Over $\mathbb C$ its dimension equals the trace of the character projector defining the Whittaker average. This identifies the product for representation characters with positive block ranks and nontrivial $\psi$. Products of irreducible characters span the separately invariant functions. Gan–Gross–Prasad trace the derivative rule to Bernstein–Zelevinsky (1977), Lemma 4.5, for non-Archimedean local fields. [Gan–Gross–Prasad, pp. 120–121](https://www.numdam.org/item/AST_2012__346__111_0.pdf) · [Bernstein–Zelevinsky, p. 455](https://www.numdam.org/article/ASENS_1977_4_10_4_441_0.pdf)

### 13.4.22 The open Whittaker cell and its exact weight

The non-open calculation in [§13.4.21](#13421-why-every-non-open-whittaker-cell-vanishes) removes all but one double-coset term when the additive character is nontrivial. To evaluate the survivor we need its intersection with the upper unitriangular group. The sizes of the ambient unipotent group and the parabolic enter the preceding double-coset calculation. Here the same bijection gives the summation variables and the denominator.

For a first example, in rank two with split $(1,1)$, the open representative swaps the two coordinates. It sends the upper off-diagonal entry of a unitriangular matrix to the lower off-diagonal entry. The parabolic support equation forces that entry to vanish, leaving a single matrix. In split $(2,1)$ the open intersection can contain a nonidentity transvection. Its position in the global upper triangle determines the character it carries.

**Definition.** Let $K$ be any finite field of size $q$, let $a,b$ be nonnegative integers, and set $n=a+b$. Write $G_m=\mathrm{GL}_m(K)$ and $U_m$ for its upper unitriangular subgroup. At rank zero both groups have one element. Let $P=P_{a,b}$ be the block upper triangular subgroup and $\pi:P\to G_a\times G_b$ its ordered diagonal-block projection. With $\psi:K\to\mathbb C^\times$ any additive character, use

$$
s_m(x)=\sum_{1\le i<m}x_{i,i+1},
\qquad \lambda_m(x)=\psi(s_m(x)),
\qquad W_m(f)=\frac{1}{|U_m|}\sum_{x\in U_m}\lambda_m(x)^{-1}f(x).
$$

Empty superdiagonals contribute zero. The open representative $w$ sends $e_j$ to $e_{b+j}$ for $1\le j\le a$ and sends $e_{a+k}$ to $e_k$ for $1\le k\le b$. It reverses the order of the blocks while preserving order within each block. We label the *input* column blocks by $a,b$ and the *output* row blocks by $b,a$, so

$$
w=\begin{pmatrix}0_{b\times a}&I_b\\ I_a&0_{a\times b}\end{pmatrix},
\qquad w^{-1}=w^{\mathsf T}.
$$

**Lemma (support, Levi coordinates and weight).** The map $(A,B)\mapsto\operatorname{diag}(B,A)$ is a group isomorphism from $U_a\times U_b$ onto $I=U_n\cap wPw^{-1}$. Its inverse at $x$ is $\pi(w^{-1}xw)$. On this intersection $\lambda_n(x)^{-1}=\lambda_a(A)^{-1}\lambda_b(B)^{-1}$.

**Proof.** Relative to the split $(b,a)$ every $x\in U_n$ has the unique form

$$
x=\begin{pmatrix} B&C\\0&A\end{pmatrix},
\qquad B\in U_b,\quad A\in U_a,\quad C\in M_{b\times a}(K).
$$

Relative to the split $(a,b)$ its conjugate is

$$
w^{-1}xw=\begin{pmatrix}A&0\\ C&B\end{pmatrix}.
$$

Indeed, right multiplication by $w$ lists the last $a$ columns first, then the first $b$, and left multiplication by $w^{\mathsf T}$ makes the matching change to rows. Thus the support equations in the original coordinates are $x_{i,b+j}=0$ for every $1\le i\le b$ and $1\le j\le a$. They say exactly $C=0$. The two diagonal blocks are upper triangular with diagonal entries one, hence have determinant one. On the support they define the actual Levi units. Conversely any pair $(A,B)$ gives an element of the support, and multiplication of block diagonal matrices is componentwise. The intersection contains the identity, and its order is $|U_a||U_b|=q^{\binom a2+\binom b2}$ by the free strict upper entries in each block.

When both blocks are positive, the superdiagonal at the cut, $x_{b,b+1}$, is zero. The entries before the cut are the superdiagonal of $B$, and those after it are the superdiagonal of $A$. Hence $s_n(x)=s_a(A)+s_b(B)$. When a block has size zero there is no cut, and the same formula holds with its empty sum. Apply additivity of $\psi$ and take inverses in $\mathbb C^\times$. $\square$

**Proposition (the open contribution).** For every $K,a,b,\psi$ as above and every function $\Phi:G_a\times G_b\to\mathbb C$, the numerator and its normalization are

$$
\begin{aligned}
S_w&=\sum_{x\in I}\lambda_n(x)^{-1}\Phi(\pi(w^{-1}xw))\\
&=\sum_{A\in U_a}\sum_{B\in U_b}\lambda_a(A)^{-1}\lambda_b(B)^{-1}\Phi(A,B),\\
\frac{S_w}{|I|}&=W_a\bigl(A\mapsto W_b(B\mapsto\Phi(A,B))\bigr).
\end{aligned}
$$

For $\Phi(A,B)=\alpha(A)\beta(B)$ the last expression is $W_a(\alpha)W_b(\beta)$.

**Proof.** A sum over $G_n$ with the joint $U_n$ and parabolic membership guard is the sum over $I$, by zero extension. Transport it along the lemma's bijection, which gives the displayed double sum term by term. Divide first by $|U_b|$ inside and then by $|U_a|$ outside, using the order proved by that same bijection. In the separated case pull $\alpha(A)$ out of the inner average and its constant result $W_b(\beta)$ out of the outer average. This proves the finite-field assertion directly by matrix identities and finite summation. At $a=0$ or $b=0$, $w$ is the identity, $P=G_n$, and $I=U_n$. The rank-zero average evaluates at the rank-zero identity. If $a=b=0$, the numerator is the sole value of $\Phi$ and the denominator is one. $\square$

**Where class invariance enters.** The proposition uses a fixed $w$ and permits arbitrary $\Phi$, even with trivial $\psi$. To use the double-coset normalization of [§13.4.21](#13421-why-every-non-open-whittaker-cell-vanishes), one needs the inner sum to be constant as the induction variable runs through $UwP$. Replacing $w$ by $wp$ conjugates the Levi coordinates by $\pi(p)$. Separate conjugacy invariance of $\Phi$ in the two arguments suffices because the Levi projection takes values in a direct product. Replacing $w$ by $u_0w$ uses conjugacy invariance of the one-dimensional character on $U_n$. With those class invariances and nontrivial $\psi$, §13.4.21 supplies the sum over cells and the non-open vanishing. This gives the full identity

$$
W_n(\mathrm{HC}_{a,b}(\Phi))
= W_a\bigl(A\mapsto W_b(B\mapsto\Phi(A,B))\bigr)
$$

for every finite field, nonnegative $a,b$, nontrivial $\psi$, and separately conjugation-invariant $\Phi$.

**Hand calculation over $\mathbb F_3$.** Write $\zeta=e^{2\pi i/3}$ and $\psi(t)=\zeta^t$. For the positive split $(1,1)$, take the class functions $\alpha(z)=2$ and $\beta(z)=3$ on $G_1$ and put

$$
u(t)=\begin{pmatrix}1&t\\0&1\end{pmatrix},\quad
w=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
w^{-1}u(t)w=\begin{pmatrix}1&0\\t&1\end{pmatrix}.
$$

The three $t$ values $0,1,2$ give weights $1,\zeta^2,\zeta$, respectively, before the support guard. The last two are excluded. The remaining pair is $(1,1)$, with numerator $6$, denominator $1$, and result $6=2\cdot3$. The ambient denominator $|U_2|=3$ would give $2$. The parabolic has two independent nonzero diagonal entries and three upper entries, so its order is $12$ and that denominator would give $1/2$.

The sign test uses the endpoint $(2,0)$ in this same group. Now $w=1$, every $u(t)$ belongs to $I$, and its Levi pair is $(u(t),I_0)$. Take $\alpha$ to be the indicator of $u(1)$ and $\beta(I_0)=1$. The three supported terms are $0,\zeta^2,0$, giving $\zeta^2/3$. Using $\psi$ in place of its inverse gives $\zeta/3$, a different value. This test concerns the fixed-representative producer, whose exact domain includes this input. For $(0,2)$ the same computation places the indicator on the second factor and gives the same result. For the positive split both rank-one weights are trivial, so that split cannot distinguish the sign.

**Hand calculation over $\mathbb F_2$.** For $(a,b)=(2,1)$ use $\psi(t)=(-1)^t$ and

$$
x(r,s,t)=\begin{pmatrix}1&r&s\\0&1&t\\0&0&1\end{pmatrix},
\quad w=\begin{pmatrix}0&0&1\\1&0&0\\0&1&0\end{pmatrix},
\quad w^{-1}x(r,s,t)w=\begin{pmatrix}1&t&0\\0&1&0\\r&s&1\end{pmatrix}.
$$

Among the eight triples exactly $(0,0,0)$ and $(0,0,1)$ satisfy the equations $r=s=0$. Their Levi pairs are $(I_2,1)$ and $(I_2+E_{12},1)$, with weights $1,-1$. Let $\alpha$ count fixed lines in $K^2$ and $\beta=1$. The identity fixes all three lines, and the transvection sends $e_2$ to $e_1+e_2$ and interchanges those two lines, fixing only $Ke_1$. Thus the supported terms are $3,-1$, giving numerator $2$, denominator $2$, and value $1=(3-1)/2\cdot1$. Using $|U_3|=8$ gives $1/4$. Using $|P|=24$ gives $1/12$ because the Levi has order $6$ and the upper rectangle has four choices. Reading the global entry $x_{12}$ alone instead of $x_{12}+x_{23}$ gives weights $1,1$ and value $2$. In characteristic two inversion of the character produces the same character, so the wrong-slot test detects a different error from the sign test over $\mathbb F_3$.

The same matrices show why the representative argument has a class-function premise. Instead take $\alpha$ to be the indicator of $T=I_2+E_{12}$. The normalized value at $w$ is $-1/2$. Let $p=\operatorname{diag}(J,1)$ with $J$ the rank-two coordinate swap. At $wp$ the intersection is unchanged, but the first Levi coordinates become $I_2$ and $J^{-1}TJ=I_2+E_{21}$. Neither equals $T$, giving zero. The fixed-representative identity and the need for a premise for representative independence are compatible.

**Rank zero.** Over $\mathbb F_2$, take $(a,b)=(0,0)$ and $\Phi(I_0,I_0)=7$. The empty matrix is the unique supported group element. Its weight is $1$, and both the normalized contribution and the nested average are $7$.

**Return to the consumers.** In `wh_hcT`, `coe_toG` justifies the use of the actual Levi units in the parabolic pairing, and `wh_eq` exposes the ambient inverse-weight sum. The double-coset identity inserts each intersection denominator. The open branch calls `openCell` and the non-open branch calls `whittaker_term_eq_zero` before multiplying by the reciprocal. In `wh_hc` the external product specializes the nested average, with separate class invariance supplied by the two class functions. The list induction applies `wh_hcT` to a head and an induced tail, using the rank-zero average for the empty list. [§13.4.8](#1348-why-the-cuspidal-count-exhausts-greens-list) uses this identity for its generic-constituent and counting arguments. The representation-level calculation in [§13.4.25](#13425-why-the-levi-whittaker-space-is-a-line) uses the same Whittaker projector convention. Its two actual consumers use the separate degenerate Mackey formula together with the Levi dimension-one result.

**Reading note.** [Lean, read] The prime-field proof is Alpöge–Claude, A2 archive SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. In `src/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfUniUp.lean`, `coe_toG` (22–26) selects the invertible branch, and `wh_eq` (52–62) expands the group algebra projector pairing to a filtered inverse-weight average. The private support lemma at 155–181 and the block-entry and reconstruction proofs at 200–328 justify the two directions of the reindexing. The guarded entry sums at 332–378 include the zero-block cases. The producer `openCell` (384–458) uses the same inverse maps for the cardinality and the weighted sum. The local reading covers these bodies over prime $\mathbb Z/g\mathbb Z$. The proof above separately establishes the statement over every finite field. Gan–Gross–Prasad give a literature precedent for the assembled product via the highest derivative. Their Proposition 4.1 gives a filtration for the derivative of an induced representation. At order $a+b$, only orders $a,b$ on the factors contribute. In complex finite-group representations the inverse-weight projector identifies the character coinvariants with the corresponding eigenspace, and its trace gives the average. Irreducible characters span class functions in each variable. The article credits the derivative rule to Bernstein–Zelevinsky's local-field result and explains its finite-field use. The direct open-cell proof here follows the archive. [Gan–Gross–Prasad, §4, pp. 120–121](https://www.numdam.org/item/AST_2012__346__111_0.pdf) · [Bernstein–Zelevinsky, Lemma 4.5](https://www.numdam.org/article/ASENS_1977_4_10_4_441_0.pdf)

**Review and scope.** The fixed-cell result received independent review. The shuffle enumeration on this path uses monomial existence from [§13.4.23](#13423-column-reduction-and-the-unique-monomial-core-bruhat-decomposition). The underlying Mathlib proofs for the finite reindexing and triangular determinant are cited inputs [Lean]. The Lean kernel replay and transitive dependency cone remain [Open]. [Source ledger](../sources/SOURCES.md#p16-the-two-block-whittaker-average).

For the application of this product to cuspidal lists and their degrees, see [§13.4.18](#13418-whittaker-averages-and-the-degree-of-a-green-series).

### 13.4.23 Column reduction and the unique monomial-core Bruhat decomposition

[§§13.4.21–22](#13421-why-every-non-open-whittaker-cell-vanishes) evaluate a two-block Whittaker average by choosing shuffle representatives and computing each contribution. The archive obtains those representatives from a matrix theorem over an arbitrary field. It writes each invertible matrix as $g=uMu'$ with upper unitriangular factors and a uniquely determined monomial matrix $M$.

Right multiplication by $I_n+\alpha E_{k,c}$ with $k<c$ adds a multiple of an earlier column to a later one. If the columns reach the same bottom row, a suitable multiple cancels the later bottom entry. A minimum of the sum of column heights therefore has distinct bottom pivots. The pivot positions and values record the permutation and the scalars of the monomial core. A stabilizer measures how the two unitriangular factors can vary. In [§13.4.24](#13424-degenerate-whittaker-eigenspaces-on-parabolic-mackey-cells), existence supplies permutation representatives in the opposite orientation, $P\backslash G/U$.

#### Worked examples

To match matrix arrays on the page with Lean's zero-based index type $\mathrm{Fin}\,n = \{0,\dots,n-1\}$, we write $1,\dots,n$ for row and column numbers in hand calculations and note the shift $r = a_{\mathrm{Lean}}+1$: in Lean, a strict upper bound $f(c)\in\mathbb N$ satisfying $(gu)_{a,c}=0$ for all $a\ge f(c)$ with sharpness at $s(c)+1 = f(c)$ means in $1$-based coordinates that $f(c)\in\{1,\dots,n\}$ is the **largest (lowest on the page) row index carrying a nonzero entry in column $c$**, and $N = \sum_{c=1}^n f(c)$ is the sum of those bottom pivot row numbers.

**Example 1 (Two-step height collision, unique monomial core, and non-unique unipotent factors in $\mathrm{GL}_3(\mathbb F_3)$).** Over $\mathbb F_3 = \{0,1,2\}$, consider

$$
g = \begin{pmatrix} 2 & 0 & 1 \\ 2 & 1 & 1 \\ 0 & 1 & 2 \end{pmatrix}, \qquad \det g = 2(2-1) - 0 + 1(2-0) = 4 \equiv 1 \pmod 3.
$$

At $v_0 = I_3$, the lowest nonzero row indices of the three columns of $g$ are $f^{(0)} = (2,3,3)$, with height sum $N_0 = 2+3+3 = 8$. Columns $k=2 < c=3$ collide at row $3$, where $g_{3,2}=1$ and $g_{3,3}=2$. Set $\alpha_1 = -g_{3,3}/g_{3,2} = -2/1 \equiv 1 \pmod 3$ and right-multiply by the upper-right transvection $t_1 = I_3 + E_{2,3}\in U_3(\mathbb F_3)$:

$$
H_1 = g\,t_1 = \begin{pmatrix} 2 & 0 & 1 \\ 2 & 1 & 1 \\ 0 & 1 & 2 \end{pmatrix}\begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix} = \begin{pmatrix} 2 & 0 & 1 \\ 2 & 1 & 2 \\ 0 & 1 & 0 \end{pmatrix}.
$$

Now the bottom nonzero row profile drops to $f^{(1)} = (2,3,2)$ with $N_1 = 7 < 8$, exposing a second collision at row $2$ between columns $k=1 < c=3$, where $(H_1)_{2,1}=2$ and $(H_1)_{2,3}=2$. Set $\alpha_2 = -(H_1)_{2,3}/(H_1)_{2,1} = -2/2 \equiv 2 \pmod 3$ and apply $t_2 = I_3 + 2E_{1,3}\in U_3(\mathbb F_3)$:

$$
v = t_1 t_2 = \begin{pmatrix} 1 & 0 & 2 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix}, \qquad H = g\,v = H_1 t_2 = \begin{pmatrix} 2 & 0 & 2 \\ 2 & 1 & 0 \\ 0 & 1 & 0 \end{pmatrix}.
$$

The bottom nonzero rows of $H$ are $f^{(2)} = (2,3,1)$, which are pairwise distinct and achieve the global minimum $N_{\min} = 1+2+3 = 6$ across all $27$ matrices in $U_3(\mathbb F_3)$. Reading the bottom nonzero position and value in each column gives the unique permutation $\sigma = (2,3,1)$ in one-line notation ($0$-based $0\mapsto 1,\,1\mapsto 2,\,2\mapsto 0$) and the unique torus tuple $d = (H_{2,1}, H_{3,2}, H_{1,3}) = (2,1,2)\in (\mathbb F_3^\times)^3$.

To isolate the monomial matrix $\operatorname{mono}(\sigma,d)$, one either clears the entries above each column pivot by left upper-right row operations $(I_3 - E_{1,2})(I_3 - E_{2,3})H = \operatorname{mono}(\sigma,d)$ or evaluates the closed ratio formula $u_{a,b} = H_{a,\sigma^{-1}(b)} / H_{b,\sigma^{-1}(b)}$ from `exists_decomp` with $\sigma^{-1} = (3,1,2)$:

$$
u = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix}, \qquad \operatorname{mono}(\sigma,d) = \begin{pmatrix} 0 & 0 & 2 \\ 2 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix}, \qquad u' = v^{-1} = \begin{pmatrix} 1 & 0 & 1 \\ 0 & 1 & 2 \\ 0 & 0 & 1 \end{pmatrix},
$$

satisfying $u\,\operatorname{mono}(\sigma,d)\,u' = H\,v^{-1} = g$. The pair $(u,u')$ varies because $1<2$ is a non-inversion of $\sigma$ with $\sigma(1)=2 < 3=\sigma(2)$, so $\ell(\sigma)=2 < \binom{3}{2}$. For every $t\in\mathbb F_3$, the upper-right root commutation $(I_3 + t E_{2,3})\,\operatorname{mono}(\sigma,d) = \operatorname{mono}(\sigma,d)\,(I_3 + (d_2/d_1)t E_{1,2}) = \operatorname{mono}(\sigma,d)\,(I_3 + 2t E_{1,2})$ produces

$$
u_t = u(I_3 + t E_{2,3}) = \begin{pmatrix} 1 & 1 & t \\ 0 & 1 & 1+t \\ 0 & 0 & 1 \end{pmatrix}, \qquad u'_t = (I_3 - 2t E_{1,2})u' = \begin{pmatrix} 1 & t & 1+2t \\ 0 & 1 & 2 \\ 0 & 0 & 1 \end{pmatrix}.
$$

As $t$ runs over $\{0,1,2\}$, these $q^{\binom{3}{2}-\ell(\sigma)} = 3^{3-2} = 3$ pairs exhaust all solutions to $u_t\,\operatorname{mono}(m)\,u'_t = g$ in $U_3(\mathbb F_3)\times (S_3\times(\mathbb F_3^\times)^3)\times U_3(\mathbb F_3)$, all sharing $m=((2,3,1),(2,1,2))$. Passing $\sigma=(2,3,1)$ to `ExistsUniqueShuffle` sorts the first-block image $\sigma(\{1,\dots,a\})$ and its complement individually: for $(a,b)=(2,1)$, $\sigma(\{1,2\})=\{2,3\}$ is already increasing and yields the open shuffle $(2,3,1)$ (word $BAA$); for $(a,b)=(1,2)$, $\sigma(\{1\})=\{2\}$ and complement $\{1,3\}$ yield the middle shuffle $(2,1,3)$ (word $BAB$ in the $\mathrm{GL}_3(\mathbb F_3)$ table of [§13.4.21](#13421-why-every-non-open-whittaker-cell-vanishes)).

**Example 2 (Three-step cascade over $\mathbb F_4$, unique factors on the open Borel cell, and shuffle reordering).** Let $\mathbb F_4 = \mathbb F_2[\omega]/(\omega^2+\omega+1) = \{0,1,\omega,\omega^2\}$, where characteristic $2$ gives $-x = x$ and $\omega^{-1} = \omega^2 = \omega+1$. Take

$$
g = \begin{pmatrix} \omega & \omega^2 & 1 \\ \omega & 1 & 1 \\ \omega & \omega & \omega^2 \end{pmatrix} \in \mathrm{GL}_3(\mathbb F_4), \qquad \det g = \omega(\omega^2+\omega) + \omega^2(\omega^3+\omega) + (\omega^2+\omega) = 1 \ne 0.
$$

Initially all three columns reach row $3$, so $f^{(0)} = (3,3,3)$ and $N_0 = 9$. Three upper-right transvections resolve the cascade:

1. Columns $k=1<c=2$ collide at row $3$: $\alpha_1 = g_{3,2}/g_{3,1} = \omega/\omega = 1$, $t_1 = I_3 + E_{1,2}$, giving $H_1 = g t_1$ with second column $(\omega^2+\omega, 1+\omega, \omega+\omega)^{\mathsf T} = (1,\omega^2,0)^{\mathsf T}$ and $f^{(1)}=(3,2,3)$, $N_1=8$.
2. Columns $k=1<c=3$ collide at row $3$: $\alpha_2 = (H_1)_{3,3}/(H_1)_{3,1} = \omega^2/\omega = \omega$, $t_2 = I_3 + \omega E_{1,3}$, giving $H_2 = H_1 t_2$ with third column $(1+\omega^2, 1+\omega^2, \omega^2+\omega^2)^{\mathsf T} = (\omega,\omega,0)^{\mathsf T}$ and $f^{(2)}=(3,2,2)$, $N_2=7$.
3. Columns $k=2<c=3$ now collide at row $2$: $\alpha_3 = (H_2)_{2,3}/(H_2)_{2,2} = \omega/\omega^2 = \omega^2$, $t_3 = I_3 + \omega^2 E_{2,3}$, giving

$$
v = t_1 t_2 t_3 = \begin{pmatrix} 1 & 1 & 1 \\ 0 & 1 & \omega^2 \\ 0 & 0 & 1 \end{pmatrix}, \qquad H = g\,v = \begin{pmatrix} \omega & 1 & 1 \\ \omega & \omega^2 & 0 \\ \omega & 0 & 0 \end{pmatrix},
$$

with $f^{(3)} = (3,2,1)$ and $N_{\min}=6$. The unique monomial core is the longest Weyl element $\sigma = (3,2,1)$ ($0$-based $0\mapsto 2,\,1\mapsto 1,\,2\mapsto 0$) with $d = (\omega,\omega^2,1)$. Because every pair $i<j$ is inverted by $\sigma$ ($\ell(\sigma)=3=\binom{3}{2}$), the stabilizer $U_3(\mathbb F_4)\cap \operatorname{mono}(\sigma,d)\,U_3(\mathbb F_4)\,\operatorname{mono}(\sigma,d)^{-1} = \{I_3\}$ is trivial, and the unitriangular factors

$$
u = \begin{pmatrix} 1 & \omega & 1 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix}, \qquad u' = v^{-1} = \begin{pmatrix} 1 & 1 & \omega \\ 0 & 1 & \omega^2 \\ 0 & 0 & 1 \end{pmatrix}
$$

are **strictly unique** ($4^{3-3}=1$). Under the parabolic split $(a,b)=(2,1)$, however, $\sigma$ sends $\{1,2\}$ to $\{3,2\}$ in decreasing order; `ExistsUniqueShuffle` sorts $\{3,2\}$ to $\{2,3\}$ to form the $(2,1)$-shuffle $\sigma_{\mathrm{sh}}=(2,3,1)$ and folds the internal coordinate swap into a non-upper-triangular Levi block inside $P_{2,1}(\mathbb F_4)$:

$$
g = u\,\operatorname{pm}(2,3,1)\,p, \qquad p = \operatorname{pm}(2,3,1)^{-1}\operatorname{mono}(\sigma,d)\,u' = \begin{pmatrix} 0 & \omega^2 & \omega \\ \omega & \omega & \omega^2 \\ 0 & 0 & 1 \end{pmatrix} \in P_{2,1}(\mathbb F_4).
$$

#### Definitions

Let $F$ be any field and $n\in\mathbb N$, and index matrices in $M_n(F)$ by $\mathrm{Fin}\,n = \{0,\dots,n-1\}$ with its standard linear order (`ExistsColReduced.lean:7`, `DefGroup.lean:138–169`).

1. **Upper unitriangular subgroup (`unip`).** Define $\operatorname{unip}(F,n)\le \mathrm{GL}_n(F)$ to be the subgroup of invertible matrices $u\in\mathrm{GL}_n(F)$ whose underlying matrix satisfies $u_{i,j}=0$ whenever $j<i$ (`unip_lower`) and $u_{i,i}=1$ for every $i\in\mathrm{Fin}\,n$ (`unip_diag`). Conversely (`mem_unip_of`, `ExistsColReduced.lean:51–56`), any matrix $A\in M_n(F)$ satisfying $A_{i,j}=0$ for $j<i$ and $A_{i,i}=1$ has $\det A = \prod_{i\in\mathrm{Fin}\,n} A_{i,i} = 1\ne 0$ in the field $F$ (`Matrix.det_of_upperTriangular`) and therefore lifts via `mkOfDetNeZero` to a unique element $u\in\operatorname{unip}(F,n)$ with underlying matrix $A$. For $k<c$ in $\mathrm{Fin}\,n$ and $\alpha\in F$, the elementary transvection $T_{k,c}(\alpha) = I_n + \alpha E_{k,c}$ (`Matrix.transvection k c α`) satisfies both conditions because $(k,c)$ lies strictly above the diagonal, hence lifts into $\operatorname{unip}(F,n)$.
2. **Monomial data and matrices (`mono`).** A **monomial datum** of rank $n$ over $F$ is a pair $m = (\sigma, d) \in \operatorname{Perm}(\mathrm{Fin}\,n) \times (\mathrm{Fin}\,n \to F^\times)$. Its **monomial matrix** (`ExistsColReduced.lean:15–16`) is

$$
\operatorname{mono}(\sigma,d)_{a,c} = \begin{cases} d(c), & \text{if } a = \sigma(c), \\ 0, & \text{if } a \ne \sigma(c), \end{cases} \qquad a,c\in\mathrm{Fin}\,n,
$$

where $d(c)\in F^\times$ is coerced to $F$. At $n=0$, $\mathrm{Fin}\,0$ is empty, $\operatorname{Perm}(\mathrm{Fin}\,0)\times (\mathrm{Fin}\,0\to F^\times)$ has a single element, and $\mathrm{GL}_0(F)$ and $\operatorname{unip}(F,0)$ are trivial one-element groups.
3. **Column height bounds and column-reduced matrices.** For $g\in\mathrm{GL}_n(F)$ and $N\in\mathbb N$, define the height-sum predicate (`ExistsColReduced.lean:63–64`)

$$
P_g(N) :\iff \exists u\in\operatorname{unip}(F,n),\;\exists f:\mathrm{Fin}\,n\to\mathbb N,\quad \sum_{c\in\mathrm{Fin}\,n} f(c) = N \;\land\; \forall a,c\in\mathrm{Fin}\,n,\; f(c)\le a \implies (gu)_{a,c}=0.
$$

A matrix $H\in M_n(F)$ is **column-reduced** with pivot permutation $\sigma\in\operatorname{Perm}(\mathrm{Fin}\,n)$ if $H_{\sigma(c),c}\ne 0$ for every $c\in\mathrm{Fin}\,n$ and $H_{a,c}=0$ whenever $\sigma(c) < a$.

#### Lemmas, main theorem, and proofs

**Lemma 13.4.23.1 (Finite-order permutation rigidity and two-sided monomial action; `ExistsColReduced.lean:9–29`).** Let $F$ be a field and $n\in\mathbb N$.

1. (*`perm_eq_of_le`*) If $\tau\in\operatorname{Perm}(\mathrm{Fin}\,n)$ satisfies $\tau(b)\le b$ for every $b\in\mathrm{Fin}\,n$, then $\tau(b)=b$ for every $b\in\mathrm{Fin}\,n$.
2. (*`mul_mono` and `mono_mul`*) For every $A\in M_n(F)$, every $m=(\sigma,d)\in\operatorname{Perm}(\mathrm{Fin}\,n)\times(\mathrm{Fin}\,n\to F^\times)$, and all $a,c\in\mathrm{Fin}\,n$,

$$
(A\,\operatorname{mono}(m))_{a,c} = A_{a,\sigma(c)}\,d(c), \qquad (\operatorname{mono}(m)\,A)_{a,c} = d(\sigma^{-1}(a))\,A_{\sigma^{-1}(a),c}.
$$

**Proof.** For (1), reindexing the sum of natural-number values along the bijection $\tau$ gives $\sum_{i\in\mathrm{Fin}\,n} \tau(i) = \sum_{i\in\mathrm{Fin}\,n} i$ (`Equiv.sum_comp`). Because $\tau(i)\le i$ holds termwise in $\mathbb N$ and $\mathbb N$ is an ordered cancellative commutative monoid, equality of the finite sums forces termwise equality $\tau(b)=b$ at every $b\in\mathrm{Fin}\,n$ (`Finset.sum_eq_sum_iff_of_le`).

For (2), expanding matrix multiplication on the right gives $(A\,\operatorname{mono}(m))_{a,c} = \sum_{k\in\mathrm{Fin}\,n} A_{a,k}\operatorname{mono}(m)_{k,c}$, in which only $k=\sigma(c)$ survives. On the left, $(\operatorname{mono}(m)\,A)_{a,c} = \sum_{k\in\mathrm{Fin}\,n} \operatorname{mono}(m)_{a,k} A_{k,c}$; since $a=\sigma(k)$ is equivalent to $k=\sigma^{-1}(a)$, every term with $k\ne \sigma^{-1}(a)$ vanishes (`Finset.sum_eq_single`), leaving $d(\sigma^{-1}(a))\,A_{\sigma^{-1}(a),c}$. $\square$

**Lemma 13.4.23.2 (Uniqueness of the monomial core; `mono_unique`, `ExistsColReduced.lean:31–50`).** Let $F$ be a field, $n\in\mathbb N$, $m=(\sigma,d)$ and $m'=(\sigma',d')$ monomial data, and $u,u'\in\operatorname{unip}(F,n)$. If $u\,\operatorname{mono}(m) = \operatorname{mono}(m')\,u'$ as matrices in $M_n(F)$, then $m = m'$.

**Proof.** Fix any $b\in\mathrm{Fin}\,n$ and evaluate both sides of $u\,\operatorname{mono}(m) = \operatorname{mono}(m')\,u'$ at row $a=\sigma(b)$ and column $c=b$. By Lemma 13.4.23.1(2) and $u_{\sigma(b),\sigma(b)}=1$ (`unip_diag`), the left-hand entry equals $u_{\sigma(b),\sigma(b)}\,d(b) = d(b)$. Put $\tau = (\sigma')^{-1}\circ\sigma \in \operatorname{Perm}(\mathrm{Fin}\,n)$ (`m.1.trans m'.1.symm`), so $\tau(b) = (\sigma')^{-1}(\sigma(b))$. By Lemma 13.4.23.1(2), the right-hand entry equals $d'(\tau(b))\,u'_{\tau(b),b}$, yielding the key relation

$$
d(b) = d'(\tau(b))\,u'_{\tau(b),b} \qquad (\forall b\in\mathrm{Fin}\,n).
$$

Suppose toward a contradiction that $\tau(b) \not\le b$ for some $b$, so $b < \tau(b)$. Because $u'\in\operatorname{unip}(F,n)$ is upper unitriangular, `unip_lower` gives $u'_{\tau(b),b} = 0$, whence $d(b) = d'(\tau(b))\cdot 0 = 0$, contradicting $d(b)\in F^\times$. Therefore $\tau(b)\le b$ for every $b\in\mathrm{Fin}\,n$. Lemma 13.4.23.1(1) gives $\tau(b)=b$, that is, $(\sigma')^{-1}(\sigma(b))=b$ for all $b$. Applying $\sigma'$ yields $\sigma(b)=\sigma'(b)$ for all $b$, so $\sigma=\sigma'$. Substituting $\tau(b)=b$ back into the key relation and using $u'_{b,b}=1$ (`unip_diag`) gives $d(b) = d'(b)\cdot 1 = d'(b)$ in $F$, hence in $F^\times$ (`Units.ext`), so $m=m'$. $\square$

**Lemma 13.4.23.3 (Column-reduced existence via height-sum minimization; `exists_col_reduced`, `ExistsColReduced.lean:58–140`).** For every field $F$, every $n\in\mathbb N$, and every $g\in\mathrm{GL}_n(F)$, there exist $u\in\operatorname{unip}(F,n)$ and $\sigma\in\operatorname{Perm}(\mathrm{Fin}\,n)$ such that $H = gu$ satisfies $H_{\sigma(c),c}\ne 0$ for all $c\in\mathrm{Fin}\,n$ and $H_{a,c}=0$ whenever $\sigma(c) < a$.

**Proof.** Taking $u=1\in\operatorname{unip}(F,n)$ and the constant bound $f(c)=n$ shows $P_g(n^2)$: for every $a\in\mathrm{Fin}\,n$ we have $a<n$, so the premise $n\le a$ is impossible (`hex`). By well-ordering of $\mathbb N$, let $N_{\min} = \operatorname{Nat.find}(\mathrm{hex})$ be the least natural number satisfying $P_g$, and choose witnesses $u\in\operatorname{unip}(F,n)$ and $f:\mathrm{Fin}\,n\to\mathbb N$ with $\sum_{c\in\mathrm{Fin}\,n} f(c) = N_{\min}$ and $(gu)_{a,c}=0$ for all $a\ge f(c)$.

*Step 1: Strict positivity $f(c)>0$ (`hpos`, lines 68–76).* Suppose $f(c)=0$ for some $c\in\mathrm{Fin}\,n$. Then $0\le a$ holds for every $a\in\mathrm{Fin}\,n$, so $(gu)_{k,c}=0$ for all $k\in\mathrm{Fin}\,n$. Evaluating the $(c,c)$ entry of $(gu)^{-1}(gu) = I_n$ gives $1 = \sum_{k\in\mathrm{Fin}\,n} ((gu)^{-1})_{c,k}(gu)_{k,c} = 0$, impossible in a field (`zero_ne_one`).

*Step 2: Uniform sharpness at $f(c)-1$ (`hmin`, lines 77–99).* Let $v\in\operatorname{unip}(F,n)$ be **any** upper unitriangular element that obeys the same column vanishing bound: $(gv)_{a,k}=0$ whenever $f(k)\le a$. We claim that for each $c\in\mathrm{Fin}\,n$ there exists $a\in\mathrm{Fin}\,n$ with $a+1 = f(c)$ and $(gv)_{a,c}\ne 0$. If not, then $(gv)_{a,c}=0$ holds for every $a\in\mathrm{Fin}\,n$ satisfying $a+1=f(c)$. Define $f':\mathrm{Fin}\,n\to\mathbb N$ by replacing $f(c)$ with $f(c)-1$ and leaving $f(k)$ unchanged for $k\ne c$ (`Function.update`). Because $f(c)>0$ by Step 1, $\sum_{k\in\mathrm{Fin}\,n} f'(k) = N_{\min}-1 < N_{\min}$. Yet for any $a,k\in\mathrm{Fin}\,n$ with $f'(k)\le a$, either $k\ne c$ (so $f(k)\le a$ and $(gv)_{a,k}=0$), or $k=c$ and $f(c)\le a$ (so $(gv)_{a,c}=0$), or $k=c$ and $a+1=f(c)$ (so $(gv)_{a,c}=0$ by assumption). Thus $(v,f')$ witnesses $P_g(N_{\min}-1)$, contradicting `Nat.find_min`. Notice that this simultaneously proves $f(c)\le n$ (since $a\in\mathrm{Fin}\,n$ satisfies $a+1=f(c)$).

*Step 3: Eliminating equal-height collisions (`hinj`, lines 100–130).* Applying Step 2 to $v=u$ chooses a map $s:\mathrm{Fin}\,n\to\mathrm{Fin}\,n$ such that $s(c)+1 = f(c)$ and $H_{s(c),c}\ne 0$ for all $c$, where $H = gu$. Suppose $k < c$ in $\mathrm{Fin}\,n$ and $s(k) = s(c)$. Then $f(k) = s(k)+1 = s(c)+1 = f(c)$, and $H_{s(c),k} = H_{s(k),k}\ne 0$. Since $F$ is a field and $k<c$, the transvection

$$
T = T_{k,c}\!\left(-\frac{H_{s(c),c}}{H_{s(c),k}}\right) = I_n - \frac{H_{s(c),c}}{H_{s(c),k}}\,E_{k,c}
$$

is well-defined and lifts by `mem_unip_of` to an element $t\in\operatorname{unip}(F,n)$, so $ut\in\operatorname{unip}(F,n)$ with underlying matrix $g(ut) = H T$. For any column $j\ne c$, $(HT)_{a,j} = H_{a,j}$ (`mul_transvection_apply_of_ne`), which vanishes for $a\ge f(j)$. For column $c$, $(HT)_{a,c} = H_{a,c} - H_{a,k}(H_{s(c),c}/H_{s(c),k})$ (`mul_transvection_apply_same`); whenever $a\ge f(c)$, we also have $a\ge f(k)$ because $f(k)=f(c)$, so $H_{a,c}=0$ and $H_{a,k}=0$, giving $(HT)_{a,c}=0$. Consequently $v = ut\in\operatorname{unip}(F,n)$ still satisfies the full bound $f$! Applying Step 2 to $v=ut$ at column $c$ produces $a\in\mathrm{Fin}\,n$ with $a+1 = f(c)$—hence $a = s(c)$—and $(HT)_{s(c),c}\ne 0$. Yet direct calculation gives

$$
(HT)_{s(c),c} = H_{s(c),c} + H_{s(c),k}\!\left(-\frac{H_{s(c),c}}{H_{s(c),k}}\right) = 0,
$$

a contradiction.

*Step 4: Bijectivity (`hinj'`, lines 131–140).* For arbitrary $k,c\in\mathrm{Fin}\,n$ with $s(k)=s(c)$, trichotomy (`lt_trichotomy`) rules out $k<c$ and $c<k$ by Step 3, forcing $k=c$. Being an injective self-map of the finite type $\mathrm{Fin}\,n$, $s$ is bijective (`Finite.injective_iff_bijective`) and defines $\sigma\in\operatorname{Perm}(\mathrm{Fin}\,n)$. Whenever $\sigma(c) < a$, we have $f(c) = s(c)+1 \le a$, whence $H_{a,c}=0$. At $n=0$, $\mathrm{Fin}\,0$ is empty, $N_{\min}=0$, and every universal quantifier over $\mathrm{Fin}\,0$ holds vacuously. $\square$

**Theorem 13.4.23.4 (Bruhat decomposition with unique monomial core, unipotent fiber, and shuffle reduction; `ExistsColReduced.lean:142–173`, `ExistsUniqueShuffle.lean:38–128`).** Let $F$ be any field and $n\in\mathbb N$.

1. (*`exists_decomp` and `bruhat`*) For every $g\in\mathrm{GL}_n(F)$, there exists a **unique** monomial datum $m=(\sigma,d)\in\operatorname{Perm}(\mathrm{Fin}\,n)\times(\mathrm{Fin}\,n\to F^\times)$ for which there exist $u,u'\in\operatorname{unip}(F,n)$ satisfying

$$
g = u\,\operatorname{mono}(m)\,u'.
$$

2. (*Stabilizer fiber and finite-field cell size*) Fix $g = u\,\operatorname{mono}(\sigma,d)\,u'$ as in (1). A pair $(v,v')\in\operatorname{unip}(F,n)\times\operatorname{unip}(F,n)$ satisfies $v\,\operatorname{mono}(\sigma,d)\,v' = g$ if and only if $v = u\,z$ and $v' = (\operatorname{mono}(\sigma,d)^{-1} z^{-1} \operatorname{mono}(\sigma,d))\,u'$ for an element $z\in\operatorname{unip}(F,n)\cap \operatorname{mono}(\sigma,d)\,\operatorname{unip}(F,n)\,\operatorname{mono}(\sigma,d)^{-1}$, i.e. an upper unitriangular matrix $z$ whose off-diagonal nonzero entries $(r,s)$ ($r<s$) satisfy $\sigma^{-1}(r) < \sigma^{-1}(s)$. When $F=\mathbb F_q$ is finite of order $q$ and $\ell(\sigma) = \#\{(i,j)\in(\mathrm{Fin}\,n)^2 : i<j,\;\sigma(i)>\sigma(j)\}$, there are $q^{\binom{n}{2}-\ell(\sigma)}$ such factorizations $(v,v')$ of $g$, and the double coset $\operatorname{unip}(\mathbb F_q,n)\,\operatorname{mono}(\sigma,d)\,\operatorname{unip}(\mathbb F_q,n)$ has cardinality $q^{\binom{n}{2}+\ell(\sigma)}$.
3. (*Parabolic shuffle reduction, `existsUnique_shuffle`*) For any integer $a$ with $0\le a\le n$ and $g\in\mathrm{GL}_n(F)$, let $P_{a,n-a}\le\mathrm{GL}_n(F)$ be the upper block-triangular subgroup defined by $p_{i,j}=0$ for $j<a\le i$. Sorting the subset $S = \{r\in\mathrm{Fin}\,n : \sigma^{-1}(r) < a\}$ of size $a$ in increasing order before its complement produces the unique permutation $\sigma_{\mathrm{sh}}\in\operatorname{Perm}(\mathrm{Fin}\,n)$ that is increasing on $\{0,\dots,a-1\}$ and on $\{a,\dots,n-1\}$ such that $g\in\operatorname{unip}(F,n)\,\operatorname{pm}(\sigma_{\mathrm{sh}})\,P_{a,n-a}$, where $\operatorname{pm}(\tau) = \operatorname{mono}(\tau, 1)$.

**Proof.** For existence in (1) (`exists_decomp`, lines 142–159), apply Lemma 13.4.23.3 to $g$ to obtain $v\in\operatorname{unip}(F,n)$ and $\sigma\in\operatorname{Perm}(\mathrm{Fin}\,n)$ such that $H = gv$ satisfies $H_{\sigma(c),c}\ne 0$ and $H_{a,c}=0$ for $\sigma(c)<a$. Define $d:\mathrm{Fin}\,n\to F^\times$ by $d(c) = H_{\sigma(c),c}$ (`Units.mk0`) and define $A\in M_n(F)$ by

$$
A_{a,b} = \frac{H_{a,\sigma^{-1}(b)}}{H_{b,\sigma^{-1}(b)}}, \qquad a,b\in\mathrm{Fin}\,n.
$$

Because $H_{b,\sigma^{-1}(b)} = H_{\sigma(\sigma^{-1}(b)),\sigma^{-1}(b)}\ne 0$, every denominator is nonzero in $F$. For $b<a$, setting $c=\sigma^{-1}(b)$ gives $\sigma(c)=b<a$, so $H_{a,\sigma^{-1}(b)}=0$ and $A_{a,b}=0$; on the diagonal $a=b$, $A_{i,i} = H_{i,\sigma^{-1}(i)} / H_{i,\sigma^{-1}(i)} = 1$. By `mem_unip_of`, $A$ lifts to $u\in\operatorname{unip}(F,n)$. For all $a,c\in\mathrm{Fin}\,n$, Lemma 13.4.23.1(2) gives

$$
(u\,\operatorname{mono}(\sigma,d))_{a,c} = A_{a,\sigma(c)}\,d(c) = \frac{H_{a,c}}{H_{\sigma(c),c}}\,H_{\sigma(c),c} = H_{a,c},
$$

so $u\,\operatorname{mono}(\sigma,d) = H = gv$. Setting $u' = v^{-1}\in\operatorname{unip}(F,n)$ yields $g = u\,\operatorname{mono}(\sigma,d)\,u'$. For uniqueness in (1) (`bruhat`, lines 160–173), suppose $v\,\operatorname{mono}(m')\,v' = g = u\,\operatorname{mono}(m)\,u'$ with $u,u',v,v'\in\operatorname{unip}(F,n)$. Multiplying on the left by $u^{-1}$ and on the right by $(v')^{-1}$ yields

$$
(u^{-1}v)\,\operatorname{mono}(m') = \operatorname{mono}(m)\,(u'(v')^{-1}).
$$

Since $\operatorname{unip}(F,n)$ is a subgroup, $u^{-1}v$ and $u'(v')^{-1}$ belong to $\operatorname{unip}(F,n)$, so Lemma 13.4.23.2 gives $m' = m$.

For (2), $v\,\operatorname{mono}(m)\,v' = u\,\operatorname{mono}(m)\,u'$ rearranges to $\operatorname{mono}(m)^{-1}(u^{-1}v)\operatorname{mono}(m) = u'(v')^{-1}$. Putting $z = u^{-1}v\in\operatorname{unip}(F,n)$, membership of $w = \operatorname{mono}(m)^{-1} z \operatorname{mono}(m)$ in $\operatorname{unip}(F,n)$ holds if and only if $v' = w^{-1}u'\in\operatorname{unip}(F,n)$. By Lemma 13.4.23.1(2), $w_{i,j} = d(i)^{-1} z_{\sigma(i),\sigma(j)} d(j)$, so $w$ is upper unitriangular precisely when $z_{\sigma(i),\sigma(j)}=0$ whenever $j<i$, i.e. $z_{r,s}=0$ whenever $r<s$ and $\sigma^{-1}(r) > \sigma^{-1}(s)$. Ordering the $\binom{n}{2}-\ell(\sigma)$ remaining strict upper positions $(r,s)$ ($r<s$ and $\sigma^{-1}(r)<\sigma^{-1}(s)$) shows that each may be chosen freely in $F$ while preserving unitriangularity of both $z$ and $w$ (equivalently, the allowed entries give coordinates in $\mathbb F_q^{\binom{n}{2}-\ell(\sigma)}$ over a finite field). Dividing $|\operatorname{unip}(\mathbb F_q,n)|^2 = q^{2\binom{n}{2}}$ by the uniform fiber size $q^{\binom{n}{2}-\ell(\sigma)}$ gives the double-coset size $q^{\binom{n}{2}+\ell(\sigma)}$.

For (3), let $g = u\,\operatorname{mono}(\sigma,d)\,u'$ be the Bruhat decomposition of $g$. Define the injective sorting key $\operatorname{key}_S(r) = r$ if $\sigma^{-1}(r) < a$ and $n+r$ otherwise (`ExistsUniqueShuffle.lean:56–63`), and let $\sigma_{\mathrm{sh}} = \operatorname{Tuple.sort}(\operatorname{key}_S)$ (`:78`). Because $\#\{r : \sigma^{-1}(r) < a\} = a$, $\sigma_{\mathrm{sh}}$ lists $S$ in increasing order on $\{0,\dots,a-1\}$ and $\mathrm{Fin}\,n\setminus S$ in increasing order on $\{a,\dots,n-1\}$, so $\sigma^{-1}(\sigma_{\mathrm{sh}}(i)) < a \iff i < a$ (`:92–95`). Set $p = \operatorname{pm}(\sigma_{\mathrm{sh}})^{-1} u^{-1} g = \operatorname{pm}(\sigma_{\mathrm{sh}})^{-1}\operatorname{mono}(\sigma,d)\,u'$. For $j < a \le i$, Lemma 13.4.23.1(2) gives

$$
p_{i,j} = (\operatorname{mono}(\sigma,d)\,u')_{\sigma_{\mathrm{sh}}(i),\,j} = d\bigl(\sigma^{-1}(\sigma_{\mathrm{sh}}(i))\bigr)\,u'_{\sigma^{-1}(\sigma_{\mathrm{sh}}(i)),\,j} = 0
$$

because $i\ge a$ implies $\sigma^{-1}(\sigma_{\mathrm{sh}}(i))\ge a > j$ and `unip_lower` kills $u'$ there (`:108–119`). Hence $p\in P_{a,n-a}$ and $g = u\,\operatorname{pm}(\sigma_{\mathrm{sh}})\,p$. Conversely, if $u_1\,\operatorname{pm}(\tau_1)\,p_1 = u_2\,\operatorname{pm}(\tau_2)\,p_2$ for two $(a,n-a)$-shuffles $\tau_1,\tau_2$, then $(u_2^{-1}u_1)\,\operatorname{pm}(\tau_1) = \operatorname{pm}(\tau_2)\,(p_2 p_1^{-1})$. Evaluating at row $r$ and column $\tau_1^{-1}(r)$ gives $1 = (p_2 p_1^{-1})_{\tau_2^{-1}(r),\,\tau_1^{-1}(r)}$ (`block_of_eq`, `:38–54`); if $\tau_1^{-1}(r) < a \le \tau_2^{-1}(r)$, membership of $p_2 p_1^{-1}$ in $P_{a,n-a}$ forces the right-hand side to be $0$, contradicting $1\ne 0$. By symmetry $\{r:\tau_1^{-1}(r)<a\} = \{r:\tau_2^{-1}(r)<a\}$, so $\operatorname{key}_S\circ\tau_1$ and $\operatorname{key}_S\circ\tau_2$ are both monotone rearrangements of the injective map $\operatorname{key}_S$, forcing $\tau_1=\tau_2$ (`Tuple.unique_monotone`, `:124–127`). $\square$

#### Failure boundaries

**Failure Boundary 1 (Dropping field inverses: non-existence of Bruhat decomposition over $\mathbb Z/4\mathbb Z$).** Replace the field $F$ by the finite commutative local ring $R = \mathbb Z/4\mathbb Z$, where $R^\times = \{1,3\}$ and $2$ is a nonzero nilpotent zero-divisor. Then $|\mathrm{GL}_2(R)| = 6\cdot 2^4 = 96$ (lifting the $6$ matrices of $\mathrm{GL}_2(\mathbb F_2)$ across the $16$ congruence matrices $I_2 + 2M_2(\mathbb F_2)$), whereas $|U_2(R)| = 4$ and $|\operatorname{Mono}_2(R)| = 2\cdot 2^2 = 8$. For any $u = \begin{pmatrix}1&x\\0&1\end{pmatrix}$, $u' = \begin{pmatrix}1&y\\0&1\end{pmatrix}\in U_2(R)$ and $d_1,d_2\in \{1,3\}$:

- if $\sigma = \mathrm{id}$, $(u\,\operatorname{mono}(\mathrm{id},d)\,u')_{2,1} = 0$ ($16$ matrices);
- if $\sigma = (1\,2)$, $(u\,\operatorname{mono}((1\,2),d)\,u')_{2,1} = d_1 \in \{1,3\}$ ($64$ matrices).

Hence $|U_2(R)\,\operatorname{Mono}_2(R)\,U_2(R)| = 80 < 96$: all $16$ invertible matrices with $(2,1)$-entry congruent to $2\bmod 4$ fail to admit a Bruhat decomposition. Concretely, on $g = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}\in\mathrm{GL}_2(\mathbb Z/4\mathbb Z)$ ($\det g = 1$), every $u = \begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix}\in U_2(\mathbb Z/4\mathbb Z)$ produces

$$
g\,u = \begin{pmatrix} 1 & x \\ 2 & 2x+1 \end{pmatrix}, \qquad (gu)_{2,1} = 2 \ne 0, \quad (gu)_{2,2} = 2x+1 \in \{1,3\} \ne 0.
$$

Thus $N_{\min} = 2+2 = 4$, both columns stay locked in an equal-height collision $s(1)=s(2)=2$, and Step 3 of Lemma 13.4.23.3 breaks down at `-(H (s c) c / H (s c) k)` (`ExistsColReduced.lean:105,129`) because $2x+1\equiv 0\pmod 4$ has no solution: the pivot $H_{2,1}=2$ is not a unit.

**Failure Boundary 2 (Mixing lower-triangular transvections: collapse of monomial uniqueness and Bruhat cell jumps).** Over **every** field $F$, let $U_2^+(F) = \operatorname{unip}(F,2)$ be the upper unitriangular subgroup and $U_2^-(F)$ the lower unitriangular subgroup. The invertible matrix $g = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}\in\mathrm{GL}_2(F)$ ($\det g = -1\in F^\times$) admits simultaneously an upper–upper factorization and a lower–upper factorization with **distinct** monomial cores:

$$
\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix} = \underbrace{\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}}_{\in U_2^+(F)} \underbrace{\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}}_{\operatorname{mono}((1\,2),(1,1))} \underbrace{\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}}_{\in U_2^+(F)} = \underbrace{\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}}_{\in U_2^-(F)} \underbrace{\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}}_{\operatorname{mono}(\mathrm{id},(1,-1))} \underbrace{\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}}_{\in U_2^+(F)}.
$$

In Lemma 13.4.23.2, rewriting $\ell\,\operatorname{mono}(m')\,u'_1 = u\,\operatorname{mono}(m)$ as $(u^{-1}\ell)\,\operatorname{mono}(m') = \operatorname{mono}(m)\,(u'_1)^{-1}$ produces $u^{-1}\ell = \begin{pmatrix} 0 & -1 \\ 1 & 1 \end{pmatrix}\notin U_2^+(F)$, invalidating `unip_diag` at line 38; equivalently, if lower transvections $T_{k,c}(\alpha)$ ($k>c$) are adjoined to the allowed column operations, $\langle U_2^+(F), U_2^-(F)\rangle = \mathrm{SL}_2(F)$ collapses every Bruhat cell of equal determinant into a single coset. Specifically, on $H = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}\in\mathrm{GL}_2(\mathbb F_3)$, the upper transvection $T_{1,2}(1)$ ($k=1<c=2$) gives $\begin{pmatrix} 1 & 2 \\ 1 & 0 \end{pmatrix}$ with true core $((1\,2),(1,2))$, whereas the lower transvection $T_{2,1}(1)$ ($k=2>c=1$) gives $\begin{pmatrix} 2 & 1 \\ 0 & 2 \end{pmatrix}$ with core $(\mathrm{id},(2,2))$, jumping from the open cell into the Borel subgroup; and on $I_2$, right-multiplying by $T_{2,1}(1)$ turns $(I_2)_{2,1}=0$ into $1\ne 0$, violating the height bound $f(1)=1$ in Step 3 of Lemma 13.4.23.3.

#### Remarks and consumers

**Archive scope and reading depth.** [Lean, read] In the pinned Alpöge–Claude archive A2 (joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), `GlobalTheory.FinGL.Bruhat` (`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsColReduced.lean:1–174`) is proved over an **arbitrary field** `[Field F]` without finiteness assumptions on $F$; only the matrix index set `Fin n` is finite. Its direct subgroup supply is `Formalism.L2.DIV.unip` (`src/Formalism/LocalToGlobal/Divisibility/DefGroup.lean:138–169`), re-exported through `src/Development/AbelianVarietyTheory/Definitions/Divisors/SplitDoublingNBlock.lean:1–55`. Pinned Mathlib supplies `Finset.sum_eq_sum_iff_of_le` (`Algebra/Order/BigOperators/Group/Finset.lean:574–586`), `Nat.find_spec` and `Nat.find_min` (`Data/Nat/Find.lean:72–80`), `Matrix.transvection` (`LinearAlgebra/Matrix/Transvection.lean:82–136`), `Matrix.det_of_upperTriangular` (`LinearAlgebra/Matrix/Block.lean:332–342`), and `mkOfDetNeZero` (`LinearAlgebra/Matrix/GeneralLinearGroup/Defs.lean:130`).

| Downstream consumer in A2 (`lean/src/...`) | How `ExistsColReduced.lean` enters | Scope and status |
|---|---|---|
| `Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueShuffle.lean:12–128` | Calls `exists_decomp x` (`:106`), `mono`, `mul_mono`, `mono_mul`, `unip_lower`, and `unip_diag` to prove `Shuffle.existsUnique_shuffle` over prime $\mathbb Z/g\mathbb Z$, feeding `mackey_doubleCoset_pairing` (`CardDoubleCosetMulCardInter.lean:81–140`) inside `WhMul.wh_hcT` (`WhittakerDimensionHarishChandraInductionMul.lean:135–142`) for §§13.4.8 and 13.4.21–13.4.22. | [Lean, read] (`CardDoubleCosetMulCardInter` inherited via §13.4.21) |
| `Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsShuffle.lean:203–246` | `ParCoset.exists_perm` (`:205`) calls `Bruhat.exists_decomp x` and splits $\operatorname{mono}(m)=\operatorname{pU}(m_1)D$ to prove two-sided parabolic double-coset uniqueness `ParCoset.doubleCoset` (`:220–246`), consumed with `mackey_doubleCoset_pairing` by `Mackey.mackey_formula` (`MackeyFormulaHarishChandraRestrictionInduction.lean:104–112`). | [Lean, read] (local call chain; downstream `mackey_cell_term` [Lean]) |
| `Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerateWhittakerDimParabolicInductionCuspidal.lean:68–96,188–247` | Imports `SplitDoublingNBlock` and `ExistsColReduced`; `exists_pm` (`:70`) unpacks `Bruhat.bruhat F r g` to factor $g = p\,\operatorname{pm}(w)\,u$ ($p\in\operatorname{blockTri}(b)$, $u\in\operatorname{unip}(F,r)$), `blk_eq_of_rel` (`:87–96`) reuses `sum_eq_sum_iff_of_le`, and `degenerateWhittakerDim_parabolicInduction` (`:188–247`) proves $\operatorname{whCut}_\psi(\operatorname{parInd}_b\sigma, j) = \operatorname{splitDoublingNBlock}(b,j)\cdot\operatorname{leviWh}_\psi(b,\sigma)$ over any finite field $F$. | [Lean, read] for `:68–96,188–247` and `FinrankEigenCoindMackeyDoubleCosets.lean:114–131`. The three local eigenspace proofs appear in [§13.4.24](#13424-degenerate-whittaker-eigenspaces-on-parabolic-mackey-cells) |
| `Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerSpaceDimFiniteGLLeOne.lean:339–417` | Imports `SplitDoublingNBlock` and `ExistsColReduced`; `whDim_le_one` (`:413`) calls `Bruhat.bruhat F r g` and applies the anti-diagonal transpose involution `sg` (`sg_monomial`, `:339–395`) to prove Gelfand–Graev multiplicity at most one, $\operatorname{whDim}_\psi(\tau)\le 1$, for every finite-dimensional irreducible $\mathbb C$-representation $\tau$ of $\mathrm{GL}_r(F)$ over any finite field $F$ and any nontrivial additive character $\psi$. See [§13.4.25](#13425-why-the-levi-whittaker-space-is-a-line). | [Lean, read] |
| `Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPermMatrixRepParabolicDoubleCoset.lean:9–34` | `exists_perm_rep_blockTri` (`:16`) calls `exists_decomp g` to produce $g = p'\,\operatorname{permGL}(F,w)\,p$ for arbitrary monotone block labelings $b,b'$, consumed at `BlockTriMemParab.lean:228` and `MonotoneTwoBlockIndicator.lean:63`. | [Lean, read] (consumer call sites checked) |
| `Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean:102–117` | `PtEx.exists_lo_mono_up` (`:108`) applies `exists_decomp` to the row-reversed matrix $Z.\mathrm{submatrix}\,\mathrm{Fin.revPerm}\,\mathrm{id}$ over a characteristic-zero field $E$ to obtain a lower-unitriangular–monomial–upper-unitriangular factorization $Z = \ell\,M\,u$. | [Lean, read] for `:102–117` (surrounding signature cone [Lean]) |

**Classical literature.** François Bruhat introduced the double-coset bijection with the Weyl group in order to bound intertwining numbers of induced representations of semisimple Lie groups, first by explicit verification on the four classical families and then in general in *Sur les représentations induites des groupes de Lie*, Bull. Soc. Math. France **84** (1956), 97–205, Chapitre III, §7, n° 2, Théorème 7;1 and footnote (41), pp. 187–189 (`G = N M' N` at pp. 188–189). Claude Chevalley established the cellular double-coset decomposition for Chevalley groups over arbitrary fields in *Sur certains groupes simples*, Tohoku Math. J. (2) **7** (1955), 14–66. Over an arbitrary ground field $k$, Armand Borel and Jacques Tits, *Groupes réductifs*, Publ. Math. IHÉS **27** (1965), 55–150, §2.4 (pp. 65–66, including footnote (2)) and §5.13–5.15, Théorème 5.15 (pp. 99–101), prove both $G_k = U_k\,N_k\,U_k$, the exact monomial-core uniqueness $U\,n\,U = U\,n'\,U \iff n = n'$ for $n,n'\in N_k$ (matching `mono_unique` and `bruhat`), and the sharpened algebraic isomorphism $(n\,U^- n^{-1}\cap U)\times \{n\}\times U \xrightarrow{\sim} U\,n\,U$ accounting for the unipotent fiber in Theorem 13.4.23.4(2). The anti-transpose Gelfand involution route from $G = U\,N\,U$ to Whittaker multiplicity $\le 1$ on $\mathrm{GL}_r(\mathbb F_q)$ corresponds classically to I. M. Gelfand and M. I. Graev (1962) and S. I. Gelfand, *Math. USSR-Sb.* **12** (1970), 13–39 (`[Gelfand1970]`). [Bruhat 1956, pp. 187–189](https://www.numdam.org/article/BSMF_1956__84__97_0.pdf) · [Borel–Tits 1965, pp. 65–66, 99–101](https://www.numdam.org/item/PMIHES_1965__27__55_0.pdf)

**Reading and review.** The archive body for column reduction and monomial uniqueness is [Lean, read] at local R3. The stabilizer calculation is the textbook derivation above. Same-source initial review upheld the arbitrary-field proof and the fiber and shuffle arguments, and identified arithmetic and ledger corrections incorporated here. The overall decision on the original package was partial. The corrected examples use exact finite matrix certificates. Kernel replay and the transitive dependency cone remain [Open]. [Source ledger](../sources/SOURCES.md#p16-column-reduction-and-monomial-cores)

### 13.4.24 Degenerate Whittaker eigenspaces on parabolic Mackey cells

The Bruhat factorization in [§13.4.23](#13423-column-reduction-and-the-unique-monomial-core-bruhat-decomposition) puts a permutation in each cell $PxU$. The two-block averages used the full adjacent-entry character. Here a cut divides the coordinates into a prefix and a suffix. The degenerate character omits the adjacent entry crossing that cut when there is such an entry. When we restrict a parabolically induced representation to the unitriangular group, each double coset asks whether the conjugated character can occur on a stabilizer. Two tests control this question. An **active rise**, a retained adjacent entry whose labels increase, asks the inducing radical to act by a nontrivial scalar. A Levi block distributed across the cut asks a proper unipotent radical inside that block to fix a vector. The cells that pass both tests have a copy of the same Levi Whittaker eigenspace, with one such cell for every choice of whole blocks of the prescribed total size.

#### Worked examples

**Two coordinates over $\mathbb F_2$.** Use zero-based indices and write $E_{ac}$ for a matrix unit. Take the two singleton blocks $A<B$, the upper triangular subgroup $P$, and its trivial complex character. Here $P=U=\{I,I+E_{01}\}$. This is irreducible inducing data, trivial on the inducing radical. No singleton block can be cut internally, so the cuspidality condition is vacuous. The additive character is $\psi(t)=(-1)^t$.

The word $AB$ represents $x=I$, and $BA$ represents the swapping matrix. Their stabilizers in $U$ are $U$ and $\{1\}$, respectively. The six matrices of $\mathrm{GL}_2(\mathbb F_2)$ are distributed between cells of sizes $2\cdot2/2=2$ and $2\cdot2/1=4$. Equivalently these give one and two left $P$-cosets. The character projector on each cell has trace equal to the weighted stabilizer sum divided by its order:

| Cut $j$ | Active entries | $AB$ | $BA$ | Total |
|---|---|---|---|---:|
| 0 | $01$ | $(1-1)/2=0$ | $1/1=1$ | 1 |
| 1 | none | $(1+1)/2=1$ | $1/1=1$ | 2 |

In rank two the second choice is already the trivial character of $U$. Here the subset counts are one for $j=0$ and two for $j=1$, and the Levi Whittaker dimension is one. The same group supplies a genuine block cut if we take $P=G$ with one block of size two and let $\sigma$ be the sign of the permutation of the three nonzero vectors. For every coordinate subset of size one, its radical has order two and its nonidentity transvection swaps two nonzero vectors. Thus it acts by $-1$ and has zero invariants. There is one cell, with stabilizer $U$. Its normalized trace is $(1+1)/2$ for $j=0$ and $(1-1)/2$ for $j=1$. The second value is the cuspidal obstruction.

**Three blocks in $\mathrm{GL}_4(\mathbb F_2)$.** Use the labels $A<B<C$ with sizes $(2,1,1)$. Inflate the character given by the sign on the $A$ diagonal block and the trivial characters on the two singleton blocks. This gives an irreducible one-dimensional $\sigma$. For any coordinate subset cutting $A$, the internal transvection across that cut acts by $-1$ by the same calculation on the three nonzero vectors of $\mathbb F_2^2$. This verifies the full cuspidality condition for this datum. The normalized Levi Whittaker dimension is one because $\sigma$ and the block character agree on both elements of the Levi unitriangular group.

A word gives the permutation by taking the original coordinates of each letter in increasing order. For instance $BACA$ gives $w=(2,0,3,1)$, meaning $w(0)=2$. Put $l_a=b(w(a))$. In $H_x=U\cap x^{-1}Px$, a strict upper entry $u_{ac}$ is free precisely when $l_a\le l_c$. Indeed $(xux^{-1})_{w(a),w(c)}=u_{ac}$ and the only additional zero requirements come from block triangularity. If $a_A<c_A$ are the two positions of $A$, the inducing character of $xux^{-1}$ is $(-1)^{u_{a_Ac_A}}$. At $j=2$ the target character is $(-1)^{u_{01}+u_{23}}$ with forbidden entries set to zero. Thus each free coordinate occurring with odd coefficient in the product of the two characters contributes $1-1=0$ to the numerator. If every coefficient is even, every summand is $1$.

In the following table the free pairs give $k$, their number, and hence $|H_x|=2^k$. The column for each allowed $j$ records the first active rise by its pair of indices, $C$ for a cut block in a word with no active rise, or $L$ for a sorting match. For each adjacent rise, the indicated coordinate gives an uncancelled factor $1-1$. For each $C$, the two $A$ positions give a free internal coordinate across the cut. It appears only in the inducing character and gives the same factor $1-1$. Thus both branches have numerator zero. Every $L$ has numerator $2^k$, so its normalized dimension is one. The denominator is the same for all $j$ in a given row.

| Word | Free pairs | $|H_x|$ | Left $P$-cosets $64/|H_x|$ | $j=0$ | $j=1$ | $j=2$ | $j=3$ |
|---|---|---:|---:|---|---|---|---|
| $AABC$ | $01,02,03,12,13,23$ | 64 | 1 | $12$ | $12$ | $23$ | $12$ |
| $AACB$ | $01,02,03,12,13$ | 32 | 2 | $12$ | $12$ | $L$ | $12$ |
| $ABAC$ | $01,02,03,13,23$ | 32 | 2 | $01$ | $23$ | $01$ | $01$ |
| $ABCA$ | $01,02,03,12$ | 16 | 4 | $01$ | $12$ | $01$ | $01$ |
| $ACAB$ | $01,02,03,23$ | 16 | 4 | $01$ | $23$ | $01$ | $01$ |
| $ACBA$ | $01,02,03$ | 8 | 8 | $01$ | $C$ | $01$ | $01$ |
| $BAAC$ | $03,12,13,23$ | 16 | 4 | $23$ | $23$ | $23$ | $L$ |
| $BACA$ | $02,12,13$ | 8 | 8 | $12$ | $12$ | $C$ | $12$ |
| $BCAA$ | $01,23$ | 4 | 16 | $01$ | $L$ | $01$ | $01$ |
| $CAAB$ | $12,13,23$ | 8 | 8 | $23$ | $23$ | $23$ | $L$ |
| $CABA$ | $12,13$ | 4 | 16 | $12$ | $12$ | $C$ | $12$ |
| $CBAA$ | $23$ | 2 | 32 | $L$ | $L$ | $L$ | $C$ |

For example at $j=2$ the coordinate $23$ makes the numerator for $AABC$ vanish even though the two $01$ factors cancel. For $BACA$, both active entries are forbidden by block triangularity. The coordinate $13$ is free and belongs to $A$, so the sum is $4(1-1)/8=0$. For $AACB$ only $01$ contributes to either character, giving $32/32=1$. For $CBAA$ the free entry $23$ gives $2/2=1$. Those last two words come from $J=\{A\}$ and $J=\{B,C\}$. The table sums to dimensions $(1,2,2,2)$ at the four allowed cuts. The corresponding whole-block choices are $\varnothing$, the two singleton labels individually, $\{A\}$ or $\{B,C\}$, and $\{A,B\}$ or $\{A,C\}$. Also $|P|=6\cdot 2^5=192$, and the left-coset counts add to $105$. Multiplying by $192$ gives $20160=(16-1)(16-2)(16-4)(16-8)$, the order obtained by choosing four independent columns.

**Removing the nontriviality hypothesis.** Return to the singleton datum in rank two, keep $j=0$, and replace $\psi$ everywhere by $1$. Now the root in the $AB$ cell acts by the required scalar. The two contributions are $2/2=1$ and $1/1=1$. The predicted whole-block product would still be $1\cdot 1$, while the actual dimension is $2$. In particular the root-vanishing assertion fails on an admissible cusp datum as soon as its character hypothesis is deleted.

#### Definitions

Write $I=\{a\in\mathbb N:a<r\}$, $G=\mathrm{GL}_r(F)$, and $U=U_r(F)$. The block labels are a monotone map $b:I\to\mathbb N$. Its image $B$ consists of the labels of actual blocks, and $I_\beta=b^{-1}(\beta)$ for $\beta\in B$. Set $P=\{p\in G:p_{ik}=0\text{ if }b(i)>b(k)\}$ and let $\pi:P\to P$ retain only the diagonal blocks. The archive's `IsCuspDatum` requires monotonicity of $b$, irreducibility of the complex representation $\sigma:P\to\mathrm{GL}(V)$, and the following two conditions.

- **Inflation.** If $\pi(p)=I_r$ then $\sigma(p)=1$.
- **Cuspidality.** For each subset $S\subseteq I$ cutting some block, $V^{N_S}=0$. Here cutting means $I_\beta\cap S$ and $I_\beta\setminus S$ are both nonempty for some $\beta$, and $N_S$ consists of matrices in $P$ whose entries can differ from the identity only at $(i,k)$ with $b(i)=b(k)$, $i\in S$, and $k\notin S$.

The product of any two differences with this support is zero because the column set is disjoint from the row set. These matrices therefore form a subgroup under addition of the differences, embedded in $P$. Inside each diagonal block they are the radical of the parabolic stabilizing the coordinate subspace defined by $S$. Averaging over a finite subgroup identifies invariants with ordinary Jacquet coinvariants over $\mathbb C$: the average is a projection, and its kernel is the span of $\sigma(u)v-v$, since subtracting the average from $v$ is the average of $v-\sigma(u)v$. This explains the zero Jacquet interpretation of the stated condition.

For a relation $D$ on $I$, write $s_D(g)=\sum_{(a,c)\in D}g_{ac}$. Use exactly the archive's two relations:

$$
D_j=\{(a,c):c=a+1,\ a+1\ne j\},\qquad
D_b=\{(i,k):k=i+1,\ b(i)=b(k)\}.
$$

These are `cutEdge j` and `blkEdge b`. With an additive character $\psi:F\to\mathbb C^\times$ put $\chi_j(u)=\psi(s_{D_j}(u))$ for $u\in U$. Each adjacent entry of $uu'$ is the sum of the corresponding entries, since there is no intermediate index and the diagonal entries are one. Thus $\chi_j$ is a character. The same argument applies to $D_b$ on $P\cap U=U$. The permutation matrix $x=\operatorname{pm}(w)$ sends $e_a$ to $e_{w(a)}$, so $(x^{-1}g x)_{ac}=g_{w(a),w(c)}$. The local subspaces of $V$ are

$$
\begin{aligned}
E_x&=\{v:\sigma(p)v=\chi_j(x^{-1}px)v\text{ for }p\in K_x\}, \qquad K_x=P\cap xUx^{-1},\\
W_b&=\{v:\sigma(p)v=\psi(s_{D_b}(p))v\text{ for }p\in P\cap U\}.
\end{aligned}
$$

In these terms $\dim W_b$ is `leviWh ψ b σ`. The map $\pi$ is the block-diagonal Levi projection. In particular $W_b$ tests only the action and character of the unitriangular subgroups of the diagonal blocks, since inflation kills the kernel and $D_b$ stays inside the diagonal blocks.

#### Lemmas and proofs

**Evaluation on a Mackey cell.** For finite $G$, let $\operatorname{coind}_P^G\sigma$ consist of functions $f:G\to V$ with $f(pg)=\sigma(p)f(g)$, with action $(\rho(g_0)f)(g)=f(gg_0)$ for $g_0\in G$. This is `parInd b σ` in the archive. On the subspace supported on $PxU$, the $\chi_j$-eigencondition is $f(gu)=\chi_j(u)f(g)$. Evaluation $f\mapsto f(x)$ identifies that eigenspace with $E_x$.

Indeed $px=x(x^{-1}px)$ gives the defining equation at $x$. Conversely take $v\in E_x$ and set $f(pxu)=\chi_j(u)\sigma(p)v$, extending by zero off $PxU$. If $pxu=p'xu'$, then $p'^{-1}p\in K_x$ with conjugate $u'u^{-1}$, giving $\sigma(p)v=\chi_j(u'u^{-1})\sigma(p')v$. The formula agrees for the two factorizations. Left and right covariance follow by multiplication in $P$ and $U$, and the complement is stable under both actions. Thus the inverse to evaluation is linear and defined for every $v\in E_x$. Different cells have disjoint supports, giving the direct sum over cells.

For the normalization, let $H_x=x^{-1}K_xx=U\cap x^{-1}Px$. On $V$ the projection onto $E_x$ is

$$
Q_x=\frac{1}{|H_x|}\sum_{h\in H_x}\chi_j(h)^{-1}\sigma(xhx^{-1}).
$$

This is the average of a representation of $H_x$ twisted by the inverse character. Reindexing by multiplication shows its image is fixed by the twisted action, and the average is the identity on fixed vectors. Hence the trace is $\dim E_x$, including for the zero space. The right action on $P\backslash PxU$ is transitive with stabilizer $H_x$ at $Px$, so that orbit has $|U|/|H_x|$ points and the cell has $|P||U|/|H_x|$ elements. Each cell enters the dimension with coefficient one. For $W_b$ the identical projector construction applies with $P\cap U$ and $\psi\circ s_{D_b}$.

**Lemma 13.4.24.1 (A root in the inducing radical).** Let $F$ be any field and let $\psi\ne 1$. The local lemmas allow an arbitrary complex representation space $V$. Suppose $(a,c)\in D_j$ and $b(w(a))<b(w(c))$. Then $E_x=0$. The same statement holds for any $x$ with the displayed conjugation formula.

**Proof.** Take $t\in F$ with $\psi(t)\ne 1$ and $p=I_r+tE_{w(a),w(c)}$. Its inverse is $I_r-tE_{w(a),w(c)}$, since the two indices are distinct. The strict inequality places $p$ in $P$ and gives $\pi(p)=I_r$. Its conjugate is $I_r+tE_{ac}$, which is in $U$ since $a<c$. Its selected-entry sum is $t$. Any $v\in E_x$ then satisfies $v=\sigma(p)v=\psi(t)v$. The nonzero scalar $1-\psi(t)$ forces $v=0$. $\square$

**Lemma 13.4.24.2 (A cut through a Levi block).** Let $F$ be any field and $\psi$ any additive character. If $a<j\le c$ and $b(w(a))=b(w(c))$ for a pair in $I$, then $E_x=0$ for any $x$ with the same conjugation formula.

**Proof.** Put $S=w(\{a'\in I:a'<j\})$. The given pair witnesses a cut through a block. For $p\in N_S$, every entry of $x^{-1}px-I_r$ is supported at $(a',c')$ with $a'<j\le c'$. This implies $x^{-1}px\in U$. The only adjacent pair crossing this cut would have $c'=a'+1=j$. It is omitted from $D_j$, so $s_{D_j}(x^{-1}px)=0$. Thus every $v\in E_x$ is fixed by $N_S$. The cuspidality clause implies $v=0$. $\square$

**Lemma 13.4.24.3 (Equality on a sorting match).** Let $F$ be any field and $\psi$ any additive character. As above take $x$ with the permutation conjugation formula. Assume the following properties:

1. Within a fixed preimage block, $a<c$ implies $w(a)<w(c)$.
2. Each preimage block is an interval in $I$.
3. On every $(a,c)\in D_j$, $b(w(c))\le b(w(a))$.
4. No preimage block meets both sides of the cut.

Then $E_x=W_b$ as subspaces of $V$.

**Proof.** First $\pi(pq)=\pi(p)\pi(q)$ for $p,q\in P$. In an entry inside a diagonal block, a nonzero product summand can only have intermediate label both at least and at most that block label. Entries between distinct blocks on both sides of the identity are zero after projection. Applying the multiplication identity to $p,p^{-1}$ in both orders proves that $\pi(p)$ is invertible. Consequently $p^{-1}\pi(p)$ has identity diagonal blocks, and inflation gives $\sigma(\pi(p))=\sigma(p)$. Also $s_{D_b}(\pi(p))=s_{D_b}(p)$.

On the preimage of a fixed block, the order in $I$ and the order of the images are equivalent by property 1 and injectivity. For a same-block pair, adjacency of the images implies adjacency of the preimages: an intermediate preimage would lie in the same block by property 2 and its image would be strictly between consecutive images. Conversely, adjacency of preimages implies adjacency of images: an intermediate image lies in the same block by monotonicity of $b$, and its inverse image would lie strictly between the preimages. Property 4 ensures that a same-block adjacent pair does not straddle the cut. Thus for equal block labels $(w(a),w(c))\in D_b$ if and only if $(a,c)\in D_j$.

Reindex the $D_b$ sum by $w$ on both coordinates. Same-label entries match by this adjacency equivalence. If the labels differ and $(a,c)\in D_j$, property 3 forces $b(w(a))>b(w(c))$, so $p_{w(a),w(c)}=0$ for $p\in P$. This proves, on the entire parabolic,

$$
s_{D_j}(x^{-1}px)=s_{D_b}(p).
$$

For $p\in P\cap U$, the matrix $\pi(p)$ belongs to $K_x$. On conjugating it, unequal-block entries are zero, diagonal entries are one, and lower entries within a block vanish by within-block order. In the other direction, for $p\in K_x$, $\pi(p)\in P\cap U$. To see the lower zeros, write an internal lower pair as $(w(a),w(c))$ with $w(a)>w(c)$. Order equivalence gives $a>c$, and $x^{-1}px$ has a zero there. Diagonal entries come from those of $x^{-1}px$ and unequal-block entries again vanish. If $v\in E_x$, testing on $\pi(p)$ for $p\in P\cap U$ gives the equations for $W_b$ by the action and sum identities. If $v\in W_b$, testing on $\pi(p)$ for $p\in K_x$ gives the equations for $E_x$ by the same identities. These are inverse inclusions on the same $V$. $\square$

**Theorem 13.4.24.4 (All finite-field branches).** Let $F$ be any finite field, let $\psi:F\to\mathbb C^\times$ be a nontrivial additive character, and take $r\in\mathbb N$, a finite-dimensional complex $V$, and $b,\sigma$ with `IsCuspDatum` as above. For $j\in\mathbb N$ with $j<r$ or $j=0$, each $P\backslash G/U$ cell has exactly one of these branches, tested in order on its label word $l_a=b(w(a))$:

| Branch | Condition | Cell contribution |
|---|---|---|
| Radical | An active adjacent pair has $l_a<l_c$ | $E_x=0$ |
| Block cut | No active rise and some $a<j\le c$ has $l_a=l_c$ | $E_x=0$ |
| Sorting match | No active rise and no block cut | At the stable sorted representative, $E_x=W_b$ |

The cells in the last row are in bijection with subsets $J\subseteq B$ satisfying $\sum_{\beta\in J}|I_\beta|=j$. Therefore

$$
\operatorname{whCut}_\psi(\operatorname{parInd}_b\sigma,j)
=\operatorname{splitDoublingNBlock}(b,j)\operatorname{leviWh}_\psi(b,\sigma).
$$

**Proof.** The monomial Bruhat factorization of [§13.4.23](#13423-column-reduction-and-the-unique-monomial-core-bruhat-decomposition) supplies $G=\bigcup_w P\operatorname{pm}(w)U$: the left unitriangular factor and the monomial diagonal scaling on the left of the permutation both lie in $P$. To see why the tests are well defined, suppose $p\operatorname{pm}(w)=\operatorname{pm}(w')u$ with $p\in P$, $u\in U$. The diagonal of $\operatorname{pm}(w')^{-1}p\operatorname{pm}(w)$ is one. Thus $p_{w'(a),w(a)}=1$ implies $b(w'(a))\le b(w(a))$. The two label sequences have equal sums, since each permutation visits all coordinates. Therefore the inequalities are equalities at every position. Conversely for equal words the permutation $\operatorname{pm}(w)\operatorname{pm}(w')^{-1}$ preserves every block and belongs to $P$. Hence the word is a complete invariant. For a change $x'=p_0xu_0$, evaluation on the corresponding cell transports $E_x$ to $E_{x'}$ by the invertible map $v\mapsto\chi_j(u_0)\sigma(p_0)v$. The first two rows now follow from Lemmas 13.4.24.1 and 13.4.24.2.

In the last row take $J$ to be the set of labels appearing in positions $a<j$. By the no-cut condition, exactly the coordinates from the blocks in $J$ occupy this prefix, so their total size is $j$. On each side every adjacent pair is active, so each side lists its labels in weakly decreasing order. This determines the word for $J$ uniquely. Conversely, list the blocks of $J$ first in decreasing label order, then the other blocks in decreasing label order, using increasing original indices within each block. The result is the stable sort of the archive's key with first component $0$ for labels in $J$ and $1$ otherwise, and second component the reversed label order. The prefix length is $j$, the labels decrease weakly on both sides, and equal labels occur in intervals without crossing the cut. Thus all four hypotheses of Lemma 13.4.24.3 hold for this representative. Distinct $J$ give distinct prefix label sets and hence distinct cells. The evaluation isomorphism gives the claimed sum. The factor $\dim W_b$ remains in the identity. $\square$

#### Remarks and source trail

**Ends and empty labels.** For $j=0$ all adjacent pairs are active and only $J=\varnothing$ passes the size condition. For $r=0$ the sole allowed cut is $0$, the label image is empty, and $G=P=U=\{1\}$. All edge sums are zero, the evaluation map is the identity under the one-point identification and both sides equal $\dim V$ (one under the irreducibility hypothesis). For $r=1$ the theorem has $j=0$ and $U=\{1\}$. A label with an empty fiber is outside $B$, so adding nominal zero-size blocks cannot multiply the subset count. For $r>0$, $j=r$ is excluded by the cited Lean statement. The same mathematical proof applies at that endpoint with a wholly left prefix and $J=B$. For $j>r$ the cut again omits no adjacent edge, but the subset count is zero, so the book makes no such dimension claim there. For example the singleton rank-two datum has generic dimension one. For trivial $\psi$ the cut lemma and the sorting equality still apply with their own hypotheses, as the rank-two counterexample shows for the overall formula.

**Literature and archive.** The subgroup restriction principle behind evaluation goes back to Mackey's subgroup theorem. The finite-field derivative approach of Gan, Gross and Prasad uses twisted Jacquet quotients, describes the vanishing intermediate derivatives of a cuspidal, and attributes the derivative Leibniz rule to Bernstein and Zelevinsky. The present argument evaluates the two-segment character directly on the finite-group stabilizers. Janopaul-Naylor and Vinroot state Zelevinsky’s Kostka multiplicity formula for degenerate Gel’fand–Graev characters and identify a subset-sum instance for two parts and single-box shapes. That result is phrased for irreducible constituents. Here the representation is the full coinduction, and the result identifies the individual stabilizer eigenspaces. [Mackey, journal record](https://doi.org/10.2307/1969423) · [Gan–Gross–Prasad, §4, pp. 120–121](https://www.numdam.org/item/AST_2012__346__111_0.pdf) · [Bernstein–Zelevinsky, Lemma 4.5](https://www.numdam.org/article/ASENS_1977_4_10_4_441_0.pdf) · [Janopaul-Naylor–Vinroot, §6](https://ajc.maths.uq.edu.au/pdf/68/ajc_v68_p153.pdf)

The file names below are relative to `lean/src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/` in A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Each named wrapper in `GlobalTheory.T` delegates to the corresponding proof at line 7 of its `Statement.lean` file. [Source ledger](../sources/SOURCES.md#p16-degenerate-whittaker-mackey-cells)

| Producer | Direct supply | Actual call in `DegenerateWhittakerDimParabolicInductionCuspidal.lean` |
|---|---|---|
| `CoindEigenEqBotOfRootInUnipotentRadical.lean:8–73`, `MackeyRadical.exists_elem`, `eig_eq_bot_of_radical` | Transvection and inverse, inflation, conjugation and the scalar equation | `:246` calls `coindEigen_eq_bot_of_root_in_unipotent_radical` with `hψ` and the active rise |
| `CoindEigenEqBotOfBlockCutCuspidal.lean:8–68`, `MackeyCut.eig_eq_bot_of_cut` | Prefix transported by $w$, `IsCuspDatum.cusp`, and the omitted crossing edge | `:243` calls `coindEigen_eq_bot_of_block_cut_cuspidal` with the same-label crossing pair |
| `CoindEigenSortingPermEqLeviWhittaker.lean:10–184`, `SortWh.eig_conj_eq_leviWh` and helpers | Block projection, internal adjacency equivalence, weighted-sum identity and both eigenspace inclusions | `:213` calls `coindEigen_sorting_perm_eq_levi_whittaker`; `:214–231` supplies stable order, interval fibers, absence of a rise and absence of a cut |

The evaluation and sum supplier `MackeyCosets.finrank_eig_coind` is called through its wrapper at `:202`. At `:208–210` the resulting sum of equal Levi dimensions becomes a product by the number of eligible subsets. The three producer proofs above receive local R3 **[Lean, read]**. Same-source initial review upheld the three branches and the finite-field assembly with the stated hypotheses. Evaluation and assembly are traced to the local interfaces above. Examples and normalization calculations are textbook derivations. Kernel replay, a declaration dependency path to `Main.lean`, and peer review are separate checks with no new results here.

**The two consumers.** [§13.4.25](#13425-why-the-levi-whittaker-space-is-a-line) proves separately that $\dim W_b=1$ under the finite-field cuspidal hypotheses. `WhittakerSpaceDimParabolicInductionCuspidalEqOne.lean:40–41` applies the present formula at $j=0$, where only the empty subset qualifies, then uses the Levi dimension. `SymmetricPositionCharMultiplicityParabolicInduct.lean:26–29` applies the formula for each $0\le j\le k<r$ in its finite sum, then uses the same dimension-one theorem before the separate position shift.

### 13.4.25 Why the Levi Whittaker space is a line

The [finite-field degenerate Whittaker product formula](#13424-degenerate-whittaker-eigenspaces-on-parabolic-mackey-cells) counts block subsets and gives each surviving cell the same contribution, the dimension of a Levi eigenspace. Why does each cell contribute one? The argument below uses cuspidal vanishing to produce a vector and finite-group multiplicity one to bound the space it generates. Both steps take place before parabolic induction. We use the product formula when we return to the two consumers. The formula enters through the separate archive declaration `GlobalTheory.T.degenerateWhittakerDim_parabolicInduction_cuspidal`. For the two-block class-function calculation with the full adjacent character, see [§§13.4.21–22](#13421-why-every-non-open-whittaker-cell-vanishes).

#### Two matrix examples

**One block of size two.** Over $F=\mathbb F_2$ let $u(x)=\begin{pmatrix}1&x\\0&1\end{pmatrix}$ and $\psi(x)=(-1)^x$. The action of $\mathrm{GL}_2(F)$ on $e_0,e_1,e_0+e_1$ is faithful and realizes the six permutations of these three vectors. Take the sign representation on $\mathbb C$. The matrix $u(1)$ fixes $e_0$ and swaps the other vectors, so its action is $-1$. Likewise $I+E_{10}$ fixes $e_1$ and swaps the others. These are the two radicals for the two nontrivial coordinate subsets of this block. Each has zero fixed space, so the sign representation satisfies the full cuspidal condition below. Its dimension gives irreducibility, the block label is constant, and the inflation kernel is trivial. The weighted projector is $(1-\sigma(u(1)))/2=1$, with image of dimension one. Switching to the trivial additive character gives $(1+\sigma(u(1)))/2=0$ on this same cuspidal representation. Keeping $\psi(x)=(-1)^x$ and taking the trivial representation gives projector zero as well. The trivial representation has the other three datum fields, but both radicals fix it, so this last example tests deletion of the cuspidal field alone.

**Two blocks of size two.** Use $b=(0,0,1,1)$ on $\mathbb F_2^4$. An element of $P_b$ has the matrix $\begin{pmatrix}A&X\\0&D\end{pmatrix}$ with $A,D\in\mathrm{GL}_2(F)$ and $X$ arbitrary. Let it act on $\mathbb C$ by $\operatorname{sgn}(A)\operatorname{sgn}(D)$, using the preceding permutation action on each block. Block multiplication shows this is a representation. It is irreducible, $b$ is monotone, and $A=D=I$ acts trivially. For every coordinate subset splitting at least one block, choose an index in that block inside the subset and the other index outside. The corresponding transvection belongs to the radical tested by the datum, and acts by $-1$. Thus the datum is cuspidal for every subset in its quantifier, including subsets that split both blocks. An element in $P_b\cap U$ has $A=u(x)$, $D=u(y)$ and arbitrary $X$. It acts by $(-1)^{x+y}$, which is exactly the Levi character. Each one-block average is $\tfrac12(1-(-1))=1$. The whole projected action is the scalar $\tfrac1{64}\sum_{x,y,X}(-1)^{x+y}(-1)^{x+y}=1$ because the two internal coordinates and the four entries of $X$ are independent. The eigenspace is one-dimensional.

#### The datum and the named input

Number the coordinates from $0$ to $r-1$, where $r\ge0$. Let $F$ be a finite field, $\psi:(F,+)\to\mathbb C^\times$ a nontrivial character, and $U_r$ the upper unitriangular subgroup of $\mathrm{GL}_r(F)$. Given $b:\{0,\ldots,r-1\}\to\mathbb N$, put $P_b=\{p\in\mathrm{GL}_r(F):p_{ij}=0\text{ if }b(j)<b(i)\}$. Let $\sigma$ be a representation of $P_b$ on a finite-dimensional complex vector space $V$. The four fields of the archive's $\mathrm{IsCuspDatum}$ say

1. $b$ is nondecreasing.
2. $\sigma$ is irreducible, with $V\ne0$.
3. If all same-label entries of $p$ agree with $I$, then $\sigma(p)=I$.
4. For every coordinate subset $S$ that splits some fiber of $b$, the space fixed by $N_S$ is zero. Here $N_S$ consists of all $u\in P_b$ with $u-I$ supported on the pairs $(i,j)$ with $b(i)=b(j)$, $i\in S$ and $j\notin S$. That support has square zero, including products of differences from two different matrices. Hence every such matrix is invertible and the set is a subgroup.

Write $s_b(u)=\sum_{i+1<r,\,b(i)=b(i+1)}u_{i,i+1}$. On $K=P_b\cap U_r$, this sum is additive under multiplication, since the entries immediately above the diagonal add. Put $W_b=\{v\in V:\sigma(u)v=\psi(s_b(u))v\ \forall u\in K\}$. Thus $\dim W_b$ is exactly the archive's $\mathrm{leviWh}$.

**Named input (monomial representatives).** For each positive block size $m$, every $g\in\mathrm{GL}_m(F)$ can be written $g=u n u'$ with $u,u'\in U_m$ and $n$ monomial, namely $n e_i=t_i e_{w(i)}$ with $w$ a permutation and $t_i\in F^\times$. This is the existence part of the archive's $\mathrm{Bruhat.bruhat}$ in *ExistsColReduced.lean*, proved in [§13.4.23](#13423-column-reduction-and-the-unique-monomial-core-bruhat-decomposition). Only existence is needed here.

**Proposition.** Under this named input and the four datum fields, $\dim_{\mathbb C}W_b=1$ for every such $F,\psi,r,V,b,\sigma$.

#### The lower bound by descending through the columns

For $0\le k\le r$, let $C_k\subset K$ consist of the matrices whose columns $j<k$ agree with $I$. Let $W_k$ be the $\psi\circ s_b$ eigenspace for $C_k$. Then $C_r=\{I\}$, $W_r=V\ne0$, and $W_0=W_b$. Suppose $k<r$ and $W_{k+1}\ne0$. For a column vector $x$ indexed by all coordinates, let $c_k(x)=I+x_{<k}e_k^{\mathsf T}$, where $x_{<k}$ has entries $x_i$ for $i<k$ and zero elsewhere. Products of the column differences are zero. Hence $c_k(x+x')=c_k(x)c_k(x')$ and $c_k(-x)=c_k(x)^{-1}$. Monotonicity puts these matrices in $C_k$.

For $u\in C_k$, write $u=c_k(x)u'$ by taking $x_i=u_{ik}$ for $i<k$. Indeed, left multiplication by $c_k(-x)$ subtracts $x_i$ times row $k$ from row $i$, clearing column $k$ above the diagonal and leaving columns $j<k$ unchanged. Define $s_{>k}$ as the sum of the same-label adjacent entries with column $j>k$. Every such entry has row at least $k$, so the clearing step gives $s_b(u')=s_{>k}(u)$. For $v\in C_{k+1}$, right multiplication $v c_k(x)$ adds only the column difference, since $v e_i=e_i$ for $i<k$. Clearing again shows $c_k(-x)v c_k(x)\in C_{k+1}$ with adjacent sum $s_b(v)$. Hence $T(x)=\sigma(c_k(x))$ preserves $W_{k+1}$.

Choose $0\ne v\in W_{k+1}$. For each row $\ell\in F^r$ put $v_\ell=\sum_{x\in F^r}\psi(-\ell x)T(x)v$. For $x\ne0$, choose a nonzero coordinate. Multiplication by that entry is bijective on $F$. Summing over the corresponding coordinate of $\ell$ gives zero, since translating the sum of a nontrivial additive character multiplies it by a scalar different from one. For $x=0$ the sum is $|F|^r$. Thus $\sum_\ell v_\ell=|F|^r v$ and some $v_\ell\ne0$. Translating $x$ in the sum gives $T(y)v_\ell=\psi(\ell y)v_\ell$. If $i\ge k$ or $b(i)\ne b(k)$, then $c_k(te_i)$ acts as the identity by inflation or by the definition of $c_k$. Consequently $\psi(t\ell_i)=1$ for every $t$, which forces $\ell_i=0$ by surjectivity of multiplication by any nonzero scalar. Applied to $u=c_k(x)u'$, these two eigen-equations show that $v_\ell$ is an eigenvector for $C_k$ with character
$u\mapsto\psi\bigl(\sum_i\ell_i u_{ik}+s_{>k}(u)\bigr)$.
This is the column character in the archive.

If $\ell=0$ and $k$ is the first coordinate in its block, there is no same-label edge entering $k$. The column character then equals $\psi\circ s_b$ on $C_k$. If $\ell=0$ and the predecessor $k-1$ lies in the same block, take $S=\{i:i<k\}$. It splits that block. Every element of $N_S$ belongs to $C_k$, and its only possible adjacent entry crossing the cut has column $k$. Thus $s_{>k}$ vanishes on $N_S$. The nonzero $v_\ell$ is fixed by $N_S$, contradicting the fourth datum field.

If $\ell\ne0$, its support is in $S_k=\{i:i<k,\ b(i)=b(k)\}$, and monotonicity gives $d=k-1\in S_k$. We construct $h\in P_b$ supported off the identity on $S_k\times S_k$ with $\ell h=e_d^{\mathsf T}$. If $\ell_d=0$, first multiply the row by $I+E_{ad}$ with $\ell_a\ne0$. This makes the $d$-th entry nonzero, preserves its support, and has inverse $I-E_{ad}$. For the resulting row $L$, or $L=\ell$ when $\ell_d\ne0$, set $A=e_d(L-e_d^{\mathsf T})$. Then $A^2=(L_d-1)A$ and $LA=L_d(L-e_d^{\mathsf T})$. Thus $h_0=I-L_d^{-1}A$ has inverse $I+A$ and sends $L$ to $e_d^{\mathsf T}$. Take $h=h_0$ or the initial transvection times $h_0$ in the two cases. The support is within one block strictly before $k$.

For $u\in C_k$, the first $k$ columns of $u-I$ vanish. Since $h$ and $h^{-1}$ differ from $I$ only in the leading $k$ by $k$ corner, $huh^{-1}=I+h(u-I)$. The first $k$ columns are those of $I$ and rows $i\ge k$ are unchanged. This expression is upper unitriangular: the changed entries have $i<k\le j$. Its column $k$ is that of $hu$, because $he_k=e_k$. Hence $s_{>k}$ is preserved and the column character of $huh^{-1}$ with row $\ell$ is the column character of $u$ with row $\ell h$. The nonzero vector $\sigma(h^{-1})v_\ell$ satisfies that transformed equation, by $\sigma(u)\sigma(h^{-1})=\sigma(h^{-1})\sigma(huh^{-1})$. For $\ell h=e_d^{\mathsf T}$ the coefficient in column $k$ is exactly the same-label adjacent entry. Earlier columns contribute zero. This proves $W_k\ne0$, and descent proves the lower bound even in rank zero.

#### Finite-field multiplicity one for an individual block

We prove the upper bound used for each block, including when the representation of the block is irreducible but noncuspidal. Write $G=\mathrm{GL}_m(F)$, $U=U_m$, $\chi(u)=\psi(\sum_i u_{i,i+1})$ and $e=|U|^{-1}\sum_{u\in U}\chi(u)^{-1}u$ in $\mathbb C[G]$. Translation of the sum on either side gives $ue=eu=\chi(u)e$. On any representation $e$ maps into the $\chi$ eigenspace and fixes it, hence is a projector. The coefficient is the inverse character because the output eigen-equation uses $\chi$.

Let $J$ be the matrix reversing the coordinates. The involution $\alpha(g)=Jg^{\mathsf T}J$ reverses products, preserves $U$ and $\chi$, and fixes $e$. For $n$ monomial, if $an=nb$ with $a,b\in U$, then $\chi(a)ene=\chi(b)ene$. Thus $ene=0$ whenever the two characters disagree. We show that if they always agree, $\alpha(n)=n$.

Write $n e_i=t_i e_{w(i)}$. For $i<j$ with $w(i)<w(j)$, compare $a=I+zt_i E_{w(i),w(j)}$ and $b=I+zt_j E_{ij}$. They satisfy $an=nb$. The weighted simple-root coefficients are $zt_i$ if $w(j)=w(i)+1$ and $zt_j$ if $j=i+1$, with zero in each respective alternative. Since $\psi(zc)=1$ for all $z$ forces $c=0$, agreement implies equivalence of these two adjacency conditions and $t_i=t_j$ when they hold.

To see how this fixes $n$, write $\iota(i)=m-1-i$ and $f=\iota\circ w$. For consecutive $i,i+1$ a drop of $f$ must be by one, by the adjacency condition just proved. Thus $A_i=i+f(i)$ is nondecreasing. Also a drop of $f^{-1}$ between consecutive indices is by one: if $f^{-1}(a+1)=i<j=f^{-1}(a)$, the images under $w$ are increasing and consecutive, so $j=i+1$. Hence $B_i=i+f^{-1}(i)$ is nondecreasing. Because $B_{f(i)}=A_i$, the two sorted lists contain the same multiset, so $A_i=B_i$ and $f=f^{-1}$. Now $A_i=A_{f(i)}$, and $A$ is constant between $i$ and $f(i)$. On that interval each consecutive pair has a drop of $f$ by one, hence adjacent increasing $w$-images and equal weights. Thus $t_i=t_{f(i)}$. Under $\alpha$ the entry at $(w(i),i)$ moves to $(\iota(i),f(i))$. As $w(f(i))=\iota(i)$ and the weights agree, $\alpha(n)=n$.

A disagreement $an=nb$ gives a disagreement for $\alpha(n)$ by reversal and preservation of $\chi$. Thus in both cases $e\alpha(n)e=ene$. The named input and the scalar rule for multiplication by $U$ show $e\alpha(g)e=ege$ for every $g$. The anti-involution therefore fixes the corner algebra $e\mathbb C[G]e$ pointwise, because that corner is spanned by the $ege$. Reversal of products then makes the corner commutative.

For clarity, on an irreducible complex $G$-module $L$, a nonzero vector of $eL$ generates $L$ under the span of its group orbit. Projecting that span by $e$ shows that every nonzero vector of $eL$ generates $eL$ under the corner algebra. If $eL\ne0$, each operator there has an eigenvalue and its nonzero eigenspace is stable under the commutative corner. It must be all of $eL$. Every corner operator is thus scalar and the orbit of one vector spans just its line. This proves $\dim eL\le1$ whether or not $L$ is cuspidal. The archive expands products of its unnormalized average directly on $L$. Dividing that average by $|U|$ gives the operators used here.

#### The upper bound for the full Levi

Take the actual fibers of $b$, indexed by $c\in\operatorname{im}b$. They are nonempty intervals. List each in increasing order, identifying it with a block of size $m_c$. This preserves both order and consecutive indices. Let $B:P_b\to\prod_c\mathrm{GL}_{m_c}(F)$ read the diagonal blocks and let $D$ insert them as a block-diagonal matrix. In a diagonal-block entry of $pq$, an intermediate index with smaller label makes the factor from $p$ zero, and one with larger label makes the factor from $q$ zero. Thus $B$ is multiplicative and each diagonal block of $p$ is invertible, by applying the same computation to $p^{-1}$. Also $D$ is multiplicative and $BD=1$ as an identity map. By inflation $\sigma(pD(Bp)^{-1})=1$, so $\sigma$ factors through $B$. The single-factor actions $a_c$ on $V$ commute across distinct blocks. A subspace invariant under every $a_c$ is invariant under $\sigma$, since the single-factor elements generate the product. Thus those actions are jointly irreducible.

For $u\in U_{m_c}$ the embedded element $D(1,\ldots,u,\ldots,1)$ lies in $K$. The preserved adjacency identifies its $s_b$ with the simple-root sum of $u$. This gives the inclusion of the Levi eigenspace in the simultaneous block eigenspace, which is the direction used by the archive. Conversely $B(K)$ lies in $\prod_c U_{m_c}$, the adjacent sum on $K$ is the sum of the internal adjacent sums of $Bu$, and $\sigma(u)=\sigma(D(Bu))$. So the simultaneous block eigenspace is exactly $W_b$.

On $V$ let $e_c=|U_{m_c}|^{-1}\sum_{u\in U_{m_c}}\chi_c(u)^{-1}a_c(u)$, where $\chi_c$ is the simple-root character in block $c$. Write $E$ for the common fixed space of the $e_c$. Each average projects onto its block eigenspace, giving $E=W_b$. Each $e_c$ commutes with all the actions of other blocks and with their $e_{c'}$. Within block $c$, the compressed operators $e_c a_c(g)e_c$ commute pairwise. Indeed, restriction of the action to that block splits into irreducibles by Maschke's theorem. An invariant complement to an invariant subspace is obtained as the kernel of a projection averaged over the finite block group. Induction gives the splitting, including a zero summand if necessary. On each summand the average has image of dimension at most one by the preceding bound, so the compressed actions commute there. They preserve the splitting and therefore commute on $V$.

On $E$, the operators $e_c a_c(g)$ preserve $E$ by idempotence and the cross-block commutations. Their restrictions commute, by the within-block compression identity and by cross-block commutation. If $E=0$ the upper bound holds. Otherwise let $0\ne w\in E$. The span of all $\prod_c a_c(g_c)w$ is $V$ by joint irreducibility. Set $e_{\rm all}=\prod_c e_c$, the projector onto $E$. Applying it to the spanning vectors gives $\prod_c(e_c a_c(g_c))w$ because factors from different blocks commute. This shows that every nonzero $w\in E$ generates $E$ under the commuting restricted operators. For each such operator, a nonzero eigenspace exists over $\mathbb C$ and is stable under all of them. It contains a generator of $E$ and hence equals $E$. The operators all act by scalars, so $E$ is spanned by a single $w$. For zero blocks the product of the projectors is the identity, and joint irreducibility for the empty family gives the same bound. The archive's common-fixed-space lemma proves the generating assertion by adjoining one factor at a time and compressing it back. Together with the lower bound this proves the proposition. $\square$

#### Return to the archive and the two consumers

The source entry is *LeviWhittakerEqOneOfCuspidal.lean*, lines 40–49. Its proof delegates to *FinrankLeOne.lean*, lines 393–397. That body combines the upper bound from `finrank_le_one` with the conversion of `eig_ne_bot` into a positive dimension. In the lower bound, the three statement wrappers feed column Fourier selection, the supported row operation and inverse-action transport into `step`. In the upper bound, `exists_blocks`, `exists_diag` and `exists_proj` supply the product coordinates, the block insertion and its retraction. The three upper-bound wrappers supply the individual finite-$\mathrm{GL}$ bound, the averages and compression identities, and the common-fixed-space bound. [Source ledger](../sources/SOURCES.md#p16-the-levi-whittaker-line)

- *WhittakerSpaceDimParabolicInductionCuspidalEqOne.lean*, lines 38–41, uses the [product formula](#13424-degenerate-whittaker-eigenspaces-on-parabolic-mackey-cells) at $j=0$. The zero cut has the full adjacent character and the only subset of actual nonempty blocks of size sum zero is the empty subset. The separately supplied Levi dimension gives $\mathrm{whDim}_\psi(\mathrm{parInd}(b,\sigma))=1$.
- *SymmetricPositionCharMultiplicityParabolicInduct.lean*, lines 19–32, first uses the zero-position formula expressing $\mathrm{nPos}$ as a sum over $0\le j\le k$. From $\rho+k+1\le r$ one has $j<r$. At line 29 each degenerate Whittaker term is rewritten by the [product formula](#13424-degenerate-whittaker-eigenspaces-on-parabolic-mackey-cells) and then by the Levi dimension, leaving $\sum_{j=0}^k \mathrm{splitDoublingNBlock}(b,j)\,\mathrm{gam}(|F|,k-j)$, where $\mathrm{gam}(q,0)=1$ and $\mathrm{gam}(q,l)=q^l-q^{l-1}$ for $l>0$. At a successor position the separate shift theorem reduces to the previous position. Here $\mathrm{splitDoublingNBlock}(b,j)$ counts subsets of the actual block labels whose sizes sum to $j$. Both consumers use the coinduced representation denoted by `parInd` in the archive.

The lower bound uses nontriviality of $\psi$ even when $\psi$ has a kernel, because the tests run over all scalar multiples. Cuspidal vanishing enters precisely at a zero row inside a block. The single-block upper bound uses finite-group averaging and nontriviality, while joint irreducibility and inflation bring it back to $V$. In rank zero $P_b=U_r=\{1\}$ and irreducibility gives dimension one. In rank one every nonempty fiber has size one, so the unipotent character condition is vacuous and the finite abelian group acts on an irreducible line. The conclusion uses no degree formula for cuspidal characters.

**Literature.** By Frobenius reciprocity, the multiplicity of an irreducible module in the induced character representation equals the dimension of its character eigenspace. S. I. Gel’fand states both versions in Theorems 0.5 and 0.5′ and credits I. M. Gel’fand and M. I. Graev’s 1962 paper for the proof. His §0 assumes $q>2$, and his Theorem 3.3 relates cuspidal radical vanishing to the absence of singular characters. Gan, Gross and Prasad give the finite-field top derivative of a cuspidal as one-dimensional in §4. The weighted projector identifies their twisted quotient with our eigenspace. It kills every $uv-\chi(u)v$, and $v-ev=|U|^{-1}\sum_{u\in U}\chi(u)^{-1}(\chi(u)v-uv)$. The column and compression arguments explain the archive’s production of this classical conclusion for the original Levi datum. [Gel’fand 1970, §§0, 3–4](https://www.mathnet.ru/eng/sm3499) · [Gel’fand and Graev 1962](https://www.mathnet.ru/eng/dan27244) · [Gan–Gross–Prasad 2012, §4](https://www.numdam.org/item/AST_2012__346__111_0.pdf)

**Reading status.** The named local production bodies are **[Lean, read]** at R3. Bruhat existence and the finite-field Mackey product enter as named inputs, with source reading recorded in [§13.4.23](#13423-column-reduction-and-the-unique-monomial-core-bruhat-decomposition) and [§13.4.24](#13424-degenerate-whittaker-eigenspaces-on-parabolic-mackey-cells). This section records source reading and call-site verification. Lean kernel replay, declaration reachability from `Main.lean`, and independent review of this reading are separate checks and remain open here.

## 13.5 Remarks, formalization notes, and Masullo's counterpart

### 13.5.1 Ongoing community pruning and dead-code removal

Because `OpenLiteratureStatements` was assembled during rapid AI-assisted iteration (`remark.pdf` pp. 2–4
[Paper]), it carries visible evolutionary scaffolding: unused `True` slots (`UnusedSlot72` plus seven
internal `True` predicates outside `Published`), discarded hypotheses (`BlochKatoLocal` and `GreenbergWiles`
introduced as `_` in two closing lemmas), and thin wrapper files (`[Community]`, `LUMI doc 07`). Look at
the community repository `leanprover-community/riemann-hypothesis` (`CONTRIBUTIONS.md` [Community]):
recall James Shore's kernel-term walk showing that `src/Main.lean` uses **146,287 of 175,187 files (83.5%)**
and **61.8% of source lines**, and active pull requests (through issue/PR #59 as of 2026-11-22 00:02 UTC, and PR #65 by 03:30 UTC) are
already pruning unreferenced declarations and collapsing 24,000+ single-declaration re-export wrappers
without changing a single kernel axiom!

### 13.5.2 Masullo's counterpart: 396 pages of human-written Appendices A–E

How does Masullo's 940-page human-written manuscript *The Music of the Primes* handle its foundational
literature layer [Paper; Masullo pp. 5, 537–932]? By devoting **Appendices A through E (pp. 537–932 —
396 pages, or 42.1% of the entire manuscript!)** to background expositions and customized foundational
preparations:

- **Appendix A ("Preparations from Algebraic Number Theory", pp. 537–586):** Topology of $\mathbb A_F$
  and $\mathrm{GL}_1(\mathbb A_F)$, fundamental domains, Tamagawa measures, Dirichlet's $S$-unit theorem
  by lattice point counting, and an idelic Hardy–Littlewood maximal / Lebesgue differentiation theorem;
- **Appendix B ("Preparations from Analytic Number Theory", pp. 587–654):** Phragmén–Lindelöf convexity
  bounds, asymptotic Cauchy and residue theorems, Weil explicit formulas for Hecke $L$-functions,
  Kronecker–Weyl equidistribution, classical zero-free regions, and partial Euler products on $\Re s = 1$;
- **Appendix C ("Preparations on locally convex topological vector spaces", pp. 655–742):** Strict
  LF-spaces, Grothendieck nuclearity and nuclear operators, Pettis integration, and vector-valued
  meromorphic functions;
- **Appendix D ("Schwartz–Bruhat functions", pp. 743–822):** Bruhat's theory on locally compact abelian
  groups, modulated groups, and $I$-exponentially decaying Schwartz–Bruhat spaces $\mathcal S_I(G)$;
- **Appendix E ("Topological stacks", pp. 823–932):** Compactly generated weakly Hausdorff spaces,
  topological groupoids, and $2$-categorical stacks (used for periodic-orbit bookkeeping in Chapter 8).

Notice the mirror-image trade-off between the two releases (which we will compare systematically in
Part IV, Chapters 14–16) [Expository]: Masullo cites classical monographs (such as Cassels–Fröhlich,
Iwaniec–Kowalski, and Treves) for standard theorems while writing 396 pages of human prose to adapt
functional-analytic and stack-theoretic preliminaries (currently undergoing community Lean formalization
and errata logging in `mccorvie/riemann-masullo`, `ERRATA.md` [Community]); Alpöge's archive contains
zero prose, proves all ~182 named `GlobalTheory.Published.*` propositions from Mathlib inside a
151,285-module machine-checked cone, and leaves human mathematicians the task of reading and extracting
what it proved!

---

## 13.6 Lean counterpart for this chapter

| Declaration | File:line | Mathematical content / role in Sections 13.3–13.4 | Tag |
|---|---|---|---|
| `Gn`, `Mt`, `ip`, `zOf`, `InPar`, `hc`, `res`, `hcL`, `IsCusp`, `LabelDatum`, `thetaOf`, `IsPrimeLab`, `IsCuspOf`, `HasLabel`, `eSerC`, `GlobalTheory.GLq.Green`, `ESerTie` | `src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabelDatum.lean:11,13,22,27,36,45,47,55,64,81,88,91,93,98,102,108,114` | Definition 13.1: finite $\mathrm{GL}_n(\mathbb F_g)$ Harish-Chandra induction, Jacquet restriction, cuspidality, Teichmüller labels, and Green's classification predicate `Green` (import cone 199). | [Lean, read] |
| `IsRegularChar`, `GlobalTheory.Published.GreenRegularCharacters` | `src/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/GreenRegularCharacters.lean:10,13` | Section 13.2.2 & Proposition 13.1: regular characters $\theta : \mathbb F_{g^d}^\times \to \mathbb C^\times$ ($\theta^{g^i} \neq \theta^{g^j}$) and Green's cuspidal character parameterization over $\mathbb F_g$ (cone 200). | [Lean, read] |
| `exists_unit_gen`, `orderOf_uu`, `th`, `th_pow`, `th_inj`, `th_surj`, `pow_inj`, `rootOf`, `root_unit`, `regular_iff`, `sum_range_eq_roots`, `thetaOf_pow`, `GlobalTheory.GreenBridge.green_of_regular` | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumRangeEqRoots.lean:53,83,119,137,142,148,180,187,197,207,213,218,225` | Proposition 13.1: complete formal proof deriving polynomial-labeled `Green` from `GreenRegularCharacters` via Galois-orbit symmetry (cone 232). | [Lean, read] |
| `GlobalTheory.greenRegularCharacters_holds`, `family`, `factor_lab`, `prod_factors`, `count` | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GreenCuspidalCharsByRegularCharsProof.lean:18,23,35,48,56,137` | Proposition 13.8: the producer of `GreenRegularCharacters`; exhaustion by counting cuspidal multisets against the $g^d - g^{d-1}$ monic polynomials with nonzero constant term (the conditional bound is read in §13.4.8). | [Lean, read] |
| `GlobalTheory.GreenRegular.exists_cusp_of_regular`; `GlobalTheory.ParamLabel.isCusp_psi`; `GlobalTheory.CuspGL.isChar_psi_rootSum_of_regular` | `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCuspidalCharacterOfRegularCharacterGLn.lean:65`; `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:18`; `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterCuspidalRootSumRegular.lean:92` | Proposition 13.6: $\tau_\theta = (-1)^{d-1}\psi_{s_k}$, the invariant-subspace Möbius inverse of a root power sum; cuspidality, degree, elliptic values and orbit equivalence from the inputs (I1)–(I8), with (I6) and its monomial-basis, trace-comparison, and integer-descent supplies in §§13.4.5–13.4.5.2, and (I4)–(I5), (I7), and (I1) read at the conditional depths of §§13.4.6–13.4.7 and §§13.4.9–13.4.9.4. | [Lean, read] |
| `GlobalTheory.CuspGL.rootSum_charpoly_mem_virt`, `isChar_brauerLift`, `exists_monomial_basis_of_abByP`, `exists_monomial_basis_of_imprimitive`; `GlobalTheory.BI.AbByP.subgroup`, `commute_all`, `finrank_eq_one_or_imprimitive`; `GlobalTheory.UnimodularLatticeLemma.main`; `GlobalTheory.MonoTrace.trace_lift_monomial`; `GlobalTheory.MonoEigen.finrank_eigenspace_monomial_lift`; `GlobalTheory.CuspGL.sum_roots_charpoly_eq_finsum_eigenspace`; `exists_int_eq_of_isIntegral_of_mul_eq_int`, `exists_int_retraction_of_isIntegral`, `BI.finsum_mul_star_virt_int`, `BI.one_mem_of_integral_combination` | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/RootPowerSumCharpolyMemVirtualCharactersGL.lean:213`; `…/IsCharacterBrauerLiftAbelianByPrimePower.lean:22`; `…/ExistsMonomialBasisAbelianByPrimePower.lean:39`; `…/ExistsMonomialBasisOfImprimitive.lean:8`; `…/IsAbelianByPrimePowerGroupSubgroup.lean:5`; `…/CommuteImageAbelianByPrimePowerOfNormalCentral.lean:6`; `…/InvariantEqTopOfIrreducible.lean:19`; `…/Imports.lean:5`; `…/TraceLiftMonomialMatrixEqSumEigenvalues.lean:42`; `…/FinrankEigenspaceMonomialMatrixLift.lean:146`; `…/SumCharpolyRootsEqFinsumEigenspaceFinrank.lean:8`; `…/ExistsIntRelationOfIsIntegralRelation.lean:8,20`; `…/VirtualCharacterInnerEqIntMulCard.lean:23`; `…/OneMemVirtualCharactersOfIntegralCombination.lean:9` | Sections 13.4.5, 13.4.5.1 & 13.4.5.2: `(I6)` virtuality of lifted eigenvalue power sums $S_k$, Taketa–Clifford monomial basis construction on finite `AbByP` groups of invertible order (Theorem 13.4.5.5, Lemma 13.4.5.4), cycle-product / root-of-unity bijection proof of the lifted monomial trace comparison (Theorem 13.4.5.7, Lemma 13.4.5.6), and integer retraction, virtual-character pairing integrality, and unit-descent assembly for Lemma 13.10 (Lemmas 13.4.5.11 & 13.4.5.13, Theorems 13.4.5.12 & 13.4.5.14, Proposition 13.4.5.15; pinned Mathlib Maschke/Schur–Zassenhaus/eigenspace and PID/projective/integrally-closed supplies `[Lean]`). | [Lean, read] |
| `CuspGL.TeichEmb.exists_teichmuller`; `WittVector.teichmuller`; `ParamLabel.isCuspOf_cuspOn`; `GoodCharsCompare.exists_beta`, `exists_ext`, `exists_matrix`, `charpoly_eq_pow`, `finrank_eig`, `cuspVal_eq_torusValue`, `sum_period`, `period_of`, `mem_orbit_of_sums`, `exists_block`, `typeChar_full_of_torus`; `TorusGood.full`; `GLq.Model.datumOf` | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsTeichmullerMapAlgebraicClosureFiniteField.lean:24`; `Mathlib/RingTheory/WittVector/Teichmuller.lean:93`; `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCuspidalCharIsCuspidalOfMinpolyOfParam.lean:102`; `…/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean:306,317,368,393,472,484,489`; `…/DivisorProofs/CuspidalCharacterFormula.lean:74,312,380,427`; `…/DivisorProofs/GoodFamilyOfRealised.lean:78`; `src/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemRootsBarXSubC.lean:209` | Sections 13.4.9 & 13.4.9.1–13.4.9.4: conditional `(I1)` Witt-vector Teichmüller supply, zero-extension, `ParamLabel` bridges, label permutations under change of embedding, primary polynomial-kernel / invariant-subspace / affine Möbius / `AdjoinRoot` producers, and left-multiplication block test matrices, `cuspVal_eq_torusValue`, and punctured-orbit power-sum uniqueness feeding conditional `typeChar_full_of_torus` (`WittVector.instIsDomain`/`equiv`/`IsAlgClosed.lift` and Mathlib linear-algebra supplies `[Lean]`; `cuspVal_eq_psi` nonprimary branch `[Lean]`; `CuspidalCharacterFormula` conditional). | [Lean, read] |
| `GlobalTheory.CuspGL.psi_one`, `QBinomialSum.sum_gaussian_mul_prod`, `SubspaceNumber.card_subspaces_mul`; `GlobalTheory.BI.irr_of_norm_one`, `BI.virt_expand`; `GlobalTheory.CuspGL.star_virt_eq_inv`; `GlobalTheory.CuspGL.extZero_spec`; `BI.exists_irrChar_add`, `BI.isChar_zero_and_add` | `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/InvariantSubspaceMobiusInverseOneProdIco.lean:74`; `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/SumGaussianMulProd.lean:63`; `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/CardSubspacesOfFinrankMulCardBases.lean:32`; `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IrreducibleOfVirtualCharacterNormOne.lean:57`; `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/VirtualCharacterIrreducibleExpansionNormSq.lean:67`; `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/StarVirtualCharacterEqApplyInv.lean:10`; `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/GeneralLinearFunctionExtendZeroEndProperties.lean:87`; `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/ExistsIrrCharAdd.lean:47`; `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IsCharacterOverSubfieldZeroAndAdd.lean:27` | Sections 13.4.10–13.4.11: the identity value $\prod_{i=1}^{d-1}(1-q^i)$, the virtual-character integral expansion (Proposition 13.35), the norm-one lattice fact, inverse equals conjugate, `extZero_spec`, and selection of the positive sign (Theorem 13.31). | [Lean, read] |
| `UpperTheory.Zero.LLC.nameLaws`, `UpperTheory.Zero.LLC.pin`, `UpperTheory.Zero.LLC.nameCentral`, `parEx`, `parUniq`; `PM.greenCuspidal`, `GreenAll.cuspParam_all`, `exists_cuspidal_label`, `hasCuspLabel_unique`, `LabelUniqueAll.label_eq`; `GreenSeries.green_series`, `cuspParam_of_green`, `exists_perm_deg`, `exists_perm`, `eSer_eq` | `src/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/NameLaws.lean:78`; `…/PairCheckThreeTwo.lean:177`; `…/NameCentral.lean:54`; `…/CentralUnit.lean:39`; `…/ParUniq.lean:15`; `src/Development/WeilBound/CoreStatements/StandardPublishedResults/StandardTheoremStatements/HarishChandraModules.lean:12`; `src/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/GreenCuspLabels/GreenCuspidal.lean:303`; `src/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/LabelMapNonempty.lean:122`; `src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCuspidalWithLabel.lean:57`; `…/CuspidalLabelUnique.lean:360`; `src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CuspidalLabelPolynomialUniqueAllPrimes.lean:103`; `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdFactorsOfMonic.lean:243`; `src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CuspParamOfGreenParametrisation.lean:106`; `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdmissibleLabelWeightsOfGreenCuspidalParametrisa.lean:50,89,233` | Section 13.4.12: coordinate-free naming laws and Parseval-plus-shift pinning for Chapter 12 (`P15`), representation-level `GreenCuspidal`, all-primes Newton power-sum uniqueness, convention-change permutations, and exact three-clause dependency split across `green_series`, `cuspParam_of_green`, and `eSer_eq` (named interfaces in Table 13.4.12; `(U2)` discharged in §13.4.13). | [Lean, read] |
| `CuspElliptic.Statement`, `GlobalTheory.CuspGL.cuspElliptic_statement`, `isIrrChar_of_norm_one`, `isPrimitive_of_isCuspChar`; `exists_unip_bijOn_nilRad`, `char_coset_sum_eq_zero`, `charpoly_block`, `isPrimitive_extZero_of_sum_unipotent`; `regular_iff_natDegree_and_exists_elliptic`, `exists_int_coeff_of_isPrimitive`, `sum_coef_mul_eq_pair`, `character_elliptic_eq_coeff_sum_lemma`, `eq_of_isPrimitive_of_eq_on_elliptic`; `orthogonal_int_vectors_not_agree_on_regular`, `parsevalSep_bound`, `sep_numerical_ineq`, `no_norm_eight_of_fourier_vanishing_order_fifteen`, `no_norm_twelve_order_sixtythree` | `src/Formalism/UnipotentAdelicQuotients/CuspEllipticValues.lean:22`; `src/Development/AbelianVarietyTheory/Proofs/CharacterTheory/IrrCharEqOneOfSubsingleton.lean:26,34,45`; `…/ExistsStandardUnipotentRadicalBijOnNilradical.lean:124`; `…/CharacterCosetSumEqZeroOfSubgroupSum.lean:10`; `…/CharpolyBlockAndInvariantUnderStabilizerNilradic.lean:36`; `…/IsPrimitiveExtendZeroOfSumUnipotentRadical.lean:72`; `…/RegularIffNatDegreeAndExistsEllipticGL.lean:62`; `…/ExistsIntCoeffPrimitiveGLCharacter.lean:17`; `…/EqOfIsPrimitiveOfEqOnEllipticFiniteGL.lean:33,127,213`; `…/OrthogonalIntVectorsNotAgreeOnRegular.lean:21`; `…/ParsevalBoundIntegerVectorSmallFourierSupport.lean:60`; `…/SeparationNumericalIneqCuspidalGL.lean:68`; `…/NoNormEightOfFourierVanishingOrderFifteen.lean:8`; `…/NoNormTwelveOrderSixtythree.lean:107` | Section 13.4.13: from standard unipotent-block vanishing (`unipBlock`) via trace-zero idempotents and block characteristic-polynomial invariance to `IsPrimitive (extZero χ)`, Frobenius-invariant integer Gram vectors, two-tier elliptic character formulas, Parseval/Vandermonde/Fourier separation proving `cuspElliptic_statement` without `exists_regular`, and payment to `LabelMapNonempty` (`exists_regular` read in §13.4.14, Table 13.4.14). | [Lean, read] |
| `GlobalTheory.CuspFormula.exists_regular`, `CuspFormula.esymm_mem_virt`; `GlobalTheory.EsymmVirt.esymm_eq_of_psum_eq`, `exists_multisets`, `esymm_mem_virt`; `GlobalTheory.CuspGL.natDegree_mul_esymm_roots_pow`; `GlobalTheory.dvd_of_period_of_dvd_sum_powersetCard`, `card_dvd_sum_of_invariant_of_card_stabilizer_dvd`, `exists_regular_exponent_of_sum_sq_eq`; `UpperTheory.Gal.InertialTypesAlt.cuspChar` | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabel.lean:38,49`; `…/DivisorProofs/EsymmMemVirtualCharactersOfPowerSumEigenvalues.lean:39,74,110`; `…/DivisorProofs/NatDegreeMulEsymmRootsPow.lean:36`; `…/DivisorProofs/DvdOfPeriodOfDvdSumPowersetCard.lean:184`; `…/DivisorProofs/CardDvdSumOfInvariantOfCardStabilizerDvd.lean:5`; `…/DivisorProofs/ExistsRegularExponentOfSumSqEq.lean:5`; `src/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PCuspChar.lean:55` | Section 13.4.14: existence of a regular label for every primitive irreducible character of $\mathrm{GL}_d(F)$ via esymm virtual characters, the primary-class esymm identity, orbit-stabilizer period divisibility and the length argument, closed by Schur orthogonality against (Q3); exact supply to `exists_label`, `finrank_of_simple_cuspidal` and `cuspChar`; **(U1)** discharged. | [Lean, read] |
| `zIdem`, `St.ZIdemFacts`, `GlobalTheory.T.central_idempotent_properties`, `zIdemFacts`, `zIdem_act`, `eq_of_act`; `zIdemOrthogonal_holds`, `zIdemIdemCentral_holds`, `isIrr_of_simple`; `simpleIffIrr`, `nonempty_iso_iff_intertwiner`; `schur_scalar`, `centralIdemAct`; `leftRep`, `isIrr_leftRep`, `sepIrr`; `iso_of_label`, `cuspParam_all`, `greenLab`, `PendTie.greenO` | `src/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/FiniteDimensionalHcSpace.lean:18`; `…/SupportExistsAll.lean:29`; `src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralIdempotentPropertiesStatement.lean:6`; `…/CentralIdempotentProperties.lean:22,30,35`; `src/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/IntertwiningIsomorphisms/IsoIffIntertwiningHolds.lean:49,51,54`; `src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleIffIrreducible.lean:11,118`; `src/Formalism/PadicSubsetSums/StableGradedCounts/IRRCentralIdempotent.lean:27`; `src/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralIdempotentAction.lean:17`; `…/SeparableIrreducible.lean:13,41,66`; `src/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/LabelMapNonempty.lean:83,122,130`; `src/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean:70,179,250` | Section 13.4.15: categorical-to-module simplicity/intertwiner equivalences, central-character homothety and Schur inverse character inner product (`Representation.char_orthonormal`), Maschke semisimple representation-faithfulness (`sSup_simples_eq_top`), full proof of `ZIdemFacts` and `iso_of_label`, and return bridge to `PM.greenCuspidal` and `LabelMap` (`lab_spec`, `lab_inj`); **(U4)** at local R3. **(U3)** is inherited from §13.4.16. The downstream reading levels are in Table 13.4.15. | [Lean, read] |
| `GlobalTheory.IdemChar.sum_coeff_chiIdem_mul`, `sum_coeff_idemOf_mul`; `GlobalTheory.GoodTypeGeneric.isCuspProdChar_typeChar`, `isProdCuspChar_of_idemTie`, `chiIdem_mul_lvlIdem_base_ne_zero` | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffChiIdemMul.lean:1–47`; `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChiIdemMulLvlIdemBaseNeZero.lean:1–455` | [§13.4.9.5](#13495-nonvanishing-of-character-times-level-idempotents-for-cuspidal-product-types): orthogonality and exact type extraction, block cuspidality and coinduction, twisted base-level separation. Upstream `IdemTie` and the Whittaker supply remain interfaces for this reading. | [Lean, read] |
| `GlobalTheory.FinGL.whDim_parInd_eq_one`, `GlobalTheory.GenericProduct.genericMultOne`, `GlobalTheory.OneForm.oneVector_of_whittaker`, `GlobalTheory.RealOneVector.typeSum_base_eq_card` | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/` (individual paths and lines in the source ledger) | [§13.4.9.6](#13496-from-whittaker-dimension-to-the-twisted-base-level-sum): the local dimension gives the exact twisted sum at the original base level. | [Lean, read] |
| `GlobalTheory.MultOneRealised.exists_rep_of_mult_one`, `GlobalTheory.T.exists_rep_realising_char_of_multiplicity_one`, `GlobalTheory.GoodSetOfChars.exists_goodSet` | `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepRealisingCharOfMultiplicityOne.lean:20–280`, corresponding Statement:8–9, `ExistsGoodSet.lean:14–53` | [§13.4.9.7](#13497-realizing-a-character-over-its-coefficient-field-from-one-line) gives the original coefficient-field realization via the image of right multiplication in the regular representation and tracks it to the original level pair. | [Lean, read] |
| `GlobalTheory.CuspGL.psi`, `rootSum`, `IsAdditive`, `IsPrimitive`, `ipGL`; `PrimeLabOrbit.primeLab_to_regularChar`; `GrPolys.card_monic_coeff_zero_ne_zero` | `src/Development/AbelianVarietyTheory/Definitions/CommutativeAlgebra/InvariantSubspaceMobiusInverseRecEqOfFinrankLt.lean:35,65,21,17,83`; `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonicIrreducibleInjectRegularCharacterOrbits.lean:125`; `src/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NcardMonicNatDegreeCoeffZeroNeZero.lean:38` | Definition 13.3, Lemma 13.7, Proposition 13.8 (Step 2). | [Lean, read] |
| `OpenLiteratureStatements`, `global_artin_reciprocity_of_literature`, `siegel_eisenstein_simple_pole`, `literature_local`, `literature_automorphy`, `literature_cohomology`, `published_results_eigen`, `green_regular_characters_of_literature`, `published_results_first`, `published_results_arithmetic`, `every_character_of_literature_of_vWin` | `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:215,243,505,589,609,626,666,399,727,781,810` | Definition 13.2 & Proposition 13.2: 3-field root `OpenLiteratureStatements` (`Row`, `RecTExists`, `Row`), 195 literature theorems, bundle assemblers, and master bridge to `EveryCharacter` (top definitions `R3`; 151,285-module proof cone `[Lean]` / `[Open]`). | [Lean, read] |
| `OpenImageCondition`, `global_artin_reciprocity_of_open`, `green_regular_characters_of_open` | `src/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/TemperedProductOfSquareIntegrable.lean:207,225,285` | Definition 13.2(1–2): 1-field `VWin`-side root `OpenImageCondition` (`RowT`) and 62 `*_of_open` literature theorems (cone 146,662; internal proofs `[Lean]` / `[Open]`). | [Lean, read] |
| `DoublingMethodLocalZetaIntegrals`, `GlobalTheory.Published.UnusedSlot72`, `BaseChangeIsobaricTransfer`, `BaseChangeDefiniteUnitaryGroup` | `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/DiscreteSpectrumResidualClassification.lean:6,7,8,9` | Section 13.2.2(3): exhibits `UnusedSlot72 : Prop := True` alongside genuine `ResidueKilled.DM` and base-change abbreviations. | [Lean, read] |
| `GlobalTheory.Published.GlobalArtinReciprocity` (`Prop`); `globalArtinReciprocity`, `rayClassFieldSt`, `heckeLAdicCharacter` (wrappers) | `src/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/ExistsUniqueHcharOfFiniteOrder.lean:70`; `src/Development/WeilBound/CoreStatements/StandardPublishedResults/StandardTheoremStatements/GlobalArtinReciprocity.lean:8,11,14` | Section 13.2.2(2) & **Chapter 18**: states `IsGlobalArtin` (`:25–39`) and wraps `CompanionTheory.FamInh.globalArtin` (`[Lean]` / `[Open]`) into `GlobalArtinReciprocity`, `RayClassFieldSt`, and `HeckeLAdicCharacter`. | [Lean, read] |

**Summary of the chapter.** Over a finite field $\mathbb F_q$, Harish-Chandra
parabolic induction from proper Levi subgroups misses the cuspidal characters, which Green `[Green1955]`
constructed from Frobenius orbits of regular characters $\theta : \mathbb F_{q^d}^\times \to \mathbb C^\times$
(worked out explicitly on $\mathrm{GL}_2(\mathbb F_q)$ and $\mathrm{GL}_2(\mathbb F_3)$ in Section 13.2.1).
In node **P16**, `SumRangeEqRoots.lean` (Proposition 13.1) proves `GlobalTheory.GLq.Green` in 306 lines
of clean Galois theory from `GlobalTheory.Published.GreenRegularCharacters` [Lean, read], supplying
finite-level irreducibility to Part II (`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopShape.lean:33`) and depth-zero supercuspidal inertia to
Chapter 12 (`TypeLaw`). More broadly, node **P18** (`EveryCharacterOfLiteratureOfVWin.lean` and
`DenseThresholdCases/TemperedProductOfSquareIntegrable.lean`) derives 257 named literature theorems inside a 151,285-module
cone from `Row0b` and `RecTExists` alone `[Lean]`. Because every `GlobalTheory.Published.*` proposition
is proved inside the archive without axioms, narrowed or even `True`-valued slots (`UnusedSlot72`)
cannot undermine the logical soundness of `src/Main.lean` (Proposition 13.2); meanwhile, statement-fidelity
audits (`LUMI doc 07` `[Community]` and our 14 `R3` worked case studies in **Chapter 18** `[Lean, read]`)
chart what has been formalized and what remains `[Open]`. Next, in **Chapter 17**, we close Part III by
opening the additive-combinatorial Behrend sphere engine inside `HostOfField`, before turning in **Part IV
(Chapters 14–16 and 18)** to examine Masullo's trace-formula draft on its own terms, compare the two
proofs side by side, and assemble the master verification ledgers and `Published`-layer case studies!
