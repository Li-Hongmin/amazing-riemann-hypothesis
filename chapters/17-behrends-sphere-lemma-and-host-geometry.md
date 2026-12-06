# Chapter 17. Host-field geometry and Behrend's sphere lemma: inside `P5` and `HostOfField`

> **Status tags used in this chapter:** `[Lean, read]` for declarations and `sorry`-free proof
> bodies read line by line in `Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean`,
> `src/Lemmata/GeneralBFactSecondLast/Imports.lean`, `src/Formalism/FrobeniusOrbits/HostThickExists.lean`,
> `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickExists.lean`,
> `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickOrbit.lean`,
> `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ZsmulGeneratorEqZeroOfProjection.lean`,
> `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/FrameFacts.lean`,
> `src/Formalism/LocalRingCardinality/Params.lean`, `src/Formalism/LocalRingCardinality/DataHost.lean`,
> `src/Development/AutomorphicArithmetic/ThickFrames/MarkedLow.lean`,
> `src/Development/AutomorphicArithmetic/ThickFrames/ThickFrame2Large.lean`,
> `src/Development/AutomorphicArithmetic/ThickFrames/topsChoiceH.lean`,
> `src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ThinScalesIffHostBound.lean`,
> `src/Development/AutomorphicArithmetic/CoprimeRanks/SecondSetNoRelation.lean`,
> `src/Development/AutomorphicArithmetic/ShortNorms/hostOfFieldOf.lean`,
> `src/Development/AutomorphicArithmetic/CharacterBoxes/HostOfField.lean`,
> `src/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/LogConductorMulHeightLeOfPageN.lean`,
> `src/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/NoThreeConsecutiveThickPlaces.lean`,
> `src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AtMostTwoThickInWindowLongOrbit.lean`,
> `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickSetDensityLeInvFourLw.lean`, and
> `src/Formalism/BehrendSets/FinalE.lean` (`R3`). Sections 17.4.5–9 read the small-prime deduction,
> `topsBase`, the progression deweighting argument, `ShortNorm` and the finite ray projection at their
> listed local scope. The [source map](../sources/SOURCES.md#p13-host-prime-supply) gives the inherited
> review levels and named inputs.
> The exceptional-zero production and weighted-interval budget have their own local reading scope
> in §17.4.10.
>
> `[Paper]` for citations to Alpöge's `remark.pdf` and Masullo's draft; `[Community]` for public
> audit reports; `[Expository]` for classical additive-combinatorial background and worked
> lattice-sphere calculations; `[Open]` only where explicitly noted for external side cones.

In Chapters 4, 5, and 11 we treated the assembly of the concrete `Host R` record (`hostOfField`,
`src/Development/AutomorphicArithmetic/CharacterBoxes/HostOfField.lean:8`) as a black box supplying
the host-side hypothesis `EAtH` of `core_gm` (`P6`) alongside the subexponential conductor-height
inequality `log_conductor_mul_height_le_of_pageN` (`P12`). Opening that box reveals one of the
cleanest, most self-contained gems of classical mathematics in the entire 175,187-file archive:
a **generalized Behrend sphere construction** (`hostThickExists` in
`src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickExists.lean:181` and `thickFrame2` in
`src/Development/AutomorphicArithmetic/ThickFrames/ThickFrame2Large.lean:29`), built directly atop
Mathlib's formalization of F. A. Behrend's 1946 theorem `[Behrend1946]`
(`Behrend.exists_large_sphere`, `Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean:245`)
[Lean, read]!

Every proof in this engine sits in tiny import cones (`0` to `1,314` archive modules) and uses
nothing beyond **strict Euclidean convexity of spheres in $\mathbb Z^S$, carry-free signed base-$B$
expansion, the pigeonhole principle, and the arithmetic-geometric mean inequality**. Better yet,
reading it line by line (`R3`) simultaneously:

1. explains **why** the CM host group $\varphi.\Psi$ must be partitioned into *top*, *thick*, and
   *thin* places (`src/Formalism/LocalRingCardinality/DataHost.lean:129–136`) before the chain-slope and Schur bounds of Part II can
   close;
2. exhibits the exact mechanism by which strict sphere convexity caps every Frobenius progression
   window of length $L_w$ at **at most two thick places** (`hostThickOrbit`, `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickOrbit.lean:132`,
   and `LongWindow.main`, `src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AtMostTwoThickInWindowLongOrbit.lean:27`) while keeping the thick-set
   cardinality subexponentially close to the full group order ($\lvert T_2 \rvert \ge x^{-\varepsilon}\,\varphi.\mathrm{ord}$);
3. resolves a subtle structural puzzle from `remark.pdf` (p. 4, item 19) [Paper; remark p. 4] and
   early community scans (`LUMI doc 06` [Community]): why Behrend sets were dropped from the
   Iwasawa window pigeonhole of node **P12** (`VWin`), yet remain **load-bearing on the main
   `src/Main.lean` spine** inside host-field assembly (`src/Development/AutomorphicArithmetic/CharacterBoxes/HostOfField.lean:8`)!

---

## 17.1 Motivation

### 17.1.1 Why CM host places split into `topPlaces`, `thickPlaces`, and `IsThin`

Recall from Chapters 4 and 5 how a host field $E \subset \mathbb Q(\zeta_N)$ ($2^{e+2} \mid N$,
$q \equiv 3 \pmod 8$, $d \equiv 7 \pmod{16}$) is organized by its finite Galois frame `φ : Frame`
(`src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ZsmulGeneratorEqZeroOfProjection.lean:15`)
[Lean, read]:

- The core abelian group `φ.A = Fin φ.ord` has order $\varphi.\mathrm{ord} = n \asymp x^{2 + 8\varepsilon}$,
  containing a distinguished cyclic $2$-power subgroup `φ.A0 = ⟨φ.a0⟩` of order
  $n_0 := \operatorname{addOrderOf}(\varphi.a_0) \mid 2^e$ (`src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/FrameFacts.lean:249`) and bounded index
  $o := \varphi.\mathrm{ord} / n_0 \le C_o$ (`src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ZsmulGeneratorEqZeroOfProjection.lean:68–70`).
- Multiplying `φ.MA` (the multiplicative copy of `φ.A`) by the four-element sign group
  $G_0 = \mathbb Z^\times \times \mathbb Z^\times = \{(\pm 1, \pm 1)\}$ tracking the quadratic
  subfields $\mathbb Q(\sqrt{-q})$ and $K = \mathbb Q(\sqrt{-d})$ forms the ambient host Galois
  group `φ.GG = G0 × φ.MA` of order $4\,\varphi.\mathrm{ord}$ (`natCard_GG`, `:137`).
- Inside `φ.GG`, the index-$2$ subgroup `φ.Psi := ker φ.chD` (consisting of elements with second
  sign $+1$, cardinality $f = 2\,\varphi.\mathrm{ord}$, parametrizing the archimedean CM type of $E$!)
  decomposes into **two disjoint sheets** of size $\varphi.\mathrm{ord}$ (`mem_Psi_iff_tau`,
  `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/FrameFacts.lean:136`):
  $$\varphi.\Psi \;=\; \tau_1(\varphi.A) \;\sqcup\; \tau_2(\varphi.A),
  \qquad
  \tau_1(t) = \bigl((+1, +1),\, \iota(t)\bigr),
  \quad
  \tau_2(t) = \bigl((-1, +1),\, \iota(t)\bigr).$$

Now open `src/Formalism/LocalRingCardinality/DataHost.lean:129–136` [Lean, read] and look at how a
host `H : Host R` partitions the $2\,\varphi.\mathrm{ord}$ places of `R.Psi` into **three disjoint
classes**:

1. **`topPlaces := H.TT.image R.tau1` (`:129`):** A subset of the $+1$ sheet $\tau_1(R.A)$ of
   cardinality $\lvert TT \rvert \asymp \delta_1 n = x^{-\varepsilon/8} n$, selected via probabilistic
   Bernoulli sampling (`topsChoiceH`,
   `src/Development/AutomorphicArithmetic/ThickFrames/topsChoiceH.lean:30`) so that it equidistributes
   across prime residue classes (`Shares`) while avoiding bad concentration (`BadOK`). In Chapters 5
   and 6, `topPlaces` carries the high Harish-Chandra weight $a_T$ that detects the Riesz prime sum `ASK`!
2. **`thickPlaces := H.T2.image (fun s => R.tau2 (R.dig s + H.u0))` (`:133–134`):** A translated
   subset inside the $-1$ sheet $\tau_2(R.A)$ (automatically disjoint from `topPlaces` because
   $\tau_1(t) \neq \tau_2(t')$ on the first sign coordinate! `FactTopsThick`, `:195`), indexed by a
   subset $T_2 \subseteq \{1, \dots, \lfloor n_0 / (4 L_w) \rfloor\}$ along the cyclic generator
   orbit $\mathrm{dig}(s) = s \cdot a_0 \in A_0$.
3. **`IsThin g` (`:136`):** Every remaining place $g \in R.\Psi \setminus (\mathrm{topPlaces} \cup \mathrm{thickPlaces})$.

Why does the chain of theta lifts need **both** `topPlaces` and a second "thick" set `thickPlaces`
with delicate additive-combinatorial geometry [Expository]? Follow the two competing pressures on
`H.T2` along the $m$-step chain of Chapters 6–9:

- **Pressure A — Avoiding clustering along Frobenius orbits (upper local-density pressure):**
  When an inert or signal prime $p$ acts on CM places $g \in R.\Psi$ by powers of its Frobenius
  element $\varphi \in R.\mathrm{GG} \setminus R.\Psi$ ($\varphi \neq \mathrm{cc}$), the induced
  place orbit `placeOf (φ^i * τ)` marches along an **arithmetic progression**
  $$i \longmapsto t_0 + i \cdot h \qquad \bigl(t_0 = \iota^{-1}(\tau_2),\ h = \iota^{-1}(\varphi_2) \in R.A\bigr)$$
  (`src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AtMostTwoThickInWindowLongOrbit.lean:20–24`). In the Harish-Chandra and Schur lattice bounds of
  Part II (`win_thick` in `src/Formalism/LocalRingCardinality/DataParams₂.lean:175`, `src/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/NoThreeConsecutiveThickPlaces.lean:222`, and
  `LongWindow.main` in `src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AtMostTwoThickInWindowLongOrbit.lean:27`), whenever $\varphi$ generates a
  long orbit ($4 L_w < \operatorname{ord}(h)$, where the window length is
  $L_w = \mathrm{Lwv}(s) = \lceil 405\log x \rceil + \lceil 30/\varepsilon \rceil \asymp \log x$),
  **hitting three or more thick places inside a single window of length $L_w$ — or three consecutive
  orbit steps $i, i+1, i+2$ — would cause local slope/weight contributions to pile up linearly in
  $L_w$ and wreck the error brackets of `SizeData₂`!** Even stronger: to rule out *any* three hits
  $i_0 \le a < b < c < i_0 + L_w$ along $t_0 + i \cdot h$, it is **not enough** for $T_2$ merely to
  avoid $3$-term arithmetic progressions ($s_2 - s_1 = s_3 - s_2$, corresponding to $c - a = 2(b - a)$)!
  Cross-multiplying $(b - a)(s_c - s_a) = (c - a)(s_b - s_a)$ requires $T_2$ to avoid **all
  non-trivial affine integer relations**
  $$j\,(s_2 - s_1) \;=\; i\,(s_3 - s_1) \qquad \bigl(0 < \lvert i \rvert, \lvert j \rvert \le L_w,\ i \neq j\bigr),$$
  formalized as `NoRel T2 Lw` (`src/Formalism/FrobeniusOrbits/HostThickExists.lean:13`)!
- **Pressure B — Keeping $\lvert T_2 \rvert$ nearly linear in $n_0$ (lower global-size pressure):**
  At the same time, averaging over coset shifts $u_0 \in R.A$ (`coverS_carry` in Chapter 6) divides
  total chain budgets by the thick-frame share $\lvert T_2 \rvert / \varphi.\mathrm{ord}$. For that
  share loss to be absorbed into $x^{O(\varepsilon)}$, `thickFrame2` (`src/Development/AutomorphicArithmetic/ThickFrames/ThickFrame2Large.lean:34`)
  demands the **near-full lower bound**
  $$\lvert T_2 \rvert \;\ge\; x^{-\varepsilon}\,\varphi.\mathrm{ord}!$$

### 17.1.2 Why greedy/Sidon sets fail polynomially while Behrend spheres win — and the two "Behrend" threads

<a id="p13-roth-companion"></a>

The Roth companion asks for the largest subset of an integer interval that avoids a three-term arithmetic progression. It supplies the classical upper bound by finite Fourier analysis and a density increment on a shorter progression. Behrend’s sphere supplies the existence lower bound, and the encoded sphere below supplies the bounded-relation witness for the host. [Roth companion](17-roth-three-term-progressions.md) · [Declaration map](../sources/roth-source-map.md)

For classical background on how sumsets grow in prime cyclic groups, see the proof of Cauchy–Davenport and its worked examples. The construction below concerns the bounded-ratio relation condition on the integer representatives. [Cauchy–Davenport companion](17-cauchy-davenport.md) · [Kneser companion](17-kneser.md)

The Plünnecke–Ruzsa companion starts from an upper bound on $|A+B|/|A|$ and controls the cardinalities of repeated sums and differences. Behrend starts from a different requirement. Its large progression-free sets avoid specific triples, and the host needs the bounded-ratio exclusion `NoRel` and an integer range condition to control orbit-window hits. The periodic example in the companion has growth ratio one and still contains a three-term progression. [Plünnecke–Ruzsa companion](17-plunnecke-ruzsa.md)

The small-tripling companion uses the same Ruzsa inputs to cover $4A$ by translates of $2A$ in finite abelian groups. Its subgroup example has tripling ratio one and violates the host relation condition. [Small tripling and approximate subgroups](17-small-tripling-and-approximate-subgroups.md)

<a id="p13-energy-companion"></a>

Additive energy counts coincidences a₁ + a₂ = a₃ + a₄ instead of distinct sums. The Balog–Szemerédi–Gowers companion proves, with explicit constants, that large energy gives a large subset with a small difference set. Its far-noise example shows why the subset is needed. The host uses the sphere witness below rather than energy, and an interval of large energy already violates `NoRel`. [Balog–Szemerédi–Gowers companion](17-balog-szemeredi-gowers.md) · [Declaration map](../sources/SOURCES.md#ch17-bsg-sources)

<a id="p13-finite-order-companion"></a>

In a finite partial order, strict comparisons can be joined into chains. Dilworth’s theorem measures the minimum chain partition by the largest antichain, and Kőnig’s matching–cover construction produces both witnesses. The host’s `NoRel` field requires a bounded integer relation exclusion among triples. [Finite posets, matchings, and Dilworth’s theorem](17-dilworth.md) · [Declaration map](../sources/SOURCES.md#ch17-dilworth-sources)

<a id="p13-boolean-layer-companion"></a>

In the Boolean lattice, an antichain spends a single weight budget across all subset-size layers. The LYM and Sperner companion counts permutation chains and gives the sharp bound for families of bounded chain length. Its largest-layer example parallels the squared-norm partition used to find a large Behrend sphere. The host’s relation and orbit estimates use the sphere construction and its integer encoding. [LYM and Sperner companion](17-lym-and-sperner.md) · [Declaration map](../sources/SOURCES.md#ch17-lym-sources)

<a id="p13-intersecting-family-companion"></a>

The Erdős–Ko–Rado companion fixes one Boolean-lattice layer and asks how many of its members can meet pairwise. It uses labelled circular orders and the uniform incidence count to prove a sharp bound. The sphere construction below supplies the host’s integer relation exclusion. [Erdős–Ko–Rado companion](17-erdos-ko-rado.md) · [Declaration map](../sources/SOURCES.md#ch17-ekr-sources)

<a id="p13-shadow-companion"></a>

A uniform family determines a lower shadow by deleting one label at a time. The Kruskal–Katona companion proves the smallest shadow size and its iterates using the colex order. The formal intersecting-family proof consumes the full-layer shadow comparison. [Kruskal–Katona companion](17-kruskal-katona.md) · [Declaration map](../sources/SOURCES.md#ch17-kruskal-katona-sources)

<a id="p13-hamming-lp-companion"></a>

A code in the binary cube excludes specified distances between pairs. Delsarte’s bound groups the finite Fourier constraints by character weight and tests the resulting distance distribution with a polynomial. The sphere witness below handles bounded integer relations among triples in the host, and §17.4.9 uses a full character sum for the principal ray class. [Delsarte companion](17-delsarte-hamming-bound.md) · [Declaration map](../sources/SOURCES.md#ch17-delsarte-hamming-sources)

<a id="p13-finite-dependence-companion"></a>

The finite Lovász local lemma gives probabilistic existence when bad events are rare and independent of the sigma algebra of their nonneighbors. Its two-coloring application illustrates how finite lists of forbidden configurations can be avoided. The host uses a sphere layer and a carry-free integer encoding to obtain a quantitative size bound and the bounded-ratio exclusion used in its orbit estimate. [Finite Lovász local lemma](17-lovasz-local-lemma.md) · [Source map](../sources/SOURCES.md#ch17-local-lemma-sources)

<a id="p13-janson-companion"></a>

On a fixed finite set of integers, each forbidden triple for `NoRel` defines the event that all three of its members are selected. The Janson companion proves upper and lower bounds on the probability of avoiding all such events in an independent product sample. The sphere construction below supplies the size and range of the host witness used by the orbit argument. [Janson’s inequality](17-janson-inequality.md) · [Declaration map](../sources/SOURCES.md#ch17-janson-sources)

<a id="p13-set-pair-companion"></a>

The Bollobás companion selects pairs of disjoint finite sets under a two-sided cross condition and charges each pair one reciprocal binomial coefficient. A uniform random linear order of the common ground set makes the pair events disjoint, which proves the unit budget and the sharp uniform bound with pairs of different unions allowed. The host’s bounded-ratio relation exclusion keeps its separate sphere and encoding supply below. [Bollobás set-pair companion](17-bollobas-set-pairs.md) · [Declaration map](../sources/SOURCES.md#ch17-bollobas-sources)

<a id="p13-sunflower-companion"></a>

A sunflower asks for several distinct sets with the same intersection in each pair. The Erdős–Rado companion proves the classical bound by a maximal disjoint subfamily, a transversal incidence count and deletion of a common element. This is finite-family background. The encoded sphere below supplies the integer set used in the host. [Sunflower companion](17-erdos-rado-sunflower.md) · [Declaration map](../sources/SOURCES.md#ch17-sunflower-sources)

Pause and test whether a naive construction of $T_2 \subset \{1, \dots, N\}$ ($N := \lfloor n_0 / (4 L_w) \rfloor$)
could satisfy both `NoRel T2 Lw` and $\lvert T_2 \rvert \ge x^{-\varepsilon}\,\varphi.\mathrm{ord}$ [Expository]:

1. **Why Sidon ($B_2$) or greedy sets fail by a polynomial factor $x^{1 + 3\varepsilon}$:**
   A Sidon set $T \subset \{1, \dots, N\}$ (in which all pairwise differences $s_2 - s_1$ are
   distinct) has $\binom{\lvert T \rvert}{2} \le N$, so $\lvert T \rvert \le \sqrt{2N} + 1 \ll n_0^{1/2} \asymp x^{1 + 4\varepsilon}$.
   Even a greedy set avoiding $j(s_2 - s_1) = i(s_3 - s_1)$ for $\lvert i \rvert, \lvert j \rvert \le L_w$
   without geometric structure only guarantees $\lvert T \rvert \gg (N / L_w^2)^{1/2} \asymp x^{1 + 4\varepsilon} / (\log x)^{3/2}$
   — falling short of $x^{-\varepsilon}\,\varphi.\mathrm{ord} \asymp x^{2 + 7\varepsilon}$ by more
   than **$x$**!
2. **Why Behrend's Euclidean sphere trick achieves $\exp(-C\sqrt{\log n_0 \cdot \log L_w})$:**
   In a celebrated two-page note in 1946 `[Behrend1946]`, Felix Behrend noticed two elementary miracles
   about the Euclidean sphere $\mathbb S_k := \{v \in \{0, \dots, d-1\}^S : \sum_{m=0}^{S-1} v_m^2 = k\}$
   in high dimension $S$:
   - **Strict convexity kills ALL collinear triples at once — not just midpoints!** Any three
     distinct points on a Euclidean sphere cannot lie on a common straight line in $\mathbb R^S$.
     Hence **no** non-trivial affine relation $v_2 - v_1 = \frac{i}{j}(v_3 - v_1)$ ($j \neq 0$,
     $i \neq j$, $v_r$ distinct) can ever hold on $\mathbb S_k$ (`sphere_rel`, `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickExists.lean:36`)!
   - **Carry-free base-$B$ projection preserves linear relations when $B = 4 L_w d$:** Encoding each
     vector $v \in \{0, \dots, d-1\}^S$ as the base-$B$ integer $\sum_{m=0}^{S-1} v_m B^m$ with base
     $B := 4 L_w d$ leaves enough digit headroom ($\lvert j(v_{2,m}-v_{1,m}) - i(v_{3,m}-v_{1,m}) \rvert \le 2 L_w(d-1) < B$)
     that no carry can ever propagate between adjacent digits when testing $j(s_2 - s_1) = i(s_3 - s_1)$!
   - **Pigeonholing $d^S$ box points into $\le S d^2$ squared radii costs only $S d^2$, balanced at
     $S \asymp \sqrt{\log n_0 / \log L_w}$:** Because $(4 L_w)^S$ costs $\exp(S \log(4 L_w))$ while
     $S d^2$ costs $\exp(2 \frac{\log n_0}{S})$, balancing $S \log L_w \approx \frac{\log n_0}{S}$
     picks dimension $S \asymp \sqrt{\frac{\log n_0}{\log L_w}}$ and loses only
     $$\exp\Bigl(-O\bigl(\sqrt{\log n_0 \cdot \log L_w}\bigr)\Bigr)!$$
   Since $\log n_0 \asymp \log x$ and $\log L_w \asymp \log\log x$, the Behrend loss factor
   $\exp\bigl(-64\sqrt{\log n_0 \cdot \log L_w}\bigr) = \exp\bigl(-O(\sqrt{\log x \cdot \log\log x})\bigr)$
   grows **slower than $x^\varepsilon$ for every fixed $\varepsilon > 0$** (by weighted AM–GM, Theorem
   17.4 below; contrast Roth's 1953 upper bound $O(N / \log\log N)$ for 3-AP-free sets `[Roth1953]`)!

3. **Clearing up the two "Behrend" threads in the archive (`P12` vs `HostOfField`):**
   In `remark.pdf` (p. 4, item 19 and fn. 7) [Paper; remark p. 4], Alpöge mentioned an October step
   using Behrend sets to tune the Iwasawa tower in `VWin` (`P12`) and remarked that it looked
   unnecessary. Indeed, as we saw in Chapter 11 (Section 11.5.1), on the **P12 `VWin`** branch the
   Iwasawa root-avoidance window uses the elementary pigeonhole count `BConst.J`
   (`src/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimeSetBoundDataOfPrimitiveChar.lean:20`), while the 14-file folder `src/Formalism/BehrendSets/`
   is an evolutionary remnant whose top export `Formalism.BehrendSets.FinalE.trivStab`
   (`src/Formalism/BehrendSets/FinalE.lean:12`, proved in `src/Formalism/BehrendSets/BehrendVariance/TotientLeOfIsPrimitiveRoot.lean:65`) is
   actually a Minkowski cyclotomic matrix torsion-freeness lemma (still imported inside the
   congruence-subgroup cone!). **By contrast, Behrend's genuine sphere projection was never dropped
   from the proof of RH:** it lives in `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickExists.lean`
   and `src/Development/AutomorphicArithmetic/ThickFrames/ThickFrame2Large.lean`, called directly on
   the `src/Main.lean` spine via:

   > `src/Main.lean` $\to \cdots \to$ `src/Development/AutomorphicArithmetic/CharacterBoxes/SupplyChi.lean:8` $\to$ `src/Development/AutomorphicArithmetic/CharacterBoxes/HostOfField.lean:8` $\to$ `src/Development/AutomorphicArithmetic/ShortNorms/hostOfFieldOf.lean:76` $\to$ `src/Development/AutomorphicArithmetic/ThickFrames/ThickFrame2Large.lean:37` $\to$ `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickExists.lean:302` $\to$ `Behrend.exists_large_sphere`!

---

## 17.2 Worked examples

Before stating the general Lean types, let us compute two small-dimensional Behrend sphere encodings
and the AM–GM scale balance completely by hand [Expository].

### 17.2.1 Lattice spheres in $\mathbb Z^2$ and $\mathbb Z^3$ encoded in base $B = 4 L d$

**Example A: Dimension $S = 2$, box side $d = 6$, radius $k = 25$, and window bound $L = 2$.**
Inside the $6 \times 6$ integer grid $\mathrm{box}(2, 6) = \{0, 1, 2, 3, 4, 5\}^2$ of $6^2 = 36$
points, squared Euclidean norms $v_0^2 + v_1^2$ lie in $\{0, 1, \dots, 2 \cdot 5^2 = 50\}$. On the
circle $v_0^2 + v_1^2 = 25$, there are **four** grid points:
$$v^{(1)} = (5, 0),\qquad v^{(2)} = (4, 3),\qquad v^{(3)} = (3, 4),\qquad v^{(4)} = (0, 5).$$
Set $L = 2$, so the archive's carry-free base (`noRel_image`, `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickExists.lean:86`) is
$$B \;:=\; 4 L d \;=\; 4 \times 2 \times 6 \;=\; 48.$$
Applying `Behrend.map 48` ($v \mapsto v_0 + 48\,v_1$) maps the four circle points injectively to the
four natural numbers:
$$T \;=\; \bigl\{5,\; 148,\; 195,\; 240\bigr\} \;\subset\; \{0, 1, \dots, 48^2 - 1 = 2{,}303\}$$
($5 + 48\cdot 0 = 5$, $4 + 48\cdot 3 = 148$, $3 + 48\cdot 4 = 195$, $0 + 48\cdot 5 = 240$).

Let us verify **by hand** that no three distinct elements $s_1, s_2, s_3 \in T$ can satisfy
$j(s_2 - s_1) = i(s_3 - s_1)$ for **any** nonzero integers $i \neq j$ with $\lvert i \rvert, \lvert j \rvert \le L = 2$:

1. **Test a concrete triple:** Take $s_1 = 5$, $s_2 = 148$, $s_3 = 195$, so $s_2 - s_1 = 143$ and
   $s_3 - s_1 = 190$. Since $\gcd(143, 190) = 1$, an equality $j \cdot 143 = i \cdot 190$ with
   $j \neq 0$ requires $190 \mid j$, impossible for $0 < \lvert j \rvert \le 2$!
2. **See why base $48$ kills carries for *every* triple at once:** Write $s_r = v_{r,0} + 48\,v_{r,1}$
   with $0 \le v_{r,m} \le 5$. An integer equality $j(s_2 - s_1) - i(s_3 - s_1) = 0$ rewrites as
   $$c_0 + 48\,c_1 \;=\; 0, \qquad\text{where}\qquad c_m := j(v_{2,m} - v_{1,m}) - i(v_{3,m} - v_{1,m}) \in \mathbb Z.$$
   Because $\lvert v_{r,m} - v_{1,m} \rvert \le 5 < d = 6$ and $\lvert i \rvert, \lvert j \rvert \le 2$,
   each signed coefficient $c_m$ satisfies
   $$\lvert c_m \rvert \;\le\; 2 \cdot 5 + 2 \cdot 5 \;=\; 20 \;<\; 48 = B!$$
   Reducing $c_0 + 48 c_1 = 0$ modulo $48$ gives $48 \mid c_0$, which together with $\lvert c_0 \rvert < 48$
   forces **$c_0 = 0$**, and dividing by $48$ then forces **$c_1 = 0$** (`goal1`, `src/Lemmata/GeneralBFactSecondLast/Imports.lean:5`)!
   Hence $j(v_2 - v_1) = i(v_3 - v_1)$ as vectors in $\mathbb Z^2$. Since $v_1, v_2, v_3$ lie on
   $x^2 + y^2 = 25$, substituting $v_2 - v_1 = \frac{i}{j}(v_3 - v_1)$ into
   $\lVert v_2 \rVert^2 - \lVert v_1 \rVert^2 = 0 = \lVert v_3 \rVert^2 - \lVert v_1 \rVert^2$ yields
   $i(i - j)\lVert v_3 - v_1 \rVert^2 = 0$, forcing $v_3 = v_1$ (if $i \neq 0$) or $v_2 = v_1$
   (if $i = 0$), contradiction!

**Example B: Dimension $S = 3$, box side $d = 4$, pigeonhole sphere $k = 9$, and orbit wrap-around check.**
In $\mathrm{box}(3, 4) = \{0, 1, 2, 3\}^3$, there are $4^3 = 64$ lattice points, while $\sum_{m=0}^2 v_m^2$
takes values in $\{0, 1, \dots, 3 \cdot 3^2 = 27\}$ ($28$ possible radii). By the pigeonhole principle
(`exists_large_sphere_aux`, `Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean:237`), at least one sphere has cardinality
$\ge \lceil 64 / 28 \rceil = 3$. In fact, at radius **$k = 9$**, the decompositions $9 = 3^2 + 0^2 + 0^2 = 2^2 + 2^2 + 1^2$
give **six** points in $\{0, 1, 2, 3\}^3$! With $L = 2$ and $B = 4 L d = 4 \cdot 2 \cdot 4 = 32$,
encoding via $\mathrm{map}_{32}(v_0, v_1, v_2) = v_0 + 32\,v_1 + 1{,}024\,v_2$ produces:

| Sphere vector $v \in \{0, 1, 2, 3\}^3$ | Check $v_0^2 + v_1^2 + v_2^2 = 9$ | Base-$32$ image $s = v_0 + 32 v_1 + 1024 v_2$ | Check $4 L s = 8 s$ |
|---|---|---|---|
| $(3, 0, 0)$ | $9 + 0 + 0 = 9$ | $3$ | $24$ |
| $(0, 3, 0)$ | $0 + 9 + 0 = 9$ | $96$ | $768$ |
| $(2, 2, 1)$ | $4 + 4 + 1 = 9$ | $1{,}090$ | $8{,}720$ |
| $(2, 1, 2)$ | $4 + 1 + 4 = 9$ | $2{,}082$ | $16{,}656$ |
| $(1, 2, 2)$ | $1 + 4 + 4 = 9$ | $2{,}113$ | $16{,}904$ |
| $(0, 0, 3)$ | $0 + 0 + 9 = 9$ | $3{,}072$ | $24{,}576$ |

Now embed $T_2 = \{3, 96, 1{,}090, 2{,}082, 2{,}113, 3{,}072\}$ into the cyclic $2$-group
$\mathbb Z / n_0 \mathbb Z$ at $n_0 = 2^{15} = 32{,}768$! Notice that every $s \in T_2$ satisfies
**$4 L s \le 24{,}576 < 32{,}768 = n_0$** (`second_set_range`, `src/Formalism/LocalRingCardinality/DataHost.lean:106`). Why is that
factor of $4 L$ in $4 L s < n_0$ so crucial? Because when we test three hits $t_0 + a h, t_0 + b h, t_0 + c h$
($0 \le a < b < c < L$) in $\mathbb Z / n_0 \mathbb Z$, cross-multiplying modulo $n_0$ only gives
$$n_0 \;\big|\; X := (c - a)(s_b - s_a) - (b - a)(s_c - s_a) \qquad\text{in }\mathbb Z!$$
Since $0 < c - a, b - a < L$ and $0 \le s < \frac{n_0}{4 L}$, both products $(c - a)(s_b - s_a)$
and $(b - a)(s_c - s_a)$ have absolute value strictly below $L \cdot \frac{n_0}{4L} = \frac{n_0}{4}$,
so **$\lvert X \rvert < \frac{n_0}{2} < n_0$**, upgrading modular divisibility $n_0 \mid X$ into the
**exact integer equality $X = 0$** (`ThickOrbit.key`, `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickOrbit.lean:60–63`)!

### 17.2.2 Numerical check of the AM–GM bridge ($C = 32 \implies C_T = 64$) and conductor-height bound

Let us also check how the archive's explicit constants behave at $\varepsilon = \frac{1}{60} < \frac{1}{52}$:

1. **Turning $\exp(-32\sqrt{\log n_0 \cdot \log L_w})$ into $x^{-\varepsilon}$ (`src/Development/AutomorphicArithmetic/ThickFrames/ThickFrame2Large.lean:38–146`):**
   Theorem 17.2 (`hostThickExists`) proves `HostThickExists` with constant **$C = 32$**, giving a
   `NoRel T Lw` set of size $\ge \frac{n_0}{L_w}\exp(-32 u)$ where $u := \sqrt{\log n_0 \cdot \log L_w}$.
   Setting $\delta := \frac{\varepsilon}{3 C} = \frac{1}{5{,}760}$, weighted AM–GM
   $u = \sqrt{(\delta\log n_0)(\frac{\log L_w}{\delta})} \le \frac{1}{2}\bigl(\delta\log n_0 + \frac{\log L_w}{\delta}\bigr)$
   gives
   $$32\,u \;\le\; \frac{32\delta}{2}\,\log n_0 + \frac{32}{2\delta}\,\log L_w
   \;=\; \frac{\varepsilon}{6}\,\log n_0 + \frac{3 \cdot 32^2}{2\varepsilon}\,\log L_w
   \;=\; \frac{\log n_0}{360} + 92{,}160\,\log L_w.$$
   Since $\log n_0 \le \log C_o + (2 + 8\varepsilon)\log x < \log C_o + 3\log x$, the first term is at
   most $\frac{\varepsilon}{2}\log x + \frac{\varepsilon}{6}\log C_o$ — **using up only half of our
   $\varepsilon\log x$ budget** — while $\log L_w = O(\log\log x)$ is $o(\log x)$, so the remaining
   $\frac{\varepsilon}{2}\log x$ absorbs $92{,}160\log L_w + \log(4 C_o L_w)$ for all large $x$, and
   erasing $0$ (`T.erase 0`) yields $C_T = 2 C = \mathbf{64}$!
2. **Checking `log_conductor_mul_height_le_of_pageN` (`src/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/LogConductorMulHeightLeOfPageN.lean:6`):**
   With $C_t = 401$, $2^e \le 2 x^{2 + 8\varepsilon}$ (`PageN`), $N \le 2^{e+2} m q d$, $t \le x^{401}$,
   and $\log(q d) \le x^{\varepsilon/4}$, taking logarithms gives
   $$\log(N t) \;\le\; 3\log 2 + \log m + (403 + 8\varepsilon)\log x + x^{\varepsilon/4}
   \;\le\; 3\log 2 + \log m + 404\log x + x^{\varepsilon/4}.$$
   Once $x^{\varepsilon/4}$ exceeds $2(3\log 2 + \log m)$ and $404\log x \le \frac{1}{2} x^{\varepsilon/4}$,
   the first three terms sum to at most $x^{\varepsilon/4}$, giving $\log(N t) \le 2 x^{\varepsilon/4}$!

---

## 17.3 Definitions

We now record the exact Lean definitions from Mathlib (`Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean`) and the archive's
`FrobeniusOrbits/`, `TotientGaloisClasses/`, `LocalRingCardinality/`, `ThickFrames/`, and
`ShortNorms/` directories.

### 17.3.1 Mathlib's `Behrend` box, sphere, and base-$B$ map (`Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean` & `GeneralBFactSecondLast/Imports.lean`)

**Motivation. [Expository]** We want many integers below $n$ with no forbidden linear relation among three of them. Behrend's idea is to produce them in two steps. First choose many lattice points on one Euclidean sphere. A line meets a sphere in at most two points, so no three distinct chosen points are collinear. In particular none is the midpoint of two others. Then read each lattice point as the digit string of an integer. If the radix is large enough that adding two digit strings never carries, a linear relation among the integers is the same as the corresponding relation among the digit vectors. The relation then fails because the sphere is strictly convex. The box supplies the digit range. Slicing the box into spheres and using pigeonhole gives a large slice. This subsection fixes the three Mathlib objects and proves the facts used later. The archive's stronger relation-freeness for ratios $i/j$ with $\lvert i\rvert,\lvert j\rvert\le L$ is proved in [§17.4.2](#1742-strict-sphere-convexity-and-hostthickexists-with-explicit-constant-c32-thickexistslean).

**Examples. [Expository]** *(a) The box $\{0,1\}^3$.* Here $n=3$ and $d=2$. The box has $2^3=8$ points, and $\sum_m v_m^2$ counts the ones in $v$. The four spheres $k=0,1,2,3$ are the Hamming layers, of sizes $1,3,3,1$, adding up to $8$. The possible radii are $0,\ldots,n(d-1)^2=3$, so pigeonhole guarantees a sphere with at least $8/4=2$ points, and the largest has $3$. Mathlib's radix is $2d-1=3$. The layer $k=1$ maps to $\{1,3,9\}$ and the layer $k=2$, consisting of $(1,1,0),(1,0,1),(0,1,1)$, maps to $\{4,10,12\}$. Neither contains a three-term progression, since $1+9\ne 2\cdot3$ and $4+12\ne2\cdot10$. Radix $2$ is a bijection from the box onto $\{0,\ldots,7\}$, which contains progressions. Only the sphere condition removes them.

*(b) The box $\{0,1,2\}^2$.* Here $n=2$, $d=3$ and $9$ points. The squared norms and their slices are $k=0$: $(0,0)$; $k=1$: $(1,0),(0,1)$; $k=2$: $(1,1)$; $k=4$: $(2,0),(0,2)$; $k=5$: $(2,1),(1,2)$; $k=8$: $(2,2)$. The sizes $1,2,1,2,2,1$ add up to $9$. The values $3,6,7$ in $\{0,\ldots,8\}$ give empty slices. In radix $5$ the box maps to $\{0,1,2,5,6,7,10,11,12\}$, nine distinct numbers.

*(c) Carry against no carry.* Take $n=3$, $d=3$, $k=5$. The sphere consists of the six permutations of $(0,1,2)$. Put $x=(1,2,0)$, $y=(2,0,1)$, $z=(0,2,1)$, listing digits from the units place. Digitwise, $x+z=(1,4,1)$ and $2y=(4,0,2)$, which differ. In radix $3$ the digit $4$ carries, and both strings evaluate to $1+4\cdot3+1\cdot9=4+0+2\cdot9=22$. So the radix-$3$ images $7,11,15$ form a progression. In radix $5=2d-1$ no digit of $x+z$ or $2y$ reaches $5$, and the values are $1+4\cdot5+1\cdot25=46$ and $4+2\cdot25=54$. The radix-$5$ image of the sphere is $\{7,11,27,35,51,55\}$ and has no three-term progression.

**Definition 17.1 (`Behrend.box`, `Behrend.sphere`, `Behrend.map`, `Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean:97,110,133`, and `goal1`, `src/Lemmata/GeneralBFactSecondLast/Imports.lean:5`).** [Lean, read]

1. **Integer box and discrete sphere (`Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean:97–110`):** For natural numbers $S, d, k \in \mathbb N$,
   $$\mathrm{Behrend.box}(S, d) := \bigl\{v : \mathrm{Fin}\,S \to \mathbb N \;\big|\; \forall m,\ v(m) < d\bigr\}
   \qquad\bigl(\text{cardinality } d^S,\text{ `:103`}\bigr),$$
   $$\mathrm{Behrend.sphere}(S, d, k) := \Bigl\{v \in \mathrm{Behrend.box}(S, d) \;\Big|\; \sum_{m \in \mathrm{Fin}\,S} v(m)^2 = k\Bigr\}.$$
   The box is the finite product `Fintype.piFinset fun _ => range d` and the sphere is a `Finset.filter` of it. The coordinates are natural numbers, so the sphere is the part of the Euclidean sphere of radius $\sqrt k$ in the closed positive orthant.
2. **Additive base-$B$ evaluation homomorphism (`Behrend.map`, `Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean:133–136`):** For any radix
   $B \in \mathbb N$, `Behrend.map B : (Fin S → ℕ) →+ ℕ` is the additive monoid homomorphism
   $$\mathrm{Behrend.map}(B)(v) \;:=\; \sum_{m \in \mathrm{Fin}\,S} v(m)\,B^{m.\mathrm{val}},$$
   injective on $\{v : \forall m, v(m) < B\}$ (`Behrend.map_injOn`, `:162`). The map is defined for all digit vectors, including those with digits at least $B$. Injectivity and the absence of carries are separate hypotheses.
3. **Signed carry-free uniqueness (`Bl.general_b_fact_second_last.goal1`, `src/Lemmata/GeneralBFactSecondLast/Imports.lean:5–10`, wrapped as `coeff_zero` at `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickExists.lean:11`):**
   For any integer $B \in \mathbb Z$, dimension $S \in \mathbb N$, and signed coefficient tuple
   $c : \mathrm{Fin}\,S \to \mathbb Z$ satisfying $\lvert c(m) \rvert < B$ for all $m \in \mathrm{Fin}\,S$,
   $$\sum_{m \in \mathrm{Fin}\,S} c(m)\,B^{m.\mathrm{val}} = 0 \implies \forall m \in \mathrm{Fin}\,S,\ c(m) = 0.$$
   Its proof is given as Lemma 17.1 in [§17.4.1](#1741-carry-free-signed-base-b-digit-uniqueness-goal1--map_lt).

**Lemma A (box size and slicing). [Lean, read]** *For all $S,d$ the box has $d^S$ elements. If $d\ge1$, every $v$ in the box satisfies $\sum_m v(m)^2\le S(d-1)^2$. Hence the spheres $\mathrm{sphere}(S,d,k)$ for $0\le k\le S(d-1)^2$ are pairwise disjoint and their union is the box, and some $k$ in that range has*
$$\lvert\mathrm{sphere}(S,d,k)\rvert\;\ge\;\frac{d^S}{S(d-1)^2+1}.$$

*Proof.* A point of the box is a choice of one of $d$ values in each of $S$ coordinates, so there are $d^S$ points. For $S=0$ there is exactly one point, the empty vector, also when $d=0$. If $d\ge1$ and $v(m)<d$, then $v(m)\le d-1$, so $v(m)^2\le(d-1)^2$, and summing over the $S$ coordinates gives the bound. Each $v$ has exactly one value of $\sum_m v(m)^2$, which gives disjointness and the cover. The $S(d-1)^2+1$ slices have total size $d^S$, so the largest slice has at least the average size. $\square$

**Lemma B (the base-$B$ map is injective on digits below $B$). [Lean, read]** *If $v(m)<B$ and $w(m)<B$ for all $m\in\mathrm{Fin}\,S$, and $\mathrm{map}(B)(v)=\mathrm{map}(B)(w)$, then $v=w$. Moreover $\mathrm{map}(B)(v)<B^S$.* The injectivity is Mathlib's `map_injOn`. The range bound is the archive's `map_lt`.

*Proof.* Induct on $S$. For $S=0$ there is only the empty vector. For $S+1$, split off the units digit,
$$\mathrm{map}(B)(v)=v(0)+B\cdot\mathrm{map}(B)(v\circ\mathrm{succ}).$$
Reducing modulo $B$ gives $\mathrm{map}(B)(v)\equiv v(0)\pmod B$. As $0\le v(0)<B$, the remainder is $v(0)$ itself. The same holds for $w$, so $v(0)=w(0)$. Cancelling it leaves $B\cdot\mathrm{map}(B)(v\circ\mathrm{succ})=B\cdot\mathrm{map}(B)(w\circ\mathrm{succ})$. Here $B>0$ because $B>v(0)\ge0$. Dividing by $B$ and applying the induction hypothesis to the shifted vectors gives $v(m+1)=w(m+1)$ for all $m$. For the bound, the same split and the induction hypothesis give $\mathrm{map}(B)(v)\le(B-1)+B(B^S-1)=B^{S+1}-1$. $\square$

**Lemma C (three points of a sphere on one line). [Lean, read] for part (1)** *Let $x,y,z\in\mathbb R^S$ satisfy $\lVert x\rVert^2=\lVert y\rVert^2=\lVert z\rVert^2=k$.*

1. *If $x+z=2y$, then $x=y=z$.*
2. *More generally, if $x,y,z$ lie on one affine line, then two of them are equal.*

*Proof.* (1) The parallelogram identity $\lVert x+z\rVert^2+\lVert x-z\rVert^2=2\lVert x\rVert^2+2\lVert z\rVert^2$ gives
$$\lVert x-z\rVert^2=4k-\lVert 2y\rVert^2=4k-4k=0.$$
Hence $x=z$, and then $2y=2x$ gives $y=x$.

(2) Suppose $x\ne z$. Collinearity means $y=x+t(z-x)$ for some real $t$. Put $u=z-x\ne0$. Then
$$\lVert y\rVert^2-\lVert x\rVert^2=2t\langle x,u\rangle+t^2\lVert u\rVert^2=0,$$
Since $z=x+u$ also lies on the sphere, the same expansion at $t=1$ gives $2\langle x,u\rangle=-\lVert u\rVert^2$. Substituting, $t(t-1)\lVert u\rVert^2=0$. Since $\lVert u\rVert^2>0$, we get $t=0$ or $t=1$, that is $y=x$ or $y=z$. $\square$

Part (1) is the case $t=1/2$ of part (2). In Mathlib, part (1) is `threeAPFree_sphere`. The real form of part (2) is our textbook statement. Its integer form of part (2) with the line written as $j(v_2-v_1)=i(v_3-v_1)$ is `sphere_rel`. It is Theorem 17.2(1) in [§17.4.2](#1742-strict-sphere-convexity-and-hostthickexists-with-explicit-constant-c32-thickexistslean), where the same quadratic in the ratio appears as $i(i-j)\sum_m(v_3(m)-v_1(m))^2=0$.

**Proposition D (Mathlib's carry-free sphere image). [Lean, read]** *Let $d\ge1$ and $B=2d-1$. The map $\mathrm{map}(B)$ is injective on $\mathrm{sphere}(S,d,k)$. Its image is a subset of $[0,B^S)$ with no three distinct elements $a,b,c$ satisfying $a+c=2b$.*

*Proof.* Digits of sphere points are at most $d-1<B$, so Lemma B gives injectivity and the range bound. Let $x,y,z$ in the sphere have images $a,b,c$ with $a+c=2b$. The map is additive, so
$$\mathrm{map}(B)(x+z)=a+c=2b=\mathrm{map}(B)(2y).$$
Every digit of $x+z$ and of $2y$ is at most $2(d-1)=B-1<B$. Lemma B, applied to the two digit vectors $x+z$ and $2y$, gives $x+z=2y$ in $\mathbb N^S$. Lemma C(1) gives $x=y=z$. Hence $a=b=c$. $\square$

The digit hypothesis is used exactly once, in the cancellation of $\mathrm{map}(B)(x+z)=\mathrm{map}(B)(2y)$. In digit terms it says $2v(m)<B$, that is $v(m)<B/2$. With $B=2d-1$ and $v(m)\le d-1$ this holds.

**Deletion examples. [Expository]** Each premise can fail independently, and the conclusion then fails.

- *Remove $v(m)<B/2$ but keep $v(m)<B$.* In Example (c), radix $3$ is still injective on the sphere, with image $\{5,7,11,15,19,21\}$. It contains $7,11,15$ and also $11,15,19$. The failure is the carry in the position-one digit $4$ of $x+z$.
- *Remove $v(m)<B$.* For $d=3$ and radix $2$, the points $(2,0)$ and $(0,1)$ of the box both map to $2$. On a single sphere, $(1,3,0)$ and $(3,0,1)$ in $\{0,1,2,3\}^3$ both have squared norm $10$, and in radix $2$ both map to $1+3\cdot2=3+1\cdot4=7$. Injectivity fails, so the sphere count no longer bounds the image size.
- *Remove the sphere condition.* The box $\{0,1,2\}^1$ maps to $\{0,1,2\}$ in every radix $B\ge3$, which is a progression. Without a single radius, Lemma C has nothing to act on.
- *Keep radix $2d-1$ but ask for the archive's relation.* `NoRel T L` forbids $j(s_2-s_1)=i(s_3-s_1)$ for all nonzero $i\ne j$ with $\lvert i\rvert,\lvert j\rvert\le L$, not only $(i,j)=(2,1)$. In Example (c) with radix $5$, the images $27,35,51$ of $(2,0,1),(0,2,1),(1,0,2)$ satisfy $1\cdot(51-35)=(-2)\cdot(27-35)=16$. This is a relation with $L=2$. The coefficient vector $j(v_2-v_1)-i(v_3-v_1)$ can have entries up to $2L(d-1)$, which exceeds $2d-1$. The archive therefore uses radix $4Ld$. For this sphere radix $24$ gives the image $\{26,49,578,624,1153,1176\}$, with no such relation.

**Reading the formal statements. [Lean, read]** In Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, `box` is defined at line 97, `mem_box` at 100 and `card_box` at 103, the last proved by `simp` on the product finset. `sphere` is defined at line 110. `map` is defined at 133 as a `@[simps]` additive monoid homomorphism, so `map_apply` is generated. The injectivity proof is `map_mod` (151), `map_eq_iff` (154–160) and `map_injOn` (162–169). The first reduces modulo the radix after `map_succ` (140), the second cancels the units digit, and the third inducts on $n$ as in Lemma B. Strict convexity enters through `threeAPFree_frontier` (59–71) and `threeAPFree_sphere` (73–79), which use `StrictConvexSpace ℝ E`. The lattice version at 175–184 transports the result to `Fin n → ℕ` through the coordinate embedding into `EuclideanSpace ℝ (Fin n)` and `norm_of_mem_sphere` (120). `threeAPFree_image_sphere` (186–196) is Proposition D. Its digit check is the inequality $a_i+b_i<2d-1$ for box points. The slicing bound is `sum_sq_le_of_mem_box` (198–202). The pigeonhole step is `exists_large_sphere_aux` (237–243) via `exists_le_card_fiber_of_nsmul_le_card_of_maps_to`, and `exists_large_sphere` (245–260) weakens the denominator to $S d^2$. [Pinned file](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean#L96-L260)

**Consumer contract. [Lean, read]** In the A2 source tree, the only file that names a `Behrend.*` declaration is `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickExists.lean`. It is also the only importer of `Lemmata/GeneralBFactSecondLast/Imports.lean` (line 3).

- `map_lt` (15–34) and `cast_map` (74–78) unfold `Behrend.map_apply`. The first is the bound in Lemma B, and the second casts the sum to $\mathbb Z$.
- `sphere_mem_lemma` (80–83) unfolds `Behrend.sphere` and `Behrend.mem_box` into the two conditions $v(m)<d$ and $\sum_m v(m)^2=k$.
- `noRel_image` (85–144) and `card_image` (146–173) use the radix $4Ld$. They obtain relation-freeness and injectivity from `coeff_zero`, which is the signed `goal1`, rather than from `map_injOn` or `threeAPFree_image_sphere`. The signed form handles the coefficients $j(v_2-v_1)-i(v_3-v_1)$, which may be negative.
- `hostThickExists` calls `Behrend.exists_large_sphere S d` at line 302, takes the image under `Behrend.map (4 * L * d)` at 303, and uses `map_lt` for the range condition $4Ls<n$ at 305–319.

Mathlib's `map_injOn`, `threeAPFree_sphere` and `threeAPFree_image_sphere` are therefore not called by the archive. This subsection proves them because they are the model the archive generalizes, and the deletion examples show why the generalization needs the larger radix.

**Remarks.** Behrend's note defines, for $d\ge2$, $n\ge2$ and $k\le n(d-1)^2$, the integers $a_1+a_2(2d-1)+\cdots+a_n(2d-1)^{n-1}$ with $0\le a_i<d$ and $a_1^2+\cdots+a_n^2=k$. He proves that this set is progression-free from equality in the triangle inequality $\mathrm{norm}(A+A')\le\mathrm{norm}\,A+\mathrm{norm}\,A'$. [Expository] In our reading, the argument treats $A+A'$ digitwise, which is valid because radix $2d-1$ prevents carries. On the next page he counts $d^n$ digit systems against $n(d-1)^2+1$ values of $k$ and obtains a set of more than $d^{n-2}/n$ terms below $(2d-1)^n$. Mathlib's radix, digit range and pigeonhole step match these. Mathlib replaces the triangle-inequality step with strict convexity of the closed ball. [Paper] [Behrend 1946, pp. 331–332](https://doi.org/10.1073/pnas.32.12.331) · [Source record](../sources/SOURCES.md#chapter-17-behrend-box-sphere-and-base-b-map)

The examples, deletion cases and finite checks in this subsection are exact integer computations. They do not prove the general lemmas. The general proofs above are textbook arguments matched to the cited Lean bodies. The local reading of the pinned Mathlib file and the A2 consumer lines is author-level and has not been independently reviewed. A local Lean kernel replay was not run. Both remain [Open]. Nothing here bears on the Riemann Hypothesis beyond its role as a source for `hostThickExists`.

### 17.3.2 `NoRel`, `HostThickOrbit`, `HostThickExists`, and `Frame` (`HostThickExists.lean`, `ZsmulGeneratorEqZeroOfProjection.lean`)

**Definition 17.2 (`NoRel`, `InTranslate`, `HostThickOrbit`, `HostThickExists`, `src/Formalism/FrobeniusOrbits/HostThickExists.lean:13,18,22,30`, and `Frame`, `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ZsmulGeneratorEqZeroOfProjection.lean:15,68,70,72,89,112,118,120,122`).** [Lean, read]

1. **Bounded-ratio affine relation freeness (`NoRel`, `src/Formalism/FrobeniusOrbits/HostThickExists.lean:13–16`):** For a finite set
   $T \subset \mathbb N$ and window parameter $L \in \mathbb N$, `NoRel T L : Prop` asserts that for
   every three pairwise distinct elements $s_1, s_2, s_3 \in T$ ($s_1 \neq s_2$, $s_1 \neq s_3$,
   $s_2 \neq s_3$) and every pair of integers $i, j \in \mathbb Z$ satisfying
   $0 < \lvert i \rvert \le L$, $0 < \lvert j \rvert \le L$, and $i \neq j$,
   $$j \cdot \bigl((s_2 : \mathbb Z) - s_1\bigr) \;\neq\; i \cdot \bigl((s_3 : \mathbb Z) - s_1\bigr).$$
2. **Orbit-window intersection predicate (`InTranslate` and `HostThickOrbit`, `:18–28`):** For
   $T \subset \mathbb N$ and $u_0, x \in \mathbb Z/n\mathbb Z$, write `InTranslate T u₀ x` if
   $x = (s : \mathbb Z/n\mathbb Z) + u_0$ for some $s \in T$. Then `HostThickOrbit : Prop` asserts
   that whenever $n > 0$, $L \ge 2$, $\forall s \in T,\ 4 L s < n$, and `NoRel T L`, for all
   $u_0, t, h \in \mathbb Z/n\mathbb Z$:
   - *(long orbits)* if $4 L < \operatorname{addOrderOf}(h)$, then for every $i_0 \in \mathbb Z$,
     $\bigl\lvert \{i \in [i_0, i_0 + L) \cap \mathbb Z : \mathrm{InTranslate}(T, u_0, t + i \cdot h)\} \bigr\rvert \le 2$;
   - *(short orbits)* if $\operatorname{addOrderOf}(h) \le 4 L$, then
     $\bigl\lvert \{x \in \mathbb Z/n\mathbb Z : (\exists i \in \mathbb Z,\ x = t + i \cdot h) \wedge \mathrm{InTranslate}(T, u_0, x)\} \bigr\rvert \le 1$.
3. **Subexponential `NoRel` existence (`HostThickExists`, `:30–32`):** Asserts the existence of an
   absolute constant $C > 0$ such that for all $n, L \in \mathbb N$ with $L \ge 2$, there exists
   $T \subset \mathbb N$ satisfying $\forall s \in T,\ 4 L s < n$, `NoRel T L`, and
   $$\frac{n \cdot \exp\bigl(-C \sqrt{\log n \cdot \log L}\bigr)}{L} \;\le\; \lvert T \rvert.$$
4. **Abelian host frame (`Formalism.HC.Frame`, `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ZsmulGeneratorEqZeroOfProjection.lean:15–23, 61–124`):**
   A `Frame` packages `(e, ord, grp, h0, gen0)` where `A := Fin ord` is a finite additive abelian
   group projecting surjectively via `h0 : A →+ Additive (HGrp e)` onto the $2$-adic cyclotomic
   quotient $(\mathbb Z/2^{e+2}\mathbb Z)^\times / \{\pm 1\} \cong \mathbb Z/2^e\mathbb Z$, and
   `a0 := gen0 ∈ A` satisfies `∀ k : ℤ, h0 (k • a0) = 0 → k • a0 = 0` (so `h0` is injective on the
   cyclic subgroup `A0 = ⟨a0⟩` of order `n0 := addOrderOf a0 ∣ 2^e` and index `o := ord / n0`, with
   digit map `dig s := s • a0` injective on `[0, n0)`, `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/FrameFacts.lean:223–294`!). Its sign-extended
   group `GG := G0 × Multiplicative A` carries the CM subgroup `Psi := ker chD`, the place-folding
   map `placeOf g := if g.1.2 = 1 then g else cc * g` (`:118`), and the two sheet embeddings
   `tau1 t := ((1, 1), iota t)` and `tau2 t := ((-1, 1), iota t)` (`:120–122`).

### 17.3.3 `Ranks`, `Host`, `thickPlaces`, and `HostGood` (`src/Formalism/LocalRingCardinality/Params.lean`, `DataHost.lean`, `ThinScalesIffHostBound.lean`)

**Definition 17.3 (`Ranks`, `Host`, `topPlaces`, `thickPlaces`, `IsThin`, `secondSet_card_lower_bound`, and `HostGood`, `src/Formalism/LocalRingCardinality/Params.lean:6`, `src/Formalism/LocalRingCardinality/DataHost.lean:24,39,100–109,129–136,165`, and `src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ThinScalesIffHostBound.lean:61,101,120`).** [Lean, read]

1. **Chain rank extension (`Ranks extends Frame`, `src/Formalism/LocalRingCardinality/Params.lean:6–46`):** Extends `Frame` by the even
   word parameter $k$, even chain length $m$, and odd rank step $t > 3m$, setting $n := \mathrm{ord}$,
   $f := 2n$, base unitary rank $r := k + m - 1$ (odd), and step-$j$ rank $\mathrm{rankY}(j) = r + j t$.
2. **Concrete host record (`Host R extends HostAx R.toFrame`, `src/Formalism/LocalRingCardinality/DataHost.lean:39–109`):** Packages a
   CM number field $E = H.E$ with $\sqrt{-q}, \sqrt{-d} \in E$ (`sqq_sq`, `sqrtMinusD`), Galois
   isomorphism `gal : (E ≃ₐ[ℚ] E) ≃* R.GG`, conductor bound `QS ≤ R.n^2`, index bound `o^64 ≤ 2^R.e`,
   small-prime splitting bound `splitBound`, relative different factorization `𝔟 * conj(𝔟)`, auxiliary
   level primes `g 0, g 1, pde, pde' ∈ levelPrimes`, split ideal `ccK`, and the **two subset frames**
   (`:100–109`):
   - `TT : Finset R.A`, defining `topPlaces := TT.image R.tau1` (`:129`); and
   - `T2 : Finset ℕ`, shift `u0 : R.A`, window length `Lw : ℕ` (`2 ≤ Lw`), range bound
     `second_set_range : ∀ s ∈ T2, 4 * Lw * s < R.n0` (`:106`), affine-relation freeness
     `second_set_no_relation : NoRel T2 Lw` (`:107`), constant `CT2 : ℝ`, and
     `thickPlaces := T2.image (fun s => R.tau2 (R.dig s + u0))` (`:133–134`), with
     `secondSet_card_lower_bound` (`:165–166`):
     $$\frac{R.n_0 \cdot \exp\bigl(-H.\mathrm{CT2}\,\sqrt{\log R.n_0 \cdot \log H.L_w}\bigr)}{H.L_w} \;\le\; \lvert H.T_2 \rvert.$$
3. **Scale-admissible hosts (`HostGood`, `src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ThinScalesIffHostBound.lean:101–109`):** At scale $s : \mathrm{Scale}$,
   `HostGood s C8 C5 c6 Cb H q0` includes `HostVal`, `HostArith`, the second-set
   lower bound and density bound $4L_w|T_2|\le n_0$, `QDq`, `BoxW`, `ThinOK`, `BadOK`,
   and $|\mathrm{dlogH}\,H|\le x^\varepsilon$. Its remaining clauses prescribe disjointness,
   norm witnesses, congruences and the five level primes. The bound $x^{-\varepsilon}n\le |T_2|$
   and the window equality $L_w=\mathrm{Lwv}(s)$ enter the assembly through `hof_thick`
   and the `HostVal` data.

---

## 17.4 Lemmas and proofs

We now give complete, line-by-line human proofs of every `R3`-read theorem in this engine: signed
base-$B$ uniqueness (Lemma 17.1), strict sphere convexity and `hostThickExists` with $C = 32$
(Theorem 17.2), the Frobenius orbit intersection cap $\le 2$ (Proposition 17.3), and the AM–GM scale
bridge `thickFrame2` ($C_T = 64$), `hostOfField`, and `log_conductor_mul_height_le_of_pageN`
(Theorem 17.4).

### 17.4.1 Carry-free signed base-$B$ digit uniqueness (`goal1` & `map_lt`)

**Lemma 17.1 (Signed base-$B$ uniqueness and box range bound).** [Lean, read]

1. *(`Bl.general_b_fact_second_last.goal1`, `src/Lemmata/GeneralBFactSecondLast/Imports.lean:5–32`, and `coeff_zero`, `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickExists.lean:11`)*
   *Let $B \in \mathbb Z$, $S \in \mathbb N$, and $c : \mathrm{Fin}\,S \to \mathbb Z$. If
   $\lvert c(m) \rvert < B$ for all $m \in \mathrm{Fin}\,S$ and $\sum_{m \in \mathrm{Fin}\,S} c(m) B^{m.\mathrm{val}} = 0$,
   then $c(m) = 0$ for every $m \in \mathrm{Fin}\,S$.*
2. *(`map_lt`, `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickExists.lean:15–34`)* *For $B \in \mathbb N$ and $v : \mathrm{Fin}\,S \to \mathbb N$,
   if $v(m) < B$ for all $m$, then $\mathrm{Behrend.map}(B)(v) < B^S$.*

*Proof.*
(1) Induct on $S \in \mathbb N$ (`src/Lemmata/GeneralBFactSecondLast/Imports.lean:12–32`). For $S = 0$, `Fin 0` is empty (`m.elim0`). For
$S = n + 1$, evaluating $\lvert c(0) \rvert < B$ gives $0 \le \lvert c(0) \rvert < B$, hence $B > 0$
(`hB`, `:16`). Splitting off the $m = 0$ term (`Fin.sum_univ_succ`, `:17–23`) writes the sum as
$$c(0) + B \sum_{i \in \mathrm{Fin}\,n} c(i + 1)\,B^{i.\mathrm{val}} \;=\; 0.$$
Therefore $B$ divides $c(0)$ in $\mathbb Z$ (`hd`, `:24`). Since $\lvert c(0) \rvert < B$, the only
multiple of $B$ in $(-B, B)$ is $0$ (`Int.eq_zero_of_abs_lt_dvd`, `:25`), so $c(0) = 0$! Cancelling
$B \neq 0$ from $B \sum_{i \in \mathrm{Fin}\,n} c(i + 1) B^{i.\mathrm{val}} = 0$ (`hT`, `:27–30`) and
applying the induction hypothesis to $i \mapsto c(i + 1)$ gives $c(i + 1) = 0$ for all $i \in \mathrm{Fin}\,n$.

(2) Induct on $S$ (`src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickExists.lean:17–34`): for $S = 0$, $0 < B^0 = 1$; for $S + 1$,
$\mathrm{map}_B(v) = v(0) + B\,\mathrm{map}_B(v \circ \mathrm{succ}) \le (B - 1) + B(B^S - 1) = B^{S+1} - 1 < B^{S+1}$. $\square$

### 17.4.2 Strict sphere convexity and `hostThickExists` with explicit constant $C = 32$ (`ThickExists.lean`)

**Theorem 17.2 (Sphere relation-freeness and subexponential `NoRel` existence with $C = 32$).** [Lean, read]

1. *(Strict convexity against arbitrary $(i, j)$-relations: `sphere_rel`, `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickExists.lean:36–72`)*
   *Let $v_1, v_2, v_3 : \mathrm{Fin}\,S \to \mathbb Z$ lie on the same sphere $\sum_m v_r(m)^2 = k$
   ($k \in \mathbb Z$), and suppose $i, j \in \mathbb Z$ satisfy $j \neq 0$, $i \neq j$, and
   $j\,(v_2(m) - v_1(m)) = i\,(v_3(m) - v_1(m))$ for all $m \in \mathrm{Fin}\,S$. Then $v_2 = v_1$.*
2. *(Carry-free sphere encoding: `noRel_image` and `card_image`, `:85–173`)*
   *For all $L, S, d, k \in \mathbb N$ with $L \ge 1$ and base $B := 4 L d$, the image
   $T := (\mathrm{Behrend.sphere}(S, d, k)).\mathrm{image}(\mathrm{Behrend.map}(4 L d))$ satisfies
   `NoRel T L` and $\lvert T \rvert = \lvert \mathrm{Behrend.sphere}(S, d, k) \rvert$.*
3. *(Explicit Behrend bound with $C = 32$: `hostThickExists`, `:181–334`)*
   *`HostThickExists` holds with $C = 32$: for all $n, L \in \mathbb N$ with $L \ge 2$, there exists
   $T \subset \mathbb N$ with $\forall s \in T,\ 4 L s < n$, `NoRel T L`, and*
   $$\frac{n \cdot \exp\bigl(-32\sqrt{\log n \cdot \log L}\bigr)}{L} \;\le\; \lvert T \rvert.$$

*Proof.*
(1) Subtracting $\sum_m v_1(m)^2 = k$ from $\sum_m v_2(m)^2 = k$ and $\sum_m v_3(m)^2 = k$ via the
algebraic identity $v_r^2 - v_1^2 = 2 v_1(v_r - v_1) + (v_r - v_1)^2$ gives (`hA`, `hB`, `:39–46`):
$$\sum_{m \in \mathrm{Fin}\,S} \Bigl(2 v_1(m)\bigl(v_2(m) - v_1(m)\bigr) + \bigl(v_2(m) - v_1(m)\bigr)^2\Bigr) = 0,$$
$$\sum_{m \in \mathrm{Fin}\,S} \Bigl(2 v_1(m)\bigl(v_3(m) - v_1(m)\bigr) + \bigl(v_3(m) - v_1(m)\bigr)^2\Bigr) = 0.$$
Now take $j^2$ times the first sum minus $i j$ times the second sum (`hW`, `:47–53`): using
$j(v_2(m) - v_1(m)) = i(v_3(m) - v_1(m))$, the linear $2 v_1(m)$ terms $2 i j^2 v_1(v_3 - v_1) - 2 i j^2 v_1(v_3 - v_1)$
cancel **identically**, leaving the pure quadratic identity
$$i(i - j) \sum_{m \in \mathrm{Fin}\,S} \bigl(v_3(m) - v_1(m)\bigr)^2 \;=\; 0!$$
If $i = 0$ (`:54–59`), then $j(v_2(m) - v_1(m)) = 0$ with $j \neq 0$ gives $v_2 = v_1$ directly. If
$i \neq 0$ (`:60–72`), then $i \neq j \implies i(i - j) \neq 0$, so $\sum_m (v_3(m) - v_1(m))^2 = 0$;
since squares in $\mathbb Z$ are nonnegative, $v_3(m) = v_1(m)$ for every $m$, whence
$j(v_2(m) - v_1(m)) = i \cdot 0 = 0$ and $j \neq 0 \implies v_2 = v_1$!

(2) Suppose $s_1, s_2, s_3 \in T$ are pairwise distinct images of $v_1, v_2, v_3 \in \mathrm{Behrend.sphere}(S, d, k)$
under $\mathrm{Behrend.map}(B)$ ($B = 4 L d$), and suppose $j(s_2 - s_1) = i(s_3 - s_1)$ with
$0 < \lvert i \rvert, \lvert j \rvert \le L$ and $i \neq j$ (`:88–101`). Since $0 \le v_r(m) < d$
(so $d \ge 1$ because $T$ has $\ge 3$ elements!), $\lvert v_r(m) - v_1(m) \rvert \le d - 1$, and
therefore for every $m \in \mathrm{Fin}\,S$ (`hbound`, `:102–124`):
$$\bigl\lvert j(v_2(m) - v_1(m)) - i(v_3(m) - v_1(m)) \bigr\rvert
\;\le\; L(d - 1) + L(d - 1) \;=\; 2 L(d - 1) \;<\; 4 L d = B!$$
Rearranging $j(s_2 - s_1) - i(s_3 - s_1) = 0$ gives $\sum_m \bigl(j(v_2(m) - v_1(m)) - i(v_3(m) - v_1(m))\bigr) B^m = 0$
(`hsum`, `:125–132`). Lemma 17.1(1) forces $j(v_2(m) - v_1(m)) = i(v_3(m) - v_1(m))$ for every $m$,
and part (1) gives $v_2 = v_1 \implies s_2 = s_1$, contradicting $s_1 \neq s_2$ (`:133–144`)! Similarly,
if $\mathrm{map}_B(v) = \mathrm{map}_B(w)$ for $v, w \in \mathrm{sphere}(S, d, k)$, then
$\lvert v(m) - w(m) \rvert < d \le 4 L d = B$, so Lemma 17.1(1) gives $v = w$, proving $\lvert T \rvert = \lvert \mathrm{sphere}(S, d, k) \rvert$
(`card_image`, `:146–173`).

(3) Fix $n, L \in \mathbb N$ with $L \ge 2$, and set $x := \log n$, $y := \log L > \frac{1}{2}$
(since $\log 2 > 0.693 > \frac{1}{2}$, `:192–196`), and $s := \sqrt{x y}$ (`:187–190`).
- **Small-$n$ regime (`:198–215`):** If $n e^{-32 s} / L \le 1$, take $T = \emptyset$ (when $n = 0$)
  or $T = \{0\}$ (when $n \ge 1$, where $4 L \cdot 0 = 0 < n$, `NoRel {0} L` holds vacuously since
  $\{0\}$ has no three distinct elements, and $\lvert \{0\} \rvert = 1 \ge n e^{-32 s}/L$!).
- **Main asymptotic regime (`:216–334`):** Assume $n e^{-32 s} / L > 1$, so $n \ge 1$, $e^x = n$,
  $e^y = L$, and **$x - 32 s - y > 0$** (`hpos`, `:223`). Multiplying by $y > 0$ and using $s^2 = xy$
  gives $s^2 - 32 y s - y^2 > 0$, forcing **$s > 32 y > 16$** (`hs32`, `hs16`, `:229–233`)! Now choose
  the dimension $S$, real log-side $a$, and integer box side $d$ (`:234, 244, 263`):
  $$S \;:=\; \lfloor s / y \rfloor \;\ge\; 32, \qquad
  a \;:=\; \frac{x - y - 3}{S}, \qquad
  d \;:=\; \Bigl\lfloor \frac{e^a}{4 L} \Bigr\rfloor.$$
  Verify the inequalities step by step:
  1. Since $\frac{s}{2 y} \le S \le \frac{s}{y}$, we have $x = \frac{s^2}{y} \le 2 s S$, so **$a \le 2 s$**
     (`ha2s`, `:251`), while $x - y - 3 > 32 s - 3 \ge (7 + y) S$ (using $s > 32 y$ and $y > \frac{1}{2}$,
     `:254–259`) gives **$a \ge 7 + y$** (`ha7`, `:254`).
  2. Consequently $e^a \ge e^{7 + y} = e^7 L \ge 8 L$ (`h8L`, `:272`, since $e^7 > 1{,}096 \ge 8$), so
     $\frac{e^a}{4 L} \ge 2$ and flooring loses at most a factor of $2$:
     $$1 \;\le\; \frac{e^a}{8 L} \;\le\; d \;\le\; \frac{e^a}{4 L} \;\le\; e^a$$
     (`hd1'`, `hQd`, `hdQ`, `:266–279`), whence $e^{a S} \le d^S (8 L)^S$ (`hdS`, `:280`) while
     $n = e^x = e^{a S} \cdot L \cdot e^3$ (`hn_eq`, `:285`).
  3. **Range bound $4 L m < n$ (`:305–319`):** By Mathlib's pigeonhole lemma `Behrend.exists_large_sphere S d`
     (`Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean:245–259`, partitioning $\mathrm{box}(S, d)$ of size $d^S$ into the $\le S(d-1)^2 + 1 \le S d^2$
     spheres $\mathrm{sphere}(S, d, k)$ for $0 \le k \le S(d-1)^2$!), there exists a radius $k$ with
     $$\bigl\lvert \mathrm{Behrend.sphere}(S, d, k) \bigr\rvert \;\ge\; \frac{d^S}{S d^2}.$$
     Set $T := (\mathrm{sphere}(S, d, k)).\mathrm{image}(\mathrm{map}_{4Ld})$. Every $m = \mathrm{map}_{4Ld}(v) \in T$
     satisfies $m < (4 L d)^S \le e^{a S}$ by Lemma 17.1(2), so
     $$4 L m \;<\; 4 L\,(4 L d)^S \;\le\; 4 L e^{a S} \;\le\; e^3 L e^{a S} \;=\; n$$
     (since $e^3 > 20 > 4$, `:316–319`)!
  4. **Cardinality bound with $C = 32$ (`:260–261, 289–301, 320–334`):** Using $8 L \le e^{7 + y}$,
     $S \le e^S$, $e^{2a} = (e^a)^2$, $S y \le s$, $S \le 2 s$ (since $y > \frac{1}{2} \implies S \le \frac{s}{y} < 2s$),
     and $a \le 2s$, check the total exponent (`hexpb`, `:260`):
     $$3 + S(7 + y) + S + 2 a \;=\; 3 + 8 S + S y + 2 a \;<\; 3 + 16 s + s + 4 s \;<\; 32 s$$
     (since $s > 16 \implies 3 < s$!). Exponentiating gives $e^3 (8L)^S S e^{2a} \le e^{32 s}$ (`hprod`, `:289`), so
     $$n e^{-32 s}\,(S d^2) \;\le\; \bigl(d^S (8L)^S L e^3\bigr)\,e^{-32 s}\,(S e^{2a})
     \;=\; d^S L \cdot e^{-32 s}\bigl(e^3 (8L)^S S e^{2a}\bigr) \;\le\; d^S L.$$
     Dividing by $L \cdot S d^2 > 0$ yields $\frac{n e^{-32 s}}{L} \le \frac{d^S}{S d^2} \le \lvert \mathrm{sphere}(S, d, k) \rvert = \lvert T \rvert$! $\square$

### 17.4.3 From `NoRel` to the $\le 2$ Frobenius-orbit window bound (`ThickOrbit.lean`, `FrameFacts.lean`, `AtMostTwoThickInWindowLongOrbit.lean`)

**Proposition 17.3 (Orbit intersection cap $\le 2$ per length-$L_w$ window and thick density $\le \frac{1}{4 L_w}$).** [Lean, read]

1. *(`HostThickOrbit` on $\mathbb Z/n\mathbb Z$: `ThickOrbit.key`, `part_one`, `part_two`, `hostThickOrbit`, `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickOrbit.lean:21,71,96,132`; lifted to `Frame.A` in `Frame.hostThickOrbit`, `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/FrameFacts.lean:821`)*
   *Whenever $T \subset \mathbb N$ satisfies $\forall s \in T,\ 4 L s < n_0$ and `NoRel T L` ($L \ge 2$),
   every translate $\mathrm{dig}(T) + u_0 \subseteq \varphi.A$ meets any progression window
   $\{t + i \cdot h : i_0 \le i < i_0 + L\}$ of step order $\operatorname{addOrderOf}(h) > 4 L$ in
   **at most $2$ indices**, and meets the entire coset $\{t + i \cdot h : i \in \mathbb Z\}$ of any
   short step $\operatorname{addOrderOf}(h) \le 4 L$ in **at most $1$ element**.*
2. *(Downstream thick-place guarantees: `no_three_consecutive_thick_places`, `src/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/NoThreeConsecutiveThickPlaces.lean:222`; `LongWindow.main`, `src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AtMostTwoThickInWindowLongOrbit.lean:27`; and `thick_density_le`, `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickSetDensityLeInvFourLw.lean:7`)*
   *For any `H : Host R`, no Frobenius element $\varphi \notin R.\Psi$ ($\varphi \neq \mathrm{cc}$)
   produces three consecutive thick places ($i, i+1, i+2$), every long Frobenius word window
   ($4 H.L_w < \operatorname{ord}(\varphi_2)$) of length $H.L_w$ contains at most $2$ thick letters,
   and whenever $8 H.L_w < R.n$, the thick place density satisfies $\mathrm{de}_2 = \frac{\lvert T_2 \rvert}{R.n} \le \frac{1}{4 H.L_w}$.*

*Proof.*
(1) First consider a long step $h \in \mathbb Z/n\mathbb Z$ with $\operatorname{addOrderOf}(h) > 4 L$
(`ThickOrbit.key` and `part_one`, `:21–94`). Suppose toward a contradiction that the filtered window
$S \subseteq [i_0, i_0 + L)$ had $\lvert S \rvert \ge 3$; setting $a := \min S$, $c := \max S$, and
picking $b \in (S \setminus \{c\}) \setminus \{a\}$ gives three integers $i_0 \le a < b < c < i_0 + L$
with $t + a h = s_a + u_0$, $t + b h = s_b + u_0$, $t + c h = s_c + u_0$ in $\mathbb Z/n\mathbb Z$
for $s_a, s_b, s_c \in T$.
- *Distinctness of $s_a, s_b, s_c$ (`:32–46`):* If $s_a = s_b$, subtracting gives $(b - a) h = 0$ in
  $\mathbb Z/n\mathbb Z$, so $\operatorname{addOrderOf}(h) \mid (b - a)$; since $0 < b - a < L \le 4 L < \operatorname{addOrderOf}(h)$,
  this is impossible! Symmetrically $s_a \neq s_c$ and $s_b \neq s_c$.
- *Eliminating $h$ and lifting from $\mathbb Z/n\mathbb Z$ to $\mathbb Z$ (`:47–63`):* Define the integer
  $$X \;:=\; (c - a)(s_b - s_a) - (b - a)(s_c - s_a) \;\in\; \mathbb Z.$$
  In $\mathbb Z/n\mathbb Z$, $(b - a)((t + c h) - (t + a h)) - (c - a)((t + b h) - (t + a h)) = ((b - a)(c - a) - (c - a)(b - a)) h = 0$,
  so $(X : \mathbb Z/n\mathbb Z) = 0$, i.e., **$n \mid X$** (`hdvd`, `:51`)! Because $0 < b - a < c - a < L$
  and $0 \le 4 L s_r < n$, each of $(c - a) s_b$, $(c - a) s_a$, $(b - a) s_c$, $(b - a) s_a$ lies in
  $[0, n/4)$ (`bound_aux`, `:9–14`), whence $\lvert X \rvert < \frac{n}{2} < n$ (`habs`, `:60`)! Thus
  `Int.eq_zero_of_abs_lt_dvd` forces **$X = 0$ in $\mathbb Z$** (`:63`), violating `NoRel T L` at
  $i = b - a \neq j = c - a$ with $0 < i < j < L$ (`:64–69`)!

Next consider a short step $m := \operatorname{addOrderOf}(h) \le 4 L$ (`part_two`, `:96–129`). Given
any two intersection points $x = t + i h = s_1 + u_0$ and $y = t + i' h = s_2 + u_0$ ($s_1, s_2 \in T$),
multiplying $(s_1 - s_2 : \mathbb Z/n\mathbb Z) = (i - i') h$ by $m$ kills $m h = 0$ and gives
$n \mid m(s_1 - s_2)$ in $\mathbb Z$. Since $0 < m \le 4 L$ and $4 L s_r < n$, both $m s_1$ and $m s_2$
lie in $[0, n)$ (`int_mul_lt_of_le_four_mul`, `:15–19`), so $\lvert m(s_1 - s_2) \rvert < n \implies m(s_1 - s_2) = 0 \implies s_1 = s_2 \implies x = y$!
In `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/FrameFacts.lean:714–821`, any equality $(q - p) \cdot h = (s_q - s_p) \cdot a_0$ in `φ.A` ensures
$(q - p) \cdot h \in A_0 = \langle a_0 \rangle \cong \mathbb Z/n_0\mathbb Z$, reducing `Frame.hostThickOrbit`
to the exact same divisibility argument modulo $n_0$.

(2) `LongWindow.main` (`src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AtMostTwoThickInWindowLongOrbit.lean:27–54`) applies `Frame.hostThickOrbit`
directly to `letter τ φ (i + k)` (whose `A`-coordinate is $\iota^{-1}(\tau_2) + (i + k)\cdot\iota^{-1}(\varphi_2)$
by `letter_snd`, `:20–24`; the place-coordinate identity `placeOf_snd` is used separately, inside
`thick_inTranslate`, `:10–18`, at `:16`), while `no_three` (`src/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/NoThreeConsecutiveThickPlaces.lean:28–115`) handles
consecutive steps $i, i+1, i+2$ for *arbitrary* $\varphi \notin \Psi, \varphi \neq \mathrm{cc}$
(even without assuming $4 L_w < \operatorname{ord}(\varphi_2)$!) because $x := \iota^{-1}(\varphi_2) \neq 0$
forces $(s_3 - s_2) a_0 = x = (s_2 - s_1) a_0 \implies n_0 \mid (s_1 + s_3 - 2 s_2)$ with
$\lvert s_1 + s_3 - 2 s_2 \rvert < \frac{n_0}{2L} < n_0 \implies s_1 + s_3 = 2 s_2$, contradicting
`NoRel` at $(i, j) = (1, 2)$! Finally, in `thick_density_le` (`src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickSetDensityLeInvFourLw.lean:7–55`),
$4 L_w s < n_0 \le n$ embeds $T_2 \subseteq \{0, 1, \dots, N - 1\}$ where $N := \lfloor (n - 1)/(4 L_w) \rfloor + 1 \ge 3$;
since $\{0, 1, 2\} \not\subseteq T_2$ (as $2(1 - 0) = 1(2 - 0)$ violates `NoRel` at $i = 1, j = 2$,
`:29–38`), $\lvert T_2 \rvert \le N - 1 = \lfloor (n - 1)/(4 L_w) \rfloor$, so $4 L_w \lvert T_2 \rvert < n$! $\square$

<a id="host-scale-balancing"></a>

### 17.4.4 Scale balancing (`thickFrame2` with $C_T = 64$), `hostOfField`, and `log_conductor_mul_height_le_of_pageN`

**Theorem 17.4 (AM–GM scale bridge `thickFrame2`, full `Host` assembly, and subexponential conductor-height bound).** [Lean, read]

1. *(AM–GM scale bridge with $C_T = 64$: `thickFrame2`, `src/Development/AutomorphicArithmetic/ThickFrames/ThickFrame2Large.lean:29–198`)*
   *With $C_T = 2 \cdot 32 = 64$, for every $0 < \varepsilon < \frac{1}{52}$ and $C_o, C_L > 0$,
   there exists $x_0$ such that for all $x \ge x_0$, every `φ : Frame`, and every $L_w \ge 2$ with
   $L_w \le C_L \log x$, $\varphi.o \le C_o$, and $\frac{1}{2} x^{2 + 8\varepsilon} \le \varphi.\mathrm{ord} \le C_o x^{2 + 8\varepsilon}$,
   there exists $T_2 \subset \mathbb N$ (`0 ∉ T2`) satisfying $\forall s \in T_2,\ 4 L_w s < \varphi.n_0$,
   `NoRel T2 Lw`,*
   $$\frac{\varphi.n_0 \cdot \exp\bigl(-64\sqrt{\log \varphi.n_0 \cdot \log L_w}\bigr)}{L_w} \;\le\; \lvert T_2 \rvert,
   \qquad
   x^{-\varepsilon}\,\varphi.\mathrm{ord} \;\le\; \lvert T_2 \rvert,
   \qquad\text{and}\qquad
   4 L_w \lvert T_2 \rvert \;\le\; \varphi.n_0.$$
2. *(Assembling `Host R` and `supplyOfAdm`: `hostOfFieldOf`, `src/Development/AutomorphicArithmetic/ShortNorms/hostOfFieldOf.lean:71,159`, and `hostOfField` / `supplyOfAdm`, `src/Development/AutomorphicArithmetic/CharacterBoxes/HostOfField.lean:8,17`)*
   *Combining `thickFrame2` at $L_w = \mathrm{Lwv}(s) = \lceil 405\log x \rceil + \lceil 30/\varepsilon \rceil$
   with `topsChoiceH` (`src/Development/AutomorphicArithmetic/ThickFrames/topsChoiceH.lean:30`), `exists_host` (`src/Development/AutomorphicArithmetic/CoprimeRanks/SecondSetNoRelation.lean:100`),
   level primes $g_0,g_1$ represented by the norm form `NormOne` (supplied through `ShortNorm`) and
   small primes $\equiv 1$ modulo the level from `smallOne`, constructs a complete `Host R`
   satisfying `HostGood` and `Shares`, feeding `supplyOfAdm` (`src/Development/AutomorphicArithmetic/CharacterBoxes/HostOfField.lean:17`) and `supplyChi` (`src/Development/AutomorphicArithmetic/CharacterBoxes/SupplyChi.lean:8`).*
3. *(Conductor-times-height bound: `log_conductor_mul_height_le_of_pageN`, `src/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/LogConductorMulHeightLeOfPageN.lean:6–56`)*
   *For all $0 < \varepsilon < \frac{1}{52}$, $C_t \in \mathbb R$, and $m \in \mathbb N$, there exists
   $x_0$ such that for all $x \ge x_0$ and $N, t, e, q, d \in \mathbb N$ with $1 \le N \le 2^{e+2} m q d$,
   `PageN eps x e` ($2^e \le 2 x^{2+8\varepsilon}$), $1 \le t \le x^{C_t}$, and $\log(qd) \le x^{\varepsilon/4}$,
   we have*
   $$\log(N \cdot t) \;\le\; 2\,x^{\varepsilon/4}.$$

*Proof.*
(1) Let $C = 32$ be the constant of Theorem 17.2(3), and set $K := 1 + \frac{3 C^2}{2\varepsilon} > 0$,
$t := \frac{\varepsilon}{2 K} > 0$, and $\delta := \frac{\varepsilon}{3 C} > 0$ (`src/Development/AutomorphicArithmetic/ThickFrames/ThickFrame2Large.lean:40–43, 102`).
By `thickFrame2_large` (`:18–27`, using $\log(t y / 2) \le t y / 2 - 1$), choose $x_0 = e^{y_0}$ so
that for $y = \log x \ge y_0$, both $\log(4 C_o) + \frac{\varepsilon}{6}\log C_o + K(\log C_L + \log y) \le K t y = \frac{\varepsilon}{2}\log x$
and $\log n_0 \ge \frac{\log 2}{C^2}$ hold (`:44–100`). Writing $u := \sqrt{\log n_0 \cdot \log L_w}$,
weighted AM–GM $p q \le \bigl(\frac{p + q}{2}\bigr)^2$ at $p = \delta \log n_0$ and $q = \frac{\log L_w}{\delta}$
gives (`hu_up`, `hCu`, `:104–126`):
$$C u \;\le\; \frac{C}{2}\Bigl(\delta\log n_0 + \frac{\log L_w}{\delta}\Bigr)
\;=\; \frac{\varepsilon}{6}\log n_0 + (K - 1)\log L_w.$$
Since $\log n_0 \le \log C_o + (2 + 8\varepsilon)\log x \le \log C_o + 3\log x$ (as $8\varepsilon < \frac{8}{52} < 1$, `:85–89`)
and $\log L_w \le \log C_L + \log\log x$, adding $\log(4 C_o) + \log L_w$ gives (`hgoal`, `:135–138`):
$$\log(4 C_o) + \log L_w + C u \;\le\; \frac{\varepsilon}{2}\log x + \frac{\varepsilon}{2}\log x \;=\; \varepsilon\log x,
\qquad\text{so}\qquad 4 C_o L_w e^{C u} \;\le\; x^\varepsilon!$$
Now invoke Theorem 17.2(3) (`hT φ.n0 Lw`) to get $T \subset \mathbb N$ with $\forall s \in T,\ 4 L_w s < n_0$,
`NoRel T Lw`, and $\lvert T \rvert \ge Q := \frac{n_0 e^{-Cu}}{L_w}$, and **erase $0$**: set
$T_2 := T \setminus \{0\}$ (`T.erase 0`, `:181`)!
- Removing $0$ preserves $\forall s \in T_2,\ 4 L_w s < n_0$ and `NoRel T2 Lw`, and since every
  $s \in T_2$ is $\ge 1$, $T_2 \subseteq [1, \max T_2]$ implies $4 L_w \lvert T_2 \rvert \le 4 L_w \max T_2 \le n_0$
  (`thickFrame2_card`, `:7–16, 197`)!
- Because $u \ge \frac{\log 2}{C}$ (`hu_low`, `:113`), we have $E := e^{Cu} \ge 2$, while
  $x^{-\varepsilon}\,\varphi.\mathrm{ord} \le \frac{C_o n_0}{4 C_o L_w E} = \frac{Q}{4}$ (`hX`, `:157–164`)
  and $x^{-\varepsilon}\,\varphi.\mathrm{ord} \ge \frac{1}{2} x^{2 + 7\varepsilon} \ge 1$ (`hX1`, `:165–170`),
  so $Q \ge 4$. Therefore $\lvert T_2 \rvert \ge \lvert T \rvert - 1 \ge Q - 1$: since $Q \ge 4$,
  $Q - 1 \ge \frac{Q}{2} \ge Q E^{-1} = \frac{n_0 e^{-2Cu}}{L_w}$ (giving $C_T = 2 C = 64$, `:186–195`)
  and $Q - 1 \ge \frac{Q}{4} \ge x^{-\varepsilon}\,\varphi.\mathrm{ord}$ (`:196`)!

(2) In `src/Development/AutomorphicArithmetic/ShortNorms/hostOfFieldOf.lean:58–69`, for $\log s.x \ge 1$, `hof_Lwv_le` bounds
$\mathrm{Lwv}(s) = \lceil 405\log s.x \rceil + \lceil 30/\varepsilon \rceil < (4084 + 60/\varepsilon)\log s.x$.
Feeding $C_L := 4084 + 60/\varepsilon$ into `thickFrame2` yields `hof_thick` (`:71–95`). Then
`hostOfFieldOf` (`:159–255`) assembles five distinct level primes
$g_0,g_1,p_{\mathrm{de}},p'_{\mathrm{de}},q_0$ (`:104,194`).
Writing $M=Q_Sqd$, the two distinguished primes satisfy $1$ modulo $\operatorname{lcm}(15,M)$
(`:205–206`), and $g_0,g_1,q_0$ satisfy $1$ modulo $M$ (`:208,215`).
The ideal $\mathfrak c_K$ is the unit ideal (`:104,109`). The primes $g_0,g_1$ come from
`levelData` (`:167`, built on `ShortNorm` and `SmallOne`) with
$(kb)^8\le g_i\le 2(kb)^8$, where $k$ is `R.k` and $b$ is `s.b`, and `NormOne d M g_i`. This is not a norm-one condition:
`NormOne d M p` says $A^2+dB^2=4p$ with $M\mid B$ and $2M\mid A-2-B$
(`src/Development/AbelianVarietyTheory/Definitions/Foundations/RayPrimes.lean:40–41`), and
`normOne_iff_host` (`src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormOneIffOfSqrt.lean:128`)
turns it into a witness $\pi\in\mathcal O_E$ lying in the subfield `H.K` of the host with
$\pi\bar\pi=g_i$ and $\pi\equiv1 \pmod M$ (`:219`, `:229–230`). The norm of $\pi$ is $g_i$, not $1$;
`hgm` derives $g_i\equiv1 \pmod M$ from the same condition (`:208–209`). The proof takes
$T_2$ from `hof_thick` and the top set from `topsChoiceH`, then verifies `HostGood`
(`:225–255`). Specializing in `src/Development/AutomorphicArithmetic/CharacterBoxes/HostOfField.lean:8,17`
gives `hostOfField` and `supplyOfAdm`.

(3) Fix $0 < \varepsilon < \frac{1}{52}$ and $r := \frac{\varepsilon}{4} > 0$ (`src/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/LogConductorMulHeightLeOfPageN.lean:10`).
Since $\log x = o(x^r)$ and $x^r \to +\infty$ as $x \to +\infty$, choose $x_0 \ge 1$ (`:12–15`) such
that for all $x \ge x_0$, $(3 + \lvert C_t \rvert)\log x \le \frac{1}{2} x^r$ (`hKl`, `:21`) and
$3\log 2 + \log m \le \frac{1}{2} x^r$ (`hg`, `:13, 16`). From `PageN eps x e`, $2^e \le 2 x^{2 + 8\varepsilon}$,
so $e\log 2 \le \log 2 + (2 + 8\varepsilon)\log x \le \log 2 + 3\log x$ (since $8\varepsilon < 1$, `:50–56`).
Combining $N \le 2^{e+2} m q d$, $t \le x^{C_t}$, and $\log(qd) \le x^r$ gives (`:38–56`):
$$\log(N t) \;\le\; (e + 2)\log 2 + \log m + \log(qd) + C_t \log x
\;\le\; (3\log 2 + \log m) + (3 + \lvert C_t \rvert)\log x + x^r
\;\le\; \frac{1}{2} x^r + \frac{1}{2} x^r + x^r \;=\; 2\,x^{\varepsilon/4}! \quad \square$$

### 17.4.5 From congruence primes to a usable host-field scale

**Motivation.** The host needs two designated split primes and a third auxiliary
prime that all fit a power of the host modulus. The two norm-form primes
$g_0,g_1$ occupy a much larger interval. A uniform polynomial prime bound lets
us enlarge the modulus to avoid a prime already chosen, while retaining a
power bound in terms of the original modulus.

**Example.** For modulus $5$, take $11=2\cdot5+1$. Enlarge the modulus to
$5\cdot11=55$ and take $331=6\cdot55+1$. Trial division by
$2,3,5,7,11,13,17$ proves that $331$ is prime. It is $1$ modulo both $5$ and
$11$, so it differs from $11$. The third modulus is $5\cdot11\cdot331=18205$. The prime
$218461=12\cdot18205+1$ is $1$ modulo $5$, $11$ and $331$.
Trial division up to $467$ verifies primality. [Expository]

**Definitions.** `SmallOne` asserts that an absolute real $A\ge1$ works
for every natural modulus $M\ge2$: there is a prime $\ell\equiv1\pmod M$
with $\ell\le M^A$. Write $\pi_{M,a}(Y)$ for the number of primes
$\ell\le Y$ congruent to $a$ modulo $M$, with $\gcd(a,M)=1$. Its
increment across $(Y,Y(1+h)]$ counts distinct primes. Lean uses the finite
set of integers strictly above the natural floor of $Y$ and at most the
natural floor of $Y(1+h)$, filtered by primality and congruence.
At the host write $N=Q_Sqd$ for `condN`, where $Q_S$ is the
host base level and $q,d$ are the auxiliary pair from `PairGood`. The separate bounded parameter
called `M` in the signature of `hostOfFieldOf` satisfies $0<M\le C_0$.
The scale `s : Scale` has $x>1$, $0<\varepsilon<1/52$ and $J\ge1$.
Put $b=\exp(x^\varepsilon)$ and $k=R.k$.
(`src/Development/AutomorphicArithmetic/ShortNorms/ShortNorm.lean:13–16`,
`src/Formalism/GL3MeanSquares/SmoothedRemainderRealIntegralFormula.lean:105–110,126–130`,
`src/Formalism/LocalRingCardinality/DataParams₂.lean:9–29`,
`src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ConjEMemHostFIff.lean:54`.)

**The interval estimate.** Set $\operatorname{Li}(Y)=\int_2^Y dt/\log t$
and $E(Y)=\operatorname{Li}(Y)-\theta\operatorname{Li}(Y^\beta)$.
The archive's `PrimesRel` supplies absolute $0<c_1\le1/8$ and
positive $c_2,c_3,C_A,c_S$, uniformly for $M\ge3$. There is at most one
exceptional pair $(\chi,\beta)$ with $\chi^2=1$,
$1-c_1/\log M<\beta<1$, and $L(\beta,\chi_{\rm prim})=0$.
For this pair $1-\beta\ge c_S/(M^2\log M)$ and
$\theta=\chi(a)\in\{-1,1\}$. Without an exceptional pair take $\theta=0$.
For $Y\ge M^{c_2}$ one has
$$
|\varphi(M)\pi_{M,a}(Y)-E(Y)|
\le C_A\bigl(e^{-c_3\log Y/\log M}+e^{-\sqrt{c_3\log Y}}\bigr)E(Y).
$$
At $a=1$ the exceptional sign is $+1$, so subtraction can shrink
the main term. The gap keeps its growth large enough and the error is
measured relative to that corrected main term.
(`src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ZerosDisc.lean:26–43`.)

Take $B=4M$, $C_r=C_A$, $c_r=\min(c_3,\sqrt{c_3})$, and
$\rho(B,Y)=C_r e^{-c_r\log Y/\log B}+C_r e^{-c_r\sqrt{\log Y}}$.
The old error factor is at most $\rho(B,Y)$ and the old gap
implies $1-\beta\ge c_S/(B^2\log B)$. For
$C_I=\max(c_2,60,2/c_S)$, $Y\ge B^{C_I}$, $h\le1$,
$\rho(B,Y)\le h/100$, and $B^7\le hY^{1/3}$, the interval estimate gives
$$
\pi_{M,a}(Y(1+h))-\pi_{M,a}(Y)\ge
\frac{h}{100}B^{-6}\frac{Y}{\log Y}.
$$

To see the subtraction in the proof, put $V=Y(1+h)$. The derivative
of $E(t)$ is $(1-\theta t^{\beta-1})/\log t$. Use $W=1$ for
$\theta=0,-1$, and $W=1-Y^{\beta-1}$ for $\theta=1$.
In the last case $(1-\beta)\log Y\ge2/B^2$ by the choice of $C_I$.
The inequality $1-e^{-v}\ge v/(1+v)$ therefore gives
$W\ge1/(2B^2)$. The numerator of the derivative is at least $W$
on $[Y,V]$ and at most $2W$ on $[4,V]$, using $V\le Y^2$.
With $T=WhY/\log Y$ integration gives $E(V)-E(Y)\ge T/2$.
The proof bounds $0\le E(Y)\le E(V)\le6+12WY/\log Y$ using
$E(4)\le6$ and $\operatorname{Li}(V)\le3V/\log V$. The two
endpoint errors together cost at most $(12h+24T)/100$. In the
general interval proof the auxiliary count and correction terms are
absorbed using $u=Y^{1/12}\ge1024$, $\log Y\le12u$ and
$B^7\le hu^4$, which give $4Bu^6\le12T/100$ and
$12h/100\le Bu^6$. The progression specialization sets the two
auxiliary terms to zero and uses $G=\varphi(M)\in[1,B]$.
After subtracting the endpoint error and these allowances from $T/2$,
$14T/100$ remains. This bound for the weighted count increment gives the
displayed estimate, using $W\ge1/(2B^2)$ and $B^{-3}\ge B^{-6}$.
The filtered interval count is exactly the difference by disjoint
union at $\lfloor Y\rfloor$. [Lean, read]
(`src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PrimesAPIntervalOfPrimesRel.lean:12–87`,
`src/Formalism/GL3MeanSquares/HookFormulaTorsion/GlobalBoundRefinements.lean:22–246,366–433`,
`src/Formalism/GL3MeanSquares/HookFormulaTorsion/PrimesInProgressionCountLowerBound.lean:10–341`.)

**Lemma (one prime within a fixed power).** The interval estimate
implies `SmallOne`. [Lean, read]
(`src/Development/AutomorphicArithmetic/ShortNorms/SmallOneOf.lean:8–98`.)

*Proof.* Choose an integer $D\ge\max(C_I,21,\log(200C_r)/c_r)$,
put $K=D^2$ and take $A=3K+1$. For $M=2$ use $3\le2^A$.
For $M\ge3$ take $B=4M$, $Y=B^K$, $h=1$, and $a=1$.
Since $\log B\ge1$, we have $\log Y/\log B=K\ge D$ and
$\sqrt{\log Y}\ge D$. Each summand of $\rho(B,Y)$ is at most
$1/200$. The inequalities $K\ge C_I$ and $K\ge21$ yield the
other two size conditions $Y\ge B^{C_I}$ and $B^7\le Y^{1/3}$.
The count lower bound is strictly positive and supplies a prime
$\ell\equiv1\pmod M$. Since $4M\le M^3$,
$\ell\le2Y\le2M^{3K}\le M^A$. $\square$

**Lemma (three primes and the scale comparison).** For $N\ge30$,
`SmallOne` gives distinct primes $p,p',q_0$ with
$p,p'\equiv1\pmod{15N}$ and $q_0\equiv1\pmod N$, all at most
$N^{C_*}$ for $C_*=(1+2A+(2A+2)A)A$. [Lean, read]
(`src/Development/AutomorphicArithmetic/ShortNorms/ExistsThreePrimesOneModLeRpow.lean:7–70`,
`src/Development/AutomorphicArithmetic/ShortNorms/levelData.lean:10–77`.)

*Proof.* Apply the lemma to $15N$, then $p(15N)$, then $Npp'$.
Reducing modulo the factors gives the required residues. A later
prime is $1$ modulo each previously included prime, which has remainder
$0$ modulo itself. Since $15N\le N^2$, the first prime is at most
$N^{2A}$ and the second at most $N^{(2A+2)A}$. Multiplying the
bounds gives $Npp'\le N^{1+2A+(2A+2)A}$, yielding the stated common power.

For `levelData`, `ModAt` requires $d$ prime, $d\equiv3\pmod4$,
$d\ge100$, $N>0$, $d\mid N$, and
$\log N\le3x^{\varepsilon/5}(\log x)^2$. Thus $N\ge100$.
Choose the threshold $x_3$ so that $x\ge x_3$ implies $x\ge1$
and $4C_*\log x\le x^{\varepsilon/5}$ by
$\log x=o(x^{\varepsilon/5})$. Then $U=x^{\varepsilon/5}\ge1$ and
$\log x\le U$, so $3C_* U(\log x)^2\le3U^3/4<U^5=x^\varepsilon$.
Exponentiation yields $N^{C_*}<b\le(kb)^8$ because $k,b\ge1$.
The three primes lie below the norm-form interval $[(kb)^8,2(kb)^8]$.
`levelData` explicitly exports $p,p'\ne g_i$. Its output only needs
$q_0$ distinct from $p,p'$. Its threshold is $\max(x_1,\max(x_2,x_3))$
with $x_1$ from `typePrimesN` on the `ShortNorm` branch and
$x_2$ from `rank_basic_bounds`. $\square$

The disjoint bad sets come from the short-norm selector in [Chapter 4, §4.10.22](04-auxiliary-prime-pairs-and-host-fields.md#41022-how-exceptional-prime-sets-avoid-each-other).

**Into the host.** The pair row and window in `hostOfFieldOf` give
$\log N\le2x^{\varepsilon/5}(\log x)^2$, and `qdBig` gives
$d\ge100$. Thus `ModAt` applies. The exponent used in the output is
$\max(C_0,C_*)$, enlarging the three upper bounds. The common scale
threshold is the maximum of the seven thresholds from `levelData`,
`thinH`, `topsChoiceH`, `pairRows`, `hof_thick`,
`hof_log_le_rpow` with multiplier $4$, and `qdBig`.
(`src/Development/AutomorphicArithmetic/ShortNorms/hostOfFieldOf.lean:159–204`.)

The congruence modulo $15N$ descends to one modulo $\operatorname{lcm}(15,N)$
and hence to one modulo each factor. For the three small primes
$\gcd(\ell,N)=\gcd(1,N)=1$ gives coprimality with $Q_S$ for
`level_coprimeS`. The two residues modulo $15$ give `pde_mod`
in the host record. The initial host data are chosen through `admitted`, which preserves the
specified level set. The two designated primes furnish the size clauses of
`HostVal` and the lcm congruences of `HostGood`. The $q_0$ clause
records primality, congruence, power bound and distinction from the
designated pair. The last clause records the set of all five primes.
(`src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/DisjointExceptional.lean:205–212`,
`src/Development/AutomorphicArithmetic/ShortNorms/hostOfFieldOf.lean:97–124,205–241`,
`src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PairRowIffQdRows.lean:78–91`,
`src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ThinScalesIffHostBound.lean:101–109`.)

For a prime $\ell\equiv1\pmod N$, we have $\ell\nmid N$.
The host Frobenius law gives the identity Frobenius from the residue $1$
and trivial inertia outside $N$. The entire decomposition stabilizer is
therefore trivial, and transitivity on primes above $\ell$ gives $[E:\mathbb Q]$
such primes. Also $4\mid Q_S$ and $\ell\equiv1\pmod d$ give
$\left(\frac{-d}{\ell}\right)=1$ by quadratic reciprocity.
Since $\ell$ avoids $Q_S,q,d$, its class is `splitK`. In `HostArith`
the two designated primes furnish the two counts of places, and all
five furnish the `splitK` clause. The congruences and norm witnesses
for $g_i$ come from their `NormOne` data. [Lean, read]
(`src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NcardPrimesOverOfStabilizer.lean:12–110`,
`src/Development/AutomorphicArithmetic/ShortNorms/hostOfFieldOf.lean:208–241`.)

**Analytic boundary.** `primesRel_holds` chooses $c_1$ as the minimum
of $1/8$ and the positive cutoffs in the zero-free-region and Chebyshev
estimates. The former gives uniqueness, simplicity, $\beta\ge7/8$,
and the gap for the exceptional pair. See [§17.4.28](#p13-exceptional-pair-uniform-region) for its proof. It bounds other zeros
$\rho$ with $\Re\rho<1$ by
$\Re\rho\le1-c/\log(M(|\Im\rho|+2))$ for some positive $c$.
The Chebyshev estimate bounds the relative error of the von Mangoldt sum
$\psi_{M,a}(Y)=\sum_{n\le Y,\ n\equiv a\pmod M}\Lambda(n)$
after multiplication by $\varphi(M)$, using the main term
$Y-\theta Y^\beta/\beta$ and the same two exponential error shapes
starting at a uniform power of $M$. The prime-count transfer uses
$1\le\varphi(M)\le M$, $\beta\ge7/8$ in the exceptional case,
and $1-\beta\ge c_S/M^3$ via $\log M\le M$. The assembly and exports
are [Lean, read]. The deeper bounds are [Lean] with proof-level reading
[Open]. In particular the Chebyshev proof calls exceptional-zero
repulsion, a truncated explicit formula, and a zero-density sum over
characters. The thresholds here are expressed in terms of the archive
constants. The classical precedent for the polynomial conclusion is
Linnik's least-prime theorem ([Xylouris2009](https://arxiv.org/abs/0906.2749v1)). Dirichlet's infinitude theorem
supplies no uniform polynomial cutoff.
(`src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PrimesInProgressionsRelativeError.lean:11–51`,
`src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PrimesInProgressionsRelativeErrorStatement.lean:8–9`,
`src/Development/AutomorphicArithmetic/ShortNorms/Primes.lean:7`,
`src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExceptionalDirichletZeroUniqueZeroFreeRegionStatement.lean:8–9`,
`src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ChebyshevPsiProgressionRelativeError.lean:294–305`,
`src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RepulsionStatement.lean:8–9`,
`src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitFormulaDirichletZerosRightHalfStatement.lean:8–9`,
`src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumRpowZerosLeStatement.lean:8–9`,
`src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PrimeCountRelativeErrorOfPsiRelativeErrorStatement.lean:8–9`.)

All archive citations in this subsection refer to A2, `lean.tar.gz` SHA-256
`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`.

---

### 17.4.6 Bernoulli selection of the top places

The host has two size requirements. The first concerns the random set $TT$ of top places. Its
size must be comparable to $x^{-\varepsilon/8}n$, its counts in the cosets of $A_0$ must be
controlled, and relatively few of its points may lie on bad Frobenius orbits. The second concerns
the thick indices $T_2$, which must obey `NoRel` and have size at least $x^{-\varepsilon}n$.
The two requirements meet in `HostGood`. The sampling proof below supplies the first, and
§17.4.4 supplies the second.

#### Example in a cyclic group

Work in $\mathbb Z/64\mathbb Z$ with the candidate representatives $S=\{0,1,2,7\}$ and $L=2$.
For ordered distinct $a,b,c$ the relations to forbid are $j(b-a)=i(c-a)$ for
$i,j\in\{-2,-1,1,2\}$, $i\ne j$. With largest representative $s=7$, we have $4Ls<64$, and the difference
of the two sides has absolute value at most $28$, so a congruence here is an integer equality.
The possible ratios $i/j$ are $-2,-1,-1/2,1/2,2$. In increasing order, a forbidden triple has
consecutive gaps in ratio $1:1$, $1:2$, or $2:1$. Indeed one can take the base point at the middle
or either endpoint, and these are precisely the positive gap ratios obtained from the five
signed ratios. The gap pairs are $(1,1),(1,6),(2,5),(1,5)$, so the only forbidden
three-element support is $\{0,1,2\}$, witnessed by $(a,b,c,i,j)=(0,1,2,1,2)$.

Retain each point independently with probability $3/4$. The expected size is $3$, and the
probability of any forbidden relation is $27/64$ by the union bound over the single distinct
support. For any sample remove one point from each surviving forbidden support, skipping
supports already destroyed. Deletion cannot create an edge of this family. If $Z$ is the
number of surviving supports, the output size is at least $|T|-Z$, whose expectation is
$3-27/64=165/64>2$. Thus some relation-free output has size at least $3$.
For example, sampling all four points and deleting $1$ leaves $\{0,2,7\}$.

More generally, let $\mathcal F$ be any finite family of nonempty forbidden supports in
a finite set $S$. With independent retention probabilities $p_a$, a sufficient
condition to obtain a set of size at least the integer $m$ avoiding all supports is
$\sum_{a\in S}p_a-\sum_{F\in\mathcal F}\prod_{a\in F}p_a>m-1$.
The first sum is the expected sample size. The second is the expected number of
surviving supports, by linearity. A sample attains at least their difference after
the deletion procedure, and integrality gives the claimed size. Independence is used inside each product. Events for overlapping supports need
no independence. The exponent counts **distinct points**, even if an equation is written
several times or uses repeated variables. The pairwise inequalities in
`src/Formalism/FrobeniusOrbits/HostThickExists.lean:13–16` make every `NoRel` witness
a three-element support. The restrictions $i,j\ne0$ and $i\ne j$ ensure the coefficients
$i-j,j,-i$ are all nonzero. For instance $i=j=0$ gives an identity on every triple.
The example's probability $3/4$ is a choice for four candidates. For uniformly sampled
triples the deletion estimate is $p|S|-p^3|\mathcal F|$. If the number of forbidden
supports is quadratic in $|S|$, optimizing that estimate gives a square-root size scale.
The archived sampling argument instead counts failures of orbit occupancy conditions.
It applies the same product rule to distinct orbit positions and uses positive
probability to keep both the occupancy budget and the size budget.

For a numerical comparison to the archived window count, use the entire cyclic group
$\mathbb Z/64\mathbb Z$ as one orbit with step $1$ and retention probability $\delta=1/4$.
If a short window has length $L_2=4$ and capacity $K=3$, its unforced failure needs
all four points and has probability $1/256$. Force a point $t$ into the sample as in
`orbit_sum`. A window through $t$ fails with probability $1/64$ and a window away from
$t$ still fails with probability $1/256$. There are four windows through $t$ and sixty away,
so the union bound is $4/64+60/256=19/64$. The uniform bound used by the theorem is
$64\binom43(1/4)^3=4$, which can exceed $1$ at this toy scale. The unconditional expected
retention is $16$, and the probability of both retaining $t$ and witnessing a short-window
failure is bounded by $(1/4)(19/64)$. The tile and long-window conditions enter the general proof below.

#### Definitions and conditional selection lemma

For finite $A$, give a sample $T\subseteq A$ the product weight
$$w(T)=\prod_{a\in T}p_a\prod_{a\in A\setminus T}(1-p_a).$$
Write $\mathbb E$ for summation against this weight. On a specified finite set of
natural-number positions, the same construction is denoted by `exP`. The source definitions
are `src/Development/AutomorphicArithmetic/ThickFrames/MarkedLow.lean:10–21`.

**Lemma (class sizes and weighted bad-point counts).** [Lean, read]
Let $A$ and the set of classes be finite with decidable equality, and let $c$ map each
point of $A$ to a class. Suppose $0\le p_a\le\delta\le1$, $\delta\ge0$, $\beta\ge0$,
and $D>0$ with $2\delta |A|\le D^2$. Let $I$ be a finite set of labels with
weights $\omega_i\ge0$ and predicates $\operatorname{Bad}(i,t,T)$.
Assume for every $i\in I$ and $t\in A$ that
$$\mathbb P(t\in T,\ \operatorname{Bad}(i,t,T))\le\beta\delta.$$
There exists a single sample such that for every class $b$ its count differs from
$\sum_{c(a)=b}p_a$ by at most $D$, and its weighted bad count is at most
$4\beta\delta |A|\sum_{i\in I}\omega_i$.
This is `src/Development/AutomorphicArithmetic/ThickFrames/select.lean:70–76`.

*Proof.* The weights are nonnegative. Split subsets at a fresh point $a$. The weights
of the two branches acquire factors $1-p_a$ and $p_a$, and the sum of the weights
is $1$ by induction. The same split proves the second-moment identity for
$z+\sum_{a\in T}g_a$. On adding $a$, the two branch means differ by $g_a$,
and their weighted squares give the square of the new mean plus
$p_a(1-p_a)g_a^2$. The old variance occurs in both branches and keeps its
coefficient $1$. Consequently the second moment is
$$(z+\textstyle\sum_a g_a p_a)^2+\sum_a g_a^2p_a(1-p_a).$$
For a centered class count $Y_b$, take $g_a=\mathbf1_{c(a)=b}$ and $z=-\sum_a g_a p_a$.
Then summing the variances over classes counts each point once, giving
$\mathbb E\sum_b Y_b^2\le\delta|A|\le D^2/2$.
Write $B(T)=\sum_i\omega_i\sum_t\mathbf1_{t\in T,\ \operatorname{Bad}(i,t,T)}$
and $m=\beta\delta|A|\sum_i\omega_i$. Linearity and the hypothesis give
$0\le\mathbb E B\le m$. A finite weighted mean has at least one
positive-weight term no larger than the mean: otherwise the weighted sum would be strictly larger.
Apply this fact to
$$\frac{\sum_bY_b^2}{D^2}+\frac{B(T)}{4m}.$$
Use zero for the second summand when $m=0$, as in Lean's real division. The expectation
is at most $1$ (the proof budgets $1/2$ for each summand, with $1/4$ available
for the second when $m>0$). Both terms are nonnegative, so the selected sample satisfies
both bounds. When $m=0$, $\mathbb EB=0$ and all positive-weight samples have $B=0$.
The proof uses no independence between the bad events or between the two constraints.
The moment split is at `src/Development/AutomorphicArithmetic/ThickFrames/select.lean:5–40`,
the positive-weight averaging at `src/Development/AutomorphicArithmetic/ThickFrames/select.lean:42–58`,
and the two estimates and their combination at
`src/Development/AutomorphicArithmetic/ThickFrames/select.lean:78–174`. $\square$

#### How the archive pays for a bad orbit

For a step $h$, let $d=\operatorname{addOrderOf}(h)$ and choose $b$ with $t=b+i h$
for some natural $i$. On indices $0\le j<d$ the map $j\mapsto b+jh$ is injective:
equality implies $d\mid j-k$. This is the distinct-coordinate hypothesis behind the
orbit sampling law. Summing the product weights on all group points outside its image
gives $1$, and leaves the same product law on the image. Reduce $i$ modulo $d$ to
$i_0$. In the joint event that $t$ is present and the orbit is bad, split the sum at
$i_0$. The absent branch contributes zero and the present branch contributes $p_t$
times the probability of failure after inserting $i_0$ into a sample from
$\{0,\ldots,d-1\}\setminus\{i_0\}$. This identity holds even for $p_t=0$.
It is `src/Development/AutomorphicArithmetic/ThickFrames/orbitSum.lean:63–77`,
`src/Development/AutomorphicArithmetic/ThickFrames/orbitSum.lean:113–130` and
`src/Development/AutomorphicArithmetic/ThickFrames/orbitSum.lean:134–159`.

Here are the three bad events in the forced sample. Use $\ell=(6r+1)u$ and let
$M_0+1$ fit into the $\lfloor d/\ell\rfloor$ full tiles. Assume
$3\delta/4\le p_j\le\delta$, $0\le\delta\le1$, and $u\ge1$.
The windows are sets of residues, so a window of length $L$ has at most $L$ distinct
positions even if the modular indices repeat.
The definitions are in `src/Formalism/SubspaceCounting/StatementB.lean:9–13`
and `src/Formalism/SubspaceCounting/GoodOrbitIntervalTileCondition.lean:10–28`.

1. **Short windows.** If one of the $d$ length-$L_2$ windows has more than $K$
   retained points, at least $K$ of its points were selected outside the forced
   position. Union over $K$-subsets of the remaining window: each is retained with
   probability at most $\delta^K$. Thus the contribution is at most
   $d\binom{L_2}{K}\delta^K$. It is zero if there are too few distinct positions.
2. **Marked tiles.** A tile is divided into $6r+1$ disjoint cells of width $u$.
   In the odd-numbered cells require emptiness, and in the even-numbered cells require
   exactly one retained point, at an even position. In an empty cell the probability
   is at least $(1-\delta)^u$. In a singleton cell sum disjoint singleton events over
   at least $\lfloor u/2\rfloor$ even positions, giving at least
   $\lfloor u/2\rfloor(3\delta/4)(1-\delta)^{u-1}$.
   Their product, with exponents $3r+1$ and $3r$ respectively, is $\pi=\operatorname{markedLow}$.
   Starting at any full tile, take that tile and the next $M_0$ cyclically. Erase the tile
   containing the forced point if it occurs. At least $M_0$ distinct tiles remain, and
   their failure events factor because the tiles have disjoint coordinates.
   The probability that one of these cyclic blocks has no marked tile is at most
   $d(1-\pi)^{M_0}$, since there are at most $d$ starting tiles.
3. **Long windows.** Failure of capacity $N_1$ on a length-$G'$ window implies that
   at least $N_1-1$ unforced positions were selected, the threshold used in the source
   (a natural subtraction). For an increasing event on a finite set one can replace
   each probability $p_j$ by $\delta$: holding the other coordinates fixed, the
   expectation is affine with nonnegative slope in $p_j$ by the absent/present split.
   Extend the resulting uniform sample to $G'$ positions to bound the tail by
   $\operatorname{binUpper}(G',\delta,N_1-1)$, the sum of binomial masses from that threshold
   to $G'$. Union over the $d$ starts.

The indicator of failure of the conjunction is bounded by the sum of the three
indicators. This proves `src/Development/AutomorphicArithmetic/ThickFrames/NotGoodLe.lean:84–138`.
Short- and long-window restriction to the coordinates of the window is in the same file
at `src/Development/AutomorphicArithmetic/ThickFrames/NotGoodLe.lean:20–82`.
The probability comparisons are in `src/Development/AutomorphicArithmetic/ThickFrames/TailLe.lean:7–41`,
`src/Development/AutomorphicArithmetic/ThickFrames/MarkedGe.lean:98–185`, and
`src/Development/AutomorphicArithmetic/ThickFrames/TilesLe.lean:26–105`.
Restriction and factorization in the proof follow by splitting each subset into its
intersections with disjoint coordinate sets. The weight factors, and summing over
unused coordinates gives $1$. This is the split underlying
`src/Development/AutomorphicArithmetic/ThickFrames/expectationSpec.lean:101–129`.
The sum over starts needs no independence of overlapping windows. Independence is used
for distinct points and for disjoint cells and tiles. The factor $4$ in the final weighted
bad-point bound comes from the selection lemma, whereas the factors $d$ come from counting
possible starts.

#### The host-scale existence statement and proof

**Proposition (top places at host scale).** [Lean, read]
Fix $\varepsilon>0$, an upper size and index constant $C_o$, and a window bound $L_b$.
Set $H_e=2+8\varepsilon$, $\delta=x^{-\varepsilon/8}$,
$K=\lceil8(H_e+2)/\varepsilon\rceil$ and $r=K+1$. There exist $C_b>0$ and $x_0$
such that for $x\ge x_0$ the following holds. Take a finite abelian group $A$ of order $N$
with $x^{H_e}/2\le N\le C_o x^{H_e}$, a subgroup $A_0$ of index $o\le C_o$, and a natural
$L_2\le L_b$. For each label in a finite set of natural numbers choose a step $h_p$
of order at least $x^{\varepsilon/4}$ and a nonnegative weight $\omega_p$. Use any
base-point function $b(h,t)$ with $t\in b(h,t)+\langle h\rangle$.
Then there is $TT\subseteq A$ of size between $\delta N/2$ and $2\delta N$.
For each coset $\gamma+A_0$, its count differs from $w_\gamma|TT|/(3o+1)$
by at most $x^{-1+\varepsilon}|TT|$, where $w_\gamma=4$ for the subgroup
and $3$ otherwise. The weighted count of retained points failing the three orbit
conditions above is at most $4 C_b x^{-2}\delta N\sum_p\omega_p$.
This is `src/Development/AutomorphicArithmetic/ThickFrames/topsGroup.lean:64–75`.

*Proof.* First fit the orbit parameters to the largest and smallest orbit orders.
With $u=\lceil1/\delta\rceil$, use
$$M_0=\lceil (H_e+3)\log x\cdot 10^{6r+1}\rceil,\qquad
G'=(M_0+5)(6r+1)u,\qquad
N_1=1+\left\lceil\max(6eG'\delta,(H_e+3)\log_2 x)\right\rceil.$$
These are the parameters of `IsGoodOrbit` at
`src/Formalism/SharpRestriction/GrowthBounds/UnramifiedQuadraticSetting.lean:239–252`.
For $x\ge1$, $u\le2x^{\varepsilon/8}$ and $M_0+1\le ((H_e+3)10^{6r+1}+2)(\log x+1)$.
Since $\log x+1=o(x^{\varepsilon/8})$, the product $(M_0+1)(6r+1)u$ is eventually at most
$x^{\varepsilon/4}\le d$. The upper bound $d\le N\le C_o x^{H_e}$ converts each local
probability into a bound uniform in the orbit.

For short windows $\delta^K\le x^{-H_e-2}$ and $\binom{L_2}{K}\le (\max(L_b,1))^K$.
For tiles take $x$ large enough that $\delta\le1/100$. Then
$1\le u\delta\le1+\delta$, $\log(1-\delta)\ge-\delta/(1-\delta)$,
and $u\delta/(1-\delta)\le 103/100$. Hence $(1-\delta)^u\ge 3/10$ using
$e^{103/100}<10/3$. Also $\lfloor u/2\rfloor\delta\ge(1-\delta)/2\ge99/200$.
The singleton factor is therefore at least $(99/200)(3/4)(3/10)>1/10$.
Both factors are at most $1$, using $\lfloor u/2\rfloor\delta\le u\delta/2\le1$.
Thus $\pi\ge10^{-(6r+1)}$ and $(1-\pi)^{M_0}\le e^{-\pi M_0}\le x^{-H_e-3}$.
For the binomial bound put $J=N_1-1$. If $J=0$ the tail is $1$.
For $J\ge1$, each summand with $j\ge J$ is at most $(eG'\delta/j)^j\le 6^{-j}$:
use $\binom{G'}j\le (G')^j/j!$ and $j^j/j!\le e^j$ from the exponential series.
Summing the geometric tail gives $(6/5)6^{-J}\le3^{-J}\le e^{-J}$,
which is at most $x^{-H_e-3}$ since $\log_2 x\ge\log x$ at $x\ge1$.
After multiplication by $d$ the three contributions sum to at most $C_b x^{-2}$
with $C_b=(|C_o|+1)((\max(L_b,1))^K+2)$. These estimates are the proof of
`src/Development/AutomorphicArithmetic/ThickFrames/orbitTerms.lean:7–94`,
`src/Development/AutomorphicArithmetic/ThickFrames/orbitTerms.lean:97–261` and
`src/Development/AutomorphicArithmetic/ThickFrames/MarkedLowBounds.lean:6–95`.

Now sample with $p_a=\delta$ on $A_0$ and $3\delta/4$ elsewhere. Take classes
in $A/A_0$, $D=\sqrt{2\delta N}$ and $\beta=C_b x^{-2}$. Multiplying the forced
bad probability by $p_t\le\delta$ verifies the selection lemma. Its output has the
weighted bad count and all class deviations at most $D$.
Writing $n_0=|A_0|$ and $\eta=x^{-1}$, we have $4oD\le\eta\delta n_0$ for large $x$.
Indeed $N=o n_0$, and squaring reduces this inequality to $32o^4x^2\le\delta N$.
This follows from $64C_o^4\le x^\varepsilon$ and
$\delta x^{H_e}\ge x^{2+\varepsilon}$ for $x\ge1$.

Each coset has $n_0$ points and its expected count is $w_\gamma\delta n_0/4$.
Their sum is $\mu=(3o+1)\delta n_0/4$, so $\bigl||TT|-\mu\bigr|\le oD\le\delta n_0/4$.
This gives $|TT|\ge3\delta N/4$ and $|TT|\le2\delta N$.
Replacing the expected coset count by $w_\gamma|TT|/(3o+1)$ adds at most
$4oD/(3o+1)\le2D$. The total deviation is at most $3D\le\eta|TT|$ by the
bound on $4oD$ and $o\ge1$. Finally $\eta\le x^{-1+\varepsilon}$.
This is the calculation of `src/Development/AutomorphicArithmetic/ThickFrames/SharesOfCounts.lean:8–112`,
called from `src/Development/AutomorphicArithmetic/ThickFrames/topsGroup.lean:90–143` after
the scale comparison at `src/Development/AutomorphicArithmetic/ThickFrames/topsGroup.lean:12–38`.
$\square$

#### From the two sets to the host

`src/Development/AutomorphicArithmetic/ThickFrames/topsFrame.lean:9–41` identifies $N$
with the frame order and $o$ with the subgroup index. The coset conclusion becomes
`Shares`. In `src/Development/AutomorphicArithmetic/ThickFrames/topsBase.lean:79–139`,
take $b=\operatorname{bsH}$, and use primes $p<\lceil X'\rceil$ of inert class
whose step order is at least $x^{\varepsilon/4}$, with weights $\log p/p$.
Here $0<\varepsilon<1/52$, $C_o\ge1$, and $k\le2x^{9/2+10\varepsilon}$.
For every inert prime assume $p>x^{\varepsilon/(5C_o)}$. At $x\ge16$,
$\log((kx^{26})^4)\le124\log x$ and
$\log p>(\varepsilon/(5C_o))\log x$. Thus the ceiling of their ratio is
at most $620C_o/\varepsilon+1$, and twice the supremum of those ceilings bounds
$L_2$ by $2(620C_o/\varepsilon+1)$. This is the scale calculation at
`src/Development/AutomorphicArithmetic/ThickFrames/topsBase.lean:9–71`.
The orbit identity for `bsH` follows from its witness or the fallback $b=t$,
and for inert primes the local step is $h_p$ itself
(`src/Formalism/LocalToGlobal/GlobalTheory/IsResidueClassZero.lean:86,267`).
The coset normalization is `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ExplicitFormulaErrorOfHostConditions.lean:139`
and the resulting prime bound is `src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ThinScalesIffHostBound.lean:36–42`. Substituting the scale's
$\delta_1$ and the orbit parameters gives precisely the weighted count `BadOK`.

In `src/Development/AutomorphicArithmetic/ThickFrames/topsChoiceH.lean:9–67`,
use $C_o=\max(C_8,2)$. The rank and host bounds supply the size, index, and $k$
hypotheses. The pair row gives quadratic symbol $+1$ for primes up to
$Y^{\varepsilon/5}$. An inert odd prime has the opposite symbol, and $2$
is in the small class since it divides the tower modulus. Thus inert primes
exceed $Y^{\varepsilon/5}\ge x^{\varepsilon/(5C_o)}$, by $x^{1/J}\le Y$
and $1\le J\le C_o$.

The consumption is visible in
`src/Development/AutomorphicArithmetic/ShortNorms/hostOfFieldOf.lean:207–227`.
First `hof_thick` returns $T_2$, `NoRel`, and the lower and upper bounds
from §17.4.4. Its actual window is
$L_w=10\lceil405\log x\rceil+2\lceil30/\varepsilon\rceil+22$.
At $\log x\ge1$ this is at most $(4084+60/\varepsilon)\log x$, as used by
`src/Development/AutomorphicArithmetic/ShortNorms/hostOfFieldOf.lean:58–95`.
Then `topsChoiceH` fills the `TT` field. The two bounds $\delta_1 n/2\le |TT|\le 2\delta_1 n$
and $x^{-\varepsilon}n\le|T_2|$ enter `HostVal` next to each other
(`src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PairRowIffQdRows.lean:78–84`).
The Behrend lower bound and $4L_w|T_2|\le n_0$ enter `HostGood` separately at
`src/Development/AutomorphicArithmetic/ShortNorms/hostOfFieldOf.lean:242–245`,
and `BadOK` and `Shares` consume the sampled set. The archive's random step gives a small
weighted bad count even when it is positive. The three-element supports of the
example illustrate `NoRel` and deletion, while the host-scale `NoRel` and its
near-linear size follow from the sphere proof.

**Reading boundary.** The Bernoulli selection and its host conversion use archive A2,
Lean `v4.33.1`, joined SHA-256
`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`.
The arithmetic pair row is an input. The deeper analytic suppliers
`zFRDirichlet` (`src/Formalism/LandauZeroFreeBounds/NoZeroComplex.lean:32`),
`siegelLower` (`src/Formalism/LandauZeroFreeBounds/FinalSiegel.lean:17`), and
`pnt_progressions_relative_weak_holds`
(`src/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/PNTFinal.lean:22`)
retain their existing [Lean]/[Open] reading boundaries in P13. The example is an exposition of finite
averaging and alteration. Erdős's 1964 survey, §3, p. 135, credits Szele's directed Hamiltonian path count
as a classical first-moment precedent. [Original survey](https://users.renyi.hu/~p_erdos/1964-26.pdf)

### 17.4.7 From the von Mangoldt sum to the prime count

The prime supply in this chapter needs a count of primes in a residue class. The analytic input estimates a sum with von Mangoldt weights, so it includes higher prime powers, and each surviving prime still has weight $\log p$. There is a second complication when an exceptional real zero is present. The weighted main term may be small because two terms nearly cancel. To preserve a relative bound, we need a lower bound on that main term before removing the higher powers. We then apply partial summation on $[\sqrt X,X]$ and pay separately for the count below $\sqrt X$.

**A finite example.** Give the primes $2,3,5$ the rational weights $2,3,5$, respectively. Let $A(t)$ be their cumulative weight at $t$, including the jump at $t$. With $f(t)=1/t$, the count on $(2,5]$ is $3/3+5/5=2$. Partial summation gives the same answer by hand:

$$
\frac{10}{5}-\frac{2}{2}
+2\left(\frac12-\frac13\right)
+5\left(\frac13-\frac15\right)=2.
$$

The boundary value at $5$ includes its jump, and the one at $2$ subtracts its jump. The integral sees the constant values $2$ and $5$ on the two intervening intervals. The proof below uses logarithmic weights and the same endpoint convention.

**Definitions.** Fix any predicate $P$ on positive integers. For real $u>1$, define $N(u)=\#\{p\le u:p\text{ prime},\ P(p)\}$, $T(u)=\sum_{p\le u,\ p\text{ prime},\ P(p)}\log p$, and $\Psi(u)=\sum_{1\le n\le u,\ P(n)}\Lambda(n)$. Here $\Lambda(p^k)=\log p$ for primes $p$ and integers $k\ge1$, and $\Lambda(n)=0$ otherwise. Real bounds on the sums mean that integers up to and including $\lfloor u\rfloor$ are used. Put
$L(v)=\int_2^v dt/\log t$ for $v>1$ and, for $u>1$ and $\beta>0$, write

$$
M(u)=u-\theta u^\beta/\beta,\qquad
E(u)=L(u)-\theta L(u^\beta),\qquad
F_a(u;B)=\exp\left(-\frac{a\log u}{\log B}\right)+\exp\left(-\sqrt{a\log u}\right).
$$

When $\theta=0$, read $M(u)=u$ and $E(u)=L(u)$ for every real $\beta$. The archive uses total real operations and eliminates the zero-coefficient term in this case.

**Conditional deweighting proposition [Lean, read].** Given positive reals $c_2,c_3,C,c_S$, set

$$
c=\min(c_S,1),\qquad c'_2=16(c_2+4+64/c),\qquad
d=\min(c_3/2,1/16),\qquad C'=3C+4.
$$

For every $B\ge3$, every $1\le\phi\le B$, every predicate $P$, and every integer $\theta$ and real $\beta$, assume either $\theta=0$, or $\theta\in\{-1,1\}$, $\beta\ge7/8$ and $1-\beta\ge c_S/B^3$. If for every real $u\ge B^{c_2}$,

$$
|\phi\Psi(u)-M(u)|\le C F_{c_3}(u;B)M(u),
$$

then for every real $X\ge B^{c'_2}$,

$$
|\phi N(X)-E(X)|\le C' F_d(X;B) E(X).
$$

**Proof.** The partial-summation lemma uses real endpoints $1<Y\le X$. For any weights $a_n$, let $A(t)=\sum_{1\le n\le t}a_n$. For a continuously differentiable $f$ on $[Y,X]$, integrating the finitely many terms $a_n\mathbf{1}_{n\le t}f'(t)$ gives $a_n(f(X)-f(Y))$ for $n\le Y$ and $a_n(f(X)-f(n))$ for $Y<n\le X$. Hence
$\sum_{Y<n\le X}a_nf(n)=f(X)A(X)-f(Y)A(Y)-\int_Y^X f'(t)A(t)\,dt$.
In particular, the integral exists because it is a finite sum of integrable functions. Apply this with $a_p=\log p$ for primes satisfying $P$, zero elsewhere, and $f(t)=1/\log t$. Then $a_pf(p)=1$ at each counted prime. Write $w(t)=1/(t\log^2t)$, so $f'=-w$. On the main-term side $M'(t)=1-\theta t^{\beta-1}$ and $E'(t)=M'(t)/\log t$, by $\log(t^\beta)=\beta\log t$. Thus $(E-Mf)'=wM$, and
$E(X)-E(Y)=f(X)M(X)-f(Y)M(Y)+\int_Y^X w(t)M(t)\,dt$.
If $|\phi T(u)-M(u)|\le rM(u)$ on the closed interval, with $r\ge0$ and $M\ge0$ there, subtract the two identities and use $f,w>0$ to get

$$
|\phi(N(X)-N(Y))-(E(X)-E(Y))|
\le r\left(E(X)-E(Y)+2M(Y)/\log Y\right).
$$

The factor $2$ arises because taking absolute values turns the subtracted lower boundary term into an added cost.

Next, $\Psi(u)-T(u)$ is the nonnegative sum over $p^k\le u$ with $k\ge2$ and $P(p^k)$, each with weight $\log p$. Write $\Theta(v)=\sum_{p\le v}\log p$ with no filter. We have $\Theta(v)\le v\log 4$ for $v\ge0$. Indeed, the primorial at integer $n$ is at most $4^n$ by induction. The cases $0,1,2$ are immediate. At an odd integer $2m+1$ with $m\ge1$, the primes in $(m+1,2m+1]$ divide $\binom{2m+1}{m}$ and the product of these distinct primes divides it. The two equal central coefficients in row $2m+1$ each are at most $2^{2m}$. Multiplying by the bound $4^{m+1}$ at $m+1$ proves the odd case. At even $n\ge4$ the primorial equals that at $n-1$. Taking logs and using $\lfloor v\rfloor\le v$ proves the claim. There are at most $\log u/\log 2$ exponents $k\ge2$ with $2^k\le u$ and each gives at most $\Theta(u^{1/k})\le\sqrt u\log 4$. For every real $u\ge1$ this gives

$$
0\le\Psi(u)-T(u)\le 2\sqrt u\log u.
$$

For the exceptional main term put $\delta=c/B^3$. In the zero-sign case replace $\beta$ by $7/8$, which leaves $M$ and $E$ unchanged and gives $\delta\le1/27\le1/8$. In all cases now $7/8\le\beta\le1-\delta$. When $\log u\ge4$ we have $\delta u\le M(u)\le3u$. For the upper bound use $u^\beta/\beta\le2u$. The lower bound is immediate for $\theta=0,-1$. For $\theta=1$ put $h=1-\beta$. Then $u/u^\beta=\exp(h\log u)\ge1+4h$. Since $\beta^2\ge3/4$ and $\beta^2\ge1-2h$, we have $(1+4h)\beta^2\ge1+h\ge1$. It follows that $u^\beta/\beta\le\beta u$ and $M(u)\ge hu\ge\delta u$. Also $0\le L(v)\le(3/2)v$ for $v\ge2$, from $\log 2>2/3$. When $u\ge4$, both $u$ and $u^\beta\ge\sqrt u$ are at least $2$, so $|E(u)|\le3u$.

Take $s=X^{1/16}$ and $Y=s^8$. We have $s\ge B^{c_2+4+64/c}\ge B^{c_2}$ and $\delta s\ge64B$, since $B^{64/c}\ge 64/c$ by $\log B\ge1$ and $e^v\ge1+v$. Thus $s\ge64B$, $\log s\ge1$, and every $u\in[Y,X]$ lies in the input range and has $\log u\ge8$. Set $e=F_d(X;B)$ and $\rho=Ce$. Since $\log u\ge(\log X)/2$ and $d\le c_3/2$, we have $d\log X\le c_3\log u$. Monotonicity of the square root and exponential gives $F_{c_3}(u;B)\le e$. Also $1/s\le\exp(-d\log X/\log B)\le e$, since $16d\le1\le\log B$.

To pay for the powers, put $v=u^{1/4}\ge s^2$. Then $2\sqrt u\log u=8v^2\log v\le8v^3$. The inequality $8Bs\le\delta v$, from $\delta s\ge64B$, implies $8Bv^3\le\delta u/s\le M(u)/s$. The hypothesis and the prime-power estimate therefore give $|\phi T(u)-M(u)|\le(\rho+1/s)M(u)$ throughout the closed interval.

Finally $M(Y)/\log Y\le Y$ and $|E(Y)|\le3Y$. At the upper endpoint

$$
M(X)/\log X\ge\delta s^{16}/(16\log s)\ge 8s^{14},
$$

using $\log s\le s$ and $\delta s\ge64B\ge192>128$. The main-term integral is nonnegative, so $E(X)\ge8s^{14}-4s^8\ge4s^{10}>0$. In the partial-summation bound, the bracket is at most $E(X)+5s^8\le3E(X)$. To restore the cumulative count, add the cost at $Y$, bounded by $BN(Y)+3Y\le(B+3)s^8\le s^9\le E(X)/s$. Here $0\le N(Y)\le Y$ and $B+3\le s$. The final error is at most $(3\rho+4/s)E(X)\le(3C+4)eE(X)$, as asserted.

**A symbolic error budget.** Take $B=3$, $\phi=2$, $\theta=1$, $\beta=7/8$, $c_S=c_2=C=1$ and $c_3=1/8$. This gives $c=1$, $\delta=1/27\le1/8$, $d=1/16$, and $c'_2=1104$. At $s=3^{69}$ and $X=s^{16}$, the output threshold is attained, $\delta s=3^{66}\ge192$, and $Y=3^{552}\ge3$. If the weighted hypothesis is supplied, then $e=\exp(-69)+\exp(-\sqrt{69\log 3})$ and $1/s=3^{-69}\le\exp(-69)$. The interval costs $3e+3\cdot3^{-69}$ in relative units and the lower endpoint adds at most $3^{-69}$, giving a total at most $7e$. These parameters illustrate the inequalities in the conditional theorem.

**Consumption and reading scope.** In `primesRel_holds`, choose the common width $c_1=\min(1/8,a,a')$ from the positive widths $a,a'$ of the exceptional-zero and weighted-count inputs. The exceptional-zero input supplies uniqueness and the separation constant $c_S$ for $c_S/(M^2\log M)\le1-\beta$ at modulus $M\ge3$. For a reduced class $b$, the exceptional character has square one on the unit $b$, hence its integer value $\theta$ is $\pm1$. The supplied $\beta\ge7/8$ and $\log M\le M$ give the exceptional branch of the proposition. The alternative in `ExcData` supplies $\theta=0$ when no exceptional zero exists. The single specialization of the proposition is $B=M$, $\phi=\varphi(M)$, $P(n)=(n\equiv b\pmod M)$, with the same $\theta,\beta$ as in `ExcData`. Under this substitution $\Psi$ is `psiAP`, and the returned $c'_2,d,C'$ fill the threshold, decay and multiplier of the counting field of `PrimesRel`. The uniqueness and stronger separation fields come directly from the exceptional-zero input.

**Source map.** The archive is A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The following ranges identify the local reading.

- `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PrimeCountRelativeErrorOfPsiRelativeError.lean:10–114` gives the weights, calculus and Abel identity. In that file lines 116–156 give the interval estimate and filtered power bound, lines 158–301 give the main-term and endpoint estimates, and lines 309–388 give the uniform constants and sign cases.
- `src/Formalism/GL3MeanSquares/SmoothedRemainderRealIntegralFormula.lean:105–107` defines the main term. Mathlib's `integrableOn_mul_sum_Icc` and `sum_mul_eq_sub_sub_integral_mul` use constant sums on unit subintervals and telescoping. Its elementary `Chebyshev.psi_sub_theta_le` groups by prime-power exponent and uses the primorial bound. [Mathlib/NumberTheory/AbelSummation.lean:58–172](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/AbelSummation.lean#L58-L172) · [Mathlib/NumberTheory/Chebyshev.lean:381–442](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Chebyshev.lean#L381-L442) · [Mathlib/NumberTheory/Primorial.lean:122–145](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Primorial.lean#L122-L145) · [Mathlib/NumberTheory/Chebyshev.lean:494–496](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Chebyshev.lean#L494-L496)
- `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PrimeCountRelativeErrorOfPsiRelativeErrorStatement.lean:8–9` exports the proposition. `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PrimesInProgressionsRelativeError.lean:11–51` passes it the progression data. `src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ZerosDisc.lean:24–43` gives the three fields and their hypotheses.
- The weighted input `PsiRel.psiAP_relative` in `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ChebyshevPsiProgressionRelativeError.lean:294` and the exceptional-zero input `GlobalTheory.ExceptionalPair.main` in `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExceptionalDirichletZeroUniqueZeroFreeRegion.lean:47` are inputs to this reading. [§17.4.28](#p13-exceptional-pair-uniform-region) reads the exceptional-pair assembly and names its deeper suppliers.

Chebyshev's *Mémoire sur les nombres premiers* defines the logarithm-weighted prime sum and accounts for higher prime powers by comparing coefficients of $\log p$ in a factorial identity. This is a historical antecedent of the elementary prime-power accounting above. [Chebyshev (1852), pp. 369–370](https://www.numdam.org/item/JMPA_1852_1_17__366_0.pdf#page=5)

### 17.4.8 Short-norm primes from the principal ray class

**Motivation.** The host construction needs two large rational primes $g_0,g_1$, each equipped with an integral element of the host's quadratic subfield. Its product with its conjugate must equal the corresponding prime, and it must reduce to $1$ at the host modulus. The archimedean norm equation and the residue constraint are simultaneous conditions on a generator. The supply comes from counting ideals in the principal ray class, then passing from weighted ideals to distinct rational primes.

**Examples.** Take $d=107$ and $M=5$. The tuple $(A,B,p)=(57,5,1481)$ satisfies all three conditions. We have $57^2+107\cdot25=5924=4\cdot1481$, $5\mid5$, and $10\mid50$. With $s=\sqrt{-107}$ and $\omega=(1+s)/2$, its element is $26+5\omega=1+5(5+\omega)$. By contrast, $(39,5,1049)$ has $39^2+107\cdot25=4196=4\cdot1049$ and $5\mid5$, but $10$ does not divide $32$. The element $17+5\omega$ reduces to $2$. Since $1049\equiv4\pmod5$, no generator of norm $1049$ can reduce to $1$ modulo $5$ because taking the norm of such a residue would give $1$ modulo $5$. To certify primality by trial division, test $107$ against $2,3,5,7$, $1049$ against the primes up to $31$, and $1481$ against the primes up to $37$.

**Definitions and the norm lemma [Lean, read].** Let $d$ be prime with $d\equiv3\pmod4$, $K=\mathbb Q(s)$ with $s^2=-d$, and $\mathfrak m=M\mathcal O_K$. The integral basis is $1,\omega$ with $\omega=(1+s)/2$. The archive's predicate $\operatorname{NormOne}(d,M,p)$ says there are integers $A,B$ with $A^2+dB^2=4p$, $M\mid B$, and $2M\mid A-2-B$. In that basis, $\pi=(A+Bs)/2=(A-B)/2+B\omega$. The equation gives $A\equiv B\pmod2$. The two divisibilities say exactly that $\pi=1+M(v+u\omega)$ for integers $u,v$. Its conjugate product is $p$. For prime $p$, multiplication by $\pi$ has determinant $p$ on the integral lattice, so the quotient by $(\pi)$ has $p$ elements and is a field. Thus $\pi$ and its conjugate each generate a prime ideal. Their product is $(p)$, with equality of the two ideals possible at ramified primes.

The Lean lemma allows an ambient number field $E$ and a rational automorphism $c$ with $c(s)=-s$. The witness lies in $\mathcal O_E\cap\mathbb Q(s)$ and satisfies $\pi c(\pi)=p$, a quadratic conjugate product even when $E$ has higher degree. The forward proof uses the monic equation $\omega^2-\omega+(d+1)/4=0$ and constructs $1+M(v+u\omega)$. For the reverse implication, write $\pi-1=My$ and, for $M>0$, divide in the quadratic subfield to see that $y=a+bs$ lies there. Its trace $t=2a$ and norm $n=a^2+db^2$ are rational algebraic integers. The rational number $k=d(2b)$ has square $d(4n-t^2)$, so it is integral, and primality of $d$ yields $d\mid k$. Put $u=k/d=2b$. Reducing $t^2+du^2=4n$ modulo $2$ gives $2\mid t-u$. Now $A=2+Mt$, $B=Mu$ give both divisibilities and the norm equation. At $M=0$ the congruence forces $\pi=1$, and Lean uses $p=1$, $A=2$, $B=0$. The host specialization identifies the sign of conjugation by the complex embedding that sends its distinguished square root to $i\sqrt d$.

The finite ray class group is the group of fractional ideals prime to $\mathfrak m$ modulo principal ideals with a generator congruent to $1$ at the primes of $\mathfrak m$. There is no real-place sign condition. The archive's `rayI` is generated by the primes away from $\mathfrak m$ and `rayP` by principal ideals of integral elements reducing to $1$. Its `rayPrimes` selects nonzero prime ideals away from $\mathfrak m$ with norm at most the given bound and fractional ideal in `rayP`. The actual producer works with `RayData` and norm fibres of the quotient. In this presentation a nonzero integral ideal $I$ prime to $\mathfrak m$ has identity class exactly when $(a)I=(b)$ for nonzero integral $a,b$ both congruent to $1$. Indeed $(b)\subseteq(a)$ gives $b=a\pi$ with $\pi$ integral. Cancelling $(a)$ gives $I=(\pi)$, and $\pi-1=(b-1)-\pi(a-1)\in\mathfrak m$. The converse uses $a=1$. See the full [integral multiplier and projection argument](#1749-the-finite-character-projection-onto-the-principal-ray). This also explains how products and inverses in `rayP` can describe an integral ray-principal ideal. [Milne, *Class Field Theory*, v4.03, Chapter V, §1, pp. 149–150, Definition 1.3 and Proposition 1.6](https://www.jmilne.org/math/CourseNotes/CFT.pdf).

All archive references use A2 (`lean.tar.gz`, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc` throughout this subsection). The source declarations are `src/Development/AbelianVarietyTheory/Definitions/Foundations/RayPrimes.lean:26–46`, `src/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonemptyRayDataOfNeZero.lean:194–211,238–252`, and `src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormOneIffOfSqrt.lean:12–138`.

**Proposition (conditional short-norm supply) [Lean, read].** Use the ray-family construction and analytic estimates specified below. There exist absolute positive real constants $a,c,c'$ such that for every prime $d\ge100$ with $d\equiv3\pmod4$, every natural $M\ge3$, and all reals $X\ge1$ and $h\le1$ with
$\log Q\le c\sqrt{\log X}$ and $\exp(-c\sqrt{\log X})\le h$, where $Q=4dM^2$, the number $P$ of rational primes $X<p\le X(1+h)$ satisfying $\operatorname{NormOne}(d,M,p)$ obeys $P\ge c'hX/(Q^a\log X)$. All three constants precede $d,M,X,h$ in the quantifiers. The logarithm condition forces $\log X>0$. The archive supplies the named inputs and packages the result as `ShortNorm`. The proof here is conditional on the stated inputs.

**Proof, ray coefficients.** Write $G$ for the ray class group additively, so $0$ is its identity. For $g\in G$, let $a_g(n)$ count nonzero integral ideals prime to $\mathfrak m$ with norm $n$ in class $g$. Define $\lambda_g(n)$ by summing the ideal von Mangoldt weight over that same fibre. The weight of $\mathfrak p^k$, $k\ge1$, is $\log N \mathfrak p$ and every other ideal has weight zero. At a fixed rational norm $n$, the radicals of the contributing ideals are distinct because powers of the same prime ideal have strictly increasing norm. If there is a contributor, $n$ is a power of a rational prime $\ell$, all those radicals divide $(\ell)$, and they are pairwise coprime. Their product divides $(\ell)$, whose norm is $\ell^2$. Taking logs gives $\sum_g\lambda_g(n)\le2\Lambda(n)$, using the disjointness of class fibres. If $\lambda_0(p)\ne0$ for prime $p$, a norm-$p$ ideal lies in the identity class. The cancellation argument above produces $\pi\equiv1\pmod{\mathfrak m}$, and the integral basis calculation gives $\operatorname{NormOne}(d,M,p)$. The producer uses this implication to restrict the support at rational primes.

The constructor `exists_lFam_ray` takes the imaginary quadratic field of discriminant $-d$ and sets the family parameter to $Q$ and the ideal counting density to $\kappa=2\pi/(\sqrt d\,M^2)$. The ray class bound $|G|\le h_K M^2$, with $h_K\le4d$, gives $|G|\le Q$. The numerical bounds $Q\ge4$ and $1/Q\le\kappa\le4$ follow from $d\ge100$ and $M\ge3$. At norm zero all ideal counts vanish. At norm one only the unit ideal occurs, in class $0$. The constructor inserts the ideal count with error at most $10\sqrt y$ from $\kappa y$ and the theta sum with error at most $Q^{10}t$ from $\kappa/t$ for $0<t\le1$. The proof obtains these by grouping the shifted binary quadratic form by its positive integral norm values. The determinant factor is $\alpha\gamma=dM^4/4$, so $\pi/\sqrt{\alpha\gamma}=\kappa$. It also inserts the ideal-divisor convolution for $a_g(n)\log n$ and the real-character convolution inequalities in `LFam.sq`. For the latter a character squaring to $1$ takes only $\pm1$, and its real part is multiplicative.

Source declarations appear in `src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/LamIdealOfNotPrimePow.lean:12–69,94–128`, `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumLamIdealLe.lean:13–170`, `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLFamRay.lean:21–128`, `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLFamRayStatement.lean:8–9`, and `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayCountThetaFibreCount.lean:11–121`.

**Proof, the weighted short interval.** For each character $\chi$ of $G$ let $\psi_\chi(u)=\sum_{1\le n\le u}\sum_g\chi(g)\lambda_g(n)$. The analytic inputs give a common zero-free region, with at most one simple exceptional zero $\beta$ in the family, real and belonging to a character squaring to $1$. In detail, `zeros` takes the minimum of the two region constants and $1/20$, with region measured using $\log(Q(|\operatorname{Im}s|+2))$. That logarithm is at least $1$, so zeros in the region have real part at least $3/4$. The first region theorem excludes the other characters and nonreal zeros, the uniqueness supplier permits at most one character-zero pair, and the real-zero bound gives $1-\beta\ge\delta=c_9/Q^b$ with $b>0$, $0<c_9\le1$. The finite exceptional set for each character is empty or a singleton. For each member of the family the explicit-formula input bounds $\psi_\chi(u)-\mathbf{1}_{\chi=1}u+\sum_\beta u^\beta/\beta$ in absolute value by $C u\exp(-c_7\sqrt{\log u})$ when $u\ge2$ and $\log Q\le\sqrt{\log u}$. Here the sum is over that character's exceptional set. These estimates concern the archive's normalized functions `LFam.F` and coefficient sums `LFam.psi`.

Set $L=\sqrt{\log X}$ and take $c_0=\min(1,c_7/(2(b+2)),c_7c_9/(24C))$. Under the two interval hypotheses with $c_0$, $1\le\log Q\le c_0L$ and $Y=X(1+h)\in[X,2X]$. The explicit formula applies at both endpoints. Character orthogonality gives $\sum_\chi\psi_\chi(u)=|G|\sum_{1\le n\le u}\lambda_0(n)$. Summing the errors and subtracting the endpoint formulas costs at most $3QCX\exp(-c_7L)$, since $|G|\le Q$. For an exceptional zero, concavity gives $(Y^\beta-X^\beta)/\beta\le hX^\beta$. Also $X^\beta\le X\exp(-\delta)\le X(1-\delta/2)$, using $\log X\ge1$ and $0<\delta\le1$. The same upper bound covers the empty exceptional sum.

To bound the error, $Q^{b+1}\le\exp((b+1)c_0L)$ and $12C\le c_9\exp(c_7L/2)$, the latter by $1\le c_0L$ and $\exp(v)\ge1+v$. Since $(b+2)c_0\le c_7/2$, multiplication gives $12CQ^{b+1}\exp(-c_7L)\le c_9\exp(-c_0L)\le c_9h$. Thus the endpoint error costs at most $\delta hX/4$, leaving $|G|\sum_{X<n\le Y}\lambda_0(n)\ge\delta hX/4$. The weights are nonnegative, so replacing $|G|$ by $Q$ gives the weighted lower bound $e hX/Q^a$ with $a=b+1$ and $e=c_9/4$.

Source declarations appear in `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrivialClassShortInterval.lean:12–281` and `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrivialClassShortIntervalStatement.lean:8–9`.

**Proof, counting rational primes.** Using $\lambda_0(n)\le2\Lambda(n)$ and its prime support, split the interval sum into prime arguments and all other arguments. The former contribute at most $2P\log Y$. For the latter, enlarge the interval to $(0,Y]$ and use $2(\psi(Y)-\theta(Y))$, where $\psi,\theta$ are the ordinary rational Chebyshev functions. Mathlib supplies $\psi(Y)-\theta(Y)\le C_*\sqrt Y$. Put $D=|C_*|+1$ and $K_*=8D/e$.

Choose $c=\min(c_0,1/(2(1+a)+2+K_*))$. Shrinking $c$ tightens both hypotheses. For $L=\sqrt{\log X}$, the new hypotheses force $L\ge2(1+a)+2+K_*$, since $1\le\log Q\le cL$. In particular $\log X\ge1$, $Q^a\le\exp(aL)$ and $h\ge\exp(-L)$. The inequality $1+v\le e^v$ at $v=L^2/2-(1+a)L$ gives $K_*\le\exp(v)$. Hence $K_*\sqrt X\le hX/Q^a$. Finally $\log Y\le2\log X$ and $\sqrt Y\le2\sqrt X$. The weighted sum is therefore at most $4P\log X+4D\sqrt X$, with $4D\sqrt X\le e hX/(2Q^a)$. Comparing with the lower bound gives $P\ge(e/8)hX/(Q^a\log X)$. This is the archive's $c'=e/8$.

Source declarations appear in `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormPrimesImagQuadShortIntervalLowerBound.lean:10–147`, `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormPrimesImagQuadShortIntervalLowerBoundStatement.lean:8–9`, `src/Development/AutomorphicArithmetic/ShortNorms/ShortNorm.lean:8–16`, and `src/Development/AutomorphicArithmetic/ShortNorms/Primes.lean:5`. The elementary Chebyshev bound uses the estimates at the square, cube and fifth roots. [Pinned Mathlib, `Mathlib/NumberTheory/Chebyshev.lean:596–604`](https://github.com/leanprover-community/mathlib4/blob/0df444a/Mathlib/NumberTheory/Chebyshev.lean#L596-L604).

**Host consumption [Lean, read].** The specialization `normPrimesN` fixes $\varepsilon>0$ and obtains one threshold in $x$, before choosing $N,d,Y$. In `ModAt` the host modulus $N$ is positive, $d\mid N$, and $\log N\le3x^{\varepsilon/5}(\log x)^2$. For $t=x^{\varepsilon/5}$ and large $x$, $(\log x)^2\le t$, hence $\log(4dN^2)\le10t^2$. If $\log Y\ge8t^5$, the archive chooses $t$ large enough that $10000,50a,13/c^2\le t$ and $40\exp(-t/20)\le c'$. The third bound gives $c^2\log Y\ge104t^4$, which verifies the modulus condition. Moreover $a\log Q\le t^3/5$, $\log c'\ge-t/20$, and $\log\log Y\le38+\log Y/40$. These bounds imply $a\log Q+\log\log Y\le\log c'+\log Y/10$. Apply the supply with $X=Y$ and $h=1$ to obtain at least $Y^{9/10}$ primes in $(Y,2Y]$.

The pair selector takes $Y=(k\exp(x^\varepsilon))^8$, $k\ge1$, and $1\le r\le x^5$. Writing $m=\lceil16/\varepsilon\rceil$, the Taylor term $x^{m\varepsilon}/m!$ gives $21x^{15}\le\exp(x^\varepsilon)$ eventually, so $20r^3<Y^{3/20}$. The imported `choice_count` [Lean] (`src/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DivLeRpowThreeQuarters.lean:221`) bounds the number of candidates whose $\operatorname{BB}(r,\cdot)$ sets meet the set for a fixed member by $(3r+1)(1+2r^2(Y^{3/4}+1))\le20r^3Y^{3/4}<Y^{9/10}$. If every distinct pair met, this bound would cover the entire candidate set, including the fixed member. Thus two distinct primes with disjoint sets can be selected.

In `levelData` the ranks supply $k=R.k$, $r=R.r$. In `hostOfFieldOf` the actual modulus is $N=H_0.QS\cdot H_0.q\cdot H_0.d$. The bound on $\log N$ there has coefficient $2$, so the call meets the coefficient-$3$ input of `ModAt`. The two norm primes occupy $H.g$ and retain their size interval and disjointness. The congruence consequence gives $g_i\equiv1\pmod N$ for the coprimality and host splitting checks. The host norm lemma gives $\pi_i\in\mathcal O_{H.E}\cap H.K$, $\pi_i H.\mathrm{conj}(\pi_i)=g_i$ and $\pi_i-1\in N\mathcal O_{H.E}$. These are consumed in `HostGood`. The outer `hostOfField` discharges the two supply arguments with `shortNorm` and `smallOne`. The three auxiliary congruence primes use the latter argument described in §17.4.5.

Source declarations appear in `src/Development/AutomorphicArithmetic/ShortNorms/normPrimesN.lean:7–157`, `src/Development/AutomorphicArithmetic/ShortNorms/typePrimesN.lean:9–128`, `src/Development/AutomorphicArithmetic/ShortNorms/levelData.lean:36–77`, `src/Development/AutomorphicArithmetic/ShortNorms/hostOfFieldOf.lean:159–241`, `src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormOneModEqOneAndOfDvd.lean:6–23`, and `src/Development/AutomorphicArithmetic/CharacterBoxes/HostOfField.lean:8–15`.

**Reading boundary.** The norm bridge, ray-family assembly, two-endpoint weighted estimate, conversion to rational primes, and host-scale transfer above are local R3 [Lean, read]. The zero-free region, uniqueness and simplicity, explicit-formula estimate, and polynomial (Siegel-type) exceptional-zero separation enter through `rayClassLFunction_zero_free_region`, `rayClassLFunction_unique_simple_exceptional_zero`, `rayClassFamily_psi_with_exceptional_zero`, and `exists_rayClassLFunction_real_zero_far_from_one`. These enter this proof as named [Lean] inputs. The companion readings of the region, uniqueness and gap are in [§17.4.10](#17410-the-exceptional-zero-in-the-trivial-ray-class-interval), and the endpoint producer is in [§17.4.11](#17411-producing-the-ray-class-endpoint-formula), with their own conditional reading boundaries. The forwarding interfaces begin at line 8 of the following archive paths.

- `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassLFunctionZeroFreeRegionStatement.lean:8`
- `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassLFunctionUniqueSimpleExceptionalZeroStatement.lean:8`
- `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassFamilyPsiWithExceptionalZeroStatement.lean:8`
- `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsRayClassLFunctionRealZeroFarFromOneStatement.lean:8`

The shifted-form parametrization and its two estimates enter through the following [Lean] interfaces. The chapter reads the count and theta assembly in [§17.4.15](#17415-ray-class-size-and-theta-counts-at-a-fixed-modulus) and the fixed-modulus weight and convolution proofs in [§17.4.16](#17416-the-ideal-level-weight-lamray-its-convolution-and-the-real-character-square). The ideal-divisor and real-character convolutions, the class-number bound and the ray-class comparison are also imported here.

- `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassIdealCountEqNcardShiftedBinaryFormStatement.lean:8`
- `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayCountThetaFibreCount.lean:68,75` (calls to the lattice and theta bounds)
- `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteIdealsIn.lean:82` and `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConvRealChar.lean:361`
- `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLFamRay.lean:52–60` (calls to the class-number and ray-class bounds)

The lower bound uses the exceptional term explicitly, and the exponent loss records first its possible proximity to $1$ and then the passage from the sum over characters to one ray class. The factor $\log X$ comes from the separate passage to an unweighted count.

### 17.4.9 The finite character projection onto the principal ray

**Motivation.** A principal prime ideal has a generator for a norm equation. The host requires a generator in a prescribed residue class, so it singles out the identity of a finer class group. The analytic estimates are indexed by characters, while the desired count is indexed by a ray class. Finite Fourier inversion connects these statements. Since the weights include prime powers, the class to test is the class of the power itself.

**Examples.** In $K=\mathbb Q(i)$, Gaussian norm division makes every ideal principal. The ray class of an ideal coprime to a finite modulus is the invertible residue of a generator modulo the four Gaussian unit images. The principal-ideal criterion below proves this description.

1. Take $\mathfrak m=(3)$ with empty infinite part. Since $T^2+1$ has no root modulo 3, the residue ring is the field of nine elements. The residue $1+i$ squares to $-i$ and has fourth power $-1$, hence order eight. The unit images are the subgroup of order four, leaving a ray group of order two generated by $g=[(1+i)]$. The two characters take values $1,-1$ on $g$. The only prime ideal over 2 is $\mathfrak p=(1+i)$, of norm 2. Its weight $\log 2$ averages to zero at norm 2. At norm 4 the ideal $\mathfrak p^2$ has class $g^2=1$, so the average is $\log 2$. Indeed $(1+i)^2=2i$ has the associate $-2\equiv1\pmod3$. The prime over 3 is omitted. The prime over 2 is ramified over $\mathbb Q$ and stays in the sum because it is coprime to $(3)$.
2. Take $\mathfrak m=(5)$. Evaluating $i$ at $2$ and $-2$ identifies the residue ring with $\mathbb F_5\times\mathbb F_5$. The product map $(x,y)\mapsto xy$ on invertible pairs is surjective, with kernel exactly the four unit images $(1,1),(4,4),(2,3),(3,2)$. Thus $G\simeq\mathbb F_5^\times$. The class $g$ of $(1+i)$ maps to $3\cdot4=2$ modulo 5 and generates the group. The characters $\chi_j(g)=i^j$ for $j=0,1,2,3$ contribute $\log 2$ times $1,i,-1,-i$ at norm 2. In particular $\chi_1$ and $\chi_3$ give conjugate terms. To extract the coefficient of $g$, multiply each by $\overline{\chi_j(g)}$ before averaging. All four products then equal $\log 2$. Multiplication by $\chi_j(g)$ gives $\log 2$ times $1,-1,1,-1$ and extracts the coefficient of $g^{-1}$. Both Gaussian examples are within the finite projection's scope. The analytic constructor `exists_lFam_ray` requires $d$ prime, $d\equiv3\pmod4$, $d\ge100$ and $M\ge3$.

**Definition.** Put $\mathcal O=\mathcal O_K$ and $\mathfrak m=M\mathcal O$. Here $K$ is imaginary quadratic and the modulus has empty infinite part. A finite ray character gives a Hecke character with trivial infinite component. The common modulus admits characters whose primitive conductor is a proper divisor. The family parameter $B=4dM^2$ bounds the size of the family and is distinct from both the modulus and the individual conductors. For a general field a modulus may include real places and impose positivity there. An angular character at a complex place need not factor through this finite quotient. [Milne, *Class Field Theory*, v4.03, V §1, pp. 149–150](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

The Lean group starts with the monoid of nonzero integral ideals coprime to $\mathfrak m$. It identifies $I,J$ if $(a)I=(b)J$ for nonzero $a,b\in\mathcal O$ with $a,b\equiv1\pmod{\mathfrak m}$. Relations compose by multiplying the multipliers, which stay congruent to $1$. This integral presentation agrees with the fractional-ideal ray quotient, in which one divides out principal ideals of elements locally congruent to $1$ at all finite places of the modulus (Milne, Proposition 1.6). For the identity criterion, take $J=\mathcal O$. Then $b\in(a)$, so $\pi=b/a\in\mathcal O$, and cancelling $(a)$ gives $I=(\pi)$. Also $\pi-1=(b-1)-\pi(a-1)\in\mathfrak m$. Conversely, a generator $\pi\equiv1$ supplies $a=1,b=\pi$. In particular a principal ideal $(\alpha)$ is ray-trivial exactly when some unit multiple of $\alpha$ is congruent to $1$. Two principal ideals in the coprime monoid have equal ray classes exactly when the generator residues differ by a unit image. In one direction use $(a\alpha)=(b\gamma)$. In the other, make the residues equal by changing one generator by a unit, lift their common inverse to $\beta$, and take the multipliers $\beta\gamma,\beta\alpha$.

For each represented ordinary class $c$ choose a coprime ideal $L_c$ in the inverse class by taking a representative to the power $h_K-1$, where $h_K$ is the ordinary class number. Given $I$ of class $c$, choose a generator $\alpha_I$ of $IL_c$. Its residue is invertible. Multiplying $L_c$ by the ideal of a nonzero lift of that inverse produces an inverse for $[I]$ in the ray quotient. To prove finiteness, choose an integral representative of each ray class and assign it the pair $(c,\alpha_I\bmod\mathfrak m)$. Equal pairs for $I,J$ give a common inverse residue with lift $\beta$. Then $(\beta\alpha_J)I=(\beta\alpha_I)J$ by cancellation of $L_c$, so the pair assignment is injective into a finite set. This is the argument in `RayCl.finite_quot` and `RayCl.exists_inv`. The numerical bound in `card_ray_le` uses the upper estimate $|G|\le h_K\mathrm N(\mathfrak m)$ and $h_K\le4|\operatorname{disc}K|$ from named suppliers. The producer substitutes $\mathrm N(M\mathcal O)=M^2$ and $|\operatorname{disc}K|=d$.

**Lemma (finite weighted ray projection) [Lean, read].** Define, for $u\ge0$,
$$
\psi_\chi(u)=
\sum_{\substack{\mathfrak p\nmid\mathfrak m,\ k\ge1\\
                 (\mathrm N\mathfrak p)^k\le u}}
   \chi([\mathfrak p]^k)\log\mathrm N\mathfrak p ,
$$
where $\mathfrak p$ denotes a nonzero prime ideal. Let $S_1(X,Y)$ sum $\log\mathrm N\mathfrak p$ over the same powers with $X<(\mathrm N\mathfrak p)^k\le Y$ and $[\mathfrak p]^k=1$. For $0\le X\le Y$,
$$
 S_1(X,Y)=\frac{1}{|G|}\sum_{\chi\in\widehat G}
                    \bigl(\psi_\chi(Y)-\psi_\chi(X)\bigr).
$$

**Proof.** All character values are roots of unity by finiteness of $G$. In a decomposition into cyclic factors, a factor of order $m$ offers $m$ choices for the value of its generator. The choices extend independently, so $|\widehat G|=|G|$. For $g\ne1$, a nonzero coordinate of $g$ is detected by a primitive root character on its cyclic factor. Thus there is an $\eta$ with $\eta(g)\ne1$. Translation $\chi\mapsto\eta\chi$ multiplies the sum of $\chi(g)$ over the dual by $\eta(g)$ and also preserves it. Hence this sum vanishes for $g\ne1$ and equals $|G|$ at $g=1$.

The pinned Mathlib proof obtains the lower cardinal bound by injecting the group into the character group using cyclic factors. The upper bound follows from linear independence in the function space of dimension $|G|$. Indeed, the normalized inner product of two distinct characters is the average of their quotient character, which vanishes by translation on the group. Equality of dimensions gives `complexBasis`. Expanding the function supported at a specified nonzero element in this basis proves separation: if all characters agreed there with their values at $0$, the expanded function would also agree at those points. Evaluation at $g$ is a character on the dual by `doubleDualEmb`, trivial exactly at the group identity. The proof of `sum_apply_eq_ite` uses `sum_eq_ite` on that evaluation character. The trivial branch sums ones. In the other branch, translation by a character whose value at $g$ differs from $1$ proves vanishing.

The fibre `idealsIn D g n` consists of nonzero ideals coprime to $\mathfrak m$ of absolute norm $n$ and class $g$. Fixed-norm finiteness gives a finite fibre. The weight `lamIdeal` on $I=\mathfrak p^k$ for $k\ge1$ is $\log\mathrm N(\sqrt I)=\log\mathrm N\mathfrak p$, and is zero off these powers. Denote the fibre sum `lamRay` by $\lambda_g(n)$. The class homomorphism gives $[\mathfrak p^k]=[\mathfrak p]^k$, so the character sum at fixed norm weights every such power by $\chi(g)$. The family uses the additive copy of $G$. Thus `lam 0 n` is $\lambda_1(n)$ in multiplicative notation, and `χ = 1` means the constant-one character. The definition of `lamChi` uses $\chi(g)$ in this direction. The two finite sum interchanges in `ShortInt.sum_psi` give
$$
\sum_\chi\psi_\chi(u)
=\sum_{1\le n\le\lfloor u\rfloor}\sum_{g\in G}
  \lambda_g(n)\sum_\chi\chi(g)
=|G|\sum_{1\le n\le\lfloor u\rfloor}\lambda_1(n).
$$
This is an equality in $\mathbb C$ with real right-hand side. Subtract at $X,Y$ and divide by $|G|$. The floor cutoffs give exactly the half-open interval in the lemma.

**Remarks.** For a general target class $a$, use $\overline{\chi(a)}$ because $\overline{\chi(a)}\chi(g)=\chi(a^{-1}g)$. For $a=1$ the multiplier is $1$. The weights are real, which gives $\psi_{\overline\chi}=\overline{\psi_\chi}$ at real endpoints. Conjugate pairs can be grouped as twice a real part. The formal sum runs over the full dual. Its support omits every prime dividing the common modulus, including primes ramified for any character in the family and primes whose Euler factors an individual primitive character would retain. In Lean `rcl` returns $1$ as a default outside the coprime nonzero domain. The explicit conditions in `idealsIn` keep this default out of the count. Field ramification is a separate condition, as the Gaussian example at 2 shows. In the host application $d\mid M$, so the prime over the discriminant prime $d$ is among those omitted.

For the error assembly, write the per-character analytic input at an endpoint as
$$
\psi_\chi(u)=\mathbf 1_{\chi=1}u-
 \sum_{\beta\in Z_\chi}\frac{u^\beta}{\beta}+e_\chi(u),
 \qquad |e_\chi(u)|\le E(u).
$$
Summing yields
$$
\left|\,|G|S_1(0,u)-u+
  \sum_\chi\sum_{\beta\in Z_\chi}\frac{u^\beta}{\beta}\,\right|
 \le |\widehat G| E(u)=|G|E(u)\le B E(u).
$$
The trivial-character term occurs once. The proof of `sum_est` uses the real-to-complex power identity at $u\ge0$ so the real expression inside the absolute value equals the complex sum of errors after coercion. The triangle inequality then bounds that sum without cancellation. The two calls use $u=X$ and $u=Y=X(1+h)$, with bounds $CX\exp(-c_7\sqrt{\log X})$ and $2CX\exp(-c_7\sqrt{\log X})$. Adding these costs gives the endpoint difference error for $|G|S_1(X,Y)$ before division by $|G|$. The finite identity is exact for every interval. Estimates as the endpoints grow require the analytic inputs below.

For $d=107$ the short-norm example uses $M=5$. In the basis $1,\omega$, with $\omega=(1+\sqrt{-107})/2$, the generator $26+5\omega$ of norm $1481$ has residue $1$. The generator $17+5\omega$ of norm $1049$ has residue $2$ and gives an ordinary principal prime ideal. All units here are $\pm1$, since norm $1$ forces the $\sqrt{-107}$ coefficient to vanish in the equation $A^2+107B^2=4$. Neither associate of $17+5\omega$ has residue $1$ modulo 5. Indeed $1049\equiv4\pmod5$ rules out a ray-trivial ideal of that norm. At the actual host call specialized to $d=107$, the modulus is $M=N=H_0.\mathrm{QS}\,H_0.q\,107$. The illustrative modulus $5$ tests the same distinction with smaller arithmetic. The ordinary principal ideal generated by $17+5\omega$ also fails the actual ray condition whenever this ideal is coprime to $N$, because the coefficient of $\omega$ in either associate is $\pm5$ and $107\mid N$. For the host congruence, writing $\pi=a+b\omega$ gives $a\equiv1$ and $b\equiv0\pmod N$. With $A=2a+b$ and $B'=b$ this gives $N\mid B'$ and $2N\mid A-2-B'$, the two congruences in `NormOne d N p` together with $A^2+d(B')^2=4p$. At rational prime norm $p$, any contributing power has exponent $1$ and prime ideal norm $p$. This is the coefficient-level witness consumed by the host.

**Lean production map.** Archive A2, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The prefix for the first four rows is `src/Development/AbelianVarietyTheory/`. Mathlib uses the manifest revision `0df444a360eaa60ab8c11dca51a86af692955474`.

| Producer and proof location | Arguments supplied to the consumer |
|---|---|
| `Definitions/AutomorphicMembership/NonemptyRayDataOfNeZero.lean:13–139,155–211,229–252` [Lean, read] for the finite quotient and the identity relation | `rayData K M hM0` builds the finite group and class map. `D.cls_eq_one_iff hc h0` gives the two multipliers to the prime-norm witness proof. |
| `Definitions/GlobalTwisting/LamIdealOfNotPrimePow.lean:12–40,48–69,94–109` and `Proofs/GlobalInterpolation/SumLamIdealLe.lean:113–170` [Lean, read] for the norm fibre and witness step | `lamRay D g.toMul n` becomes `𝓕.lam g n`. For `lam 0 p` the witness proof cancels the principal multiplier and calls `normOne_span hgen hnorm hπ`. |
| `Proofs/GlobalInterpolation/ExistsLFamRay.lean:50–63,73–128` [Lean, read] for the family assembly | The producer takes `d M hd hd4 hd100 hM`, obtains $K,\omega$, uses `D.fin` on `Additive D.G`, and sets $B=4dM^2$. The `count` and `theta` fields use `rayCountTheta … D`, `conv` uses `aRay_mul_log … D` and `sq` uses `RaySq.conv_real_char` with $g\mapsto\operatorname{Re}\chi(g)$ under $\chi^2=1$. These suppliers, the imaginary-quadratic field construction, and the ray and ordinary class-number bounds enter at their stated interfaces. |
| `Proofs/GlobalInterpolation/TrivialClassShortInterval.lean:103–113,144–164,218–220,249–267` [Lean, read] for the projection and error assembly | `sum_psi 𝓕 u` applies the dual identity at each `g : 𝓕.G`. `sum_est 𝓕 Z u E hu hE` takes a bound at every character and uses the cardinal identity. The caller instantiates it at $X,X(1+h)$. |
| Mathlib `Mathlib/Algebra/Group/AddChar.lean:314–336`, `Mathlib/Analysis/Fourier/FiniteAbelian/Orthogonality.lean:35–39,45–86` and `Mathlib/Analysis/Fourier/FiniteAbelian/PontryaginDuality.lean:45–109,124–156,163–171,188–190` [Lean, read] for the finite dual argument | `AddChar.sum_apply_eq_ite g` supplies the identity-class selector multiplied by $|G|$. `AddChar.card_eq` supplies the number of errors. |
| `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLFamRayStatement.lean:8–9`, `TrivialClassShortIntervalStatement.lean:8–9` and `NormPrimesImagQuadShortIntervalLowerBound.lean:99–114` in the same directory | The last consumes `exists_lam_zero_sum_shortInterval_ge` and calls `exists_lFam_normOne_of_mod_four_eq_three d M hd hd4 hd100 hM`. The resulting `hN` takes rational primes and nonzero projected coefficients. |
| `src/Development/AutomorphicArithmetic/ShortNorms/Primes.lean:5`, `normPrimesN.lean:108–113,119–122,154–157`, `typePrimesN.lean:78–93`, `levelData.lean:36–54` and `hostOfFieldOf.lean:183–197` in the same directory | `levelData` receives `N = H0.QS * H0.q * H0.d` and `d = H0.d`. The arguments pass through `typePrimesN` to `normPrimesN`. There `hmain d N Y 1 …` instantiates the short-norm input at modulus $N$ on $(Y,2Y]$. |

The four deep inputs remain [Lean] at statement level. They are `rayClassLFunction_zero_free_region`, `rayClassLFunction_unique_simple_exceptional_zero`, `exists_rayClassLFunction_real_zero_far_from_one` and `rayClassFamily_psi_with_exceptional_zero`. Their declarations are on line 8 of `RayClassLFunctionZeroFreeRegionStatement.lean`, `RayClassLFunctionUniqueSimpleExceptionalZeroStatement.lean`, `ExistsRayClassLFunctionRealZeroFarFromOneStatement.lean` and `RayClassFamilyPsiWithExceptionalZeroStatement.lean` respectively, in `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/`. These interfaces use the family's regularized `LFam.F` for the zeros. See [§17.4.10](#17410-the-exceptional-zero-in-the-trivial-ray-class-interval) and [§17.4.11](#17411-producing-the-ray-class-endpoint-formula) for the separate proof readings and their named analytic dependencies.

#### Conditional dependencies for the two host primes

The diagram follows one quadratic field and one modulus. Fix the admitted data `R,H0` and pair and window hypotheses of `hostOfFieldOf`. Put $d=H_0.d$, $N=H_0.QS\cdot H_0.q\cdot d$ and $Y=(R.k\exp(x^\varepsilon))^8$. In the ray-family constructor take $K=\mathbb Q(\sqrt{-d})$, $M=N$, and $B=4dN^2$. The host norm lemma identifies the quadratic norm equation in the distinguished subfield of the resulting host.

```text
same RayData K N
   ├─ §17.4.15 class counts and theta fields
   └─ §17.4.16 ideal weights, convolution and real-character square
                  │
            exists_lFam_ray
                  ├─ §§17.4.12–14 local formula, continuation and Euler identity
                  │     └─ §§17.4.10–11 zero region, uniqueness, gap and endpoint errors
                  └─ §17.4.9 sum_psi and sum_est on the full dual
                               │ join at X and X(1+h)
                         §17.4.10 weighted lower bound for lam 0
                               │ prime support and rational prime-power cost
                         §17.4.8 ShortNorm at (d,N,Y,1)
                               │ normPrimesN: at least Y^(9/10) in (Y,2Y]
                         typePrimesN with choice_count: g₀,g₁ with disjoint BB sets
                               │ levelData, then normOne_iff_host
                         HostGood: the two conjugate products and congruences
```

| Dependency | Condition carried into the conclusion |
|---|---|
| [Finite projection](#1749-the-finite-character-projection-onto-the-principal-ray) | All norm fibres and all characters use the same $D$. The projection selects the class of the ideal power. At an endpoint the principal term occurs once and an exceptional zero contributes with a minus sign. |
| [Exceptional-zero budget](#17410-the-exceptional-zero-in-the-trivial-ray-class-interval) and [endpoint formula](#17411-producing-the-ray-class-endpoint-formula) | The two errors use the same uniform constants. The possible exceptional pair is unique within the family. Its power separation leaves a positive main term after the deduction. |
| [Short-norm transfer](#1748-short-norm-primes-from-the-principal-ray-class) | The weighted route uses $M\ge3$ and the bound $2(\psi-\theta)$ for rational nonprime arguments. The host call has $h=1$, $d\mid N$, and the stated uniform scale threshold. The resulting witnesses satisfy $\pi_iH.\mathrm{conj}(\pi_i)=g_i$ and $\pi_i-1\in N\mathcal O_{H.E}$. |
| [Progression deweighting](#1747-from-the-von-mangoldt-sum-to-the-prime-count) and [small-prime supply](#1745-from-congruence-primes-to-a-usable-host-field-scale) | The separate rational progression route uses `pi_rel_of_psi_rel` and yields the three auxiliary primes through `SmallOne`. The ray route uses the short-interval counting step of §17.4.8. |
| [Bernoulli selection](#1746-bernoulli-selection-of-the-top-places) and [thick indices](#host-scale-balancing) | `hostOfFieldOf` obtains $T_2$ through `hof_thick` and applies `topsChoiceH` to the host data assembled with the supplied primes. The two steps give `NoRel` and the `TT` bounds, `Shares`, and `BadOK`, respectively. |

[Source map and reading boundaries](../sources/SOURCES.md#p13-host-prime-supply)

### 17.4.10 The exceptional zero in the trivial ray-class interval

The weighted interval estimate starts with a pole contribution of size $Y-X$. A simple real zero at $\beta$ contributes an interval term with the opposite sign. As $\beta$ approaches $1$, that term approaches $Y-X$ itself. The two questions for the lower bound are therefore how many such terms occur across the ray characters and how much of the pole contribution survives.

**Worked models. [Expository]** The following calculations use exact endpoint terms with optional remainder bounds. They specify the pole and zero contributions algebraically.

1. Take four characters, no exceptional zero and endpoints $X=100$, $Y=125$. Only the principal character has a main term. Its endpoint difference is $125-100=25$, so the normalized main term is $25/4$. If the two endpoint remainders have aggregate absolute bounds $1$ and $2$ before normalization, the normalized lower bound is $(25-1-2)/4=11/2$.
2. Let $m\ge 2$ be an integer and name the model zero $\beta=1-1/m$. Set $a=2m$, $X=a^m$ and $Y=(a+1)^m$. Then $Y/X=(1+1/a)^m\le e^{1/2}<2$. Suppose a two-character model assigns the zero to its nonprincipal character. The principal difference is $(a+1)^m-a^m$. The nonprincipal endpoints are $-m a^{m-1}/(m-1)$ and $-m(a+1)^{m-1}/(m-1)$, so their difference is $-m((a+1)^{m-1}-a^{m-1})/(m-1)$. For instance $m=4$ gives $X=4096$, $Y=6561$, and the endpoint magnitudes are $2048/3$ and $972$. The deduction is $868/3$ and the normalized remainder is $(2465-868/3)/2=6527/6$. Assigning the sole zero to the principal character puts both contributions in that character and gives the same normalized remainder. For the general model, the strip and gap conditions are exactly $c_9/B^A\le 1/m\le c_0/\ell(0)$, to be imposed if the model is used with those hypotheses. The numerical specialization illustrates the endpoint algebra.
3. To test omission of the deduction, take a two-character model, $X=4$, $Y=5$, $\beta=999/1000$, and zero remainder. Since $5<2^{1000}$, every $t\in[4,5]$ satisfies $1/2<t^{-1/1000}<1$. Thus $1/2<(5^\beta-4^\beta)/\beta<1$ by integration. The normalized interval value lies strictly between $0$ and $1/4$. Dropping the zero would predict a lower bound of $1/2$ with zero error, and even allowing an error of $1/4$ in the unnormalized sum would predict $3/8$. Both bounds fail in this exact model. This is a counterexample to dropping a term in the budget, with no assertion of a zero of an actual $L$-function.

**The family and its zeros. [Lean, read]** The input is the family constructed by `exists_lFam_ray` for a prime $d\ge100$ with $d\equiv3\pmod4$ and an integer $M\ge3$. Its field is $K=\mathbb Q(\sqrt{-d})$, its group $G$ is the ray class group for $(M)$ written additively, and its parameters are $B=4dM^2$ and $\kappa=2\pi/(\sqrt d\,M^2)$. The coefficient $a(g,n)$ counts ideals in the norm fiber, and $\lambda(g,n)$ carries the prime-power weight. The real-character convolution condition in the family comes from `conv_real_char`. The consumer specializes to this one family through `exists_lFam_normOne_of_mod_four_eq_three` and `exists_lam_zero_sum_shortInterval_ge`. In particular, all characters share $B$, including characters induced from smaller conductors.

Write $L_\chi(s)$ for the series of the character-weighted coefficients $a_\chi(n)$ and $D_\chi(s)$ for the series of the weights $\lambda_\chi(n)$. The regularized analytic function $F_\chi$ agrees on $\Re s>1$ with $(s-1)L_1(s)$ for the principal character and with $L_\chi(s)$ otherwise. It is analytic for $\Re s>1/2$, and the supplied Euler logarithmic derivative identity gives
$D_\chi(s)={\bf1}_{\chi=1}/(s-1)-F_\chi'(s)/F_\chi(s)$ for $\Re s>1$. Write $\ell(t)=\log(B(|t|+2))$, so $\ell(t)>2$. A real character satisfies $\chi^2=1$, which includes the principal character.

For $0<c_0\le1/20$, `ExcZ` specifies a set $Z_\chi$ of cardinality at most one. Each member is a real zero $\beta$ of $F_\chi$ with $1-c_0/\ell(0)\le\beta<1$ and $F_\chi'(\beta)\ne0$. Every complex zero in the closed region $\Re s\ge1-c_0/\ell(\Im s)$ must equal a member of $Z_\chi$. The definition is per character. The proof below is what makes the total number of pairs $(\chi,\beta)$ at most one.

**Lemma 1 (zero-free region and uniqueness from the local formula). [Lean, read]** Assume the archive's continuation, conjugation, Euler logarithmic derivative and local logarithmic derivative inputs. There are uniform $c_4,c_5>0$. A zero with real part at least $3/4$ and with either $\chi^2\ne1$ or nonzero imaginary part has real part strictly less than $1-c_4/\ell(\Im s)$. Among real characters there is at most one pair $(\chi,\beta)$ with $F_\chi(\beta)=0$, $\beta\ge3/4$ and $\beta\ge1-c_5/\ell(0)$, and its zero is simple.

*Proof.* The Euler identity supplies nonvanishing for $\Re s>1$. The local formula gives a finite zero sum over the disk of radius $3/5$ and an error in norm at most $C\ell(t)$ for $F_\chi'/F_\chi$ within radius $1/2$ of the same center, away from zeros. At $s=1+a+it$, $0<a\le1/2$, it bounds $\Re D_\chi(s)$ above by the principal pole term $a/(a^2+t^2)$ when $\chi=1$, plus $C\ell(t)$, minus the real parts of $1/(s-\rho)$ for any selected distinct zeros in the disk of radius $3/5$ about $5/4+it$. Each real part is nonnegative because $\Re\rho\le1$. The full formula weights it by the analytic order. We keep those orders for the real uniqueness argument. Analyticity and nonvanishing somewhere in the connected half-plane make each order finite.

The coefficient positivity used with this bound follows by writing the real part of the absolutely convergent series as a sum with weights $\lambda(g,n)n^{-\sigma}\ge0$. For $z=\chi(g)n^{-it}$, the polynomial $3+4\Re z+\Re(z^2)=2(1+\Re z)^2$ is nonnegative. Consequently $3D_1(\sigma)+4\Re D_\chi(\sigma+it)+\Re D_{\chi^2}(\sigma+2it)\ge0$. At real $\sigma>1$ the weights $1$, $1+\chi(g)$ and $(1+\chi(g))(1+\psi(g))$ likewise give nonnegative sums for real characters $\chi,\psi$.

Consider a zero $1-\delta+i\gamma$ with $0\le\delta\le\epsilon\le1/400$, $\epsilon>0$, in one of the cases to be excluded. If $\chi^2=1$ and $|\gamma|<30\epsilon$, then $\gamma\ne0$ and conjugation supplies the distinct zero $1-\delta-i\gamma$. Evaluate at $1+60\epsilon$. Both zeros are in the disk at height zero, by $1/4+\delta+|\gamma|<3/5$. Their contribution is at least $120/(4621\epsilon)$, since the numerator is at least $60\epsilon$ and the denominator is at most $(61^2+30^2)\epsilon^2=4621\epsilon^2$. For the principal character use positivity of $D_1$ directly. For a nonprincipal real character use positivity of $D_1+D_\chi$. Either way the pole and error allow at most $1/(60\epsilon)+2C\ell(0)$.

In the other case apply the trigonometric inequality at $\sigma=1+6\epsilon$, $t=\gamma$. The selected zero at height $\gamma$ lies within $1/4+\delta$ of its disk center and contributes at least $1/(7\epsilon)$, with weight four. The unshifted principal pole has weight three and contributes $3/(6\epsilon)$. A shifted pole can occur at height $\gamma$ only for $\chi=1$, or at $2\gamma$ only for $\chi^2=1$. In either instance its height has absolute value at least $30\epsilon$, and $6\epsilon/((6\epsilon)^2+(30\epsilon)^2)=1/(156\epsilon)$. The total error is at most $9C\ell(\gamma)$ using $\ell(0)\le\ell(\gamma)$ and $\ell(2\gamma)\le2\ell(\gamma)$. Hence
$4/(7\epsilon)\le3/(6\epsilon)+5/(156\epsilon)+9C\ell(\gamma)$.
Both cases imply $1/\epsilon\le K_0\ell(\gamma)$ for the archive's $K_0=300C$, by the displayed rational inequalities. Choose $c_4=1/(4K_0+400)$. A zero on or to the right of the claimed boundary would admit $\epsilon=1/((2K_0+200)\ell(\gamma))\le1/400$ and $\delta\le\epsilon$, contradicting that bound.

For uniqueness, write $l=\ell(0)$ and take $c_5=1/(100(C+1))$ with the constant from the real local bound. At $\sigma=1+2c_5/l$, the evaluation point lies within $1/2$ of $5/4$, and each qualifying real zero costs at least $l/(3c_5)$ per unit of multiplicity. The disk includes all selected zeros since $3/4\le\beta\le1$. Two units can arise from distinct zeros of one character, distinct characters, or a multiple zero. For the principal character alone use $D_1$. For one nonprincipal real character, or a pair with one principal member, use $D_1+D_\chi$. For distinct nonprincipal real characters use $D_1+D_\chi+D_\psi+D_{\chi\psi}$. Here $\chi\psi\ne1$, since each character is its own inverse. In every case there is only one principal pole and at most four local errors. The two units would imply $2l/(3c_5)\le l/(2c_5)+4Cl$, impossible because $1/(6c_5)>4C$. A vanishing first derivative would give order at least two, so applying the argument even with the same pair proves simplicity. $\square$

**Lemma 2 (power separation from $1$). [Lean, read]** Assume the archive's exponential-sum bounds, continuation and Euler inputs. There are uniform $A,c_9>0$ such that every real-character zero $\beta\ge3/4$ satisfies $1-\beta\ge c_9/B^A$.

*Proof.* First bound $|F_\chi(1)|$ from below. In the principal case it is $\kappa|G|\ge1/B$. For a nonprincipal real character put $P(t)=\sum_n a_1(n)e^{-tn}$, $Q(t)=\sum_n a_\chi(n)e^{-tn}$ and $\rho=\kappa|G|$. The exponential-sum input bounds $P(t)-\rho/t$ and $Q(t)$ in absolute value by $E\min(t,1/t)$ with $E=C B^{11}$, supplies exponential decay of $Q$ for $t\ge1$, and identifies $F_\chi(1)=L=\int_0^\infty Q(w)\,dw$. The archive uses
$W(y)=\int_0^\infty e^{-y/w-w}\,dw/w$. This is positive and decreasing for $y>0$. Its integrability and bound $W(y)\ll y^{-3}$ follow from $e^{-y/w}\le6w^3/y^3$. Expanding the two series and substituting $w\mapsto nw$ in the integrals gives, for $v>0$,
$\int_0^\infty P(v/w)Q(w)\,dw/w=\sum_{k\ge1}(a_1*a_\chi)(k)W(vk)$.
Absolute convergence here follows from $|a_1(m)|,|a_\chi(m)|\le14|G|m$ and the bound on $W$, which dominates the double sum by a constant times $\sum_{m,n\ge1}m^{-2}n^{-2}$. For each class the count at $x=n$ bounds an individual coefficient by $4n+10\sqrt n\le14n$, using nonnegativity and $\kappa\le4$. The first clause of the family's real convolution condition makes each convolution coefficient nonnegative. The coefficient at $1$ is $1$, so the integral is at least $W(v)$.

On the other hand, remove $\rho/(v/w)$ from $P(v/w)$. Using $\min(t,1/t)\le\sqrt t$ on its error, the integral is at most $\rho L/v+E^2\sqrt v\,J$, where $J=\int_0^\infty\min(w,1/w)\,dw/(w\sqrt w)$ is finite by the power bounds at zero and infinity. With $w_0=W(1)$ and $\eta=\min(1,w_0/(2(C^2 J+1)))$, set $v=(\eta/B^{22})^2$. Then $W(v)\ge w_0$ and the error is at most $w_0/2$. Since $\rho\le4B$, we get $|L|\ge\eta^2 w_0/(8B^{45})$. Thus both cases give $|F_\chi(1)|\ge b/B^{45}$ with $b=\min(1,\eta^2w_0/8)$.

For $|z-1|\le1/4$, the circle of radius $1/10$ about $z$ has real part at least $13/20$ and modulus at most $27/20$. The continuation bound $300B(|s|+1)^2$ is at most $1800B$ there. Cauchy's derivative estimate gives $|F_\chi'(z)|\le18000B$. A real zero with $\beta\ge3/4$ has $\beta\le1$ by the Euler input, so the real segment from $\beta$ to $1$ stays in this disk. Integrating the derivative gives $b/B^{45}\le |F_\chi(1)-F_\chi(\beta)|\le18000B(1-\beta)$. This gives the supplied exponent $A=46$ and positive constant $b/18000$. $\square$

**Conditional theorem (the weighted interval with the exceptional deduction). [Lean, read]** Take the preceding inputs and the endpoint estimate `rayClassFamily_psi_with_exceptional_zero` as hypotheses. There are uniform $A>0$, $0<c_9\le1$ and $c>0$. For any of the families above, take $X\ge1$, $\log B\le c\sqrt{\log X}$ and $e^{-c\sqrt{\log X}}\le h\le1$, and put $Y=X(1+h)$. The region with $c_0=\min(1/20,c_4,c_5)$ has at most one exceptional pair. If it exists then $3/4\le\beta<1$ and $\delta=c_9/B^A\le1-\beta$. In either case the interval weight $S=\sum_{X<n\le Y}\lambda(0,n)$ satisfies $S\ge(c_9/4)hX/B^{A+1}$.

*Proof.* Since $\ell(t)>2$, every zero in the $c_0$ region lies above $3/4$. Lemma 1 forces it onto the real axis and onto a real character, and gives uniqueness across that family and simplicity. Lemma 2 gives the uniform gap after capping its constant by $1$. The sets $Z_\chi$ obtained by collecting these real zeros satisfy all clauses of `ExcZ` simultaneously, even at equality on the region boundary. The three constants are chosen before the family, so the argument uses one constant for every character at the same modulus and the same constants for all allowed $d,M$.

For $u\ge2$ and $\log B\le\sqrt{\log u}$, the endpoint input states
$\psi_\chi(u)={\bf1}_{\chi=1}u-\sum_{\beta\in Z_\chi}u^\beta/\beta+e_\chi(u)$ with $|e_\chi(u)|\le Cu\exp(-c_7\sqrt{\log u})$, uniformly in the family and character for the chosen $c_0$. The sign follows from the logarithmic derivative: a local factor $(s-\beta)g(s)$ with $g(\beta)\ne0$ gives residue $-1$ in $D_\chi$ after meromorphic continuation. Multiplication by $u^s/s$ gives residue $-u^\beta/\beta$. The principal pole at $1$ contributes $+u$, since $F_1(1)\ne0$. Taking the endpoint at $Y$ minus the endpoint at $X$ gives $-Y^\beta/\beta+X^\beta/\beta$. A principal exceptional character carries both the pole and deduction. A nonprincipal real exceptional character carries only the deduction, while the principal character still supplies $Y-X$. The [finite projection of §17.4.9](#1749-the-finite-character-projection-onto-the-principal-ray) gives the trivial-class identity $|G|S=\sum_\chi(\psi_\chi(Y)-\psi_\chi(X))$. Each character has coefficient $1$ in this identity.

Write $L_X=\sqrt{\log X}$ and take $c\le1$. Then $\log B\ge1$ forces $X\ge e$, both endpoints satisfy the endpoint hypotheses, and $X\le Y\le2X$. By the triangle inequality the endpoint differences contribute an aggregate error of magnitude at most $3BCX e^{-c_7 L_X}$. If there is a zero, its positive deduction size is
$(Y^\beta-X^\beta)/\beta=\int_X^Y t^{\beta-1}\,dt\le hX\exp(-(1-\beta)\log X)\le hX(1-\delta/2)$.
Here $0<\delta\le1$ and $e^{-\delta}\le 1/(1+\delta)\le1-\delta/2$. In the empty case the deduction is zero, so the same upper bound applies. The pole minus deduction is therefore at least $hX\delta/2$.

Use the archive's choice $c=\min(1,c_7/(2(A+2)),c_7c_9/(24C))$. Since $cL_X\ge1$, the inequality $e^v\ge1+v$ gives $12C\le c_9e^{c_7L_X/2}$. Multiplying the error by $4B^A/X$ yields
$12CB^{A+1}e^{-c_7L_X}\le c_9 e^{((A+1)c-c_7/2)L_X}\le c_9e^{-cL_X}\le c_9h$.
The error therefore consumes at most $hX\delta/4$. It follows that $|G|S\ge hX\delta/4$ and $|G|\le B$ gives the claim. The gap is used precisely to keep a positive portion of the pole term available for this last error comparison. $\square$

**Reading boundary.** The local logarithmic derivative formula, continuation and Euler identification are named inputs in Lemmas 1–2, as is `tsum_exp_mul_aChi_bounds` in Lemma 2. The endpoint formula is used with its precise uniform quantifiers. Its residue calculation explains the sign. The proof of the endpoint input, including the contour choice, subtracted logarithmic derivative and truncated Perron budget, is given in §17.4.11. The [source map](../sources/SOURCES.md#p13-exceptional-zero-in-the-trivial-ray-class-interval) identifies the proofs and the declaration-level inputs. Zaman, *Explicit estimates for the zeros of Hecke L-functions*, Theorem 1.1 and the remark after Corollary 1.2, give a classical precedent for family uniqueness and for the principal-character possibility. The constants in this section come from the pinned archive. [Zaman, arXiv:1502.05679v4](https://arxiv.org/abs/1502.05679)


### 17.4.11 Producing the ray-class endpoint formula

The weighted interval argument needs the same estimate at $X$ and $Y$. The pole at $1$ supplies the principal main term. A real zero near $1$ changes both endpoints. The rectangle must stay in the classified strip even at its top and bottom, and the Perron kernel must handle an integer endpoint.

**Two endpoint calculations. [Expository]**

1. In a four-character model with empty exceptional sets, take $X=81$ and $Y=100$. The endpoint main terms are $(81,0,0,0)$ and $(100,0,0,0)$. Subtraction and projection give $19/4$. If each character's remainders have bounds $1/4$ and $1/2$, the unnormalized interval error is at most $4(1/4+1/2)=3$ and the projected weight lies in $[4,11/2]$. The four error differences can have the same sign and attain $3/4$ each under these individual bounds. Using $3/4$ for the unnormalized error would underestimate it by a factor of four.
2. In a two-character model assume a simple real exceptional zero $\beta=1-1/m$ on the nonprincipal character. Put $a=2m$, $X=a^m$, $Y=(a+1)^m$ for integer $m\ge2$, so $Y/X\le e^{1/2}<2$. The principal difference is $(a+1)^m-a^m$. The exceptional endpoints are $-ma^{m-1}/(m-1)$ and $-m(a+1)^{m-1}/(m-1)$. For $m=3$ these are $-54$ and $-147/2$ at $X=216$, $Y=343$. Their difference is $-39/2$ and the projected main term is $(127-39/2)/2=215/4$. Using just the $Y$ term gives $107/4$, an underestimate by $27$. Using just the $X$ term gives $181/2$, an overestimate by $147/4$. If the zero belongs to the principal character, its two combined terms are $162$ and $539/2$, while the nonprincipal terms vanish. Projection again gives $215/4$. With the illustrative per-character error bounds of the first model the projected interval is $[53,109/2]$. The numerical case tests the algebra. Application of the general model requires $c_9/B^A\le 1/m\le c_0/\ell(0)$ and the modulus and endpoint conditions below.

**Family and hypotheses.** The record built by **exists_lFam_ray** (src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLFamRay.lean:73–128) uses the additive form $G$ of the ray class group of $K=\mathbb Q(\sqrt{-d})$ at integer modulus $M$, with prime $d\ge100$, $d\equiv3\pmod4$, and $M\ge3$. It has $B=4dM^2$, $|G|\le B$ and norm-indexed weights $\lambda(g,n)\ge0$ with $\sum_g\lambda(g,n)\le2\Lambda(n)$. **exists_lFam_normOne_of_mod_four_eq_three** supplies this record to **normPrimes_short_interval_lower**, which calls the weighted interval estimate and then deweights. Its weighted supplier **trivialClass_shortInterval** obtains the uniform endpoint constant before choosing the family and passes the two evaluations to **sum_est** (src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrivialClassShortInterval.lean:144–164,218–281). [Instantiation and proof locations](../sources/SOURCES.md#p13-ray-class-endpoint-explicit-formula)

Write $q_\chi(n)=\sum_{g\in G}\chi(g)\lambda(g,n)$ for lamChi, $\psi_\chi(u)=\sum_{1\le n\le u}q_\chi(n)$, and $\ell(t)=\log(B(|t|+2))$. Let $b_\chi$ be the principal-character indicator, and use the pole-removed $F_\chi$ of §17.4.10. Assume continuation of $F_\chi$ to an analytic function on $\Re s>1/2$ and the Euler identity on $\Re s>1$,
$$
D_\chi(s)=\frac{b_\chi}{s-1}-\frac{F_\chi'(s)}{F_\chi(s)}
=\sum_{n\ge1}q_\chi(n)n^{-s}.
$$
Fix the inherited $0<c_0\le1/20$. The ExcZ assumption says that in $\Re s\ge1-c_0/\ell(\Im s)$ all zeros of $F_\chi$ are exactly the members of $Z_\chi$, a set of at most one real simple zero, with $1-c_0/\ell(0)\le\beta<1$. The inherited family result gives at most one character-zero pair.

**Lemma (subtracted logarithmic derivative). [Lean, read]** Assume the uniform local zero formula below. For $t=\Im s$, $1-c_0/(2\ell(t))\le\Re s\le3$ and $s\notin Z_\chi$,
$$
\left|\frac{F_\chi'(s)}{F_\chi(s)}-\sum_{\beta\in Z_\chi}\frac1{s-\beta}\right|\le C\ell(t)^2
$$
with $C$ depending only on $c_0$ and the uniform inputs. This is **logDeriv_sub_exceptional_le** (src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LogDerivSubExceptionalLe.lean:92–260).

*Proof.* For $\Re s<7/4$, put $z_t=5/4+it$, so $|s-z_t|\le1/2$. The local input supplies the finite set $W_t=\{w:|w-z_t|\le3/5,\ F_\chi(w)=0\}$ and the multiplicity bound $\sum_{w\in W_t}m(w)\le C_1\ell(t)$. At $s$ the function is nonzero by ExcZ, and the input gives
$$
\left|\frac{F_\chi'(s)}{F_\chi(s)}-\sum_{w\in W_t}\frac{m(w)}{s-w}\right|\le C_1\ell(t).
$$
For $w$ outside $Z_\chi$, the height difference is at most $3/5$, giving $\ell(\Im w)\le\ell(t)+\log(13/10)\le4\ell(t)/3$. The classified strip gives $\Re w<1-c_0/\ell(\Im w)$ and hence $\Re(s-w)\ge c_0/(4\ell(t))$. These terms cost at most $4C_1\ell(t)^2/c_0$. An exceptional zero in $W_t$ cancels with multiplicity one. An exceptional zero outside $W_t$ has $|s-\beta|\ge1/10$ by the difference of radii, so its subtraction costs at most $10$. For $\Re s\ge7/4$, the Euler series is bounded by $K_1=2\sum_{n\ge1}\Lambda(n)n^{-7/4}$, and each principal or exceptional reciprocal by $4/3$. The archive's $C=C_1+4C_1/c_0+10+K_1+3$ covers both ranges.

**Theorem (finite rectangle and uniform endpoints). [Lean, read]** For $u\ge2$ and $2\le T\le u$, put $r=1+1/\log u$, $\eta=c_0/(8\ell(T))$ and $H=C\ell(T)^2+2/\eta$. There exists $\sigma\in[1-4\eta,1-2\eta]$ such that
$$
\psi_\chi(u)=b_\chi u-\sum_{\substack{\beta\in Z_\chi\\\beta>\sigma}}\frac{u^\beta}{\beta}+R_\chi(u,T),
\qquad |R_\chi(u,T)|\le P\left(\frac{u(\log u)^2}{T}+\log u\right)+\frac{18Hu}{T}+4THu^\sigma .
$$
Here $P$ is the absolute coefficient Perron constant. Including all of $Z_\chi$ costs at most another $2u^{1-2\eta}$. If $\log B\le\sqrt{\log u}$, then
$$
\psi_\chi(u)=b_\chi u-\sum_{\beta\in Z_\chi}\frac{u^\beta}{\beta}+e_\chi(u),
\qquad |e_\chi(u)|\le C_7u e^{-c_7\sqrt{\log u}},
$$
where $c_7,C_7>0$ are uniform in the family, character and endpoint. The uniform claim is **psi_exceptional**, exported as **rayClassFamily_psi_with_exceptional_zero** (src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassFamilyPsiWithExceptionalZero.lean:438–502 and src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassFamilyPsiWithExceptionalZeroStatement.lean:9–10).

*Rectangle proof.* Use $\sigma=1-2\eta$ for the empty set or for $\beta\le1-3\eta$, and $\sigma=1-4\eta$ otherwise. Then $|\sigma-\beta|\ge\eta$ and $1-\sigma\ge2\eta$. Throughout $\sigma\le\Re s\le r$, $|\Im s|\le T$, monotonicity gives $\ell(\Im s)\le\ell(T)$, hence $\sigma\ge1-c_0/(2\ell(\Im s))$. The only possible interior poles are $1$ and the real zero when $\beta>\sigma$. The horizontal edges have distance at least $T$ from these real points. Thus the specified height already avoids all zeros on the horizontal edges in this strip.

Write $J(s)=D_\chi(s)u^s/s$. At $1$, $F_\chi(1)\ne0$ by ExcZ, so the residue is $b_\chi u$. At a crossed zero factor $F_\chi(s)=(s-\beta)g(s)$ with $g(\beta)\ne0$. The logarithmic derivative is $1/(s-\beta)+g'(s)/g(s)$. Expanding $u^s/s=u^\beta/\beta+(s-\beta)h(s)$ with $h$ analytic gives residue $-u^\beta/\beta$. The kernel pole at zero lies outside the rectangle. For example, with a principal character and a conditional zero at $1-5\eta/2$, the actual choice is $\sigma=1-4\eta$. Its distance from the zero is $3\eta/2$. The two residues sum to $u-u^{1-5\eta/2}/(1-5\eta/2)$, and the left-side budget is $4THu^{1-4\eta}$. If instead $\beta=1-3\eta$, the chosen line is $1-2\eta$, and the zero term is supplied by the remainder allowance.

Let $A_\pm=\int_\sigma^r J(x\pm iT)\,dx$ and $V_x=\int_{-T}^T J(x+it)\,dt$. The positive boundary integral is $A_- - A_+ +iV_r-iV_\sigma$. The archive subtracts the principal parts, fills the removable singularities and applies Cauchy's rectangle theorem to the remainder. The integral of $1/(s-p)$ uses $\log(s-p)$ on the bottom, right and top and $\log(-(s-p))$ on the left. At the lower left the latter differs by $+i\pi$ and at the upper left by $-i\pi$, giving $2\pi i$ in the oriented boundary sum. Consequently
$$
\frac{V_r}{2\pi}=b_\chi u-\sum_{\substack{\beta\in Z_\chi\\\beta>\sigma}}\frac{u^\beta}{\beta}
+\frac{i(A_- - A_+)+V_\sigma}{2\pi}.
$$
On the three estimated sides the lemma and the reciprocal distances give $|D_\chi|\le H$. On each horizontal, $|s|\ge T$, $u^r=eu\le3u$, and the length is at most $3$ since $r\le3$. Each integral costs at most $9Hu/T$. On the left, $|s|\ge\sigma\ge1/2$ and the length is $2T$, giving $4THu^\sigma$. These are **shift**, **exists_line** and **contour** (src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassFamilyPsiWithExceptionalZero.lean:14–125,160–355). A zero left of the line contributes no residue. Its endpoint term has size at most $2u^\sigma\le2u^{1-2\eta}$ because $\beta\ge1/2$.

*Perron truncation proof.* By positivity and $|\chi(g)|=1$, $|q_\chi(n)|\le2\Lambda(n)$. On the right, absolute convergence allows termwise integration by domination by a constant times $\sum_n|q_\chi(n)|n^{-r}$. For $y=u/n$ the normalized scalar kernel is
$$
K_{r,T}(y)=\frac1{2\pi}\int_{-T}^T\frac{y^{r+it}}{r+it}\,dt .
$$
The scalar input bounds its error against $\mathbf{1}_{y>1}$ for $y\ne1$ by $C_Ky^r\min(1,1/(T|\log y|))$. Take $C_K\ge1$. At $y=1$, the kernel is $\arctan(T/r)/\pi$, within $1$ of the inclusive indicator. Put $L=\log u$.

- For $n\le u/2$ or $n\ge2u$, use $|\log(u/n)|\ge1/2$, $\log n\le2L n^{1/(2L)}$, $u^r\le3u$, and $|q_\chi(n)|\le2\log n$. The errors sum to at most $24 C_K(uL/T)(1+2L)$ by the integral test for $\sum_{n\ge1}n^{-1-1/(2L)}$.
- For $u/2<n<2u$, use $y^r\le6$ and $\log n\le2L$. For $N=\lfloor u\rfloor$ the terms $N$ and $N+1$ each cost at most $32 C_K L$. For other terms put $k=N-n>0$ below or $k=n-(N+1)>0$ above. Then $|\log(u/n)|\ge |u-n|/\max(u,n)\ge k/(2u)$ and each term costs at most $32C_K L(2u/(Tk))$. Each harmonic sum is at most $1+L$, giving $32C_K L(2+(4u/T)(1+L))$ in total.

Adding with $L\ge1/2$ gives $P(uL^2/T+L)$ for $P=480 C_K$. This is the bound for $|\psi_\chi(u)-V_r/(2\pi)|$ including integer $u$, from **truncated_perron_of_le_two_vonMangoldt** (src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TruncatedPerronOfLeTwoVonMangoldt.lean:9–157).

*Uniformity proof.* Put $W=\sqrt{\log u}$ and $\delta=c_0/32$. If $\delta W\le1$, the inherited $\sum_{n\le u}\Lambda(n)\le2u$ yields $|\psi_\chi(u)|\le4u$. The main terms add at most $3u$, so $7u\le14u e^{-\delta W/2}$. Otherwise take $T=e^{\delta W}$. Here $2\le T\le u$, $W\ge1$, and $\ell(T)\le\log B+\log 2+\log T\le3W$. Thus $H\le K_2W^4$ for $K_2=9C+48/c_0$. Also $2\eta\log u=c_0 W^2/(4\ell(T))\ge c_0W/12\ge2\delta W$, giving $u^{1-2\eta}\le u/T^2$. This pays for the factor $T$ on the left edge. Using $u/T\ge1$, the combined error is at most $(2P+22K_2+2)uW^4/T$. The fourth Taylor term gives $W^4e^{-\delta W/2}\le24(2/\delta)^4$. The archive takes $c_7=\delta/2$ and $C_7=14+(2P+22K_2+2)24(2/\delta)^4$.

**Corollary (two endpoints and projection).** For $2\le X<Y$ and $\log B\le\sqrt{\log X}$, both endpoints meet the uniform hypotheses. Subtract to get
$$
\sum_{X<n\le Y}q_\chi(n)=b_\chi(Y-X)-\sum_{\beta\in Z_\chi}\frac{Y^\beta-X^\beta}{\beta}+e_\chi(Y)-e_\chi(X).
$$
The floors give $(X,Y]$ even when the endpoints are integers. The inherited orthogonality **sum_psi** (src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrivialClassShortInterval.lean:103–113) gives
$$
|G|\sum_{X<n\le Y}\lambda(0,n)
=Y-X-\sum_\chi\sum_{\beta\in Z_\chi}\frac{Y^\beta-X^\beta}{\beta}
+\sum_\chi(e_\chi(Y)-e_\chi(X)).
$$
The double sum has zero or one term. The total remainder is bounded in modulus by $|G|C_7(Xe^{-c_7\sqrt{\log X}}+Ye^{-c_7\sqrt{\log Y}})$. For $Y\le2X$ this is at most $3BC_7Xe^{-c_7\sqrt{\log X}}$ before division, as in §17.4.10. After normalization the character factor cancels. Separation and deweighting are the earlier inputs of this chapter.

**Reading boundary.** Local R3 covers the direct endpoint, contour, coefficient Perron and subtracted logarithmic-derivative proofs, with the principal-part and rectangle proof bodies specified in the source map. The [Lean] inputs used at declaration level are **truncated_perron_kernel**, **rayClassLFunctionFamily_continuation_growth**, **rayClassFamily_logDeriv_re_gt_one**, **rayClassLFunction_logDeriv_local_formula** (its production is read in §17.4.12), and **sum_vonMangoldt_le_two_mul**. Their source locations and the direct continuation and Euler declarations are listed in the source map. Zaman's Theorem 1.1 and the remark after Corollary 1.2 give precedent for a shared family and a possible principal exceptional character. [Zaman, pp. 2–3](https://arxiv.org/pdf/1502.05679v4) · [Archive source map](../sources/SOURCES.md#p13-ray-class-endpoint-explicit-formula)

### 17.4.12 Producing the finite local zero formula

Sections 17.4.10 and 17.4.11 consumed one analytic input at declaration level: for every family $\mathcal F$, character $\chi$ and height $t$, the logarithmic derivative of $F_\chi$ near $5/4+it$ equals a finite sum over the zeros in a disk of radius $3/5$ plus a remainder of size $C\ell(t)$. It fixed the constant $C$ in the subtracted logarithmic derivative, and through it every constant of the endpoint formula. This subsection reads its production. The archive proves a generic statement on the unit disk, with explicit dependence on two radii, and then moves the unit disk by an affine map onto the disk of radius $7/10$ about $5/4+it$. The two radii $3/5$ and $1/2$ are the images of $6/7$ and $5/7$ under that map. The conductor and the height enter only through one logarithm.

**Two local calculations. [Expository]** Both use model functions with the shape of $F_\chi$ and exact rational arithmetic. They test the bookkeeping of the formula, not any property of an actual $L$-function.

1. *A simple zero and a boundary zero.* Take $t=0$, so the center is $z_0=5/4$, and the model $F(s)=(s-4/5)(3-s)$. The zero $4/5$ has distance $9/20$ from the center, inside both the zero disk of radius $3/5$ and the evaluation disk of radius $1/2$. The zero $3$ is at distance $7/4$ and is excluded. At $s=1$ the exact value is $F'(1)/F(1)=1/(1-4/5)-1/(3-1)=5-1/2=9/2$. The finite zero sum is $5$ and the remainder is $-1/2$. On the unit disk, with $f(z)=F(5/4+7z/10)$, one has $f(0)=F(5/4)=(9/20)(7/4)=63/80$ and a growth bound $M\le(9/20+7/10)(7/4+7/10)=1127/400$. The logarithmic budget is $L=\log(M/|f(0)|)=\log(1127\cdot 80/(400\cdot 63))\approx1.27$, and the count bound of the theorem below gives $N\le L/\log(7/6)\approx8.3$ for the actual $N=1$. Now move the zero to $3/5$. Its distance from the center is $13/20$, inside the growth disk of radius $7/10$ but outside the zero disk. It is not in the finite sum. At $s=1$ its reciprocal $1/(1-3/5)=5/2$ must be paid by the remainder. This is what the gap between the zero radius $6/7$ and the growth radius $1$ pays for in the generic theorem, through the two logarithms $\log(7/6)$ and $\log7$ below.

2. *A double zero next to the principal pole.* Take the principal character, $t=0$, and the model $F_1(s)=(s-9/10)^2(5/2-s)$. The factor $s-1$ has already removed the pole of $L_1$, so $F_1$ is analytic and the local formula applies to it. Then $D_1(s)=1/(s-1)-F_1'(s)/F_1(s)$. At $s=5/4$ the pole term is $4$, the zero sum with multiplicity two is $2/(5/4-9/10)=40/7$, and the remainder is $-1/(5/2-5/4)=-4/5$. Hence $F_1'/F_1(5/4)=40/7-4/5=172/35$ and $D_1(5/4)=4-172/35=-32/35$. If the double zero were counted once, the remainder would have to absorb an extra $20/7$ at $s=5/4$. At $s=9/10+\varepsilon$ it would have to absorb $1/\varepsilon$, which is $10$, $100$, $1000$ for $\varepsilon=1/10,1/100,1/1000$, while the true remainder stays between $-5/8$ and $-2/3$. On the unit disk, $f(0)=(7/20)^2(5/4)=49/320$, $M\le(21/20)^2(39/20)=17199/8000$, $M/|f(0)|=351/25$ and $L\approx2.64$. The count bound gives $N\le L/\log(7/6)\approx17.1$ for the actual $N=2$. The zero sits at $z=-1/2$ in the unit disk coordinate, inside radius $6/7$. The multiplicity enters the count through $|f(0)|\le R^N|g(0)|$: here $g(0)=(7/10)^2(5/4)=49/80$ and $(6/7)^2\cdot49/80=9/20\ge49/320$. A zero of order two costs two factors of $R$.

**Definitions.** For $f$ analytic near a point $w$, the order $m_f(w)$ is the exponent of the first nonzero Taylor coefficient, with $m_f(w)=0$ when $f(w)\ne0$. Mathlib's `analyticOrderNatAt` returns this natural number and returns $0$ for a function vanishing identically near $w$; the proofs below first exclude that case. For $0<r<R<1$ write
$$
c_1=\log\frac1R,\qquad c_2=\log\frac1{1-R},\qquad A=\frac{8R}{(R-r)^2},\qquad C(r,R)=\frac1{c_1}+A\left(1+\frac{c_2}{c_1}\right).
$$
For the ray-class family, $z_t=5/4+it$, $\ell(t)=\log(B(|t|+2))$, and $W_t=\{w:|w-z_t|\le3/5,\ F_\chi(w)=0\}$.

**Lemma 1 (stripping the zeros). [Lean, read]** Let $U\subseteq\mathbb C$ and let $f$ be analytic on a neighborhood of $U$. Let $S$ be a finite set of points of $U$ at each of which $f$ has finite order. There is $g$, analytic on a neighborhood of $U$, with
$$
f(z)=\prod_{w\in S}(z-w)^{m_f(w)}\,g(z)\quad\text{for all }z,\qquad g(w)\ne0\ \text{for all }w\in S.
$$
This is `exists_factor` (src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormOneSubConjMul.lean:19–47), built on `exists_factor_order` (src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsFactorOrder.lean:7–41).

*Proof.* One point first. Mathlib's characterization of finite order at $w$ gives $h_0$ analytic at $w$ with $h_0(w)\ne0$ and $f(z)=(z-w)^{m}h_0(z)$ near $w$, $m=m_f(w)$. Define $h(z)=f(z)/(z-w)^m$ for $z\ne w$ and $h(w)=h_0(w)$. Near $w$ this agrees with $h_0$, so $h$ is analytic at $w$. Away from $w$ it is a quotient of analytic functions with nonvanishing denominator. The identity $f=(z-w)^mh$ holds everywhere, at $w$ by the local expansion. Now induct on $S$. Given the factorization for $S$ and a new point $a\notin S$, the finite product $P_S(z)=\prod_{w\in S}(z-w)^{m_f(w)}$ is analytic and nonzero at $a$, so the order of $f$ at $a$ equals the order of the current $g$ at $a$ (Mathlib's additivity of orders under multiplication). Strip $a$ from $g$ by the one-point case. The new quotient is nonzero at $a$ by construction and nonzero at each old $w\in S$ because the old $g$ was nonzero there and $(w-a)^{m}\ne0$. $\square$

**Lemma 2 (the zero count from one logarithm). [Lean, read]** Let $f$ be analytic on a neighborhood of the closed unit disk, $f(0)\ne0$, $|f|\le M$ on the disk, and $0<R<1$. The set $Z_R=\{w:|w|\le R,\ f(w)=0\}$ is finite and $N=\sum_{w\in Z_R}m_f(w)$ satisfies $R^{-N}\le M/|f(0)|$, that is, $N\le L/c_1$ with $L=\log(M/|f(0)|)$.

*Proof.* Since $f(0)\ne0$, the order at $0$ is $0$, hence finite. The closed unit disk is preconnected, so the order is finite at every point of it (Mathlib `AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected`). Zeros of an analytic function with finite orders are isolated, so the zero set is codiscrete in the disk and its intersection with the compact disk of radius $R<1$ is finite. Apply Lemma 1 with $S=Z_R$ to get $f=Pg$. At the origin $|f(0)|=\prod|w|^{m_f(w)}\,|g(0)|\le R^N|g(0)|$. To bound $|g(0)|$, use the reflected factors. For $|z|=1$ and any $w$, $|1-\bar wz|=|\bar z-\bar w|\,|z|=|z-w|$, which is `norm_one_sub_conj_mul` (`:117–123`). The function $G(z)=\prod_{w\in Z_R}(1-\bar wz)^{m_f(w)}g(z)$ is analytic on a neighborhood of the closed disk and satisfies $|G(z)|=|P(z)||g(z)|=|f(z)|\le M$ on the unit circle. The maximum modulus principle (`norm_le_of_sphere`, `:108–115`) gives $|g(0)|=|G(0)|\le M$. Hence $|f(0)|\le R^NM$, and taking logarithms gives $Nc_1\le L$. $\square$

**Lemma 3 (the remainder from Borel–Carathéodory). [Lean, read]** Let $0<r<R$, $K>0$, and let $g$ be differentiable and nonvanishing on the open disk $|z|<R$ with $|g(z)|\le|g(0)|e^K$ there. Then for $|z|\le r$,
$$
\left|\frac{g'(z)}{g(z)}\right|\le\frac{8R}{(R-r)^2}\,K .
$$
This is `norm_logDeriv_le` (`:49–106`).

*Proof.* The quotient $g'/g$ is differentiable on the disk. The disk is a ball, so it has a primitive $h$ with $h(0)=0$ (Mathlib's exactness on balls). [Disk primitive and normalization](03-landau-window-criterion.md#a-normalized-holomorphic-logarithm-on-a-zero-free-disk) The derivative of $g\,e^{-h}$ is $g'e^{-h}-g\,h'e^{-h}=0$, so $g(u)e^{-h(u)}=g(0)$ on the disk by connectedness, that is $g=g(0)e^h$. This is the branch choice: $h$ is the logarithm of $g/g(0)$ normalized to vanish at $0$, and no other branch is ever used. Taking moduli, $e^{\Re h(u)}=|g(u)|/|g(0)|\le e^K$, so $\Re h\le K$ on the disk. Mathlib's `Complex.borelCaratheodory_zero` gives $|h(u)|\le2K|u|/(R-|u|)$ for $|u|<R$. Fix $|z|\le r$ and put $\delta=(R-r)/2$. The closed disk of radius $\delta$ about $z$ lies in the open disk of radius $R$, since $|u|\le|z|+\delta\le r+\delta<R$. On its boundary circle $|u|<R$ and $R-|u|\ge R-r-\delta=\delta$, so $|h(u)|\le2KR/\delta$. Cauchy's estimate (Mathlib `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) gives $|h'(z)|\le2KR/\delta^2=8KR/(R-r)^2$, and $h'=g'/g$. $\square$

**Theorem 1 (the unit-disk formula with explicit constant). [Lean, read]** Fix $0<r<R<1$ and put $C=C(r,R)$. Let $f$ be analytic on a neighborhood of the closed unit disk with $f(0)\ne0$ and $|f|\le M$ on the disk, and let $L=\log(M/|f(0)|)$. Then $Z_R$ is finite,
$$
\sum_{w\in Z_R}m_f(w)\le C(1+L),
$$
and for every $z$ with $|z|\le r$ and $f(z)\ne0$,
$$
\left|\frac{f'(z)}{f(z)}-\sum_{w\in Z_R}\frac{m_f(w)}{z-w}\right|\le C(1+L).
$$
This is `GlobalTheory.LogDerivZeros.main` (`:125–241`).

*Proof.* Finiteness and $N\le L/c_1$ are Lemma 2, and $L/c_1\le C(1+L)$ since $1/c_1\le C$. Write $f=Pg$ as in Lemma 1 with $S=Z_R$. First bound $g$ on the unit circle. For $|u|=1$ and $w\in Z_R$, $|u-w|\ge1-|w|\ge1-R$, so $|P(u)|\ge(1-R)^N$ and $|g(u)|=|f(u)|/|P(u)|\le M/(1-R)^N$. By the maximum modulus principle the same bound holds on the closed disk. Next, $|f(0)|\le R^N|g(0)|\le|g(0)|$ because $R<1$. Therefore, for $|u|<R$,
$$
\frac{|g(u)|}{|g(0)|}\le\frac{M}{(1-R)^N|f(0)|}=\exp(L+Nc_2)\le\exp(1+L+Nc_2).
$$
The added $1$ makes the exponent positive, as Borel–Carathéodory requires. The function $g$ has no zero in the open disk of radius $R$: a zero of $f$ there belongs to $Z_R$ and has been divided out, and $g(w)\ne0$ at each such $w$ by Lemma 1. Lemma 3 with $K=1+L+Nc_2$ gives $|g'(z)/g(z)|\le AK$ for $|z|\le r$. Where $f(z)\ne0$, the product rule for logarithmic derivatives gives $f'/f=P'/P+g'/g$ and $P'(z)/P(z)=\sum_{w}m_f(w)/(z-w)$ (Mathlib `logDeriv_mul`, `logDeriv_prod`, `logDeriv_fun_pow`). Finally $N c_2\le c_2L/c_1$, so
$$
AK\le A\left(1+L+\frac{c_2}{c_1}L\right)\le A\left(1+\frac{c_2}{c_1}\right)(1+L)\le C(1+L).\qquad\square
$$

**Theorem 2 (the ray-class local formula). [Lean, read]** Assume the continuation and growth input and the Euler input of §17.4.11 at declaration level. Let $C_0=C(5/7,6/7)$ and $C=12C_0$. For every family $\mathcal F$, character $\chi$ and real $t$, the set $W_t$ is finite,
$$
\sum_{w\in W_t}m_{F_\chi}(w)\le C\,\ell(t),
$$
and for every $s$ with $|s-z_t|\le1/2$ and $F_\chi(s)\ne0$,
$$
\left|\frac{F_\chi'(s)}{F_\chi(s)}-\sum_{w\in W_t}\frac{m_{F_\chi}(w)}{s-w}\right|\le C\,\ell(t).
$$
This is `HkLocal.logDeriv_local`, exported as **rayClassLFunction_logDeriv_local_formula** (src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassLFunctionLogDerivLocalFormula.lean:21–156 and src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassLFunctionLogDerivLocalFormulaStatement.lean:8).

*Proof.* Put $\rho=7/10$ and $f(z)=F_\chi(z_t+\rho z)$. For $|z|\le1$ the point $w=z_t+\rho z$ has $\Re w\ge5/4-7/10=11/20>1/2$, so $f$ is analytic on a neighborhood of the closed unit disk by the continuation input, and the growth clause, valid for $\Re w\ge11/20$, gives $|F_\chi(w)|\le300B(|w|+1)^2$. Since $|w|+1\le5/4+|t|+7/10+1<|t|+3$, take $M=300B(|t|+3)^2$. At the center, $\Re z_t=5/4>1$, so the Euler input gives $F_\chi(z_t)=(z_t-1\text{ or }1)\cdot L(a_\chi,z_t)$ with $|L(a_\chi,z_t)|\ge((5/4-1)/(5/4))^2=1/25$ and $|z_t-1|\ge\Re(z_t-1)=1/4$. Hence $|f(0)|\ge1/100$, in particular $f(0)\ne0$.

The logarithmic budget is paid by $\ell(t)$ alone. Put $X=B(|t|+2)$, so $\ell(t)=\log X$ and $X\ge8$ because $B\ge4$. Then $\log X\ge1$. Also $(|t|+3)^2\le\tfrac94(|t|+2)^2$ and $X^2\ge4B(|t|+2)^2$, so $300B(|t|+3)^2\le675B(|t|+2)^2\le\tfrac{675}{4}X^2\le\tfrac{8^5}{100}X^2\le\tfrac1{100}X^7$, using $8^5\le X^5$. Dividing by $|f(0)|\ge1/100$ gives $M/|f(0)|\le X^7$ and
$$
1+L\le1+7\log X\le8\,\ell(t).
$$

Apply Theorem 1 with $r=5/7$, $R=6/7$. The orders are unchanged by the affine substitution, $m_f(z)=m_{F_\chi}(z_t+\rho z)$ (`analyticOrderNatAt_comp_affine`, `:11–19`), and $|z|\le6/7$ corresponds exactly to $|w-z_t|\le\rho\cdot6/7=3/5$. The map is injective, so the finite sum over $Z_{6/7}$ is the finite sum over $W_t$, and $\sum m\le C_0(1+L)\le8C_0\ell(t)\le C\ell(t)$. For $|s-z_t|\le1/2$ put $z=(s-z_t)/\rho$, so $|z|\le5/7$. The chain rule gives $f'(z)=\rho F_\chi'(s)$, and $m/(z-z_w)=\rho\,m/(s-w)$ for $w=z_t+\rho z_w$. Therefore
$$
\rho\left|\frac{F_\chi'(s)}{F_\chi(s)}-\sum_{w\in W_t}\frac{m_{F_\chi}(w)}{s-w}\right|\le8C_0\,\ell(t),
$$
and $8/\rho=80/7\le12$. $\square$

**Remarks.**

1. *The three radii.* The nesting is $1/2<3/5<7/10$, and the fourth radius is the analyticity margin: the growth disk of radius $7/10$ reaches $\Re w=11/20$, inside the continuation region $\Re w>1/2$ and exactly at the edge of the growth clause. In unit-disk coordinates these are $5/7<6/7<1$. Lemma 2 needs $R<1$ to make the count finite and to turn $\prod|w|^{m}\le R^N$ into a logarithm. Theorem 1 needs $1-R>0$ on the unit circle to bound $g$. Lemma 3 needs $R-r>0$ for the Cauchy circle. With $r=5/7$ and $R=6/7$, $c_1=\log(7/6)\approx0.154$, $c_2=\log7\approx1.946$, $A=8\cdot(6/7)\cdot49=336$, $C_0\approx4584$ and $C\approx5.5\times10^4$. The archive states $C$ existentially; the numerical value is our reading of the proof, not a declared constant.

2. *Multiplicity.* Orders enter at three places: in $P$, in $|f(0)|\le R^N|g(0)|$, and in $|g(u)|\le M/(1-R)^N$. A zero of order $k$ at $w$ costs $k$ factors $R$ in the count and $k$ factors $1/(1-R)$ in the remainder budget. Both are paid by the same $L$, since $N\le L/c_1$. The second calculation above shows that counting a double zero once leaves an unbounded error near the zero.

3. *Boundary zeros.* The zero set uses the closed disk $|w|\le R$, so a zero on the circle $|w|=R$ is in the finite sum. The remainder $g'/g$ is estimated on the open disk $|z|<R$, where $g$ has no zero, and evaluated on $|z|\le r<R$. A zero of $f$ with $R<|w|\le1$ stays inside $g$ and is paid by the remainder, as in the first calculation. The evaluation hypothesis $f(z)\ne0$ excludes only the points of the finite sum.

4. *Dependence on conductor and height.* The constant $C$ is absolute. The conductor $B$ and the height $t$ enter only through $M/|f(0)|\le X^7$, with $X=B(|t|+2)$, which is where $\ell(t)$ comes from. The lower bound $|f(0)|\ge1/100$ is uniform because the center has real part $5/4$, where the Euler input gives a product lower bound independent of $\chi$. For the principal character the removed pole contributes the factor $|z_t-1|\ge1/4$ rather than a singularity.

5. *Classical shape.* Montgomery and Vaughan, *Multiplicative Number Theory I*, Lemma 6.3 (p. 170), is the same statement with an unspecified constant depending on $r$ and $R$, proved from Jensen's inequality (Lemma 6.1, p. 168) and the Borel–Carathéodory lemma (Lemma 6.2, p. 169). The archive spells out the Jensen-type reflected-factor count in Lemma 2 and uses the Mathlib Borel–Carathéodory estimate. The [Chapter 3 disk Jensen companion](DISK_JENSEN_FORMULA_AND_ZERO_COUNT_TEXTBOOK_EN.md) computes the exact boundary logarithmic mean and relates its zero weights to the count in Lemma 2. The proof of Lemma 6.1 on pp. 168–169 also uses reflected factors and maximum modulus. Their application to $\zeta$ uses $R=5/6$ and $r=2/3$, which are the radii the archive passes to the same `main` for its Riemann zeta and Dirichlet local zero sums. The disk theorem of Chapter 4, Lemma 4.11.1, is a different production for the `TailBox` component, with fixed ratios $r/3$ and $r/6$ and a Schwarz-lemma proof; it is not used here.

6. *Return to §§17.4.10–17.4.11.* Theorem 2 is the declaration consumed in Lemma 1 of §17.4.10 and in the subtracted logarithmic derivative of §17.4.11. With $C$ read as $12C_0$, the constant of `logDeriv_sub_exceptional_le` is $C_1+4C_1/c_0+10+K_1+3$ with $C_1=12C_0$, and the uniform constants $K_2$, $C_7$ of the endpoint formula follow as written there. Nothing in this subsection changes those derivations.

**Reading boundary.** Local R3 covers `LogDerivZeros.main` with `exists_factor`, `norm_logDeriv_le`, `norm_le_of_sphere` and `norm_one_sub_conj_mul`, the one-point stripping `exists_factor_order`, and the specialization `HkLocal.logDeriv_local` with `analyticOrderNatAt_comp_affine`. The two declaration-level inputs are **rayClassLFunctionFamily_continuation_growth** and **rayClassFamily_logDeriv_re_gt_one**; the continuation proof is read in [§17.4.13](#17413-mellin-continuation-and-uniform-growth-in-the-ray-class-family), and the Euler proof is read in [§17.4.14](#17414-euler-nonvanishing-and-the-center-of-the-local-disk). Mathlib's `Complex.borelCaratheodory_zero`, `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, `AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected`, the codiscrete finiteness lemma, the exactness of differentiable functions on balls and the `logDeriv` algebra are used at declaration level. [Montgomery–Vaughan, Chapter 6](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/10.0_pp_168_198_The_Prime_Number_Theorem.pdf) · [Mathlib Borel–Carathéodory](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Complex/BorelCaratheodory.html) · [Archive source map](../sources/SOURCES.md#p13-ray-class-local-zero-formula)

### 17.4.13 Mellin continuation and uniform growth in the ray-class family

The disk in §17.4.12 extends to the left of absolute convergence. Its analytic input comes from counting ideals in each ray class. Every class has the same linear main term. Character summation cancels it in the nonprincipal branch and gives a simple pole in the principal branch. The error in the class counts controls the regularized function throughout the closed disk.

**Worked examples. [Expository]** Take the finite ray modulus $8$ over $\mathbb Q$. The ray group identifies opposite odd residues, giving class $0$ for $\{1,7\}$ and class $1$ for $\{3,5\}$, with addition modulo $2$. The class coefficients are the indicators of those residues. Take $\kappa=1/4$ and $B=4$ for both characters. For $x=8k+r$, $0\le r<8$, the count error in each class is the count in the first $r$ positions minus $r/4$, of modulus at most $2$.

1. *Principal character.* The count is $A_1(x)=\lfloor(x+1)/2\rfloor$, so $r_1=2\kappa=1/2$ and $|A_1(x)-x/2|\le1/2$. The series for $\Re s>1$ is $(1-2^{-s})\zeta(s)$ by removal of the even terms. In terms of the Mellin integral $J_1$ below, the regularization is $F_1(s)=s/2+(s-1)sJ_1(s)$. Thus $F_1(1)=1/2$ and $1/2$ is the original pole residue. Take $c=5/4+i$ and $s=c+(7/10)z$ with $|z|\le1$. At the left boundary $z=-1$ we have $s=11/20+i$. The bounded count error gives $|J_1(s)|\le(1/2)/(11/20)=10/11$ there and on the whole disk. The triangle inequality gives $|s|\le59/20$ and $|s-1|\le79/20$. Hence $|F_1(s)|\le59/40+(79/20)(59/20)(10/11)<13$. The family allowance is $300\cdot4\cdot(1+3)^2=19200$. At the center, the regularizing multiplier has modulus $|c-1|=\sqrt{17}/4\ge1/4$.
2. *Nonprincipal character.* Take $\chi(0)=1$ and $\chi(1)=-1$. The signs at $1,3,5,7$ are $1,-1,-1,1$, so $r_\chi=0$ and the successive running totals in each block are $0,1,0,-1,0$. Thus $|A_\chi|\le1$ and $F_\chi(s)=sJ_\chi(s)$. Partial summation at $1$ identifies $F_\chi(1)$ with the convergent signed reciprocal sum. Integrating each block of the geometric series on $[0,1]$ gives $F_\chi(1)=\int_0^1(1-u^2)/(1+u^4)\,du=\log(1+\sqrt2)/\sqrt2$. Each block contributes the integral of $u^{8k}(1-u^2)(1-u^4)\ge0$, and an antiderivative of the summed integrand is $\operatorname{artanh}(\sqrt2\,u/(1+u^2))/\sqrt2$. Now take $c=5/4-i$ with the same radius. The left boundary is $11/20-i$ and throughout the closed disk $|J_\chi(s)|\le20/11$. Hence $|F_\chi(s)|\le59/11<19200$. The center multiplier is $1$. Both examples have $X=B(|t|+2)=12$ and the same positive margin $11/20-1/2=1/20$ at the closed boundary. Invoking the same Euler center input as the consumer gives $|f(0)|\ge1/100$ in the principal case and $|f(0)|\ge1/25$ in the nonprincipal case. In both cases $100M=1920000<12^7=35831808$.

**Definitions.** In an `LFam`, let $G$ be the finite additive class group, $B\ge4$ the common size parameter with $|G|\le B$, and $1/B\le\kappa\le4$ the class density. Write $a_g(n)\ge0$ for the class coefficients. Its count field is $|A_g(x)-\kappa x|\le10\sqrt x$ for $x\ge1$, where $A_g(x)=\sum_{1\le n\le x}a_g(n)$. Set $a_\chi(n)=\sum_g\chi(g)a_g(n)$, $A_\chi(x)=\sum_{1\le n\le x}a_\chi(n)$ and $r_\chi=\kappa\sum_g\chi(g)$. Set $E_\chi(x)=A_\chi(x)-r_\chi x$ and $J_\chi(s)=\int_1^\infty E_\chi(x)x^{-s-1}\,dx$, with the real logarithm for positive $x$. These give the archive's twisted coefficients, residue and Mellin integral. Write $\ell(t)=\log(B(|t|+2))$. [Archive source map](../sources/SOURCES.md#p13-ray-class-mellin-continuation-and-growth)

**Lemma (Mellin transform of the count error). [Lean, read]** Under these hypotheses, $r_1=\kappa|G|$, $r_\chi=0$ for $\chi\ne1$, and $|r_\chi|\le4B$. The function $J_\chi$ is holomorphic for $\Re s>1/2$, with $|J_\chi(s)|\le10B/(\Re s-1/2)$. For $\Re s>1$ the absolutely convergent Dirichlet series is $L_\chi(s)=sJ_\chi(s)+sr_\chi/(s-1)$.

*Proof.* Translating the character sum by an element where $\chi$ differs from $1$ proves its vanishing in the nonprincipal case. For the principal character the sum is $|G|$. The residue bound follows from $\kappa\le4$ and $|G|\le B$. Now $E_\chi(x)=\sum_g\chi(g)(A_g(x)-\kappa x)$, so unit modulus gives $|E_\chi(x)|\le10|G|\sqrt x\le10B\sqrt x$. The count is a measurable step function. Taking absolute values in the integral reduces the bound to $10B\int_1^\infty x^{-\Re s-1/2}\,dx$.

Near a point with real part greater than $1/2$, choose a neighborhood with $\Re s\ge1/2+\eta$ for some $\eta>0$. The integrand and its complex derivative have the integrable majorants $10B x^{-1-\eta}$ and $10B x^{-1-\eta}\log x$, so one can differentiate under the integral. The formal proof uses the indicator of $(1,\infty)$, which vanishes near zero and has the square-root bound at infinity. It applies Mellin differentiability at $-s$ and composes with negation.

Positivity and the count give $\sum_{n\le x}|a_\chi(n)|\le\sum_g A_g(x)\le14|G|x$. For coefficients $b(n)$ with partial sum $S_b(x)$, finite partial summation writes $\sum_{n=1}^N b(n)n^{-s}=S_b(N)N^{-s}+s\int_1^N S_b(x)x^{-s-1}\,dx$. First use $b(n)=|a_\chi(n)|$ and the real exponent $\Re s>1$ to get absolute convergence. Then use $a_\chi$ and the complex exponent. The linear bound makes the endpoint term vanish as $N$ tends to infinity. Splitting the integral at the linear main term gives the asserted identity since $\int_1^\infty x^{-s}\,dx=1/(s-1)$. $\square$

**Theorem (regularized continuation and uniform disk bound). [Lean, read]** For an `LFam` with the count and size fields above, let $F_1(s)=r_1s+(s-1)sJ_1(s)$ and $F_\chi(s)=sJ_\chi(s)$ for $\chi\ne1$. These are holomorphic on $\Re s>1/2$. On $\Re s>1$ they agree with $(s-1)L_1(s)$ and $L_\chi(s)$ respectively. The principal continuation has a simple pole at $1$ with residue $r_1$, and the nonprincipal continuation is holomorphic there. For $\chi^2=1$ we have $F_\chi(\bar s)=\overline{F_\chi(s)}$ on the continuation domain. Uniformly in the family and the character, for $\Re s\ge11/20$ one has $|F_\chi(s)|\le300B(|s|+1)^2$. Consequently $f(z)=F_\chi(5/4+it+(7/10)z)$ is analytic on a neighborhood of $|z|\le1$ and satisfies $|f(z)|\le M=300B(|t|+3)^2$ there on the closed disk. With the separate Euler lower bound at the center as in §17.4.12, $1+\log(M/|f(0)|)\le8\ell(t)$.

*Proof.* The lemma supplies holomorphy and the agreement with the series. Since $F_1(1)=r_1=\kappa|G|>0$, dividing by $s-1$ recovers the stated pole. When $\chi^2=1$, the values of $\chi$ lie in $\{1,-1\}$, so $E_\chi$ and $r_\chi$ are real. Conjugation commutes with the integral and replaces $s$ by $\bar s$ in the kernel. The archive also states this identity for its totalized integral definition outside the continuation domain.

On the closed growth half-plane $\Re s-1/2\ge1/20$, so $|J_\chi(s)|\le200B$. Write $u=|s|$. The nonprincipal bound is $200Bu$. For the principal branch, $|s-1|\le u+1$ and $|r_1|\le4B$ give $200Bu(u+1)+4Bu$. Both bounds are at most $300B(u+1)^2$ for $u\ge0$. These are the two branches of `RayCont.continuation_growth`. [Archive source map](../sources/SOURCES.md#p13-ray-class-mellin-continuation-and-growth)

For the consumer `HkLocal.logDeriv_local`, write $c=5/4+it$ and $\rho=7/10$. On $|z|\le1$, $\Re(c+\rho z)\ge5/4-7/10=11/20>1/2$ and $|c+\rho z|+1\le5/4+|t|+7/10+1=|t|+59/20\le|t|+3$. This proves the neighborhood and growth requirements, including the closed left edge. At $z=0$ we are at $\Re c=5/4>1$, where the series agreement applies. The separate Euler input gives $|L_\chi(c)|\ge((5/4-1)/(5/4))^2=1/25$. The regularizing multiplier is at least $1/4$ in modulus in either branch, so $|f(0)|\ge1/100$.

With $X=B(|t|+2)\ge8$, the inequalities $(|t|+3)^2\le(9/4)(|t|+2)^2$ and $B\le B^2/4$ give $M/|f(0)|\le100M\le16875X^2\le X^7$. Now $\log X\ge1$ gives the desired logarithmic budget. The inherited disk result uses radii $5/7$ and $6/7$ in the $z$ coordinate, corresponding to $1/2$ and $3/5$ in the $s$ coordinate. Its error scales by $1/\rho$, so the inherited constant $C_0$ gives $(8/\rho)C_0=(80/7)C_0\le12C_0$. The zero count uses $8C_0$ before the common enlargement. $\square$

**Notes.**

1. *Verifying the example family.* Take $\lambda_g(n)=\Lambda(n)$ for odd $n$ in class $g$ and zero otherwise. The support checks the values at $0$ and $1$, nonnegativity, and $\sum_g\lambda_g(n)\le2\Lambda(n)$. At odd $n$, class addition and $\sum_{d\mid n}\Lambda(d)=\log n$ verify the class convolution. At even $n$ the odd-supported products vanish. For the square field, convolution of the principal sequence with a real twisted sequence at odd $n$ is $\prod_{p^e\parallel n}(1+\chi(p)+\cdots+\chi(p)^e)$. The factors are nonnegative for $\chi(p)=\pm1$ and at least $1$ at $n^2$. At positive even $n$ and at $0$, the support gives zero. This checks both square inequalities. For the exponential field, the two geometric series in each class sum to $\cosh(kv)/\sinh(4v)$ for $0<v\le1$, with $k=3$ and $1$ for the respective classes. Over the denominator $4v\sinh(4v)\ge16v^2$, the numerator of the difference from $1/(4v)$ has modulus at most $4v(9v^2/2)\cosh(4)+(4v)^3\cosh(4)/6$ by Taylor's theorem. Hence the difference is at most $((9/8)+(2/3))\cosh(4)\,v<4^{10}v$. Together with the count, $|G|=2\le B$ and $\kappa=1/B=1/4$, this checks the family fields.
2. *The modulus in the actual ray family.* For the imaginary quadratic construction, $d=|D_K|$ and the modulus is $m\mathcal O_K$, with $d$ prime, $d\equiv3\bmod4$, $d\ge100$ and $m\ge3$. The archive assigns $B=4dm^2$ and $\kappa=2\pi/(\sqrt d\,m^2)$. Each primitive inducing conductor divides the fixed modulus of norm $m^2$. Thus the proof budgets the discriminant and full modulus simultaneously, with the same $B$ for every character, as in [§17.4.9](#1749-the-finite-character-projection-onto-the-principal-ray). The modulus variable in the construction is distinct from the disk allowance $M$. The small rational examples instantiate the abstract family. [Zaman, §2.1, p. 6](https://arxiv.org/pdf/1502.05679v4) · [Archive source map](../sources/SOURCES.md#p13-ray-class-mellin-continuation-and-growth)
3. *Uniformity and scope.* A pointwise estimate with its constant chosen after the character or family can contribute an uncontrolled $\log C_{\mathcal F,\chi}$ to the disk budget. An estimate only at the center leaves the closed circle uncontrolled. The supplied bound holds for the entire circle, with the same numerical constant before every choice of family, character, height and disk coordinate. The holomorphy assertion concerns $\Re s>1/2$. The classical fractional-part integral for $\zeta$ illustrates the summatory-error calculation. Zaman gives the classical primitive Hecke functional equation and a conductor-dependent convexity estimate. [NIST DLMF 25.2.8](https://dlmf.nist.gov/25.2.E8) · [Zaman, §2.1 and Lemma 2.1, pp. 6–7](https://arxiv.org/pdf/1502.05679v4)
4. *Reading boundary.* Local R3 covers the complete continuation and growth proof and its in-file helpers, the exporting wrapper and the direct consumer interface. The disk zero sum and its constants are inherited from §17.4.12. The Euler producer is read in [§17.4.14](#17414-euler-nonvanishing-and-the-center-of-the-local-disk). The concrete family's count and arithmetic suppliers retain their separate read boundaries. Imported Mathlib theorems are used through their statements. [Archive source map](../sources/SOURCES.md#p13-ray-class-mellin-continuation-and-growth)

### 17.4.14 Euler nonvanishing and the center of the local disk

The local zero formula needs a quantitative nonzero value at $c=5/4+it$. At this center the class convolution gives a differential equation for the twisted series. Normalizing its solution at the far right produces a logarithm. Comparison with the real zeta series bounds its real part from below, while differentiation gives the weighted series used in the endpoint formula.

**Worked examples. [Expository]** Use the finite ray modulus $8$ over $\mathbb Q$ with no real place in the modulus. Its classes are the two pairs of opposite odd residues $\{1,7\}$ and $\{3,5\}$. This is the family verified in §17.4.13, with $B=4$, $\kappa=1/4$, $a_g(n)$ the class indicator and $\lambda_g(n)=a_g(n)\Lambda(n)$. The principal conductor is $1$. The sign character has conductor $8$, since it takes opposite values at $1$ and $5$, which agree modulo $4$.

Write $x_p=p^{-5/4}$. For either character at $c=5/4+it$, each inverse factor has modulus at least $(1+x_p)^{-1}\ge1-x_p$. Absolute convergence allows passage from the finite inequalities to the full tail

$\displaystyle \left|\prod_{p>5}(1-\chi(p)p^{-c})^{-1}\right|\ge\prod_{p>5}(1-x_p)\ge\frac{1}{5(1-x_2)(1-x_3)(1-x_5)}.$

Here the tail product on the right equals $\zeta(5/4)^{-1}/[(1-x_2)(1-x_3)(1-x_5)]$ and the integral test gives $\zeta(5/4)\le5$.

1. *Principal character at height zero.* The prime $2$ is omitted, so its factor is $1$. At $3$ and $5$ the factors at $c=5/4$ are $(1-x_3)^{-1}$ and $(1-x_5)^{-1}$. Summing the powers of these primes gives the weighted contribution $(\log3)x_3/(1-x_3)+(\log5)x_5/(1-x_5)$. The full principal series is $(1-2^{-s})\zeta(s)$. The regularization at the center gives $f(0)=L_1(5/4)/4$ and the pole correction in the weighted identity is $1/(c-1)=4$. Multiplying the finite factors and the tail bound gives $|f(0)|\ge1/[20(1-x_2)]>1/20$. With the inherited $M=10800$ this yields $M/|f(0)|<216000<8^7$, with $\ell(0)=\log8$.
2. *Sign character at height one.* Take $c=5/4+i$ and $y_p=x_p e^{-i\log p}$. The prime $2$ is again omitted. Both $3$ and $5$ have sign $-1$, so their factors are $(1+y_3)^{-1}$ and $(1+y_5)^{-1}$. The squared modulus of each is $(1+2x_p\cos(\log p)+x_p^2)^{-1}$, hence its modulus is at least $(1+x_p)^{-1}$. The weighted contribution of each is $-(\log p)y_p/(1+y_p)$ by the geometric series. Here $f(0)=L_\chi(c)$. The two finite bounds and the tail give $|f(0)|\ge1/[5(1-x_2)(1-x_3^2)(1-x_5^2)]>1/5$. With $M=19200$ this gives $M/|f(0)|<96000<12^7$, with $\ell(1)=\log12$.

**Definitions.** Fix a single §17.4.13 family $\mathcal F$, with finite additive group $G$, common budget $B\ge4$, $|G|\le B$, and $1/B\le\kappa\le4$. Keep all the `LFam` fields, including the exponential estimate and the two real-character square inequalities. For the Euler calculation we use the class counts and $a_g(n)\ge0$, $a_g(0)=0$, $a_0(1)=1$, $a_g(1)=0$ for $g\ne0$, together with

$\displaystyle \lambda_g(n)\ge0,\qquad \sum_g\lambda_g(n)\le2\Lambda(n),\qquad a_g(n)\log n=\sum_{h\in G}\sum_{de=n}\lambda_h(d)a_{g-h}(e)\quad(n\ge1).$

Here $\Lambda(p^k)=\log p$ on positive powers of rational primes and is zero elsewhere. For any character $\chi$ of $G$, write $a_\chi(n)=\sum_g\chi(g)a_g(n)$ and $\lambda_\chi(n)=\sum_g\chi(g)\lambda_g(n)$. Put $L_\chi(s)=\sum_{n\ge1}a_\chi(n)n^{-s}$ and $D_\chi(s)=\sum_{n\ge1}\lambda_\chi(n)n^{-s}$, with the real logarithm for positive bases. Keep the same $F_\chi$ as in §17.4.13, with its series agreement on $\Re s>1$. [Archive source map](../sources/SOURCES.md#p13-ray-class-euler-nonvanishing-and-center-bound)

**Lemma (the exponential from convolution). [Lean, read]** Let $a(n)$ and $b(n)$ have absolutely convergent Dirichlet series $A(s)$ and $D(s)$ for $\Re s>1$. Assume $a(1)=1$, $b(1)=0$ and $a(n)\log n=\sum_{de=n}b(d)a(e)$. Then $H(s)=\sum_{n\ge2}b(n)n^{-s}/\log n$ converges absolutely there, $A=e^H$ and $-A'/A=D$.

*Proof.* Since $\log n\ge\log2$ for $n\ge2$, the series for $H$ converges absolutely. The logarithmic-weight estimate and the termwise derivative theorem are proved in [§17.4.14.1](#174141-why-dirichlet-series-can-be-differentiated-term-by-term). Termwise differentiation gives $H'=-D$ and $A'=-DA$, the latter by the absolutely convergent convolution product. Thus $(Ae^{-H})'=0$ on the connected half-plane. On the real axis as $s$ tends to $+\infty$, the tails are dominated by absolute convergence at $\sigma_0$, so $A(s)$ tends to $1$ and $H(s)$ tends to $0$. The constant is therefore $1$. This is the normalization in the archive's `eq_exp_of_conv`. $\square$

**Theorem (right-half-plane and disk-center supply). [Lean, read]** For every such family, character, and $s$ with $\sigma=\Re s>1$, both $L_\chi$ and $D_\chi$ converge absolutely and

$\displaystyle |L_\chi(s)|\ge\left(\frac{\sigma-1}{\sigma}\right)^2>0,\qquad F_\chi(s)\ne0,\qquad D_\chi(s)=-\frac{F_\chi'(s)}{F_\chi(s)}+\begin{cases}1/(s-1)&\chi=1,\\0&\chi\ne1.\end{cases}$

For the ray-coefficient realization at a fixed modulus $\mathfrak m$, $L_\chi$ is the absolutely convergent Euler product over prime ideals $\mathfrak p\nmid\mathfrak m$. For every real $t$, set $c=5/4+it$ and $f(z)=F_\chi(c+(7/10)z)$. Then $|f(0)|\ge1/100$, with the branch bounds $|c-1|/25$ and $1/25$ for the principal and nonprincipal cases respectively. With the inherited closed-disk allowance $M=300B(|t|+3)^2$,

$\displaystyle 1+\log\frac{M}{|f(0)|}\le8\ell(t),\qquad \ell(t)=\log(B(|t|+2)).$

*Proof.* The absolute convergence of $L_\chi$ is the right-half-plane clause of §17.4.13. The triangle inequality, unit character modulus and positivity of $\lambda_g$ give $|\lambda_\chi(n)|\le2\Lambda(n)$. This implies $\lambda_\chi(1)=0$ and absolute convergence of $D_\chi$, since $\Lambda(n)\le\log n$. Normalization gives $a_\chi(1)=1$. Multiply the class convolution by $\chi(g)$ and sum over $g$. For each $h$, translate to $u=g-h$ and use $\chi(g)=\chi(h)\chi(u)$. It follows that $a_\chi(n)\log n=\sum_{de=n}\lambda_\chi(d)a_\chi(e)$. The lemma gives $L_\chi=e^{H_\chi}$ and $-L_\chi'/L_\chi=D_\chi$, with $H_\chi(s)=\sum_{n\ge2}\lambda_\chi(n)n^{-s}/\log n$.

For the ray realization, $a_g$ counts nonzero integral ideals coprime to $\mathfrak m$ by class and norm. The weight $\lambda_g(n)$ sums $\log N\mathfrak p$ over prime powers $\mathfrak p^k$ of that class and norm. Class and norm multiply and $\log N(\mathfrak p^k)=k\log N\mathfrak p$, so

$\displaystyle H_\chi(s)=\sum_{\mathfrak p\nmid\mathfrak m}\sum_{k\ge1}\frac{\chi([\mathfrak p])^k}{k(N\mathfrak p)^{ks}}.$

The absolute sum before grouping is bounded by $\sum_{n\ge2}2\Lambda(n)n^{-\sigma}/\log n$ using the family weight field. The power series $\sum_{k\ge1}u^k/k$ exponentiates to $(1-u)^{-1}$ for $|u|<1$. Exponentiating the absolutely summable logarithms therefore gives the Euler product with factors $(1-\chi([\mathfrak p])(N\mathfrak p)^{-s})^{-1}$. The weighted series has terms $(\log N\mathfrak p)\chi([\mathfrak p])^k(N\mathfrak p)^{-ks}$ with absolute convergence by the weight bound before division by $\log n$. [Zaman, §2.1, p. 6](https://arxiv.org/pdf/1502.05679v4)

To bound $L_\chi$, put $R_\sigma=\sum_{n\ge2}\Lambda(n)n^{-\sigma}/\log n$. Since $\sum_{d\mid n}\Lambda(d)=\log n$ by prime factorization, the lemma with $a(n)=1$ and $b(n)=\Lambda(n)$ gives $e^{R_\sigma}=\zeta(\sigma)$. By the integral test $\zeta(\sigma)\le1+\int_1^\infty x^{-\sigma}\,dx=\sigma/(\sigma-1)$. The weight bound gives $|H_\chi(s)|\le2R_\sigma$, hence

$\displaystyle |L_\chi(s)|=e^{\Re H_\chi(s)}\ge e^{-2R_\sigma}=\zeta(\sigma)^{-2}\ge\left(\frac{\sigma-1}{\sigma}\right)^2.$

In the principal branch $F_1(s)=(s-1)L_1(s)$ on the open half-plane, and both factors are nonzero there. Differentiating gives $F_1'/F_1=1/(s-1)+L_1'/L_1$. In the other branch $F_\chi=L_\chi$ and $F_\chi'/F_\chi=L_\chi'/L_\chi$. This proves the weighted identity.

At $\sigma=5/4$ the bound for $L_\chi$ becomes $1/25$. The principal multiplier satisfies $|c-1|=\sqrt{1/16+t^2}\ge1/4$, and the other multiplier is $1$. Thus $|f(0)|\ge1/100$. In `HkLocal.logDeriv_local` the projection `.2.1` of `rayClassFamily_logDeriv_re_gt_one` supplies the bound for $L_\chi(c)$ before multiplication. The consumer uses the inherited series agreement to perform the multiplication and prove center nonvanishing. With $X=B(|t|+2)\ge8$,

$\displaystyle \frac{M}{|f(0)|}\le100M\le30000\cdot\frac94 B(|t|+2)^2\le16875X^2\le X^7.$

Here $(|t|+3)/(|t|+2)\le3/2$ and $B\ge4$. Taking logarithms and using $\log X\ge1$ gives the asserted budget. The consumer uses it in the disk theorem of §17.4.12 with the analyticity and growth of §17.4.13. Scaling the derivative remainder by $10/7$ gives $80/7\le12$ after inserting the budget factor $8$, and the unscaled multiplicity count fits the common factor $12$ as well. $\square$

**Notes.**

1. *The producing calls.* `Hk.LogDeriv.logDeriv_F` exports the weighted identity and the bound for $L_\chi$ together. Its `norm_ge_of_conv` uses `eq_exp_of_conv` and the real series comparison `LLower.norm_LSeries_le`. The weighted identity uses `hasDerivAt_of_conv` and the two branches of series agreement. The center bound for $F_\chi$ is proved in the local consumer. The separate `LLower.norm_LFunction_ge` concerns Dirichlet characters and is outside this call chain. The prime-ideal product is the interpretation of the exponential identity for ray coefficients. The formal argument uses the convolution fields of the abstract family. [Archive source map](../sources/SOURCES.md#p13-ray-class-euler-nonvanishing-and-center-bound)
2. *Full modulus and inducing conductor.* For the archive's imaginary quadratic family $\mathfrak m=m\mathcal O_K$ with $m\ge3$, $d=|D_K|\ge100$ prime and $d\equiv3\bmod4$. Its fields include $B=4dm^2$ and $\kappa=2\pi/(\sqrt d\,m^2)$. The uniform lower bound uses the $2\Lambda$ field. Growth and the logarithmic budget use the full $B$. If $\chi^\circ$ denotes the primitive inducing character of conductor $\mathfrak f_\chi\mid\mathfrak m$, passing from its $L$-function to the one at modulus $\mathfrak m$ multiplies by $\prod_{\mathfrak p\mid\mathfrak m,\ \mathfrak p\nmid\mathfrak f_\chi}(1-\chi^\circ(\mathfrak p)(N\mathfrak p)^{-s})$, by canceling the common factors. The principal example exhibits this correction at $2$. The rational examples instantiate the abstract family conditions. [Zaman, §2.1, p. 6 and Lemma 4.1, p. 12](https://arxiv.org/pdf/1502.05679v4)
3. *Domains and reading scope.* The weighted series identity is for $\Re s>1$. In the larger disk the local formula estimates the logarithmic derivative of the continued $F_\chi$ away from its zeros. The pole correction concerns $L_1$. The classical zeta product and differentiated series give the degree-one comparison, and the family square comes from the weight bound $2\Lambda$. Local R3 covers the direct Euler producer and real series comparison, its forwarding statement, and the consumer's center and budget. Continuation, growth and the generic disk theorem are inherited. The count producer `rayCountTheta` is read in [§17.4.15](#17415-ray-class-size-and-theta-counts-at-a-fixed-modulus). The producers `lamRay_props`, `aRay_mul_log` and `conv_real_char` are read in [§17.4.16](#17416-the-ideal-level-weight-lamray-its-convolution-and-the-real-character-square); [§17.4.14.1](#174141-why-dirichlet-series-can-be-differentiated-term-by-term) reads the termwise derivative producer and its direct suppliers. The other imported Mathlib theorems here are used through their statements. [NIST DLMF (25.2.11)](https://dlmf.nist.gov/25.2.E11) · [NIST DLMF (25.2.6)](https://dlmf.nist.gov/25.2.E6) · [Archive source map](../sources/SOURCES.md#p13-ray-class-euler-nonvanishing-and-center-bound)

#### 17.4.14.1 Why Dirichlet series can be differentiated term by term

The exponential identity in [§17.4.14](#17414-euler-nonvanishing-and-the-center-of-the-local-disk) needs two complex derivatives. Differentiating the series with coefficients $a_\chi(n)$ introduces a factor $-\log n$. Differentiating the series with coefficients $\lambda_\chi(n)/\log n$ cancels the logarithm in the denominator. In both cases the difference quotients sample a neighbourhood of the evaluation point. The room to move left within the half-plane gives a single summable bound on that neighbourhood.

**Two calculations at $s=2$.** Write $A_N(s)=\sum_{n=1}^N a_n n^{-s}$. Each term is an exponential in $s$, so $A_N'(2)=-\sum_{n=2}^N a_n(\log n)/n^2$. The examples below use the termwise derivative theorem proved in this section.

1. **Constant coefficients.** With $a_n=1$ for $n\ge1$ and $N=4$, we have
   $$
   A_4(2)=1+\frac14+\frac19+\frac1{16}=\frac{205}{144},
   \qquad
   -A_4'(2)=\frac38\log 2+\frac19\log 3.
   $$
   The value error is between $1/5$ and $1/4$, by integrating $x^{-2}$ from $5$ or $4$ to infinity. For the derivative, put $Q(x)=(\log x+1)/x$. Since $(\log x)/x^2$ decreases on $[4,\infty)$ and its integral from $x$ to infinity is $Q(x)$, we get
   $$
   Q(5)\le -\zeta'(2)-\left(\frac38\log 2+\frac19\log 3\right)\le Q(4).
   $$
   The sign of the omitted derivative is negative. The absolute convergence threshold is $1$ by the $p$-series test, and the same test along the real axis gives ordinary threshold $1$. The derivative agrees with the classical zeta formula. [DLMF (25.2.6)](https://dlmf.nist.gov/25.2.E6)

2. **The real nonprincipal character modulo $4$.** Put $\chi_{-4}(2k)=0$ and $\chi_{-4}(2k+1)=(-1)^k$ for $k\ge0$. The first four odd terms give
   $$
   A_7(2)=1-\frac19+\frac1{25}-\frac1{49},\qquad
   A_7'(2)=\frac{\log 3}{9}-\frac{\log 5}{25}+\frac{\log 7}{49}.
   $$
   The next nonzero coefficient is $+1$ at $9$. Both $x^{-2}$ and $(\log x)x^{-2}$ are decreasing to zero on $[9,\infty)$. The alternating-series bound therefore gives
   $$
   0\le L(2,\chi_{-4})-A_7(2)\le\frac1{81},
   \qquad
   -\frac{\log 9}{81}\le L'(2,\chi_{-4})-A_7'(2)\le0 .
   $$
   These finite expressions and remainders give enclosing intervals using only real logarithms and rational operations. Absolute values erase the alternating signs, and $\sum_{n\ {\rm odd}}n^{-\sigma}$ has threshold $1$ by comparison with $\sum_{k\ge1}k^{-\sigma}$ for positive $\sigma$ and by the term test for $\sigma\le0$. The ordinary threshold is $0$. Indeed, the partial sums of the character have absolute value at most $1$. For $\sigma=\Re s>0$, partial summation gives convergence, since $x^{-s}\to0$ and $\int_1^\infty |s|x^{-\sigma-1}\,dx$ is finite. For $\sigma\le0$ the odd terms fail to tend to zero. In particular the series converges in the ordinary sense at $s=1$, where its absolute series diverges. [DLMF (25.15.1)](https://dlmf.nist.gov/25.15.E1)

**Definitions.** Let $a:\mathbb N\to\mathbb C$. For $n\ge1$ use $n^{-s}=\exp(-s\log n)$ with the real logarithm. The term at $n=0$ is identically zero for every $a_0$. The term at $n=1$ is the constant $a_1$, and its derivative is zero because $\log 1=0$. Write $D_a(s)=\sum_{n\ge1}a_n n^{-s}$ in its region of absolute convergence. Mathlib's total function `LSeries a` uses the unordered sum of these terms, and `LSeriesSummable a s` means summability of that term family. Over $\mathbb C$ this is absolute convergence.

The **ordinary abscissa** $\sigma_c$ is the infimum of the real parts of points at which the positive-integer partial sums converge in their given order. The **absolute abscissa** is
$$
\sigma_a=\inf\left\{x\in\mathbb R:\sum_{n\ge1}|a_n|n^{-x}<\infty\right\}
\quad\text{in }[-\infty,\infty].
$$
The modulus $|n^{-s}|=n^{-\Re s}$ makes the absolute test independent of height. Both convergence regions contain the open half-plane to the right of their respective abscissae and exclude all points strictly to the left. For ordinary convergence this follows from partial summation applied to the bounded partial sums of $a_n n^{-s_0}$ at any convergence point $s_0$, using the integrable derivative of $x^{-(s-s_0)}$ when $\Re(s-s_0)>0$. For absolute convergence it follows by termwise comparison with the absolute series at a smaller real exponent. Thus $\sigma_c\le\sigma_a$. Each finite abscissa leaves a boundary line whose convergence must be checked separately. The classical theorem for ordered series gives termwise differentiation even on $\Re s>\sigma_c$. The pinned Mathlib theorem concerns absolute summation, with the hypothesis $\Re s>\sigma_a$. [Hardy and Riesz, Ch. I, Theorems 2–4, pp. 3–5 and §7, Theorem 8, p. 8](https://assets.cambridge.org/97811074/93872/excerpt/9781107493872_excerpt.pdf) · [Montgomery and Vaughan, §1.2, (1.8)](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/05.0_pp_1_34_Dirichlet_series_I.pdf)

**Lemma (logarithmic weights on an interior half-plane).** Let $u$ be real with $\sum_{n\ge1}|a_n|n^{-u}<\infty$. Fix $v>u$, write $\delta=v-u$, and take an integer $m\ge0$ and $N\ge1$. Put $T_u(N)=\sum_{n>N}|a_n|n^{-u}$. On the whole closed half-plane $\Re s\ge v$,
$$
\sum_{n>N}|a_n|(\log n)^m|n^{-s}|
\le C_m(\delta/2)(N+1)^{-\delta/2}T_u(N),
\qquad
C_0(b)=1,\quad C_m(b)=\left(\frac{m}{eb}\right)^m\quad(m\ge1).
$$

*Proof.* For $b>0$, the maximum of $t^m e^{-bt}$ for $t\ge0$ is $C_m(b)$, attained at $t=m/b$ if $m>0$. Use $t=\log n$ to absorb the logarithm into half the spare power of $n$. For each $n>N$ the other half gives $n^{-\delta/2}\le(N+1)^{-\delta/2}$. Summing the inequalities proves the estimate. For $m=0$ one may also use the sharper factor $(N+1)^{-\delta}$. In particular, the tails of the functions and of every fixed formal derivative tend uniformly to zero on this half-plane. Every nonempty compact subset of $\Re s>\sigma_a$ lies in one such closed half-plane, by taking $v$ to be its minimum real part and choosing an absolute convergence point $u<v$. $\square$

**Theorem (the pinned derivative statement). [Lean, read]** For all $a:\mathbb N\to\mathbb C$ and $s\in\mathbb C$ with $\sigma_a<\Re s$, the series with coefficients $(\log n)a_n$ is absolutely summable at $s$ and
$$
D_a'(s)=-\sum_{n\ge2}\frac{(\log n)a_n}{n^s}.
$$
The Lean conclusion is `HasDerivAt (LSeries a) (-LSeries (LSeries.logMul a) s) s` under `LSeries.abscissaOfAbsConv a < s.re`. Absolute summability of the derivative terms is the other projection of the same production lemma. The domain is all of $\mathbb C$ for $\sigma_a=-\infty$ and empty for $\sigma_a=+\infty$. For example the positive-integer coefficient supported at $1$ gives the first case, while $a_n=n^n$ for $n\ge1$ gives the second by the term test. [Pinned source and direct suppliers](../sources/SOURCES.md#p13-termwise-differentiation-of-dirichlet-series)

*Proof.* Choose a real absolute convergence point $u<\Re s$. Take $v$ strictly between $u$ and $\Re s$, and a closed disk about $s$ lying in $\Re z\ge v$. The previous lemma shows uniform convergence of $A_N$ and $A_N'$ there, to $D_a$ and a continuous function $G$, respectively. For complex $h$ small enough that the segment from $s$ to $s+h$ lies in the disk, the fundamental theorem of calculus on that segment gives
$$
A_N(s+h)-A_N(s)=h\int_0^1 A_N'(s+th)\,dt .
$$
The uniform error bound lets us pass to the limit in this equality. After division by $h\ne0$, continuity of $G$ gives the limit $G(s)$ as $h\to0$. Each finite derivative differentiates $\exp(-s\log n)$, with the exceptional terms at $0$ and $1$ as above. This proves the stated sign and formula.

In the pinned production body, `LSeriesSummable_lt_re_of_abscissaOfAbsConv_lt_re` supplies $u$. The proof takes the open half-plane $\Re z>v$ and bounds the original terms by their norms at $u$. A uniform summation lemma bounds any finite-set complement by the corresponding tail of the common majorant. The complex limit theorem then gives the derivative by Cauchy's formula. In particular, an error at most $\varepsilon$ on a circle of radius $r$ gives a derivative error at most $\varepsilon/r$ at its centre, by the length $2\pi r$ of the circle and the denominator of modulus $r^2$ in the derivative formula. Mathlib uses this comparison on circles contained in a neighbourhood of a compact set. The passage from the resulting derivative limit to the derivative of the function limit is proved in [Chapter 4, §4.10.33](04-auxiliary-prime-pairs-and-host-fields.md#p13-derivative-limit). The explicit logarithmic estimate above gives a second way to see the control and yields a cutoff error for each derivative order. $\square$ [Pinned source and direct suppliers](../sources/SOURCES.md#p13-termwise-differentiation-of-dirichlet-series)

**Iteration.** For every fixed integer $m\ge1$, on the same open half-plane,
$$
D_a^{(m)}(s)=(-1)^m\sum_{n\ge2}\frac{(\log n)^m a_n}{n^s}.
$$
To apply the first derivative theorem to the once-weighted coefficients, observe that their absolute abscissa equals $\sigma_a$. The lemma gives convergence at every real exponent strictly above $\sigma_a$. Conversely, $\log n\ge1$ for all sufficiently large $n$, so absolute convergence of the weighted series at any real exponent implies absolute convergence of the original series there. The same argument works for every fixed positive power of the logarithm. Induct on $m$, using the identity on a neighbourhood at each step. For $m=0$ the original series includes $a_1$. The tail constants depend on $m$ and on the real-part gap. These estimates assert convergence for each fixed order on interior compact sets.

**Why the hypotheses matter.**

- **Strict inequality at the abscissa.** Set $a_{2^k}=2^k/k^2$ for $k\ge1$ and $a_n=0$ otherwise. At $s=1$ the absolute series is $\sum_{k\ge1}1/k^2$. To its right the terms are dominated by $1/k^2$. To its left the magnitudes $2^{k(1-\Re s)}/k^2$ fail the term test. Thus $\sigma_a=1$ even though there is absolute convergence at the real boundary point. Its formal derivative there is $-(\log 2)\sum_{k\ge1}1/k$. There is also no finite right derivative of the boundary value. For real $h>0$, the negative of the difference quotient is $\sum_{k\ge1}(1-2^{-kh})/(hk^2)$, whose nonnegative terms on every fixed finite prefix tend to $(\log 2)/k$. Those prefix sums are unbounded as the prefix grows, so the full quotient tends to $-\infty$. This tests the proposed replacement of $<$ by $\le$, even with absolute convergence at the point.

- **Pointwise convergence in place of local uniform convergence.** This tests the holomorphic limit step. For integers $j\ge3$, use the closed disk $|z|\le1/j$ and the compact set $2/j\le |z|\le j$ with an open angular corridor about the angle $1/j$ removed. More precisely retain the angles of circular distance at least $1/(4j^2)$ from $1/j$. The union of the two compact sets has connected complement. The gap between the disk and the annular sector communicates with the exterior through the corridor. The function equal to $z$ near the disk and zero near the sector is holomorphic on the union of two disjoint open neighbourhoods. By [Runge’s polynomial approximation theorem](RUNGE_POLYNOMIAL_APPROXIMATION_TEXTBOOK_EN.md) there is a polynomial $P_j$ approximating it on the union of the two compact sets with uniform error at most $2^{-j}/j$. Every fixed $z\ne0$ lies in the retained sector eventually. For a fixed nonzero angle this follows from $1/j\to0$, and for angle zero it follows from $1/j>1/(4j^2)$. Also $|P_j(0)|\le2^{-j}/j$. Hence $P_j\to0$ pointwise on $\mathbb C$. Cauchy's estimate on $|z|=1/j$ gives $|P_j'(0)-1|\le2^{-j}$, so $P_j'(0)\to1$ while the derivative of the limit is zero. The telescoping series starting with $P_3$ and then using $P_{j+1}-P_j$ is even absolutely convergent at each fixed point, since $P_j$ there is bounded eventually by $2^{-j}/j$. Its derivative series at zero sums to $1$. This is a series of entire functions. For the Dirichlet-series theorem the strict abscissa hypothesis itself produces the needed local control. [Runge's theorem, Debray, Theorem 6.4](https://www.math.purdue.edu/~adebray/lecture_notes/116notes.pdf)

**The two calls in the ray-class proof.** Retain the original coefficients $a=a_\chi$ and $l=\lambda_\chi$ of the same family in [§17.4.16](#17416-the-ideal-level-weight-lamray-its-convolution-and-the-real-character-square). Write $l_1(n)=l(n)/\log n$ for $n\ge2$ and take $l_1(1)=l_1(0)=0$. In the Lean expression the division is totalized and `Complex.log 0 = Complex.log 1 = 0`, giving these same values. At $1$, the identity $\log n\,l_1(n)=l(n)$ uses $l(1)=0$. At $0$, series congruence ignores the coefficient. The archive's local hypothesis named `l1` is $l(1)=0$.

- For $a$, `absc_lt` turns absolute summability at every $\Re z>1$ into $\sigma_a(a)\le1$, and then into $\sigma_a(a)<\Re s$ at each evaluation point with $\Re s>1$. In `hasDerivAt_of_conv`, Mathlib first gives the derivative with coefficients $-(\log n)a(n)$. The inherited coefficient identity and [the absolute convolution product in Chapter 2](02-functional-equations-and-primitive-characters.md#263-the-möbius-inverse-on-the-open-half-plane) replace this value by $-D_l(s)D_a(s)$. In `logDeriv_F`, the summability for $a$ is the first projection of the right-half-plane agreement from `continuation_growth`. The summability for $l$ comes from the weight bound. The call at line 273 uses precisely those two inputs and the inherited `conv_chi`. Series agreement in a neighbourhood of $s$ then allows the derivative to enter the principal $(s-1)D_a(s)$ branch or the nonprincipal $D_a(s)$ branch.
- For $l_1$, the bound $|l_1(n)|\le |l(n)|/\log 2$ for $n\ge2$ gives absolute summability throughout $\Re z>1$. Consequently `absc_div_lt` supplies $\sigma_a(l_1)<\Re s$. Its signature also carries $l(1)=0$, which is used in `logMul_div` at $1$. In `eq_exp_of_conv` the derivative theorem is applied to $D_{l_1}$ and `logMul_div` rewrites it as $-D_l$. The product rule there uses this derivative and `hasDerivAt_of_conv` together. The previously established exponential identity, nonvanishing and centre estimate remain the results of §17.4.14.

No boundary summability follows from the uniform witnesses on $\Re z>1$. Continuation and zero analysis use their own inputs. The local source reading covers the pinned differentiation bodies and the displayed calls. Deeper imported complex-analysis results retain their [Lean] status and independent review of this subsection and Main kernel replay remain [Open]. [Pinned source and direct consumers](../sources/SOURCES.md#p13-termwise-differentiation-of-dirichlet-series)

### 17.4.15 Ray-class size and theta counts at a fixed modulus

[Companion on the ordinary-class choice and its Chapter 18 consumer](17-coprime-class-representatives.md)

The [periodic ideal-lattice companion](17-periodic-ideal-lattice-sums.md) proves the translated lattice estimate with periodic weights, using the covolume comparison in §17.4.18.1. Its Euclidean Fourier input is proved in the [shifted lattice Poisson companion](17-shifted-lattice-poisson.md#shifted-poisson-theorem). The [Schwartz Fourier companion](17-schwartz-fourier-seminorms.md) proves the weighted derivative estimates that supply decay of the window and its Fourier integral.

The Euclidean [Gaussian frequency cutoff companion](17-gaussian-frequency-cutoffs-and-fourier-exchange.md) follows the separate Bochner exchange and limit for an integrable input and integrable Fourier transform, such as a Schwartz window.

The [Bochner Fubini companion](17-bochner-fubini-from-l1.md) proves the integration theorem and the continuous-linear-map rule used in that exchange.

The input to §17.4.13 is a count **in each ray class**. A finite quotient bounds the number of classes. A different calculation counts the ideals of each norm inside a class. In the imaginary quadratic construction the latter is a count of points in a translated planar lattice. The covolume changes with the chosen ideal representative, and the conversion from generator norm to ideal norm cancels that change. This yields one density for the entire family.

**Examples. [Expository]** All norm fibres in the following examples are given by the formulas below, including empty fibres.

1. *Finite modulus $8$ over $\mathbb Q$.* The ordinary class group is trivial. The four unit residues $1,3,5,7$ split into the unit orbits $\{1,7\}$ and $\{3,5\}$. The image of $\{1,-1\}$ has order two, and the subgroup congruent to $1$ is trivial. For each $n\ge1$, the only ideal of norm $n$ is $(n)$. Its class is determined by the orbit of $n$ for odd $n$. Both fibres are empty at even $n$ and at $n=0$. With inverse-class representatives $(1)$ and $(3)$, the generators are $1+8k$ and $9+24k$ for $k\in\mathbb Z$. Their ideal norms are $|1+8k|$ and $|3+8k|$, respectively. For example, the norm-$7$ generator is $-7$ in the first class and the norm-$5$ generator is $-15$ in the second. Each generator fibre is a singleton whenever its ideal exists. Including the real place instead requires a positive generator. In the residue-sign group the orbits are $\{(r,+),(-r,-)\}$ for each odd $r$, and one obtains four classes with a single positive residue per class.

   For the finite modulus, the densities are $\kappa=2/8=1/4$ and the abstract budget is $B=4$, with $|G|=2$ and $1/B=\kappa$. For $y=8j+r$, $0\le r<8$, the exact counts are $2j+\mathbf1_{r\ge1}+\mathbf1_{r\ge7}$ and $2j+\mathbf1_{r\ge3}+\mathbf1_{r\ge5}$. Their deviations from $y/4$ are at most $2$. The two theta sums are $(e^{-t}+e^{-7t})/(1-e^{-8t})$ and $(e^{-3t}+e^{-5t})/(1-e^{-8t})$, or $\cosh(3t)/\sinh(4t)$ and $\cosh(t)/\sinh(4t)$. For $0<t\le1$ and $k=1,3$, subtract $1/(4t)$ over the denominator $4t\sinh(4t)\ge16t^2$. Taylor's theorem bounds $|4t\cosh(kt)-\sinh(4t)|$ by $(2k^2+64/6)\cosh(4)t^3$. This gives an error bounded by $(9/8+2/3)\cosh(4)t<4^{10}t$. With the real place included, each density is $1/8$, and the theta sum for residue $r$ is $e^{-rt}/(1-e^{-8t})$.

2. *Modulus $3\mathcal O$ over $K=\mathbb Q(\sqrt{-103})$.* Here $d=103$ is prime, $d\equiv3\pmod4$, and $\omega=(1+\sqrt{-103})/2$ has minimal polynomial $X^2-X+26$. It is irreducible modulo $3$, so $\mathcal O/3\mathcal O$ is the field of nine elements. The integer norm of $u+v\omega$ is $(u+v/2)^2+103v^2/4$. It follows that $\mathcal O^\times=\{1,-1\}$, both with distinct images modulo $3$. The congruence subgroup is trivial, and each nonzero residue has trivial stabilizer under the two units. The four residue orbits have representatives $1,\omega,1+\omega,1+2\omega$.

   The ordinary class number is $5$. Indeed the imaginary quadratic Minkowski bound $2\sqrt{103}/\pi<7$ gives an integral ideal of norm at most $6$ in every class. The polynomial has distinct roots $0,1$ modulo $2$, while modulo $3$ and $5$ it is irreducible. With $P=(2,\omega)$ and $\bar P=(2,\omega-1)$, the representatives are therefore $\mathcal O,P,\bar P,P^2,\bar P^2$, since $P\bar P=(2)$. If two of these classes agree, then $P^j$ is principal for some $1\le j\le4$. A generator would have norm $2^j\le16$, hence would be rational by the norm formula. A rational generator has equal valuations at $P$ and $\bar P$, which is impossible. This proves distinctness. The five ideals have bases $(a,\omega-r)$ where $(a,r)=(1,0),(2,0),(2,1),(4,2),(4,3)$, respectively. The last two roots modulo $4$ lift the roots $0,1$ modulo $2$. The ideals they define have index $4$, and containment in the corresponding prime above $2$ and coprimality to its conjugate identify them as the two squares. [Milne, Algebraic Number Theory, §4, Theorem 4.3 and Proposition 4.27](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

   These five ideals $J$ and four residues give all $20$ ray classes. For residue $\rho=u+v\omega$ on the list, the class is $[(\rho)][J]^{-1}$. Let $C_0=v$ and let $A_0$ be the unique integer in $\{0,1,2\}$ congruent to $a^{-1}(u+rv)$ modulo $3$. The complete fibre at norm $n$ is obtained from
   $A=A_0+3m$, $C=C_0+3k$, $m,k\in\mathbb Z$, by imposing
   $n=((aA+(1/2-r)C)^2+103C^2/4)/a$.
   The corresponding ideal is $(aA+(\omega-r)C)J^{-1}$. For instance, $(a,r,\rho)=(1,0,1)$ gives the unit ideal at $n=1$. The choice $(2,0,1)$ gives $A_0=2,C_0=0$ and $A=-1,C=0$ at $n=2$, yielding $(2)P^{-1}=\bar P$. Every ideal in a given fibre occurs once. Its generators with residue in the orbit of $\rho$ occur in opposite pairs, and the residue $\rho$ selects exactly one.

   The theta sum in each class is the sum of $e^{-tn}$ over these $(m,k)$, using the displayed polynomial for $n$. To read its constants set $\ell=(1/2-r)/a$, $\theta_1=(A_0+\ell C_0)/3$ and $\theta_2=C_0/3$. The two quadratic coefficients are $\alpha=9a$ and $\gamma=927/(4a)$, with product $8343/4$. Thus the count and theta densities are $\kappa=2\pi/(9\sqrt{103})$ for all twenty classes. The exact size is $5(9-1)/2=20$, the intermediate bound is $5\cdot9=45$, and the archive takes $B=4\cdot103\cdot9=3708$, with $B\kappa=8\pi\sqrt{103}$. The coefficient of the linear principal-character count is $20\kappa=40\pi/(9\sqrt{103})$. The estimates below give $10\sqrt y$ and $3708^{10}t$ for the two class errors.

**Definitions.** Write $\mathcal O=\mathcal O_K$, let $\mathfrak m$ be a nonzero proper integral ideal, and let $S$ be the set of real places included in the modulus. The ideal group $I^{\mathfrak m}$ consists of fractional ideals with valuation zero at every prime dividing $\mathfrak m$. Divide by the principal ideals generated by elements locally congruent to $1$ at the prime powers in $\mathfrak m$ and positive at every place of $S$. Denote this ray group by $G_{\mathfrak m,S}$ and put $U_{\mathfrak m,S}=\{u\in\mathcal O^\times:u\equiv1\pmod{\mathfrak m},\ \sigma(u)>0\text{ for }\sigma\in S\}$. Congruence for a fractional element is taken in the local rings at the modulus primes. Use $N$ for absolute ideal norm. The coefficient $a_g(n)$ counts nonzero integral ideals $I$ coprime to $\mathfrak m$ with $[I]=g$ and $NI=n$. Put $A_g(y)=\sum_{1\le n\le y}a_g(n)$ and $\Theta_g(t)=\sum_{n\ge0}a_g(n)e^{-tn}$. The archive's finite modulus has $S=\varnothing$ and $\mathfrak m=M\mathcal O$. [Milne, Class Field Theory, Chapter V, §1](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

**Lemma (the two fibres).** The fibre of $G_{\mathfrak m,S}\to\mathrm{Cl}(K)$ over any ordinary class is a torsor for
$((\mathcal O/\mathfrak m)^\times\times\{\pm1\}^{S})/\operatorname{im}(\mathcal O^\times)$,
where units act by their residues and real signs. Consequently
$|G_{\mathfrak m,S}|=h_K\,2^{|S|}N\mathfrak m\prod_{\mathfrak p\mid\mathfrak m}(1-1/N\mathfrak p)/[\mathcal O^\times:U_{\mathfrak m,S}]$.
For a ray class $g$, choose a nonzero integral ideal $J$ coprime to $\mathfrak m$ with ray class $g^{-1}$. Then the generators in
$X_J=\{z\in J:z\equiv1\pmod{\mathfrak m},\ \sigma(z)>0\text{ for }\sigma\in S\}$
map onto the ideals of ray class $g$ by $z\mapsto(z)J^{-1}$. The fibre over an ideal is a free orbit of $U_{\mathfrak m,S}$. Its norm parameter is $|N_{K/\mathbb Q}z|/NJ$.

*Proof.* Every ordinary ideal class has an integral representative prime to the specified primes. For example, take an integral ideal $\mathfrak a$ in its inverse class, choose by approximation an element of $\mathfrak a$ whose valuations at the modulus primes equal those of $\mathfrak a$, and divide its principal ideal by $\mathfrak a$. Approximation also realizes every combination of residue units and real signs by an element of $K^\times$ that is a local unit at the modulus primes. Map its residue and sign tuple to the ray class of its principal ideal. The tuple determines that class, because the ratio of two lifts has residue $1$ and positive signs. The image consists of the ordinary principal classes. A tuple maps to the ray identity exactly when the lift differs from a ray-principal generator by a global unit. This identifies the kernel as the unit image and proves the first assertion by translation in the ray group. The cardinality follows from the Chinese remainder theorem, since the nonunits modulo $\mathfrak p^e$ are the $N\mathfrak p^{e-1}$ multiples of $\mathfrak p$.

An integral representative of any ray class can be obtained by clearing a fractional ideal's denominators with an integral element congruent to $1$ at the modulus primes and positive at $S$. The congruences are compatible by the Chinese remainder theorem, and adding a sufficiently large positive rational integer divisible by all the congruence ideals ensures positivity. With $J$ fixed, $IJ$ is ray principal precisely when $[I]=g$. Its generator is integral and belongs to $J$ since $IJ\subseteq J$. Conversely, $z\in X_J$ is nonzero, and $(z)\subseteq J$ makes $(z)J^{-1}$ integral. It is coprime to $\mathfrak m$ by the local residue of $z$, and its class is $g$. Two such generators give the same ideal exactly when their ratio is a unit of residue $1$ and positive signs. A unit fixing a nonzero element is the identity. Norm multiplicativity gives the asserted parameter. For $S=\varnothing$, choose $z_0\in J$ congruent to $1$, using $J+\mathfrak m=\mathcal O$. Then $X_J=z_0+\mathfrak m J$ by $J\cap\mathfrak m=\mathfrak m J$. For nonempty $S$ take the part of this coset in the required real sign region. $\square$ [Milne, Class Field Theory, Chapter V, Proposition 1.6 and Theorem 1.7](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

**Theorem (the count fields of the concrete family). [Lean, read]** Let $d\ge100$ be prime with $d\equiv3\pmod4$, let $[K:\mathbb Q]=2$ with $x^2=-d$ for some $x\in K$, and fix an integer $M\ge3$. Use the coefficients of a single `RayData K M` at the finite modulus $M\mathcal O$. Put $B=4dM^2$ and $\kappa=2\pi/(\sqrt d M^2)$. Then $|G|\le B$, $B\ge4$, and $1/B\le\kappa\le4$. For each $g$, the norm fibres are finite, the theta sum is absolutely convergent for $t>0$, and

$\displaystyle |A_g(y)-\kappa y|\le10\sqrt y\quad(y\ge1),\qquad |\Theta_g(t)-\kappa/t|\le B^{10}t\quad(0<t\le1).$

*Proof.* The field is imaginary quadratic of discriminant $-d$. The archive identifies $D.G$ with the finite ray quotient by taking an integral representative for each label and using `D.cls_eq` to compare labels. In the fractional group, the inverse of a coprime integral ideal $I$ can be represented by $(b)I^{-1}$ with $b\in I$, $b\equiv1\pmod{M\mathcal O}$, so the identification reaches the whole quotient. The finite ray relation can equally be expressed by cross multiplication with two integral generators congruent to $1$, after clearing local-unit denominators. The lemma gives the size bound $h_KN(M\mathcal O)=h_K M^2$ before the unit and residue savings. The archive instead proves this bound by an injection. It chooses one ideal in each ordinary-class fibre of the ray quotient. A representative $I$ in that fibre is related to the chosen $J$ by $(x)I=(y)J$. Pick $j\in J$ congruent to $1$. Then $yj\in(x)$, so $b=yj/x$ is integral, $(j)I=(b)J$, and $b$ is a unit at the modulus primes. The ordinary class and residue of $b$ distinguish ray classes, because equal residues yield ray-equivalent principal ideals. This is the injection used by `rayNo_bounds`. For degree two the archive's class-number comparison bounds $h_K$ by $s(1+\log s)\le s^2$, where $s=\sqrt{|D_K|}\ge1$ and $\log s\le s-1$. The weaker $h_K\le4|D_K|$ is the bound actually fed to `card_ray_le`. Here $N(M\mathcal O)=M^2$ by the norm of the rational scalar $M$.

For the norm count choose the inverse ray representative $J$ separately for each $g$. In the complex embedding every unit has absolute value $1$. If $u=1+Mw$ with $w\ne0$, then $|u-1|=M|w|\ge M$ by $|w|^2=N_{K/\mathbb Q}w\in\mathbb Z_{\ge1}$, whereas $|u-1|\le2$. Thus $U_{M\mathcal O,\varnothing}=\{1\}$. The ideal-generator map is a bijection, and the affine lattice in the lemma now counts ideals without a multiplicity divisor.

Use a complex embedding and put $L=MJ$, viewed as a lattice in $\mathbb C$. An integral basis of $\mathcal O$ is $1,(1+x)/2$ and has area $\sqrt d/2$. Passing to $L$ multiplies area by the index $M^2NJ$, giving area $V=M^2NJ\sqrt d/2$. The archive supplies a basis $f_1,f_2$ of $L$ with $|f_1|^2\le2V$. One can obtain this inequality by choosing a shortest nonzero vector, which is primitive, completing it to a basis, and changing the second vector by an integer multiple of the first so that its parallel component has length at most $|f_1|/2$. Since the resulting second vector has length at least $|f_1|$, its perpendicular length is at least $\sqrt3|f_1|/2$. This gives the claimed inequality. The change of lattice basis reindexes the whole coset by $\mathbb Z^2$.

Projecting parallel and perpendicular to $f_1$ writes $|z_0+mf_1+kf_2|^2/NJ$ as

$\displaystyle Q(m,k)=\alpha(m+\theta_1+\ell k)^2+\gamma(k+\theta_2)^2,\qquad \alpha=|f_1|^2/NJ,\quad \gamma=V^2/(|f_1|^2 NJ).$

In fact, $\ell$ is the parallel coefficient of $f_2$ along $f_1$, $\theta_1$ the corresponding coefficient of $z_0$, and $\theta_2$ the ratio of the perpendicular components of $z_0$ and $f_2$. The ideal $(f_1)$ is contained in $MJ$, so $|f_1|^2\ge M^2NJ$. The short basis gives $\gamma\ge V/(2NJ)=M^2\sqrt d/4\ge1$. Hence both coefficients are at least $1$ and $\sqrt{\alpha\gamma}=V/NJ=M^2\sqrt d/2$. The norm identity in the lemma shows that $Q$ takes positive integer values and $a_g(n)=\#\{(m,k):Q(m,k)=n\}$. The disk of squared radius $yNJ$ in the generator plane has area $\pi yNJ$. Dividing by $V$ gives exactly $\kappa y$.

To bound the discrete count, set $R=\sqrt{y/\gamma}$. Only rows with $|k+\theta_2|\le R$ contribute, and each row is a bounded interval in the first coordinate. Its integer count differs by at most $1$ from its length $w(k+\theta_2)$, where $w(u)=2\sqrt{\max(0,y-\gamma u^2)/\alpha}$. There are at most $2R+1$ such rows. Compare the shifted sum of $w$ with its integral on consecutive unit intervals whose left endpoints are the sample points. The error lies between the negative of the total increase of $w$ and its total decrease. Indeed on each interval the integral minus the sampled value lies between the negative downward variation and the upward variation there. The function increases to $w(0)$ and then decreases to zero, so either bound has magnitude at most $w(0)$. The integral is $\pi y/\sqrt{\alpha\gamma}$ by rescaling the semicircle. The total error is at most $2R+1+2\sqrt{y/\alpha}\le5\sqrt y$, which implies the archive allowance $10\sqrt y$. This argument also proves finiteness of the positive integer norm fibres. Grouping the points below $y$ by their value of $Q$ gives the finite sum up to $\lfloor y\rfloor$.

For the theta count, Poisson summation for the translated Gaussian gives

$\displaystyle \sum_{m\in\mathbb Z}e^{-s(m+\theta)^2}=\sqrt{\pi/s}\sum_{j\in\mathbb Z}e^{-\pi^2 j^2/s}e^{2\pi i j\theta}\qquad(s>0).$

The relative error from the nonzero frequencies is at most $s^2$. Indeed $e^{-v}\le2/v^2$ for $v>0$, so after using $1/j^4\le1/j^2$ the error is bounded by $(2s^2/\pi^4)\sum_{j\ne0}1/j^2=2s^2/(3\pi^2)$. Apply this first with $s=\alpha t$ and shift $\theta_1+\ell k$. The zero-frequency term is independent of the row. Multiply its uniform error by the nonnegative row weights $e^{-\gamma t(k+\theta_2)^2}$, and sum. These weights are summable by the same Gaussian identity with $s=\gamma t$. The row bounds prove convergence of the two-dimensional sum. Writing $a=(\alpha t)^2$ and $c=(\gamma t)^2$, the product error is bounded by $\kappa(a+c+ac)/t$: the outer weight sum is at most $\sqrt{\pi/(\gamma t)}(1+c)$, and its own relative error in the constant row term is at most $c$. Regroup by the positive integer norm using absolute convergence. This is the infinite fibre transfer, which uses the Gaussian estimate directly and is independent of the sharp-cutoff error. [NIST DLMF §1.8(iv), (1.8.14) and (1.8.16)](https://dlmf.nist.gov/1.8.E16)

Finally $\alpha,\gamma\ge1$ imply $\kappa\le\pi$ and $\alpha,\gamma\le\alpha\gamma$. For $t\le1$ the error is at most $3\pi(\alpha\gamma)^2t=(3\pi/16)d^2M^8t\le B^{10}t$. The fixed parameter bounds give $B\ge4$, $B\kappa=8\pi\sqrt d\ge1$, and $\kappa\le4$. The unique ideal of norm $1$ is $\mathcal O$, in the identity class, and there are no ideals of norm zero. Counting gives nonnegativity. In `ExistsLFamRay.lean:97–123`, passing from $D.G$ to its additive form transfers `card_le`, the two bounds on $\kappa$, and the two projections of `rayCountTheta` to `count` and `theta`. The same $a_g$ appears in both fields. $\square$ [Archive source map](../sources/SOURCES.md#p13-ray-class-size-and-theta-counts)

**Notes.**

1. *Order of choices.* Fix $d,M$ and the ray group before any class, norm, theta parameter or character. The representative $J$, the congruence lift $z_0$ and the basis may depend on the class. Choose them in that order before taking norm fibres or summing. The area divided by $NJ$ and all the stated bounds are independent of those choices. The class-number injection uses a separate choice over the **ordinary** class group.
2. *Infinite places and a failed hypothesis.* The sign factor and the unit image enter together. For $\mathbb Q$ at $8$, adding the real place doubles the class count and halves the class density. In the imaginary quadratic theorem there are no real places to add. Dropping the triviality of the congruence unit subgroup invalidates the undivided lattice count. For $K=\mathbb Q(\sqrt{-103})$ and $M=2$, both units are congruent to $1$. In the identity class with $J=\mathcal O$, the norm-$1$ ideal has two generators $1,-1$ in $1+2\mathcal O$, and the lattice theta sum has twice the ideal theta sum. Its ideal density is $\pi/(4\sqrt{103})$, after dividing the lattice density by two. Also, a finite ray relation concerns the full modulus and its exponents. Using $(2)$ in place of $(8)$ over $\mathbb Q$ leaves the same primes excluded but makes all odd residues a single class.
3. *Nonprimitive modulus.* A character is chosen after fixing the family. Its primitive inducing conductor divides the full modulus, including the applicable real-place conditions. Passing from the primitive series to the full-modulus series removes the prime-ideal factors for $\mathfrak p\mid\mathfrak m$ with $\mathfrak p\nmid\mathfrak f_\chi$. The multiplier is $\prod_{\mathfrak p\mid\mathfrak m,\ \mathfrak p\nmid\mathfrak f_\chi}(1-\chi^\circ(\mathfrak p)(N\mathfrak p)^{-s})$. Primes already omitted at the conductor cause no additional factor, and real signs affect the inducing character with no finite Euler factor of their own. A principal pole residue is multiplied by the value of this finite product at $1$. In the rational example the principal conductor is $1$, and the multiplier is $1-2^{-s}$. The other character takes different values on $1$ and $5$, so it does not descend modulo $4$ and has conductor $8$. In the quadratic example the principal conductor omits the inert prime $(3)$ of norm $9$, giving multiplier $1-9^{-s}$. Its value $8/9$ converts the total density at the trivial modulus, $5\pi/\sqrt{103}$, into $20\kappa$. Here the trivial-modulus density follows by the same area computation with $J$ an ordinary-class representative, omitting the zero generator and dividing by the two units. The family coefficients, $B$ and $\kappa$ remain tied to $M\mathcal O$. [Zaman, §2.1 and Lemma 4.1](https://arxiv.org/pdf/1502.05679v4)
4. *Reading boundary.* This subsection reads the finite ray-size injection, the direct ideal-to-lattice count, the row and Gaussian estimates and their two fibre transfers. The ordinary-class estimate, short basis, mixed covolume and canonical integral model are supplied in [§17.4.17](#17417-small-ideal-representatives-and-short-bases-at-a-fixed-modulus), [§17.4.18](#17418-minkowski-volume-and-small-ordinary-class-representatives) and [§17.4.19](#17419-the-integral-model-and-canonical-raydata); norm multiplicativity and divisibility for the ideal-to-generator fibre are read in [§17.4.23](#17423-multiplicativity-of-the-absolute-ideal-norm). The productions `lamRay_props`, `aRay_mul_log` and `conv_real_char`, supplying the remaining weight, convolution and real-character square fields, are read in [§17.4.16](#17416-the-ideal-level-weight-lamray-its-convolution-and-the-real-character-square). §§17.4.12–17.4.14 supply the downstream local formula, continuation, growth, Euler nonvanishing, weighted derivative and disk budget. [Archive source map](../sources/SOURCES.md#p13-ray-class-size-and-theta-counts)

### 17.4.16 The ideal-level weight: `lamRay`, its convolution, and the real-character square

Two distinct prime ideals may have the same norm. An inert prime ideal may instead have norm equal to the square of the rational prime below it. An Euler factor belongs to a prime ideal, while a Dirichlet coefficient belongs to an integer norm. To pass from one to the other, first assign weights to ideals and then sum over the norm fibre, retaining the class of each ideal.

**Examples. [Expository]** In the finite ray group modulo $8$ over $\mathbb Q$, the ideal $(27)$ contributes $\log 3$ in the class of $(3)$. The fibre at $2$ is empty. Over $\mathbb Q(\sqrt{-103})$ at modulus $3\mathcal O_K$, the two ideals of norm $2$ each contribute $\log2$. The inert ideal $(5)$ contributes $\log25$ at norm $25$. We work out the classes and their Euler terms below.

**Definitions. [Lean]** Fix a number field $K$, write $\mathcal O=\mathcal O_K$, and take one `RayData K M` record $D$ for the finite modulus $\mathfrak m=M\mathcal O$, with no real places in the modulus. Write $N$ for absolute ideal norm, $G=D.G$ in multiplicative notation, and $\mathcal I_{\mathfrak m}$ for the nonzero integral ideals coprime to $\mathfrak m$. The total function $\operatorname{cls}$ is multiplicative on $\mathcal I_{\mathfrak m}$ and takes $\mathcal O$ to the identity. Write $[I]=\operatorname{cls}(I)$ for $I\in\mathcal I_{\mathfrak m}$. Put
$$
\mathcal I_g(n)=\{I\in\mathcal I_{\mathfrak m}:NI=n,\ [I]=g\},\qquad
a_g(n)=\#\mathcal I_g(n),\qquad
\lambda_g(n)=\sum_{I\in\mathcal I_g(n)}\lambda_{\mathcal O}(I).
$$
Here $\lambda_{\mathcal O}(I)$ is $\log N(\operatorname{rad} I)$ if $I=P^j$ for a nonzero prime ideal $P$ and $j\ge1$, and $0$ otherwise. Since $\operatorname{rad}(P^j)=P$, a positive power has weight $\log NP$. The finite norm-fibre proof in [§17.4.27](#17427-finitely-many-ideals-of-fixed-or-bounded-absolute-norm) gives the finsets used here. The norm-zero ray fibre is empty and the norm-one fibre contains just $\mathcal O$ in the identity class, with weight zero. Sums over $uv=n$ use positive pairs and are empty at $n=0$, as for the archive's divisor antidiagonal. [Pinned definitions and proof locations](../sources/SOURCES.md#p13-ideal-weight-convolution-and-real-character-square)

**Lemma (quadratic weight bound and the identity-class norm condition). [Lean, read]** In degree two, for every $g,n$,
$$
0\le\lambda_g(n),\qquad \sum_{g\in G}\lambda_g(n)\le2\Lambda(n).
$$
Nonzero weights occur only at rational prime powers prime to $M$. For the `lamRay_props` statement assume also that $d\ge100$ is prime, $d\equiv3\bmod4$, $x^2=-d$ for some $x\in K$, and $M\ge3$. For every rational prime $p$ with $\lambda_1(p)\ne0$ there exist integers $A,C$ with
$$
A^2+dC^2=4p,\qquad M\mid C,\qquad 2M\mid A-2-C.
$$
This is `NormOne d M p`.

*Proof.* A nonzero prime $P$ lies above a rational prime $p$. Since $P\mid(p)$, ideal norm multiplicativity gives $NP\mid N(p)=p^2$. As $NP>1$, we have $NP=p^f$ with $f=1$ or $2$, and $N(P^j)=p^{fj}$. The rational prime below $P$ is the least prime factor of $N(P^j)$. Coprimality excludes every such $P$ above a prime dividing $M$.

Fix $n$. The class fibres are disjoint since every ideal has a single class. In their union take the subset $T$ of prime-ideal powers. Only $T$ contributes. If $T$ is empty, use $\Lambda(n)\ge0$. Otherwise $n=p^k$ with $k\ge1$, and each $\operatorname{rad} I$ for $I\in T$ divides $(p)$. Two ideals in $T$ with the same radical $P$ have equal exponents since their powers of $NP>1$ agree. The distinct radicals are maximal, hence pairwise coprime. Their product divides $(p)$, including when $(p)$ has a repeated factor. Applying the norm, then taking logs, gives
$$
\sum_g\lambda_g(n)=\log\!\left(\prod_{I\in T}N(\operatorname{rad} I)\right)
\le\log(p^2)=2\Lambda(n).
$$
Nonnegativity holds term by term. Among supported prime powers, equality holds at every power of a good split prime and at even powers of a good inert prime. At powers of a good ramified prime the single radical has norm $p$ and the inequality is strict. At $\Lambda(n)=0$ both sides vanish.

For the identity-class implication the nonzero sum gives an ideal $I$ of norm $p$ in $\mathcal I_1(p)$. The class relation supplies $(a)I=(b)$ with $a,b\ne0$ and $a,b\equiv1\bmod\mathfrak m$. Since $(a)I\subseteq(a)$, write $b=a\pi$ with $\pi\in\mathcal O$. Cancel $(a)$ to get $I=(\pi)$ and use $\pi-1=(a\pi-1)-\pi(a-1)\in\mathfrak m$. With the integral basis $1,\omega$ for $\omega=(1+x)/2$, write $\pi=1+Mu+Mv\omega$. Then the imaginary quadratic norm gives $4N((\pi))=A^2+dC^2$, with $A=2(1+Mu)+Mv$ and $C=Mv$. These integers give the required divisibilities and $N((\pi))=p$. The pinned proof uses `SumLamIdealLe.lean:135–170` with `lamIdeal_nonneg` and the four auxiliaries `pow_prime_norm`, `sum_lamIdeal_le`, `exists_gen` and `normOne_span`. Its finite-fibre helper is at lines 132–133. $\square$ [Pinned source map](../sources/SOURCES.md#p13-ideal-weight-convolution-and-real-character-square)

**Lemma (divisor sum and class convolution). [Lean, read]** For every number field, $M\ge2$, $D=\texttt{RayData}\ K\ M$, $g\in G$ and $n\ge0$,
$$
a_g(n)\log n=\sum_{h\in G}\sum_{uv=n}\lambda_h(u)a_{g/h}(v).
$$
At $n=0$ the left side is interpreted as zero.

*Proof.* First take one nonzero ideal $I=\prod_P P^{e_P}$. The divisors of positive weight are precisely the powers $P,\ldots,P^{e_P}$ for each $P$. The unit ideal and all mixed divisors have weight zero. Consequently
$$
\sum_{J\mid I}\lambda_{\mathcal O}(J)=\sum_P e_P\log NP=\log NI.
$$
The formal induction uses the same increment. When multiplying by $P$, sum over the old divisors and their disjoint complement in the new divisor set. The only new weighted divisor is the next $P$-power, since a power of a different prime dividing the product already divides the old ideal.

Sum the single-ideal equality over $\mathcal I_g(n)$. Every divisor $J$ of $I$ has a unique integral complement $J'$ with $I=JJ'$ by cancellation of $J$. Both are coprime to the modulus. Set $u=NJ$, $v=NJ'$ and $h=[J]$. Now $uv=n$ and $[J']=g/h$. Conversely, a pair in $\mathcal I_h(u)\times\mathcal I_{g/h}(v)$ gives $(I,J)=(JJ',J)$ with the prescribed norm and class. This is a bijection preserving the weight on $J$. The sum over each pair of fibres factors, giving the displayed formula. At $n=0$ the ideal fibre and the antidiagonal are empty. $\square$ [`FiniteIdealsIn.lean:10–70,82–134`](../sources/SOURCES.md#p13-ideal-weight-convolution-and-real-character-square)

**Lemma (real-character convolution and squares). [Lean, read]** Under the preceding number-field hypotheses take a character $\varepsilon:G\to\{1,-1\}$. Set $a_\varepsilon(n)=\sum_g\varepsilon(g)a_g(n)$ and let $a_{\mathrm{triv}}$ denote the sum over classes. For every $n\ge0$,
$$
(a_{\mathrm{triv}}*a_\varepsilon)(n)\ge0,\qquad
(a_{\mathrm{triv}}*a_\varepsilon)(n^2)\ge a_{\mathrm{triv}}(n),
$$
where $*$ denotes Dirichlet convolution over positive pairs.

*Proof.* Extend $\varepsilon([I])$ by zero off $\mathcal I_{\mathfrak m}$. This is multiplicative since a product is nonzero and coprime exactly when both factors are. The extension of the principal character is the indicator of $\mathcal I_{\mathfrak m}$. Pair the two ideals of the convolution with their product $C$ and the second divisor of $C$. For $n>0$ we obtain
$$
(a_{\mathrm{triv}}*a_\varepsilon)(n)=
\sum_{\substack{C\in\mathcal I_{\mathfrak m}\\NC=n}}
\ \prod_{P^e\parallel C}\left(\sum_{j=0}^e\varepsilon([P])^j\right).
$$
Here the product runs over the primes of positive exponent $e$ in $C$. Independent choices of divisor exponents give the local geometric sums. The archive obtains the same factor by splitting the divisors of $P^{k+1}C$, for $P\nmid C$, into the divisors of $C$ and the image of multiplication by $P$ on divisors of $P^kC$. These sets are disjoint and the multiplication is injective. At a good prime the sum is $e+1$ for sign $+1$, and for sign $-1$ it is $0$ at odd $e$ and $1$ at even $e$. The possible value zero in the ambient extension gives local sum $1$. All contributions are nonnegative. For each ideal $I$ counted by $a_{\mathrm{triv}}(n)$, its square $I^2$ has norm $n^2$, is coprime, and contributes at least $1$ because every exponent is even. Squaring is injective by uniqueness of prime exponents. Summing over the image proves the claim. Both inequalities at $n=0$ have all terms zero. $\square$ [`ConvRealChar.lean:19–279,282–416`](../sources/SOURCES.md#p13-ideal-weight-convolution-and-real-character-square)

**Proposition (the same coefficients in the Euler series and at the center). [Lean, read]** Under the quadratic hypotheses of `lamRay_props` and with the count and continuation of §§17.4.13–17.4.15, let $\chi:G\to\mathbb C^\times$ be any character. Put $a_\chi(n)=\sum_g\chi(g)a_g(n)$, $\lambda_\chi(n)=\sum_g\chi(g)\lambda_g(n)$ and $L_\chi(s)=\sum_{n\ge1}a_\chi(n)n^{-s}$. For $\sigma=\Re s>1$,
$$
-\frac{L_\chi'(s)}{L_\chi(s)}
=\sum_{n\ge1}\lambda_\chi(n)n^{-s},\qquad
\lambda_\chi(n)=
\sum_{\substack{P\nmid\mathfrak m,\ j\ge1\\(NP)^j=n}}
\chi([P])^j\log NP.
$$
The weighted series and the ungrouped prime-power sum converge absolutely. At $c=5/4+it$, $|L_\chi(c)|\ge1/25$ and $|F_\chi(c)|\ge1/100$ for all real $t$, where $F_\chi$ is the regularized function from §17.4.13.

The half-plane theorem and the disk-center estimate in [§17.4.14](#17414-euler-nonvanishing-and-the-center-of-the-local-disk) apply to these coefficients via the weight bound and class convolution above. The displayed prime-power sum substitutes the definition of the same $\lambda_g$ and uses $[P^j]=[P]^j$. The bound holds before character cancellation by nonnegativity and $\sum_g\lambda_g(n)\le2\Lambda(n)$.

**Assembly and consumption.** `ExistsLFamRay.lean:73–84,97–128` chooses $K,\omega$ together, sets $x=2\omega-1$, and passes one `rayData K M` to the producers. The group is `Additive D.G`, with $g/h$ transported to $g-h$ and the identity to $0$. Lines 102–103 install the original $a_g,\lambda_g$. Lines 120–123 install `lam_nonneg`, `lam_le`, `conv` and `sq`. For `sq`, a character whose square is trivial has values $\pm1$, so taking real parts preserves its multiplication law. The identity-class implication is the separate output on line 123. `logDeriv_F` uses the normalization at $1$, count-based absolute convergence, the two weight fields and the convolution. The square field also has a separate use in the real-character bound at $s=1$, where `NormRayClassFamilyFOneGeOfRealCharacter.lean:406–407` takes the nonnegative convolution. [Pinned source map](../sources/SOURCES.md#p13-ideal-weight-convolution-and-real-character-square)

The disk consumer `HkLocal.logDeriv_local` uses the center bound with the same full-modulus family size $B=4dM^2$. [§17.4.14](#17414-euler-nonvanishing-and-the-center-of-the-local-disk) · [Source register](../sources/SOURCES.md#p13-ideal-weight-convolution-and-real-character-square)

**Note on conductor.** If $\chi^\circ$ is the primitive inducing character of conductor $\mathfrak f_\chi\mid\mathfrak m$, the factors outside $\mathfrak m$ agree and primes dividing $\mathfrak f_\chi$ are absent from both series. Thus
$$
L_\chi(s)=L(s,\chi^\circ)
\prod_{\substack{P\mid\mathfrak m\\P\nmid\mathfrak f_\chi}}
\bigl(1-\chi^\circ(P)(NP)^{-s}\bigr).
$$
For a newly deleted $P$, put $z_P=\chi^\circ(P)(NP)^{-s}$. Its factor subtracts $(\log NP)z_P/(1-z_P)$ from the primitive negative logarithmic derivative. Raising the exponent of a prime already present in the conductor creates no further deletion. The budget and classes belong to the full modulus. Zaman uses the narrow ray group. A finite-ray character pulls back along the map forgetting real-place conditions and retains the same finite factors. [Zaman, arXiv v4, §2.1 and Lemma 4.1, pp. 6, 12](https://arxiv.org/pdf/1502.05679v4)

**Worked example 1 (finite modulus $8$ over $\mathbb Q$). [Expository]** The four invertible residues modulo the units $\pm1$ give $E=\{1,7\}$ and $T=\{3,5\}$, with $T^2=E$. For odd $n$, the sole ideal $(n)$ lies in its residue orbit's class. Both fibres are empty at even $n$. The single-ideal weight of $(n)$ is $\Lambda(n)$ for $n\ge1$, giving total weight $\mathbf1_{2\nmid n}\Lambda(n)$ after the filter. Thus $3$ and $27$ contribute $\log3$ to $T$, while $9$ contributes $\log3$ to $E$. At $n=12$, the total and $2\Lambda(12)$ are zero.

At $(g,n)=(E,9)$ the weighted divisors $(3),(9)$ give $(h,u,v)=(T,3,3),(E,9,1)$, both with contribution $\log3$. For the nonprincipal character $\chi(T)=-1$, the $3$-factor is $(1+3^{-s})^{-1}$ and its negative logarithmic derivative has weights $-\log3,+\log3,-\log3$ at $3,9,27$. The real-character convolution has local sum $1-1=0$ at $3$ and $1-1+1=1$ at $9$. The principal series has conductor $1$ and multiplier $1-2^{-s}$, deleting the $2$-power terms. The other character has conductor $8$, since $1$ and $5$ agree modulo $4$ but have opposite values. This is the $B=4$ example of §17.4.14. The archive's separate one-class `OddFam.fam` uses the class-total odd weight. [Pinned source map](../sources/SOURCES.md#p13-ideal-weight-convolution-and-real-character-square)

**Worked example 2 ($K=\mathbb Q(\sqrt{-103})$ at $3\mathcal O$). [Expository]** Write $\omega=(1+\sqrt{-103})/2$, with $\omega^2-\omega+26=0$. Use the five representatives $J=(a,\omega-r)$ and four residue orbits of §17.4.15. A label $(a,r,\rho)$ means $[(\rho)][J]^{-1}$. Choose $J$ with $IJ$ principal and take $\rho$ from the residue orbit of its generator. Thus $J$ represents the inverse ordinary class. The units are $\pm1$ by $N(u+v\omega)=(u+v/2)^2+103v^2/4$. Modulo $2$ the polynomial is $X(X-1)$. Its discriminant $-103$ reduces to $2$ at both $3$ and $5$, a nonsquare in each case. Modulo $103$ the discriminant is zero and $2X-1=0$ gives the double root $52$. Since $\mathcal O=\mathbb Z[\omega]$, these give the split, inert and ramified factorizations. [Milne, Algebraic Number Theory, v3.08, Theorem 3.41, pp. 62–63](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

- **Split.** Put $P=(2,\omega)$, $\bar P=(2,\omega-1)$. Since $P\bar P=(2)$ and $-2\equiv1\bmod3$, $P$ uses $J=\bar P$ and has label $(2,1,1)$, while $\bar P$ has label $(2,0,1)$. Each contributes $\log2$ at norm $2$. The roots $2,3$ modulo $4$ lift $0,1$ respectively. The inverse representative for $P^2$ is $\bar P^2=(4,\omega-3)$, with product $(4)$, and that for $\bar P^2$ is $P^2=(4,\omega-2)$. Their labels at norm $4$ are $(4,3,1)$ and $(4,2,1)$, each of weight $\log2$. The remaining norm-$4$ ideal is $(2)$, with identity label and weight zero. Its two prime divisors each contribute $\log2$ to its divisor sum. The Euler coefficient at $4$ is $(\chi([P])^2+\chi([\bar P])^2)\log2$.
- **Inert.** The ideal $(5)$ has norm $25$ and $-5\equiv1\bmod3$. Its positive powers have identity label and norm $25^j$, with weight $\log25$. The divisors of $(5)$ are $\mathcal O,(5)$, so the convolution at norm $25$ in the identity class gives $\log25$. This is the first negative-logarithmic-derivative coefficient of $(1-25^{-s})^{-1}$. The modulus prime $(3)$ has norm $9$ and every positive power is excluded. For the principal character the conductor is the unit ideal and $L_1(s)=(1-9^{-s})\zeta_K(s)$.
- **Ramified.** Put $Q=(2\omega-1)$. The generator has norm $103$ and residue $2+2\omega$ modulo $3$. Its residue orbit gives label $(1,0,1+\omega)$, and both generators fail the ray-identity congruence. Since $Q^2=(103)$ and $103\equiv1\bmod3$, the square has label $(1,0,1)$. The weights at $103$ and $103^2$ are both $\log103$ in the respective classes. The divisor sum at $Q^2$ receives $\log103$ from each of $Q,Q^2$. The Euler coefficients are $\chi([Q])\log103$ at $103$ and $\log103$ at $103^2$, since $[Q]^2=1$.
- **Real character and identity-class prime witness.** The norm modulo $3$ of a coprime ideal is $1$ or $2$. Sending these to $+1$ or $-1$ defines a ray character: cross-multiplying equivalent ideals uses factors with norm $1\bmod3$. Both primes of norm $2$ have sign $-1$. At norm $2$ the real-character convolution gives zero. At norm $4$ the two squared ideals give $1$ each and $(2)$ gives $(1-1)^2=0$, so the convolution equals $a_{\mathrm{triv}}(2)=2$. For the identity-class prime condition, take $z=-11+6\omega\equiv1\bmod3$. Its norm is $991$, prime by trial division through $31$, so $(z)$ is a prime with positive identity weight. Here $A=-16$, $C=6$, and $A^2+103C^2=4\cdot991$, $6\mid A-2-C$.

For this family $B=3708$, $\kappa=2\pi/(9\sqrt{103})$ and $\ell(t)=\log(3708(|t|+2))$. At $t=0$ the principal center is exactly $1/4$ from the pole. The proposition's uniform bounds apply to these coefficients.

**Failure after removing the coprime filter. [Expository]** Keep the same field and modulus and put $R=(3)$. Use an allowed total class function agreeing with the canonical one on the coprime ideals. Take $x=[P]$. Its ordinary class has order $5$ by §17.4.15, so $x^2\ne1$. Set $\operatorname{cls}(R)=x$, $\operatorname{cls}(R^2)=1$, with the other values as before. These assignments satisfy the original `RayData` interface, whose class comparison and multiplication require coprimality. Enlarge the fibres for **both** $a$ and $\lambda$. At $n=81$ the only ideal is $R^2$, newly labelled $1$. Its identity-class left side is $\log81=2\log9$. Of the three factor pairs, $(R^2,\mathcal O)$ contributes $\log9$ to the right side at the identity, $(\mathcal O,R^2)$ has weight zero, and $(R,R)$ is recorded at $x^2$. Hence the right side is $\log9$. This identifies the role of `cls_mul` in the divisor-pair bijection. [Pinned class interface](../sources/SOURCES.md#p13-ideal-weight-convolution-and-real-character-square)

**Reading boundary.** Local R3 covers the named weight and convolution producers and the indicated assembly. The disk theorem, continuation and growth retain the reading levels of §§17.4.12–17.4.15. The geometric and integral-model inputs are traced in [§17.4.17](#17417-small-ideal-representatives-and-short-bases-at-a-fixed-modulus), [§17.4.18](#17418-minkowski-volume-and-small-ordinary-class-representatives) and [§17.4.19](#17419-the-integral-model-and-canonical-raydata). Principal-generator descent, ideal inversion, finite ideal quotients, norm multiplicativity, and the rational-prime descent in `HeightOneSpectrum` are read in [§§17.4.20–24](#17420-from-the-identity-ideal-class-to-ray-multipliers); deeper generic factorization helpers retain their individual source readings. [Source ledger](../sources/SOURCES.md#p13-ideal-weight-convolution-and-real-character-square)

### 17.4.17 Small ideal representatives and short bases at a fixed modulus

The three fields of [§17.4.15](#17415-ray-class-size-and-theta-counts-at-a-fixed-modulus) draw on two choices. Minkowski's theorem supplies a small integral ideal in each ordinary class and thereby controls the number of ray labels. The counting argument chooses an integral representative of the inverse **ray** class, coprime to the full modulus. Its norm cancels when the squared lengths and area are normalized. This cancellation permits a uniform estimate even for inverse ray representatives of large norm. For example, multiplying an inverse representative by a positive integer $r\equiv1\pmod M$ preserves its ray class and multiplies its norm by $r^2$. The generator coset is then scaled by $r$, leaving all normalized norms unchanged.

**Example 1 (Gaussian integers at modulus $2$).** The discriminant of $K=\mathbb Q(i)$ is $-4$. The Minkowski bound $4/\pi<2$ leaves a norm-$1$ ideal in every ordinary class, so the class number is one. Modulo $2$, the only invertible residues are $1,i$, both images of units. The finite ray group is trivial, and the congruence units are $1,-1$. Choose $J=\mathbb Z[i]$ for the inverse class and the lift $1$. The square lattice $2J$ has basis $(2,2i)$, area $4$ and first squared length $4\le 2\cdot4$. Its norm form is $4(m+1/2)^2+4k^2$ because $NJ=1$. The ideal density is $(\pi/4)/2=\pi/8$. At cutoff $5$, the row $k=0$ gives $\pm1$ and the rows $k=\pm1$ give $\pm1\pm2i$. All other rows are empty. Dividing by two gives one ideal of norm $1$ and two of norm $5$. For $y\ge1$ the row error below, divided by two, is at most $(1+2\sqrt y)/2$. The Gaussian is $\tfrac12\sum_m e^{-4t(m+1/2)^2}\sum_k e^{-4tk^2}$. Its zero frequencies give $\pi/(8t)$ and the Gaussian bound below gives error at most $(\pi/8)(32+256)t=36\pi t$ for $0<t\le1$. This example uses its own discriminant and unit divisor. The field and modulus lie outside the archive constructor's range. [Milne, Algebraic Number Theory, Theorem 4.3](https://www.jmilne.org/math/CourseNotes/ANT.pdf) · [NIST DLMF (1.8.16)](https://dlmf.nist.gov/1.8.E16)

**Example 2 (discriminant $-103$ at modulus $3$).** Write $\omega=(1+\sqrt{-103})/2$. Its polynomial is $X^2-X+26$, and $N(u+v\omega)=(u+v/2)^2+103v^2/4$. The Minkowski bound $2\sqrt{103}/\pi<7$ leaves norms $1$ through $6$. The polynomial has distinct roots $0,1$ modulo $2$, and its discriminants modulo $3,5$ are respectively $2,2$, both nonsquares. Thus the candidates are $\mathcal O,P,\bar P,P^2,\bar P^2$, with $P=(2,\omega)$. Coincident classes would make some $P^j$ principal for $1\le j\le4$. A generator of norm at most $16$ must have $v=0$, and a rational generator has equal valuations at the two primes above $2$. Hence $h_K=5$. The norm formula gives units $1,-1$ with distinct residues. The residue field has nine elements and the ray group has order $5\cdot8/2=20$.

Fix the inverse representative $J=P$, so $g=[P]^{-1}$, and take the lift $z_0=4$. The ordered basis $(3\omega,6)$ of $3J$ has area $9\sqrt{103}$ and first squared length $234>18\sqrt{103}$. The parallel coefficient of $6$ along $3\omega$ is $9/234=1/26$, so rounding gives zero and one exchange produces $(6,3\omega)$ with first squared length $36\le18\sqrt{103}$. With $NJ=2$ the form is

$\displaystyle Q(m,k)=18(m+2/3+k/4)^2+(927/8)k^2.$

The product of the two coefficients is $8343/4=103\cdot3^4/4$, and the area coefficient is $\kappa=2\pi/(9\sqrt{103})$. At cutoff $8$, only $k=0$ can occur and $|4+6m|\le4$ gives $m=-1,0$. The generators are $-2,4$. They give the ideals $(2)P^{-1}=\bar P$ and $(4)P^{-1}=P\bar P^2$ of norms $2,8$, with one generator per ideal. For $y\ge1$ the row estimate is $1+2\sqrt{y/18}+2\sqrt{8y/927}\le10\sqrt y$. The Gaussian has main term $\kappa/t$ and error at most $\kappa(18^2+(927/8)^2+(8343/4)^2)t\le3708^{10}t$ for $0<t\le1$, with $3708=4\cdot103\cdot3^2$. These estimates use the same inverse representative as the fibre calculation. [Milne, Algebraic Number Theory, Theorem 4.3](https://www.jmilne.org/math/CourseNotes/ANT.pdf) · [Milne, Class Field Theory, Chapter V, Theorem 1.7](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

**Definitions.** Fix the host and modulus of §17.4.15, so $d\ge100$ is prime, $d\equiv3\pmod4$, $K=\mathbb Q(\sqrt{-d})$, and $M\ge3$. Put $s=\sqrt{|D_K|}=\sqrt d$, $\mathfrak m=M\mathcal O$ and $B=4dM^2$. For a ray label $g$, fix $J$ representing $g^{-1}$ and coprime to $\mathfrak m$. Choose $z_0\in J$ congruent to $1$. The generator set is $z_0+MJ$ by the fibre lemma of §17.4.15. The map $z\mapsto(z)J^{-1}$ gives ideal norm $|z|^2/NJ$ and has multiplicity $u_{\mathfrak m}=|\{u\in\mathcal O^\times:u\equiv1\bmod\mathfrak m\}|$. In the archive range this multiplicity is one. Indeed $u\ne1$ with $u-1=Mw$ implies $M\le M|w|=|u-1|\le2$, since $Nw$ is a positive integer and units have absolute value one.

**Lemma (small ordinary representatives). [Lean, read]** Every ordinary class contains an integral ideal of norm at most $s$. Moreover $h_K\le s(1+\log s)\le d$ and $|G|\le B$.

*Proof.* The mixed-volume argument in [§17.4.18](#17418-minkowski-volume-and-small-ordinary-class-representatives) gives Mathlib's Minkowski existence theorem, which has factor $(4/\pi)(2!/2^2)=2/\pi$ in degree two. The archive bounds the corresponding factor by one in any degree $n+1$. The signature equation bounds the number of complex places by $n$, and $4/\pi<2$. The required inequality $2^n(n+1)!\le(n+1)^{n+1}$ starts with equality at $n=0$. Multiply the induction bound by $2(n+2)$ and use $(1+1/(n+1))^{n+1}\ge2$ to obtain the next bound. Classically the factor $2/\pi$ comes from a disk of area $4\operatorname{area}(A)$ for an integral ideal $A$ in the inverse ordinary class. Minkowski's convex body theorem gives a nonzero $z\in A$ in the disk. The integral ideal $(z)A^{-1}$ then has norm at most $2s/\pi$. [Milne, Algebraic Number Theory, Theorem 4.3 and Proposition 4.27](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

For the archive's class count, assign distinct slots to the prime ideals over each rational prime, with two slots available in degree two. Encode an ideal of norm $n$ by the products of its prime-power norms in each slot. The pair multiplies to $n$. Each ideal exponent is recovered by dividing the rational prime valuation in its slot by the residue degree there. Thus at most $\sum_{ab=n}1$ ideals have norm $n$. Since distinct classes give distinct chosen ideals,

$\displaystyle h_K\le\sum_{a\le s}\lfloor s/a\rfloor\le s\sum_{a\le s}1/a\le s(1+\log s)\le s^2.$

The harmonic bound uses the integral of $1/x$, and $\log s\le s-1$. In the archive's general-degree proof the encoding has one slot per degree and the ordered factorization count is bounded inductively, with one harmonic factor per extra slot. The ray-size injection of §17.4.15 uses at most $N\mathfrak m=M^2$ residues per ordinary class. The constructor uses the weaker allowance $4d$ for the class number, giving $B$. $\square$ [Archive source map](../sources/SOURCES.md#p13-small-ideal-representatives-and-short-bases)

**Lemma (rounding and exchange). [Lean, read]** An ordered plane lattice basis $e_1,e_2$ of area $V=|\Im(\bar e_1e_2)|>0$ admits a change of basis to $f_1,f_2$ with $|f_1|^2\le2V$.

*Proof.* If $N=|e_1|^2>2V$, write $R=\Re(\bar e_1e_2)$ and $H=\Im(\bar e_1e_2)$. Round $R/N$ to an integer $k$. The pair $(e_2-ke_1,e_1)$ spans the same lattice, since $e_2=(e_2-ke_1)+ke_1$, and its signed determinant changes sign. The squared length identity gives

$\displaystyle N|e_2-ke_1|^2=(R-kN)^2+H^2\le N^2/4+N^2/4.$

Hence an exchange at least halves the first squared length. Choose a nonnegative integer $r$ with $N\le2^r(2V)$ using $V>0$. Each exchange drops one power of two, and the bound at $r=0$ is the conclusion. This is the archive's bounded induction. One further integer shear rounds the parallel coefficient of $f_2$ along $f_1$ without changing the area or the first vector. In that basis $|f_2|^2/NJ\le\alpha/4+\gamma$. Thus the first-vector bound and the projected bounds below also give a uniformly bounded second vector after normalization. The archive needs only the first-vector bound. $\square$ [Archive source map](../sources/SOURCES.md#p13-small-ideal-representatives-and-short-bases)

**Theorem (uniform normalized geometry). [Lean, read]** For the fixed data above the lattice $MJ$ has area $V=M^2NJ\sqrt d/2$. Its reduced shifted norm form has coefficients with

$\displaystyle M^2\le\alpha\le M^2\sqrt d,\qquad M^2\sqrt d/4\le\gamma\le dM^2/4,\qquad \alpha\gamma=dM^4/4.$

Writing $\kappa=2\pi/(M^2\sqrt d)$, the ideal count satisfies $|A_g(y)-\kappa y|\le10\sqrt y$ for $y\ge1$. Its absolutely convergent theta sum satisfies $|\Theta_g(t)-\kappa/t|\le B^{10}t$ for $0<t\le1$.

*Proof.* The integral basis $1,(1+\sqrt{-d})/2$ has area $\sqrt d/2$. An ideal multiplies area by its index, the absolute determinant of the integer inclusion matrix. Here $[\,\mathcal O:MJ\,]=M^2NJ$. For nonzero $f_1\in MJ$ one has $(f_1)\subset MJ$, so $|f_1|^2=N(f_1)\ge M^2NJ$. The short basis gives $|f_1|^2\le2V$. In the parallel and perpendicular coordinates of §17.4.15 the form is $\alpha(m+\theta_1+\ell k)^2+\gamma(k+\theta_2)^2$, with $\alpha=|f_1|^2/NJ$ and $\gamma=V^2/(|f_1|^2 NJ)$. These identities give the displayed bounds, in particular $\alpha,\gamma\ge1$. The determinant $V/NJ$ gives $\kappa$, with unit divisor one here. The modulus contributes $M^2$ to the area and $M^4$ to the determinant squared.

For the cutoff at most $2\sqrt{y/\gamma}+1$ rows contribute. Each interval count differs from its length by at most one. The row length increases to $2\sqrt{y/\alpha}$ and decreases to zero. Summing the signed differences between each shifted unit interval's integral and its sampled value bounds the total between minus the total decrease and the total increase. The integral is $\pi y/\sqrt{\alpha\gamma}=\kappa y$. This gives error $1+2\sqrt{y/\gamma}+2\sqrt{y/\alpha}\le5\sqrt y$. The fibre bijection groups these finitely many points by positive integral norm.

For the Gaussian at parameter $w>0$, Poisson gives zero frequency $\sqrt{\pi/w}$ and relative error at most $w^2$ uniformly in the shift. In fact the absolute nonzero Fourier coefficients sum to at most $\sum_{j\ne0}2w^2/(\pi^4j^4)\le 2w^2/(3\pi^2)$ after dividing out the zero frequency. Apply this with $w=\alpha t$ in every row. Sum the resulting absolute errors against the summable outer weights, whose sum is at most $\sqrt{\pi/(\gamma t)}(1+(\gamma t)^2)$. Applying the same Fourier bound to the error in the outer zero frequency gives

$\displaystyle |\Theta_g(t)-\kappa/t|\le \frac{\kappa}{t}\big((\alpha t)^2+(\gamma t)^2+(\alpha\gamma t^2)^2\big).$

Summability permits grouping by norm. For $t\le1$, the right side is at most $3\pi(\alpha\gamma)^2t=(3\pi/16)d^2M^8t\le B^{10}t$. The two projections of rayCountTheta supply the LFam fields count and theta with the same $a_g$. The ordinary-class estimate enters card_le via card_ray_le. $\square$ [NIST DLMF (1.8.14) and (1.8.16)](https://dlmf.nist.gov/1.8.E16) · [Archive source map](../sources/SOURCES.md#p13-small-ideal-representatives-and-short-bases)

**Notes.**

1. *Discreteness and a uniform area bound.* In $(\mathbb Z+\sqrt2\mathbb Z)+i\mathbb Z$, arbitrarily small nonzero elements follow by comparing fractional parts of multiples of $\sqrt2$. Every positive-radius disk about zero contains infinitely many points, and the Gaussian sum diverges. For the discrete lattices $q^{-1}\mathbb Z+i\mathbb Z$, with $q$ a positive integer, covolume tends to zero. The closed unit disk contains $2q+3$ points and its area divided by covolume is $\pi q$. The cutoff error at $y=1$ is unbounded. At $t=1$, Poisson gives a horizontal sum at least $q\sqrt\pi$, and a vertical sum at least $\sqrt\pi(1+2e^{-\pi^2})$. The Gaussian remainder above $\pi q$ is at least $2\pi q e^{-\pi^2}$. In the theorem the ideal norm lower bound and the exact normalized area together control both directions.

2. *Reading scope.* The archive has SHA-256 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc. The status here concerns source reading. [Archive source map](../sources/SOURCES.md#p13-small-ideal-representatives-and-short-bases)

| Reading status | Scope |
|---|---|
| [Lean, read], local R3 | Small-representative wrapper, ordinary class counting with its degree-two specialization, and the rounding, exchange and bounded descent. |
| Inherited | Integral basis area, affine fibre, cutoff and Gaussian transfers of §17.4.15. |
| Direct Mathlib wrapper read | The inverse ordinary ideal and the cancellation of its positive norm in the passage from an element to an ideal representative. |
| Subsequent local readings | [§17.4.18](#17418-minkowski-volume-and-small-ordinary-class-representatives) follows the mixed-volume suppliers. [§17.4.19](#17419-the-integral-model-and-canonical-raydata) follows the integral-model and canonical RayData constructors. The registers in those sections identify the deeper interfaces. |

### 17.4.18 Minkowski volume and small ordinary-class representatives

The ordinary-class estimate in [§17.4.17](#17417-small-ideal-representatives-and-short-bases-at-a-fixed-modulus) starts with a small integral representative of each class. To produce one, work inside an ideal in the inverse class. The volume of its lattice determines a region containing a nonzero element of bounded norm. Dividing the principal ideal of that element by the original ideal cancels the dependence on the starting norm. The cancellation requires a single normalization for the body and the lattice.

**Example 1 (a real quadratic diamond).** In $K=\mathbb Q(\sqrt5)$ put $\phi=(1+\sqrt5)/2$. If $a+b\sqrt5$ is integral, its trace and norm give $m=2a\in\mathbb Z$ and $5(2b)^2=m^2-4N_{K/\mathbb Q}(a+b\sqrt5)\in\mathbb Z$. The square of the reduced denominator of $2b$ divides $5$, so $k=2b\in\mathbb Z$. The congruence $m^2-5k^2\equiv0\pmod4$ forces equal parity. The element is therefore $(m-k)/2+k\phi$. Conversely $\phi$ solves $X^2-X-1=0$, giving the integral basis $(1,\phi)$. The embedding matrix has columns $(1,1)$ and $(\phi,(1-\sqrt5)/2)$, determinant $-\sqrt5$ and discriminant $5$ given by its square. For $A=(2)$ the basis $(2,2\phi)$ has determinant $-4\sqrt5$, and the covolume is $4\sqrt5$, four times that of the integer lattice. The diamond $|x|+|y|\le B$ has four triangles of area $B^2/2$. At the threshold $2B^2=4\cdot4\sqrt5$, we have $B^2=8\sqrt5$. The element $2$ has embedding $(2,2)$ and lies in the body since $16\le8\sqrt5$. Its absolute norm $4$ satisfies the bound $B^2/4=2\sqrt5$. As $NA=4$, the resulting ideal $(2)A^{-1}=\mathcal O_K$ has norm within $\sqrt5/2<2$. This bound holds for every ordinary class, so the class group is trivial.

**Example 2 (an imaginary quadratic disk).** In $K=\mathbb Q(s)$ with $s=\sqrt{-5}$, the same trace and reduced-denominator argument uses $5(2b)^2=4N_{K/\mathbb Q}(a+bs)-m^2$ and gives $a+bs=(m+ks)/2$ with $m,k\in\mathbb Z$. Now $m^2+5k^2\equiv0\pmod4$ forces both even. Since $s^2=-5$, $(1,s)$ is an integral basis. The two embedding rows $(1,i\sqrt5)$ and $(1,-i\sqrt5)$ yield determinant $-2i\sqrt5$ and discriminant $-20$. The single complex coordinate gives real columns $(1,0)$ and $(0,\sqrt5)$, of determinant $\sqrt5$. Let $A=(2,1+s)$, the kernel of reduction to $\mathbb F_2$ with $s\mapsto1$. The displayed generators form a $\mathbb Z$-basis because their span is in the kernel and has index $2$. In mixed coordinates their columns are $(2,0)$ and $(1,\sqrt5)$, giving covolume $2\sqrt5$. The disk $2|z|\le B$ has area $\pi B^2/4$. Requiring area $8\sqrt5$ gives $B^2=32\sqrt5/\pi$ and the element norm bound $B^2/4=8\sqrt5/\pi$. The element $2\in A$ has norm $4$ and lies in this disk since $\pi<2\sqrt5$. The ideal $(2)A^{-1}$ has norm $4/2=2$, within $4\sqrt5/\pi=2\sqrt{20}/\pi$. In fact $A^2=(2)$ since $4$, $2(1+s)$ and $(1+s)^2=-4+2s$ lie in $(2)$ and both ideals have norm $4$. Thus the output is $A$ itself and represents $[A]^{-1}=[A]$. This class is nonprincipal since $a^2+5b^2=2$ has no integer solution.

**Definition (mixed space and weighted body).** Let $K$ have degree $n=r_1+2r_2$ and discriminant $D_K$. Take all real embeddings $\sigma_i$ and one embedding $\tau_j$ per complex conjugate pair. Write $\iota(a)=((\sigma_i(a))_i,(\tau_j(a))_j)$ in $E=\mathbb R^{r_1}\times\mathbb C^{r_2}$. Use product Lebesgue measure with $du\,dv$ on $z=u+iv$. Changing a choice of $\tau_j$ reflects the imaginary axis coordinate and preserves volumes. Set $p(x,z)=\sum_i|x_i|+2\sum_j|z_j|$ and $S_B=\{p\le B\}$. The weight two accounts for the two conjugate embeddings in the sum of moduli. Their contribution to the absolute field norm is $|\tau_j(a)|^2$. The mixed embedding itself uses the unscaled $\tau_j(a)$. [Production chain](../sources/SOURCES.md#p13-minkowski-volume-and-the-ordinary-class-bound)

**Lemma (ideal covolume).** A nonzero fractional ideal $A$ of absolute norm $NA>0$ gives a full lattice with covolume $c_A=NA\,2^{-r_2}\sqrt{|D_K|}$.

*Proof.* Form the matrix $T$ of all embeddings on an integral basis of $\mathcal O_K$, with embeddings as rows. The matrix of the trace pairing is $T^{\mathsf T}T$, using the ordinary transpose because the trace is the sum of embeddings of the product. Hence $\det(T)^2=D_K$. For each conjugate row pair, take the half-sum and the difference divided by $2i$. This change has determinant of modulus $1/2$. The resulting real matrix has columns equal to the mixed basis vectors and absolute determinant $2^{-r_2}\sqrt{|D_K|}$. For integral $A$ the sublattice has index $[\mathcal O_K:A]=NA$, multiplying the covolume by that index. For fractional $A$, choose $q\in\mathbb Z_{>0}$ with $qA$ integral. Both norm and covolume scale by $q^n$, proving the claim. The determinant and clearing-denominator step is proved in [§17.4.18.1](#174181-why-ideal-norm-is-a-covolume-ratio). Mathlib normalizes the standard mixed-coordinate fundamental domain to volume one. [Milne, Proposition 4.26](https://www.jmilne.org/math/CourseNotes/ANT.pdf) · [Production chain](../sources/SOURCES.md#p13-minkowski-volume-and-the-ordinary-class-bound)

**Lemma (body volume).** For $B\ge0$, the body is compact, convex, symmetric about zero and has volume $F_K B^n$, with $F_K=2^{r_1}(\pi/2)^{r_2}/n!$.

*Proof.* Continuity of $p$ gives closedness and its coordinate bounds give boundedness. The triangle inequality and positive homogeneity give convexity, and $p(-v)=p(v)$ gives symmetry. For $B>0$ homogeneity gives $\operatorname{vol}(S_B)=B^n\operatorname{vol}(S_1)$. For $B=0$ the body is the singleton zero, of volume zero. The sets $S_{1-1/m}$ for $m\ge2$ increase to $\{p<1\}$ and their volumes tend to $\operatorname{vol}(S_1)$. Thus the unit boundary is null.

Use $e^{-p(v)}=\int_{p(v)}^\infty e^{-t}\,dt$ and Tonelli to obtain $\int_E e^{-p(v)}\,dv=\operatorname{vol}(S_1)\int_0^\infty e^{-t}t^n\,dt=n!\operatorname{vol}(S_1)$. The last integral is $\Gamma(n+1)=n!$ by repeated integration by parts. This is the exponential-integral step of `convexBodySum_volume`. The integrand factors by coordinate. Each real integral gives $\int_{\mathbb R}e^{-|x|}\,dx=2$. Each complex integral gives $2\pi\int_0^\infty re^{-2r}\,dr=\pi/2$. The area element supplies the factor $r$ and the substitution $t=2r$ supplies $1/4$ in $r\,dr$. Multiplication and division by $n!$ give $F_K$. [Milne, Lemmas 4.22–4.23](https://www.jmilne.org/math/CourseNotes/ANT.pdf) · [Production chain](../sources/SOURCES.md#p13-minkowski-volume-and-the-ordinary-class-bound)

**Lemma (a lattice point at the volume threshold).** Let $\Lambda\subset\mathbb R^n$, $n\ge1$, be a full lattice of covolume $c$. A compact convex set $S=-S$ of volume at least $2^nc$ contains a nonzero lattice point.

*Proof.* In the strict case $U=S/2$ has volume greater than $c$. Cut $U$ by the translates of a half-open fundamental parallelepiped and translate each piece back into that parallelepiped. The sum of the piece volumes exceeds $c$, so two distinct pieces overlap after translation. There are $u,v\in U$ whose difference is a nonzero lattice vector. Writing $u=a/2$ and $v=b/2$, symmetry puts $-b$ in $S$ and convexity puts the midpoint $(a-b)/2$ in $S$.

At equality apply the strict argument to $(1+1/m)S$ for each $m\ge1$. These dilates are nested since $0\in S$ by symmetry and convexity. Their volumes scale by $(1+1/m)^n>1$. Their intersection equals $S$ since $v/(1+1/m)\to v$ and $S$ is closed. A lattice basis identifies lattice points in $2S$ with integer vectors in a bounded set, so only finitely many are available. One nonzero point occurs for arbitrarily large $m$ and belongs to $S$. The corresponding Mathlib proof uses the nested compact intersections of the dilates with the closed set $\Lambda\setminus\{0\}$, retaining nonzero membership in the limit. The open cube $(-1,1)^n$ has volume $2^n$ and contains only zero from $\mathbb Z^n$, so the boundary at equality matters. [Minkowski, *Zur Geometrie der Zahlen*, Fig. 1](https://jordanbell.info/gs/Minkowski/Minkowski1904.pdf) · [Milne, Theorem 4.19](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Theorem (a small representative for a specified ordinary class).** Let $A\ne0$ be an integral ideal with $[A]=C^{-1}$ in the ordinary class group. Some $\alpha\in A\setminus\{0\}$ gives an integral ideal $J=(\alpha)A^{-1}$ with $[J]=C$ and $NJ\le (4/\pi)^{r_2}(n!/n^n)\sqrt{|D_K|}$.

*Proof.* Choose the unique positive $B$ such that $F_K B^n=2^n c_A$. The lattice lemma yields $\iota(\alpha)\in S_B$ with $0\ne\alpha\in A$. Apply AM–GM to the $n$ embedding moduli, with two copies of each complex modulus. Their sum is at most $B$ and their product is $|N_{K/\mathbb Q}(\alpha)|$, so the latter is at most $B^n/n^n$. Substitution of the volume formulas gives
$B^n=2^n NA\,2^{-r_2}\sqrt{|D_K|}\,n!/[2^{r_1}(\pi/2)^{r_2}]=NA\sqrt{|D_K|}\,n!(4/\pi)^{r_2}$.
In the last equality $n-r_1=2r_2$ and the factor $2^{-r_2}$ cancels the factor $2^{r_2}$ from the inverse planar volume coefficient. The inclusion $(\alpha)\subseteq A$ and invertibility give $J\subseteq\mathcal O_K$. Its class is $[A]^{-1}=C$ and $NJ\cdot NA=N((\alpha))=|N_{K/\mathbb Q}(\alpha)|$. Divide by $NA>0$. An integral $A$ in $C^{-1}$ is available by clearing denominators of a fractional representative. To produce a small representative of a specified inverse class $D^{-1}$, take $A$ in $D$ and put $C=D^{-1}$. The lattice, the element and the norm divisor always use the same $A$. [Milne, Theorem 4.3 and Proposition 4.27](https://www.jmilne.org/math/CourseNotes/ANT.pdf) · [Production chain](../sources/SOURCES.md#p13-minkowski-volume-and-the-ordinary-class-bound)

**Remarks.**

1. *Counting a complex pair.* If each conjugate is counted with weight two while keeping a single complex coordinate, the disk of Example 2 becomes $4|z|\le B$, of area $\pi B^2/16$. Keeping the correct dimension and the usual AM–GM upper estimate would then increase the final bound by a factor of four, giving $8\sqrt{20}/\pi$ in place of $2\sqrt{20}/\pi$. This volume error gives a factor $4^{r_2}$ in general. Using the absolute all-embeddings determinant for the mixed covolume is a separate error of factor $2^{r_2}$. If both conjugates were treated as independent complex coordinates, the lattice would instead lie in the subspace $w=\bar z$, of zero ambient four-dimensional volume in Example 2.
2. *Removing hypotheses.* In $\mathbb Z^2$, the union of $\{0\}$ and the two rectangles $\pm([-3,3]\times[1/4,3/4])$ is compact and symmetric, of area $6>4$. It has no nonzero lattice point, and the midpoint of $0$ and $(0,1/4)$ is missing. Without symmetry about zero, take the closed triangle with vertices $(0,-1/16)$ and $(\pm 10,3/4)$. It has area $65/8>4$, and its only integral horizontal slice is at $y=0$, where $|x|\le10/13$. Thus it is compact and convex with the origin in its interior, and contains no nonzero lattice point.
3. *The fixed-modulus interface.* For the imaginary quadratic host with $D_K=-d$ the bound is $(2/\pi)\sqrt d\le\sqrt d$. The wrapper `exists_ideal_in_class_of_norm_le_sqrt_discr` and the degree-two class count in §17.4.17 consume this ordinary-class supply. In `ExistsLFamRay.lean` the resulting class-number estimate enters `card_le` through the ray-size bound. The count and theta fields use a separate integral representative of the inverse ray class, coprime to $(M)$, and its generator coset. The host model uses the integral basis $(1,\omega)$ with $\omega=(1+\sqrt{-d})/2$ under the chosen complex embedding, up to conjugation. Its integer lattice has mixed area $\sqrt d/2$. For the inverse ray ideal the mixed covolume is $NA\sqrt d/2$, and multiplication by $M$ gives $M^2NA\sqrt d/2$. The field, integral generator and canonical RayData constructions are traced in [§17.4.19](#17419-the-integral-model-and-canonical-raydata). [Production chain](../sources/SOURCES.md#p13-minkowski-volume-and-the-ordinary-class-bound)
4. *Haar inputs.* [§17.4.25](#17425-radial-haar-measure-and-the-gamma-factor-in-minkowski-volume) gives the radial step from Haar scaling and the positive-power Gamma integral. [§17.4.26](#17426-angular-measure-and-the-haar-product-in-polar-coordinates) gives the angular measure and the product formula used for the planar polar integral, while [§§17.4.20–23](#17420-from-the-identity-ideal-class-to-ray-multipliers) supply the algebraic inverse-ideal and norm-multiplicativity inputs that meet these Haar volumes in the small-representative proof. The source register identifies the remaining formal interfaces and the independent audit of the volume chain.

**Related subsections.** [§17.4.18.1](#174181-why-ideal-norm-is-a-covolume-ratio) derives the ideal norm–covolume ratio. [§17.4.18.2](#174182-integral-trace-duals-and-the-different) identifies the integral trace dual and its Euclidean coordinates. [§17.4.18.3](#174183-why-the-different-and-codifferent-quotients-have-the-same-index) proves the linear isomorphism between the quotient by the different and the quotient of the codifferent by the integer ring. [§5.3.1.27](05-the-square-root-barrier-core-gm.md#53127-strict-minkowski-bounds-at-individual-infinite-places) uses the same ideal covolume for prescribed strict bounds at individual infinite places. [§17.4.18.5](#174185-why-finitely-many-prime-powers-recover-an-ideal) reconstructs integral ideals from the exponents of their finitely many nonzero prime factors. [§17.4.18.6](#noetherian-acc) proves the Noetherian order statement used for termination.

#### 17.4.18.1 Why ideal norm is a covolume ratio

**Motivation. [Expository]** Passing from the integers of a number field to a nonzero integral ideal replaces its embedded lattice by a subgroup of finite index. The same matrix counts the additive cosets and measures the increase in fundamental volume. A fractional ideal may give rational columns and may contain the integer lattice. Clearing denominators shows which quotient to count and which factor to divide out. This is the arithmetic step in [§17.4.18](#17418-minkowski-volume-and-small-ordinary-class-representatives).

**Example 1 (a Gaussian ideal). [Expository]** In $K=\mathbb Q(i)$ the integer basis is $(1,i)$. Multiplying by $1+i$ gives the basis $(1+i,-1+i)$ of $I=(1+i)$. The coordinate matrix and determinant are
$$
 M_I=\begin{pmatrix}1&-1\\1&1\end{pmatrix},\qquad \det M_I=2.
$$
The coefficients of $a+bi$ in this basis are $(a+b)/2$ and $(b-a)/2$. Both are integers exactly when $a+b$ is even, so $0,1$ represent the two quotient classes. In the single complex coordinate, measured with $d\Re z\,d\Im z$, the integer basis gives the standard axes and the ideal basis gives $(1,1),(-1,1)$. The areas are $1$ and $2$. For $A=I/2$ the matrix is $M_I/2$ and the area is $2/2^2=1/2$. Here the quotient used is $\mathcal O_K/(2A)$, of order $2$. The denominator $1-i$ also clears $A$ because $(1-i)(1+i)/2=1$, giving quotient order $1$ and norm denominator $2$. The fractional lattice contains $1$ and $i$ by the half-difference and half-sum of the ideal generators. In fact $A$ is generated additively by $1$ and $(1+i)/2$, whose second generator has order two modulo $\mathcal O_K$, so $[A:\mathcal O_K]=2$.

**Example 2 (a non-diagonal ideal in a real quadratic field). [Expository]** In $K=\mathbb Q(\sqrt5)$ the integer basis is $(1,\phi)$ with $\phi=(1+\sqrt5)/2$. Write $\phi'=(1-\sqrt5)/2$. Take $I=(2+\phi)$. Since $\phi^2=\phi+1$, the ideal basis is $(2+\phi,1+3\phi)$ and
$$
 M_I=\begin{pmatrix}2&1\\1&3\end{pmatrix},\qquad \det M_I=5.
$$
Subtract three times the first column from the second to get $(-5,0)^{\mathsf T}$. Thus the columns give the kernel of $a+b\phi\mapsto a-2b\bmod 5$, and $0,1,2,3,4$ represent the five cosets. Both embeddings into $\mathbb C$ have real image, so the mixed space uses two real axes. The integer columns $(1,1),(\phi,\phi')$ give determinant $\phi'-\phi=-\sqrt5$. The ideal columns $(2+\phi,2+\phi'),(1+3\phi,1+3\phi')$ give determinant
$$
 (2+\phi)(1+3\phi')-(2+\phi')(1+3\phi)=5(\phi'-\phi)=-5\sqrt5.
$$
The mixed areas are $\sqrt5$ and $5\sqrt5$. The integer bases in both examples follow from the quadratic ring-of-integers formula. [Milne, Example 2.41, p. 39](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Definitions. [Expository]** Fix a number field $K$ of degree $n$, write $R=\mathcal O_K$, and choose an integral basis $b=(b_1,\ldots,b_n)$. For a nonzero integral ideal $J$, let $N(J)=\#(R/J)$ be its absolute norm. A fractional ideal $A$ is an $R$-submodule of $K$ for which $J=dA\subseteq R$ for some $0\ne d\in R$. Multiplication by $d$ on $K$ has matrix $D_d$ in $b$ with signed determinant $N_{K/\mathbb Q}(d)$, by the determinant definition of the element field norm. For $A\ne0$, set $N(A)=N(J)/|N_{K/\mathbb Q}(d)|$. The determinant formula below proves independence of $d$. [Milne, pp. 31–32 and Proposition 4.2, pp. 69–70](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Pinned declarations. [Lean, read]** In `Mathlib/NumberTheory/NumberField/FractionalIdeal.lean:77–85,106–114`, assume `[Field K] [NumberField K]`. The argument `I : (FractionalIdeal (𝓞 K)⁰ K)ˣ` is a unit of the fractional ideal monoid, which over the Dedekind ring $R$ encodes a nonzero fractional ideal. `basisOfFractionalIdeal K I` is a $\mathbb Q$-basis of $K$ on the indices of the chosen $\mathbb Z$-basis of $I$. `det_basisOfFractionalIdeal_eq_absNorm` takes a bijection `e` from the integer-basis indices to the ideal-basis indices. The determinant uses the ideal vector indexed by `e i` in column `i` and expresses it in `integralBasis K`. The right side is the rational `FractionalIdeal.absNorm I.1`, the absolute ideal norm over $\mathbb Q$. The absolute value on the left removes the sign of the basis determinant. `CanonicalEmbedding/Basic.lean:742` calls this theorem in the mixed-coordinate proof. All Mathlib locations here are at `0df444a360eaa60ab8c11dca51a86af692955474`. [Pinned declaration and proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/FractionalIdeal.lean#L72-L114)

**Lemma (the ideal determinant). [Lean, read]** Every nonzero fractional ideal $A$ has a $\mathbb Z$-basis $f=(f_1,\ldots,f_n)$ that is also a $\mathbb Q$-basis of $K$. Write $f_j=\sum_i m_{ij}b_i$ and $M_A=(m_{ij})$. Then $|\det M_A|=N(A)$. For $A\subseteq R$, the entries are integers and $N(A)=[R:A]$.

*Proof.* For a nonzero integral ideal $J$, choose $0\ne x\in J$. Since $xR\subseteq J\subseteq R$ and multiplication by $x$ is invertible on $K$, the rational span of $J$ is $K$. A subgroup of the finite free abelian group $R$ is free. Its basis has $n$ members because an integer-independent family in $K$ is rationally independent by clearing the coefficients of a rational relation. This makes the integral inclusion matrix $M_J$ nonsingular.

Apply the Smith quotient argument of [§17.4.22](#17422-finite-ideal-quotients-and-the-absolute-norm) in the two chosen bases. The $b$-coordinate map takes $R/J$ to $\mathbb Z^n/M_J\mathbb Z^n$. Write $UM_JV=\operatorname{diag}(s_1,\ldots,s_n)$ with $U,V$ invertible over $\mathbb Z$. The right change $V$ preserves the image, and the left change $U$ induces an isomorphism of the quotient with the quotient by the diagonal image. All $s_i$ are nonzero. Each diagonal coordinate has a unique residue from $0$ to $|s_i|-1$, so the quotient has $\prod_i|s_i|$ elements. This equals $|\det M_J|$ because each change of basis has determinant $\pm1$. [Milne, pp. 31–32](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

For general $A\ne0$, let $J=dA$ with $0\ne d\in R$. Multiplication by $d$ gives an additive isomorphism $A\to J$ and is invertible on $K$. Thus $A$ is free of rank $n$ and its basis spans $K$ over $\mathbb Q$. In the basis $df_1,\ldots,df_n$ of $J$, the inclusion matrix is $D_d M_A$. Therefore
$$
 N(J)=|\det(D_d M_A)|=|N_{K/\mathbb Q}(d)|\,|\det M_A|.
$$
Divide by the nonzero field norm in absolute value. This works for any clearing denominator and for $d=1$ in the integral case. A positive integer $q$ clearing the denominators exists by taking a common multiple of the denominators of all entries of $M_A$. Since $D_q=q\,\mathrm{Id}_n$, we get $N(qA)=q^nN(A)$. Changing either integral basis multiplies the determinant by a sign. [Pinned denominator proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/FractionalIdeal/Norm.lean#L104-L130)

**How the proof is assembled. [Lean, read]** `equivNum` transports freeness and finite generation by multiplying the ideal by its chosen denominator. In `NumberField/FractionalIdeal.lean:48–96`, the nonzero norm of the numerator ideal belongs to that ideal. For a field element written as an algebraic integer divided by a nonzero rational integer, multiplying both parts by this norm puts the numerator in the numerator ideal, which is contained in the original fractional ideal, while keeping the denominator nonzero. This supplies localization of the inclusion over $\mathbb Z$ and yields the same family as a rational basis. The span lemma recovers the original fractional ideal. Lines 106–114 apply `FractionalIdeal.abs_det_basis_change` to the integer basis and the reindexed chosen ideal basis, then identify their coordinates using `basisOfFractionalIdeal_apply`.

`FractionalIdeal/Norm.lean:108–130` first maps the chosen ideal basis to the numerator by `equivNum`. `Ideal.natAbs_det_basis_change` (`Ideal/Norm/AbsNorm.lean:294–296`) restricts scalars and invokes `Submodule.natAbs_det_basis_change` (`FreeModule/Finite/CardQuotient.lean:85–92`). Its determinant is that of the equivalence sending each ambient basis vector to its corresponding ideal basis vector, followed by inclusion. Lines 35–80 replace the equivalence by the Smith basis equivalence, changing the determinant by a unit. The diagonal coefficients supply both the determinant factors and the cyclic quotient factors. In the fractional proof, the cast of the integral matrix agrees entry by entry with the coordinates of $df_j$. `Matrix.det_mul` separates the multiplication determinant and `Algebra.norm_localization` identifies it over $\mathbb Q$ with the cast of the integer norm. The nonzero norm cancels. The norm API proves denominator independence directly by comparing $d'(dA)$ and $d(d'A)$ using multiplicativity of integral ideal norms. [Source ledger](../sources/SOURCES.md#p13-fractional-ideal-basis-and-determinant)

**Lemma (transport to the mixed lattice). [Lean, read]** Write $\iota:K\to E=\mathbb R^{r_1}\times\mathbb C^{r_2}$ for the mixed embedding, with one unscaled coordinate per complex conjugate pair and product Lebesgue measure. Put $\Lambda_A=\iota(A)$. Then
$$
 \frac{\operatorname{covol}(\Lambda_A)}{\operatorname{covol}(\Lambda_R)}=|\det M_A|=N(A).
$$
For an integral ideal, the embedding also identifies $R/A$ with $\Lambda_R/\Lambda_A$ additively.

*Proof.* Let $B$ have the real coordinate columns of $\iota(b_i)$. It is invertible by the integer-lattice basis argument of §17.4.18. Since $\iota$ is $\mathbb Q$-linear, the real coordinate matrix of $\iota(f_j)$ is $BM_A$. These independent columns generate $\Lambda_A$ over $\mathbb Z$. The image of $[0,1)^n$ under a basis matrix is a fundamental parallelepiped by taking integer parts in that basis. Its measure is the absolute determinant by linear change of variables. Dividing $|\det(BM_A)|$ by $|\det B|$ gives $|\det M_A|$. Replacing $A$ by $qA$ multiplies the determinant by $q^n$, the same power as for the norm. For $A\subseteq R$, the embedding is an additive bijection $R\to\Lambda_R$ carrying $A$ onto $\Lambda_A$, and hence induces the stated quotient isomorphism.

The source uses the coordinate identity in `CanonicalEmbedding/Basic.lean:701–715,735–747`. Nonvanishing of the norm makes the real determinant nonzero, producing `fractionalIdealLatticeBasis` at lines 752–763. The span and fundamental-domain results at lines 765–804 identify the lattice as the image of the same ideal. [Pinned mixed-coordinate proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/CanonicalEmbedding/Basic.lean#L701-L804)

**Return to Minkowski. [Lean, read]** `volume_fundamentalDomain_fractionalIdealLatticeBasis` (`CanonicalEmbedding/ConvexBody.lean:449–461`) aligns the index sets and uses the real determinant to multiply the integer fundamental volume by $N(A)$. `covolume_idealLattice` (`Discriminant/Basic.lean:135–144`) inserts the integer volume $2^{-r_2}\sqrt{|D_K|}$ from §17.4.18. `minkowskiBound` (`ConvexBody.lean:444–446`) uses $2^n$ times the ideal fundamental volume. In archive [A2](../sources/SOURCES.md#a2), `ExistsSmallMemIdeal.lean:31–41,51–67` packs a nonzero integral ideal as a fractional ideal unit, rewrites the threshold using these formulas and converts back to the integral norm. The small element returned lies in the original ideal. A direct use of the rational determinant is `IdxNOneMulAbsNorm.lean:38–62`. When $R\subseteq A$, the inclusion in the opposite direction has matrix $M_A^{-1}$, so the proof obtains $[A:R]N(A)=1$ by multiplying the two determinants. [A2 paths and pin](../sources/SOURCES.md#p13-fractional-ideal-basis-and-determinant)

**Remarks. [Expository]**

1. *Changing the ambient order changes the index.* In Example 2, $R_0=\mathbb Z[\sqrt5]=\mathbb Z+2\mathbb Z\phi$ has index $2$ in $R$. Already $2+\phi$ lies outside $R_0$. To compare two valid indices of the same lattice, use $2I\subset R_0$. Its basis in $(1,\phi)$ has matrix $2M_I$ of determinant $20$. In $(1,\sqrt5)$ the columns are $(5,1)^{\mathsf T},(5,3)^{\mathsf T}$ and the determinant is $10$. The mixed area of $R_0$ is $2\sqrt5$, so the same area $20\sqrt5$ gives ratio $10$ over $R_0$ and $20$ over $R$. The latter is the absolute ideal norm of $2I$.
2. *The zero ideal loses full rank.* For $A=0$ the ideal basis is empty, while the integer lattice has rank $n\ge1$. The quotient $R/0$ is infinite and the mixed image is a single point of ambient Lebesgue measure zero. Lean assigns natural cardinal zero to the infinite quotient, and `FractionalIdeal.absNorm` takes the value zero there. The determinant comparison and the full lattice used for Minkowski both require a nonzero ideal.
3. *Classical precedent.* Milne gives the index determinant and the integral-ideal fundamental volume. The calculation here follows those classical steps and the pinned denominator proof. [Milne, pp. 31–32 and Proposition 4.26, pp. 79–80](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

#### 17.4.18.2 Integral trace duals and the different

**Motivation. [Expository]** The norm–covolume formula in §17.4.18.1 measures the size of an ideal lattice. Its dual asks for the functionals taking integer values on that lattice. Field trace supplies the functionals, the different records their integrality, and the mixed embedding translates them to Euclidean coordinates.

**Examples. [Expository]** Take $K=\mathbb Q(s)$ with $s^2=-7$, and $\omega=(1+s)/2$. The quadratic integral-basis formula gives $\mathcal O_K=\mathbb Z[\omega]$. We will compute the duals of the nonintegral fractional ideal $I=(\omega/3)\mathcal O_K$ and of the proper order $A=\mathbb Z[s]$ in the original coordinates $(1,s)$. [Milne, Example 2.41, p. 39](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Definitions. [Expository]** Write $R=\mathcal O_K$, $T=\operatorname{Tr}_{K/\mathbb Q}$ and $B(x,y)=T(xy)$. The perfect trace pairing identifies $K$ with $\operatorname{Hom}_{\mathbb Q}(K,\mathbb Q)$ by $x\mapsto B(x,-)$. For any full $\mathbb Z$-lattice $L\subset K$ define
$$
 L^\vee=\{x\in K:T(xL)\subseteq\mathbb Z\}.
$$
Every homomorphism $L\to\mathbb Z$ extends uniquely to a rational linear functional because a $\mathbb Z$-basis of $L$ is a $\mathbb Q$-basis of $K$. Under trace, $\operatorname{Hom}_{\mathbb Z}(L,\mathbb Z)$ thus corresponds to the sublattice $L^\vee$ of the full rational dual. The codifferent is $C=R^\vee$ and the different is $\mathfrak D_K=C^{-1}$. For a nonzero fractional ideal $U$, write $U^{-1}=(R:U)=\{x:xU\subseteq R\}$. Trace integrality gives $R\subseteq C$. The full lattice description below and stability under $R$ make $C$ a nonzero fractional ideal, so $0\ne\mathfrak D_K\subseteq R$. [Sutherland, Lecture 5, §5.2](https://math.mit.edu/classes/18.785/2021fa/LectureNotes5.pdf)

**Lemma 1 (localization of the ideal dual). [Expository]** Specializing the relative formula of §19.3.15 gives, for every nonzero fractional $R$-ideal $I$,
$$
 I^\vee=(C:I)=CI^{-1}=\mathfrak D_K^{-1}I^{-1}.
$$
For a nonzero prime $\mathfrak p$ of $R$, if $I_{\mathfrak p}=a_{\mathfrak p}R_{\mathfrak p}$, then
$$
 (I^\vee)_{\mathfrak p}=(C_{\mathfrak p}:I_{\mathfrak p})
 =a_{\mathfrak p}^{-1}C_{\mathfrak p}.
$$

*Proof.* In the inherited ideal test, $T(xI)\subseteq\mathbb Z$ is equivalent to $xI\subseteq C$. In the forward direction test $T((xy)r)$ for $y\in I$, $r\in R$, using $ry\in I$. In the reverse direction take $r=1$. For the invertible ideal step, $CI^{-1}I=C$ supplies one inclusion in $(C:I)$. In the other direction write $1=\sum_j u_jv_j$ with $u_j\in I$, $v_j\in I^{-1}$, and expand $x=\sum_j(xu_j)v_j$. Each $xu_j$ belongs to $C$. Invertibility is supplied by §17.4.21 for integral ideals and passes to nonzero scalar multiples.

Inside $K$, a fraction $x/s$ with $xI\subseteq C$ and $s\notin\mathfrak p$ sends $I_{\mathfrak p}$ into $C_{\mathfrak p}$. Conversely, for $zI_{\mathfrak p}\subseteq C_{\mathfrak p}$ choose finitely many $R$-generators $y_j$ of $I$ and $s_j\notin\mathfrak p$ such that $s_jzy_j\in C$. Then $s=\prod_j s_j$ satisfies $szI\subseteq C$, so $z=(sz)/s\in(C:I)_{\mathfrak p}$. Over the DVR $R_{\mathfrak p}$, testing the generator $a_{\mathfrak p}$ gives the displayed answer. The same denominator argument with $R$ in place of $C$ gives $(I^{-1})_{\mathfrak p}=a_{\mathfrak p}^{-1}R_{\mathfrak p}$. Products of ideals commute with localization since they consist of finite sums of products. The localized product formula thus has both inclusions, and local equalities detect global membership. Indeed, if $x\notin M$ for an $R$-submodule $M\subseteq K$, the proper ideal $\{r:rx\in M\}$ lies in a maximal ideal $\mathfrak p$, so no multiplier outside $\mathfrak p$ puts $x$ in $M$.

One can also localize the scalar trace tests over $\mathbb Z$ at a rational prime $p$. A $\mathbb Z$-basis of $I$ gives finitely many trace values, so if all belong to $\mathbb Z_{(p)}$ one common denominator prime to $p$ makes them integral. This gives $(I^\vee)\otimes\mathbb Z_{(p)}$ by testing $I\otimes\mathbb Z_{(p)}$ against $\mathbb Z_{(p)}$, within $K$. The completed coefficient-ring example is in §10.4.7.12. $\square$

**Lemma 2 (coordinates, discriminant and bidual). [Expository]** Let $b$ be an integral basis of $R$, let $G=(T(b_i b_j))$, and let $M$ have the columns of a $\mathbb Z$-basis of $I$ in $b$. With signed discriminant $\Delta_K=\det G$ and absolute ideal norm $N$,
$$
 [I^\vee]_b=G^{-1}M^{-\mathsf T}\mathbb Z^n,\qquad
 \det(M^{\mathsf T}GM)=\Delta_K N(I)^2,\qquad
 N(\mathfrak D_K)=|\Delta_K|.
$$
Also $(I^\vee)^\vee=I$.

*Proof.* For $v=[x]_b$ the trace tests on the basis of $I$ are exactly $M^{\mathsf T}Gv$. Inverting gives the first formula. This also describes a full dual lattice for any full lattice in $K$. The second formula is the Gram change of basis using the norm–determinant identity of §17.4.18.1. Taking $I=R$ shows $N(C)=|\Delta_K|^{-1}$ by that same identity, so multiplicativity gives $N(\mathfrak D_K)=|\Delta_K|$. For the bidual put $P=G^{-1}M^{-\mathsf T}$. Symmetry gives $P^{\mathsf T}G=M^{-1}$, so testing on the dual basis restores $M\mathbb Z^n$. Equivalently the ideal identity yields $C(CI^{-1})^{-1}=I$. $\square$

**Lemma 3 (mixed and Euclidean coordinates). [Expository]** In the unscaled mixed space $E=\mathbb R^{r_1}\times\mathbb C^{r_2}$ of §17.4.18 put $\Lambda=\iota(I)$. Let $J$ fix the real slots and conjugate the complex slots, and let $S$ fix the real slots and multiply each complex slot by $\sqrt2$. For the integer-test dual relative to the ordinary real dot product,
$$
 \Lambda^{\mathrm{Euc}}=S^2J\,\iota(I^\vee),\qquad
 (S\Lambda)^{\mathrm{Euc}}=SJ\,\iota(I^\vee).
$$
The trace-dual covolume product in unscaled Lebesgue measure is $2^{-2r_2}$. In measure $2^{r_2}$ times Lebesgue measure it is $1$.

*Proof.* A conjugate pair contributes twice the real part of the product, so the trace extends to the real bilinear form
$$
 B_E(u,v)=\sum_{j=1}^{r_1}u_jv_j+
 2\sum_{k=1}^{r_2}\Re(u_{r_1+k}v_{r_1+k})
 =\langle Su,SJv\rangle .
$$
The ideal basis embeds as a real basis by §17.4.18.1. The embedded rational trace-dual basis is biorthogonal for $B_E$. Every vector of $E$ has coefficients in this biorthogonal basis equal to its trace tests on the primal basis, so the integral tests cut out exactly $\iota(I^\vee)$ in $E$. Since $B_E(u,v)=\langle u,S^2Jv\rangle$, converting the testing vector to raw Euclidean coordinates gives the first identity. Testing the scaled lattice gives the second by the displayed inner product. Conjugation acts slotwise, without requiring a field automorphism of $K$.

Lemmas 1–2 give $N(I^\vee)=1/(|\Delta_K|N(I))$. The two covolumes from §17.4.18.1 are $2^{-r_2}\sqrt{|\Delta_K|}N(I)$ and $2^{-r_2}\sqrt{|\Delta_K|}N(I^\vee)$, giving the stated product. Scaling by $\sqrt2$ on a complex plane multiplies area by $2$, so $S$ induces the same covolume factor as changing the measure. $\square$

**Lemma 4 (power integral bases). [Expository]** Suppose $\alpha\in R$, $K=\mathbb Q(\alpha)$, and $f$ is the monic minimal polynomial of $\alpha$. Then $A=\mathbb Z[\alpha]$ has $A^\vee=f'(\alpha)^{-1}A$. If $1,\alpha,\ldots,\alpha^{n-1}$ is an integral basis of $R$, then $\mathfrak D_K=f'(\alpha)R$.

*Proof.* Integrality gives $f\in\mathbb Z[X]$, and monic division and minimality give the power basis of $A$. Consume the field formula from §5.3.1.10. The coefficients of $f(X)/(X-\alpha)$, divided by $f'(\alpha)$, give the field trace-dual basis. In descending degree the undivided coefficients have the form $\alpha^k$ plus integer combinations of lower powers, by synthetic division. Successive subtraction shows their integer span is $A$. Thus the integer span of the dual basis is $f'(\alpha)^{-1}A$. Here $f'(\alpha)\ne0$ by separability. The power integral-basis condition identifies $A$ with $R$, so the last lattice is $C$ and inversion gives the formula for $\mathfrak D_K$. $\square$

**Worked calculations. [Expository]** In the example field $T(u+vs)=2u$ and $\omega^2=\omega-2$. Put $t=\omega/3$. The ideal basis $(t,t\omega)$ is $((1+s)/6,(-3+s)/6)$. Its trace tests on $u+vs$ are $(u-7v)/3$ and $(-3u-7v)/3$. If the values are $m,n\in\mathbb Z$, the solution is $u=3(m-n)/4$, $v=-(9m+3n)/28$. Thus the dual columns are
$$
 d_1=3/4-9s/28,\qquad d_2=-3/4-3s/28 .
$$
The minimal polynomial $X^2-X+2$ gives $\mathfrak D_K=sR$ since $\omega$ gives the integral basis. In the original coordinates $d_2=3/(s\omega)$ and $d_1+d_2=3/s=d_2\omega$. Hence $(d_2,d_1+d_2)$ is a basis of $(s t)^{-1}R$ and the inverse integer change of basis recovers $(d_1,d_2)$. For $s=i\sqrt7$ the raw Euclidean dual has basis $2\overline{d_1},2\overline{d_2}$. For example $\langle t,d_1\rangle=1/8-3/8=-1/4$ and $\langle t,2\overline{d_1}\rangle=1$. With $\Delta_K=-7$ and $N(I)=2/9$, the dual norm is $9/14$ and the two raw covolumes are $\sqrt7/9$ and $9/(4\sqrt7)$.

For $A=\mathbb Z[s]$ the Gram matrix on $(1,s)$ is $\operatorname{diag}(2,-14)$. Thus $A^\vee=\tfrac12\mathbb Z+(-s/14)\mathbb Z=(2s)^{-1}A$. The witness $1/2$ belongs to $A^\vee$, but $T(\omega/2)=1/2$ excludes it from $C$. The inverse of $A^\vee$ as a principal fractional $A$-ideal is $(2s)A$. Even after extension to $R$ the ideal $(2s)R$ is properly contained in $sR$. The order discriminant is $-28$. The integer-ring Gram matrix on $(1,\omega)$ has rows $(2,1),(1,-3)$ and discriminant $-7$. The index $[R:A]=2$ accounts for the square factor. For the conductor, write $z=a+bs\in A$ and test $z\omega=((a-7b)+(a+b)s)/2\in A$. The condition $a\equiv b\bmod2$ cuts out exactly $2R$. Thus the derivative ideal in $R$ is the conductor times the field different in this example.

**Remarks. [Lean, read]** The pinned source packages the submodule trace test as a fractional ideal using a discriminant denominator. It applies the product test with the dual of the unit ideal in both directions, and identifies the different by inverting that unit-ideal dual. For a general integral generator the derivative theorem retains the conductor. The fractional-ideal operation assigns dual zero to the zero ideal, whereas the trace-test submodule of zero is all of $K$. Lemmas 1–3 on fractional ideals use $I\ne0$.

In A2, the Tate thesis files turn the ideal formula into the inverse of $I\mathfrak D_K$ and negate the sum of its two prime exponents. They transport the trace-dual basis into the mixed space and use the weighted conjugate map to obtain the ordinary Euclidean dual. This is background for Chapter 17, with actual source consumers in the Tate thesis files. Local R3 covers the bodies and calls listed in the register. [Paper] Milne gives the monogenic lattice formula. [Community] and [Open] archive verification records retain their existing scopes. [Source register](../sources/SOURCES.md#chapter-17-integral-trace-duals-and-the-different)

#### 17.4.18.3 Why the different and codifferent quotients have the same index

**Motivation.** Let $R$ be the ring of integers of a number field, $D$ its different and $C=D^{-1}$ its codifferent. The ideal norm counts $R/D$, while the trace matrix computes the index of $R$ in $C$. These two computations agree because there is an $R$-linear isomorphism $R/D\simeq C/R$. The construction uses a scalar that generates $C$ modulo $R$. This is a weaker requirement on the scalar than generating $C$ as an ideal. [Pinned source register](../sources/SOURCES.md#ch17-fractional-ideal-quotient)

**First example.** Take $F=\mathbb Q(\sqrt{13})$, write $s=\sqrt{13}$ and $\omega=(1+s)/2$. The integral basis is $(1,\omega)$ and $\omega^2=\omega+3$. The power-basis formula of [§17.4.18.2](#174182-integral-trace-duals-and-the-different), applied to $X^2-X-3$, gives $D=sR$ and $C=s^{-1}R$. Multiplication by $s$ has columns $(-1,2)$ and $(6,1)$ in the integral basis. The determinant is $-13$ and the gcd of the entries is $1$, so its Smith invariants are $1,13$. The map $a+b\omega\mapsto a+7b\bmod 13$ kills both columns and is surjective, hence the thirteen integers $0,1,\ldots,12$ represent $R/D$. In the basis $(1/s,\omega/s)$ of $C$, the inclusion $R\hookrightarrow C$ has the very same columns. Thus $0,1/s,\ldots,12/s$ represent $C/R$. Division by $s$ and multiplication by $s$ give the two maps on representatives, since $D/s=R$ and $sR=D$. The trace matrix in $(1,\omega)$ is $\left(\begin{smallmatrix}2&1\\1&7\end{smallmatrix}\right)$ and has determinant $13$, the common index. The choice $1/s$ can be made because $C$ is principal in this example. [Quadratic integral bases, Milne v3.08, Example 2.41, p. 39](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=39)

**Definition.** For the general construction let $R$ be a Dedekind domain with fraction field $F$. A fractional ideal is an $R$-submodule of $F$ that can be multiplied into $R$ by a nonzero denominator. We allow the zero submodule. The unit fractional ideal is $R$ and every nonzero fractional ideal is invertible. Write $I/J$ for the quotient module when $J\subseteq I$ and write $IJ^{-1}$ for the fractional ideal product. For $x\in F$, $xI=(xR)I$. [Milne, v3.08, Theorem 3.20, p. 53](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=53)

**Lemma 1 (one generator modulo a subideal).** For fractional ideals $A,B,E$ with $0\ne A\subseteq E$ and $B\ne0$, there exists $x\in F$ with $E=A+xB$.

*Proof.* First take nonzero integral ideals $U\subseteq V$ and put $T=UV^{-1}$, an integral ideal. Let $S$ be the finite set of prime divisors of $T$. For each $\mathfrak p\in S$ choose
$$
y_{\mathfrak p}\in V\prod_{\mathfrak q\in S\setminus\{\mathfrak p\}}\mathfrak q
                   \ \setminus\ V\prod_{\mathfrak q\in S}\mathfrak q .
$$
Such an element exists because multiplication by a nonzero fractional ideal preserves strict containment, by cancellation with its inverse. The intersection of the distinct primes equals their product, and multiplication by $V$ preserves intersections because it is an order isomorphism. Consequently $y_{\mathfrak p}\notin V\mathfrak p$ while $y_{\mathfrak q}\in V\mathfrak p$ for $\mathfrak q\ne\mathfrak p$. The sum $y=\sum_{\mathfrak p\in S}y_{\mathfrak p}$ belongs to $V$ and avoids $V\mathfrak p$ for every $\mathfrak p\in S$. Write $H=(y)V^{-1}\subseteq R$. If $T+H$ were proper, a maximal ideal $\mathfrak p$ containing it would belong to $S$, and $y\in V\mathfrak p$ would follow from $H\subseteq\mathfrak p$. Thus $T+H=R$ and multiplication by $V$ gives $U+yR=V$. If $S$ is empty, $T=R$ and one may use $y=0$.

For the fractional statement, multiply by $B^{-1}$ to reduce to $B=R$. With $B=R$, choose $d_A,d_E\in R\setminus\{0\}$ so that $d_AA$ and $d_EE$ are integral. Apply the integral result to $U=d_E(d_AA)$ and $V=d_A(d_EE)$, then divide by $d_Ad_E$. This gives $x=y/(d_Ad_E)$ in the reduced problem. Multiplying the reduced identity by $B$ gives the claimed identity in general. Lean packages this choice as <code>divMod</code>. [Factorization.lean:609–658,668–713 at the Mathlib pin](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/DedekindDomain/Factorization.lean#L609-L713)

**Theorem (transport of fractional ideal quotients).** Suppose $J\subseteq I$, $J'\subseteq I'$, $J'\ne0$, $I\ne0$ and $IJ'=I'J$. Then $I/J$ and $I'/J'$ are $R$-linearly isomorphic. In particular, if either denominator has finite index in its numerator, both do and their indices agree. The finiteness condition concerns the indices. The module isomorphism holds for arbitrary residue fields.

*Proof.* By Lemma 1 choose $x$ with $I'=J'+xI$ using $(A,B,E)=(J',I,I')$. The product identity for fractional ideals,
$$
(U+V)(U\cap V)=UV,
$$
follows for nonzero $U,V$ by taking the minimum and maximum prime exponents. It holds when either is zero as well. With $(U,V)=(J',xI)$ this gives
$$
I'(J'\cap xI)=J'(xI)=x(IJ')=I'(xJ).
$$
Cancel $I'\ne0$, which follows from $J'\subseteq I'$ and $J'\ne0$. Therefore $J'\cap xI=xJ$.

The forward map is $u+J\mapsto xu+J'$. Its image lies in $I'/J'$ by the choice of $x$, and changing $u$ by an element of $J$ changes $xu$ by an element of $xJ\subseteq J'$. Multiplication by $x$ is $R$-linear. For the inverse, write $v\in I'$ as $v=j'+xu$ with $j'\in J'$ and $u\in I$, and send $v+J'$ to $u+J$. If $x\ne0$, two decompositions, even for different representatives $v$ of the same class, give $x(u_1-u_2)\in J'\cap xI=xJ$. Cancellation by $x$ gives $u_1-u_2\in J$. The decompositions $xu=0+xu$ and $v=j'+xu$ show that the two compositions are identities. Hence the inverse is linear too. If $x=0$, then $I'=J'$, and cancellation of $J'$ in the cross product gives $I=J$. The two modules are zero, and the inverse is the unique map between them. Lean implements the forward map via <code>Submodule.mapQ</code> and packages its bijectivity as a <code>LinearEquiv</code>. [Factorization.lean:732–791](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/DedekindDomain/Factorization.lean#L732-L791)

**Second example.** Take $F=\mathbb Q(t)$ with $t^2=-5$ and integral basis $(1,t)$ of $R=\mathbb Z[t]$. Put $\mathfrak p=(2,1+t)$. The map $a+bt\mapsto a+b\bmod 2$ is a surjective ring homomorphism with kernel $\mathfrak p$. Indeed a pair with even sum is an integer combination of $2$ and $1+t$, and those two elements span an $R$-stable lattice since $2t=2(1+t)-2$ and $t(1+t)=(1+t)-6$. If $\mathfrak p=\alpha R$, its index would equal $|N_{F/\mathbb Q}(\alpha)|=a^2+5b^2$ for $\alpha=a+bt$, by the multiplication matrix in $(1,t)$. This equation has no solution with value $2$. Thus $\mathfrak p$ is nonprincipal.

The products $4$, $2(1+t)$ and $(1+t)^2=2(t-2)$ lie in $2R$ and generate $\mathfrak p^2$. They generate $2$ because $2(1+t)-2(t-2)-4=2$. Hence $\mathfrak p^2=2R$ and $\mathfrak p^{-1}=\frac12\mathfrak p$. Use $(I,J,I',J')=(R,\mathfrak p,\mathfrak p^{-1},R)$. In the $\mathbb Z$-basis $(1,x)$ of $\mathfrak p^{-1}$ with $x=(1+t)/2$, the inclusion of $R$ has columns $(1,0)$ and $(-1,2)$ because $t=2x-1$. Its Smith invariants are $1,2$ and the target cosets are represented by $0,x$. The source representatives are $0,1$. The actual scalar choice is $x$: the basis proves $\mathfrak p^{-1}=R+xR$, and $2x=1+t$, $(1+t)x=t-2$ give $x\mathfrak p\subseteq R$. Conversely $x(a+bt)=a x+b(x-3)$ belongs to $R$ exactly when $a+b$ is even. Thus the inverse sends $r+n x+R$ to $n+\mathfrak p$, with $r\in R$ and $n\in\mathbb Z$. Changing the decomposition changes $n$ by an even integer. Both indices are $2$. The inverse ideal is itself nonprincipal, since the inverse of a principal fractional ideal is principal. The element $x$ generates its quotient modulo $R$. It comes directly from Lemma 1 with denominators $1,2$, integral ideals $U=2R$, $V=\mathfrak p$, and the single prime divisor $\mathfrak p$ of $UV^{-1}=\mathfrak p$. Choose $y_{\mathfrak p}=1+t\in\mathfrak p\setminus\mathfrak p^2$, giving $x=y_{\mathfrak p}/2$. The exponents of $\mathfrak p$ and $\mathfrak p^{-1}$ at $\mathfrak p$ are $1$ and $-1$, with all other exponents zero. [Quadratic integral bases, Milne v3.08, Example 2.41, p. 39](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=39)

**Prime exponent interfaces.** Write $v_{\mathfrak p}(J)$ for the prime exponent of a nonzero integral ideal. For a nonzero fractional ideal $I=a^{-1}J$ with $a\in R\setminus\{0\}$, Lean's <code>FractionalIdeal.count</code> uses $v_{\mathfrak p}(J)-v_{\mathfrak p}(aR)$. If $I=b^{-1}L$ as well, then $bJ=aL$. Additivity of integral prime exponents makes the two differences equal. With $I'=b^{-1}L$ now a second nonzero fractional ideal, the product is $(ab)^{-1}JL$. Additivity for $JL$ and $(ab)R$ gives <code>count_mul</code>. Since the unit ideal has exponent zero, applying the product law to $I^{-1}I$ gives the inverse sign. Lean proves the more general sign law for opposite integer powers by adding the powers, then specializes to $-1$ in <code>count_inv</code>. A2's <code>count_traceDualIdeal</code> uses that exact inverse and product pair on $(ID)^{-1}$, with $I$ a unit and $D\ne0$, to obtain $-v_{\mathfrak p}(I)-v_{\mathfrak p}(D)$. [Factorization.lean:305–403,444–457](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/DedekindDomain/Factorization.lean#L305-L457) · [A2 call and archive pin](../sources/SOURCES.md#ch17-fractional-ideal-quotient)

**The number-field consumer.** For any nonzero integral ideal $A$ of a Dedekind domain, the theorem with $(I,J,I',J')=(R,A,A^{-1},R)$ gives $R/A\simeq A^{-1}/R$. Here $AA^{-1}=R$ and inversion sends $A\subseteq R$ to $R\subseteq A^{-1}$.

In <code>NumberField.absNorm_differentIdeal</code>, the source assumes a number field $F$, a commutative ring $R$ with an $R$-algebra structure on $F$, <code>IsFractionRing R F</code>, <code>IsDedekindDomain R</code>, <code>CharZero R</code> and <code>Module.Finite ℤ R</code>. Under these conditions $R$ is the integral closure of $\mathbb Z$ in $F$: elements of $R$ are integral over $\mathbb Z$ by finiteness, and an element of $F$ integral over $\mathbb Z$ is integral over $R$ and belongs to $R$ by integral closedness. Write $D=\operatorname{differentIdeal}(\mathbb Z,R)$ and regard it as a fractional ideal via the inclusion in $F$. The call supplies, in order,
$$
(I,J,I',J')=(R,D,D^{-1},R),
\qquad
R\cdot R=D^{-1}D,\quad D\subseteq R,\quad R\subseteq D^{-1},
\quad R\ne0,\quad R\ne0 .
$$
The first equality uses <code>differentIdeal_ne_bot</code> and inverse cancellation. The containment $D\subseteq R$ uses <code>coeIdeal_le_one</code>. The containment $R\subseteq D^{-1}$ uses order reversal of inversion on nonzero fractional ideals. The final two witnesses are <code>one_ne_zero</code>. The inverse formula in [§17.4.18.2](#174182-integral-trace-duals-and-the-different) identifies $D^{-1}$ with $C$. The source uses <code>Nat.card_congr this.toEquiv</code> to consume the linear equivalence as a cardinal equality. On the left it has already transported the relative index from the integral ideal to its image in $F$ by the injective algebra map. On the right it converts the relative index in the trace-dual basis to the absolute trace determinant. For an integral basis $(b_i)$ and its trace-dual basis $(b_i^\vee)$, the columns of the inclusion $R\hookrightarrow C$ are the coordinates of $b_j$ in $(b_i^\vee)$, namely $\operatorname{Tr}_{F/\mathbb Q}(b_ib_j)$. They form an integral matrix $G$ with nonzero determinant by nondegeneracy of the field trace. Hence the cokernel is finite, with order $|\det G|$, and the finite index transfer gives $N(D)=|R/D|=|C/R|=|\det G|$. This is the quotient step in the existing different norm proof used in [Chapter 5's finite ramification bound](05-the-square-root-barrier-core-gm.md#53129-how-finite-ramification-bounds-the-discriminant). [Discriminant/Different.lean:35–77](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/Discriminant/Different.lean#L35-L77)

**Remarks on choices and hypotheses.**

- The scalar is chosen modulo a subideal, using finitely many prime conditions. Different choices can induce different maps. For instance, $-1/s$ works in the first example and gives the negative of the isomorphism from $1/s$. The codifferent quotient is a quotient module. In that example the class of $1/s$ multiplied using representatives $1/s$ or $1/s+1$ in one factor would differ by $1/s\notin R$, so multiplication by representatives cannot give a ring structure on the quotient.
- Finitely many prime divisors need only a nonzero ideal in a Dedekind domain. A finite *cardinality* needs more. Take $R=\mathbb Q[T]$ and $D=TR$. Division by $T$ still gives the isomorphism, with both quotients isomorphic to the infinite set underlying $\mathbb Q$.
- The signature needs only the two explicit nonzero witnesses $J'\ne0$ and $I\ne0$. They imply $I'\ne0$ by inclusion and $J\ne0$ by the cross product. Dropping $J'\ne0$ permits $(I,J,I',J')=(R,0,0,0)$, with quotients $R$ and $0$. Dropping $I\ne0$ over $R=\mathbb Z$ permits $(0,0,\mathbb Z,2\mathbb Z)$, with quotients $0$ and $\mathbb Z/2\mathbb Z$.
- For a noninvertible example let $R=\mathbb F_2[T^3,T^4,T^5]$ and $\mathfrak m=(T^3,T^4,T^5)$. Its fraction field is $\mathbb F_2(T)$, and $T$ is integral over $R$ and outside $R$. The ideal $\mathfrak m$ is noninvertible: $T\mathfrak m\subseteq\mathfrak m$, so an inverse would give $TR\subseteq R$ after multiplying. With $(I,J,I',J')=(R,\mathfrak m,\mathfrak m,\mathfrak m^2)$ the containments, nonvanishing and cross product all hold. The source $R/\mathfrak m$ has two elements. Since $\mathfrak m=T^3\mathbb F_2[T]$ and $\mathfrak m^2=T^6\mathbb F_2[T]$, the target $\mathfrak m/\mathfrak m^2$ has basis $T^3,T^4,T^5$ over $\mathbb F_2$ and eight elements.
- **Zero conventions.** Lean sets the fractional inverse of zero to zero, and <code>divMod</code> returns zero when its containment or either required nonzero test fails. <code>count</code> assigns zero to the zero ideal, so <code>count_inv</code> still holds there. The total form <code>count_mul'</code> returns zero for a zero factor. The unbranched product rule would fail with $I=0$ and $I'=\mathfrak p$, whose exponent at $\mathfrak p$ is $1$. For a number ring, <code>Ideal.absNorm_bot = 0</code> follows the <code>Nat.card</code> convention for the infinite quotient $R/0$. The inclusion $R\subseteq 0^{-1}$ fails in this branch. In the actual different calculation nonvanishing was supplied before invoking the quotient isomorphism. [Inverse.lean:44–50](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/FractionalIdeal/Inverse.lean#L44-L50) · [AbsNorm.lean:184–219](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Ideal/Norm/AbsNorm.lean#L184-L219)

**Reading scope.** [Lean, read] covers the named Mathlib quotient construction and prime exponent bodies and their exhibited calls. [Expository] marks the proofs on representatives, scalar choices and calculations here. [Open] Independent review of this subsection and kernel replay are separate from source reading. [Declaration register](../sources/SOURCES.md#ch17-fractional-ideal-quotient) · [§17.4.18.4, the finite coprimality input](#174184-how-one-element-controls-finitely-many-prime-places)

#### 17.4.18.4 How one element controls finitely many prime places

**Motivation.** The scalar in [§17.4.18.3](#174183-why-the-different-and-codifferent-quotients-have-the-same-index) is chosen to make a fractional ideal cyclic modulo a smaller one. At each relevant prime there is an element that works at that prime. Adding arbitrary such elements can destroy the desired residue. The Chinese remainder theorem (CRT) provides coefficients that preserve one residue and kill the others. The proof of the scalar choice in Mathlib uses this same separation in the form of an intersection equal to a product. [Chapter 5's finite Artinian case](05-the-square-root-barrier-core-gm.md#lemma-1-maximal-spectrum-product-decomposition-of-reduced-artinian-algebras-lean-read) uses the coordinates of the maximal ideals themselves. Here the congruences can prescribe higher powers of those ideals. [Pinned source register](../sources/SOURCES.md#ch17-coprime-powers-crt)

**Example 1 (three prime powers in $\mathbb Z$).** Prescribe $5$ modulo $8=2^3$, $4$ modulo $9=3^2$, and $7$ modulo $25=5^2$. Put $N=8\cdot9\cdot25=1800$. The complementary products $225,200,72$ reduce to $1,2,22$ at their own moduli, with inverses $1,5,8$, respectively. Thus $225,1000,576$ are each $1$ at their own modulus and $0$ at the other two. The weighted sum gives
$$
5\cdot225+4\cdot1000+7\cdot576=9157\equiv157\pmod{1800}.
$$
Indeed $157=19\cdot8+5=17\cdot9+4=6\cdot25+7$. The kernel of the residue map on $\mathbb Z$ consists of the integers divisible by all three moduli, exactly $1800\mathbb Z$ by integer coprimality. The full solution set is $157+1800\mathbb Z$, and the kernel index is $1800$. The same three coefficients lift any tuple, so the quotient by the kernel is isomorphic as a ring to the product of the three residue rings.

**Example 2 (two nonprincipal prime powers).** Put $t=\sqrt{-5}$ and $R=\mathbb Z[t]$, the ring of integers of $\mathbb Q(t)$ with basis $(1,t)$. Take $\mathfrak p=(2,1+t)$ from the preceding section and $\mathfrak q=(3,t-1)$. These are the kernels of evaluation at $1$ modulo $2$ and $3$, respectively. For either evaluation the relation $t^2=-5$ is respected, and its kernel consists of $a+bt$ with $a+b$ divisible by the modulus, giving the displayed ideals. Both quotients are fields. The identity $3-2=1$ gives $\mathfrak p+\mathfrak q=R$. [Milne, *Algebraic Number Theory*, v3.08, Example 2.41, p. 39](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=41)

Use the original prime ideals to compute their powers. The products $4,2(1+t),2(t-2)$ generate $\mathfrak p^2$. They lie in $2R$ and $2(1+t)-2(t-2)-4=2$, so $\mathfrak p^3=2\mathfrak p=(4,2+2t)$. Its additive basis is $4,2+2t$, by doubling the basis $2,1+t$ of the evaluation kernel at $2$. In particular,
$$
 a+bt\in\mathfrak p^3\quad\Longleftrightarrow\quad
 b\in2\mathbb Z,\quad a\equiv b\pmod4.
$$
For $\mathfrak q^2$ the product generators are $9$, $3(t-1)$ and $(t-1)^2$. The last two add to $t-7$. Evaluation at $t=7$ modulo $9$ kills the three generators and has kernel $(9,t-7)$, so $\mathfrak q^2=(9,t-7)$. For $\mathfrak q^3$ the product generators are $27$, $9(t-1)$, $3(t-7)$ and $(t-7)(t-1)$. The second and fourth add to $t-7$. Evaluation at $7$ modulo $27$ respects $t^2=-5$ since $7^2+5=54$. It kills the four generators, and its kernel $(27,t-7)$ is contained in the ideal they generate. Hence $\mathfrak q^3=(27,t-7)$ with additive basis $27,t-7$, and membership is the single congruence $a+7b\equiv0\pmod{27}$.

The two basis determinants give indices $8$ and $27$. If either power were principal, generated by $a+bt$, the index would be $a^2+5b^2$, the determinant of the multiplication matrix with columns $(a,b)$ and $(-5b,a)$. For $8$ the possible squares $a^2$ after subtracting $5b^2$ are $8,3$. For $27$ they are $27,22,7$. None is a square, so both powers are nonprincipal.

Prescribe the class of $t$ modulo $\mathfrak p^3$ and the class of $2$ modulo $\mathfrak q^3$. Since $4\in\mathfrak p^3$ and $27\in\mathfrak q^3$, the identity $28-27=1$ gives the coefficients $e_{\mathfrak p}=-27$ and $e_{\mathfrak q}=28$. Their sum with the prescribed weights is $r=56-27t$. In the first coordinate, $r-t=56-28t$ satisfies the two membership tests for $\mathfrak p^3$. In the second, $(r-2)|_{t=7}=-135$ is divisible by $27$.

For the kernel, write $b=2k$ and $a=27\ell-14k$ using the two membership tests. The condition $a-b\in4\mathbb Z$ is then $27\ell-16k\in4\mathbb Z$, equivalent to $\ell\in4\mathbb Z$. Thus the kernel on $R$ is the lattice
$$
 H=\mathbb Z\cdot108+\mathbb Z\cdot(2t-14).
$$
Its determinant in $(1,t)$ is $216=8\cdot27$. The proof below identifies $H$ with $\mathfrak p^3\mathfrak q^3$. The class of $56-27t$ modulo $H$ gives the specified tuple, and its translates by $H$ give all representatives. The calculation uses the two displayed generators of each powered ideal and the two residue coefficients.

**Definitions.** Let $R$ be a commutative ring with identity. Ideals $A,B$ are *comaximal* (coprime) when $A+B=R$, equivalently when $1=u+v$ for $u\in A$, $v\in B$. The product $AB$ consists of finite sums of products of members, and $A^0=R$ is the multiplicative unit of the ideal monoid. Write $[r]_A$ for the class of $r$ in the quotient ring $R/A$, so $[r]_A=[s]_A$ exactly when $r-s\in A$. A family is pairwise comaximal if the sum condition holds for every pair of distinct indices.

**Lemma 1 (coprimality survives powers).** If $A+B=R$, then $A^m+B^n=R$ for every $m,n\ge0$.

*Proof.* If $A+B=R$, then $A+BC=A+C$ for any ideal $C$. The product $BC$ is contained in $C$. In the reverse direction, write $1=u+v$ as above and for $c\in C$ use $c=uc+vc\in A+BC$. Starting with $A+B^0=R$, suppose $A+B^k=R$. Apply the identity with $B^k$ as the coprime factor and $B$ as $C$ to get $A+B^{k+1}=A+B=R$. Now switch the roles of $A$ and $B^n$ and raise $A$ to $m$ by the same argument. This gives the two successive power steps of <code>Ideal.pow_sup_pow_eq_top</code>. In the pinned semiring version the helper for the switched step writes the powers in the opposite multiplication order, with a separate first-power case. Either zero exponent gives $R$ directly. [Mathlib, Ideal/Operations.lean:447–452,454–459,483–502](../sources/SOURCES.md#ch17-coprime-powers-crt) · [Milne, v3.08, Lemma 3.9, p. 49](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=51)

Distinct maximal ideals are comaximal: a sum containing a maximal ideal is either that ideal or $R$, and distinct maximal ideals cannot contain one another. In a Dedekind domain, nonzero prime ideals are maximal. Thus distinct nonzero primes can be given different power exponents.

**Lemma 2 (finite intersection equals product).** Let $(A_i)_{i\in S}$ be a pairwise comaximal family indexed by a finite set. Then
$$
 \bigcap_{i\in S}A_i=\prod_{i\in S}A_i.
$$

*Proof.* First suppose $A,B$ are comaximal. Every product belongs to both factors, and for $z\in A\cap B$ the expression $z=uz+vz$ lies in $AB$, using $z\in B$ for the first term and $z\in A$ for the second. Next, if $A+B_j=R$ for every $j$ in a finite set $T$, then $A+\bigcap_{j\in T}B_j=R$. Start with the empty intersection $R$. On inserting $B_j$, let $C$ be the previous intersection, so $A+C=R$. Lemma 1's elimination identity gives $A+B_jC=A+C=R$. Since $B_jC\subseteq B_j\cap C$, the new intersection is comaximal with $A$. In the induction for the stated equality, insert $A_i$ into the family indexed by $T=S\setminus\{i\}$. By induction the product over $T$ is its intersection. That intersection is comaximal with $A_i$, so the two-ideal equality finishes the step. The product and intersection over no indices are both $R$. Mathlib proves the coprimality with the complement by induction on a finite set and uses it at each insertion. [Mathlib, Ideal/Operations.lean:471–477,685–690,771–795](../sources/SOURCES.md#ch17-coprime-powers-crt) · [Milne, v3.08, Theorem 1.14, p. 20](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=22)

**Theorem (finite CRT on representatives) [Lean, read].** Let $S$ be a finite index set, let $(A_i)_{i\in S}$ be pairwise comaximal, and set $H=\bigcap_{i\in S}A_i$. There is a ring isomorphism
$$
 \Phi:R/H\longrightarrow\prod_{i\in S}R/A_i,\qquad [r]_H\longmapsto([r]_{A_i})_{i\in S}.
$$
In particular this holds for $A_i=\mathfrak p_i^{n_i}$ with distinct nonzero primes of a Dedekind domain, with $H=\prod_i\mathfrak p_i^{n_i}$.

*Proof.* The coordinate maps are ring homomorphisms, so the diagonal residue map from $R$ is a ring homomorphism. Its kernel is $H$ since vanishing in every coordinate means membership in every $A_i$. Therefore $\Phi$ is well defined and injective. These two properties hold for arbitrary families of ideals, including infinite ones.

To find the inverse, for each $i$ choose $u_i\in A_i$ and $e_i\in\bigcap_{j\ne i} A_j$ with $u_i+e_i=1$. The complement is comaximal with $A_i$ by the proof of Lemma 2. Then $[e_i]_{A_i}=1$ and $[e_i]_{A_j}=0$ for $j\ne i$. Given residue classes $(c_i)_{i\in S}$, choose lifts $a_i\in R$ and set
$$
 r=\sum_{i\in S}a_i e_i,\qquad
 \Psi((c_i)_{i\in S})=[r]_H.
$$
Modulo $A_k$ the sum reduces to its term at $k$, whose value is $c_k$. Thus changing any lifts or coefficients leaves the same residues, so the difference between the resulting sums belongs to $H$. This gives a well-defined inverse on classes. We have $\Phi\Psi=\mathrm{id}$ by the coordinate computation. If the input comes from $[r_0]_H$, the output representative differs from $r_0$ by an element of every $A_i$, giving $\Psi\Phi=\mathrm{id}$. Since $\Phi$ preserves the ring operations and is injective, the inverse preserves them as well. This constructs a single simultaneous representative and describes its entire ambiguity as addition of $H$.

In Mathlib, <code>quotientInfToPiQuotient</code> is the lifted diagonal homomorphism. Its surjectivity proof chooses the lifts and coefficients just used, after installing a <code>Fintype</code> instance from <code>Finite</code>. Then <code>quotientInfRingEquivPiQuotient</code> packages injectivity and surjectivity using <code>Equiv.ofBijective</code>. The Lean inverse uses classical choice of a preimage. The sum above computes its quotient class because every preimage is that same class. [Mathlib, Ideal/Quotient/Operations.lean:160–171,200–251](../sources/SOURCES.md#ch17-coprime-powers-crt)

**Where the scalar choice uses this.** In the integral step of [§17.4.18.3](#174183-why-the-different-and-codifferent-quotients-have-the-same-index), write $U=VT$ with $0\ne U\subseteq V$ and $T$ an integral ideal. Let $S$ consist of the prime divisors of $T$. The existing Dedekind supplies make $S$ finite, allow multiplication by $V$ to preserve strict inclusions, and identify the product-divisibility order with reverse containment. For each $\mathfrak p\in S$, the proof chooses
$$
 a_{\mathfrak p}\in V\prod_{\mathfrak q\in S\setminus\{\mathfrak p\}}\mathfrak q
   \ \setminus\ V\prod_{\mathfrak q\in S}\mathfrak q .
$$
Lemma 2 with exponents all equal to $1$, followed by distributing multiplication by $V$ across this nonempty intersection, identifies the excluded product with $\bigcap_{\mathfrak q\in S}V\mathfrak q$. The chosen element is already in $V\mathfrak q$ for every $\mathfrak q\ne\mathfrak p$. Therefore $a_{\mathfrak p}\notin V\mathfrak p$. In the sum $y=\sum_{\mathfrak p\in S}a_{\mathfrak p}$ every other term belongs to $V\mathfrak p$, so $y$ has the specified nonzero class in each $V/V\mathfrak p$. At a hypothetical maximal overideal of $T+(y)V^{-1}$, the Lean proof subtracts the sum of those other terms to force $a_{\mathfrak p}$ into $V\mathfrak p$, giving the contradiction. This is precisely the call to <code>inf_pow_eq_prod_of_prime</code> with exponent $1$ followed by <code>Ideal.mul_iInf</code>. [Mathlib, DedekindDomain/Factorization.lean:609–658](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/DedekindDomain/Factorization.lean#L609-L658)

The CRT coefficients explain how to produce such witnesses from individual choices in $V$. Given $b_{\mathfrak p}\in V\setminus V\mathfrak p$, take the coefficients $e_{\mathfrak p}$ for the ideals $\mathfrak p$ at exponent $1$. Lemma 2 on the complement puts $e_{\mathfrak p}$ in $\prod_{\mathfrak q\ne\mathfrak p}\mathfrak q$, while $e_{\mathfrak p}-1\in\mathfrak p$. Thus $e_{\mathfrak p}b_{\mathfrak p}$ lies in the required complementary product times $V$ and its own residue is the class of $b_{\mathfrak p}$. The source uses the direct strict-inclusion choice above. The general ring equivalence explains the separation. The actual call in <code>exists_sup_span_eq</code> uses the intersection–product identity at exponent one.

For a hand calculation in the second ring take $V=\mathfrak p$ and $U=\mathfrak p^2\mathfrak q=2\mathfrak q$, with $T=\mathfrak p\mathfrak q$. Use $b_{\mathfrak p}=1+t$ and $b_{\mathfrak q}=2$. The first has odd coordinates and so avoids $\mathfrak p^2=2R$. The second is nonzero modulo $\mathfrak q$ and hence avoids $\mathfrak p\mathfrak q$. The exponent-one coefficients $3,-2$ give witnesses $3(1+t),-4$ and their sum $y=3t-1$. The smaller ideal $U$ contains $6,2t-2$. Subtracting $2t-2$ from $y$ gives $1+t$, and $6+(2t-2)-2(1+t)=2$. Since $U\subseteq\mathfrak p$ and $y\in\mathfrak p$, this verifies $U+yR=V$ directly. Dividing by $2$ gives the fractional scalar $x=(3t-1)/2$ for the identity $\tfrac12 U+xR=\tfrac12 V$.

In the original fractional problem, the already established denominator step applies after multiplying by $B^{-1}$, clearing the two denominators and using $U+yR=V$. The one scalar is $x=y/(d_A d_E)$ for the denominators of the two resulting fractional ideals. It gives $E=A+xB$, and <code>divMod</code> uses this existence statement in the branch $A\subseteq E$, $A\ne0$, $B\ne0$. For <code>quotientEquiv</code> the inputs are $(A,B,E)=(J',I,I')$, so the result is the same equality $I'=J'+xI$ used in the preceding section. In <code>NumberField.absNorm_differentIdeal</code> these become $(R,R,D^{-1})$, giving $D^{-1}=R+xR$. The existing linear quotient comparison then supplies the index transfer. Chapter 5 uses its trace-dual basis comparison and the tower formulas at their established scope. [Fractional selection, Factorization.lean:668–713,736–745](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/DedekindDomain/Factorization.lean#L668-L745) · [Absolute different norm, Discriminant/Different.lean:43–77](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/Discriminant/Different.lean#L43-L77) · [Chapter 5 trace-dual basis and tower](05-the-square-root-barrier-core-gm.md#53130-how-codifferents-multiply-in-a-tower)

**Remarks and failure controls.**

- For $A_i=R$, including any zero power, the quotient is the one-element ring. That coordinate imposes no condition and may be omitted. Its coefficient may be chosen as $0$ because $1=0$ in $R/R$. The empty family has $H=R$, the product of residue rings is the one-element ring, and the empty sum gives the representative $0$. In the integral scalar proof an empty prime support gives $T=R$ by the existing Dedekind support theorem, so $y=0$ suffices.
- Finiteness concerns the index set. It makes the complement products and the representative sum finite, even when the residue rings are infinite. For an infinite counterexample, take all ideals $(p)$ in $\mathbb Z$ with $p$ prime. The family is pairwise comaximal. Prescribe $1$ modulo $2$ and $0$ at every odd prime. Any lift would be divisible by infinitely many primes, hence would be $0$, which fails the condition at $2$.
- Keeping the family finite but deleting coprimality, take $(4)$ and $(6)$ in $\mathbb Z$. Their sum is $(2)$, and their product $(24)$ is strictly contained in their intersection $(12)$, as witnessed by $12$. The two residues of any integer have the same parity. In particular the tuple $(0\bmod4,1\bmod6)$ is absent from the image, even for the injective map out of $\mathbb Z/(12)$. The map out of $\mathbb Z/(24)$ has the same image and has the additional kernel $(12)/(24)$.
- The Dedekind applications still use the named inputs for nonzero ideal factorization, its finite prime support, reversed divisibility and cancellation. The general CRT proof needs only a finite family of pairwise comaximal ideals. [Lean, read] refers to the listed pinned declarations. [Expository] refers to the representative calculations and the comparison of the two witness constructions. Independent review and Lean kernel replay are [Open]. [Declaration register](../sources/SOURCES.md#ch17-coprime-powers-crt) · [Milne, v3.08, Corollary 3.15, p. 51](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=53)

#### 17.4.18.5 Why finitely many prime powers recover an ideal

**Motivation.** In the scalar selection of §17.4.18.3, the inclusion $0\ne U\subseteq V$ is written $U=VT$. The proof needs a finite set of primes to inspect, and it needs that inspection to cover every prime divisor of $T$. More generally, how can we recover a single ideal from its exponents at every prime? In a Dedekind domain the objects to factor are ideals under multiplication. Even a nonprincipal prime ideal is one object in that monoid. [The scalar selection](#174183-why-the-different-and-codifferent-quotients-have-the-same-index) · [Pinned source register](../sources/SOURCES.md#ch17-ideal-factor-multiplicity)

**Example 1 (split, inert and ramified at once).** Let $R=\mathbb Z[i]$, the full ring of integers of $\mathbb Q(i)$, and take $I=(180+90i)$. Write
$$
A=(1+i),\qquad B=(3),\qquad C=(2+i),\qquad E=(2-i).
$$
The quotient by $A$ is $\mathbb F_2$ via $i\mapsto 1$. Indeed the columns of multiplication by $1+i$ in the basis $(1,i)$ are $(1,1)$ and $(-1,1)$, giving index two. The quotient by $B$ is $\mathbb F_3[X]/(X^2+1)$, a field of size nine since $-1$ is no square modulo three. The quotients by $C,E$ are $\mathbb F_5$ via $i\mapsto-2,2$, respectively. Each kernel contains the indicated principal ideal, whose two multiplication columns give determinant five. These maps distinguish $C$ and $E$, since the image of $2+i$ under the second map is $4$. Thus $3$ is inert, $5$ splits and $2$ ramifies. The identities $(1+i)^2=2i$ and $(2+i)(2-i)=5$ give
$$
(2)=A^2,\qquad (5)=CE,\qquad I=(2)(3)^2(5)C=A^2B^2C^2E .
$$
Localizing at any one of $A,B,C,E$ makes the other three ideals the unit ideal. The displayed powers therefore give exponents $2,2,2,1$, with exponent zero at every other nonzero prime. The product recovers the original generator up to a unit, since $(1+i)^2 3^2(2+i)^2(2-i)=i(180+90i)$. The ideal index is $180^2+90^2=40500=2^2\cdot9^2\cdot5^3$, by the multiplication matrix. [Quadratic integral bases, Milne v3.08, Example 2.41, printed p. 39](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=41)

**Example 2 (nonprincipal prime ideals).** Let $s=\sqrt{-5}$ and $R=\mathbb Z[s]$, again the full ring of integers. Put $P=(2,1+s)$, $Q=(3,1+s)$ and $\bar Q=(3,1-s)$. Evaluation at $s=1$ in $\mathbb F_2$ and $s=-1,1$ in $\mathbb F_3$ gives exactly these kernels. For example $a+bs=b(s+1)+(a-b)$ shows the kernel at $-1$ modulo three is $Q$. The three quotients have sizes $2,3,3$. A principal ideal $(a+bs)$ has index $a^2+5b^2$, by its multiplication matrix. Neither two nor three has this form, so all three primes are nonprincipal.

The generators of $P^2$ are $4,2+2s,-4+2s$, and $(2+2s)-(-4+2s)-4=2$. Since every generator is a multiple of $2$, this gives $P^2=(2)$. The generators of $Q\bar Q$ are $9,3(1+s),3(1-s),6$, all multiples of $3$, and $9-6=3$ gives $Q\bar Q=(3)$. The generators of $PQ$ are $6,2(1+s),3(1+s),(1+s)^2$, all multiples of $1+s$. Subtracting the second from the third gives $PQ=(1+s)$. Conjugation fixes $P$ and gives $P\bar Q=(1-s)$. Hence
$$
(6)=P^2Q\bar Q,\qquad (2)(3)=(1+s)(1-s)
$$
where the second identity denotes a product of principal ideals. The exponents at $P,Q,\bar Q$ are $2,1,1$ and the support has no further primes. The lattice basis $(6,6s)$ gives index $36$. One can also clear a denominator in the same example: $(6)/(2(1+s))=\bar Q P^{-1}$ has exponent $-1$ at $P$, exponent $1$ at $\bar Q$, and zero at $Q$ and elsewhere. Multiplying its product by $(2(1+s))=P^3Q$ recovers $(6)$.

As elements, $6=2\cdot3=(1+s)(1-s)$ exhibits two genuinely different irreducible factorizations. The norm is multiplicative, has value one precisely on $\pm1$, and has no value two or three. The norms of the four factors are $4,9,6,6$. Any proper nonunit split would need a factor of norm two or three. The first pair has norms distinct from those of the second pair, so neither can match up to a unit. The ideal products agree because the two element factorizations group the same prime ideals in different ways. [Milne v3.08, Example 2.41, printed p. 39, and Proposition 3.18, printed p. 52](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=54)

**Definitions.** For a Dedekind domain $R$, write $M=\operatorname{Ideal}(R)$ with its usual ideal multiplication, zero $(0)$ and unit $R$. Let $\mathcal P$ be the set of nonzero prime ideals, corresponding to Lean's $\mathrm{HeightOneSpectrum}(R)$. They are maximal. Write $P\mid I$ if $I=PJ$ for an integral ideal $J$. For $I\ne(0)$, let $F(I)$ be the multiset of normalized factors of $I$ in $M$, and let $n_P(I)$ count the copies of $P$ in $F(I)$. An associate of a monoid element differs by multiplication by a unit. In $M$ the only unit is $R$, since $AB\subseteq A$ and $AB=R$ force $A=R$.

**Lemma 1 (existence and uniqueness in the ideal monoid). [Lean, read]** The normalized factors of a nonzero ideal are nonzero prime ideals. Their product is literally $I$, and any finite product of nonzero prime ideals equal to $I$ has the same multiset.

*Proof.* Use the Dedekind supply that each nonzero ideal is invertible as a fractional ideal. This gives cancellation for nonzero integral ideals. It also yields $A\mid B$ if and only if $B\subseteq A$. The forward implication uses $AJ\subseteq A$. For the reverse implication with $A\ne(0)$, $A^{-1}B\subseteq A^{-1}A=R$ is integral and $A(A^{-1}B)=B$. If $A=(0)$, the containment forces $B=(0)$, which is divisible by $(0)$.

Strict divisibility by a nonzero ideal with nonunit cofactor is strict reverse inclusion. Consequently the ascending chain condition on ideals gives well-founded induction in this direction. A nonzero proper ideal admits an irreducible divisor: choose a maximal proper ideal among its divisors, or equivalently a minimal nonunit divisor for strict divisibility. Any decomposition of this divisor into two nonunits would give a strictly larger proper divisor. In this monoid irreducibility is equivalent to being a nonzero prime ideal. In fact an irreducible ideal is maximal, since any strictly larger proper ideal gives a decomposition into nonunits by reverse divisibility and cancellation. Conversely a nonzero prime ideal is a monoid prime: if $AB\subseteq P$ and both $A,B$ contain an element outside $P$, their product contradicts primality. A monoid prime in a cancellative monoid with zero is irreducible, by cancelling it from the factor that it divides. The monoid-prime condition also implies ring-ideal primality by applying it to the two principal ideals $(a),(b)$. [§17.4.18.6](#noetherian-acc) proves the ascending chain and well-foundedness equivalence in this direction.

For a nonzero nonunit $I$, extract an irreducible divisor, writing $I=PJ$. The nonzero cofactor $J$ strictly contains $I$, so the induction supplies a finite list for $J$. Adjoin $P$. The unit case starts with the empty list. This is the ideal specialization of the well-founded factor construction. The generic <code>normalizedFactors</code> maps the chosen factors by normalization, which keeps their associate classes. Thus <code>UniqueFactorizationMonoid.prod_normalizedFactors</code> shows that the normalized product is associated to the original input. Here normalization fixes each ideal, and two associated ideals are equal. This is the exact equality supplied by <code>Ideal.prod_normalizedFactors_eq_self</code>.

For uniqueness, compare two prime products with associated values. If one list is empty the other product is a unit, so a factor of that product would also be a unit. Otherwise the first prime of the first list divides the second product. Repeated use of primality puts it into one factor on the second list, which is therefore associated to it by irreducibility. Remove one copy from each list. Cancellation of the nonzero prime leaves associated tail products, to which induction applies. In the ideal monoid every matched associate is the very same ideal. In the generic proof, <code>factors_unique</code> returns this matching as a relation between multisets after converting irreducibles to primes. $\square$ [Milne v3.08, Theorem 3.7 and Lemma 3.8, printed p. 49](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=51) · [Pinned source register](../sources/SOURCES.md#ch17-ideal-factor-multiplicity)

**Lemma 2 (finite divisors and additive counts). [Lean, read]** For $I\ne(0)$ the set of integral divisors of $I$ is finite. For $I,J\ne(0)$ and every $P\in\mathcal P$,
$$
n_P(IJ)=n_P(I)+n_P(J),\qquad
n_P(I)>0\ \Longleftrightarrow\ P\mid I\ \Longleftrightarrow\ I\subseteq P .
$$

*Proof.* Concatenate the two prime multisets for $I$ and $J$. The product is $IJ\ne(0)$ and Lemma 1 identifies the concatenation with $F(IJ)$. Counting copies of $P$ gives the sum. If $H\mid I$, the equality $I=HJ$ forces both factors to be nonzero, so $F(H)$ is a submultiset of $F(I)$. Conversely multiplying a submultiset and its multiset complement gives $I$. This identifies all the divisors with the finitely many products of submultisets. More explicitly, each $P$ used in the product can occur $0$ through $n_P(I)$ times, giving exactly $\prod_{P:n_P(I)>0}(n_P(I)+1)$ divisors by uniqueness. In the generic <code>fintypeSubtypeDvd</code> proof, one takes a finite image of these submultisets times the finite unit group. Multiplying a subproduct by a unit preserves divisibility. Conversely any divisor has a normalized factor multiset contained in the original one, and its normalized product differs from it by a unit. For ideals the unit is forced. The map from prime divisors in $\mathcal P$ to all divisors forgets only the proof that the ideal is prime and nonzero, hence is injective. This is <code>Ideal.finite_factors</code>.

Mathlib also counts on associate classes. For a nonzero input, <code>Associates.factors</code> gives a finite multiset of irreducible associate classes. Equality of the product makes this multiset unique. The identity <code>Associates.factors_mul</code> follows because multiplying the product values corresponds to adding the multisets. Applying the ordinary count of one class gives <code>Associates.count_mul</code> on nonzero inputs. For a prime $P$ and $k\ge0$, $P^k\mid I$ is equivalent to containment of the multiset of $k$ copies of $P$ in $F(I)$, hence to $k\le n_P(I)$. On associate classes the proof uses the order-by-divisibility, the factors of a prime power, and the order test for submultisets. At $k=1$ this is <code>Associates.count_ne_zero_iff_dvd</code>. Therefore $n_P(I)>0$ holds precisely on the finite set of prime divisors just constructed. $\square$ [Pinned source register](../sources/SOURCES.md#ch17-ideal-factor-multiplicity)

**Theorem (simultaneous reconstruction from local exponents). [Lean, read]** If $I\ne(0)$ then for each $P\in\mathcal P$ the integer $n_P(I)$ is the largest $k\ge0$ for which $P^k\mid I$. It is also the unique $k\ge0$ with $IR_P=P^kR_P$. The finitely supported function $P\mapsto n_P(I)$ recovers $I$ by the finite product
$$
I=\prod_{P:n_P(I)>0}P^{n_P(I)} .
$$
Conversely every finitely supported function $\mathcal P\to\mathbb N$ is obtained from exactly one nonzero integral ideal. The correspondence sends ideal multiplication to pointwise addition.

*Proof.* The divisibility assertion follows from the prime-power test. Grouping the finite multiset $F(I)$ by its distinct primes gives the product. For an arbitrary finitely supported function, the product of those powers is nonzero. Each $P^k$ has exactly $k$ copies of $P$ and zero copies of every other prime. Additivity therefore recovers the specified value at every prime. It also shows that two nonzero ideals with equal counts have the same factor multiset and hence the same product.

Here is how <code>Ideal.finprod_heightOneSpectrum_factorization</code> establishes the product identity. It forms the product $I'$ of the powers given by the associate counts, with finite multiplicative support. Fix a prime $P$ and write $I'=P^{n_P(I)}B$ where $B$ is the product of all other powers. The displayed factor divides $I'$. If $P^{n_P(I)+1}\mid I'$, cancellation gives $P\mid B$. A prime dividing that product would divide one of its factors and hence one of the other primes, which would have to equal $P$. That is impossible, including when $B=R$. Thus the two consecutive divisibility tests give $n_P(I')=n_P(I)$, which is <code>Ideal.finprod_count</code>. Every irreducible associate is represented by a nonzero prime ideal, so equality of all these counts gives equality of the associate classes by <code>Associates.eq_of_eq_counts</code>. The trivial unit group upgrades this to equality of ideals.

For the localization assertion, any prime $Q\ne P$ contains an element outside $P$, since both are maximal. This element becomes a unit in $R_P$, so $QR_P=R_P$. Localizing the finite product leaves $IR_P=P^{n_P(I)}R_P$. To see uniqueness directly, suppose $IR_P\subseteq P^kR_P$. For each nonzero $x\in I$ there is $u\notin P$ with $ux\in P^k$. Since $n_P((u))=0$, the exponent of $(ux)$ is the exponent of $(x)$. It follows from the divisibility test and reverse inclusion that $x\in P^k$. Thus $I\subseteq P^k$ and $k\le n_P(I)$. Applying the same argument to $P^k$ when the two local ideals are equal gives $n_P(I)\le k$. $\square$ [Pinned source register](../sources/SOURCES.md#ch17-ideal-factor-multiplicity)

**Boundary cases.** The unit ideal corresponds to the empty multiset, the empty support and the empty product $R$. This also covers the case of a field, where $\mathcal P$ is empty and $R$ is the only nonzero ideal. For the zero ideal, every $P^k$ divides $(0)$, so at any existing nonzero prime there is no largest finite exponent. For instance in $\mathbb Z$ every rational prime divides $(0)$, so prime-divisor finiteness itself can fail. A finite product of nonzero prime powers is always nonzero. Lean uses an empty ordinary <code>normalizedFactors 0</code>, and uses the added top value for <code>Associates.factors 0</code>. The natural-valued count on that added top is zero by convention. It agrees numerically with the unit's counts, so those counts recover an ideal only on the nonzero domain. In particular replacing $I$ by zero in the additive count formula can fail, for example with $J=P$ at the prime $P$. A valuation convention using infinite exponent at zero expresses the unbounded power-divisibility test instead. [Pinned source register](../sources/SOURCES.md#ch17-ideal-factor-multiplicity)

**Deleting Noetherianity.** Over any field $k$, embed the rings $k[[t^{1/n!}]]$ in one another by $t^{1/n!}=(t^{1/(n+1)!})^{n+1}$. Their union $V$ is the valuation ring of the union of the corresponding Laurent series fields for the least-exponent valuation. The value group is $\mathbb Q$. Its units have value zero, and its maximal ideal $\mathfrak m$ consists of zero and the positive-value elements. It is integrally closed: if an element of the fraction field with negative value satisfied a monic equation with coefficients in $V$, the leading term would have strictly smaller value than every other term and could not cancel. It has dimension one: if a proper prime contains a nonzero $a$, then $v(a)>0$. For any nonzero $b\in\mathfrak m$, choose $N$ so that $Nv(b)\ge v(a)$. Then $b^N/a\in V$, so primality forces $b$ into that prime. Hence the prime is $\mathfrak m$. The principal ideals $(t^{1/n!})$ strictly increase, so $V$ is not Noetherian.

For every nonzero $a\in\mathfrak m$ of value $q$, write $a=t^{q/2}(a/t^{q/2})$, with both factors of positive value. Thus $\mathfrak m^2=\mathfrak m$. The ideal $(t)$ is strictly smaller than $\mathfrak m$, since $t^{1/2}\notin(t)$. All positive powers of the only nonzero prime are $\mathfrak m$, so $(t)$ cannot be any finite product of nonzero primes. Multiplication by $\mathfrak m$ fails to distinguish $V$ from $\mathfrak m$, and $\mathfrak m=\mathfrak m^2$ gives two different prime lists for the same ideal. Containment in every positive power of $\mathfrak m$ gives no largest containment exponent for $(t)$. Literal product divisibility also fails to encode the containment: $\mathfrak m J=(t)$ would imply $(t)=\mathfrak m(t)$ by idempotence, although every nonzero element of $\mathfrak m(t)$ has value strictly greater than one. This example retains integral closedness and dimension one, and illustrates the lost reverse-divisibility and factorization mechanisms.

**Return to the same fractional ideal.** If $L=a^{-1}J$ is a nonzero fractional ideal with $a\in R\setminus\{0\}$ and $J$ integral, let $m_P(L)=n_P(J)-n_P((a))$. The two supports on the right are finite. If $L=b^{-1}H$ as well, then $(b)J=(a)H$, and Lemma 2 gives the equality of the two differences at every prime. Applying the theorem to $J$ and $(a)$ and dividing the products gives $L=\prod_P P^{m_P(L)}$ in the group of nonzero fractional ideals. In source order, <code>FractionalIdeal.count_well_defined</code> uses <code>Associates.count_mul</code> on the two cross products, and <code>FractionalIdeal.finprod_heightOneSpectrum_factorization</code> uses the integral product formula on both the numerator and the denominator. Both operations refer to the same fractional ideal $L$.

The scalar proof <code>IsDedekindDomain.exists_sup_span_eq</code> takes its actual finite set from <code>Ideal.finite_factors</code> applied to $T$ in $U=VT$. The finite set is precisely $\{P:n_P(T)>0\}$, or equivalently $\{P:n_P(U)>n_P(V)\}$. In particular the prime chosen from a putative proper companion sum belongs to the same set because it contains $T$. From this point the inherited selection and quotient arguments give <code>exists_add_spanSingleton_mul_eq</code>, <code>divMod</code>, <code>divMod_spec</code> and <code>quotientEquiv</code>. In <code>NumberField.absNorm_differentIdeal</code> these act on the same pair $D,D^{-1}$ via the quotient map $R/D\simeq_R D^{-1}/R$, whose cardinal equality is used by the Chapter 5 discriminant argument. The exponent here belongs to an arbitrary ideal of a single ring. Chapter 18's relative prime-layer sum uses exponents of an extended base prime and also needs residue degrees and module lengths. [Inherited scalar and quotient](#174183-why-the-different-and-codifferent-quotients-have-the-same-index) · [Inherited finite coprimality](#174184-how-one-element-controls-finitely-many-prime-places) · [Pinned consumer chain](../sources/SOURCES.md#ch17-ideal-factor-multiplicity)

**Reading scope.** [Lean, read] applies to the listed production bodies. The proofs, localization interpretation and worked examples are this book's exposition. The source register names the inherited and deeper inputs. [Open] Independent review and Lean kernel replay remain to be done. [Source register](../sources/SOURCES.md#ch17-ideal-factor-multiplicity)

#### 17.4.18.6 Why finite generation gives the ascending chain condition
<a id="noetherian-acc"></a>

**Motivation.** When a nonzero ideal is written as a prime times a cofactor, the next ideal in the factorization argument is larger by inclusion. In the compatible-basis proof over a PID, one needs an image ideal that no other candidate strictly contains. Both arguments start from finite generation of submodules. The first uses well-founded recursion and the second uses a maximal member of a set of ideals. [Ideal factors in §17.4.18.5](#174185-why-finitely-many-prime-powers-recover-an-ideal) · [Compatible bases in §19.6.8](19-published-layer-case-studies-ii.md#1968-why-a-submodule-and-its-ambient-module-have-compatible-bases)

**Example 1 (an ideal chain in the integers).** For a positive integer $d$, $(d)$ consists of its integer multiples. Thus $(d)\subseteq(e)$ exactly when $e$ divides $d$. Consider
$$
(360)\subsetneq(120)\subsetneq(30)\subsetneq(6)\subsetneq(2)=(2)=\cdots .
$$
The successive quotients of the positive generators are $3,4,5,3$. These give the inclusions, and $120,30,6,2$, respectively, witness strictness. The union is $(2)$. Its generator $2$ first occurs at index $4$ with indexing from $0$. Containment of this one element at that stage gives containment of all of $(2)$.

In any increasing chain of ideals of $\mathbb Z$, either every term is zero or after the first nonzero term the positive generators can change only by passing to proper positive divisors. The finite set of positive divisors of that first generator allows only finitely many strict changes. To see finite generation directly, take the least positive member $d$ of a nonzero ideal and divide any member by $d$ with remainder in $[0,d)$. The remainder belongs to the ideal and must be zero. The zero ideal has the empty generating set. Maximality in a family is relative to the family. For example, $(6)$ and $(10)$ are both maximal in $\{(30),(6),(10)\}$, and neither contains the other.

**Example 2 (two variable directions in a finitely generated module).** Let $R=k[x,y]$ for a field $k$ and let $E=R^2$. For $i,j\in\mathbb N$ put $A_0=(x^2)$, $A_i=(x)$ for $i\ge1$, and $B_0=(y)$, $B_j=R$ for $j\ge1$. Include one additional generator in the first coordinate when $j\ge1$, and put
$$
U_{i,0}=A_i\oplus B_0,\qquad
U_{i,j}=(A_i+(y))\oplus B_j\quad (j\ge1).
$$
Here the summands are in the two indicated coordinates of $E$. The family is directed by coordinatewise maximum of the two indices. Its four possible members are $(x^2)\oplus(y)$, $(x)\oplus(y)$, $(x^2,y)\oplus R$, and $(x,y)\oplus R$. Its union $U$ is generated by $(x,0),(y,0),(0,1)$: a member $(xf+yg,h)$ is precisely $f(x,0)+g(y,0)+h(0,1)$. The first generator belongs to $U_{1,0}$. It does not belong to $U_{0,1}$, since setting $y=0$ would make $x$ a multiple of $x^2$. The other two generators belong to $U_{0,1}$. The vector $(y,0)$ fails the first-coordinate test in $U_{1,0}$ by setting $x=0$, and $(0,1)$ fails the second-coordinate test by setting $y=0$. The single stage $U_{1,1}$ contains all three generators. Following the indices $(0,0),(1,0),(1,1),(2,2),(3,3),\ldots$ gives a strictly increasing pair of steps followed by stability from index $2$. All four submodules have fraction-field rank two because each contains a nonzero vector along both coordinate axes. A field has only the zero and unit ideals, so it is Noetherian. The general Noetherianity of $E$ follows from the Hilbert basis theorem applied twice and the finite-module statement below. The calculation gives the stage for this particular family explicitly. [Polynomial and module sources](../sources/SOURCES.md#ch17-noetherian-acc)

**Definitions.** Let $R$ be a semiring and $M$ an $R$-semimodule, as in the pinned Lean assumptions. Readers may take $R$ to be a ring and $M$ a left module. Submodules are ordered by inclusion, and their join is the smallest submodule containing their union. A submodule $L$ is finitely generated if $L=\operatorname{span}_R F$ for some finite subset $F$ of $M$. The module is Noetherian if every submodule is finitely generated. On the regular left module $R$ this is left Noetherianity, which in a commutative ring says that every ideal is finitely generated.

A nonempty family $\mathcal D$ is directed if any two of its members lie in a common member of $\mathcal D$. A submodule $L$ is compact in the submodule lattice if whenever $L$ lies below the join of such a family, one member already contains $L$. For a relation $r$ on a set, accessibility of $a$ means it is obtained by the inductive rule that $a$ is accessible when every $b$ with $r(b,a)$ is accessible. The relation is well-founded if every element is accessible. We use $r(B,A)$ to mean $A\subsetneq B$. Thus a predecessor for the relation is a strict enlargement by inclusion. [Fixed definitions](../sources/SOURCES.md#ch17-noetherian-acc)

**Lemma 17.4.18.6a (one stage contains all the generators).** Let $L=\operatorname{span}_R F$ with $F$ finite. If $L\subseteq\bigvee\mathcal D$ for a nonempty directed family $\mathcal D$ of submodules, then there exists $D\in\mathcal D$ with $L\subseteq D$. If $L=\bigvee\mathcal D$, then $D=L$.

*Proof.* The union of $\mathcal D$ contains zero by nonemptiness. A scalar multiple can be formed in the same member as its vector. For a sum of two vectors choose a common member containing both and form their sum there. Thus the union is a submodule and is the join. For every $f\in F$, choose one $D_f\in\mathcal D$ with $f\in D_f$. Induct on the finite list of generators. With none, start at any member of $\mathcal D$. When adding a generator, take a common upper member for the stage already obtained and $D_f$. The final stage contains $F$, so it contains its span. In the equality case every stage is already contained in $L$.

For a monotone sequence $D_n$, this upper stage is the maximum of the finitely many chosen indices, with $0$ for the empty generating set. If its join is $L$, then $D_n=L$ at that index and at every later index, by the two inclusions. This is the finite-index step in <code>Submodule.FG.stabilizes_of_iSup_eq</code>. The directed-family proof combines the singleton-span argument with the finite-join argument in <code>Submodule.fg_iff_compact</code>. [Fixed finite-generation proofs](../sources/SOURCES.md#ch17-noetherian-acc)

Conversely, if $L$ is compact, consider the family of spans of all finite subsets of $L$. The empty subset supplies the zero submodule, unions of finite subsets supply common upper stages, and each $x\in L$ belongs to the span of $\{x\}$. The join is therefore $L$. Compactness gives one such span equal to $L$, proving finite generation. In the pinned proof the same family is expressed through finite joins of the cyclic submodules $Rx$ for $x\in L$. To pass from directed joins to arbitrary joins, take the family of all finite joins of members of the given set, including the empty join. This family is nonempty and directed, and its join is the original join since every original member occurs as a singleton join. Conversely, if a finite join of members of a nonempty directed family covers $L$, induction on the finite set bounds the join by a single member. This explains the finite-join form of compactness used in the pinned proof. [Fixed compactness proofs](../sources/SOURCES.md#ch17-noetherian-acc)

**Theorem 17.4.18.6 (Noetherianity, ACC and maximal selection). [Lean, read]** For every $R,M$ as above the following are equivalent.

1. Every $R$-submodule of $M$ is finitely generated.
2. For every sequence $A_0\subseteq A_1\subseteq\cdots$ of submodules there exists $n\in\mathbb N$ such that $A_m=A_n$ for all $m\ge n$.
3. Every nonempty set $\mathcal S$ of submodules has a member $A$ such that no $B\in\mathcal S$ strictly contains $A$.
4. The relation $r(B,A)$ defined by $A\subsetneq B$ is well-founded on the submodule lattice.

*Proof.* **1 implies 2.** The chain union is a submodule and is finitely generated by 1. Lemma 17.4.18.6a places that entire union in one stage, with stable tail as just proved.

**2 implies 3.** If $\mathcal S$ lacked a maximal member, then for every $A\in\mathcal S$ there would be a $B\in\mathcal S$ with $A\subsetneq B$. In classical mathematics, choose a successor $s(A)$ for each $A$ in this set. Start with any $A_0\in\mathcal S$ and define $A_{n+1}=s(A_n)$ by recursion on $\mathbb N$. All consecutive inclusions are strict, contradicting 2. This is the choice step that handles arbitrary families, including uncountable ones.

**3 implies 4.** If any submodule were inaccessible for $r$, choose a maximal element $A$ of the nonempty set of inaccessible ones. Every strict enlargement of $A$ is accessible, so the rule for accessibility makes $A$ accessible, a contradiction. For the converse, assume 4 and take a nonempty $\mathcal S$. Induct on accessibility to show that whenever $A\in\mathcal S$, the set has a maximal member. If no $r$-predecessor of $A$ lies in $\mathcal S$, take $A$. Otherwise such a predecessor belongs to $\mathcal S$ and the induction hypothesis at it supplies the required member. These two arguments give the minimal-element principle for a well-founded relation. With $r(B,A)$ as above, its minimal elements are maximal by inclusion.

**3 implies 1.** Apply 3 to the family of finitely generated submodules contained in an arbitrary submodule $L$. It contains zero. If a maximal member $C$ were proper in $L$, take $x\in L\setminus C$. The sum $C+Rx$ remains finitely generated by adjoining $x$ to generators for $C$, still lies in $L$, and strictly contains $C$. Therefore $C=L$. The same proof needs well-foundedness only on the subtype of finitely generated submodules, since it uses maximal selection there. Conversely, well-foundedness on the whole lattice restricts to that subtype. [Fixed equivalences and order proofs](../sources/SOURCES.md#ch17-noetherian-acc)

**The route in the pinned source.** The class <code>IsNoetherian R M</code> literally stores condition 1. The body of <code>isNoetherian_iff'</code> replaces finite generation by compactness of each submodule and invokes the complete-lattice equivalence. Here is its lattice argument. If every element is compact, apply compactness to the join of an arbitrary set to express that join as a finite join from the set, using the finite-join form above. If the set is nonempty and closed under binary joins, a nonempty finite join belongs to the set. When the finite join is empty, the original join is bottom, and each member equals bottom, so the join still belongs to the set. The range of a monotone sequence is nonempty and closed under binary joins because the join of two terms is the term at the larger index. Its join occurs in the range and bounds the whole sequence, giving stability. The order lemma turns stability into well-foundedness: a failure of accessibility gives a nonaccessible predecessor at each step and hence, by choice and natural-number recursion, a strictly increasing sequence. In source this sequence is represented by a relation embedding of the natural numbers into the reversed strict order. Conversely, with well-foundedness, choose a maximal finite join from an arbitrary set of lattice elements. The family of finite joins contains bottom. Joining the selected member with any element of the original set stays in that family, so maximality makes the join equal to the selected member. The selected finite join is therefore the join of the original set. This finite-join property implies compactness of every lattice element by the directed argument above. The aliases <code>IsNoetherian.wf</code> and <code>IsNoetherian.wellFoundedGT</code> expose the result, and the latter supplies the submodule instance. <code>IsNoetherian.induction</code> takes the induction hypothesis at every strictly larger submodule. [Pinned lattice and induction declarations](../sources/SOURCES.md#ch17-noetherian-acc)

**Finite modules over a Noetherian ring.** Let $R$ now be a ring and $M$ a finitely generated left $R$-module. If $R$ is left Noetherian then $M$ is Noetherian. For modules $P,Q$ that are Noetherian, take a submodule $U\le P\oplus Q$. The second projection of $U$ has finite generators in $Q$. Its kernel inside $U$ identifies through the first coordinate with a submodule of $P$ and has finite generators. Lift each image generator to $U$. For any $u\in U$, subtract a combination of the lifts with the same second projection. The difference is in the kernel, so the lifts and kernel generators together span $U$. Thus finite products of copies of $R$ are Noetherian by induction, starting with the zero module. A surjective map carries Noetherianity to its target: take the inverse image of any submodule and map its finite generating set forward. A finite generating family of $M$ gives a surjection $R^d\to M$ for some finite $d$, proving the assertion. This is the finite-module instance used in the polynomial example. In particular $R^2$ there is covered by the product case. [Fixed module instances](../sources/SOURCES.md#ch17-noetherian-acc)

**Hypotheses and failure examples.** In $R=k[x_1,x_2,\ldots]$ put $I_n=(x_1,\ldots,x_n)$, with $I_0=(0)$. The substitution sending $x_{n+1}$ to $t$ and all other variables to zero kills $I_n$ and sends $x_{n+1}$ to the nonzero polynomial $t\in k[t]$. Thus $I_n\subsetneq I_{n+1}$ for every $n$. The union cannot be finitely generated, since any finite generating set would fit in one $I_n$ by Lemma 17.4.18.6a. This ring is an integral domain: any two nonzero polynomials lie in a common polynomial ring in finitely many variables over $k$. The regular module is free on $1$ and has fraction-field rank one, and every nonzero $I_n$ also has rank one. Consequently bounded rank, even rank one with a cyclic ambient module, cannot replace Noetherianity.

Directedness is needed for the one-stage lemma. The union of all one-dimensional subspaces of $k^2$ is $k^2$, since each nonzero vector spans one of those subspaces and zero belongs to all of them. The two coordinate lines have no common upper member in that family. The two standard basis vectors generate $k^2$, yet no line contains both.

Even a bound on Krull dimension is insufficient. Let $V=\bigoplus_{i\ge1} k e_i$ and make $A=k\oplus V$ a ring with $(a,v)(b,w)=(ab,aw+bv)$. Its ideal $0\oplus V$ has square zero, so every prime contains it, and the quotient is $k$. It is therefore the only prime of $A$ and the Krull dimension is zero. The sets $0\oplus\operatorname{span}_k(e_1,\ldots,e_n)$ are ideals because multiplication by $(a,v)$ acts on them by $a$. They form a strictly increasing chain, with the next basis vector witnessing every strict step. A uniform bound on lengths of all strict *submodule* chains would imply ACC, but the dimensions in these two counterexamples bound other data. In the other direction, ACC need give no uniform bound on finite chain lengths: in $\mathbb Z$, the chains from $(2^m)$ through $(2^{m-1}),\ldots,(1)$ have arbitrarily large length. [Expository controls and classical references](../sources/SOURCES.md#ch17-noetherian-acc)

**Return to the two original consumers.**

| | Chapter 17 ideal factorization | Chapter 19 PID pivot |
| --- | --- | --- |
| Objects ordered by inclusion | The ideals of $R$, including the nonzero cofactor $T$ of the original inclusion $0\ne U\subseteq V$, where $U=VT$. | The actual range $\{\phi(N):\phi\in\operatorname{Hom}_R(M,R)\}$ for $N\le M$ inside the original free ambient module. |
| Choice made using Noetherianity | A maximal member among the proper ideal divisors of the current nonzero proper ideal. Equivalently this is minimal for strict divisibility, and the inherited factorization proof uses it as an irreducible divisor. | A maximal image ideal and a functional $\phi$ realizing it. The zero functional makes the family nonempty. This maximal image is minimal for the reverse strict order. |
| Progress after the choice | From the current $B=P C$ with $P$ irreducible, the next argument is $C$. The relation $\operatorname{DvdNotUnit}(C,B)$ means $B\subsetneq C$, so the induction hypothesis applies there. | After the pivot, the compatible-basis proof recurses on the two kernels transported to the same ambient module. Each inherited splitting removes one nonzero line, so extending scalars to the fraction field lowers the corresponding rank by one. The inner-kernel recursion proves freeness and the outer-kernel recursion proves compatible bases. |

In Chapter 17, the inherited lemma <code>Ideal.dvdNotUnit_iff_lt</code> identifies strict divisibility of $B$ by $C$ with $B\subsetneq C$. In the divisibility witness, $C$ is nonzero and the multiplying ideal $P$ is a nonunit. With $B=P C\ne0$ these fields hold because $C\ne0$ and $P$ is irreducible. Thus repeated extraction cannot continue indefinitely, and well-founded induction supplies the finite factorization of the same $T$. The established <code>Ideal.finite_factors</code> takes this $T$ after the rewrite at <code>Factorization.lean:612</code>. At line 618 it supplies the set of primes in the scalar choice for $U\subseteq V$. The fractional quotient construction consumes that choice after clearing denominators. In the existing different-norm call it acts on the pair of quotients $R/D$ and $D^{-1}/R$. [Chapter 17 factorization and quotient calls](../sources/SOURCES.md#ch17-noetherian-acc)

In Chapter 19, <code>Submodule.basis_of_pid_aux</code> applies <code>set_has_maximal_iff_noetherian</code> on the regular module $R$. The PID instance supplies finite generation by one generator for each ideal. The proof takes its maximal member from the range of <code>LinearMap.submoduleImage N</code>, then unpacks that member into the original functional $\phi:M\to R$. The pivot generator $a$ lies in $\phi(N)$ and its lift $y$ lies in $N$, with $\phi(y)=a$. The inherited proof then uses maximality to divide the same lift in $M$, splits along the two lines and invokes its separate rank induction. In the square Cartan application, $M$ is the ambient coordinate module and $N$ is the image of the very matrix $G$ used by <code>cartan_smith</code>. The map to its image is the map defined by $G$ with restricted codomain, which is also used for the right coordinate factor. [Chapter 19 pivot and Cartan calls](../sources/SOURCES.md#ch17-noetherian-acc)

**Reading scope.** [Lean, read] covers the fixed Noetherian and order bodies listed in the source register. [Expository] marks the hand calculations, the direct choice argument and the failure examples as book contributions. The Stacks Project records the classical equivalence for ideals and the finite-module statement. Milne proves the finite generation, chain and maximal-element equivalences for rings and modules, and uses maximal selection in the classical Dedekind setting. [Open] Independent review and Lean kernel replay of this section remain pending. [Source and printed-page register](../sources/SOURCES.md#ch17-noetherian-acc)

### 17.4.19 The integral model and canonical RayData

The coefficients in [§17.4.15](#17415-ray-class-size-and-theta-counts-at-a-fixed-modulus) count ideals by norm and by ray class. The integer model gives coordinates for the norm, while the ray map labels ideals in that same ring at the fixed modulus. We will construct both from the data that the ray family actually uses. [Archive source map](../sources/SOURCES.md#p13-the-integral-model-and-canonical-raydata)

**Example 1 (the upstream model at $d=7$).** Take $r=i\sqrt7$, $\omega=(1+r)/2$ and $M=3$. The lemma below gives the integral basis $(1,\omega)$. Here $\omega^2=\omega-2$, so the trace entries on $1,\omega,\omega^2$ are $2,1,-3$. The discriminant is $2(-3)-1=-7$. Multiplication by $u+v\omega$ has columns $(u,v)$ and $(-2v,u+v)$, giving norm $u^2+uv+2v^2$.

Modulo $3$, the polynomial $X^2-X+2$ takes values $2,2,1$ at $0,1,2$, so the residue ring is a field of nine elements. Put $\alpha=\omega$, $\gamma=3+\omega$ and $\beta=\omega-1$. Their principal ideals $(\alpha),(\gamma)$ have respective norms $2,14$. Both are coprime to $(3)$ because $\beta\alpha=-2$ and $\beta\gamma=-2+3\beta$ reduce to $1$. The multipliers $a=\beta\gamma$ and $b=\beta\alpha$ give $(a)(\alpha)=(b)(\gamma)$, so the two ideals have the same ray class by the relation below. This class is nonidentity. A ray equivalence to $(1)$ would give $a'\alpha=\epsilon b'$ with $a',b'\equiv1$ and $\epsilon$ a unit, forcing the residue of $\alpha$ to come from a global unit. The equation $4N(u+v\omega)=(2u+v)^2+7v^2$ shows that the units are $\pm1$. Neither is the residue of $\omega$. This example uses the upstream constructors. The downstream family has the additional condition $d\ge100$.

**Example 2 (the downstream hypotheses at $d=107$).** The primes up to $\sqrt{107}$ are $2,3,5,7$, and none divides $107$. Also $107=4\cdot26+3$. Take $r=i\sqrt{107}$, $\omega=(1+r)/2$ and $M=3$. The integral basis is $(1,\omega)$ and $\omega^2=\omega-27$. The trace entries are $2,1,-53$, giving $2(-53)-1=-107$. The multiplication columns are $(u,v)$ and $(-27v,u+v)$, giving $N(u+v\omega)=u^2+uv+27v^2$.

Modulo $3$ the polynomial is $X(X-1)$. Evaluation at $0$ and $1$ identifies the residue ring with $\mathbb F_3\times\mathbb F_3$. Its two projections have kernels in $\mathcal O_K$ given by $(3,\omega)$ and $(3,\omega-1)$, of index $3$ each. These ideals are comaximal because their sum contains $\omega-(\omega-1)=1$. Their product equals their intersection $(3)$, so both primes are excluded from the ray monoid. Take instead $\alpha=1+\omega$ and $\gamma=4+\omega$, of norms $29$ and $47$. Both have the invertible residue $(1,2)$. With $\beta=1+\omega$ we have $\beta\alpha=-26+3\omega$ and $\beta\gamma=-23+6\omega$, both congruent to $1$. Then $a=\beta\gamma$ and $b=\beta\alpha$ give $(a)(\alpha)=(b)(\gamma)$ for two nonzero ideals coprime to $(3)$. Their common ray class is nonidentity: the norm-one equation again forces $v=0$, and the residues of $\pm1$ are diagonal, whereas $(1,2)$ is not. This instance gives $B=4\cdot107\cdot9=3852$ and $\kappa=2\pi/(9\sqrt{107})$ in the family.

**Definition (coordinates and ray relation).** Fix $d>0$, a quadratic number field $K$, and $r\in K$ with $r^2=-d$. Set $\omega=(1+r)/2$. For $M>0$ let $\mathfrak m=M\mathcal O_K$, and let $S_M$ be the multiplicative monoid of nonzero integral ideals $I$ with $I+\mathfrak m=\mathcal O_K$. Write $I\sim_M J$ on $S_M$ if there exist nonzero $a,b\in\mathcal O_K$ with $a\equiv b\equiv1\pmod{\mathfrak m}$ and $(a)I=(b)J$. The imaginary quadratic field has only a finite modulus in this construction. [Milne, *Class Field Theory*, Chapter V, Definition 1.3 and Proposition 1.6, pp. 148–150](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

**Lemma (the integral model at a specified root).** If $d$ is squarefree and $d\equiv3\pmod4$, then $(1,\omega)$ is an integral basis, $\mathcal O_K=\mathbb Z[\omega]$, $\operatorname{disc}(K)=-d$, and
$N_{K/\mathbb Q}(u+v\omega)=u^2+uv+\frac{d+1}{4}v^2=\frac{(2u+v)^2+dv^2}{4}$.
Conjugation sends $\omega$ to $1-\omega$. Both embeddings are complex, and one sends $r$ to $i\sqrt d$.

*Proof.* A rational square cannot equal $-d$, so $(1,r)$ is a rational basis. The rule $a+br\mapsto a-br$ preserves products by $r^2=-d$ and is an involution. Under each complex embedding it acts by complex conjugation because the image of $r$ is one of $\pm i\sqrt d$. Composing either embedding with the involution exchanges the signs. Put $k=(d+1)/4$. The monic relation $\omega^2-\omega+k=0$ gives integrality of $\omega$.

For $x=a+br\in\mathcal O_K$, its conjugate is integral, hence its trace $A=2a$ and norm $N=a^2+db^2$ are rational algebraic integers and belong to $\mathbb Z$. The identity $d(2b)^2=4N-A^2$ implies that for $2b=s/t$ in lowest terms with $t>0$, we have $t^2\mid ds^2$. Thus $t^2\mid d$ and squarefreeness gives $t=1$. Set $C=2b\in\mathbb Z$. Reducing $A^2+dC^2=4N$ modulo $2$ gives equal parity since $d$ is odd. Now $x=(A-C)/2+C\omega$. The elements $1,\omega$ are independent because $r$ is irrational, and the monic relation reduces every polynomial in $\omega$ to their span.

The trace matrix has rows $(2,1)$ and $(1,1-2k)$ because $\omega^2=\omega-k$. Its determinant is $1-4k=-d$. Multiplication by $u+v\omega$ has columns $(u,v)$ and $(-kv,u+v)$, whose determinant is $u(u+v)+kv^2$. Completing the square proves the norm identity.

The archive proves the denominator step in `exists_int_eq_of_squarefree_mul_sq_eq_int` and invokes it inside `exists_integer_generator_of_sq_eq_neg`. The next wrapper extends the involution to the integers and arranges the positive imaginary embedding. For prime $d\equiv3\pmod4$, `exists_imagQuad_integers` constructs $K=\mathbb Q[X]/(X^2+d)$, a field because the quadratic has no rational root, with $r$ the residue of $X$. It applies the integer-model theorem on this field and uses the multiplication determinant for the norm. For the discriminant it calls `discr_eq_neg_of_sq_eq`. That proof starts from an integral basis $(1,e)$, writes $\omega=x+ye$, and derives $y^2\operatorname{disc}(K)=-d$ from the coordinates in the monic relation. Squarefreeness forces $y=\pm1$. This equality is the change-of-basis formula for the trace determinant calculated above. [Milne, *Algebraic Number Theory*, pp. 7–8 and Example 2.41](https://www.jmilne.org/math/CourseNotes/ANT.pdf) · [Archive source map](../sources/SOURCES.md#p13-the-integral-model-and-canonical-raydata)

**Lemma (canonical RayData at a fixed modulus).** For the same $K$ and $M>0$, the quotient $G=S_M/{\sim_M}$ is a finite commutative group. The map $\operatorname{cls}$ sends $I\in S_M$ to its quotient class and every other integral ideal to the identity. These data satisfy `RayData K M`.

*Proof.* Coprimality to $\mathfrak m$ is preserved under ideal multiplication, and a product of nonzero ideals is nonzero. The pair $(1,1)$ gives reflexivity, and swapping multipliers gives symmetry. Given $(a)I=(b)J$ and $(c)J=(e)L$, multiply the first equality by $(c)$ and then use the second to get $(ac)I=(be)L$. Products of elements congruent to $1$ stay congruent to $1$. Multiplying two witness equalities side by side proves compatibility with ideal multiplication. This gives a commutative quotient monoid.

Use the ordinary ideal class group of order $h$. For $I\in S_M$ put $L=I^{h-1}$, so $IL=(\alpha)$ for some nonzero $\alpha$. Since $(\alpha)$ is coprime to $\mathfrak m$, write $\beta\alpha+j=1$ with $j\in\mathfrak m$. If $\beta=0$, then $\mathfrak m=\mathcal O_K$ and we can take $\beta=1$. The displayed equation, or its reduction modulo $\mathfrak m$, gives $(\beta)+\mathfrak m=\mathcal O_K$. Then $I L(\beta)=(\beta\alpha)\sim_M(1)$ using the multipliers $1,\beta\alpha$. This supplies an inverse for every quotient class.

For each ordinary class $c$ met by $S_M$, choose one $I_c$ in it and use $L_c=I_c^{h-1}$. For each $J\in S_M$ in ordinary class $c$, choose $\alpha_J$ generating $J L_c$. If $J_1,J_2$ have the same $c$ and the same residue of $\alpha_J$, choose $\beta\ne0$ with $\beta\alpha_{J_1}\equiv1$ as before. Then $\beta\alpha_{J_2}\equiv1$ also. The ideals $(\beta\alpha_{J_2})J_1$ and $(\beta\alpha_{J_1})J_2$ agree after multiplication by $L_c$, by the two generator equations. Cancel $L_c$, since nonzero ideals are invertible as fractional ideals in the Dedekind domain. The multipliers just constructed witness $J_1\sim_M J_2$. Taking one representative per ray class therefore injects the quotient into $\operatorname{Cl}(\mathcal O_K)\times(\mathcal O_K/\mathfrak m)$ via the ordinary class and selected residue. The residue ring has $M^2$ elements by the integral basis. The injection uses choices of representatives and generators.

The archive takes `G` to be this quotient, uses `RayCl.exists_inv` for `grp` and turns `RayCl.finite_quot` into `fin` with `Fintype.ofFinite`. The projection is multiplicative on $S_M$, giving `cls_mul`, and every class has a representative there, giving `cls_surj`. Quotient equality is equivalent to the defining relation, giving both directions of `cls_eq`. These fields all use the same $\mathfrak m$ and apply to nonzero ideals coprime to it. The identity branch of `cls` makes the map total on integral ideals. [Archive source map](../sources/SOURCES.md#p13-the-integral-model-and-canonical-raydata)

**Remarks.**

1. *Deleting hypotheses.* Retain $d\equiv3\pmod4$ and drop squarefreeness. Take $d=63$ and $r=3\sqrt{-7}$. For $\eta=(1+\sqrt{-7})/2$ we have $\omega=3\eta-1$, so $\mathbb Z[\omega]=\mathbb Z+3\mathbb Z\eta$ has index $3$ in $\mathcal O_K$. The order has discriminant $-63$ and the field has discriminant $-7$. For $\eta=a+br$, the coefficient $2b=1/3$ exhibits the failed denominator inference. Retain squarefreeness and drop $d\equiv3\pmod4$. For $d=5$ the proposed $\omega$ has norm $3/2$ and is nonintegral. The denominator argument still gives $A,C\in\mathbb Z$ and $A^2+5C^2\equiv0\pmod4$. The square residues $0,1$ force both even. Thus $(1,\sqrt{-5})$ is the integral basis, the trace matrix has diagonal entries $2,-10$ and zero off the diagonal, and the discriminant and norm form are $-20$ and $u^2+5v^2$.
2. *Existence and coordinated choices.* `nonempty_rayData_of_ne_zero` packages `rayData K M hM` as an inhabitant of `Nonempty`. For another witness $D'$ at the same $K,M$, `cls_eq` makes its map on $S_M$ factor through $G$ and makes the induced map injective. It is multiplicative and surjective by `cls_mul` and `cls_surj`. This is `equivRayGroup`, the class-preserving isomorphism used to transport labels and characters between presentations. An independent choice of witness gives an isomorphism of this kind, with equality of the records requiring more. Across field models, a specified field isomorphism carries algebraic integers and the modulus ideal $(M)$ to their counterparts and transports the relation. Within the same field, replacing $r$ by $-r$ replaces $\omega$ by $1-\omega$, and the new coordinates of $u+v\omega$ are $(u+v,-v)$. The norm and the congruence still use the same underlying elements and ideals. [Archive source map](../sources/SOURCES.md#p13-the-integral-model-and-canonical-raydata)
3. *The instance used by the family.* `ExistsLFamRay.lean:73–128` extracts $K,\omega$ together and uses $2\omega-1$ in that $K$ as the root. It sets `D := rayData K M hM0` at the given $M$. The cardinality bound takes this $D$ and this field's discriminant. The count, theta and weight producers receive the same $K,M,D$ and root. The group is `Additive D.G`, with enumeration from `D.fin`. The coefficients and weights are `aRay D` and `lamRay D`, and the convolution and square fields also take `D`. The ordinary-class estimate, lattice reduction and counting inputs enter as in §§17.4.15–17.4.18. The direct integral-model and quotient productions here are [Lean, read] at local R3, and the principal-class, ideal-inversion and finite-quotient suppliers called inside `NonemptyRayDataOfNeZero.lean` are read in [§§17.4.20–22](#17420-from-the-identity-ideal-class-to-ray-multipliers). [Archive source map](../sources/SOURCES.md#p13-the-integral-model-and-canonical-raydata)
4. *Handoff to the count and theta fields.* Fix a label $g$ in this $D.G$. The generator fibre in [§17.4.15](#17415-ray-class-size-and-theta-counts-at-a-fixed-modulus) uses an integral $J\in S_M$ representing $g^{-1}$. The mixed covolume in [§17.4.18](#17418-minkowski-volume-and-small-ordinary-class-representatives) and the reduction in [§17.4.17](#17417-small-ideal-representatives-and-short-bases-at-a-fixed-modulus) apply to the same $MJ$. The resulting shifted norm form counts the same ideals as `aRay D g n` for every $n$. The cutoff and the absolutely convergent Gaussian sum therefore use the same coefficients, with $\kappa=2\pi/(M^2\sqrt d)$ and $B=4dM^2$. The finite group size uses the ordinary-class bound and the residue ring of this same field. The weight fields use the corrected class interface of [§17.4.16](#17416-the-ideal-level-weight-lamray-its-convolution-and-the-real-character-square).

### 17.4.20 From the identity ideal class to ray multipliers

The common complement of [§17.4.19](#17419-the-integral-model-and-canonical-raydata) turns an equality of ordinary classes into two principal ideal products. To compare those products modulo the ray modulus we need actual elements of the ring. The quotient gives the generators, and a separate residue calculation produces the multipliers.

**Worked examples. [Expository]**

1. Let $s=\sqrt{-5}$ and $R=\mathbb Z[s]$, the full ring of integers of $\mathbb Q(s)$. The map $x+ys\mapsto x+y\bmod 2$ has kernel $P=(2,1+s)$: if $x+y$ is even, write $x+ys=(x-y)+y(1+s)$. Thus $[R:P]=2$. Multiplication by $x+ys$ on the basis $1,s$ has columns $(x,y)$ and $(-5y,x)$, so a principal generator would satisfy $x^2+5y^2=2$. For $y=0$, $2$ is between consecutive squares, and for $y\ne0$ the left side is at least $5$. The product generators for $P^2$ are $4$, $2+2s$ and $-4+2s$. They belong to $(2)$, and $(2+2s)-(-4+2s)-4=2$, proving $P^2=(2)$. Hence $P$ has ordinary class of order two. As a fractional ideal $P^{-1}=\frac12P=R+R(1+s)/2$. Clearing denominators by $2$ recovers $P$, so a single fractional generator of $P^{-1}$ would make $P$ principal. Both $P$ and $P^2$ are coprime to $(3)$ since they contain $2$. For $I=P^2$, $J=R$, the generator $-2$ gives $I=(-2)J$ and residue $1$. The multipliers are $a=1$, $b=-2$. The generator $2$ gives residue $2$ until multiplied by $-1$. Modulo $5$, $P^2$ is again coprime to the modulus. The units are precisely $\pm1$ by $x^2+5y^2=1$, so its two generators $\pm2$ both fail the residue test. The ray criterion below therefore gives a nonidentity ray class modulo $5$ for an ideal of ordinary class one.

2. In $R=\mathbb Z[i]$, take $I=(5+3i)$, $J=(2)$ and modulus $(3)$. The fractional ideal $F=IJ^{-1}=R(5+3i)/2$ contains its generator $t=(5+3i)/2\notin R$. Clearing by $2$ gives the integral ideal $(5+3i)$. Every rational integer clearing $F$ is even, by the imaginary coordinate of $dt$. Both the numerator and denominator reduce to $2$, whose inverse is $2$ modulo $3$, so both input ideals are coprime to $(3)$. Multiplying numerator and denominator by $2$ gives $a=4$, $b=10+6i$, both nonzero and congruent to $1$. The products are $(4)I=(20+12i)=(10+6i)J$. The generator $it$ gives residue $i$ and generates the same fractional ideal. The unit list $\{1,-1,i,-i\}$ follows from $x^2+y^2=1$.

**Definitions.** Let $R$ be a domain with fraction field $K$. A fractional ideal is an $R$-submodule $F$ of $K$ such that $dF\subset R$ for some nonzero $d\in R$. Products consist of finite sums of pairwise products. Write $(t)_K=Rt\subset K$ for $t\in K$ and $(r)=Rr\subset R$ for $r\in R$. The embedding of integral ideals into fractional ideals preserves products because the same pairwise products generate each. The group $G$ of invertible fractional ideals has identity $R$. For $t\in K^\times$, the inverse of $(t)_K$ is $(t^{-1})_K$. The map $t\mapsto(t)_K$ is a homomorphism with image $H\subset G$. The class group is $G/H$, with projection $q$.

**Lemma (the identity class). [Lean, read]** In a Dedekind domain every nonzero fractional ideal is invertible. For each nonzero integral ideal $I$,
$$q(I)=1\quad\Longleftrightarrow\quad \exists r\in R,\ r\ne0,\ I=(r).$$

*Proof.* Use the standard characterization of Dedekind domains as Noetherian domains with DVRs at nonzero maximal ideals. The field case is immediate. For a nonzero integral ideal $I$ put $B=\{z\in K:zI\subset R\}$. A nonzero $d\in I$ gives $dB\subset R$, so $B$ is fractional and $IB\subset R$. At a maximal ideal $\mathfrak p$, $BR_{\mathfrak p}$ is the inverse of $IR_{\mathfrak p}$. Indeed if $zIR_{\mathfrak p}\subset R_{\mathfrak p}$, clear $zx$ by a denominator outside $\mathfrak p$ for each of finitely many generators $x$ of $I$. Their product gives one denominator for $z$ in $BR_{\mathfrak p}$. The converse follows by multiplication. The localized ideal is generated by a power of the uniformizer, so $(IB)R_{\mathfrak p}=R_{\mathfrak p}$. A proper $IB$ would lie in a maximal ideal, contradicting this equality. For a nonzero fractional ideal $F$, choose $d\ne0$ with $dF\subset R$. Then $F^{-1}=d(dF)^{-1}$.

If $q(I)=1$, its coset equals $H$, so $I=(t)_K$ for some $t\in K^\times$. As $1\in R$, $t\in(t)_K=I\subset R$. The embedding of $R$ is injective, so the equality gives $I=(t)$ inside $R$. Conversely if $I=(r)$ with $r\ne0$, then $r$ is a unit of $K$ and $(r)_K\in H$. Hence $q(I)=1$. The zero ideal is excluded from the quotient domain, even though it is principal. For two generators $r,r'$ of the same nonzero ideal, write $r'=ur$, $r=vr'$ with $u,v\in R$. Cancellation gives $uv=1$, so changing generators amounts to multiplication by a unit of $R$. $\square$

**The pinned proof. [Lean, read]** `ClassGroup.mk` uses the canonical equivalence to Mathlib's chosen fraction field before projecting to the quotient. `ClassGroup.mk_eq_one_iff` transports back to the supplied fraction field. The quotient identity becomes range membership, and unit extensionality reduces equality of units to equality of their underlying fractional ideals. In the reverse direction a principal generator is promoted to a field unit after ruling out zero using invertibility of the ideal. `ClassGroup.mk0_eq_one_iff` composes this equivalence with `coeSubmodule_isPrincipal`. The descent proof uses membership of the generator in the image submodule, then injectivity of that image map. `FractionalIdeal.mk0` uses Dedekind invertibility to supply the unit before taking its class; the finite-module integrality step in `DedekindDomain/Ideal/Basic.lean:186–215` is read in [§17.4.21](#17421-finite-modules-and-the-integrality-step-in-ideal-inversion). [Pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/ClassGroup/Basic.lean#L354-L403)

**Lemma (two ray multipliers). [Expository]** Let $R$ be a Dedekind domain, $\mathfrak m\ne0$ an integral ideal, and $I,J$ nonzero integral ideals with $I+\mathfrak m=J+\mathfrak m=R$. Set $S=\{u\in R:u\ne0,\ (u)+\mathfrak m=R\}$. Reduction on $S^{-1}R$ sends $v/u$ to $\bar v\bar u^{-1}$ in $R/\mathfrak m$. The following conditions are equivalent.

- $I=(t)_KJ$ as fractional ideals for some nonzero $t\in S^{-1}R$ with residue $1$.
- There are nonzero $a,b\in R$ with $a-1,b-1\in\mathfrak m$ and $(a)I=(b)J$ as integral ideals. In particular $(a)$ and $(b)$ are each coprime to $\mathfrak m$, since their generators reduce to $1$.

*Proof.* Write $t=v/u$ with $u\in S$ and $v\ne0$. Its residue condition gives $\bar v=\bar u$. Lift the inverse of $\bar u$ to $\beta\in R$. For a proper modulus the lift is nonzero, and for the unit modulus choose $\beta=1$. Then $a=\beta u$, $b=\beta v$ are nonzero and reduce to $1$. Multiplication by $(a)_K$ gives $(a)_KI=(b)_KJ$. Reflection along the embedding gives the integral equality. Conversely, embed that equality and multiply by $(1/a)_K$. This gives $t=b/a$ with the required residue since $a\in S$.

For a proper modulus the localized formulation agrees with the prime-by-prime one. If $t\in R_{\mathfrak p}$ at each maximal $\mathfrak p\supset\mathfrak m$, the denominator ideal $D=\{u\in R:ut\in R\}$ is contained in none of those primes. Thus $D+\mathfrak m=R$, so one can choose $u\in D$ with $u\equiv1\bmod\mathfrak m$. Then $t-1\in\mathfrak mR_{\mathfrak p}$ at all such primes exactly when $ut-u\in\mathfrak m$. To see the reverse test for membership, if $ut-u\notin\mathfrak m$ the proper ideal $\{r:r(ut-u)\in\mathfrak m\}$ lies in a maximal ideal containing $\mathfrak m$, where membership fails. This gives the archive's finite-modulus relation (`NonemptyRayDataOfNeZero.lean:23–35,238–253` [Lean, read]) for $R=\mathcal O_K$ and $\mathfrak m=(M)$ with $M>0$. Milne treats this comparison with sign conditions at real places when prescribed. $\square$ [Milne, *Class Field Theory*, Ch. V, Definition 1.3, Lemma 1.5 and Proposition 1.6, pp. 148–150](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

**The common complement. [Lean, read]** In the inherited construction, if the ordinary class group has order $h$ and $q(J)=q(I)$, then $L=I^{h-1}$ gives $q(JL)=q(I)^h=1$. The complement is integral, nonzero and coprime to the modulus because these properties hold for the monoid of inputs. Suppose $I_1,I_2,L$ are nonzero integral ideals prime to $(M)$ and $I_jL=(\alpha_j)$. The products are nonzero and coprime to $(M)$, so $\alpha_j\ne0$ and their residues are units. If the residues agree, choose a nonzero lift $\beta$ of their common inverse, with $\beta=1$ available at $M=1$. Cancelling $L$ in the fractional ideal group gives $I_1=(\alpha_1/\alpha_2)_KI_2$. The archive takes $a=\beta\alpha_2$ and $b=\beta\alpha_1$. After multiplication by $L$, both products $(a)I_1$ and $(b)I_2$ become the ideal generated by $\beta\alpha_1\alpha_2$. Cancellation of $L$ follows by embedding into fractional ideals, multiplying by $L^{-1}$ and reflecting the result to integral ideals.

| Consumer in `NonemptyRayDataOfNeZero.lean` | Input | Output used |
|---|---|---|
| `exists_compl`, 55–66, especially 64 | The product $JL$ has ordinary class one and belongs to the nonzero subtype. | An integral generator $\alpha$ with $JL=(\alpha)$. Lines 86–91 separately derive nonvanishing for the chosen generators. |
| `finite_quot`, 68–74 | $M\ne0$ gives $(M)\ne0$. | `absNorm_eq_zero_iff` and `absNorm_ne_zero_iff` (read in [§17.4.22](#17422-finite-ideal-quotients-and-the-absolute-norm)) give finiteness of the residue coordinate. Absolute norm is the natural cardinal of the quotient, with zero for an infinite quotient. An integral basis gives $R/(M)\cong(\mathbb Z/M\mathbb Z)^{[K:\mathbb Q]}$ additively. |
| `finite_quot`, 98–112, especially 109 | The complement is nonzero and the chosen residues agree. | Cancel $L$ from the two products (`mul_right_cancel₀`) to obtain the integral equality required by the ray relation. |
| `exists_inv`, 117–139 | $IL=(\alpha)$, with $\alpha$ nonzero and its ideal coprime to $(M)$. | Multiply the complement by $(\beta)$, then use $(1,\beta\alpha)$ as the two elements witnessing the ray identity. |

**Remarks. [Expository]** The identity-class proof works in any domain for invertible fractional ideals. Equality of two ordinary classes of invertible ideals gives a scalar relation by applying the identity-class argument to $IJ^{-1}$. The two-multiplier proof itself only needs the domain and its specified scalar relation and residue. To see why cancellation needs a hypothesis, take $R=k[t^2,t^3]$ for a field $k$ and $L=(t^2,t^3)$. Then $L^2=(t^4,t^5,t^6)=(t^4,t^5)=(t^2)L$, since $t^6=t^2t^4$. Yet $t^3\notin(t^2)$ because $t\notin R$. Thus $L$ is nonzero and has no fractional inverse. In a Dedekind domain, a nonzero principal ideal $(r)$ coprime to the modulus represents the ray identity exactly when some $R$-unit $u$ gives $ur\equiv1\bmod\mathfrak m$. Indeed the scalar with $J=R$ in the two-multiplier lemma lies in $(r)\subset R$ and generates it. The congruence is therefore an existence condition on a generator.

Milne presents the classical fractional-ideal group and quotient in *Algebraic Number Theory*, Theorem 3.20 and Remark 3.21, pp. 53–54; Example 2.41, p. 39, supplies the two quadratic integer rings used above. Through `rayData` in [§17.4.19](#17419-the-integral-model-and-canonical-raydata), these four calls feed `ExistsLFamRay.lean:81` and hence the ray-class family of [§§17.4.10–16](#17410-the-exceptional-zero-in-the-trivial-ray-class-interval), while `SumLamIdealLe.lean:156–167` uses the same two-multiplier relation and left cancellation to extract a ray-congruent generator in [§17.4.16](#17416-the-ideal-level-weight-lamray-its-convolution-and-the-real-character-square). **Review status:** author-level proofs and local R3 `[Lean, read]`, affirmed by independent cross-source audit (`11251257`, C1–C5), with exact finite computation certificates; deeper generic localization/congruence lifts remain `[Lean]` and local Lean kernel replay remains `[Open]`. [Classical source](https://www.jmilne.org/math/CourseNotes/ANT.pdf) · [Pinned source map](../sources/SOURCES.md#p13-principal-ideal-witnesses-and-ray-multipliers)

### 17.4.21 Finite modules and the integrality step in ideal inversion

The local proof in [§17.4.20](#17420-from-the-identity-ideal-class-to-ray-multipliers) gets an inverse by working at each maximal ideal. The pinned Mathlib proof puts a candidate fraction in a subalgebra of the fraction field that is finite as a module. Multiplication gives a monic equation, and integral closedness brings the fraction back to the base ring. Both the finite module and the equation must be produced. The module may have relations among every choice of generators.

**Example 1 (multiplication on a nonprincipal ideal). [Expository]** Use the nonprincipal ideal $P=(2,1+s)$ of $R=\mathbb Z[s]$, with $s=\sqrt{-5}$, from §17.4.20. Set $x=1+s$ and use the ordered $R$-generators $u=2$, $v=1+s$. Then
$$
xu=2v,\qquad xv=(1+s)^2=-4+2s=-3u+2v.
$$
The relations show that $xP\subseteq P$. The columns $(0,2)^t$ and $(-3,2)^t$ give a matrix $C$ of coefficient choices over $R$. Its monic determinant is
$$
\det(TI_2-C)=\det\begin{pmatrix}T&3\\-2&T-2\end{pmatrix}=T^2-2T+6.
$$
Indeed $x^2u=2xv=-6u+4v$ and $x^2v=-3xu+2xv=-6v+2xv$, so this polynomial kills both generators. In the fraction field its value times $2$ is zero, so its value is zero. Direct evaluation gives $(-4+2s)-2(1+s)+6=0$. The equality $xu=2v$ is also a nontrivial $R$-linear relation among the generators. As an abelian group $P$ does have basis $2,1+s$: the coefficient of $s$ determines the second integer coordinate, and the constant term determines the first. The $R$-module proof requires only the generators. Over $\mathbb Z$, the equation reduces all powers to the span of $1,x$, which also contains $s=x-1$, giving $\mathbb Z[x]=R$.

**Example 2 (torsion with faithful action). [Expository]** Let $R=\mathbb Z$ and $S=\mathbb Z\times\mathbb F_2$, with scalar map $n\mapsto(n,\bar n)$. Take the regular module $M=S$ with generators $u=(1,0)$, $v=(0,1)$ over $\mathbb Z$. The relation $2v=0$ with $v\ne0$ precludes a $\mathbb Z$-basis. For $x=(2,1)$ the multiplication relations are $xu=2u$, $xv=v$. The matrix $\operatorname{diag}(2,1)$ gives $p(T)=(T-2)(T-1)=T^2-3T+2$. On $u$ the value is $(4-6+2)u=0$, and on $v$ it is $(1-3+2)v=0$. Evaluation on $u+v=1_S$ gives $p(x)=0$ in $S$. The factors evaluate to $(0,1)$ and $(1,0)$, whose product is zero. Replacing the coefficient $1$ of $v$ by $3$ gives another valid choice and the different annihilator $(T-2)(T-3)$.

**Definitions.** Let $R\to S$ be a unital map of commutative rings. Write $R[x]$ for the image of evaluation $R[T]\to S$ at $x\in S$. The element $x$ is integral over $R$ if some monic polynomial over $R$ evaluates to zero at $x$. A finite $R$-module has a finite $R$-generating set. A module over $C$ is faithful if the only $c\in C$ annihilating all its elements is zero. Given an $S$-module $M$ and an $R$-submodule $N\subseteq M$ with $xN\subseteq N$, every polynomial in $x$ preserves $N$, giving it an $R[x]$-module structure.

**Lemma (a monic equation from generators). [Lean, read]** Assume $R\ne0$. For every $R,S,M,N,x$ as above, if $N$ has a generating list of size $n$, there is a monic $p\in R[T]$ of degree $n$ with $p(x)N=0$. If $N$ is faithful over $R[x]$, then $p(x)=0$ in $S$. For the zero base ring $S$ is zero, and integrality is immediate.

*Proof.* Write $m=(m_1,\dots,m_n)^t$ for the column of generators. Choose $a_{ij}\in R$ with $xm_i=\sum_j a_{ij}m_j$ and put $A=(a_{ij})$. Thus $(xI_n-A)m=0$. Over $R[T]$ put $D=TI_n-A$. In its determinant expansion the unique degree-$n$ term is $T^n$ from taking $T$ at every diagonal position. The identity $\operatorname{adj}(D)D=\det(D)I_n$ follows by cofactor expansion, since each off-diagonal entry expands a determinant with a repeated column. Evaluate at $x$ and apply the identity to $m$. This gives $\det(xI_n-A)m_i=0$ for each generator. The same scalar kills every linear combination. Its value belongs to $R[x]$, so faithfulness kills the scalar itself. The empty list generates the zero module and the empty determinant is $1$. The matrices in the examples use the transpose convention and give the same determinant.

With the column convention, the chosen matrix gives a lift on $R^n$ through the surjection sending the free generators to $m_i$. The lift preserves the kernel by intertwining with multiplication on $N$. Every polynomial in the lift intertwines as well, so ordinary matrix Cayley–Hamilton descends through the surjection. This explains why generator relations suffice even without a basis. If $N\subseteq S$ contains $1$, evaluation on $1$ alone gives the scalar equation. If $S$ is a domain and $N\subseteq S$ contains $b\ne0$, the equality $p(x)b=0$ similarly gives $p(x)=0$. $\square$ [Stacks Project, Lemma 10.16.2](https://stacks.math.columbia.edu/tag/05BT) · [Lemma 10.36.2](https://stacks.math.columbia.edu/tag/052I)

**Lemma (finite subalgebras and Noetherian containers). [Lean, read]** For each $x\in S$ the following conditions are equivalent: $x$ is integral over $R$, $R[x]$ is finite over $R$, and some $R$-subalgebra of $S$ finite over $R$ contains $x$. If a Noetherian $R$-submodule $B\subseteq S$ contains $1$ and satisfies $xB\subseteq B$, then $R[x]\subseteq B$ is such a finite subalgebra.

*Proof.* A monic relation $x^d+\sum_{i<d}c_ix^i=0$ expresses $x^d$ in lower powers. Multiplying the relation by powers of $x$ and inducting on the exponent shows that $1,x,\ldots,x^{d-1}$ span $R[x]$. A relation of degree zero gives $S=0$, which is finite. The finite $R[x]$ itself witnesses the third condition. Conversely, the regular module of a finite subalgebra containing $x$ is stable and contains $1$, so the first lemma gives integrality. For finitely many integral elements $x_i$ of monic degrees $d_i>0$, reducing the exponents one at a time gives the finite spanning family of products of $x_i^{e_i}$ with $0\le e_i<d_i$. Conversely, a finite subalgebra containing those elements gives integrality of each.

For the last assertion, $1\in B$ and stability give $x^j\in B$ for every $j\ge0$ by induction. Closure under $R$-linear combinations gives $R[x]\subseteq B$. A Noetherian module has every submodule finitely generated, so this applies to the underlying $R$-submodule of $R[x]$. In particular, let $R$ be Noetherian and a domain, $S=K=\operatorname{Frac}(R)$ and $dB\subseteq R$ for some $d\in R$ nonzero. For any $R$-submodule $U\subseteq B$, its image $dU$ is an ideal of $R$. If $a_1,\ldots,a_r$ generate $dU$, each $a_i/d$ belongs to $U$. Writing $du=\sum_i r_i a_i$ and dividing by $d$ proves these lifts generate $U$. This proves the Noetherian property of the fractional module and produces finite generators of the subalgebra from generators of its cleared ideal. $\square$ [Stacks Project, Lemma 10.36.3](https://stacks.math.columbia.edu/tag/00GK) · [Lemma 10.36.4](https://stacks.math.columbia.edu/tag/00GM) · [Lemma 10.51.1](https://stacks.math.columbia.edu/tag/00IK)

**Application to the inverse of an ideal. [Lean, read]** Let $R$ be a Dedekind domain, $K$ its fraction field and $I$ a nonzero integral ideal. Define the inverse candidate $B=I^{-1}=\{b\in K:bI\subseteq R\}$ and let $J=IB\subseteq R$. For $0\ne d\in I$ we have $dB\subseteq R$. Since $1\in B$, we have $I\subseteq J$ and $J\ne0$. For every $x\in J^{-1}$, every $b\in B$ and every $i\in I$, we have $ib\in J$ and hence $(xb)i=x(ib)\in R$. Therefore $xB\subseteq B$. The preceding lemma supplies a finite $R$-subalgebra of $K$ containing $x$ and proves that $x$ is integral. Integral closedness in $K$ ([Stacks Project, Definition 10.37.1](https://stacks.math.columbia.edu/tag/037B)) says precisely that fractions satisfying a monic equation over $R$ belong to $R$. Thus $J^{-1}\subseteq R$. This is the premise of the existing Mathlib lemma `mul_inv_cancel_of_le_one`, which gives $IB=R$ in the Dedekind setting. The inclusion used only the Noetherian and integrally closed domain assumptions. The remaining Dedekind argument is inherited from the reading in [§17.4.20](#17420-from-the-identity-ideal-class-to-ray-multipliers). See [§§17.4.19–20](#17419-the-integral-model-and-canonical-raydata) for the local DVR proof, the principal-class criterion, the ray multipliers and `RayData`. [Pinned Mathlib, `DedekindDomain/Ideal/Basic.lean:166–215`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/DedekindDomain/Ideal/Basic.lean#L166-L215)

| Supplier | Actual consumer and resulting object |
|---|---|
| Inverse membership, product membership and $1\in B$ | `DedekindDomain/Ideal/Basic.lean:199–215` proves $xB\subseteq B$ and puts all powers of $x$ in $B$. |
| `FractionalIdeal.isNoetherian` and `isNoetherian_submodule` | Line 207 applies them to the underlying submodule of the polynomial evaluation range inside $B$. The fractional-ideal proof clears a denominator and transports ideal generators back. |
| `mem_integralClosure_iff_mem_fg` | Lines 198 and 206–215 use its finite-subalgebra direction. The evaluation range is the witness, and the polynomial $T$ witnesses membership of $x$. |
| `IsIntegral.of_mem_of_fg` and `IsIntegral.of_finite` | The criterion passes to the finite subalgebra and its left regular action, which is injective by evaluation on $1$. The finite-endomorphism lemma supplies the monic annihilator. |
| `IsIntegrallyClosed.integralClosure_eq_bot` | Lines 193–195 identify the integral closure with the bottom subalgebra, the image of $R$, yielding $J^{-1}\le1$. |
| `mul_inv_cancel_of_le_one` | Line 188 uses the bound to finish `coe_ideal_mul_inv`. The inherited globalization at lines 319–331 clears denominators for arbitrary nonzero fractional ideals. Lines 348–355 supply the fractional-ideal semifield, and lines 384–386 transport cancellation to integral ideals. |

The pinned finite-endomorphism proof chooses a matrix representing an endomorphism on a finite spanning family. Matrices that represent an endomorphism form a subalgebra. Spanning makes the represented endomorphism unique, so passage to it is an algebra homomorphism. The code transports the matrix characteristic-polynomial identity via that homomorphism. The adjugate calculation above gives the polynomial directly from the generator relations. Mathlib also has a criterion for multiplication on a nonzero torsion-free submodule. The call at line 198 uses the finite-subalgebra criterion. [Pinned source map](../sources/SOURCES.md#p13-finite-modules-and-ideal-inversion)

**Remarks and limits of the argument. [Expository]** With a nonfaithful action the determinant gives only $p(x)N=0$. Let $S=\mathbb F_2\times\mathbb Q$ over $\mathbb Z$, acting by the first projection on $N=\mathbb F_2$. The element $x=(1,1/2)$ acts as the identity, so $T-1$ kills $N$. A monic integer polynomial vanishing at $x$ would vanish at $1/2$. But multiplying its value at $1/2$ by $2^d$, where $d$ is the degree, gives $1$ plus an even integer. The same obstruction applies to a faithful action when finite generation is dropped. Take $S=N=\mathbb Q$ and $x=1/2$. Every finite set lies in $D^{-1}\mathbb Z$ for a common positive denominator $D$, so it cannot generate $\mathbb Q$ over $\mathbb Z$. The ring $\mathbb Z$ is Noetherian, but this stable module lacks a common denominator.

Over an arbitrary base ring, finite generation of a container alone gives no submodule finiteness theorem. In $k[z_1,z_2,\ldots]$, the ideal generated by all variables is inside the cyclic regular module. Any finite proposed generators use only finitely many variables. Setting those variables to zero kills the proposed generators and preserves a variable outside their list. Even a common denominator can fail to suffice over a non-Noetherian domain. For a field $k$, put $R=k+u k[u,t]$, $B=k[u,t]$ and $x=t$. Then $B$ lies in $\operatorname{Frac}(R)$ since $ub\in R$ for every $b\in B$ and $u\ne0$. It contains $1$, has common denominator $u$, and is stable under multiplication by $t$. A monic equation for $t$ over $R$ would reduce modulo $u$ to a monic polynomial over $k$ vanishing at the indeterminate $t$ in $k[t]$. This is impossible. In particular the cleared ideal $uR[t]$ cannot be finitely generated over $R$, since dividing its generators by $u$ would make $R[t]$ finite and give just such an equation.

For the separate descent hypothesis, use $L=(t^2,t^3)$ in $R=k[t^2,t^3]\subset k(t)$ from §17.4.20. The fraction $t=t^3/t^2$ stabilizes $L$ since it sends the generators to $t^3,t^4$ with $t^4=t^2\cdot t^2$. The action is faithful, and $T^2-t^2$ is monic over $R$ and vanishes at $t$. Yet every monomial occurring in $R$ has exponent $0$ or at least $2$, so $t\notin R$. Even with integral closedness, the bound on $J^{-1}$ needs the final Dedekind argument to yield invertibility. In $k[u,v]$ the ideal $J=(u,v)$ is proper and $J^{-1}=R$: a reduced fraction in the inverse candidate has denominator dividing both $u$ and $v$ in a unique factorization domain, hence a unit.

Through `coe_ideal_mul_inv`, `Ideal.isCancelMulZero` and `Ideal.dvd_iff_le`, this integrality step underlies complement cancellation in `NonemptyRayDataOfNeZero.lean:109`, divisor-pair cancellation in `FiniteIdealsIn.lean:82–134` ([§17.4.16](#17416-the-ideal-level-weight-lamray-its-convolution-and-the-real-character-square)), reverse-inclusion divisibility in [§§17.4.22–23](#17422-finite-ideal-quotients-and-the-absolute-norm), and inverse-class division in [§§17.4.17–18](#17417-small-ideal-representatives-and-short-bases-at-a-fixed-modulus). **Review status:** author-level proofs and local R3 `[Lean, read]`, with affirmative same-source preliminary review (`11251439`, five core claims; does not substitute for independent cross-source review) and exact finite computation certificates; free-matrix `Matrix.aeval_self_charpoly` remains `[Lean]`, and independent cross-source review and local Lean kernel replay remain `[Open]`.

### 17.4.22 Finite ideal quotients and the absolute norm

To put a finite coordinate on a ray-class representative, the archive records an ordinary ideal class and the residue of a chosen integral generator. The ordinary class group supplies one finite factor. For the other, one needs the whole residue ring modulo $M\mathcal O_K$ to be finite. A Dedekind domain has enough ideal theory to recover the generator as in [§17.4.20](#17420-from-the-identity-ideal-class-to-ray-multipliers). The integral lattice supplies the count.

**Example 1 (a residue of order two inside a principal quotient of order six). [Expository]** Put $s=\sqrt{-5}$ and $R=\mathbb Z[s]$. The quadratic integral-basis formula gives the basis $(1,s)$ since $-5\equiv3\pmod4$. Evaluation $s\mapsto1$ gives a surjection to $\mathbb F_2$ since $1^2+5\equiv0\pmod2$. Its kernel is $P=(2,1+s)$. Indeed $a+bs=b(1+s)+(a-b)$ and $a-b$ is even precisely when $a+b$ is even. Thus the two cosets are represented by $0,1$.

Take $x=1+s\in P$. The images of $1,s$ are $1+s,-5+s$, giving the column matrix
$$
 A_x=\begin{pmatrix}1&-5\\1&1\end{pmatrix},\qquad \det A_x=6.
$$
The columns generate the same lattice as $(1,1)^t,(6,0)^t$, by subtracting the second column from the first. Hence $(a,b)\mapsto a-b\bmod 6$ exhibits $R/(x)\cong\mathbb Z/6\mathbb Z$ additively. The projection onto $R/P$ reduces the label modulo two and each fibre has three elements. If $P=(a+bs)$, multiplication by $a+bs$ has columns $(a,b)^t,(-5b,a)^t$. The principal formula below would give $2=a^2+5b^2$, impossible since $b\ne0$ gives at least five and $b=0$ would make two a square.

**Example 2 (a residue of order two inside a principal quotient of order ten). [Expository]** Put $s=\sqrt{-6}$ and $R=\mathbb Z[s]$, again the full integer ring since $-6\equiv2\pmod4$. Evaluation $s\mapsto0$ gives a surjection to $\mathbb F_2$ since $6\equiv0\pmod2$. Its kernel is $P=(2,s)$, consisting of the elements with even constant coefficient. The cosets are represented by $0,1$. For $x=2+s\in P$, the products $x\cdot1=2+s$ and $xs=-6+2s$ give
$$
 A_x=\begin{pmatrix}2&-6\\1&2\end{pmatrix},\qquad \det A_x=10.
$$
Subtract twice the first column from the second to get $(-10,0)^t$. The quotient by $(x)$ is $\mathbb Z/10\mathbb Z$ additively via $(a,b)\mapsto a-2b\bmod 10$. Reduction of this label modulo two gives the map to $R/P$ and each fibre has five elements. A generator $a+bs$ of $P$ would give $2=a^2+6b^2$ by the same column calculation, impossible for either $b=0$ or $b\ne0$. [Milne, *Algebraic Number Theory*, Example 2.41, p. 39](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Definitions.** For an ideal $I$ of a ring $S$, write $N(I)$ for the natural cardinality of $S/I$, using $0$ for an infinite quotient as in Lean's `Nat.card`. Every quotient has a zero class. For a domain $S$ free of finite rank over $\mathbb Z$, write $m_x(y)=xy$ for $x,y\in S$ and $d(x)=\det_{\mathbb Z}(m_x)$. The number $d(x)$ is signed. When $S=\mathcal O_K$, an integral basis is also a rational basis of $K$, and extending $m_x$ gives multiplication by $x$ on $K$. Thus $d(x)=N_{K/\mathbb Q}(x)$. We use the integral-basis theorem: for every finite extension $K/\mathbb Q$, $\mathcal O_K$ is free of rank $[K:\mathbb Q]$ over $\mathbb Z$ and spans $K$. [Milne, Proposition 2.29, p. 35](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Lemma (index of a full-rank image). [Lean, read]** For a free abelian group $L$ of finite rank $n$ and an injective endomorphism $T$, $L/TL$ has exactly $|\det T|$ elements.

*Proof.* Choose a basis and let $A$ be the matrix of $T$. If its determinant were zero, a nonzero rational kernel vector could be multiplied by a common denominator to give a nonzero integral kernel vector. Smith normal form over $\mathbb Z$ gives unimodular matrices $U,V$ with $UAV=\operatorname{diag}(d_1,\ldots,d_n)$. All $d_i$ are nonzero by the determinant. Right multiplication by $V$ changes the source basis and preserves the image. Left multiplication by $U$ carries the image isomorphically onto the diagonal lattice and induces an isomorphism of quotients. The diagonal quotient is the product of the cyclic groups $\mathbb Z/d_i\mathbb Z$. Division with remainder gives $|d_i|$ choices in coordinate $i$. Their product is $|\det A|$ because both basis changes have determinant $\pm1$. The empty product gives the singleton when $n=0$. The pinned implementation uses the equivalent Smith bases of the full-rank submodule: for an isomorphism onto the image, changing the isomorphism multiplies the determinant by a unit. $\square$ [Mathlib, `Submodule.natAbs_det_equiv`, lines 35–80](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/FreeModule/Finite/CardQuotient.lean#L35-L80)

**Proposition (finite ideals and divisibility). [Lean, read]** Let $S$ be any commutative domain, unital and nonzero, with a finite free additive $\mathbb Z$-module. For every $x\in S$,
$$
 N(xS)=|d(x)|,\qquad d(x)=0\ \Longleftrightarrow\ x=0.
$$
For every ideal $I\subseteq S$, the quotient $S/I$ is finite exactly when $I\ne0$, and $N(I)=1$ exactly when $I=S$. For all ideals $J\subseteq I$, $N(I)\mid N(J)$ in $\mathbb N$. For every $x\in I$, $N(I)$, viewed in $\mathbb Z$, divides $d(x)$.

*Proof.* If $x\ne0$, multiplication is injective because $S$ is a domain, and its image is $xS$. Apply the lemma. If $x=0$, its determinant is zero because the rank is positive, and the quotient is $S$, infinite since $\mathbb Z$ embeds. This also proves the determinant's vanishing criterion. For $I\ne0$, choose $0\ne x\in I$. The quotient map $S/xS\twoheadrightarrow S/I$ is defined since $xS\subseteq I$. Its source is finite, and its target contains the zero class. Thus $N(I)>0$. The zero ideal has infinite quotient, and the unit ideal has a singleton quotient. Conversely, a singleton quotient says that every element belongs to $I$.

For $J\subseteq I$ with $J\ne0$, the projection $S/J\twoheadrightarrow S/I$ has kernel $I/J$. Each fibre is a coset of the kernel in the additive group, so $N(J)=N(I)\#(I/J)$. For $J=0$, $N(J)=0$, a multiple of every natural number, including zero. Take $J=xS$ and use the principal formula. Passing from $|d(x)|$ to $d(x)$ changes at most its sign and hence preserves divisibility in $\mathbb Z$. $\square$

**Reading the pinned proof. [Lean, read]** The Mathlib declaration `Ideal.absNorm` assumes `CommRing S`, `IsDedekindDomain S` and `Module.Free ℤ S`. It bundles multiplicativity (read in [§17.4.23](#17423-multiplicativity-of-the-absolute-ideal-norm)) and takes its value from the additive subgroup index. The finite-quotient and inclusion-divisibility declarations in the first two rows below have these same ambient hypotheses. From line 273 there is the additional `Module.Finite ℤ S` hypothesis. For $S=\mathcal O_K$, the number-field instances supply the Dedekind property and freeness, and the Noetherian $\mathbb Z$-module instance gives finite generation. Multiplicativity of the bundled map is used as an existing interface. The independent proof above uses additive fibres for divisibility.

| Declaration | Quantifiers and operation in the pinned body |
|---|---|
| `absNorm_ne_zero_iff`, 228–230 | For every ideal $I$, $N(I)\ne0$ iff `Finite (S ⧸ I)`. The forward direction uses `Nat.finite_of_card_ne_zero`. The reverse uses the finite-index instance and its nonzero-index field. |
| `absNorm_dvd_absNorm_of_le`, 232–233 | For arbitrary ideals $J\le I$, ideal divisibility is $I\mid J$, by Dedekind ideal theory. Mapping through the bundled norm gives $N(I)\mid N(J)$. |
| `absNorm_span_singleton`, 299–309 | For every $x\in S$, $N(xS)=|d(x)|$. The zero case uses the zero-norm convention and determinant of zero. For $x\ne0$, the basis of $xS$ is the image of the chosen basis under multiplication. Its basis equivalence followed by inclusion agrees with $m_x$ on every basis element. |
| `absNorm_dvd_norm_of_mem`, 314–317 | For every $I$ and $x$, membership $x\in I$ gives divisibility in $\mathbb Z$. Rewrite using the principal formula and divisibility of the natural absolute value, then use $xS\le I$. |
| `absNorm_eq_zero_iff`, 328–338 | For every ideal $I$, $N(I)=0$ iff $I=0$. For $x\in I$, $N(I)=0$ forces $0\mid N(xS)$, so $d(x)=0$. `Algebra.norm_eq_zero_iff` identifies a nonzero determinant-kernel vector with a nonzero element killed by $x$, which forces $x=0$. The converse is the zero ideal formula. |

The finite-index conversion is general cardinal arithmetic. An infinite type has natural cardinal zero, whereas a finite nonempty type has positive natural cardinal. The additive quotient is nonempty because it contains the class of zero. The use of a finite free module comes earlier, in producing the determinant and ruling out a zero determinant for nonzero $x$. [Pinned Mathlib, `AbsNorm.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Ideal/Norm/AbsNorm.lean)

**Consumer contract. [Lean, read]** In `NonemptyRayDataOfNeZero.lean:68–115`, take any number field $K$ and natural $M\ne0$, and let $\mathfrak m=M\mathcal O_K$.

| Stage | Premises and result |
|---|---|
| Lines 70–74 | Characteristic zero transports $M\ne0$ to $\mathcal O_K$. The singleton ideal is nonzero. `absNorm_eq_zero_iff` and `absNorm_ne_zero_iff` turn this into `Finite (𝓞 K ⧸ 𝔪)`. In an integral basis multiplication by $M$ is $MI_n$, so the coordinate has exactly $M^n$ values. |
| Lines 75–93 | Each $J$ is nonzero and coprime to $\mathfrak m$. Inherited ordinary-class and principal-generator supplies give a chosen complement for each ordinary class and a generator $\alpha_J$ of the product. Record $(\operatorname{icl}J,\overline{\alpha_J})$ in the product of the finite ordinary class group and the residue ring. |
| Lines 94–115 | Equality of the two coordinates implies ray equivalence by the inherited inverse-residue and cancellation argument. Choosing a representative of each ray class therefore gives an injection into the product. Generator choices can affect the coordinates. The map on the ray quotient is built by choosing representatives. |

The domain of this construction contains the ray class of the unit ideal for every $M$. For $M=1$ the residue ring is a singleton, so that coordinate adds no information. For $M=0$ the residue ring is $\mathcal O_K$ and is infinite, so line 74 cannot supply this coordinate as finite. The condition of coprimality to the zero ideal forces $J=S$, so the particular ray quotient in the archive at $M=0$ is itself a singleton by a different argument. [A2 source record](../sources/SOURCES.md#p13-finite-ideal-quotients-and-the-absolute-norm)

**Remarks (where Dedekindness stops and downstream wiring). [Expository]** For an infinite field $k$, $k[t]$ is a PID and hence a Dedekind domain, but $k[t]/(t)\cong k$ by evaluation at zero. This is a nonzero proper ideal with infinite quotient. The finite free integral lattice in the proposition is the source of a finite product of finite cyclic quotients. Milne defines the classical numerical norm for nonzero ideals and relates it to ideal norm in Proposition 4.2, pp. 69–70. The zero-ideal value used here extends that convention for the formal natural cardinal.

In the ray-class chain of [§§17.4.10–16](#17410-the-exceptional-zero-in-the-trivial-ray-class-interval), `ExistsLFamRay.lean:21–63,81` uses `RayCl.finite_quot` (via `RayData.fin`) together with `absNorm_eq_zero_iff`, `absNorm_eq_one_iff` and `absNorm_span_singleton` to supply `a_zero`, `a_one`, `a_one_ne` and $N((M))=M^2$ in `card_ray_le`. In [§§17.4.17–18](#17417-small-ideal-representatives-and-short-bases-at-a-fixed-modulus), the basis-change index `natAbs_det_basis_change` identifies lattice covolume scaling with $NA$ and principal generator norms with $|N_{K/\mathbb Q}(\alpha)|$. **Review status:** author-level proofs and local R3 `[Lean, read]`, with affirmative same-source preliminary review (`11251609`, four core claims; does not substitute for independent cross-source review) and exact finite computation certificates; generic Smith normal form and integral-closure freeness supplies remain `[Lean]`, and independent cross-source review and local Lean kernel replay remain `[Open]`. [Milne, *Algebraic Number Theory*, §4 and Proposition 4.2](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

### 17.4.23 Multiplicativity of the absolute ideal norm

**Motivation.** A ray-class count ([§17.4.15](#17415-ray-class-size-and-theta-counts-at-a-fixed-modulus)) converts a generator $z$ of an ideal product $(z)=IB$ to an ideal of norm $N(I)=|N_{K/\mathbb Q}(z)|/N(B)$. [Section 17.4.22](#17422-finite-ideal-quotients-and-the-absolute-norm) supplies the principal-ideal numerator. The denominator enters because ideal norms multiply even when the factors have no generators.

**Example 1 (the square of a nonprincipal prime). [Expository]** Put $s=\sqrt{-5}$ and $R=\mathbb Z[s]=\mathcal O_{\mathbb Q(s)}$. For $P=(2,1+s)$, evaluation at $-1$ modulo two gives $R/P=\mathbb F_2$. Its kernel is $P$ by the identity $a+bs=(a-b)+b(1+s)$. A generator would require $a^2+5b^2=2$ by the principal formula, impossible since $b=0$ would make two a square and $|b|\ge1$ gives at least five.

The generators of $P^2$ are $4$, $2+2s$ and $-4+2s$. All lie in $(2)$, and the second minus the third minus the first gives $2$. Thus $P^2=(2)$, and
$$
 R/P^2\simeq\mathbb F_2[u]/(u^2),\qquad u=1+s\bmod 2.
$$
The four classes are $0,1,u,1+u$. In $0\subset P/P^2\subset R/P^2$, the first layer is $\{0,u\}$, identified with $R/P$ by multiplication by $1+s$. The second layer is $R/P$ via $u\mapsto0$. This gives $N(P^2)=4=2^2$.

**Example 2 (two distinct nonprincipal primes). [Expository]** Keep $P$ and let $Q=(3,1+s)$. Evaluation at $-1$ modulo three gives $R/Q=\mathbb F_3$ by the same kernel calculation. A generator would require $a^2+5b^2=3$, impossible by the same two cases. Since $3-2=1$, $P+Q=R$. The product is generated by $6,2(1+s),3(1+s),(1+s)^2$. They are all multiples of $1+s$, since $6=(1+s)(1-s)$, and subtraction gives $1+s$ itself. Thus $PQ=(1+s)$, and evaluation at $-1$ modulo six gives $R/PQ\simeq\mathbb Z/6\mathbb Z$ with label $a-b$. CRT reduces this label modulo two and three, with inverse $(r,t)\mapsto3r+4t\bmod 6$. In $0\subset P/PQ\subset R/PQ$, the first layer is $\{0,2,4\}$, isomorphic to $R/Q$ by multiplication by $2$, and the second layer is $R/P$ by parity. The filtration through $Q/PQ=\{0,3\}$ has first layer $R/P$ by multiplication by $3$ and second layer $R/Q$ by reduction modulo three. Hence $N(PQ)=6=2\cdot3$. [Milne, Example 2.41, p. 39, and Proposition 4.2, pp. 69–70](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Definitions.** For an integral ideal $I$ of a nonzero commutative unital domain $S$, let $N(I)$ be the natural cardinality of $S/I$, with value zero for infinite quotients. Write $P^0=S$. In a Dedekind domain, for $I\ne0$ let $v_P(I)$ denote the exponent of the nonzero prime $P$ in the unique factorization of $I$. Its support is finite and is empty for $I=S$. We use unique factorization and the criterion $I\mid J$ iff $J\subseteq I$ from Dedekind ideal theory. We use finite index and the principal determinant formula from [§17.4.22](#17422-finite-ideal-quotients-and-the-absolute-norm). [Milne, Theorem 3.7, p. 49, and Corollary 3.13 with Remark, p. 51](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Lemma (the successive residue-space dimension). [Lean, read]** Let $S$ be a Dedekind domain, $P\ne0$ a prime ideal and $k\ge0$ an integer. The set $P^k\setminus P^{k+1}$ is nonempty. For every $a$ in that set, multiplication by $a$ gives an $S/P$-linear isomorphism $S/P\to P^k/P^{k+1}$.

*Proof.* Factorization and reverse inclusion give strict containment and show that any intervening ideal has only the prime $P$ as a possible factor with exponent between $k$ and $k+1$. Since $(a)+P^{k+1}$ lies in this interval and strictly contains $P^{k+1}$, it equals $P^k$. Thus every $c\in P^k$ is $ad+e$ for some $e\in P^{k+1}$. The target is annihilated by $P$, and $S/P$ is a field because $P$ is nonzero and prime in a Dedekind domain. The map is linear and well defined since $aP\subseteq P^{k+1}$. If $ad\in P^{k+1}$ and $d\ne0$, the product $(a)(d)$ has $P$-exponent at least $k+1$, whereas $(a)$ has exponent exactly $k$. Thus $d\in P$. The zero coefficient also belongs to $P$. This proves injectivity, and the decomposition proves surjectivity. $\square$

**Proposition (product of integral ideals). [Lean, read]** For every Dedekind domain $S$ free over $\mathbb Z$ and every pair of integral ideals $I,J$,
$$
 N(IJ)=N(I)N(J),\qquad N(0)=0,\qquad N(S)=1.
$$
For every nonzero ideal, $N(I)=\prod_{P\in\operatorname{supp}(I)}N(P)^{v_P(I)}$. If the free rank is finite, all nonzero ideal norms are positive.

*Proof.* The unit quotient is a singleton and the zero quotient is infinite since $S$ is nonzero and free over $\mathbb Z$. This gives multiplicativity when either factor is zero. For every nonzero prime $P$ the surjection $S/P^{k+1}\to S/P^k$ has kernel $P^k/P^{k+1}$. Counting its fibres by the lemma gives $N(P^{k+1})=N(P)N(P^k)$. If the base or kernel is infinite, the total space is infinite by surjectivity or by inclusion of the kernel. Thus the equality holds also for natural cardinality. Starting at $P^0=S$ gives the power rule.

If $U+V=S$, write $1=u+v$ with $u\in U$, $v\in V$. Every $z\in U\cap V$ is $zu+zv\in UV$. The quotient map $S/UV\to S/U\times S/V$ has trivial kernel and $(r+U,t+V)$ has lift $rv+tu$. Taking natural cardinalities gives the product rule for comaximal ideals. For nonzero $I,J$, pad the exponents by zero over the union of their supports. A prime power and the product of powers of the other primes have no common nonunit divisor by unique factorization. Their sum divides both by reverse inclusion, so they are comaximal. Repeated CRT gives the prime-support norm formula, and $v_P(IJ)=v_P(I)+v_P(J)$ gives multiplicativity. The unit ideal has the empty product, and positivity at finite rank is inherited from [§17.4.22](#17422-finite-ideal-quotients-and-the-absolute-norm). $\square$ [Milne, Proposition 4.2, pp. 69–70](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Reading the production proof. [Lean, read]** In Anne Baanen and Alex J. Best's pinned `AbsNorm.lean`, the product proof precedes the principal determinant formulas.

| Lines | Operation |
|---|---|
| 93–97 | `cardQuot_mul_of_coprime` rewrites the three quotient indices as natural cardinalities. The CRT equivalence identifies the quotient by the product with the two coordinate quotients. The equivalence uses product equals intersection and the finite CRT specialized to two indices. `Nat.card_prod` supplies the count. |
| 102–149 | The forward congruence lemma multiplies a coefficient difference in $P$ by $a\in P^k$. Existence rewrites $P^k$ as $(a)+P^{k+1}$ by the strict interval lemma. For uniqueness, the proof subtracts the two error terms and tests divisibility of the product of principal ideals. `prime_pow_succ_dvd_mul` forces $P^{k+1}$ to divide $(a)$ or $P$ to divide the principal ideal of the coefficient difference. The hypothesis on $a$ excludes the first. |
| 152–182 | `cardQuot_pow_of_prime` counts the kernel as the image of $P^k$ in $S/P^{k+1}$. After choosing a representative $c$ and a decomposition $c=ad+e$ for every element of the image, it sends the image element to $d+P$. Equal coefficients give equal image elements by forward congruence. For surjectivity, use the image of $ad$ and uniqueness to recover the prescribed coefficient class. Lean builds this inverse direction as an equivalence of types. The third isomorphism theorem identifies the quotient by the image with $S/P^k$. |
| 187–198 | `cardQuot_mul` invokes `multiplicative_of_coprime` with the zero value, the unit multiplication rule, the prime-power rule, and the coprime rule. Infinitude comes from a free integral basis. A relatively prime pair has unit ideal sum since that sum divides both. The generic theorem treats zero factors and a formal $f(1)=0$ branch first, then extracts normalized factors up to units and pads the two exponent lists over their union. A common prime divisor of an inserted power and the remaining product would divide two distinct normalized primes. The finite induction splits off that power and uses `pow_add`. |
| 201–208 | `Ideal.absNorm : Ideal S →*₀ ℕ` records the multiplication result as `map_mul'` and supplies its unit and zero fields. |

The ideal unique-factorization instance uses well-foundedness of strict reverse inclusion and the conversion from irreducible to maximal to prime. The ideal inverse used in reverse-inclusion divisibility is inherited from [§§17.4.20–21](#17420-from-the-identity-ideal-class-to-ray-multipliers). [Pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Ideal/Norm/AbsNorm.lean#L93-L208)

**Consumer contract. [Lean, read]** For every $J\subseteq I$, `AbsNorm.lean:232–233` uses `Ideal.dvd_iff_le` to supply $J=IC$. Generic `map_dvd` sends the witness $C$ to $N(C)$ via `map_mul`, including for zero ideals. The numerical inequality from divisibility requires a positive dividend.

Take the data in `RayClassIdealCountEqNcardShiftedBinaryForm.lean:183–343`. The number field has degree two, with $x^2=-d$, $d\ge100$ prime and $d\equiv3\pmod4$. For any natural $M\ge3$, supplied `RayData K M` and label $g$, the proof selects a nonzero integral representative $B$ of the inverse ray label, coprime to $\mathfrak m=(M)$. Write $N_r=N(B)>0$.

| Lines | Premises and output |
|---|---|
| 190–193, 213–241 | $N(\mathfrak m)=M^2$ and $\mathfrak m B\ne0$ give the basis and its determinant-area comparison. `map_mul` gives area $M^2N_r\sqrt d/2$. |
| 260–283 | A nonzero short vector is represented by $y\in\mathfrak m B$. Apply norm divisibility to $(y)\subseteq\mathfrak m B$. Positivity of $N((y))$ permits `Nat.le_of_dvd`, and `map_mul` gives $M^2N_r\le|\phi(y)|^2$. |
| 284–343 | The coordinate equivalence $\Phi$ supplies $(z)=(\Phi v)B$ for each $v\in\mathbb Z^2$. Principal norm comparison and `map_mul` give $q(v)=|\phi(z)|^2/N_r=N(\Phi v)$. The identity identifies the norm-$n$ and form-$n$ fibres, and injectivity preserves their cardinality. |

The host assumptions occur for $d=103$, $K=\mathbb Q(\sqrt{-103})$ and $M=3$, with canonical ray data supplied by [§17.4.19](#17419-the-integral-model-and-canonical-raydata). The integer $103$ is prime by testing $2,3,5,7$, the primes below its square root. The carrier of the count is nonempty via $\Phi(0,0)$. Individual fibres can be empty, and the norm-zero fibre is empty by coprimality to the proper modulus. Separately, `NonemptyRayDataOfNeZero.lean:68–74` takes any number field and $M\ne0$ and directly consumes the norm nonvanishing and finite-quotient equivalences inherited from [§17.4.22](#17422-finite-ideal-quotients-and-the-absolute-norm); it reaches the multiplication proof through the divisibility used in `AbsNorm.lean:333–336`. In [§17.4.16](#17416-the-ideal-level-weight-lamray-its-convolution-and-the-real-character-square), `FiniteIdealsIn.lean:20–134` (`aRay_mul_log`) and `ConvRealChar.lean:19–416` (`conv_real_char`) likewise consume `map_mul` to factor $n=uv$ across divisor pairs and $n^2=(NI)^2$ on squared ideals, while [§§17.4.17–18](#17417-small-ideal-representatives-and-short-bases-at-a-fixed-modulus) cancel $NA>0$ from $N((\alpha))=NJ\cdot NA$. [A2 source record](../sources/SOURCES.md#p13-multiplicativity-of-the-absolute-ideal-norm)

**Remarks. [Expository]** For any nonzero fractional ideal $F$ of $\mathcal O_K$, choose $0\ne b\in\mathcal O_K$ with $bF$ integral. Define $N(F)=N(bF)/N((b))\in\mathbb Q_{>0}$. For another denominator $c$, the identities $N((c))N(bF)=N(bcF)=N((b))N(cF)$ prove independence. For denominators $b,c$ of $F,G$ respectively, $(bc)FG=(bF)(cG)$ is integral and $N((bc))=N((b))N((c))$. Dividing these two product identities proves multiplicativity. The case $b=1$ gives agreement on integral ideals. Multiplication by $(b)$ forces this ratio for any group homomorphism extending the integral norms, so the extension is unique. For $F=(x)$ with $x\in K^\times$, the inherited principal formula and field norm multiplicativity give $N(F)=|N_{K/\mathbb Q}(x)|$. For example, $N(P^{-1})=1/2$ in Example 1. A zero value may be adjoined with codomain $\mathbb Q_{\ge0}$. The bundled `Ideal.absNorm` itself is a map on integral ideals with values in $\mathbb N$. [Milne, §3, “The ideal class group”, pp. 52–54, and Proposition 4.2, pp. 69–70](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Failure without Dedekindness. [Expository]** Let $A=\mathbb Z[t]$ with $t=2i$ and $\mathfrak p=(2,t)$. The element $i=t/2$ is integral over $A$ and belongs to its fraction field. The basis $(1,t)$ shows $i\notin A$. Here $A/\mathfrak p=\mathbb F_2$. The square is generated by $4,2t,t^2=-4$, so it is exactly the lattice $4\mathbb Z+2t\mathbb Z$, stable under multiplication by $t$. The quotient is $(\mathbb Z/4\mathbb Z)[T]/(2T,T^2)$ via $T\mapsto t$, with independent labels modulo four and modulo two. In $0\subset\mathfrak p/\mathfrak p^2\subset A/\mathfrak p^2$ the first layer has basis $2,t$ over $\mathbb F_2$, and the second layer is $\mathbb F_2$. Thus the index is $8$ instead of $2^2$, even with a finite free additive lattice. **Review status:** author-level proofs and local R3 `[Lean, read]`, affirmed by independent cross-source audit (`11251703`, C1–C5), with exact finite computation certificates; generic UFM factor-normalization helpers remain `[Lean]` and local Lean kernel replay remains `[Open]`.

### 17.4.24 Prime-ideal norm fibres and the cost of removing higher residue degrees

A ray-class count can include a prime ideal whose norm is $9$. Such an ideal contributes one to the ideal count and zero to the count of rational primes in the interval. The rational prime $5$ poses a different problem because two prime ideals can have that norm. We will pay for the first discrepancy at the upper endpoint and for the second when we project the remaining ideals to their norms.

**Worked examples in the Gaussian integers. [Expository]** Take $K=\mathbb Q(i)$ and $\mathcal O=\mathbb Z[i]$. Compute the quotients using $\mathcal O=\mathbb Z[T]/(T^2+1)$, with $T$ mapping to $i$.

1. **Split, at $5$.** The roots $2,-2$ of $T^2+1$ in $\mathbb F_5$ are distinct. The two maps $a+bi\mapsto a\pm2b$ onto $\mathbb F_5$ have kernels $P_+=(5,i-2)=(2-i)$ and $P_-=(5,i+2)=(2+i)$. The principal generators have index $2^2+1^2=5$ by the determinant of multiplication on $1,i$. Since $(2-i)(2+i)=5$, we have $(5)=P_+P_-$. Each prime has norm $5$ and contracts to $(5)$ in $\mathbb Z$. The ideal $(5)$ has index $25$.
2. **Inert, at $3$.** The only squares modulo $3$ are $0$ and $1$. Thus $\mathcal O/(3)=\mathbb F_3[T]/(T^2+1)$ is a field with $9$ elements. The sole prime above $3$ is $(3)$, with contraction $(3)$ and norm $9$. It enters the count at $X=9$.
3. **Ramified, at $2$.** The reduction is $(T+1)^2$. It gives one prime $P=(2,i+1)=(1+i)$ with norm $2$, contraction $(2)$, and $P^2=(2)$ because $(1+i)^2=2i$. The quotient by $(2)$ has $4$ elements and contains the nonzero square-zero class of $1+i$. The norm-$2$ prime belongs to the degree-one count.

For example, $(30)=P^2(3)P_+P_-$ has four distinct prime ideal divisors. Their norm product is $2\cdot9\cdot5\cdot5=450$ and divides $N((30))=900$. The norm of the repeated factor $P$ enters the product of distinct divisors just once. The same three rational primes illustrate the classical factorization rules. [Milne, *Algebraic Number Theory*, v3.08, Example 2.41, p. 39 and §3, p. 59](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Definitions and inputs.** For a number field $K$ of degree $m$, put $\mathcal O=\mathcal O_K$ and $NI=\#(\mathcal O/I)$ for a nonzero integral ideal $I$. All prime ideals below are nonzero and proper. They form the archive's `HeightOneSpectrum` of $\mathcal O$. Write $(a)=a\mathcal O$. Ideal divisibility $I\mid J$ means $J=IL$ for an integral ideal $L$, equivalently $J\subseteq I$ for nonzero ideals in this Dedekind domain ([§§17.4.20–21](#17420-from-the-identity-ideal-class-to-ray-multipliers)). We use unique ideal factorization, $\mathbb Z$-freeness of rank $m$ ([§17.4.22](#17422-finite-ideal-quotients-and-the-absolute-norm)), and multiplicativity of $N$ ([§17.4.23](#17423-multiplicativity-of-the-absolute-ideal-norm)). In particular $N((p))=p^m$ for positive rational primes $p$. The logarithm is natural. For negative real arguments use the Lean convention $\sqrt X=0$.

**Lemma (the rational prime below a prime ideal).** For every number field and every nonzero prime ideal $P$, there is exactly one positive rational prime $p$ with $p\in P$. Its contraction is $P\cap\mathbb Z=p\mathbb Z$, and $NP=p^f$ for some $1\le f\le m$. The existence proof is `[Lean, read]`. Uniqueness and the residue-field identification are the accompanying elementary deductions `[Expository]`.

*Proof.* The quotient $\mathcal O/P$ has finite additive group of order $NP>1$, so the image of $NP\cdot1$ is zero and $NP\in P$. More generally, given a nonzero natural number $n$ in a proper prime ideal of a commutative ring, we have $n\ne1$. Factor $n=\ell b$ with $\ell$ its least prime factor. Either $\ell$ belongs to the ideal or $b$ does. In the latter case $0<b<n$, so strong induction gives a prime in the ideal. The archive runs this induction on $n=NP$. If two different positive primes belonged to $P$, their integer Bézout relation would put $1$ in $P$. Since $p\mathbb Z$ is maximal and $P$ is proper, the contraction is exactly $p\mathbb Z$. The quotient $\mathcal O/P$ is a field and a nonzero quotient of the $m$-dimensional $\mathbb F_p$-space $\mathcal O/(p)$. Its dimension $f$ is the residue degree. The same norm divisibility follows from $P\mid(p)$ and multiplicativity. $\square$

**Lemma (a product of distinct prime divisors). [Lean, read]** For every nonzero integral ideal $I$ and finite set $S$ of distinct prime ideals dividing $I$, the product $\prod_{P\in S}NP$ divides $NI$.

*Proof.* The distinct nonzero primes are maximal and pairwise comaximal. Each appears at least once in the factorization of $I$, so their product divides $I$. Applying the multiplicative norm proves the claim. The empty product has norm one. The pinned proof uses the pairwise-comaximal product divisibility lemma. $\square$

**Proposition (quadratic fibres and the divisor budget). [Lean, read]** Assume $m=2$ for the first three claims.

1. If $NP$ is composite, $P=(p)$ and $NP=p^2$, where $p$ is the rational prime below $P$. Whenever $(p)$ is prime, its norm is composite.
2. For every positive rational prime $p$, $\#\{P:NP=p\}\le2$.
3. For every real $X$ the set of primes of norm at most $X$ is finite, and
   $$
   \#\{P:NP\le X,\ NP\text{ composite}\}\le\sqrt X.
   $$
4. In every degree, for every nonzero integral ideal $I$, its number $\omega(I)$ of distinct prime ideal divisors satisfies
   $$
   \omega(I)\le\frac{\log NI}{\log2}\le 3\log(4NI).
   $$

*Proof.* The degree bound leaves $f=1$ or $2$. If $NP$ is composite, $NP=p^2$ and there is a surjection $\mathcal O/(p)\to\mathcal O/P$ between rings of the same finite cardinality. Its kernel vanishes, so $P=(p)$. In the pinned proof write $(p)=PJ$, cancel the factor $p^2$ in $p^2=NP\cdot NJ$ and use $NJ=1$ to obtain $J=\mathcal O$.

For finiteness in any degree, use [§17.4.27](#17427-finitely-many-ideals-of-fixed-or-bounded-absolute-norm). In brief, if $NI=n\ge1$, the finite additive group of order $n$ is killed by $n$, so $(n)\subseteq I$. The ideals of this norm are drawn from the finitely many additive subgroups of $\mathcal O/(n)$. There are only finitely many positive integers $n\le X$. For the norm-$p$ fibre, every member divides $(p)$ by $NP\in P$. If there are $k$ distinct members, then $p^k\mid N((p))=p^2$ by the product lemma, so $k\le2$. For composite norms the map $P\mapsto \sqrt{NP}=p$ is injective because $P=(p)$. At $X\ge4$, the values lie in $\{1,\ldots,\lfloor\sqrt X\rfloor\}$. At $X<4$ the composite-norm set is empty. In particular the entire prime set is empty for $X<2$, and the square-root bound at negative $X$ reads $0\le0$.

Finally $I$ has finite prime support by unique factorization. Take that support in the product lemma. Since each $NP\ge2$ and the positive integer product divides $NI$, we have $2^{\omega(I)}\le NI$. Take logs and use $\log2=\int_1^2dt/t\ge1/2$ and $NI\ge1$ to get the stated weaker bound with factor $3$ (the sharper $\log NI/\log 2$ bound is an elementary deduction `[Expository]`). For the unit ideal $NI=1$, the support is empty and the first bound is equality. The archive first relaxes the right side of the power bound to $4NI$ and then takes logs. $\square$

**Which cases are possible? [Expository]** Write $(p)=\prod_jP_j^{e_j}$. Every $P_j$ lies over $p$ and all primes over $p$ occur. Norm multiplicativity gives $\sum_j e_j f_j=2$. The three mutually exclusive cases are a single $(e,f)=(1,2)$, two copies of $(1,1)$, or a single $(2,1)$. Thus the norm-$p$ fibre has size $0,2,1$ in the inert, split and ramified cases respectively. The last case contributes one prime to the degree-one count. The archive exports the three counting bounds together (`GlobalTheory.T.prime_ideals_counting_bounds`) for totally complex $K$ of degree two, with $X\ge1$ in the finite-set and square-root pair. Total complexity is used by the analytic consumer. The individual counting proofs work for real quadratic fields as well. [Milne, Theorem 3.34, pp. 59–60](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**What fails without degree two? [Expository]** Let $K=\mathbb Q(\zeta_{31})$, a totally complex number field of degree $30$ with $\mathcal O=\mathbb Z[\zeta_{31}]$. Its cyclotomic polynomial is $\Phi_{31}(T)=1+T+\cdots+T^{30}$. In characteristic $2$, its roots are the nontrivial $31$st roots of unity, all simple because $T^{31}-1$ is separable. Each has order $31$ and has Frobenius orbit length five: successive powers of $2$ modulo $31$ are $2,4,8,16,1$. Hence there are six irreducible factors $g$ of degree five. The primes $(2,g(\zeta_{31}))$ have norm $32$ and are distinct. Each strictly contains $(2)$, whose norm is $2^{30}$. At $X=32$ there are at least six composite-norm primes, and $6>\sqrt{32}$. At the rational prime $311$, the multiplicative group of $\mathbb F_{311}$ has order $310$. The thirty nontrivial $31$st roots in this field give thirty distinct linear factors and hence thirty primes of norm $311$. Trial division by $2,3,5,7,11,13,17$ proves $311$ prime. The contraction and logarithmic divisor lemmas still apply in this field. [Milne, Theorems 3.41 and 6.4, pp. 62–63 and 99](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**The interval calculation that uses the bounds. [Lean, read]** Take the imaginary quadratic field of discriminant $-d$, with $d\ge100$ prime and $d\equiv3\bmod4$, and $\mathfrak q=(M)$ with **$M\ge1$** (the modulus ideal is nonzero even at $M=1$). Put $B=4dM^2$ and $G=\operatorname{rayNo}(\mathfrak q)$. The supplied ray-class number bounds `[Lean]` give $1\le G\le h_K N\mathfrak q\le B$. Use the archive's set $R(Y)=\operatorname{rayPrimes}(\mathfrak q,Y)$ of height-one primes coprime to $\mathfrak q$ in the trivial finite ray class with norm at most $Y$. Its two disjoint subsets have cardinalities $\pi_1(Y)$ for prime norms and $\pi_2(Y)$ for composite norms. The analytic premise `QuadraticHeckeZeroEstimates` `[Lean]` fixes positive constants $c_2,c_3,C_A,c_S$ and, for each totally complex quadratic field and nonzero modulus $\mathfrak q$, supplies $\mathcal Q,\beta\in\mathbb R$, $\theta\in\{0,1\}$ and a set $S\subseteq D(\mathfrak q)$ of primes dividing $\mathfrak q$, with $4|\operatorname{disc}K|\le\mathcal Q\le 4|\operatorname{disc}K|N\mathfrak q\le B$, exceptional bounds $1-1/(8\log\mathcal Q)<\beta$ and $c_S/(\mathcal Q^2\log\mathcal Q)\le 1-\beta$ when $\theta=1$, and cumulative relative error at most $C_A(e^{-c_3\log Y/\log\mathcal Q}+e^{-\sqrt{c_3\log Y/2}})\le\rho(Y)$ against $E(Y)=\operatorname{Li}(Y)-\theta\operatorname{Li}(Y^\beta)$ for $Y\ge\mathcal Q^{c_2}$ (where $c_r=\min(c_3,\sqrt{c_3/2})$ and $\rho(Y)=C_A(e^{-c_r\log Y/\log B}+e^{-c_r\sqrt{\log Y}})$). Put $\eta(Y)=\#\{P\in S:NP\le Y\}$. The three contributions to the analytic cumulative count are $\pi_1(Y),\pi_2(Y),\eta(Y)$, with $S$ disjoint from $R(Y)$ by coprimality.

For $X'=X(1+h)$, $X\ge1$, $0<h\le1$, write $A(Y)=G(\pi_1(Y)+\pi_2(Y)+\eta(Y))$. The exact two-endpoint subtraction gives
$$
G(\pi_1(X')-\pi_1(X))\ge A(X')-A(X)-G\pi_2(X')-G\eta(X').
$$
The lower-endpoint corrections have positive signs. The arithmetic input pays $\pi_2(Y)\le\sqrt Y$ for $Y\ge1$ and $0\le\eta(Y)\le3\log B$ for every real $Y$, since $N\mathfrak q=M^2$ and $4M^2\le B$. In particular the combined upper-endpoint loss is bounded by $B\sqrt{2X}+3B\log B$. The archive's scalar proof (`GlobalBoundRefinements.lean:137–194`) takes the weaker input $2\sqrt Y$, writes $u=X^{1/12}$, and pays $3Bu^6$ for the first term using $X'\le2X$ and $\sqrt{2}\le3/2$. At $X\ge B^{60}$ and $B\ge4$ we have $u\ge B^5\ge1024$ and $3\log B\le3(B-1)\le u$, so the second term costs at most $Bu$. Under the consumer's additional scale condition $B^7\le hu^4$ (that is, $B^7\le hX^{1/3}$), these costs fit the allowance used in the proof:
$$
G\pi_2(X')+G\eta(X')\le4Bu^6
\le \frac{12}{100}\frac{hX}{2B^2\log X}.
$$
Indeed $800B^3\le hu^5$, since $u\ge800$ and $B^3\le B^7$, and $\log X=12\log u\le12u$. Multiplying the last desired inequality by $2B^2\log X$ reduces it to $8B^3u^6\log X\le(12/100)hu^{12}$, which follows from these two bounds.

For the projection step (`NormPrimesShortIntervalLower.lean:188–218`), every prime $P$ counted by $\pi_1(X')-\pi_1(X)$ has a supplied integral generator $\gamma\equiv1\bmod\mathfrak q$. If $\omega=(1+\sqrt{-d})/2$, write $\gamma=1+Ma+Mb\omega$. Its norm $p$ satisfies `NormOne`: for $C=Mb$ and $A_0=2(1+Ma)+C$,
$$
A_0^2+dC^2=4p,\qquad M\mid C,\qquad 2M\mid A_0-2-C.
$$
Thus the norm map takes the interval difference into the archive's `normPrimes d M X X'`, the rational primes with `NormOne` in $(\lfloor X\rfloor_+,\lfloor X'\rfloor_+]$ (which agrees with $(X,X']$ at integer values for $X\ge1$). Each image point has at most two preimages, so $\pi_1(X')-\pi_1(X)\le2\,\#\operatorname{normPrimes}(d,M,X,X')$. The factor two divides the conditional ideal-count lower bound when it is transferred to rational primes, yielding $(c/2)hB^{-6}X/\log X$ whenever $X\ge B^{C_0}$, $h\le1$, $\rho(X)\le h/100$ and $B^7\le hX^{1/3}$. For any fixed admissible $d,M$ and supplied positive constants, setting $h=1$ and taking $X$ sufficiently large sends $\rho(X)\to0$ and $X^{1/3}\to\infty$, so the asymptotic domain is nonempty.

For a pointwise instance of these maps take $d=103,M=3$. The polynomial $T^2-T+26$ is irreducible modulo both $3$ and $5$, since its discriminant is $2$ modulo each. The prime $(5)$ has norm $25$ and generator $-5\equiv1\bmod3$, so it lies in $\pi_2(25)$, while the prime $(3)$ of norm $9$ belongs to the possible modulus support $D(\mathfrak q)$. For degree one, $z=-11+6\omega$ has norm $991$ and $z\equiv1\bmod3$. Trial division by primes up to $31$ proves $991$ prime. Its conjugate also has these properties, and the two ideals are distinct: the residues of $\omega$ in their quotients are $11/6$ and $-5/6$ in $\mathbb F_{991}$, from the linear generators $-11+6\omega$ and $-5-6\omega$. Both are counted in the ideal interval $(990,991]$ and project to the single rational prime $991$ with witness $(A_0,C)=(-16,6)$. This computes the cardinality transfer on the actual ray sets at these endpoints.

**Weighted versus unweighted modulus and deweighting regimes. [Lean, read]** The archive contains two distinct routes to `normPrimes d M X (X(1+h))`, with different modulus hypotheses and different deweighting subtractions:

| Feature | Unweighted conditional prime-ideal route | Weighted `LFam` ray-class route |
|---|---|---|
| Entry declaration | `NormPrimes.normPrimes_short_interval` (`NormPrimesShortIntervalLower.lean:93–218`) | `Hk.normPrimes_short_interval_lower` (`NormPrimesImagQuadShortIntervalLowerBound.lean:98–148`) |
| Modulus condition | **$M\ge1$** (`(M)` is nonzero even at $M=1$, where $D(\mathfrak q)=\varnothing$ and $\eta(Y)=0$). | **$M\ge3$** (required by `ExistsLFamRay.lean:73` so the congruence unit group $U_{M\mathcal O_K,\varnothing}=\{1\}$ is trivial in the lattice-generator bijection of [§17.4.15](#17415-ray-class-size-and-theta-counts-at-a-fixed-modulus); `aRay_mul_log` and `conv_real_char` in [§17.4.16](#17416-the-ideal-level-weight-lamray-its-convolution-and-the-real-character-square) require $M\ge2$). |
| Scale regime and analytic input | Conditional on `QuadraticHeckeZeroEstimates`; polynomial scale $X\ge B^{C_0}$ ($C_0\ge60$), $\rho(X)\le h/100$, $B^7\le hX^{1/3}$, $h\le1$. | Unconditional over the constructed `LFam` chain of [§§17.4.10–16](#17410-the-exceptional-zero-in-the-trivial-ray-class-interval); subexponential scale $\log B\le c\sqrt{\log X}$, $e^{-c\sqrt{\log X}}\le h\le1$. |
| §17.4.24 producers called | Calls `GlobalTheory.T.prime_ideals_counting_bounds` (`FewPrimes.few_primes`) for all three bounds: $\pi_2(Y)\le\sqrt Y$, $\eta(Y)\le3\log B$, and prime-norm fibre size $\le2$. | Calls only `FewPrimes.exists_prime_mem` (`ExistsPrimeMemHeightOneSpectrum.target`) at `SumLamIdealLe.lean:23` inside `pow_prime_norm` to identify $p=\operatorname{minFac}(N(P^j))$ and $P\mid(p)$ for $\sum_g\lambda_g(n)\le2\Lambda(n)$. |
| Deweighting index and removed terms | Counts **prime ideals** in `rayPrimes 𝔮 Y`; removes composite-norm ($f=2$) prime ideals $\pi_2(X')$ and modulus prime divisors $\eta(X')$ at the upper endpoint. | Sums $\lambda(0,n)$ over **integer norms** $n\in(\lfloor X\rfloor_+,\lfloor Y\rfloor_+]$; removes composite integer indices via $2(\psi(Y)-\theta(Y))$ (`sum_lam_zero_le_card_normPrimes`, `:10–48`), which includes **higher powers $P^j$ ($j\ge2$) of degree-one primes** as well as even powers of inert primes. |

**How §§17.4.10–16 and §§17.4.25–26 depend on §§17.4.20–24. [Lean, read]**

1. *The ray-class $L$-family spine ([§§17.4.10–16](#17410-the-exceptional-zero-in-the-trivial-ray-class-interval)).* Sections 17.4.10–14 operate on an abstract `LFam` record and connect to §§17.4.20–24 through the single concrete family built in `ExistsLFamRay.lean:73–128` at $d\ge100$ prime, $d\equiv3\pmod4$, and $M\ge3$:
   - `ExistsLFamRay.lean:81` constructs `D := rayData K M hM0` ([§17.4.19](#17419-the-integral-model-and-canonical-raydata)), whose finiteness and group structure in `NonemptyRayDataOfNeZero.lean:55–139,199–202` consume the identity-class generator descent and two-multiplier cancellation of [§17.4.20](#17420-from-the-identity-ideal-class-to-ray-multipliers), the finite-module ideal-inversion step of [§17.4.21](#17421-finite-modules-and-the-integrality-step-in-ideal-inversion), and the finite-quotient / nonvanishing norm equivalences of [§17.4.22](#17422-finite-ideal-quotients-and-the-absolute-norm) (reaching [§17.4.23](#17423-multiplicativity-of-the-absolute-ideal-norm) via `AbsNorm.lean:333–336`); lines `21–63` of `ExistsLFamRay.lean` also use §17.4.22 for `a_zero`, `a_one`, `a_one_ne` and $N((M))=M^2$.
   - The count and theta producer `aRay_eq_ncard_qForm` ([§17.4.15](#17415-ray-class-size-and-theta-counts-at-a-fixed-modulus)) directly consumes norm multiplicativity and divisibility from [§17.4.23](#17423-multiplicativity-of-the-absolute-ideal-norm) to scale the lattice area $M^2N_r\sqrt d/2$, bound short vectors, and cancel $N_r=N(B)>0$ on every norm fibre.
   - In [§17.4.16](#17416-the-ideal-level-weight-lamray-its-convolution-and-the-real-character-square), `aRay_mul_log` and `conv_real_char` consume ideal cancellation ([§§17.4.20–21](#17420-from-the-identity-ideal-class-to-ray-multipliers)) and norm multiplicativity ([§17.4.23](#17423-multiplicativity-of-the-absolute-ideal-norm)), while `lamRay_props` (`SumLamIdealLe.lean:23,135–170`) consumes the rational-prime descent of §17.4.24 (`exists_prime_mem`) and two-multiplier left cancellation (§17.4.20). As tabulated above, the $\pi_2$, $\eta$ and prime-fibre bounds of `prime_ideals_counting_bounds` are not called by §§17.4.10–16, which instead deweight integer indices via $2(\psi-\theta)$ at $M\ge3$.
2. *Radial Gamma and polar Haar decomposition ([§§17.4.25–26](#17425-radial-haar-measure-and-the-gamma-factor-in-minkowski-volume)).* At the formal declaration level, §§17.4.25–26 (`EqHaar.lean`, `VolumeOfBalls.lean:50–125`, `HaarToSphere.lean:48–314`) prove measure-theoretic identities for additive Haar measures on finite-dimensional real normed spaces and make **zero calls** to §§17.4.20–24. Instead, the two modules meet in the Minkowski class-number supply of [§§17.4.17–18](#17417-small-ideal-representatives-and-short-bases-at-a-fixed-modulus) (`ConvexBody.lean:377–426,583–614`, `Discriminant/Basic.lean:146–193`, `ClassNumber.lean:77–98`): §§17.4.25–26 supply the analytic convex-body volume $2^{r_1}(\pi/2)^{r_2}B^n/n!$, whereas §§17.4.20–23 supply the algebraic inverse-class ideal $A\in C^{-1}$, its lattice index $NA>0$, and the cancellation of $NA$ from $N((\alpha))=NJ\cdot NA$ on $J=(\alpha)A^{-1}$, jointly yielding $h_K\le 4|D_K|$ and the ray-group size bound $|G|\le B=4dM^2$ used in both §17.4.15 and §17.4.24.

**Reading note.** The producers of §17.4.24 are `PrimeInHeightOneSpectrum.target` and `FewPrimes.few_primes` in the A2 archive (`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`; attribution follows Alpöge's announcement, p. 1 and note 1 `[Paper]`). The export is consumed at `src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormPrimesShortIntervalLower.lean:120,129–172,188–218`, with arithmetic allowances absorbed in `src/Formalism/GL3MeanSquares/HookFormulaTorsion/GlobalBoundRefinements.lean:137–194`. This section proves the arithmetic estimates and their transfer; the prime ideal theorem (`QuadraticHeckeZeroEstimates`) and scalar main-term estimates remain `[Lean]` premises. **Review status:** author-level proofs and local R3 `[Lean, read]`, with affirmative same-source preliminary review (`11261158`, R074, five core claims with weighted/unweighted modulus regimes separated; does not substitute for independent cross-source review) and 207 exact arithmetic assertions plus 22 archive member comparisons; independent cross-source review and local Lean kernel replay remain `[Open]`. [Pinned source map](../sources/SOURCES.md#p13-quadratic-prime-ideal-norm-fibres)

### 17.4.25 Radial Haar measure and the Gamma factor in Minkowski volume

The weighted Minkowski body uses the sum of the real moduli and twice the complex moduli. Its volume computation uses the equality of open and closed unit ball volumes and recovers that volume from an exponential integral. The real dimension determines the radial power, and the choice of Haar measure fixes the unit ball constant. [Source and consumer map](../sources/SOURCES.md#chapter-17-radial-haar-measure-and-the-gamma-factor)

**Example A (a cubic exponential on a line).** Give $\mathbb R$ the norm $\rho(x)=2|x|$ and the measure $3\,dx$. For $r>0$, the radius-$r$ ball is $(-r/2,r/2)$, of measure $3r$. The radial density is $3\,dr$ on $(0,\infty)$. With $p=3$ and $b=8$ the original integral is $6\int_0^\infty e^{-64x^3}\,dx$. Put $t=64x^3$, so $dx=t^{-2/3}\,dt/12$. Then

$$
6\int_0^\infty e^{-64x^3}\,dx
=\frac12\Gamma(1/3)
=\frac32\Gamma(4/3)
=3\cdot8^{-1/3}\Gamma(1+1/3).
$$

Reflection gives the factor $2$, the norm scale divides the unit ball length by $2$, and the measure multiplier is $3$. On the ordinary Lebesgue half-line at $b=1$, the substitution $t=x^3$ gives $\Gamma(1/3)/3=\Gamma(4/3)$, the value used by the real Mathlib declaration.

**Example B (one complex coordinate).** Give $\mathbb C$ the modulus and Haar measure $du\,dv$ for $z=u+iv$. Its real dimension is $2$. Slicing its unit disk gives $2\int_{-1}^1\sqrt{1-u^2}\,du=\pi$ by the substitution $u=\sin\theta$. A disk of radius $r$ has area $\pi r^2$, with radial density $2\pi r\,dr$. At $p=1$ and $b=2$, set $t=2r$ to obtain

$$
\int_{\mathbb C}e^{-2|z|}\,du\,dv
=2\pi\int_0^\infty r e^{-2r}\,dr
=\frac{2\pi}{4}\Gamma(2)
=\pi\,2^{-2}\Gamma(3)
=\frac{\pi}{2}.
$$

Here $\Gamma(2)=1$ and $\Gamma(3)=2$. The weighted radius $s=2r$ has density $(\pi/2)s\,ds$, and $2|z|\le B$ has area $\pi B^2/4$ for $B\ge0$. For comparison, at $p=1/2$ and $b=2$ the substitution $t=2\sqrt r$ gives $r\,dr=t^3\,dt/8$. The same Haar measure then gives $(\pi/4)\Gamma(4)=3\pi/2$, equal to $\pi\,2^{-4}\Gamma(5)$ since $\Gamma(4)=6$ and $\Gamma(5)=24$.

**Definition (the radius measure).** Let $E$ be a finite-dimensional real normed space, with $\rho(x)=\|x\|$, $d=\dim_{\mathbb R}E$, and nonzero additive Haar measure $\mu$ on its Borel sets. Put $c=\mu\{\rho<1\}$. Haar measure is positive on nonempty open sets and finite on compact sets, and the closed unit ball is compact. Thus $0<c<\infty$. Define the pushforward $\nu=\rho_*\mu$ on $[0,\infty)$ by $\nu(A)=\mu(\rho^{-1}(A))$ for Borel $A$.

**Lemma (balls and spheres).** If $d>0$, for every center $a\in E$ and $r\ge0$ the open and closed balls both have measure $cr^d$, and the sphere has measure zero. At negative radii all three sets are empty. The measure $\nu$ has density $dc\,r^{d-1}$ on $(0,\infty)$ and zero mass at the origin.

*Proof.* For $r>0$, dilation by $r$ carries each unit ball to its radius-$r$ version. It multiplies Haar volume by $|\det(r\,\mathrm{id}_E)|=r^d$, by transporting the measure to a linear real coordinate chart, using Haar uniqueness there, and applying the Lebesgue change of variables. For $0<s<1$ the closed ball of radius $s$ lies in the open unit ball. Writing $C$ for the closed unit ball measure gives $s^d C\le c\le C$. Taking $s\uparrow1$ proves $c=C$. At radius zero the open ball is empty, and the singleton in the closed ball has measure at most $cr^d$ for every $r>0$, tending to zero because $d>0$. Translation invariance supplies all centers. The sphere is the difference of the closed and open balls, whose common volume is finite.

For $t\ge0$ we have $\nu([0,t])=ct^d$. The claimed density has the same cumulative measure by integration. The two measures restrict to finite measures on each $[0,m]$, with $m$ a positive integer, and agree on the intersection-stable generating family of intervals $[0,t]$ there. Uniqueness of finite measures gives equality on each $[0,m]$, and exhaustion gives equality on $[0,\infty)$. Hence for every nonnegative Borel $F$,

$$
\int_E F(\rho(x))\,d\mu(x)=dc\int_0^\infty F(r)r^{d-1}\,dr
$$

as an equality of nonnegative integrals. [Pinned ball and sphere proofs](../sources/SOURCES.md#chapter-17-radial-haar-measure-and-the-gamma-factor)

**Lemma (the exponential moment).** Under these assumptions, for every $p>0$ and $b>0$,

$$
\int_E e^{-b\rho(x)^p}\,d\mu(x)=c\,b^{-d/p}\Gamma(1+d/p).
$$

*Proof.* Write $e^{-b\rho(x)^p}=\int_0^\infty \mathbf 1_{\{b\rho(x)^p\le t\}}e^{-t}\,dt$. The integrand is measurable and nonnegative, and the measures are sigma finite since the balls of integral radius have finite measure and exhaust $E$. Tonelli and the closed ball volume now give $c\,b^{-d/p}\int_0^\infty e^{-t}t^{d/p}\,dt$. The inverse radius $(t/b)^{1/p}$ uses both positive parameters. Euler's integral is finite because $1+d/p>0$, proving integrability as well. Alternatively, substituting $t=br^p$ in the radial formula gives $r^{d-1}\,dr=b^{-d/p}t^{d/p-1}\,dt/p$. The resulting factor $(d/p)\Gamma(d/p)$ equals $\Gamma(1+d/p)$ by recurrence at $d/p>0$. [Euler's integral](https://dlmf.nist.gov/5.2.E1) · [Gamma recurrence](https://dlmf.nist.gov/5.5.E1)

**The mixed-coordinate volume.** For a number field $K$ of signature $(r_1,r_2)$ use all real places and one complex coordinate per conjugate pair. On $E=\mathbb R^{r_1}\times\mathbb C^{r_2}$ take the original product measure, with $du\,dv$ on each complex coordinate. Set $g(x,z)=\sum_i |x_i|+2\sum_j |z_j|$ and $S_B=\{g\le B\}$. This is a norm sublevel set in real dimension $n=r_1+2r_2=[K:\mathbb Q]>0$. The moment identity at $p=b=1$ gives $\int_E e^{-g}=n!\operatorname{vol}(S_1)$ by the boundary equality and $\Gamma(n+1)=n!$.

The pushforward by $g$ is the convolution of the coordinate radius measures, with an empty family contributing the unit mass at zero. Coordinate pushforward first gives the product of the radius measures, and the sum map gives their convolution. Its mass on bounded intervals is finite because every radius is nonnegative, so bounding the sum also bounds each radius. The real density for $|x|$ is $2\,ds$ and the complex density for $2|z|$ is $(\pi/2)s\,ds$. Tonelli factors the moment at $e^{-\sum s}$ into $2\Gamma(1)=2$ per real place and $(\pi/2)\Gamma(2)=\pi/2$ per complex place. Consequently for $B\ge0$,

$$
\operatorname{vol}(S_B)=\frac{2^{r_1}(\pi/2)^{r_2}}{n!}B^n.
$$

For $B<0$ the set is empty. For example, one real and one complex factor give $\int_0^B 2\cdot\pi(B-s)^2/4\,ds=\pi B^3/6$. The complex weight scales planar area by $2^{-2}$. The inherited $2^{-r_2}$ in the ideal covolume comes from converting conjugate rows to real coordinates. Both formulas use the same $du\,dv$. [Milne, Lemmas 4.22–4.23 and Proposition 4.26](https://www.jmilne.org/math/CourseNotes/ANT.pdf) · [Pinned mixed-body consumer](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/CanonicalEmbedding/ConvexBody.lean#L377-L426)

**Notes on endpoints and formal scope.** In dimension zero, $E=\{0\}$ with $\mu=m\delta_0$ and $0<m<\infty$. At positive radii both balls have measure $m$. At radius zero the open ball is empty and the closed ball and sphere have measure $m$. The radius measure is $m\delta_0$ and the positive-$p$, positive-$b$ exponential has integral $m$, consistent with $\Gamma(1)=1$. In positive dimension, deleting $b>0$ permits $b=0$, giving integral $\mu(E)=\infty$ since $cr^d\to\infty$. If $b<0$ the integrand is at least $1$, with the same divergence. Deleting $p>0$ permits $p=0$, giving the constant $e^{-b}$ off the null singleton zero and again an infinite integral.

In the pin, `measure_le_eq_lt` puts the supplied gauge on a copy of the space as a norm, pushes Haar measure through the identity continuous linear equivalence between the two topologies, and pulls both balls back using `Measure.map_apply`. The equality theorem compares the two ball formulas. The sphere lemma takes their difference at positive radius and uses singleton nullity at zero. The real `integral_exp_neg_rpow` is on $(0,\infty)$ for $p>0$ and uses the weighted half-line integral at weight exponent zero. `Complex.integral_exp_neg_mul_rpow` assumes $1\le p$ and $0<b$. Its weighted supplier uses polar coordinates on the slit plane, the radial Jacobian and the angular length $2\pi$ before applying the real weighted formula. The recurrence gives $\Gamma(1+2/p)$. In `convexBodySum_volume` both coordinate calls use $p=1$, with $b=2$ in the complex call. The Haar proof above covers $0<p<1$ as in Example B. The scope of this reading is the integral supply to the previously established ordinary-class and ray-cardinality applications. [Declaration and evidence ledger](../sources/SOURCES.md#chapter-17-radial-haar-measure-and-the-gamma-factor)

### 17.4.26 Angular measure and the Haar product in polar coordinates

A radius measure tells us the volume of a shell. To integrate a function that varies over the shell, we also need the volume assigned to each set of directions. The unit ball supplies that information. A patch of the unit sphere is assigned a multiple of the volume of its cone inside the ball. Dilation then determines the mass of that patch in every shell. [Source and consumer map](../sources/SOURCES.md#chapter-17-angular-measure-and-the-haar-product)

**Example A (a nonradial integral on the plane).** Use Euclidean length and ordinary area on $\mathbb R^2$. An arc of angular length $\theta$ cuts out a unit sector of area $\theta/2$. Indeed, rotations divide the unit disk of area $\pi$ into equal sectors at rational fractions of a turn. The boundary rays have area zero, and squeezing the angle between rational fractions gives the formula for every angle. Twice the cone area gives the usual angle measure $d\theta$, by agreement of the two finite measures on a generating family of half-open arcs in a fixed angular parametrization. The circle has angular mass $2\pi$, and its first quadrant has mass $\pi/2$.

Take $F(x,y)=x\,\mathbf 1_D(x,y)$ for the open first-quadrant unit sector $D=\{x>0,\ y>0,\ x^2+y^2<1\}$. At the same radius it takes different values at different angles. The radial factor is $r\,dr$, and $F$ supplies another $r$.

$$
\int F(x,y)\,dx\,dy
=\int_0^1 r^2\,dr\int_0^{\pi/2}\cos\theta\,d\theta
=\frac13.
$$

Cartesian slices give $\int_0^1 x\sqrt{1-x^2}\,dx=1/3$, using $t=1-x^2$. With the indicator of $D$ alone the product gives $(\pi/2)(1/2)=\pi/4$. Over all angles the same radial integral gives $\pi$.

**Example B (two three-dimensional sectors in different shells).** Use $\|(x,y,z)\|_\infty=\max(|x|,|y|,|z|)$ and ordinary volume. The unit cube has volume $8$. On its boundary choose the disjoint face patches

$$
A=\{(u,v,1): 0<u<1,\ -1<v<1/2\},\qquad
B=\{(-1,u,v): -1/2<u<1/2,\ 0<v<1/2\}.
$$

At radius $r$ the first cone has the slice $z=r$, with $0<x<r$ and $-r<y<r/2$. Its Cartesian slice area is $3r^2/2$. The second cone has the slice $x=-r$, with $-r/2<y<r/2$ and $0<z<r/2$. Its slice area is $r^2/2$, and $|dx|=dr$. Integrating those areas from zero to one gives unit cone volumes $1/2$ and $1/6$. Multiplying by the dimension $3$ gives angular masses $3/2$ and $1/2$. For the first patch in $1<r<2$ and the second in $0<r<3$ the volumes are

$$
\frac32\frac{2^3-1^3}{3}=\frac72,\qquad
\frac12\frac{3^3}{3}=\frac92.
$$

Their disjoint union has volume $8$, in agreement with integrating the Cartesian slice areas over those intervals. Each full open face has angular mass $4$, by the same slice calculation with both transverse intervals equal to $(-r,r)$. The cones over the edges lie in the planes $x_i=\pm x_j$ for distinct coordinates and have volume zero. Thus the angular mass is $24$, giving cube volume $24\int_0^R r^2\,dr=8R^3$ for every $R>0$. This calculation uses the radial factor on a sphere with corners.

**Definition (direction, radius and angular measure).** Let $E$ have finite real dimension $d>0$, with a norm, its Borel sets, and nonzero additive Haar measure $\mu$. Write $E^\times=E\setminus\{0\}$, $S=\{u:\|u\|=1\}$, and $P=(0,\infty)$. Set

$$
\Phi(x)=(\|x\|^{-1}x,\|x\|),\qquad
\Psi(u,r)=ru.
$$

Write $\mu^\times$ for the restriction of $\mu$ viewed as a measure on $E^\times$. For Borel $A\subseteq S$ write $C_t(A)=\{ru:u\in A,\ 0<r<t\}$ and set

$$
\sigma(A)=d\,\mu(C_1(A)),\qquad \eta_d(dr)=r^{d-1}\,dr\quad(r>0).
$$

With $c=\mu\{\|x\|<1\}$, the angular mass is $dc$. The probability version $\sigma/(dc)$ describes the direction of a point chosen uniformly by volume in the unit ball.

**Lemma (the angular and radial product).** [Lean, read] The maps $\Phi$ and $\Psi$ are inverse Borel isomorphisms, and $\Phi_*\mu^\times=\sigma\otimes\eta_d$. Consequently, for any nonnegative Borel $F$ on $E$,

$$
\int_E F(x)\,d\mu(x)
=\int_S\int_0^\infty F(ru)\,r^{d-1}\,dr\,d\sigma(u)
$$

in the extended nonnegative reals. For real or complex $F$ in $L^1(\mu)$ it holds as an ordinary integral, and the two orders of integration agree.

*Proof.* The norm of $\|x\|^{-1}x$ is one and $\|ru\|=r$ for $r>0$. These identities give the inverses. The two maps are continuous on their displayed domains, since inversion of the radius is continuous on $P$. The subspace Borel structures agree with the subtype measurable structures. The Borel sets of the product agree with the product sigma algebra since both factors are second countable. Thus $C_t(A)=\Phi^{-1}(A\times(0,t))$ is Borel. Restrict $\Phi_*\mu^\times$ to $S\times(0,1)$ and project to $S$. Multiplying this finite measure by $d$ gives $\sigma$. Its total mass is $dc$ by the nullity of the origin and finiteness of the unit ball volume from §17.4.25.

For each Borel $A$ and $t>0$, $C_t(A)=tC_1(A)$, so the Haar dilation law gives

$$
(\Phi_*\mu^\times)(A\times(0,t))
=t^d\mu(C_1(A))
=\sigma(A)\frac{t^d}{d}
=(\sigma\otimes\eta_d)(A\times(0,t)).
$$

This is scaling the *image* of the unit cone. The pushforward of Haar measure on $E$ by $x\mapsto tx$ has factor $t^{-d}$, since evaluating it on a fixed set takes the inverse image. The division by $d$ comes from integrating $r^{d-1}$ on $(0,t)$.

The tested rectangles form a pi-system. Intervals $(0,t)$ generate the Borel sets of $P$, and the angular side ranges over all Borel sets. The rectangles generate the product sigma algebra, since $A\times P$ is the increasing union of $A\times(0,m)$. On each strip $S\times(0,m)$ the two measures are finite and agree on the intersected rectangles, including the entire strip. Finite-measure uniqueness on each strip and increasing exhaustion prove the product identity. Evaluating it on $A\times(0,1)$ also proves uniqueness of $\sigma$ with this radial factor. Pushforward integration transports indicators, then nonnegative functions by monotone convergence. The null singleton permits integration over $E$. Tonelli gives the iterated integral. Applying the same identity to $|F|$ gives absolute integrability on the product when $F\in L^1(\mu)$, and Fubini gives both ordinary iterated integrals. [Pinned product proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L139-L158)

**How the marginal enters Minkowski volume.** In the pin, `toSphere` uses the comap along the inverse polar map followed by the inclusion of the punctured subtype into $E$. On Borel sets this gives the same measure as pushing $\mu^\times$ forward by $\Phi$. The definition then restricts to the unit strip and takes the first marginal. `volumeIoiPow n` is Lebesgue measure on the positive-ray subtype with density $r^n$. The product theorem uses $n=d-1$. Its proof uses positive dimension to simplify $(d-1)+1=d$ in the interval mass. The proof compares the measures on rectangles via `prod_eq_generateFrom`, using the finite sphere factor and the spanning intervals $(0,k+1)$. [Pinned construction and proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L48-L158)

For a radial test $F(x)=h(\|x\|)$ the function on the product depends only on the second projection. `integral_fun_norm_addHaar` first replaces the ambient integral by the subtype integral using the null singleton. It transports the integral along the measure-preserving homeomorphism, applies `integral_fun_snd` to extract the sphere mass, and moves the density into the positive-ray integral. In real notation the result is $dc\int_0^\infty h(r)r^{d-1}\,dr$. The companion `integrable_fun_norm_addHaar` uses the sphere's finite, strictly positive mass to give the integrability equivalence with the weighted radial function. Mathlib states its radial equality with the totalized Bochner integral. The ordinary signed and complex formulas above require actual integrability. [Pinned marginal](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L250-L314)

`measure_unitBall_eq_integral_div_gamma` calls this marginal in the nontrivial branch with $h(r)=\exp(-r^p)$ and $p>0$. Its subsingleton branch integrates over the singleton. The gauge wrapper `measure_lt_one_eq_integral_div_gamma` transfers the existing weighted sum gauge and Haar measure to a normed copy, and `convexBodySum_volume` calls the wrapper with $p=1$. The real half-line and complex coordinate Gamma calls in the same mixed-volume proof have their own paths. The complex call uses the slit-plane chart from §17.4.25. The sphere product supplies the generic ball-to-integral step, before the coordinate integrals evaluate the mixed exponential moment. [Generic ball consumer](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean#L50-L111) · [Mixed-body consumer](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/CanonicalEmbedding/ConvexBody.lean#L377-L426)

**Notes.**

- In dimension one write $\|x\|=a|x|$ and $\mu=k\,dx$, with $a,k>0$. The sphere is $\{-1/a,1/a\}$. Each unit cone has length $1/a$, so each atom has mass $k/a$. The radial factor is $dr$. The product formula reads $(k/a)\int_0^\infty (F(r/a)+F(-r/a))\,dr$, exactly the two half-line substitutions. In dimension zero the coordinate homeomorphism still identifies two empty spaces. The punctured measure and the product are zero, but the original measure is $m\delta_0$ with $m>0$. The constant function $1$ is integrable and has integral $m$, whereas its punctured integral is zero. Positive dimension lets us discard the origin from the full-space integral and divide by $d$. The pinned measure-preservation statement handles the trivial case through the empty spaces, with natural subtraction truncated at zero.
- Without Haar homogeneity, the same radial marginal can hide different angular behavior. On the real line with the ordinary norm, give $dx$ density $1+\tfrac12\operatorname{sgn}(x)\mathbf 1_{\{1<|x|<2\}}$. The densities at $r$ and $-r$ sum to $2$ for all $r>0$. The unit cones have mass one each. The positive half of the shell $1<|x|<2$ has actual mass $3/2$, while the product of the unit-cone angular measure and the radial factor assigns it mass one.
- Angular measure depends on the norm and the Haar normalization. In the norm $\max(|x|/2,|y|)$ the unit rectangle has vertical sides of length two and horizontal sides of length four. Each full side cuts out a triangle of area two, so all four sides have angular mass four. Euclidean boundary length gives different proportions even after normalization to a probability. The radial factor here comes from homogeneous dilation. The general nonlinear Jacobian theorem and the compact-dual density of Chapter 9 have their own hypotheses and sources.
- Naor and Romik give the integrable formula and its product-measure form for Lebesgue volume with the Minkowski functional of a convex body. For the closed unit ball of a norm, their normalized cone measure is $\sigma/(dc)$. Linear coordinates and the Haar normalization give the version above. Folland gives the Euclidean special case with the factors in the opposite order. [Naor–Romik, p. 244, Proposition 1 and Note 1](https://www.numdam.org/article/AIHPB_2003__39_2_241_0.pdf#page=4) · [Folland, Theorem 2.49](https://buchholzmd.github.io/paying-in-attention/Assets/Folland---Real-Analysis--Modern-Techniques-and-Their-Applications.pdf)

### 17.4.27 Finitely many ideals of fixed or bounded absolute norm

**Motivation.** [Section 17.4.16](#17416-the-ideal-level-weight-lamray-its-convolution-and-the-real-character-square) groups ideal weights by integer norm and ray class. A finite quotient for each individual ideal supplies its norm. To justify the coefficient sum, we will put every ideal of that norm into a *single* finite quotient.

**Examples. [Expository]** Both $(5,2+i)$ and $(5,3+i)$ in $\mathbb Z[i]$ have index $5$. In $\mathbb Z[\sqrt{-5}]$ two different nonprincipal ideals have index $3$. Knowing the quotient size leaves room for different kernels. We enumerate all ideals of norm through $5$ in both rings below.

**Definitions.** Let $K/\mathbb Q$ be a number field, $R=\mathcal O_K$, and $d=[K:\mathbb Q]$. All ideals here are integral ideals of $R$, including $0$ and $R$. Write $N(I)=\operatorname{Nat.card}(R/I)$, the usual cardinality for a finite quotient and zero for an infinite quotient. The integral basis and finite-quotient results of [§17.4.22](#17422-finite-ideal-quotients-and-the-absolute-norm) give $R\simeq\mathbb Z^d$ additively and $N(I)=0$ exactly when $I=0$. Put $F_n=\{I:N(I)=n\}$ for $n\in\mathbb N$.

**Lemma (a finite additive group is killed by its order).** If $A$ is a finite additive group of order $n$, then $na=0$ for each $a\in A$.

*Proof.* Let $m$ be the least positive integer with $ma=0$. Such an integer exists because two multiples in the finite group coincide. Division by $m$ reduces every multiple to one of the first $m$, and a repeat among those would contradict minimality. The cyclic subgroup generated by $a$ therefore has $m$ elements. Its left cosets partition $A$, each with $m$ elements by translation. Thus $n=qm$ for the number $q$ of cosets, so $na=q(ma)=0$. $\square$

**Proposition (fixed and bounded norm fibres). [Lean, read]** For every $n\in\mathbb N$, $F_n$ is finite. For every real $B$, the set of all integral ideals with $N(I)\le B$ and its subset of nonzero ideals are finite.

*Proof.* At $n=0$ the inherited zero-norm criterion gives $F_0=\{0\}$. For $n>0$, take $I\in F_n$. The additive group $R/I$ has order $n$. By the lemma, $n(x+I)=0$ for every $x\in R$, hence $nR\subseteq I$. It also suffices to kill the image of $1$, since $n\in I$ gives $nR\subseteq I$ by the ideal property.

Let $\pi_n:R\to R/nR$ be the quotient map. The ring $R/nR$ has $n^d$ elements by reducing the coordinates of an integral basis modulo $n$. Since $\pi_n$ is surjective, $\pi_n(I)$ is an ideal. If $\pi_n(x)\in\pi_n(I)$, choose $y\in I$ with $\pi_n(x)=\pi_n(y)$. Then $x-y\in nR\subseteq I$, so $x\in I$. Hence $\pi_n^{-1}(\pi_n(I))=I$, and $I\mapsto\pi_n(I)$ is injective on $F_n$. Distinct image ideals have distinct underlying subsets of $R/nR$, whose power set has $2^{n^d}$ elements. This gives a crude upper bound for $|F_n|$. Forgetting multiplication also gives an injection into the additive subgroups of $R/nR$. For $n=1$, the containment $R\subseteq I$ forces $I=R$, which has a one-element quotient.

For $B\ge0$, the bounded set is the disjoint union of the $F_n$ for $0\le n\le\lfloor B\rfloor$. Every member belongs to its own norm fibre, and membership in two fibres forces the labels to agree. This finite union is finite. Restricting to nonzero ideals removes $F_0$. For $B<0$ both sets are empty. For $0\le B<1$ the all-ideal set is $\{0\}$ and the nonzero set is empty. $\square$

**Hand calculations (column Hermite normal form). [Expository]** Write $R=\mathbb Z+\mathbb Zs$, where $s^2=-D$ for $D=1$ or $5$. The quadratic integral-basis formula gives the full integer ring in each case. A finite-index additive subgroup has a unique basis $a,b+cs$ with $a,c>0$ and $0\le b<a$. Indeed its intersection with $\mathbb Z$ has positive generator $a$, and its second-coordinate image has positive generator $c$. A lift of $c$ has a unique reduced first coordinate $b$ modulo $a$. Subtract a multiple of that lift and then a multiple of $a$ to obtain the unique coset representative with second coordinate in $[0,c)$ and first coordinate in $[0,a)$. The index is $ac$.

The subgroup is an ideal exactly when it is stable under multiplication by $s$, since $R=\mathbb Z[s]$. The two basis elements multiply by $s$ to vectors with coordinates $(0,a)$ and $(-Dc,b)$. A vector $(x,y)$ belongs to the subgroup exactly when $c\mid y$ and $a\mid x-b(y/c)$. Testing the two vectors gives precisely $c\mid a$, $c\mid b$, and $a\mid Dc+b^2/c$, with the last expression integral under $c\mid b$.

For prime index $p$, $ac=p$ and $c\mid a$ force $(a,c)=(p,1)$, so test $b^2\equiv-D\bmod p$. For $p=2,3,5$ the square rows, in order of $b=0,\ldots,p-1$, are $(0,1)$, $(0,1,1)$ and $(0,1,4,4,1)$. At index $4$, the pairs meeting $c\mid a$ are $(4,1)$ and $(2,2)$. The first requires $b^2\equiv3\bmod4$ for both values of $D$, impossible since squares are $0$ or $1$. For the second, $b=0$ and $2\mid2D$, so it is stable. Index $1$ forces $a=c=1$ and $b=0$. The table lists a $\mathbb Z$-basis for each ideal.

| Index | $\mathbb Z[i]$ | $\mathbb Z[s]$, $s=\sqrt{-5}$ |
|---|---|---|
| $1$ | $(1,i)$ | $(1,s)$ |
| $2$ | $(2,1+i)$ | $(2,1+s)$ |
| $3$ | empty | $(3,1+s)$ and $(3,2+s)$ |
| $4$ | $(2,2i)$ | $(2,2s)$ |
| $5$ | $(5,2+i)$ and $(5,3+i)$ | $(5,s)$ |

In the Gaussian index-$5$ row, $2+i$ belongs to the first ideal and $2-i=5-(3+i)$ to the second. The principal ideals they generate have index $5$ by §17.4.22, so the inclusions are equalities. In the second ring, a generator of either index-$3$ ideal would have element norm $u^2+5v^2=3$ for integers $u,v$. If $v\ne0$ the norm is at least $5$. If $v=0$ it is a square. Thus both index-$3$ ideals are nonprincipal. The two ideals in each repeated fibre are distinct by uniqueness of $b$. [Milne, *Algebraic Number Theory*, Example 2.41, p. 39](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Reading the production proof. [Lean, read]** In fixed Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, the A2 name `Ideal.finite_setOf_absNorm_eq` is a deprecated alias of `Ideal.finite_setOfPred_absNorm_eq`. The production body takes a natural $n$ without a positivity hypothesis. The ambient assumptions are `CommRing S`, `IsDedekindDomain S`, `Module.Free ℤ S`, `Module.Finite ℤ S` and `CharZero S`.

The additive index enters through `Submodule.cardQuot`. In `Ideal.Quotient.index_eq_zero`, the finite case applies `Nat.cast_card_eq_zero`, using the order of the quotient additive group to kill its $1$. In the infinite case the natural index is already zero. The theorem `absNorm_mem` lifts the vanishing in the quotient to membership in the ideal, and `span_singleton_absNorm_le` takes its ideal span.

The production body splits at zero and uses the inherited zero-norm criterion. For positive $n$ the code establishes finiteness of $S/(n)$ using `absNorm_ne_zero_iff`, the principal norm formula, nonvanishing of the algebra norm on nonzero elements, and characteristic zero for the cast of $n$. Reduction in an integral basis gives the explicit $n^d$ count in the number-field proof above. The two applications of `Set.Finite.of_finite_image` use the underlying-subset injection for ideals of the quotient and the ideal-image injection on the norm fibre. The preimage computation is `Ideal.comap_map_mk`. The bounded theorem `finite_setOfPred_absNorm_le` takes the union over the natural interval $[0,n]$. [Pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Ideal/Norm/AbsNorm.lean#L420-L446) · [Source record](../sources/SOURCES.md#p13-finite-absolute-norm-fibres)

**Consumer contract. [Lean, read]** Keep the same `RayData K M` record $D$ as in §17.4.16. The set `idealsIn D g n` consists of $I\ne0$ coprime to $MR$ with $N(I)=n$ and class $g$. Its containment in $F_n$ is the projection `h.2.2.1` in `FiniteIdealsIn.lean:73–74` and `SumLamIdealLe.lean:132–133`. The ray fibre at zero is empty. At one only $R$ occurs, in the identity class. The weight `lamRay` is an ordinary finite sum over the resulting finset.

- The bounded-norm alias is used in `FiniteIdealsIn.lean:16–18`. If $I\ne0$ and $J\mid I$, then $N(J)\mid N(I)$ by [§17.4.23](#17423-multiplicativity-of-the-absolute-ideal-norm). Since $N(I)>0$, it follows that $N(J)\le N(I)$ and the divisor set is finite. Lines 84–98 make finsets of the class fibres and their individual divisor sets before regrouping by divisor pairs. Fixed-norm finiteness supplies the outer sets and bounded finiteness supplies the inner ones. The nonzero dividend matters. In $R=\mathbb Z$ every ideal $(m)$ for $m\ge1$ divides the zero ideal, giving infinitely many divisors with unbounded norms.
- In `SumLamIdealLe.lean:139–148`, the sums over the ray fibres become finset sums. At fixed $n$ the finsets are pairwise disjoint because each ideal has a unique class. Their union is the norm-$n$ part of the nonzero coprime carrier. This is the finite sum passed to `sum_lamIdeal_le` for the estimate of §17.4.16.
- With a real cutoff $B\ge1$, a sum over the nonzero coprime ideals of norm at most $B$ can be grouped over $1\le n\le\lfloor B\rfloor$ and then $g\in D.G$. These labels give a disjoint partition. For any real-valued function $w$ on the ideals,

  $$
  \sum_{I\ne0,\ I+MR=R,\ N(I)\le B} w(I)
    =\sum_{n=1}^{\lfloor B\rfloor}\sum_{g\in D.G}\sum_{I\in\mathcal I_g(n)}w(I).
  $$

  Here $\mathcal I_g(n)$ denotes the ray fibre above. Below $1$ the sum is empty. Grouping an infinite series also needs the convergence argument, as in [§17.4.14](#17414-euler-nonvanishing-and-the-center-of-the-local-disk).

**Remarks.** The positive-index argument works for a finitely generated abelian group $L$. Every subgroup of index $n>0$ contains $nL$, and reducing the coefficients of a finite set of generators modulo $n$ shows that $L/nL$ is finite. For the ideals the quotient retains multiplication. If finiteness of the ambient quotient is dropped, the conclusion can fail even at positive norm. In the characteristic-zero ring $A=\mathbb Z[X_1,X_2,\ldots]$, evaluate to $\mathbb F_2$ by sending $X_j$ to $1$ and every other variable to $0$. The surjection has a norm-$2$ kernel for every $j\ge1$. The kernels for $j\ne k$ differ on $X_j$. Here $A/2A$ is infinite. The ring $A$ is free over $\mathbb Z$ and has characteristic zero, but it is neither finite over $\mathbb Z$ nor Noetherian, so it is not a Dedekind domain and lies outside the formal hypotheses above. It tests only the finite-quotient premise of the elementary argument.

Milne proves bounded ideal-norm finiteness in the proof of Theorem 4.4 using prime-ideal factorization and residue degrees. The power-set bound here is a finite upper bound. The quantitative estimates of §§17.4.15 and 17.4.17 use their own counting arguments. Local R3 here covers the listed quotient and finite-image proofs and the cited consumer blocks. The inherited readings of the principal determinant, multiplication, and class-number finiteness are recorded in §§17.4.18 and 17.4.22–23. The HNF calculations are textbook examples. Independent review and local Lean kernel replay for this subsection are [Open]. [Milne, *Algebraic Number Theory*, proof of Theorem 4.4, p. 71](https://www.jmilne.org/math/CourseNotes/ANT.pdf) · [Source ledger](../sources/SOURCES.md#p13-finite-absolute-norm-fibres)

### 17.4.28 Exceptional real zeros and a uniform zero-free region {#p13-exceptional-pair-uniform-region}

**Motivation.** The rational progression count used in the host construction has a main term with one optional real-zero correction. To use the same correction for all reduced classes modulo $M$, we need uniqueness of the pair consisting of a character modulo $M$ and a real zero. To bound the other zeros in the weighted count, we need a uniform region at every height. There is also a separate numerical requirement on how close the exceptional zero itself can come to $1$. The archive supplies the three conclusions with one choice of constants.

**Examples [Expository].** The following are abstract input models. Each list specifies its whole zero data at the displayed modulus. A character label records whether it is principal and whether its square is one. The original and inducing functions are specified explicitly, so their zero transport can be checked directly. The models use elementary functions to supply their zeros.

1. **An exceptional pair and overlapping conclusions.** Put $M=4$, $\ell=\log 4$, $c_u=c_p=1/4$, $c_z=1/64$, $c_s=1/16$ and $c_1=1/16$. There are a principal label with constant function $1$ and one nonprincipal square-one label. Give the latter the inducing function $s-\beta$ and the original function $(1-2^{-s})(s-\beta)$, with $\beta=1-1/(32\ell)$. The additional factor has modulus of its exponential term strictly less than $1$ in the right half-plane, so $\beta$ transports in both directions and its derivative in the original function is $1-2^{-\beta}>0$. The additional zeros all have real part zero. They satisfy the low-height gap since $c_s/(16\log 12)<1$, and at nonzero height they satisfy the strict nonprincipal region since $c_z/\log(4(|t|+2))<1$. The real uniqueness input holds in its specified window, which contains $\beta$ because $\log 8=3\ell/2$. The gap input at $\beta$ holds since $1/(256\log 12)<1/(32\ell)$. Thus the inputs below give $c_0=1/8$ and $c=1/64$. The pair is exceptional because $1/(32\ell)<c_1/\ell$. It also satisfies the region inequality since $1/(32\ell)>c/\log 8=1/(96\ell)$. The two conclusions for an arbitrary zero can overlap.

2. **The smallest modulus and the strict exceptional cutoff.** Put $M=3$, $\ell=\log 3$, $c_u=c_p=1/4$, $c_z=1/8$, $c_s=1/16$ and $c_1=c_0=1/8$. Use a principal label with function $1$ and a nonprincipal square-one label whose original and inducing functions are both $s-b$, where $b=1-1/(8\ell)$. The one simple real zero lies in the input uniqueness window since $\log 6<2\ell$. The principal and nonreal-or-nonsquare-one input tests have empty zero sets here. The gap input asks for $1/(144\log 9)=1/(288\ell)$, at most $1-b$, and the transport is identity. The output constant is $c=1/32$. The equality $b=1-c_1/\ell$ places $b$ on the ordinary side, where $c/\log 6\le c_1/\ell$. At this modulus the conversion of the gap input to the output denominator is exact: $c_s/(9\log 9)=(c_s/2)/(9\ell)$. To test the conversion on its own, replace $b$ by $1-1/(288\ell)$ in the same linear functions. This is a simple exceptional zero in the model and saturates the supplied gap. Using $c_s$ in place of $c_s/2$ with denominator $9\ell$ would claim twice its actual distance.

**Definitions.** Write $L_{\chi}(s)$ for the archive's Dirichlet $L$-function of a character modulo $M$, $\chi_0=1$ for the principal character, and $\chi^{\ast}$ for the primitive character inducing $\chi$, of conductor dividing $M$. We identify a real number with its image in $mathbb C$ when evaluating an $L$-function. Set
$$
\ell=\log M,\qquad \mathcal L_M(t)=\log\bigl(M(|t|+2)\bigr).
$$
In `ZerosDisc.lean`, `ord` is the natural-valued analytic order, and `zerosDisc` is the closed disk of zeros with the principal point $(\chi_0,1)$ excluded. The separate set `zerosBox` uses the inequalities $\sigma\le\Re\rho<1$ and $|\Im\rho|\le T$. The exceptional predicate `IsExc` is
$$
\operatorname{IsExc}(c_1,\chi,\beta)
\quad\Longleftrightarrow\quad
\chi^2=1,\quad 1-\frac{c_1}{\ell}<\beta<1,\quad L_{\chi^{\ast}}(\beta)=0.
$$
Thus the strip uses the given modulus, while its zero test uses the inducing function. The equality $\chi^2=1$ includes the principal character. Nonprincipality is a conclusion to prove.

**Analytic inputs [Lean].** The constants here are positive witnesses chosen before $M$ and the characters.

- **Real zeros, $c_u$.** At a common modulus, take two nonprincipal square-one characters and two real zeros of their original functions, both at least $1-c_u/\log(2M)$. Then the characters and the points agree, and the derivative of the original function at the common zero is nonzero. This is `RealZeroNearOne.main`. [Proof of the real-zero input in §17.4.29](#p13-real-exceptional-zero-uniqueness)
- **Principal region, $c_p$.** If $s\ne1$ and $L_{\chi_0}(s)=0$, then $\Re s<1-c_p/\mathcal L_M(\Im s)$. This is `ZeroFreePrincipal.zero_free`.
- **Nonprincipal region, $c_z$.** If $\chi\ne\chi_0$, $L_{\chi}(s)=0$, and $(\chi^2\ne1\ \text{or}\ \Im s\ne0)$, then $\Re s<1-c_z/\mathcal L_M(\Im s)$. This is `ZeroFreeComplex.zero_free_region`.
- **Low-height gap, $c_s$.** For a zero of the original function with $|\Im s|\le1$ and $(\chi\ne\chi_0 \text{or} s\ne1)$, the gap is $1-\Re s\ge c_s/(M^2\log(3M))$. This is `exists_dirichletLFunction_zero_gap_near_one`.

**Lemma (transport through the inducing character) [Lean, read].** If $\Re s>0$ and $(\chi\ne\chi_0\ \text{or}\ s\ne1)$, then the two functions vanish at $s$ simultaneously and have the same natural-valued analytic order there.

**Proof.** The level-change identity in a neighborhood of $s$ is
$$
L_{\chi}(z)=L_{\chi^{\ast}}(z)
  \prod_{p\mid M}\bigl(1-\chi^{\ast}(p)p^{-z}\bigr).
$$
The product is over prime divisors. At primes already dividing the conductor, $\chi^{\ast}(p)=0$ and the factor is $1$. The inducing character could be principal only if the original character were principal, by induction of the principal character. Thus the stated disjunction guarantees analyticity and the level-change identity on a neighborhood, using a neighborhood avoiding $1$ in the principal case. For every prime factor in the product,
$|\chi^{\ast}(p)p^{-s}|\le p^{-\Re s}<1$.
The finite product is analytic and nonzero at $s$. Multiplication by it preserves vanishing and adds zero to the analytic order. Taking natural-valued orders gives the archive's second equality. The main assembly below uses both directions of the vanishing equivalence, and proves simplicity directly on $L_{\chi}$. $\square$

**Lemma (logarithm comparisons).** For $M\ge3$, $\ell\ge1$ and
$$
\ell\le\log(2M)\le2\ell,\qquad \ell\le\log(3M)\le2\ell .
$$
Indeed $e<3\le M$, and for $a=2,3$ the identity $\log(aM)=\ell+\log a$ gives the bounds since $1\le a\le M$. In particular, for $d\ge0$ and $c_1\le d/2$ one has $c_1/\ell\le d/\log(2M)$. All denominators are positive, and $c_1\log(2M)\le (d/2)2\ell=d\ell$ when $c_1\ge0$. For $c_1<0$ the quotient comparison follows from its sign. Also $\mathcal L_M(t)>0$ at every real height since $M(|t|+2)\ge6$.

**Theorem (same-modulus uniqueness, gap and region) [Lean, read].** There exists $c_0>0$ such that for **each** $0<c_1\le c_0$ there exists **one** $c>0$ with the following properties for **every** integer $M\ge3$.

1. If $\operatorname{IsExc}(c_1,\chi,\beta)$ and $\operatorname{IsExc}(c_1,\chi',\beta')$ at that modulus, then $\chi=\chi'$ and $\beta=\beta'$.
2. If $\operatorname{IsExc}(c_1,\chi,\beta)$, then $\chi\ne\chi_0$, $\beta\ge7/8$, $L_{\chi}(\beta)=0$, $\operatorname{ord}_{\beta} L_{\chi}=1$, and
   $$
   \frac{c}{M^2\log M}\le1-\beta.
   $$
3. For every character modulo $M$ and every $\rho\in\mathbb C$ with $\Re\rho<1$ and $L_{\chi}(\rho)=0$, either $\Im\rho=0$ and $\operatorname{IsExc}(c_1,\chi,\Re\rho)$, or
   $$
   \Re\rho\le1-\frac{c}{\log\bigl(M(|\Im\rho|+2)\bigr)} .
   $$

**Proof.** Choose the witnesses $c_u,c_p,c_z,c_s$ from the analytic inputs. Set
$$
c_0=\min\{1/8,c_u/2,c_p/2\}.
$$
All three entries are positive. Given $0<c_1\le c_0$, set
$$
c=\min\{c_1,c_z,c_p,c_s/2\}>0.
$$
This completes the choice before $M$ varies. Now fix $M\ge3$. The cap $c_1\le1/8$ and $\ell\ge1$ give $c_1/\ell\le1/8$. The two remaining caps on $c_1$ give
$$
\frac{c_1}{\ell}\le\frac{c_u}{\log(2M)},\qquad
\frac{c_1}{\ell}\le\frac{c_p}{\log(2M)} .
$$

First let $(\chi,\beta)$ be exceptional. Its strict lower cutoff gives $\beta>7/8$, hence $\beta>0$. Its upper cutoff gives $\beta\ne1$. Apply transport from the primitive function to the original function to obtain $L_{\chi}(\beta)=0$. If $\chi=\chi_0$, the principal region gives $\beta<1-c_p/\log(2M)$. The exceptional cutoff and the second comparison above instead give $\beta>1-c_1/\ell\ge1-c_p/\log(2M)$, a contradiction. The first comparison gives $\beta\ge1-c_u/\log(2M)$. These properties put every exceptional pair in the real-zero input at the same original modulus.

Given two exceptional pairs, apply the real-zero input to them to obtain both equalities in conclusion 1. Apply the same input to a pair and itself to obtain $L_{\chi}'(\beta)\ne0$. Nonprincipality ensures analyticity of the original function there. Its value vanishes and its first derivative does not, so its analytic order is one. Apply the low-height gap with height zero and $\chi\ne\chi_0$. Because $c\le c_s/2$ and $\log(3M)\le2\ell$,
$$
\frac{c}{M^2\ell}\le
\frac{c_s}{2M^2\ell}\le
\frac{c_s}{M^2\log(3M)}\le 1-\beta .
$$
This completes conclusion 2.

Finally take $\rho=\sigma+it$ with $\sigma<1$ and $L_{\chi}(\rho)=0$.

- If $\chi^2=1$ and $t=0$, first test $\sigma>1-c_1/\ell$. If the test passes, $\sigma>0$ and $\rho\ne1$. Transport from the original function to the inducing function at $\rho=\sigma$ gives its zero and thus the first alternative.
- If $\chi^2=1$, $t=0$ and the test fails, $\sigma\le1-c_1/\ell$. Here $c\le c_1$ and $\ell\le\mathcal L_M(0)$ imply $c/\mathcal L_M(0)\le c_1/\ell$. This gives the second alternative, including equality at the exceptional cutoff.
- In the remaining cases a principal character must have $t\ne0$, since its square is one. In particular $\rho\ne1$. The principal input gives $\sigma<1-c_p/\mathcal L_M(t)\le1-c/\mathcal L_M(t)$ by $c\le c_p$.
- In the remaining nonprincipal cases, either $\chi^2\ne1$ or $t\ne0$. The nonprincipal input gives $\sigma<1-c_z/\mathcal L_M(t)\le1-c/\mathcal L_M(t)$ by $c\le c_z$.

This proves the disjunction. $\square$

**Remarks.** The conclusion permits an empty exceptional set. Its uniqueness compares characters indexed by the same $M$. Even the same inducing character can be lifted to different levels, and the theorem makes no comparison of pairs at different moduli. At $\Re s=0$ the nonvanishing proof for the level-change multiplier ceases to apply. In the factor model above $1-2^{-s}$ vanishes at $s=0$ while $s-\beta$ is nonzero there. The principal point $s=1$ is outside the statements that require $s\ne1$ or $\Re s<1$. The range $M\ge3$ pays for both $\ell\ge1$ and the half-factor conversion of $\log(3M)$, since $\log 6>2\log 2$ at $M=2$. Example 2 exhibits the equality side of the strict exceptional test and shows what the gap comparison alone can guarantee.

**The host progression call.** In `primesRel_holds` let $a$ be this theorem's $c_0$ and $a'$ the cutoff from the weighted theorem. The producer chooses the common $c_1=\min\{1/8,a,a'\}$ and takes $c$ from this theorem at that width. The uniqueness and the full $c/(M^2\log M)$ gap become fields of `PrimesRel`. For the weighted-to-unweighted step of §17.4.7, an `ExcData` pair gives $	heta=\chi(b)=\pm1$ on a reduced class, $\beta\ge7/8$, and $c/M^3\le1-\beta$ by $\log M\le M$. With no pair, `ExcData` gives $	heta=0$. Inside the weighted theorem `PsiRel.psiAP_relative`, the same assembly is called to classify zeros in `zerosBox`, identify the exceptional term and read its gap. The repulsion, truncated explicit formula and zero-density estimate are further inputs to that weighted proof. The resulting `PrimesRel` is the argument passed as `GlobalTheory.T.primesInProgressions_relativeError` to `UpperTheory.T3.smallOne_of` in `Primes.lean` for the three auxiliary progression primes of §17.4.5. The two quadratic norm primes use the separate ray-family supply of §§17.4.8–16, with its own functions and modulus. [Small-prime supply](#1745-from-congruence-primes-to-a-usable-host-field-scale) · [Deweighting](#1747-from-the-von-mangoldt-sum-to-the-prime-count) · [Ray weights](#17416-the-ideal-level-weight-lamray-its-convolution-and-the-real-character-square)

**The Chapter 4 inputs.** The `excBound` consumed by `count_a` gives $1-\beta\ge h_\epsilon M^{-\epsilon}$ for every $\epsilon>0$, with its own uniform witness $h_\epsilon>0$. It uses `siegelLower` and the ordinary derivative bound and enters the mean-square count alongside its relative PNT package. The assembly here uses the fixed-power, low-height input with denominator $M^2\log(3M)$ and supplies uniqueness and the complex-zero disjunction as well. The published principal-character `Count0` result supplies a density estimate through its detector and mean-square bound. It is a parallel density reading. The weighted call here uses the power-weighted sum from `SumRpowZerosLe`, which calls `logFree_zeroDensity_dirichlet_one_modulus`. The assembly takes only the four analytic inputs and the transport lemma above. [Siegel separation and relative PNT](04-auxiliary-prime-pairs-and-host-fields.md#p13-siegel-relative-pnt) · [Principal-character count](04-auxiliary-prime-pairs-and-host-fields.md#p13-first-zero-count)

**Classical reference and reading scope.** Montgomery and Vaughan give the Dirichlet region in Theorem 11.3, p. 360, the fixed-modulus product statement in Corollary 11.8, p. 368, and a real-zero gap in Corollary 11.12, p. 370, of *Multiplicative Number Theory I. Classical Theory* (Cambridge, 2007 print edition). The constants, predicate and consumer calls above are those in A2. The assembly and transport have local R3 source readings. The deeper real uniqueness, principal and nonprincipal regions and low-height gap retain their named reading boundaries. The local disk method already developed for the ray family supplies the companion explanation of the logarithmic-derivative argument. The work here comprises the textbook proof and two hand checks. Lean compilation and independent mathematical review are separate checks. [Montgomery–Vaughan, Chapter 11](https://doi.org/10.1017/CBO9780511618314.013) · [Ray-family local formula](#17412-producing-the-finite-local-zero-formula) · [Declaration map and A2 archive pin](../sources/SOURCES.md#p13-exceptional-pair-sources)

### 17.4.29 Uniqueness and simplicity of a real exceptional zero {#p13-real-exceptional-zero-uniqueness}

**Motivation.** An exceptional correction in the prime count for a fixed modulus must use a single character and a single real zero. A zero of multiplicity two would already count twice in a local logarithmic derivative. The proof below makes both requirements consequences of the same estimate. It tests a product of four Dirichlet $L$-functions at a real point just to the right of $1$. The principal factor contributes an upper bound with a pole term. Two nearby zeros, counted with multiplicity, make a larger contribution with the opposite sign.

#### Two finite examples [Expository]

Write $\chi_0$ for the principal character modulo $q$. Its value is $1$ on units and $0$ on nonunits. Every character in the tables is extended by zero on nonunits. The column $W$ is the sum of the four character values $\chi_0+\chi+\psi+\chi\psi$ at the given residue.

**Modulo $4$, the diagonal case.** The unit group is generated by $3$, with $3^2=1$ modulo $4$. Define the nonprincipal character $\chi$ by $\chi(3)=-1$ and take $\psi=\chi$. Then $\chi\psi=\chi_0$, so the four factors consist of two principal factors and two copies of $L(s,\chi)$.

| Residue | $\chi_0$ | $\chi$ | $\psi$ | $\chi\psi$ | $W$ |
|---|---:|---:|---:|---:|---:|
| $0$ | $0$ | $0$ | $0$ | $0$ | $0$ |
| $1$ | $1$ | $1$ | $1$ | $1$ | $4$ |
| $2$ | $0$ | $0$ | $0$ | $0$ | $0$ |
| $3$ | $1$ | $-1$ | $-1$ | $1$ | $0$ |

**Modulo $8$, two different nonprincipal characters.** The commuting units $3,5$ have order two and $3\cdot5\equiv7\pmod 8$. Give $\chi$ the values $(-1,1)$ on $(3,5)$ and $\psi$ the values $(1,-1)$. These assignments determine homomorphisms on the unit group since every unit is uniquely $3^a5^b$ with $a,b\in\{0,1\}$. The product has values $(-1,-1)$ on those generators, so it is a third nonprincipal character. The four factors now include exactly one principal factor.

| Residue | $\chi_0$ | $\chi$ | $\psi$ | $\chi\psi$ | $W$ |
|---|---:|---:|---:|---:|---:|
| $0$ | $0$ | $0$ | $0$ | $0$ | $0$ |
| $1$ | $1$ | $1$ | $1$ | $1$ | $4$ |
| $2$ | $0$ | $0$ | $0$ | $0$ | $0$ |
| $3$ | $1$ | $-1$ | $1$ | $-1$ | $0$ |
| $4$ | $0$ | $0$ | $0$ | $0$ | $0$ |
| $5$ | $1$ | $1$ | $-1$ | $-1$ | $0$ |
| $6$ | $0$ | $0$ | $0$ | $0$ | $0$ |
| $7$ | $1$ | $-1$ | $-1$ | $1$ | $0$ |

In each table the coefficient of $n^{-\sigma}$ in the negative logarithmic derivative is $\Lambda(n)W(n)$. For instance the coefficient at $n=9$ is $4\log 3$ in both examples, while the coefficients at $n=3$ and $n=2$ vanish. These are evaluations of coefficients on the right of $1$. The existence of a zero in the near-$1$ interval is left open by these calculations.

#### Definitions and analytic inputs

For an integer $q\ge1$, a Dirichlet character modulo $q$ is a homomorphism from $(\mathbb Z/q\mathbb Z)^\times$ to $\mathbb C^\times$, evaluated on integers by reduction and extension by zero on nonunits. Write $L_\eta(s)=L(s,\eta)$ for its analytically continued Dirichlet $L$-function. The modulus in this notation is $q$, including when $\eta$ is induced from a smaller conductor. A real character has values in $\{1,-1\}$ on units because the image of the finite unit group consists of roots of unity. Equivalently $\eta^2=\chi_0$, an equality of characters including their value zero on nonunits. For real $\sigma>1$ put
$$
D_\eta(\sigma)=-\Re\frac{L_\eta'(\sigma)}{L_\eta(\sigma)}.
$$
Here and below the derivative is the complex derivative and real arguments of $L_\eta$ are embedded in $\mathbb C$.

We use the pinned Mathlib facts that a nonprincipal $L_\eta$ is entire and that $L_\eta(s)\ne0$ for $\Re s\ge1$ whenever $\eta\ne\chi_0$ or $s\ne1$. In particular every $D_\eta(\sigma)$ above is defined. For a nonprincipal $\eta$, write $m_\eta(w)$ for its analytic order at $w$. This order is finite: infinite order would make every Taylor coefficient vanish at $w$, so $L_\eta$ would vanish on a neighborhood and then on all of $\mathbb C$ by the identity theorem. The value at $2$ is nonzero. Thus $m_\eta(w)$ is the first exponent with nonzero Taylor coefficient. At a zero it is at least one, and if the derivative vanishes there it is at least two. This is the passage from the extended order to the natural-valued order in the archive.

Two analytic estimates supply positive constants independent of $q$.

1. **Principal estimate [Lean].** For $1<\sigma\le2$ and $t\in\mathbb R$, the negative real part of $L_{\chi_0}'/L_{\chi_0}$ at $\sigma+it$ is at most
   $$
   \Re\frac{1}{\sigma+it-1}+C_1\log\bigl(q(|t|+2)\bigr).
   $$
   In particular $D_{\chi_0}(\sigma)\le 1/(\sigma-1)+C_1\log(2q)$. This is `GlobalTheory.T.neg_re_logDeriv_principalLFunction_le`. [Proof in §17.4.31](17-principal-character-logarithmic-derivative.md)
2. **Local zero sum [Lean].** For $\eta\ne\chi_0$, let $b=3/2+it$ and let $Z$ be the zeros of $L_\eta$ in the closed disk $|w-b|\le5/6$. If $|s-b|\le2/3$ and $L_\eta(s)\ne0$, this zero set is finite and
   $$
   \left|\frac{L_\eta'(s)}{L_\eta(s)}
     -\sum_{w\in Z}\frac{m_\eta(w)}{s-w}\right|
      \le C_2\log\bigl(q(|t|+2)\bigr).
   $$
   This is `GlobalTheory.T.logDeriv_dirichletLFunction_local_zero_sum`. Each point is listed once and its multiplicity is in the numerator. [Proof in §17.4.30](#p13-dirichlet-local-zero-sum)

#### Lemma (positivity for the four factors) [Lean, read]

If $\chi,\psi$ are real characters modulo $q$ and $\sigma>1$, then
$$
0\le D_{\chi_0}(\sigma)+D_\chi(\sigma)+D_\psi(\sigma)+D_{\chi\psi}(\sigma).
$$

**Proof.** Let $\Lambda(n)$ be $\log p$ for $n=p^k$ with $p$ prime and $k\ge1$, and zero otherwise. For each character $\eta$ and $\sigma>1$ the series
$$
\sum_{n\ge1}\frac{\eta(n)\Lambda(n)}{n^\sigma}
$$
converges absolutely. Indeed $|\eta(n)|\le1$ and $0\le\Lambda(n)\le\log n$. To see the latter majorant is summable after division by $n^\sigma$, take $\delta=(\sigma-1)/2>0$ and use $\log n\le n^\delta/\delta$, leaving a constant times the convergent series with exponent $\sigma-\delta=(\sigma+1)/2>1$. The same bound works for absolute convergence at complex $s$ with $\sigma=\Re s>1$. In the natural-number indexing in Lean the term at $n=0$ is defined to be zero. The full twisted series derivation is given in Chapter 4. [§4.8.7.7](04-auxiliary-prime-pairs-and-host-fields.md#p13-twisted-von-mangoldt)

The identity behind `LSeries_twist_vonMangoldt_eq` is $\sum_{d\mid n}\Lambda(d)=\log n$, obtained by adding $\log p$ for each prime power dividing $n$. Multiply by $\eta(n)$ and use complete multiplicativity, including on nonunits, to get
$$
\sum_{d\mid n}\eta(d)\Lambda(d)\eta(n/d)=\eta(n)\log n.
$$
On $\Re s>1$ the $L$-series of the left side is the product of the two series for $\eta\Lambda$ and $\eta$: absolute convergence justifies reindexing the double sum by the product of its indices. The right side sums to minus the derivative of the series for $\eta$. Indeed the derivative term of $\eta(n)n^{-s}$ is $-\eta(n)\log n\,n^{-s}$. On any closed half-plane $\Re s\ge1+\delta$ with $\delta>0$, the series and its derivative have summable majorants, which justify local termwise differentiation. Mathlib implements these steps using the convolution identity, `LSeries_convolution'` and `LSeries_deriv`. It then divides by the nonvanishing series for $\eta$. The continued $L_\eta$ equals the Dirichlet series on the open half-plane, so their denominators and their derivatives there agree. Taking real parts at $\sigma$, as in `hasSum_re_neg_logDeriv`, gives
$$
D_\eta(\sigma)=\sum_{n\ge1}\frac{\Lambda(n)}{n^\sigma}\Re\eta(n).
$$

Now put $W(n)=\chi_0(n)+\chi(n)+\psi(n)+(\chi\psi)(n)$. If $n$ is a unit modulo $q$, then $\chi_0(n)=1$ and
$$
W(n)=(1+\chi(n))(1+\psi(n)).
$$
The sign pairs $(1,1),(1,-1),(-1,1),(-1,-1)$ give $4,0,0,0$, respectively. If $n$ is a nonunit, all four character values are zero, including the principal value. Hence $W(n)=0$ there. Equivalently, on all integers $W(n)=\chi_0(n)(1+\chi(n))(1+\psi(n))$. Absolute convergence allows addition of the four real series. Their sum has terms $\Lambda(n)W(n)/n^\sigma\ge0$, so its sum is nonnegative. By the product rule this is also the negative real part of the logarithmic derivative of $L_{\chi_0}L_\chi L_\psi L_{\chi\psi}$. Repeated factors enter the derivative with their repetitions. $\square$

#### Lemma (estimate from any finite set of real zeros) [Lean, read]

Let $\eta\ne\chi_0$, $1<\sigma\le2$, and let $T$ be any finite set of real zeros of $L_\eta$ with each $\beta\in T$ at least $2/3$. Then
$$
D_\eta(\sigma)\le C_2\log(2q)-\sum_{\beta\in T}\frac{m_\eta(\beta)}{\sigma-\beta}.
$$

**Proof.** At height zero, $|\sigma-3/2|\le1/2$ and $L_\eta(\sigma)\ne0$, so the local zero sum applies. Each real zero in $T$ satisfies $\beta<1$ by nonvanishing on $\Re s\ge1$. Thus $|\beta-3/2|\le5/6$, and the map from real zeros to their complex images embeds $T$ into $Z$. For every $w\in Z$ we have $\Re w<1<\sigma$, so the denominator in the summand is nonzero and
$$
\Re\frac{m_\eta(w)}{\sigma-w}
 =m_\eta(w)\frac{\sigma-\Re w}{|\sigma-w|^2}\ge0.
$$
For a real $w=\beta$ this is $m_\eta(\beta)/(\sigma-\beta)$, with positive denominator. The real part of the remainder has absolute value at most $C_2\log(2q)$. Consequently $D_\eta(\sigma)$ is bounded above by this remainder bound minus the full real-part sum over $Z$. Discarding its other nonnegative summands can only increase that upper bound. This gives the asserted one-sided estimate, including $T=\varnothing$. $\square$

#### Theorem (same-modulus real-zero uniqueness and simplicity) [Lean, read]

There exists a single $c>0$ such that for every integer $q\ge1$ and all nonprincipal real Dirichlet characters $\chi,\psi$ modulo $q$, the following holds. If
$$
\beta,\beta'\in[1-c/\log(2q),1),\qquad
L_\chi(\beta)=0,\qquad L_\psi(\beta')=0,
$$
then $\chi=\psi$, $\beta=\beta'$ and $L_\chi'(\beta)\ne0$. In particular the set of such pairs is empty or has one element, which is a simple zero of its original $L$-function.

**Proof.** Take the uniform witnesses $C_1,C_2>0$ before choosing a modulus. As in `RealZeroNearOne.main`, put
$$
K=C_1+3C_2,\qquad
\epsilon=\min\{1/2,1/(4K)\},\qquad c=\epsilon/8.
$$
Here $K>0$ gives positive denominators and $\epsilon>0$, $\epsilon\le1/2$, $K\epsilon\le1/4$. At $q=1$ and $q=2$ the unit group is trivial and there are no nonprincipal characters. For a modulus admitting the hypotheses, put $\ell=\log(2q)$. For every $q\ge1$, $\ell\ge\log2>1/2$, the last inequality following from integrating $1/x$ on $[1,2]$. Hence $c/\ell<1/8<1/3$ and both zeros lie above $2/3$. The upper endpoint $\beta,\beta'<1$ is also automatic from the pinned nonvanishing fact. Define
$$
\sigma=1+\frac{\epsilon}{\ell}.
$$
Then $1<\sigma<2$ because $0<\epsilon\le1/2<\ell$. The numbers $\sigma-1,\sigma-\beta,\sigma-\beta'$ are positive, and $1/(\sigma-1)=\ell/\epsilon$. Write
$$
R=\frac{1}{\sigma-\beta}+\frac{1}{\sigma-\beta'}.
$$

Suppose the conclusion fails. We first show that $R\le\ell/\epsilon+K\ell$.

1. **One character, one zero of multiplicity at least two.** If $\chi=\psi$ and $\beta=\beta'$, failure of the conclusion means $L_\chi'(\beta)=0$, so $m_\chi(\beta)\ge2$. As $\chi\psi=\chi_0$, positivity gives $0\le2D_{\chi_0}(\sigma)+2D_\chi(\sigma)$, hence $0\le D_{\chi_0}(\sigma)+D_\chi(\sigma)$. Use $T=\{\beta\}$ in the finite-set estimate. The term $m_\chi(\beta)/(\sigma-\beta)$ is at least $2/(\sigma-\beta)=R$. The two upper bounds then give $0\le\ell/\epsilon+(C_1+C_2)\ell-R$.
2. **One character, two different zeros.** If $\chi=\psi$ and $\beta\ne\beta'$, the same product identity and division by two give $0\le D_{\chi_0}(\sigma)+D_\chi(\sigma)$. Now take the set $T=\{\beta,\beta'\}$ with two distinct elements. Both multiplicities are at least one, so the sum in the estimate is at least $R$. This gives $0\le\ell/\epsilon+(C_1+C_2)\ell-R$ again.
3. **Two different characters.** If $\chi\ne\psi$, then $\chi\psi\ne\chi_0$, since $\chi^{-1}=\chi$ in the character group. Apply the finite-set estimate to $\chi$ and $\psi$ with the respective singletons and to $\chi\psi$ with the empty set. The first two estimates supply at least $R$ in the subtracted terms, even if the two real zeros have the same value: the contributions belong to separate $L$-functions. Including the principal estimate, positivity now gives $0\le\ell/\epsilon+(C_1+3C_2)\ell-R$.

These exhaust failure of the conclusion. Since $\ell>0$ and $C_2>0$, all three give the claimed upper bound. The two near-$1$ hypotheses also give
$$
(\sigma-\beta)\ell=\epsilon+(1-\beta)\ell\le\epsilon+c=\frac{9\epsilon}{8},
\qquad
(\sigma-\beta')\ell\le\frac{9\epsilon}{8}.
$$
The same quantities are strictly positive. Taking reciprocals yields $R\ge16\ell/(9\epsilon)$. Our upper bound, using $K\epsilon\le1/4$, gives $R\le5\ell/(4\epsilon)$. Cancelling $\ell/\epsilon>0$ would give $16/9\le5/4$, impossible since $64>45$. Thus the conclusion holds. The Taylor expansion with a vanishing value and a nonvanishing derivative gives order exactly one. $\square$

#### Where the proof uses its hypotheses

- **Nonprincipal characters.** Positivity holds for principal characters too. The finite-set estimate with no pole term applies only to nonprincipal characters. If one character is principal and the other nonprincipal, the product character is the latter. After division by two there is one principal factor and one nonprincipal factor, so only the nonprincipal factor can supply a zero via that estimate. If both characters are principal all four factors are principal. The pole at $1$ also blocks the entire-function argument for the principal function. Excluding potential principal zeros in a near-$1$ interval is a separate analytic step, as in the consumer below.
- **Real characters.** The coefficient sign and the implication $\chi\psi=\chi_0\Rightarrow\chi=\psi$ both use the square-one property. For a sign failure, take a character modulo $7$ with $\chi(3)=\omega=\exp(2\pi i/3)$, using $3$ as a generator of the units, and take $\psi=\chi$. At the prime $3$ the real part of $1+2\omega+\omega^2$ is $-1/2$. For the product-branch failure take $\psi=\chi^{-1}$ for this character. Then $\chi\ne\psi$ while $\chi\psi=\chi_0$.
- **A common modulus.** It provides both the common unit indicator and the common scale $\log(2q)$. For example, if $\chi$ is nonprincipal modulo $3$ and $\psi$ is nonprincipal modulo $4$, at $n=2$ their values are $-1$ and $0$. Using the principal character modulo $12$ together with the original values gives a four-term coefficient $-1$ at that prime. One can instead lift both characters to a common modulus and restore the coefficient identity. The lifted window is then measured with that common modulus, and the two original window hypotheses need not place the points in the smaller common window. Equality of lifted characters also concerns characters on that common group.

#### The call in the exceptional-pair theorem

The preceding [§17.4.28](#p13-exceptional-pair-uniform-region) uses this theorem with its witness denoted $c_u$. In `ExceptionalDirichletZeroUniqueZeroFreeRegion.lean:71–87` a given exceptional pair is first transported from its inducing character to its original character at modulus $M$. The principal region excludes the principal case, and the cutoff comparison puts the real zero in the $c_u/\log(2M)$ window with $\beta<1$. At lines 89–94 the theorem is called on two such original pairs, and the two equalities are retained. At lines 95–102 the theorem is called on the same pair twice. The resulting derivative statement, together with analyticity and vanishing of the original function, supplies its order-one field. Lines 103–114 obtain the gap from the separately named low-height input. The full transport, remaining zero-region branches and progression-prime application are in §17.4.28.

**Sources and reading scope.** In Montgomery and Vaughan, *Multiplicative Number Theory I. Classical Theory*, Cambridge 2007 print edition, Lemma 11.6 (p. 367) gives Landau's four-factor positivity with $\zeta$ as the principal factor. Theorem 11.7 (pp. 367–368) compares two quadratic characters using the product-modulus scale, and Corollary 11.8 (p. 368) gives the fixed-modulus product result. The common-modulus principal factor, finite-disk estimate with multiplicities and explicit witness above follow A2. The direct A2 bodies and the pinned Mathlib series interfaces were read at author level. The local zero formula is produced in [§17.4.30](#p13-dirichlet-local-zero-sum). The principal estimate is proved in [§17.4.31](17-principal-character-logarithmic-derivative.md). Line-$1$ nonvanishing retains its named scope. [Original-edition chapter](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/15.0_pp_358_396_Primes_in_arithmetic_progressions_II.pdf) · [Declaration map and archive pin](../sources/SOURCES.md#p13-real-exceptional-zero-sources)

### 17.4.30 The local zero sum for an original Dirichlet character {#p13-dirichlet-local-zero-sum}

The real-zero argument evaluates two Dirichlet functions at the same real point to the right of $1$. Each nearby zero contributes its order divided by its distance from that point. To use one constant for both characters, the disk estimate must hold uniformly at their common modulus. The unit-disk theorem of §17.4.12 supplies the analytic estimate. The work here is to supply its two size bounds for the original $L$-function and to translate its conclusion. [Unit-disk theorem in §17.4.12](#17412-producing-the-finite-local-zero-formula) · [Real-zero consumer in §17.4.29](#p13-real-exceptional-zero-uniqueness)

#### Two worked examples [Expository]

**A model with multiplicity and a boundary zero.** Take $c=3/2+i$ and use the entire function $F(c+z)=e^z(z+1/2)^2(z-5/6)(z-11/12)$ as a teaching model. The original coordinates give a double zero at $c-1/2$, a simple zero at $c+5/6$ on the outer boundary, and a simple zero at $c+11/12$ outside the zero-sum disk. At the center $F(c)=55/288$. On $|z|\le1$, the triangle inequality gives $|F(c+z)|\le e(3/2)^2(11/6)(23/12)=253e/32$. At the inner boundary point $s=c+2/3$ the function is nonzero. Direct logarithmic differentiation in this model gives
$$
\frac{F'(s)}{F(s)}=1+\frac{12}{7}-6-4=-\frac{51}{7},
\qquad
\sum_{|w-c|\le5/6,\ F(w)=0}\frac{m_F(w)}{s-w}=\frac{12}{7}-6=-\frac{30}{7}.
$$
The remainder is $-3$, including the contribution of the zero at $c+11/12$. The term $-6$ belongs to the sum because the outer disk is closed. Replacing the double order by $1$ would leave an extra pole $1/(s-(c-1/2))$, unbounded as admissible $s$ approaches $c-1/2$ inside the inner disk. At that zero itself the quotient is excluded.

**A genuine imprimitive character.** Let $\psi$ be the character modulo $3$ with $\psi(1)=1$ and $\psi(2)=-1$ on the units. Modulo $6$, take $\chi(1)=1$, $\chi(5)=-1$ on the units and extend by zero. This is the lift of $\psi$ to modulus $6$, so $\chi$ is nonprincipal and imprimitive. Its original function has the factor $1+2^{-u}$ in $L(u,\chi)=(1+2^{-u})L(u,\psi)$. The extra prime $2$ has $\psi(2)=-1$, while the prime $3$ has $\psi(3)=0$. This identity also follows by removing the even terms of the series on $\Re u>1$ and continuing. At height $t=1$ we have $c=3/2+i$, $X=18$ and $M=42$. Throughout the unit disk, $\Re(c+z)\ge1/2$ and $|c+z|\le7/2$, so the growth inequality below gives $|L(c+z,\chi)|\le6(7/2)/(1/2)=42$. The center lower bound is $|L(c,\chi)|\ge1/3$. At $s=13/6+i$ we have $|s-c|=2/3$ and $|L(s,\chi)|\ge7/13>0$ by the lower bound below. The theorem therefore gives a remainder bounded by $C\log18$ for the finite zero sum of $L(\cdot,\chi)$. The extra factor is nonzero throughout the outer disk, since $\Re u\ge2/3$ there and $|2^{-u}|<1$. At the chosen evaluation point, this factor contributes the term $-(\log 2)2^{-s}/(1+2^{-s})$ to $L'(s,\chi)/L(s,\chi)$. The estimate applies directly to the original quotient at modulus $6$. The calculation uses no numerical zero locations. [Level-change formula at the pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L145-L162)

#### Definitions and direct analytic inputs

For $q\in\mathbb N$ with $q>0$, let $\chi$ be a character of $(\mathbb Z/q\mathbb Z)^\times$, extended by zero on nonunits. Write $\chi_0$ for the principal character and $L_\chi(u)$ for the analytic continuation of $\sum_{n\ge1}\chi(n)n^{-u}$ from $\Re u>1$. The subscript denotes the original character at modulus $q$. For $\chi\ne\chi_0$, the Mathlib continuation is complex differentiable everywhere, hence entire. The direct continuation wrapper uses the zero sum of $\chi$ over a complete residue system to license differentiability even at $1$. This matters because the unit disk about $3/2+it$ can contain $1$. We use $m_g(w)$ for the least Taylor degree with nonzero coefficient at $w$ of a holomorphic function $g$ with a nonzero germ there. This is the natural-valued order `analyticOrderNatAt`. The proofs below guarantee finite orders. [Continuation wrapper and series agreement](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L75-L100) · [Analytic order](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Analytic/Order.lean#L54-L73)

**Lemma 1 (lower bound in the half-plane of absolute convergence). [Lean, read]** For every original character at positive modulus and every $u$ with $a=\Re u>1$, one has $|L_\chi(u)|\ge(a-1)/a$.

*Proof.* The Dirichlet series with coefficients $\chi(n)\mu(n)$ is the multiplicative inverse of the series for $\chi$ on this half-plane, by the pinned identity `DirichletCharacter.LSeries.mul_mu_eq_one`. Its modulus is at most $\sum_{n\ge1}n^{-a}$ since $|\chi(n)|\le1$, $|\mu(n)|\le1$ and $|n^{-u}|=n^{-a}$. For $n\ge2$, the decreasing function $x^{-a}$ bounds $n^{-a}$ from above on $[n-1,n]$. The sum is at most $1+\int_1^\infty x^{-a}\,dx=a/(a-1)$. Since the product of the two absolute values equals $1$, division gives the asserted bound. This is `LLower.norm_LFunction_ge`, using `tsum_one_div_rpow_le` and `norm_LSeries_le` in `TsumOneDivRpowLe.lean:6–90`. [Pinned inverse-series identity](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/Dirichlet.lean#L215-L222) · [A2 declarations](../sources/SOURCES.md#p13-dirichlet-local-zero-sources)

**Lemma 2 (growth for a nonprincipal character). [Lean, read]** For every original nonprincipal character at positive modulus and all $u$ with $a=\Re u>0$, one has $|L_\chi(u)|\le q|u|/a$.

*Proof.* The sum on a complete block of $q$ residues is zero. Multiplication by a unit on which $\chi$ differs from $1$ permutes the residues and multiplies the sum by a scalar different from $1$. The remaining incomplete block in $A(x)=\sum_{1\le n\le x}\chi(n)$ has at most $q$ terms of modulus at most $1$, so $|A(x)|\le q$. The function $A$ is a measurable step function with $A(x)=0$ for $x<1$. Use the pinned Mellin differentiability criterion for a bounded summatory function vanishing near $0$. It makes $\int_1^\infty A(x)x^{-u-1}\,dx$ holomorphic for $\Re u>0$. On $\Re u>1$, summation by parts in the form `LSeries_eq_mul_integral` identifies $u$ times this integral with the series of the original $\chi$. Both sides are analytic on the connected half-plane $\Re u>0$, so the identity theorem gives
$$
L_\chi(u)=u\int_1^\infty A(x)x^{-u-1}\,dx
\qquad(\Re u>0).
$$
Taking absolute values gives $|L_\chi(u)|\le |u|q\int_1^\infty x^{-a-1}\,dx=q|u|/a$. The direct bodies in `DifferentiableAtMellinSummatory.lean:8–134` implement the period bound, Mellin differentiability and norm, then extend the identity from a neighborhood of $2$ to the half-plane. [A2 declarations and named Mathlib inputs](../sources/SOURCES.md#p13-dirichlet-local-zero-sources)

#### The local estimate

**Theorem (Dirichlet local zero sum). [Lean, read]** There exists an absolute $C>0$ with the following property. For every positive natural modulus $q$, every nonprincipal character $\chi$ modulo $q$, and every $t\in\mathbb R$, put
$$
c=\frac32+it,\qquad
Z_{\chi,t}=\{w\in\mathbb C:\ |w-c|\le5/6,\ L_\chi(w)=0\}.
$$
The set $Z_{\chi,t}$ is finite. For every $s\in\mathbb C$ with $|s-c|\le2/3$ and $L_\chi(s)\ne0$,
$$
\left|\frac{L_\chi'(s)}{L_\chi(s)}
-\sum_{w\in Z_{\chi,t}}\frac{m_{L_\chi}(w)}{s-w}\right|
\le C\log\!\bigl(q(|t|+2)\bigr).
$$
The sum includes each zero once with its original analytic order as the numerator. This is `GlobalTheory.LLocal.logDeriv_LFunction_local`, forwarded directly as `GlobalTheory.T.logDeriv_dirichletLFunction_local_zero_sum`. The formal statement returns finiteness together with the bound at an admissible $s$. Such an $s$ always exists, since $s=c$ is admissible by Lemma 1. [Declaration map](../sources/SOURCES.md#p13-dirichlet-local-zero-sources)

*Proof.* Use Theorem 1 of §17.4.12, `LogDerivZeros.main`, with fixed radii $r=2/3$ and $R=5/6$. Let $B>0$ be its constant, chosen for these radii before any character or height. Its remainder bound for a function $f$ on the closed unit disk is $B(1+\log(M/|f(0)|))$ when the disk supremum is at most $M$ and $f(0)\ne0$. Finiteness of the zero set in the closed disk of radius $R$ is part of that theorem. [Unit-disk theorem](#17412-producing-the-finite-local-zero-formula)

**The function and its size.** Take $f(z)=L_\chi(c+z)$. Entirety of the same $L_\chi$ gives analyticity on a neighborhood of the closed unit disk. Lemma 1 at real part $3/2$ gives $|f(0)|=|L_\chi(c)|\ge1/3$. For $|z|\le1$ the real part of $c+z$ is at least $3/2-|z|\ge1/2$ and the norm is at most $3/2+|t|+|z|\le|t|+5/2$. Hence Lemma 2 gives
$$
|f(z)|\le q(2|t|+5)=M.
$$
Put $X=q(|t|+2)$, so $X\ge2$ since $q\ge1$. By the center bound and $3(2|t|+5)\le8(|t|+2)$,
$$
\frac{M}{|L_\chi(c)|}\le3q(2|t|+5)\le8X.
$$
Also $\log2>1/2$, by integration of $1/x$ on $[1,2]$. Thus
$$
1+\log\!\frac{M}{|L_\chi(c)|}
\le1+3\log2+\log X
\le5\log2+\log X
\le6\log X.
$$

**Translation and orders.** Let $U=\{z\in\mathbb C:|z|\le5/6,\ f(z)=0\}$, the finite set supplied by the disk theorem. The map $z\mapsto w=c+z$ takes $U$ into $Z_{\chi,t}$ by $|w-c|=|z|$ and $L_\chi(w)=f(z)$. Conversely a $w\in Z_{\chi,t}$ gives $z=w-c\in U$, and these maps are inverses. The center value shows that the entire functions $f$ and $L_\chi$ are nonzero somewhere. The identity theorem then excludes infinite order at every point. At corresponding points $w=c+z$, for all small increments $h$ we have $f(z+h)=L_\chi(w+h)$. The two Taylor series in $h$ agree, so $m_f(z)=m_{L_\chi}(w)$. In Lean, `analyticOrderNatAt_comp_const_add` uses the analytic-order composition theorem for the analytic map $z\mapsto c+z$ with derivative $1$, then takes the natural-valued order. [Pinned order transport](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Analytic/Order.lean#L572-L580)

For an evaluation point $s$ satisfying the hypotheses, set $v=s-c$. Then $|v|\le2/3$, $f(v)=L_\chi(s)\ne0$, and $f'(v)=L_\chi'(s)$ by the chain rule. Each summand has $v-z=s-(c+z)=s-w$ and the same numerator under the bijection. Applying the disk estimate at $v$ therefore gives the asserted inequality with $C=6B$. Every denominator in the sum is nonzero because each $w$ is a zero and $L_\chi(s)\ne0$. $\square$

#### Return to the real-zero argument

In `RealZeroNearOne.exists_bound`, the modulus is still $q$, the height is $t=0$, and the evaluation point is $s=\sigma$ with $1<\sigma\le2$. Thus $c=3/2$, $|\sigma-c|\le1/2\le2/3$, and the separate nonvanishing input on $\Re s\ge1$ gives $L_\eta(\sigma)\ne0$ for each nonprincipal role $\eta$. This uses the same center, disks and $\log(2q)$ for $\chi$ and $\psi$. Any real zero $\beta$ selected for that role has $2/3\le\beta<1$ and hence $|\beta-c|\le5/6$, with equality allowed. For every disk zero $w$, the same nonvanishing input gives $\Re w<1$, so $\Re(1/(\sigma-w))=(\sigma-\Re w)/|\sigma-w|^2>0$. Taking minus the real part of the theorem and keeping the selected finite subset $T$ gives the bound used there:
$$
-\Re\frac{L_\eta'(\sigma)}{L_\eta(\sigma)}
\le C\log(2q)-\sum_{\beta\in T}\frac{m_{L_\eta}(\beta)}{\sigma-\beta}.
$$
This sign uses the nonnegativity of the omitted real parts, including those from nonreal zeros. [Consumer proof in §17.4.29](#p13-real-exceptional-zero-uniqueness)

| Roles in `RealZeroNearOne.main` | How the bound is used |
|---|---|
| Distinct $\chi,\psi$ | Use $T=\{\beta\}$ for $\chi$ and $T=\{\beta'\}$ for $\psi$. The nonprincipal product $\chi\psi$ also uses the same bound with $T=\varnothing$. Each call costs at most the same $C\log(2q)$. |
| Equal characters, distinct real points | Use $T=\{\beta,\beta'\}$ for the common function, with one term for each distinct point. The two occurrences of this factor use the same estimate. |
| Equal characters, equal point | Use the singleton $T=\{\beta\}$. In the vanishing-derivative branch its numerator is at least $2$ by the order lemma. The two copies of the common function again use the same estimate. |

The principal role uses its own pole bound with constant $C_1$. [Principal estimate in §17.4.31](17-principal-character-logarithmic-derivative.md) The constant $C$ here is $C_2$ in §17.4.29, so $C_1+3C_2$ covers the three nonprincipal terms in the distinct-character case. In the equal-character branches, the two principal and two nonprincipal estimates are combined and divided by two, and the same budget covers the result. The existing real-zero theorem passes the pair and diagonal results on to §17.4.28. [Exact call sites](../sources/SOURCES.md#p13-dirichlet-local-zero-sources) · [Exceptional-pair assembly](#p13-exceptional-pair-uniform-region)

**Printed precedent and reading scope.** Montgomery and Vaughan, *Multiplicative Number Theory I. Classical Theory* (Cambridge, 2007 print edition), Lemma 6.3, pp. 170–171, gives the generic formula. Lemma 11.1, p. 359, uses the same center and radii for the nonprincipal Dirichlet case, writing the estimate on the horizontal interval $5/6\le\Re s\le2$. It also treats the principal role separately within its formula. A2 gives the nonprincipal bound on the whole indicated inner disk, with the explicit nonzero premise and the quantitative inputs above. The generic proof is the existing §17.4.12 argument, whose reflected-factor count is of the same Jensen type as the proof on pp. 168–169. The direct A2 specialization, forwarding statement and the two size suppliers have local author-level R3 readings. The underlying Mathlib Mellin differentiability, summation by parts and continuation inputs are consumed at the scope in the declaration map. The real-zero consumer still uses its separate principal estimate and nonvanishing on $\Re s\ge1$. Source reading, Lean compilation and independent mathematical review are separate records. [Original Chapter 6](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/10.0_pp_168_198_The_Prime_Number_Theorem.pdf) · [Original Chapter 11](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/15.0_pp_358_396_Primes_in_arithmetic_progressions_II.pdf) · [Pinned source and reading record](../sources/SOURCES.md#p13-dirichlet-local-zero-sources)

## 17.5 Remarks, formalization notes, and Masullo's counterpart

### 17.5.1 Mathlib's `C = 4` for 3-APs versus the archive's `C_T = 64` for `NoRel`

It is instructive to compare Mathlib's standalone Behrend theorem `[Behrend1946]` with the archive's
generalization (`ThickExists.lean` and `ThickFrame2Large.lean`) [Lean, read]:

- In `Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean`, Mathlib defines `rothNumberNat N` (the
  maximum size of a $3$-AP-free subset of $\{0, \dots, N-1\}$), encodes $\mathrm{sphere}(n, d, k)$ in
  base **$2d - 1$** (`threeAPFree_image_sphere`, `:186`, since $x + z = 2y$ only has coefficients
  $1, -2, 1$ with $\lvert x_m + z_m - 2 y_m \rvert < 2d - 1$!), and proves `Behrend.roth_lower_bound`
  (`:481`): $N \exp(-4\sqrt{\log N}) \le \mathrm{rothNumberNat}(N)$ for all $N \in \mathbb N$!
- The archive does **not** use `roth_lower_bound` or `threeAPFree_image_sphere`, because `HostThickOrbit`
  needs to rule out **all** relations $j(s_2 - s_1) = i(s_3 - s_1)$ up to window width $L_w \asymp \log x$
  and keep $4 L_w s < n_0$ for modular wrap-around! Instead, `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickExists.lean:302` imports **only**
  the clean pigeonhole sphere lemma `Behrend.exists_large_sphere S d` (`Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean:245`), widens the
  radix from $2d - 1$ to **$B = 4 L_w d$**, proves general sphere relation-freeness `sphere_rel` in
  37 lines of `ring` / `linear_combination` (`:36–72`), gets $C = 32$, and doubles $32 \to 64$ when
  erasing $0$ and balancing $\sqrt{\log n_0 \cdot \log L_w}$ against $x^\varepsilon$!

### 17.5.2 Masullo's counterpart

Masullo's *The Music of the Primes* has **no counterpart** to Behrend spheres, progression-free sets
in finite Galois groups, or a three-way top/thick/thin partition of CM places [Expository]:

- **Where Masullo avoids orbit collisions (`Theorem 7.1.3.2`, p. 324, and `Appendix A.4`, pp. 562–565):**
  In Masullo's $\mathrm{GL}_1(\mathbb A_F)/F^\times$ framework, there is no auxiliary host tower;
  periodic Euler-pole orbits $\frac{2\pi i}{\log N(\mathfrak p)}\mathbb Z$ along $\mathbb R_{>0}$ avoid
  infinite collisions across distinct rational primes $p_1 \neq p_2$ by the **$\mathbb Q$-linear
  independence of $\{\log p\}$** (unique prime factorization in $\mathbb Z$, `p. 324`), while lattice
  point counting in $\mathbb R^d$ enters only in Appendix A's classical proof of Dirichlet's $S$-unit
  theorem (`pp. 562–565`) [Paper; Masullo pp. 324, 562–565].
- **Where Alpöge needs Behrend's sphere:** Because Alpöge's Frobenius elements act inside a **finite
  abelian $2$-group** $A_0 \cong \mathbb Z/n_0\mathbb Z$ (where every element has finite order dividing
  $2^e$ and logarithms of primes play no role!), preventing multi-hit collisions along length-$L_w$
  orbit windows requires genuine **additive combinatorics in $\mathbb Z$** lifted via strict Euclidean
  convexity of spheres in $\mathbb Z^S$!

---

## 17.6 Lean counterpart for this chapter

| Declaration | File:line | Mathematical content / role in Sections 17.3–17.4 | Tag |
|---|---|---|---|
| `Behrend.box`, `Behrend.sphere`, `Behrend.map`, `threeAPFree_image_sphere`, `exists_large_sphere_aux`, `Behrend.exists_large_sphere`, `Behrend.roth_lower_bound` | `Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean:97,110,133,186,237,245,481` | Definition 17.1 & Theorem 17.2(3): Mathlib's discrete box $\{0,\dots,d-1\}^S$, sphere $\sum v_m^2 = k$, base-$B$ homomorphism, and pigeonhole existence of a sphere of size $\ge d^S / (S d^2)$. | [Lean, read] |
| `Bl.general_b_fact_second_last.goal1` | `src/Lemmata/GeneralBFactSecondLast/Imports.lean:5` | Lemma 17.1(1): carry-free signed base-$B$ uniqueness ($\lvert c_m \rvert < B,\ \sum c_m B^m = 0 \implies c_m = 0$; archive import cone 0). | [Lean, read] |
| `NoRel`, `InTranslate`, `HostThickOrbit`, `HostThickExists`, `HostTops`, `HostOrdinary`, `HostConductor`, `HostEta` | `src/Formalism/FrobeniusOrbits/HostThickExists.lean:13,18,22,30,40,61,82,92` | Definition 17.2(1–3): bounded-ratio relation-freeness $j(s_2-s_1) \neq i(s_3-s_1)$, $\le 2$ orbit-window hit contract, and subexponential `NoRel` existence (cone 5). | [Lean, read] |
| `coeff_zero`, `map_lt`, `sphere_rel`, `cast_map`, `noRel_image`, `card_image`, `hostThickExists` | `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickExists.lean:11,15,36,74,85,146,181` | Lemma 17.1(2) & Theorem 17.2: proves strict sphere convexity `sphere_rel`, base-$4Ld$ `noRel_image`, and `HostThickExists` with explicit constant $C = 32$ (cone 7). | [Lean, read] |
| `bound_aux`, `int_mul_lt_of_le_four_mul`, `ThickOrbit.key`, `part_one`, `part_two`, `hostThickOrbit` | `src/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ThickOrbit.lean:9,15,21,71,96,132` | Proposition 17.3(1): proves $\le 2$ hits per length-$L$ window when $\operatorname{ord}(h) > 4L$ and $\le 1$ hit on the entire coset when $\operatorname{ord}(h) \le 4L$ (cone 6). | [Lean, read] |
| `Frame`, `Frame.A`, `a0`, `n0`, `o`, `dig`, `GG`, `Psi`, `placeOf`, `tau1`, `tau2`, `natCard_GG`; `Frame.thick_key`, `Frame.hostThickOrbit` | `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ZsmulGeneratorEqZeroOfProjection.lean:15,29,61,68,70,72,89,112,118,120,122,137`; `src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/FrameFacts.lean:714,821` | Definition 17.2(4) & Proposition 17.3(1): host abelian frame `Frame`, cyclic subgroup `A0 = ⟨a0⟩` of order `n0`, two CM sheets `tau1`/`tau2`, and lift of `hostThickOrbit` to `Frame.A` (cones 3 and 32). | [Lean, read] |
| `Ranks`; `PrimeClass`, `Host`, `topPlaces`, `thickPlaces`, `IsThin`, `secondSet_card_lower_bound`, `FactTopsThick` | `src/Formalism/LocalRingCardinality/Params.lean:6`; `src/Formalism/LocalRingCardinality/DataHost.lean:24,39,129,133,136,165,193` | Definition 17.3(1–2): chain rank tuple `Ranks` and concrete `Host R` partitioning `R.Psi` into `topPlaces`, `thickPlaces` (built from `T2`), and `IsThin` (cones 5 and 33). | [Lean, read] |
| `hE`, `KE`, `dE`; `thickFrame2_card`, `thickFrame2_large`, `thickFrame2`; `topsChoiceH` | `src/Development/AutomorphicArithmetic/ThickFrames/MarkedLow.lean:23,25,29`; `src/Development/AutomorphicArithmetic/ThickFrames/ThickFrame2Large.lean:7,18,29`; `src/Development/AutomorphicArithmetic/ThickFrames/topsChoiceH.lean:30` | Theorem 17.4(1–2): weighted AM–GM with $\delta = \varepsilon/(3C)$ yielding $C_T = 64$, $x^{-\varepsilon}\,\varphi.\mathrm{ord} \le \lvert T_2 \rvert$, $4 L_w \lvert T_2 \rvert \le n_0$, and Bernoulli top-place selection (cones 5, 41, 385). | [Lean, read] |
| `ThinOK`, `thinScales_iff_hostBound`, `HostGood`, `HostExW`; `FieldRows`, `Choices`, `HostNF`, `exists_host`; `hof_Lwv_le`, `hof_thick`, `hostOfFieldOf`; `hostOfField`, `supplyOfAdm` | `src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ThinScalesIffHostBound.lean:61,65,101,120`; `src/Development/AutomorphicArithmetic/CoprimeRanks/SecondSetNoRelation.lean:13,23,55,100`; `src/Development/AutomorphicArithmetic/ShortNorms/hostOfFieldOf.lean:58,71,159`; `src/Development/AutomorphicArithmetic/CharacterBoxes/HostOfField.lean:8,17` | Definition 17.3(3) & Theorem 17.4(2): assembles `T2`, `TT`, `ccK`, and `levelPrimes` into a scale-admissible `Host R` (`HostGood`) feeding `supplyChi` (`HostOfField` cone 1,314; see §§17.4.6–9 for the local R3 readings). | [Lean, read] |
| `PrimesRel`, `primesRel_holds`, `primesInProgressions_relativeError` | `src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ZerosDisc.lean:35`; `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PrimesInProgressionsRelativeError.lean:22`; `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PrimesInProgressionsRelativeErrorStatement.lean:8` | Relative prime count and assembly from quantitative inputs. | [Lean, read] |
| `primesAPInterval_of_primesRel`, `shortIntervalLowerBound`, `shortIntervalImpliesProgressions_statement` | `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PrimesAPIntervalOfPrimesRel.lean:12`; `src/Formalism/GL3MeanSquares/HookFormulaTorsion/GlobalBoundRefinements.lean:222,366` | Relative error yields an interval count at polynomial scales. | [Lean, read] |
| `SmallOne`, `smallOne_of`, `smallOne`, `exists_three_primes_one_mod_le_rpow`, `mod_small`, `levelData` | `src/Development/AutomorphicArithmetic/ShortNorms/ShortNorm.lean:13`; `src/Development/AutomorphicArithmetic/ShortNorms/SmallOneOf.lean:8`; `src/Development/AutomorphicArithmetic/ShortNorms/Primes.lean:7`; `src/Development/AutomorphicArithmetic/ShortNorms/ExistsThreePrimesOneModLeRpow.lean:10`; `src/Development/AutomorphicArithmetic/ShortNorms/levelData.lean:10,36` | One witness becomes three, with a common scale bound. | [Lean, read] |
| `split_of_one_mod` | `src/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NcardPrimesOverOfStabilizer.lean:73` | Congruence pays the splitting clauses in the host. | [Lean, read] |
| `exceptionalDirichletZero_unique_zeroFreeRegion`, `chebyshevPsiProgression_relative_error`, `primeCount_relative_error_of_psi_relative_error` | `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExceptionalDirichletZeroUniqueZeroFreeRegionStatement.lean:8`; `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ChebyshevPsiProgressionRelativeErrorStatement.lean:8`; `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PrimeCountRelativeErrorOfPsiRelativeErrorStatement.lean:8` | Analytic inputs to `PrimesRel`. | [Lean], deeper proofs [Open] |
| **psi_exceptional**, **contour**, **exists_line**, **shift** | src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassFamilyPsiWithExceptionalZero.lean:14,160,181,438 | §17.4.11, ray-class Perron contour and uniform endpoints | [Lean, read], local R3 |
| **LogDerivZeros.main**, `exists_factor`, `norm_logDeriv_le`, `norm_le_of_sphere`, `norm_one_sub_conj_mul`; `exists_factor_order`; **HkLocal.logDeriv_local**, `analyticOrderNatAt_comp_affine` | src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormOneSubConjMul.lean:19,49,108,117,125; src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsFactorOrder.lean:7; src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassLFunctionLogDerivLocalFormula.lean:11,21 | §17.4.12, unit-disk zero count and Borel–Carathéodory remainder with $C(r,R)=1/c_1+A(1+c_2/c_1)$, then the affine specialization $r=5/7$, $R=6/7$, $\rho=7/10$ giving `rayClassLFunction_logDeriv_local_formula` with $C=12C_0$ | [Lean, read], local R3; continuation in §17.4.13 and Euler supply in §17.4.14 |
| **RayCont.continuation_growth** and **rayClassLFunctionFamily_continuation_growth** | src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassLFunctionFamilyContinuationGrowth.lean:206–249 and src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassLFunctionFamilyContinuationGrowthStatement.lean:8–9 | §17.4.13, class-count Mellin continuation and closed disk growth | [Lean, read], local R3 |
| **Hk.LogDeriv.logDeriv_F** and **rayClassFamily_logDeriv_re_gt_one** | src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassFamilyLogDerivReGtOne.lean:13–294; src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassFamilyLogDerivReGtOneStatement.lean:8–9; src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TsumOneDivRpowLe.lean:6–60 | §17.4.14, half-plane lower bound and weighted series, with the center and log budget in the local consumer | [Lean, read], local R3 |
| **LSeries_hasDerivAt**, `LSeriesSummable_logMul_and_hasDerivAt`, `LSeries_iteratedDeriv` | Mathlib `NumberTheory/LSeries/Deriv.lean:42–115,124–144` at the A2 pin | [§17.4.14.1](#174141-why-dirichlet-series-can-be-differentiated-term-by-term), termwise differentiation strictly to the right of the absolute abscissa | [Lean, read], local R3 |
| **`card_ray_le`**, **`rayCountTheta`**, **`aRay_eq_ncard_qForm`** | `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLFamRay.lean:50–63,97–123`; `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayCountThetaFibreCount.lean:11–121`; `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RayClassIdealCountEqNcardShiftedBinaryForm.lean:183–343` | [Lean, read] Fixed modulus, size, norm fibres and theta estimates for the concrete family. |
| `Ideal.finite_setOfPred_absNorm_eq`, `Ideal.finite_setOfPred_absNorm_le` | Pinned Mathlib `RingTheory/Ideal/Norm/AbsNorm.lean:420–446` | Fixed and bounded norm finiteness for the divisor and class-fibre finsets in §17.4.16. [§17.4.27](#17427-finitely-many-ideals-of-fixed-or-bounded-absolute-norm) | [Lean, read], local R3 |
| **`lamRay_props`**, **`aRay_mul_log`**, **`conv_real_char`** | `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumLamIdealLe.lean:135–170`; `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumLamIdealLe.lean:38–80`; `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteIdealsIn.lean:82–134`; `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConvRealChar.lean:339–416` | §17.4.16, ideal-weight support and the $2\Lambda$ bound, the divisor convolution identity, and the real-character square | [Lean, read], local R3 |
| `exists_ideal_in_class_of_norm_le_sqrt_discr`, `classNumber_le_sqrt_discr_mul_pow_pred`, `plane_lattice_short_basis` | `Proofs/CovolumeBounds/ExistsIdealInClassOfNormLeSqrtDiscr.lean:247–284`, `Proofs/GlobalInterpolation/PlaneLatticeShortBasisOfBoundPowTwo.lean:6–89` under `src/Development/AbelianVarietyTheory/` | Ordinary-class size and geometry of the fixed inverse ray ideal. [§17.4.17](#17417-small-ideal-representatives-and-short-bases-at-a-fixed-modulus) | [Lean, read], local R3 |
| `basisOfFractionalIdeal`, `det_basisOfFractionalIdeal_eq_absNorm`, `FractionalIdeal.abs_det_basis_change` | Pinned Mathlib `NumberField/FractionalIdeal.lean:73–114`, `RingTheory/FractionalIdeal/Norm.lean:108–130`, consumer `CanonicalEmbedding/Basic.lean:742` | Absolute ideal norm from the integral quotient determinant and the denominator. [§17.4.18.1](#174181-why-ideal-norm-is-a-covolume-ratio) | [Lean, read], author-level local R3 |
| `covolume_idealLattice`, `convexBodySum_volume`, `exists_ne_zero_mem_ideal_of_norm_le` | Pinned Mathlib `Discriminant/Basic.lean:135–193`, `CanonicalEmbedding/ConvexBody.lean:377–426,583–614` | Mixed ideal covolume, exact volume and critical lattice point. [§17.4.18](#17418-minkowski-volume-and-small-ordinary-class-representatives) | [Lean, read], local R3 |
| `exists_imagQuad_integers`, `rayData`, `equivRayGroup_rcl` | `ExistsImagQuadIntegers.lean:38–126`, `NonemptyRayDataOfNeZero.lean:155–213,254–280`, consumer `ExistsLFamRay.lean:76–84,97–123` | Same field, root, discriminant and modulus in the class map, count, theta and weights. [§17.4.19](#17419-the-integral-model-and-canonical-raydata) | [Lean, read], local R3 |
| `ClassGroup.mk0_eq_one_iff`, `coeSubmodule_isPrincipal`, `RayCl.exists_compl`, `RayCl.exists_inv`, `mul_right_cancel₀` | Pinned Mathlib `ClassGroup/Basic.lean:354–403`, `Localization/Submodule.lean:100–127`, `DedekindDomain/Ideal/Basic.lean:181–215,314–355,384–386`; A2 `NonemptyRayDataOfNeZero.lean:55–66,98–139` | Identity-class generator descent, Dedekind complement cancellation and two-multiplier ray equivalences. [§17.4.20](#17420-from-the-identity-ideal-class-to-ray-multipliers) | [Lean, read], local R3 |
| `coe_ideal_mul_inv`, `FractionalIdeal.isNoetherian`, `mem_integralClosure_iff_mem_fg`, `IsIntegral.of_finite` | Pinned Mathlib `DedekindDomain/Ideal/Basic.lean:186–215`, `FractionalIdeal/Operations.lean:741–761,844–886`, `IntegralClosure/Algebra/Basic.lean:58–122`, `Charpoly/LinearMap.lean:139–244` | Finite-subalgebra and Noetherian-container integrality step $J^{-1}\le 1$ in Dedekind ideal inversion. [§17.4.21](#17421-finite-modules-and-the-integrality-step-in-ideal-inversion) | [Lean, read], local R3 |
| `Submodule.natAbs_det_equiv`, `Ideal.absNorm_ne_zero_iff`, `absNorm_span_singleton`, `absNorm_eq_zero_iff`, `RayCl.finite_quot` | Pinned Mathlib `FreeModule/Finite/CardQuotient.lean:33–80`, `Ideal/Norm/AbsNorm.lean:228–233,299–338`; A2 `NonemptyRayDataOfNeZero.lean:68–74,199–202` | Smith lattice index, principal determinant norm, finite nonzero quotients and `RayData.fin`. [§17.4.22](#17422-finite-ideal-quotients-and-the-absolute-norm) | [Lean, read], local R3 |
| `cardQuot_mul_of_coprime`, `cardQuot_pow_of_prime`, `cardQuot_mul`, `Ideal.absNorm`, `absNorm_dvd_absNorm_of_le` | Pinned Mathlib `Ideal/Norm/AbsNorm.lean:93–97,102–149,152–182,187–208,232–233`, `UniqueFactorizationDomain/Multiplicative.lean:93–166`; consumer `RayClassIdealCountEqNcardShiftedBinaryForm.lean:190–193,213–241,260–343` | One-dimensional prime-power residue layers, CRT, norm multiplicativity and area/fibre normalization. [§17.4.23](#17423-multiplicativity-of-the-absolute-ideal-norm) | [Lean, read], local R3 |
| `ExistsPrimeMemHeightOneSpectrum.target`, `FewPrimes.few_primes`, `prime_ideals_counting_bounds`, `normPrimes_short_interval` | `ExistsPrimeMemHeightOneSpectrum.lean:5–40`, `PrimeIdealsCountingBounds.lean:10–127`, `NormPrimesShortIntervalLower.lean:93–218`, `GlobalBoundRefinements.lean:137–194`, `SumLamIdealLe.lean:23` under `src/` | Rational-prime descent, quadratic prime-ideal norm fibres, $\pi_2(X)\le\sqrt X$, $\eta(X)\le 3\log B$, and $M\ge 1$ vs $M\ge 3$ interval routes. [§17.4.24](#17424-prime-ideal-norm-fibres-and-the-cost-of-removing-higher-residue-degrees) | [Lean, read], local R3 |
| `log_conductor_mul_height_le_of_pageN` | `src/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/LogConductorMulHeightLeOfPageN.lean:6` | Theorem 17.4(3): proves $\log(N \cdot t) \le 2 x^{\varepsilon/4}$ from $N \le 2^{e+2} m q d$, `PageN eps x e`, $t \le x^{C_t}$, and $\log(qd) \le x^{\varepsilon/4}$ (cone 21, called in `src/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/AdmissibleOfPageN.lean:49`). | [Lean, read] |
| `no_three`, `no_three_consecutive_thick_places`; `LongWindow.main`; `thick_density_le`; `FinalE.trivStab` | `src/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/NoThreeConsecutiveThickPlaces.lean:28,222`; `src/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AtMostTwoThickInWindowLongOrbit.lean:27`; `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickSetDensityLeInvFourLw.lean:7`; `src/Formalism/BehrendSets/FinalE.lean:12` | Proposition 17.3(2) & Section 17.1.2: downstream $\le 2$-hit window and $\le 1/(4L_w)$ density consumers of `Host.T2`, contrasted with the misfiled torsion-freeness export `BehrendSets.FinalE.trivStab` (cones 333, 480, 191, 12). | [Lean, read] |

**Summary of the chapter.** To prevent local Frobenius orbits along the unitary chain from clustering
while keeping coset-averaging losses subexponential, every CM host `H : Host R` (`src/Formalism/LocalRingCardinality/DataHost.lean:39`)
equips its $-1$ CM sheet $\tau_2(R.A)$ with a translated subset `thickPlaces` built from a finite set
$T_2 \subset \mathbb N$ satisfying `NoRel T2 Lw` ($j(s_2 - s_1) \neq i(s_3 - s_1)$ for
$0 < \lvert i \rvert, \lvert j \rvert \le L_w, i \neq j$) and $4 L_w s < n_0$ [Lean, read]. In
`ThickExists.lean` (Theorem 17.2), the archive imports Mathlib's pigeonhole sphere lemma
`Behrend.exists_large_sphere` `[Behrend1946]`, proves by strict Euclidean convexity (`sphere_rel`)
and signed carry-free base-$4 L_w d$ uniqueness (`src/Lemmata/GeneralBFactSecondLast/Imports.lean:5`, Lemma 17.1) that sphere encodings
satisfy `NoRel`, and achieves cardinality $\ge \frac{n_0}{L_w}\exp(-32\sqrt{\log n_0 \cdot \log L_w})$.
`ThickOrbit.lean` and `FrameFacts.lean` (Proposition 17.3) turn `NoRel` and $4 L_w s < n_0$ into the
hard cap of **at most $2$ thick places** in any length-$L_w$ long-orbit window (and **at most $1$**
in any short-orbit coset), while `ThickFrame2Large.lean` and `hostOfFieldOf.lean` (Theorem 17.4) apply
weighted AM–GM ($\delta = \varepsilon/96 \implies C_T = 64$) to guarantee $\lvert T_2 \rvert \ge x^{-\varepsilon}\,\varphi.\mathrm{ord}$
at $L_w = \mathrm{Lwv}(s) \asymp \log x$ and assemble `HostOfField` on the main spine of `src/Main.lean`!
