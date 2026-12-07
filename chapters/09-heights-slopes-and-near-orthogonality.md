# Chapter 9. Heights, slopes, and near-orthogonality

> **Status tags used in this chapter:** `[Lean, read]` for definitions and `sorry`-free proofs read
> in full across `LatticeSlopes/`, `HarderNarasimhan/`, `DivisionHeightBoundStatement.lean`,
> `src/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/GlobalBoundRefinements.lean`, `GlobalTheoremInputs.lean`, `TieGlobal.lean`, `ThirdPlaceSeries/LinkG.lean`,
> `ThirdPlaceSeries/LinkAltAltBis.lean`, `GlobalInterpolation/LinkGl.lean`, and `ThirdPlaceSeries/Link.lean`
> (`R3`), for the specified local polar and ratio bodies in §§9.4.6–7, and for the local translation and two-limit bodies cited in §9.4.26,
> the compact-dual coordinate-density chain cited in §9.4.27, the tensor comparison bodies cited in §9.4.28, the polar weighted-integrability bodies cited in §9.4.29,
> the Gram predicates and Schur/Haar bodies cited in §9.4.36, and the flag normal-form bridge, isotropic quotient alignment `tj_tie`, and `AmpOK` clause interface cited in §9.4.37, with the degenerate branch proved in §9.4.38 and the common-direction branch in §9.4.39, the disjoint nonzero-minor branch in §9.4.40, the zero-index production and its two consumers in [§9.4.41](#9441-the-identity-parameters-of-a-repeated-flag), the scalar arithmetic in [§9.4.42](#9442-how-the-same-flag-scalar-becomes-a-root-of-unity), the two-prime scalar identity in [§9.4.43](#9443-how-two-residue-characteristics-force-a-root-of-unity-to-be-one), the integral flag lift and final identity call in [§9.4.44](#9444-lifting-a-unitriangular-flag-change-in-the-same-hermitian-lattice), the Dedekind quotient projection in [§9.4.45](#9445-saturation-and-integral-projection-over-a-dedekind-domain), and the tensor vanishing and scalar equation bodies in [§9.4.46](#9446-how-a-tensor-zero-gives-finite-coefficient-relations), and the character duality and Lambek criterion in [§9.4.47](#flatness-and-character-extension);
> `[Lean]` for statement-level inspections of deep period, flag normal-form inputs outside the cited readings, and archimedean sub-packages (`R2`);
> `[Paper]` for citations to Alpöge's `remark.pdf`, classical representation/Hermitian-form sources, and Masullo's draft; `[Community]` for public
> community guides; `[Expository]` for classical Arakelov/theta-period background and worked examples;
> `[Open]` for unread deep proof cones (`12,612` to `15,578` modules) and unconstructed structural hypotheses (`AmpOK`, `AmpF`, `ATie`).

In Chapter 8 we saw how $m$ composed theta lifts accumulate high $\mathfrak p_w$-adic divisibility
at places $w$ of the CM host field $E$ lying over inert rational primes (`Conclusion1`,
`src/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean:97`) [Lean, read]. Local divisibility by itself, however, proves nothing:
inside the completion $E_w$, the number $0$ is divisible by $\mathfrak p_w^N$ for every $N \ge 1$,
and even a nonzero global algebraic integer $x \in \mathcal O_E$ can be divisible by a huge prime
power if its archimedean absolute values $\lvert \sigma(x) \rvert_\infty$ are allowed to grow just as
fast!

To extract a global numerical inequality — bounding `ASK` from above by `MAIN` plus controlled errors
— we need the number-field analogue of $\sum_P \operatorname{ord}_P(\Phi) \le \deg(\Phi)$ in
Stepanov's polynomial proof. In the Lean archive, this local-to-global engine is split across two
nodes:

- **Node P9 (`SlopeIneq`, `height_chain`, `divisor_inequality_explicit`):** J.-B. Bost's Arakelov
  slope inequality `[Bost1996]`, `[Bost2001]` (building on Gillet–Soulé arithmetic intersection
  theory `[GilletSoule1990]`), formalized from scratch in `LatticeSlopes/` and `HarderNarasimhan/`
  with **tiny import cones (`1` to `763` modules) that we have read and verified in full (`R3`)**
  [Lean, read]!
- **Node P10 (`FrameHerm`, `LinkS`, `LinkG`, `LinkDIV`):** the Hilbert–Schmidt near-orthogonality
  inequality on almost-orthogonal period frames (`StatementFrame.lean`, `R3`) and the global
  automorphic/gain interfaces (`GlobalTheoremInputs.lean`, `R3` at interface level; `12,612`–`15,578`
  modules in the deep Rallis / Siegel–Weil / Chowla–Selberg proof cones, `R2`) [Lean, read] / [Lean].

---

## 9.1 Motivation: from the product formula $\prod_v \lvert x \rvert_v = 1$ to Bost's slope inequality

Start in rank $1$ over $\mathbb Q$ [Expository]. Suppose $x \in \mathbb Z$ is **nonzero**, satisfies
$p_1^{a_1}\cdots p_r^{a_r} \mid x$ at finite primes, and has archimedean size $\lvert x \rvert_\infty \le C$.
Taking logarithms of $\prod_i p_i^{a_i} \le \lvert x \rvert_\infty \le C$ immediately yields
**Liouville's fundamental inequality**:
$$\sum_{i=1}^r a_i \log p_i \le \log C.$$
Look at how Arakelov geometry rewrites this one-line inequality in the language of **Hermitian
lattices** `[GilletSoule1990]`, `[Bost1996]` [Expository]:

- Equip $V_1 = \mathbb R$ with the standard norm $\lVert 1 \rVert_1 = 1$ (lattice $L_1 = \mathbb Z$,
  covolume $1$, Arakelov degree $\widehat{\deg}(L_1) := -\log\operatorname{covol}(L_1) = 0$).
- Equip $V_2 = \mathbb R$ with the norm $\lVert 1 \rVert_2 = 1$, and let $M \subset L_2 = \mathbb Z$
  be the sublattice $M := N\mathbb Z$ where $N = \prod_i p_i^{a_i}$; its covolume is $N$, so its
  Arakelov degree is $\widehat{\deg}(M) = -\log N$, while $\widehat{\deg}(L_2) = 0$, or equivalently
  if we rescale the target lattice to $L_2' := N\mathbb Z$, multiplication by $x$ is a **nonzero**
  $\mathbb Z$-linear map $T : \mathbb Z \to N\mathbb Z$ ($1 \mapsto x \in N\mathbb Z$) of archimedean
  operator norm $\lVert T \rVert_{\mathrm{op}} = \lvert x \rvert_\infty \le C$.
- Comparing degrees of $L_1 = \mathbb Z$ ($\widehat{\deg} = 0$) and $L_2' = N\mathbb Z$
  ($\widehat{\deg} = -\log N$) says:
  $$\widehat{\deg}(L_1) \le \widehat{\deg}(L_2') + \log \lVert T \rVert_{\mathrm{op}}
  \iff 0 \le -\log N + \log C \iff \sum_{i=1}^r a_i \log p_i \le \log C!$$

Why can we **not** just write $\widehat{\deg}(L_1) \le \widehat{\deg}(L_2) + r \log\lVert T \rVert_{\mathrm{op}}$
when $T : L_1 \to L_2$ is a nonzero map between lattices of **rank $r > 1$**?

Try $r = 2$! Take $L_1 = \mathbb Z^2$ ($\widehat{\deg} = 0$) and $L_2 = p^{100}\mathbb Z \oplus p^{-1000}\mathbb Z$
($\widehat{\deg}(L_2) = -\log(p^{-900}) = 900\log p \gg 0$), and let $T(u, v) = (p^{100} u, 0)$ have
image inside the **tiny-degree** first summand $p^{100}\mathbb Z$ ($\widehat{\deg} = -100\log p$) while
completely missing the huge-degree second summand $p^{-1000}\mathbb Z$! Looking only at total degrees
$\widehat{\deg}(L_1)$ and $\widehat{\deg}(L_2)$ tells you nothing when $T$ drops rank or lands in an
unbalanced sublattice!

**Bost's slope inequality** (`[Bost1996]`, §4.1; `[Bost2001]`, §3.2; formalized as `Formalism.HN.SlopeIneq`
at `src/Formalism/HarderNarasimhan/Statement.lean:91`) [Lean, read] solves both problems at once by
introducing the **normalized slope** $\mu(L) := \frac{\widehat{\deg}(L)}{\operatorname{rk}(L)}$, the
**maximum sublattice slope** $\mu_{\max}(L) := \sup_{0 \neq S \subseteq L} \mu(S)$, and the **minimum
quotient slope** $\mu_{\min}(L) := \inf_{Q \neq 0} \mu(Q)$:

1. For **any** nonzero map $T : L_1 \to L_2$ of operator norm $\lVert T \rVert_{\mathrm{op}} \le K$,
   its image $\operatorname{im}(T) \subseteq L_2$ satisfies
   $$\mu_{\min}(L_1) - \log K \le \mu_{\min}\bigl(\operatorname{im}(T)\bigr) \le \mu\bigl(\operatorname{im}(T)\bigr) \le \mu_{\max}(L_2)$$
   (`SlopeIneq`, `src/Formalism/HarderNarasimhan/Statement.lean:91`, and `imageStep`, `src/Formalism/HarderNarasimhan/FinalCor.lean:9`) [Lean, read]!
2. Better yet, if we construct $u$ **nearly orthogonal** vectors $v_1, \dots, v_u \in \operatorname{im}(T)$
   whose Gram matrix $\bigl(\langle v_i, v_j \rangle\bigr)_{1 \le i, j \le u}$ has positive diagonal
   and exponentially tiny off-diagonal defect (`LinkS`), then those $u$ vectors **cannot collapse into
   a low-rank subspace** — they force $\operatorname{im}(T)$ to carry $u$ independent directions of
   controlled slope (`FrameHerm`, `src/Formalism/HarderNarasimhan/StatementFrame.lean:11`), turning $u$ units of `ASK` divisibility
   into $u$ units of global height bound!

---

## 9.2 Worked examples

For skew rank-two and rank-three lattices, a stable hexagonal plane, and the construction of the
canonical flag over a number field, see the [Harder–Narasimhan companion](09-harder-narasimhan-slope-filtration.md#worked-examples).

<a id="hermitian-spectral-background"></a>

The finite-dimensional spectral theorem gives orthonormal eigenvector coordinates for the Gram form. Applying the real logarithm to its positive spectrum gives a Hermitian logarithm independent of the basis inside each eigenspace. [The finite-dimensional Hermitian spectral theorem](09-hermitian-spectral-foundation.md)

<a id="harmonic-conjugation-of-matrices"></a>

A common Hermitian metric can balance the Gram logarithms of a finite inverse-paired matrix family with full linear span. The existence proof attains a logarithmic energy minimum and tests it along square-zero variations. [Harmonic conjugation and logarithmic energy](09-harmonic-conjugation-and-energy.md)

<a id="finite-dimensional-logarithmic-compression"></a>

The [logarithmic compression companion](09-logarithms-and-compression.md) compares the
log determinant of a restricted Gram form with the trace of the restricted Hermitian logarithm.
Its equality case supplies the invariant-subspace step in the archive's harmonic splitting argument.
The [arithmetic degree companion](09-arithmetic-degree-product-identities.md) shows how finite indices and fibre Gram determinants multiply in a saturated short exact sequence. [Integral frames and arithmetic degree](09-integral-frames-and-arithmetic-degree.md) explains how to choose a finite-index frame on a projective module and evaluate the same degree in any full frame.

Let us work out two concrete rank-$2$ examples by hand, directly mirroring two explicit `example` /
test constructions built inside the Lean archive itself [Lean, read]!

### 9.2.1 The Harder–Narasimhan polygon of $L_x = \mathbb Z e_0 \oplus \mathbb Z(2 e_1)$ (`src/Formalism/HarderNarasimhan/HarderNarasimhanProofs/Example.lean`)

In `src/Formalism/HarderNarasimhan/HarderNarasimhanProofs/Example.lean:18–351` [Lean, read], the
archive constructs a complete worked Euclidean lattice example `polygon_worked_example : Example`.
Equip $V = \mathbb R^2$ with its standard orthonormal basis $(e_0, e_1)$, and consider the rank-$2$
lattice
$$L_x := \mathbb Z\,e_0 \oplus \mathbb Z\,(2 e_1).$$

Compute its invariants by hand (`src/Formalism/HarderNarasimhan/HarderNarasimhanProofs/Example.lean:92–351`):

1. **Covolume, degree, and total slope:** The fundamental rectangle $[0, 1] \times [0, 2]$ has
   Euclidean volume $\operatorname{covol}(L_x) = 2$ (`covol_Lx`, `:92`), so
   $$\widehat{\deg}(L_x) = -\log 2, \qquad \mu(L_x) = \frac{\widehat{\deg}(L_x)}{2} = -\frac{1}{2}\log 2.$$
2. **Every nonzero saturated rank-$1$ sublattice $S \subset L_x$:** A primitive vector in $L_x$ has
   the form $v = a\,e_0 + b\,(2 e_1) = (a, 2b)$ with $(a, b) \in \mathbb Z^2 \setminus \{(0, 0)\}$ and
   $\gcd(a, b) = 1$. Its Euclidean length is $\lVert v \rVert = \sqrt{a^2 + 4 b^2} \ge 1$ (attained at
   $(a, b) = (\pm 1, 0)$, i.e., $S_1 = \mathbb Z\,e_0$), so
   $$\mu\bigl(\mathbb Z v\bigr) = \widehat{\deg}\bigl(\mathbb Z v\bigr) = -\log\sqrt{a^2 + 4b^2} \le 0,
   \qquad\text{with equality at } S_1 = \mathbb Z\,e_0.$$
   Hence **$\mu_{\max}(L_x) = 0$**, achieved uniquely by $S_1 = \mathbb Z\,e_0$!
3. **Quotient slope $\mu_{\min}(L_x)$ and Harder–Narasimhan filtration:** Orthogonal projection of
   $L_x$ onto $S_1^\perp = \mathbb R\,e_1$ gives the rank-$1$ quotient lattice $Q_1 = L_x / S_1 \cong \mathbb Z\,(2 e_1)$
   of covolume $2$ and slope $\mu(Q_1) = -\log 2$. For any other rank-$1$ quotient $L_x / \mathbb Z(a, 2b)$
   ($\gcd(a,b)=1$), exactness of covolumes $\operatorname{covol}(L_x) = \operatorname{covol}(S)\operatorname{covol}(L_x/S)$
   gives
   $$\mu(L_x / S) = \widehat{\deg}(L_x) - \widehat{\deg}(S) = -\log 2 + \frac{1}{2}\log(a^2 + 4b^2) \ge -\log 2$$
   (attained at $(a, b) = (\pm 1, 0)$). Thus **$\mu_{\min}(L_x) = -\log 2$**, and the
   Harder–Narasimhan filtration $0 \subsetneq \mathbb Z e_0 \subsetneq L_x$ has decreasing slopes
   $(0,\ -\log 2)$, whose sum $0 + (-\log 2) = -\log 2$ recovers $\widehat{\deg}(L_x)$
   (`polygon_worked_example`, `src/Formalism/HarderNarasimhan/HarderNarasimhanProofs/Example.lean:351`) [Lean, read]!

### 9.2.2 Rank-$2$ near-orthogonality versus collapse, and why metric ties cannot slip (`not_tied_two`)

Now test Bost's inequality on two rank-$2$ maps $T : \mathbb Z^2 \to 3^4 \mathbb Z^2$ from standard
$L_1 = \mathbb Z^2$ ($\mu_{\min}(L_1) = 0$) into $L_2 = 3^4 \mathbb Z^2$ ($\mu_{\max}(L_2) = -4\log 3$),
each sending the basis vectors $e_1, e_2$ to columns $v_1 = T(e_1), v_2 = T(e_2) \in 3^4 \mathbb Z^2$
of Euclidean length $\le C$ [Expository]:

- **Collapsed (collinear) columns:** Suppose $v_1 = v_2 = (81, 0)$ ($\lVert v_i \rVert = 81 = 3^4$).
  Here $\langle v_1, v_2 \rangle = 81^2$ is **not** small — the two columns are parallel! So
  $\operatorname{im}(T) = \mathbb Z\,(81, 0)$ has **rank $1$**, not rank $2$, and we extract only
  **one** copy of $4\log 3 \le \log C$, not two!
- **Nearly orthogonal columns:** Suppose $v_1, v_2 \in 3^4 \mathbb Z^2$ satisfy $\lVert v_1 \rVert, \lVert v_2 \rVert \le C$
  and $\lvert \langle v_1, v_2 \rangle \rvert \le \eta C^2$ with $\eta$ tiny (or better:
  $\lVert v_1 \rVert^2, \lVert v_2 \rVert^2 \ge b$ and $\lvert \langle v_1, v_2 \rangle \rvert \le \eta b$
  with $\eta < 1$). Then the $2 \times 2$ Gram determinant is
  $$\det\begin{pmatrix} \lVert v_1 \rVert^2 & \langle v_1, v_2 \rangle \\ \langle v_2, v_1 \rangle & \lVert v_2 \rVert^2 \end{pmatrix}
  \ge b^2(1 - \eta^2) > 0!$$
  Positivity of the Gram determinant **forces $\operatorname{rk}(\operatorname{im} T) = 2$**; even
  quantitatively, since $\operatorname{im}(T) \subseteq 3^4 \mathbb Z^2$ has covolume at least
  $(3^4)^2 = 3^8$, Hadamard's inequality $3^{16} \le \operatorname{covol}(\operatorname{im} T)^2 \le \lVert v_1 \rVert^2 \lVert v_2 \rVert^2 \le C^4$
  yields **$2 \times 4\log 3 = 8\log 3 \le 2\log C$** — **both** columns pay their full $3$-adic
  divisibility into the global bound!

*(Sanity check inside `src/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean:1425–1860`.)* At the bottom of
`DivisionHeightBoundStatement.lean`, the archive includes four concrete `R3` sanity checks over a
three-place model `K_3` [Lean, read]: `toyCoreOne_divClauses` (`:1425`) and `clauses_shift` (`:1589`)
verify that `DivClauses` is inhabited on a concrete lattice chain; `height_three` (`:1647`) checks a
$2$-step composite with operator scales $2$ and $2^{-1}$ bounded via the logarithmic bound vector
`![2, -1]` ($2^2 = 4 \le e^2$ and $(2^{-1})^2 = \frac{1}{4} \le e^{-1}$), whose sum $2 + (-1) = 1$
bounds the composite height; and `not_tied_two` (`:1816`) proves `IsEmpty (ChainTie ...)`
when an intermediate Hermitian metric is mis-scaled by a factor of $2$, confirming that `ChainTie`
genuinely enforces compatibility between consecutive steps!

---

## 9.3 Definitions

We now record the exact Lean definitions of nodes **P9** and **P10**.

### 9.3.1 Euclidean and Arakelov Hermitian lattices, $\mu_{\max}$, $\mu_{\min}$, and `SlopeIneq`

The archive develops Harder–Narasimhan and Bost slope theory cleanly in two stages: first for general
Euclidean lattices in finite-dimensional real inner-product spaces (`LatticeSlopes/` and
`HarderNarasimhan/Statement.lean`), and then over all places of a number field $E$ via restriction of
scalars (`HarderNarasimhan/StatementPl.lean`) [Lean, read].

**Definition 9.1 (Lattice degree, slopes $\mu_{\max}, \mu_{\min}$, and `SlopeIneq`, `src/Formalism/LatticeSlopes/Statement.lean:15,21,23,25` and `src/Formalism/HarderNarasimhan/Statement.lean:17,29,32,91`).**
Let $(V, \langle \cdot, \cdot \rangle)$ be a finite-dimensional real (or complex Hermitian) inner
product space, and let $L \subset V$ be a discrete $\mathbb Z$-submodule (`IsLat L`, `:17`, spanning
$\mathbb R \cdot L$ of rank $\operatorname{rk}(L) = \dim_{\mathbb R}(\mathbb R \cdot L)$):

1. **Covolume, Arakelov degree, and slope (`covol`, `rk`, `deg`, `slope`, `src/Formalism/LatticeSlopes/Statement.lean:15, 21, 23, 25`).**
   With respect to any $\mathbb Z$-basis $(b_1, \dots, b_r)$ of $L$, set
   $\operatorname{covol}(L) := \sqrt{\det(\langle b_i, b_j \rangle)_{1 \le i,j \le r}} > 0$
   (with $\operatorname{covol}(0) = 1$), and define [Lean, read]
   $$\widehat{\deg}(L) := -\log\operatorname{covol}(L),
   \qquad
   \mu(L) := \begin{cases} \dfrac{\widehat{\deg}(L)}{\operatorname{rk}(L)} & \text{if } \operatorname{rk}(L) > 0, \\ 0 & \text{if } \operatorname{rk}(L) = 0.\end{cases}$$
2. **Maximum sublattice slope and minimum quotient slope (`muMax`, `muMin`, `src/Formalism/HarderNarasimhan/Statement.lean:29, 32`).**
   For a nonzero lattice $L \neq 0$, define [Lean, read]:
   - $\mu_{\max}(L) := \sup\bigl\{\mu(S) : S \subseteq L\text{ nonzero sublattice}\bigr\}$ (attained by
     a unique maximal destabilizing saturated sublattice `hnStep L`, `HNStep` at `:64`);
   - $\mu_{\min}(L) := \inf\bigl\{\mu(L / S) : S \subsetneq L\text{ saturated proper sublattice}\bigr\}$,
     where the quotient lattice $L / S$ is equipped with the induced metric on $S^\perp \cap (\mathbb R \cdot L)$
     (`quot`, `src/Formalism/LatticeSlopes/Statement.lean:35`; dual to $-\mu_{\max}(L^\vee)$ by `Duality`,
     `src/Formalism/HarderNarasimhan/Statement.lean:119`).
3. **Bost's slope inequality (`Formalism.HN.SlopeIneq`, `src/Formalism/HarderNarasimhan/Statement.lean:91`, and number-field `SlopeIneqMean`, `src/Formalism/HarderNarasimhan/StatementPl.lean:148`).**
   `SlopeIneq : Prop` asserts that for every pair of nonzero lattices $L_1 \subset V_1$, $L_2 \subset V_2$,
   every $K > 0$, and every $\mathbb Z$-linear map $T : V_1 \to V_2$ with $T(L_1) \subseteq L_2$,
   $T(L_1) \neq \{0\}$, and operator norm $\lVert T(v) \rVert \le K \lVert v \rVert$ for all
   $v \in \mathbb R \cdot L_1$ [Lean, read]:
   $$\mu_{\min}(L_1) \le \mu_{\max}(L_2) + \log K,
   \qquad\text{and in fact}\qquad
   \mu_{\min}(L_1) - \log K \le \mu_{\min}\bigl(T(L_1)\bigr)$$
   (`imageStep`, `src/Formalism/HarderNarasimhan/FinalCor.lean:9`). Over a totally complex number field $K$ with `nPl K` infinite
   places $v \in \mathrm{InfinitePlace}(K)$, `src/Formalism/HarderNarasimhan/StatementPl.lean` (`:29, 55, 60, 64, 67, 70, 133, 148`)
   equips finitely generated $\mathcal O_K$-submodules $L \subset V$ with Hermitian Gram matrices
   $X_v$ at the **archimedean** places $v \in \mathrm{InfinitePlace}(K)$, defines the mean
   archimedean logarithmic squared operator norm [Lean, read]
   $$\mathrm{htMap}(b, X, b', X', \varphi) := \frac{1}{\mathrm{nPl}(K)} \sum_{v \in \mathrm{InfinitePlace}(K)} \log\bigl(\mathrm{opNormAt}_v(\varphi)^2\bigr)$$
   (`:60`, summed over infinite places only, with no finite places and no $\log^+$!), records
   archimedean metric rescaling `Twist` (`:133–146`, where scaling $X_v' = c_v X_v$ for $c_v > 0$ at
   $v \in \mathrm{InfinitePlace}(K)$ shifts `slope` by $t = \frac{1}{\mathrm{nPl}(K)}\sum_v \log c_v$
   and `muDef` by $2t$), and states the normalized number-field Bost inequality `SlopeIneqMean`
   (`:148`) [Lean, read]. (Non-Archimedean fractional-ideal lattice shifting $I_u \cdot \Lambda$
   enters separately as `shiftLat Nu sg` in `src/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean:555, 561`.)

#### Homogeneous invariants as fixed tensors

A homogeneous matrix invariant can be written as a sum of coordinates of individually fixed Kronecker rows. The companion proves this from the monomial presentation and the two Reynolds projections. ClassFin then applies rational descent to those rows. [Homogeneous invariants as fixed tensors](09-homogeneous-invariants-as-fixed-tensors.md)

#### Rational descent for fixed tensor rows

The rational descent companion shows that a subspace stable under all coordinatewise complex field automorphisms is spanned by its rational-coordinate vectors. This supplies rational Kronecker fixed rows in the class-finiteness construction after Chapter 13's Hilbert finite-generation step. [Rational descent of invariant spaces](09-rational-descent-of-invariant-spaces.md)

#### Reynolds operators and invariant polynomials

Stable complements give an algebraic projection onto common fixed vectors. The companion proves the direct sum with the span of differences for arbitrary complex vector spaces, and follows its use on matrix polynomials in the archive's class-finiteness development. This is invariant theory background for the Hermitian lattice discussion. [Reynolds operator companion](09-reynolds-from-complements.md)

Given the polynomial Reynolds witness, the ClassFin argument uses Hilbert finiteness to obtain a finite list of homogeneous generators, then expresses their evaluations by invariant tensor coordinates. [Finite-generation proof and ClassFin calls](13-hilbert-finiteness-of-invariants.md#how-classfin-uses-the-generators)

The [closed-image companion](13-closed-images-of-generating-invariants.md) uses these generating coordinates and the supplied Reynolds witness to prove the closed-orbit input in the usual complex topology.

The rational tensor companion follows the same tuple from the finite fixed rows to its exact stabilizer in the special linear group and its closed orbit. It computes both for the diagonal torus and the center of the two-dimensional special linear group, then identifies the inputs consumed by **cf_of_ss**. [A rational tensor with a prescribed stabilizer](09-a-rational-tensor-with-a-prescribed-stabilizer.md)

#### Finite convex constraints

The underlying real space of a finite-dimensional Hermitian lattice provides the setting for finite convex feasibility. The companion proves how to shorten a real convex combination and how to detect infeasibility from a small subfamily of convex constraints. Its Chapter 9 interface identifies the archived unit-ball and short-vector argument. [Expository companion](./09-finite-convex-evidence.md)

#### Symmetric John ellipsoids

For a general real norm ball, a maximum-volume centered ellipsoid gives an inner-product norm within a factor of the square root of the real dimension. The companion proves the contact identity by closed-cone separation, with a uniform feasibility estimate in the polar. The archive's place norms are already Euclidean in their chosen coordinates. The geometric comparison is [Expository] background. [John ellipsoid companion](./09-symmetric-john-ellipsoid.md)

#### Volume of Minkowski combinations

The Brunn–Minkowski companion uses the same real Euclidean setting to prove concavity of the volume root and a lower bound for parallel bodies. The archived short-vector argument uses the unit ball and successive minima. This volume inequality is background to P9. [Expository companion](./09-brunn-minkowski.md)

#### Minkowski’s second theorem

The lattice-geometry companion proves both product bounds for successive minima. The upper proof follows the archive’s adapted integer flag and partial-box argument. Its Euclidean ball application gives the independent short frame used by Chapter 1 §1.2.2.16. [Minkowski’s second theorem on successive minima](./09-minkowski-second-theorem.md)

#### Euclidean lattice duality and transference

Apply Minkowski’s second theorem to a full Euclidean lattice and its dual. Integer pairings give the lower bound for reversed minima, and rounding a short frame in its integer span gives the covering bound. The archive has a separate Gaussian transference argument. [Expository companion](./09-euclidean-lattice-transference.md) · [Source register](../sources/SOURCES.md#ch09-euclidean-transference-sources)

#### Mahler’s compactness criterion

A uniform lower bound for the lengths of nonzero vectors is exactly what keeps unimodular lattices in a compact set. The companion proves the bounded-basis lemma by projecting away a shortest vector, as in the archive’s `ReducedBasisBound`, then proves Mahler’s criterion on $\mathrm{SL}_d(\mathbb R)/\mathrm{SL}_d(\mathbb Z)$ and compares it with the conditional Hermitian interface `MahlerCompactness.Statement`. [Expository companion](./09-mahler-compactness.md) · [Source register](../sources/SOURCES.md#ch09-mahler-compactness-sources)
#### Siegel’s lemma

The arithmetic companion bounds the smallest nonzero integer solution of $M<N$ homogeneous linear equations with integer coefficients of size at most $A$ by $(NA)^{M/(N-M)}$, with the full pigeonhole count, a number-field version paying integral-basis, trace-dual and embedding constants, a family showing the exponent is necessary, and a note on the Bombieri–Vaaler geometric form that consumes the published second theorem for the kernel lattice. The archive has no Siegel-lemma declaration; this is [Expository] background to P9. [Siegel’s lemma](./09-siegel-lemma.md)

#### LLL lattice basis reduction

Given a full-rank integer basis, the LLL companion uses orthogonal projections and changes of basis to compute a short first vector. An adjacent exchange at a failed Lovász test changes exactly one prefix Gram determinant and reduces their product by a fixed fraction. The lesson proves termination and both length guarantees, with a complete planar calculation. [Expository companion](./09-lll-lattice-basis-reduction.md)

#### Kronecker's first limit formula and the Chowla–Selberg formula

The CM-period companion proves Kronecker's first limit formula for the Epstein zeta function of a positive definite binary form, with the sum-versus-integral estimate and the limit interchange written out, and derives the Chowla–Selberg formula: the product over the class group of $\sqrt{|D|}\,y\,|\eta(\tau)|^4$ equals $(4\pi)^{-h}$ times a product of $\Gamma(a/|D|)^{w\chi_D(a)/2}$. The archive proves the limit formula and the logarithmic form with $L'/L(1,\chi_D)$ for prime discriminants ([Lean, read]); the Gamma-product step is classical ([Expository], one cited Gauss-sum sign). Worked examples give $\eta(i)$, $\eta(\rho)$ and the class-number-two case $D=-20$. [Companion](./09-kronecker-chowla-selberg.md)

#### Counting grid points by projections

The discrete Loomis–Whitney companion replaces volume by cardinality. For a finite set in a product of $d$ finite coordinate sets, the $(d-1)$st power of its size is at most the product of the sizes of its $d$ coordinate projections. The proof is the entropy argument of Han and Shearer, with the conditioning inequality paid in full, and boxes show equality. The archive contains no discrete entropy statement, so this is [Expository] background to the finite-dimensional geometry here. [Expository companion](./09-discrete-loomis-whitney.md)

### 9.3.2 Composite $m$-step chains (`KerChain`, `ChainTie`, `DivClauses`)

**Definition 9.2 (Tied $m$-step operator chains and `DivClauses`, `src/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean:248,321,553,565,641` and `src/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/GlobalBoundRefinements.lean:44,63`).**

1. **Tied $m$-step chain (`KerChain` and `ChainTie`, `src/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean:248, 321`).**
   A `KerChain` specifies Hermitian $\mathcal O_K$-modules $\mathcal E_0, \mathcal E_1, \dots, \mathcal E_m$
   linked by $K$-linear step operators $T_j : \mathcal E_{j-1} \to \mathcal E_j$ ($1 \le j \le m$). A
   `ChainTie` (`:321–329`) records the algebraic and isometric step-compatibility identities (`hmm`,
   `coF`, `coL`, `metF`, `metL`, `kerF`, `kerC`) identifying the domain Hermitian metric of $T_j$
   with the codomain metric of $T_{j-1}$, while logarithmic step operator-norm bounds
   $\mathrm{opNormAt}_v(T_j)^2 \le \exp(B_{j,v})$ are supplied separately in `CBData` / `nK_of_cb`
   (`:565`) and combined with `ChainTie` in `height_chain` (`:641`) [Lean, read].
2. **Global divisibility-and-height clauses (`Formalism.L2.DIV.DivClauses`, `:553`, and `shiftLat`, `:555, 561`).**
   Packages the $m$-step composite map $T = T_m \circ \cdots \circ T_1$ together with the
   non-Archimedean fractional-ideal lattice twist `shiftLat Nu sg` (`:555, 561`, fed by Chapter 8's
   period divisibility at $I_u$), the archimedean height bound $\mathrm{htMap}(T)$, and the resulting
   Arakelov slope inequality [Lean, read].

### 9.3.3 Almost-orthogonal frame bounds (`FrameHerm`) and global inputs (`LinkG`, `LinkDIV`, `LinkS`)

**Definition 9.3 (`FrameHerm` and `LinkDIV`, `LinkG`, `LinkS`, `GlobalTheoremInputs`, `src/Formalism/HarderNarasimhan/StatementFrame.lean:11,49` and `src/Formalism/SharpRestriction/GlobalTheoremInputs.lean:65,77,91,94,122,138,145,152,158`).**

1. **Almost-orthogonal frame slope inequality (`FrameHerm` and `FrameHermSharp`, `src/Formalism/HarderNarasimhan/StatementFrame.lean:11, 49`).**
   Let $I$ be a finite non-empty index set parametrizing block maps $B_i : V_i \to W$ ($i \in I$) sending
   source lattices $N_i \subset V_i$ into a full-rank target lattice $\mathrm{cc} \subset W$. Let
   $s \in \mathbb R$ be a weighted mean lower bound on $\mathrm{muDef}(N_i) - \mathrm{htMap}(B_i)$
   (`:27`), let $u \in \mathbb R$ ($u > 0$) be the **continuous real slope-gap parameter** bounding
   $\mathrm{muMaxDef}(N_i) - \mathrm{htMap}(B_i) \le s + u$ (`:29`), and let $HH \in \mathbb R$
   ($HH \ge 0$) be an **upper bound on the Harder–Narasimhan slope span**
   $s - \mathrm{muMinDef}(b', X', \mathrm{cc}) \le HH$ (`:30`), with diagonal isometric defect
   $\le e \in [0, 1/4]$ (`:32–35`) and normalized frame Gram trace correlation $\le 1 + \eta$
   (`:36–45`). Then `FrameHerm` (`:11–47`) bounds the **total target slope** $\mathrm{muDef}(b', X', \mathrm{cc})$
   from below by [Lean, read]
   $$s - \log\lvert I \rvert - u\Bigl(1 + 4\log\Bigl(1 + \frac{HH}{u}\Bigr)\Bigr) - \bigl(2\eta + 4\sqrt{e}\bigr)\,HH \le \mathrm{muDef}(b', X', \mathrm{cc}),$$
   and `FrameHermSharp` (`:49–84`) establishes the sharpened form without $-\log\lvert I\rvert - u$:
   $$s - 4 u \log\Bigl(1 + \frac{HH}{u}\Bigr) - \bigl(2\eta + 4\sqrt{e}\bigr)\,HH \le \mathrm{muDef}(b', X', \mathrm{cc}).$$
2. **Global gain, period, and near-orthogonality inputs (`LinkG`, `LinkDIV`, `LinkS`, and `GlobalTheoremInputs`, `src/Formalism/SharpRestriction/GlobalTheoremInputs.lean:77, 91, 94, 122, 138, 145, 152, 158`).**
   `GlobalTheoremInputs Fm Cabs CH C0` (`:158–160`) conjoins the five family predicates
   `LinkG Fm ∧ LinkS Fm C0 ∧ LinkIRR Fm ∧ LinkDIV Fm Cabs CH ∧ LinkMu Fm` [Lean, read]:
   - **`LinkG` (`LinkG_at`, `:122–136, 138`):** supplies the **non-Archimedean inert-prime gain lower
     bound**, bounding $\bigl(\sum_{j=1}^m L.\mathrm{gain}(j, w)\bigr) - L.\tau(w)$ from below by
     $\sum_{j=1}^m \sum_{t \in \mathrm{TT}_w} \bigl(\mathrm{vonMangoldtClassSum}(j, t, p) - \mathrm{loG}(p)\bigr) - m\cdot\mathrm{flG}(p)$
     across inert places $w$;
   - **`LinkDIV` (`LinkDIV_at`, `:77–91`, deduced via `LinkDIVt` at `:94` from `LinkEta` and `DIVinN`):**
     carries `BesselId` (`:65`) and the **archimedean dual-slope / period main-term upper bound**
     $\mu_{\mathrm{Dual}} + h(u) - \mathrm{Fo} \le L.\mathrm{MAIN}(u) + \text{error}$ (`:82–84`, where
     Chowla–Selberg CM periods `[ChowlaSelberg1967]`, Siegel genus masses `[Siegel1935b]`, and Rallis
     inner-product formulas `[Rallis1984b]`, `[Rallis1987]` enter!);
   - **`LinkS` (`LinkS_at`, `:145, 152`):** asserts that for distinct chain words $u \neq u'$ on the
     $m$-step family, the normalized off-diagonal Gram defects $\eta_0, \eta_1$ and diagonal defect
     $\sqrt{e_0}$ decay **stretched-exponentially** in the window scale $x$:
     $$\eta_0 \le \exp\bigl(-x^{\varepsilon/8}\bigr), \qquad
     \eta_1 \le \exp\bigl(-x^{\varepsilon/8}\bigr), \qquad
     \sqrt{e_0} \le \exp\bigl(-x^{\varepsilon/8}\bigr).$$

---

## 9.4 Lemmas and proofs

Because the archive's proofs of Bost's slope inequality (`LatticeSlopes/` and `HarderNarasimhan/`),
of the $m$-step composite height bound (`DivisionHeightBoundStatement.lean`), and of the explicit
divisor refinement (`src/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/GlobalBoundRefinements.lean`) are completely self-contained (`R3`), we present
their full mathematical proofs below, followed by the local representation, polar-Haar, wrapper, formal-degree (§9.4.36), and double-flag quotient-alignment / `AmpOK` (§9.4.37) modules that feed the global Gram and `PointsLemma`/`Kpp` inputs!

### 9.4.1 Haar volume, Gram determinants, and orthogonal-projection rounding (`gram_det_le`, `norm_starProjection_le`)

**Hermitian matrix background [Expository].** The exterior norm of a complex matrix is the largest expansion of an orthonormal frame, and the singular values give its exact value in each degree. Schur triangularization then compares the characteristic roots with that expansion. The proof below uses real covolumes for its lattice estimates. [Multiplicative Weyl inequalities and exterior volumes](09-multiplicative-weyl.md)

Bost's slope inequality rests on two gems of elementary Euclidean geometry (`GramDetLe.lean` and
`HarderNarasimhanProofs/SlopeIneq.lean`) [Lean, read]:

**Lemma 9.1 (Full-rank determinant bound and nearest-integer projection bound).**

1. **Operator norm bounds covolume change (`normDet_le_pow_finrank` and `gram_det_le`, `src/Formalism/LatticeSlopes/LatticeSlopesProofs/GramDetLe.lean:9, 81, 126`).**
   *Let $T : E \to F$ be a linear isomorphism between $r$-dimensional Euclidean spaces satisfying
   $\lVert T(v) \rVert \le K \lVert v \rVert$ ($K > 0$) for all $v \in E$. Then $\lvert \det T \rvert \le K^r$.
   Consequently, if $L_1 \subset E$ and $L_2 \subset F$ are full-rank lattices of rank $r$ with
   $T(L_1) \subseteq L_2$ and $T(L_1)$ of rank $r$, then*
   $$\operatorname{covol}(L_2) \le \operatorname{covol}\bigl(T(L_1)\bigr) \le K^r\,\operatorname{covol}(L_1),
   \qquad\text{i.e.,}\qquad
   \widehat{\deg}(L_1) \le \widehat{\deg}\bigl(T(L_1)\bigr) + r\log K \le \widehat{\deg}(L_2) + r\log K.$$
   [Lean, read]
2. **Bounding an operator on $\mathbb R \cdot L$ from lattice-point bounds via nearest-integer rounding (`norm_sum_smul_map_le_mul_of_bounded` and `norm_starProjection_le`, `src/Formalism/HarderNarasimhan/HarderNarasimhanProofs/SlopeIneq.lean:39, 141`).**
   *Let $L \subset V$ be a lattice generated over $\mathbb Z$ by vectors $s_1, \dots, s_m \in L$, and
   let $f : \mathbb R \cdot L \to W$ be an $\mathbb R$-linear map satisfying
   $\lVert f(g) \rVert \le K \lVert g \rVert$ for **every lattice element $g \in L$** (for example
   when $f = \pi_{S^\perp} \circ T$ where $\lVert T \rVert_{\mathrm{op}} \le K$ on $L$ and
   $\pi_{S^\perp}$ is an orthogonal projection of norm $\le 1$). Then
   $\lVert f(v) \rVert \le K \lVert v \rVert$ holds for **every real vector $v \in \mathbb R \cdot L$**!* [Lean, read]

*Proof.*

1. Let $B_E(0, 1)$ and $\overline{B}_F(0, K)$ denote the unit ball in $E$ and closed radius-$K$ ball
   in $F$, which have positive finite $r$-dimensional Lebesgue/Haar measures $\operatorname{vol}(B_E(0, 1)) = \operatorname{vol}(B_F(0, 1)) = \omega_r > 0$
   and $\operatorname{vol}(\overline{B}_F(0, K)) = K^r \omega_r$ (`src/Formalism/LatticeSlopes/LatticeSlopesProofs/GramDetLe.lean:25–78`). Since
   $\lVert T(v) \rVert \le K \lVert v \rVert$, we have $T(B_E(0, 1)) \subseteq \overline{B}_F(0, K)$.
   By the change-of-variables formula for Haar measure under a linear map,
   $$\lvert \det T \rvert\,\omega_r = \operatorname{vol}\bigl(T(B_E(0, 1))\bigr)
   \le \operatorname{vol}\bigl(\overline{B}_F(0, K)\bigr) = K^r\,\omega_r,$$
   so dividing by $\omega_r > 0$ gives $\lvert \det T \rvert \le K^r$! Applying this to a $\mathbb Z$-basis
   of $L_1$ (`det_gram_eq_normDet_sq`, `:81`) gives $\operatorname{covol}(T(L_1)) = \lvert \det T \rvert\,\operatorname{covol}(L_1) \le K^r \operatorname{covol}(L_1)$,
   and since $T(L_1) \subseteq L_2$ is a full-rank sublattice of finite index $[L_2 : T(L_1)] \ge 1$,
   $\operatorname{covol}(L_2) = [L_2 : T(L_1)]^{-1}\operatorname{covol}(T(L_1)) \le \operatorname{covol}(T(L_1))$.
   Taking $-\log$ gives the degree inequality (`:126`).
2. Look at the clever rounding trick in `src/Formalism/HarderNarasimhan/HarderNarasimhanProofs/SlopeIneq.lean:39–75` (or rational
   density in `src/Formalism/LatticeSlopes/LatticeSlopesProofs/SlopeInequality.lean:73`): write any $v \in \mathbb R \cdot L$ as
   $v = \sum_{i=1}^m c_i s_i$ with $c_i \in \mathbb R$. For any integer $k \ge 1$, let
   $n_i := \lfloor k c_i + 1/2 \rfloor \in \mathbb Z$ (`round (k * c_i)`), so $\lvert k c_i - n_i \rvert \le \frac{1}{2}$
   and $g_k := \sum_{i=1}^m n_i s_i \in L$ is an **actual lattice element**! Because $\lVert f(g_k) \rVert \le K \lVert g_k \rVert$
   on $L$ and $k v - g_k = \sum_{i=1}^m (k c_i - n_i) s_i$ has norm bounded by
   $M := \frac{1}{2}\sum_{i=1}^m (\lVert f(s_i) \rVert + K \lVert s_i \rVert)$ **independent of $k$**,
   the triangle inequality gives
   $$k\,\lVert f(v) \rVert \le \lVert f(g_k) \rVert + \lVert f(k v - g_k) \rVert
   \le K\,\lVert g_k \rVert + \tfrac{1}{2}\sum_i \lVert f(s_i) \rVert
   \le K\,k\,\lVert v \rVert + M.$$
   Dividing by $k$ and letting $k \to \infty$ gives $\lVert f(v) \rVert \le K \lVert v \rVert$! In
   particular, for an orthogonal projection $\pi_{S^\perp}$ (`norm_starProjection_le`, `:141`),
   $\lVert \pi_{S^\perp}(T(g)) \rVert \le \lVert T(g) \rVert \le K \lVert g \rVert$ on $L_1$, hence on
   all of $\mathbb R \cdot L_1$. $\square$

### 9.4.2 Complete proof of Bost's slope inequality (`SlopeIneq`)

We can now prove Bost's slope inequality in full, following `slopeIneq_of` and
`slope_inequality_general` (`src/Formalism/HarderNarasimhan/HarderNarasimhanProofs/SlopeIneq.lean:306, 507`)
[Lean, read]!

**Theorem 9.2 (Bost's slope inequality: `SlopeIneq`).** *Let $L_1 \subset V_1$ and $L_2 \subset V_2$
be nonzero Euclidean lattices, let $K > 0$, and let $T : V_1 \to V_2$ be a linear map such that
$T(L_1) \subseteq L_2$, $T(L_1) \neq \{0\}$, and $\lVert T(v) \rVert \le K \lVert v \rVert$ for all
$v \in \mathbb R \cdot L_1$. Then:*

1. $\mu_{\min}(L_1) - \log K \le \mu_{\min}\bigl(T(L_1)\bigr)$; *and*
2. $\mu_{\min}(L_1) \le \mu_{\max}(L_2) + \log K$.
*(Lean: `slope_inequality_general : SlopeIneq`, `src/Formalism/HarderNarasimhan/HarderNarasimhanProofs/SlopeIneq.lean:507`,
and `imageStep`, `src/Formalism/HarderNarasimhan/FinalCor.lean:9`; number-field form `slopeIneqMean`,
`src/Formalism/HarderNarasimhan/ShiftInvariance.lean:54`.)* [Lean, read]

*Proof.* First observe that (1) immediately implies (2): since $T(L_1) \subseteq L_2$ is a nonzero
sublattice of $L_2$, we have $\mu_{\min}(T(L_1)) \le \mu(T(L_1)) \le \mu_{\max}(L_2)$ by definition
of $\mu_{\min}$ (taking the improper quotient $T(L_1)/0$) and $\mu_{\max}$.

To prove (1) (`rank_range_eq_and_degree_le` at `:85` and `slopeIneq_of` at `:306`), let
$Q = T(L_1) / S_2$ be **any** nonzero quotient of $T(L_1)$ by a proper saturated sublattice
$S_2 \subsetneq T(L_1)$! Let $\pi : \mathbb R \cdot T(L_1) \to S_2^\perp \cap (\mathbb R \cdot T(L_1))$
be the orthogonal projection, so $Q = \pi(T(L_1))$ is a nonzero lattice of rank $q := \operatorname{rk}(Q) \ge 1$.
Now consider the composite map
$$F := \pi \circ T : \mathbb R \cdot L_1 \longrightarrow S_2^\perp \cap (\mathbb R \cdot T(L_1)).$$
Clearly $F(L_1) = \pi(T(L_1)) = Q \neq \{0\}$, and by Lemma 9.1(2) (`norm_starProjection_le`),
$\lVert F(v) \rVert \le K \lVert v \rVert$ for all $v \in \mathbb R \cdot L_1$.

Define the kernel sublattice $S_1 := L_1 \cap \ker F = \{x \in L_1 : F(x) = 0\}$. Check two facts:

- **$S_1$ is a proper saturated sublattice of $L_1$:** If $n x \in S_1$ for $n \in \mathbb Z \setminus \{0\}$
  and $x \in L_1$, then $n F(x) = F(nx) = 0$ in a real vector space, so $F(x) = 0$ and $x \in S_1$
  (saturation!). And $S_1 \neq L_1$ because $F(L_1) = Q \neq \{0\}$.
- **$F$ induces a linear bijection $\overline{F} : (\mathbb R \cdot L_1) / (\mathbb R \cdot S_1) \xrightarrow{\sim} \mathbb R \cdot Q$
  sending the quotient lattice $L_1 / S_1$ onto $Q$ with operator norm $\le K$:** First,
  $\operatorname{rk}(L_1 / S_1) = \operatorname{rk}(F(L_1)) = q$ by rank-nullity (`rank_range_eq_and_degree_le`, `:85`).
  Second, identify $L_1 / S_1$ metrically with the orthogonal projection $\pi_{S_1^\perp}(L_1) \subset S_1^\perp \cap (\mathbb R \cdot L_1)$.
  For any $u \in S_1^\perp \cap (\mathbb R \cdot L_1)$, $\overline{F}(u) = F(u)$ satisfies
  $\lVert \overline{F}(u) \rVert = \lVert F(u) \rVert \le K \lVert u \rVert$!

Now apply Lemma 9.1(1) (`gram_det_le`) to the full-rank map $\overline{F} : L_1 / S_1 \to Q$ of rank
$q \ge 1$ and operator norm $\le K$:
$$\widehat{\deg}(L_1 / S_1) \le \widehat{\deg}(Q) + q\log K.$$
Dividing both sides by $q = \operatorname{rk}(L_1 / S_1) = \operatorname{rk}(Q) > 0$ gives
$$\mu_{\min}(L_1) \le \mu(L_1 / S_1) \le \mu(Q) + \log K!$$
Look how clean that was — **no induction on Harder–Narasimhan steps was even needed once we passed to
the orthogonal quotient $L_1 / (L_1 \cap \ker F)$**! Since $Q$ was an arbitrary nonzero quotient of
$T(L_1)$, taking the infimum over $Q$ yields $\mu_{\min}(L_1) - \log K \le \mu_{\min}(T(L_1))$. $\square$

### 9.4.3 Composite $m$-step height bounds (`height_chain`, `divClauses_of`, `divisor_inequality_explicit`)

Applying Theorem 9.2 to a tied chain $T = T_m \circ \cdots \circ T_1$ whose output is divisible by a
fractional ideal $I_u^{-1}$ immediately produces the global height-and-divisor theorem of node **P9**!

**Theorem 9.3 ($m$-step composite height bound and explicit divisor inequality).**

1. **Tied $m$-step height additivity (`ChainTie.chain_le` and `height_chain`, `src/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean:344, 565, 641`).**
   *If $(T_1, \dots, T_m)$ is a tied chain (`ChainTie`, `:321`) equipped with archimedean step
   operator-norm bounds $\mathrm{opNormAt}_v(T_j)^2 \le \exp(B_{j, v})$ at each step $j$ and each
   infinite place $v \in \mathrm{InfinitePlace}(K)$ (`CBData`, `:565`), then the composite
   $T = T_m \circ \cdots \circ T_1$ satisfies
   $\mathrm{opNormAt}_v(T)^2 \le \exp\bigl(\sum_{j=1}^m B_{j, v}\bigr)$ at every $v \in \mathrm{InfinitePlace}(K)$,
   so its mean archimedean height is subadditive across the $m$ steps:*
   $$\mathrm{htMap}(T) \le \frac{1}{\mathrm{nPl}(K)} \sum_{j=1}^m \sum_{v \in \mathrm{InfinitePlace}(K)} B_{j, v}.$$
   [Lean, read]
2. **From fractional-ideal lattice shifts and Bost's inequality to `DivClauses` and explicit constants (`shiftLat` and `divClauses_of`, `src/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean:555, 752`, and `divisor_inequality_explicit`, `src/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/GlobalBoundRefinements.lean:91`).**
   *Shifting the source lattice by the fractional ideal $I_u = \prod_{w \in \mathrm{supp}} \mathfrak p_w^{-\lfloor e_w \mathrm{sg}(u,w) \rfloor}$
   via `shiftLat Nu sg` (`:555, 561`) changes its $\mathbb Z$-index covolume by
   $N_{K/\mathbb Q}(I_u)$ and shifts its Arakelov degree in proportion to
   $\sum_{w \in \mathrm{supp}} f_w \lfloor e_w \mathrm{sg}(u, w) \rfloor \log p_w$ (tracked in
   `LinkMu` / `NprimeMuR` at `src/Formalism/SharpRestriction/GlobalTheoremInputs.lean:69, 74`, whereas archimedean metric rescaling
   is `Twist` at `src/Formalism/HarderNarasimhan/StatementPl.lean:133`)! Combining Theorem 9.2 (`SlopeIneqMean`), part (1)
   (`height_chain`), and the constant refinement $(50 C_0 + 10)(c_e / C_0) \le 60 c_e$ for
   $C_0 \ge 1$ (`constant_factor_le_sixty`, `src/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/GlobalBoundRefinements.lean:58`) establishes `DivClauses`
   (`divClauses_of`, `:752`) and `divisor_inequality_explicit` (`src/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/GlobalBoundRefinements.lean:91`).* [Lean, read]

*Proof.*

1. Because `ChainTie` (`:321`) identifies the domain Hermitian metric of $T_j$ with the codomain
   metric of $T_{j-1}$ at every infinite place $v \in \mathrm{InfinitePlace}(K)$, submultiplicativity
   of Euclidean operator norms gives $\mathrm{opNormAt}_v(T_m \circ \cdots \circ T_1) \le \prod_{j=1}^m \mathrm{opNormAt}_v(T_j)$
   (`ChainTie.chain_le`, `:344`). Squaring, taking logarithms, and averaging over $v \in \mathrm{InfinitePlace}(K)$
   (`height_chain`, `:641`) yields $\mathrm{htMap}(T) \le \frac{1}{\mathrm{nPl}(K)}\sum_{j=1}^m \sum_v B_{j,v}$.
2. Replacing a lattice component by its fractional-ideal multiple $\mathfrak p_w^{-n_w}\Lambda$
   ($n_w = \lfloor e_w \mathrm{sg}(u,w) \rfloor \ge 0$, `shiftLat` at `:555, 561`, using the index
   multiplicativity of `HtGram` at `src/Formalism/HarderNarasimhan/StatementPl.lean:83–91`) shifts its normalized Arakelov slope by
   the exact finite-place contribution $\mathrm{sz}(w, \mathrm{sg}(u, w))$ up to the rounding error
   bounded in `NprimeMuR` (`src/Formalism/SharpRestriction/GlobalTheoremInputs.lean:69`), while any archimedean scalar adjustment of
   the Hermitian form shifts slopes additively by `Twist` (`src/Formalism/HarderNarasimhan/StatementPl.lean:133`). Up to the floor
   rounding error absorbed into `DataExtra`, summing $f_w e_w\,\mathrm{sg}(u, w)\log p_w$ over inert
   places recovers the logarithmic inert-prime gain `ASK`! Feeding this shifted lattice into Bost's
   `SlopeIneqMean` and simplifying $(50 C_0 + 10)\frac{c_e}{C_0} = 50 c_e + \frac{10 c_e}{C_0} \le 60 c_e$
   for $C_0 \ge 1$ (`constant_factor_le_sixty`, `src/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/GlobalBoundRefinements.lean:58`) completes
   `divIneqRecord_of` (`:63`) and `divisor_inequality_explicit` (`:91`). $\square$

### 9.4.4 Why near-orthogonality (`FrameHerm` & `LinkS`), inert gains (`LinkG`), and period bounds (`LinkDIV`) close the loop

Finally, let us explain why `FrameHerm` / `FrameHermSharp` (`src/Formalism/HarderNarasimhan/StatementFrame.lean:11, 49`) and
`LinkG`, `LinkDIV`, `LinkS` (`src/Formalism/SharpRestriction/GlobalTheoremInputs.lean:91, 138, 152`) take the exact algebraic shapes
we met in Chapter 5!

**Proposition 9.4 (Hilbert–Schmidt frame bound and stretched-exponential `LinkS` decay).**

1. **Where `-u(1 + 4 log(1 + HH/u)) - (2η + 4√e) HH` comes from (`FrameHerm` and `FrameHermSharp`, `src/Formalism/HarderNarasimhan/StatementFrame.lean:11, 49`).**
   *Let $(B_i)_{i \in I}$ be a finite family of nonzero block maps into $\mathrm{cc} \subset W$ with
   mean slope lower bound $s$, continuous slope-gap parameter $u > 0$
   ($\mathrm{muMaxDef}(N_i) - \mathrm{htMap}(B_i) \le s + u$), Harder–Narasimhan slope span
   $s - \mathrm{muMinDef}(\mathrm{cc}) \le HH$, normalized frame correlation $\le 1 + \eta$, and
   diagonal isometric defect $\le e \le 1/4$. Layer-cake / corank-share integration across Harder–Narasimhan
   steps (`CorankShare/StatementFR.lean` imported at `:3`) trades the maximum-slope excess $u$ against
   the slope span $HH$ at logarithmic cost $4 u \log(1 + HH/u)$ (plus $-\log\lvert I\rvert - u$ in the
   unsharpened form `FrameHerm` at `:46`, removed in `FrameHermSharp` at `:84`), while Cauchy–Schwarz
   bounds the off-diagonal and isometric trace defects by $(2\eta + 4\sqrt{e})\,HH$, yielding the lower
   bound on $\mathrm{muDef}(b', X', \mathrm{cc})$.* [Lean, read]
2. **Why `LinkS` ($\eta_0, \eta_1, \sqrt{e_0} \le \exp(-x^{\varepsilon/8})$) kills $x^{c_{HH}} b$ (`src/Formalism/SharpRestriction/GlobalTheoremInputs.lean:152` and `src/Formalism/SharpRestriction/GlobalSchurBounds/TieGlobal.lean:97, 116`).**
   *Look back at Chapter 5, Section 5.5.3 (`ErrWindows`, `src/Formalism/SizeWindowBrackets/ErrorFormsWeakWindowsFalse.lean:43`): the
   error bracket required*
   $$\bigl(\bar\eta + 4\sqrt{\bar e}\bigr)\,\bigl(x^{c_{HH}} b\bigr) \le K\,x^\varepsilon\,(n_T a).$$
   *Because the Harder–Narasimhan slope span $HH \le x^{c_{HH}} b$ (`LinkDIV_at` at `:78`) can grow as
   a **large polynomial power $x^{c_{HH}}$** of the window scale $x$, a bounded defect $\bar\eta \le 1$
   (`ErrWindowsWeak`) would blow up completely! Instead, `LinkS` proves
   $\bar\eta, \sqrt{\bar e} \le \exp(-x^{\varepsilon/8})$, and since $\exp(-x^{\varepsilon/8}) \cdot x^{c_{HH}} \to 0$
   faster than every power of $x$, the resulting defects can be used in the realized frame estimate.
   The conditional `LinkGLOBAL` produced by `GlobalTheory.Top.link_gl` consumes `ChosenE` and
   `GlobalTheoremInputs` to obtain eventual `ChainTied` on the window. The transport and the
   conversion by `ChainTied.core_of` with `HostFacts` are traced in
   [§9.4.34](#9434-how-the-top-level-wrappers-close-linkg-and-links).* [Lean, read]

*(Classical automorphic content of `LinkG`, `LinkDIV`, and `LinkS`, and our reading boundary `[Lean]` / `[Open]`.)*
How does the archive discharge `GlobalTheoremInputs` across `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LinkG.lean:13`
(`GlobalTheory.Top.closed_linkG_of_duty`, leaf-inclusive import cone **12,612** modules),
`src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LinkAltAltBis.lean:16` (`GlobalTheory.Top.link_alt_alt_bis`, import cone **15,578**
modules), `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/DIVRecBridgeSel.lean:197` (`LinkDIVt`), and `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/Link.lean:20`
(`GlobalTheory.Top.link_alt_alt_alt`, proving `SmallLevelRankEq`)?

- **`LinkG` (inert-prime valuation gains) and `LinkDIV` (periods and `MAIN`):** `LinkG` (`:122, 138`)
  establishes that the local formal-group / Kudla–Rallis valuation gains across inert primes dominate
  `vonMangoldtClassSum` minus `loG` and `m * flG`, while `LinkDIV` (`:77, 91`) establishes `BesselId`
  and bounds the dual-lattice / period height by `L.MAIN u`: on the $0$-th step (CM torus / definite
  $U(1)$), CM periods are governed by the **Chowla–Selberg formula** `[ChowlaSelberg1967]` (where the
  $\ell(\mathrm{ch}_C) = \frac{L'}{L}(1, \chi_{\mathrm{CM}})$ and Euler–Mascheroni $\gamma$ terms of
  Chapter 5's `MAIN` originate!) together with **Siegel's mass formula** `[Siegel1935b]`; across the
  $m$ lifts, norm growth is propagated by the **Rallis inner-product formula** `[Rallis1984b]`,
  `[Rallis1987]` and regularized Siegel–Weil first/second term identities `[KudlaRallis1994]`
  (`remark.pdf` p. 4, items 6–9, 12–13) [Paper; remark p. 4].
- **`LinkS` (near-orthogonality of distinct chain words).** The family estimate concerns the
  off-diagonal and diagonal period blocks and an ambient dimension ratio, conditional on the
  word-by-word normalization in `LinkS_at`. The selected spectral and row conditions needed
  for this estimate are tracked in [§9.4.34](#9434-how-the-top-level-wrappers-close-linkg-and-links).
- **Reading status.** [§9.4.34](#9434-how-the-top-level-wrappers-close-linkg-and-links) gives the
  statements, inputs and first proof bodies of all four wrappers [Lean, read]. Supplier interfaces
  and the deep gain and Theorem S proof cones retain their R2 / [Open] scope.

### 9.4.5 A positive-semidefinite bound for the period rows

The [Hermitian congruence companion](09-hermitian-inertia-and-singular-schur-complements.md) develops the finite-dimensional PSD block test when a principal Gram block has a kernel.

**Motivation.** In the diagonal part of Theorem S, the squared norm of a sum of
operators expands into a double sum over a finite index set. The terms with
different indices can contribute positively, even if the individual squared
norms are known exactly. The archive bounds their combined contribution by
putting the coefficient matrix below a scalar multiple of the identity in
the positive-semidefinite order. This is the matrix estimate used inside
`LinkS`'s diagonal row bounds.

**A two-step Gram calculation [Expository].** Use the convention that the inner
product is conjugate-linear in the first variable. The vectors
$g_1=(\sqrt{2},0)$ and $g_2=(\mathrm{i}/\sqrt{2},\sqrt{3/2})$ have Gram matrix
$\Gamma=\begin{pmatrix}2&\mathrm{i}\\-\mathrm{i}&2\end{pmatrix}$.
Take $a_1,a_2$ in a complex inner-product space.

1. **Factor the slack.** With $c=3$ and $v=(1,\mathrm{i})$, the matrix
   $3I-\Gamma=\begin{pmatrix}1&-\mathrm{i}\\\mathrm{i}&1\end{pmatrix}$
   has entries $v_i\overline{v_j}$.
2. **Contract with the row-vector inner products.** Write
   $Q=\operatorname{Re}\sum_{i,j}\Gamma_{ij}\langle a_i,a_j\rangle$.
   The same slack now gives
   $3(\lVert a_1\rVert^2+\lVert a_2\rVert^2)-Q
   =\lVert a_1-\mathrm{i}a_2\rVert^2$.
   For $a_1=1$ and $a_2=-\mathrm{i}$ in $\mathbb C$, the diagonal terms
   contribute $4$, the two cross terms contribute $1$ each, and the
   slack is zero. The bound is attained at $Q=6$.

**Definition [Lean, read].** In `Terms`, each term $t$ has an operator
`op t`, an auxiliary vector `vec t`, and a row label `rowOf t`. The map
`io` sends each row label to a finite index set $I$. For a subset $S$ of
terms, `part S` is the sum of its operators and `vecPart S i` is the
sum $a_i$ of its vectors with index $i$. The predicate `NormExpansionOn S`
asserts $\lVert\mathrm{part}(S)\rVert^2=Q$ for $\Gamma=\mathrm{GG}$.
The reference sum `PhiEq S` is $\mathrm{Gam1}\sum_i\lVert a_i\rVert^2$.
The cone condition `GGBound Pg` is exactly
$(\mathrm{Pg}\cdot\mathrm{Gam1})I-\Gamma\succeq0$.
Here $M\succeq0$ means $M$ is Hermitian and every scalar quadratic form
$\overline z^{\,T}Mz$ is nonnegative.
Archive references use the joined SHA-256 pinned in [Sources §1](../sources/SOURCES.md#1-the-lean-archive-primary-source).
`src/Formalism/HermitianCurvature/StatementPB.lean:15,55,57,63,86,89`.

**Lemma [Lean, read].** For a finite $I$, any complex inner-product
space, any vectors $a_i$, and any complex coefficient matrix $\Gamma$,
if $cI-\Gamma\succeq0$, then
$$\operatorname{Re}\sum_{i,j}\Gamma_{ij}\langle a_i,a_j\rangle
\le c\sum_i\lVert a_i\rVert^2.$$
The statement is `GramSumLeOfPosSemidef`. Its proof is `t_EqualIota`,
exported as `equal_index`.
`src/Formalism/HermitianCurvature/StatementPB.lean:125`;
`src/Formalism/HermitianCurvature/HermitianCurvatureProofs/GrowthOfBasic.lean:602,1279`.

**Proof [Lean, read].**

1. Lean names the matrix hypothesis `hM` and applies
   `Matrix.posSemidef_iff_eq_sum_vecMulVec` to obtain finitely many vectors
   $v_\ell$. The identity `hM'` is its entrywise form
   $(cI-\Gamma)_{ij}=\sum_\ell v_{\ell i}\overline{v_{\ell j}}$.
   The Mathlib factorization transports to a positive operator and uses
   an orthonormal eigenbasis with each eigenvector scaled by the square
   root of its nonnegative eigenvalue.
   `src/Formalism/HermitianCurvature/HermitianCurvatureProofs/GrowthOfBasic.lean:604,605`.
   [Pinned Mathlib factorization, lines 544–566](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/Positive.lean#L544-L566)
2. For each $\ell$, set $b_\ell=\sum_i\overline{v_{\ell i}}a_i$.
   In `hw`, expanding $\langle b_\ell,b_\ell\rangle$ conjugates the
   first scalar, giving the summand
   $v_{\ell i}\overline{v_{\ell j}}\langle a_i,a_j\rangle$.
   In `hsum`, Lean substitutes the factorization and switches the
   finite sums to recover $\sum_\ell\langle b_\ell,b_\ell\rangle$.
   The real part is nonnegative by `hnn`, which applies
   `inner_self_nonneg` to each $b_\ell$.
   `src/Formalism/HermitianCurvature/HermitianCurvatureProofs/GrowthOfBasic.lean:609,616,623`.
3. The identity `hsplit` expands the same expression using
   $cI-\Gamma$. The $cI$ contribution survives only on the diagonal.
   In `hre`, its real part becomes $c\sum_i\lVert a_i\rVert^2$.
   Taking real parts in `hsplit` therefore identifies the difference
   $c\sum_i\lVert a_i\rVert^2-Q$ with the nonnegative sum
   $\sum_\ell\lVert b_\ell\rVert^2$. The last `linarith` uses that
   identity and `hnn` to finish.
   `src/Formalism/HermitianCurvature/HermitianCurvatureProofs/GrowthOfBasic.lean:628,631,636,639`.

The immediate norm consequence `t_PriceOfIota` rewrites the squared norm
by `NormExpansionOn`, applies this lemma to `vecPart S` at
$c=\mathrm{Pg}\cdot\mathrm{Gam1}$, then reassociates multiplication.
It gives $\lVert\mathrm{part}(S)\rVert^2\le\mathrm{Pg}\cdot\mathrm{PhiEq}(S)$.
[Lean, read]
`src/Formalism/HermitianCurvature/StatementPB.lean:133`;
`src/Formalism/HermitianCurvature/HermitianCurvatureProofs/GrowthOfBasic.lean:384,388,390,1283`.

**Boundary example [Expository].** Keep the same Gram matrix and vectors,
and try $c=2$. Although $\Gamma$ is positive definite and its diagonal
equals $c$, $2I-\Gamma$ has determinant $-1$. The proposed bound would
give $6\le4$. The cross terms exhaust the extra diagonal allowance when
$c=3$, so the semidefinite boundary suffices and the constant is sharp in
this example.

**From rows to heights.** The two diagonal row estimates consume the
cone lemma in different ways. For the degenerate part,
`kppDiag_of_pairs` bounds the norm by `Pg * PhiEq`, expands the latter
over same-row pairs, then uses an absolute pair bound. For the other
diagonal estimate, `diag_of_abstract` subtracts the identity term and
applies `PairBoundAbstract`. Its proof uses the cone bound separately for
the generic and nongeneric sums. The row estimates give coefficients
$\mathrm{Pg}(A+2\epsilon)$ and $\mathrm{Pg}(\epsilon+\epsilon')$ for their
squared norms relative to the common scale `dd`. The last triangle
inequality is applied to the norms, then squared, so it includes the
mixed term between those sums. The concrete `GGBound` is supplied to
both consumers by `ggBound`. [Lean]
`src/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RowsOther.lean:35,72`;
`src/Formalism/HermitianCurvature/HermitianCurvatureProofs/GrowthOfBasic.lean:464,500,505,514`;
`src/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/TermOpStmt.lean:135`;
`src/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RowsPos.lean:186,202,210,242`.

Those row estimates are transported as `ClKppDiag` and `ClDiag`.
In the size window, `diag_unproj` adds the degenerate part back to the
diagonal operator minus identity, charging both errors in `eF`.
This supplies the diagonal clause of `LinkS_at`. The distinct-word bound
and the count bound are separate inputs to `linkS_concl`. [Lean]
`src/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LinkSPos.lean:21,57,126,158`;
`src/Formalism/SharpRestriction/CuspSpanNormBounds/StandingHypothesesHoldFamily.lean:144,186,628`;
`src/Formalism/SharpRestriction/GlobalTheoremInputs.lean:145,152`.

At the global interface, `linkGLOBAL_of` feeds `LinkS`, `LinkIRR`
and `LinkDIV`, with the chosen data, into the frame input. The resulting
archimedean frame estimates enter the loss term $(2\eta+4\sqrt e)HH$ of
`FrameHerm`. The height input has a separate source. In
`frameReal_at_of` the nonzero column map already comes with
$\mathrm{htMap}(B_k(u))\le \mathrm{div.h}(u)$. Section 9.4.3 explains how
the composite operator bound in `height_chain` controls such heights and
how the slope comparison uses height together with lattice inclusion and
finite-place gains. The cone lemma supplies one part of the frame estimate
in that comparison. [Lean]
`src/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean:853,858,871`;
`src/Formalism/SharpRestriction/GlobalSchurBounds/TopDensityNGeSixteen.lean:679,682`;
`src/Formalism/HarderNarasimhan/StatementFrame.lean:27,46`;
`src/Formalism/HarderNarasimhan/StatementPl.lean:148`;
`src/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean:641,653`.

**Reading scope.** The two conditional matrix-to-norm proofs above have
been read in full. The concrete arithmetic supplying the matrix bound,
the remaining estimates in the deep `LinkS` cone, and the deep gain
cone of `LinkG` remain [Lean] at cited interfaces and [Open] as
expository work.

---

### 9.4.6 Polar Haar measure and the discrete-series integrability bound

The lowest-type coefficient estimate for the discrete-series construction is expressed in the logarithm of the positive factor of a matrix. Haar volume grows in that coordinate. For example, in $U(1,1)$ the logarithm has a single complex coordinate $b$. Writing $t=|b|$, its density is $\sinh(2t)/(2t)$. The flat radial factor $t\,dt$ becomes a constant times $\sinh(2t)\,dt$, which changes the critical exponent of a radial exponential.

**Coordinates and normalization.** Let $J=\operatorname{diag}(I_p,-I_q)$, $n=p+q\ge1$, $G=\{g:g^\dagger Jg=J\}$, and $K=G\cap U(n)=U(p)\times U(q)$. Here $\dagger$ denotes conjugate transpose. Let $\mathfrak p$ be the real vector space of Hermitian matrices satisfying $JXJ=-X$. In block coordinates set
$$
X(B)=\begin{pmatrix}0&B\\ B^\dagger&0\end{pmatrix},\qquad B\in\mathbb C^{p\times q},\qquad r=\|X(B)\|_F=\sqrt2\,\|B\|_F.
$$
Use probability Haar $dk$ on $K$ and entrywise real and imaginary Lebesgue measure $dB$. Put $q_0=\min(p,q)$, $c=\sqrt{2q_0}$ and $S(u)=\sinh(u)/u$ with $S(0)=1$. For the real eigenvalues $\xi_i$ of $X$, set $D(X)=\prod_{i<j}S(\xi_i-\xi_j)$.

**Polar measure and domination theorem.** For every Haar measure $\nu$ on $G$ there is a finite constant $C_\nu>0$ such that every nonnegative Borel $F$ satisfies
$$
\int_G F\,d\nu=C_\nu\int_{\mathbb C^{p\times q}}\int_K F(k e^{X(B)})\,dk\,D(X(B))\,dB.
$$
Moreover $1\le D(X)\le e^{(n-1)cr}$. If $q_0>0$ and $F(k e^X)\le M e^{-(nc+\delta)r}$ uniformly in $k$ for finite $M\ge0$ and $\delta>0$, then $F$ is integrable. For $q_0=0$ the block space is a point of mass one and the formula is compact Haar integration. In mixed signature the subgroup $K$ is the slice $B=0$ and has ambient Haar measure zero. It is the factor $dk$ that has probability mass one.

The inverse chart's continuous Gram logarithm is constructed in [Norm continuity of the positive invertible matrix logarithm](09-positive-invertible-matrix-logarithm.md).

The general topological step supplies [one common compact spectral set](09-spectrum-upper-hemicontinuity.md#one-compact-set-for-the-nearby-functional-calculi) for all sufficiently close inputs to the real calculus.

**Global chart.** For $g\in G$, the positive definite matrix $A=g^\dagger g$ satisfies $JAJ=A^{-1}$ by $g^{-1}=Jg^\dagger J$. Thus $X=\tfrac12\log A$ satisfies $JXJ=-X$. Also $e^X\in G$ since $Je^XJ=e^{-X}$, and $k=g e^{-X}$ is unitary and belongs to $G$. Uniqueness of the positive square root and Hermitian logarithm gives the inverse to $(k,X)\mapsto k e^X$. The logarithm is smooth on positive definite matrices, so the map is a diffeomorphism. The positive factor ranges over the part of the positive definite cone satisfying $JPJ=P^{-1}$, with the entire linear block space as its logarithm. The chart has multiplicity one. On an $m$-sheeted finite covering group, the pullback of the base density pushes forward to $m$ times that density, by local change of variables. Dividing by $m$ makes the normalizations compatible. When using singular values, ordering them removes the finite permutation multiplicity on the regular set. The angular variables still form a compact quotient by their stabilizer. [Paper] Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Proposition 1.143, pp. 116–117, gives the underlying global homeomorphism for adjoint-stable real algebraic matrix groups. [Author PDF](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf)

**Jacobian lemma.** Define the right action in logarithm coordinates by $a_g(X)=\tfrac12\log(g^\dagger e^{2X}g)$. Then
$$
|\det_{\mathbb R} da_g(X)|\,D(a_g(X))=D(X).
$$

**Proof.** Set $L_X(Y)=[X,Y]$ and $S(L_X)=\sum_{j\ge0}L_X^{2j}/(2j+1)!$. The differential of the matrix exponential at $2X$ in direction $Y$ is
$$
\int_0^1 e^{2(1-v)X}Y e^{2vX}\,dv=e^X S(L_X)(Y)e^X.
$$
Indeed, expanding under the integral gives the coefficient $2^{a+b}/(a+b+1)!$ of $X^aYX^b$, which agrees with the differentiated exponential series. Factoring out $e^X$ on both sides reduces the integral to that of $e^{(1-2v)L_X}$. Differentiating $e^{2a_{e^X}(Z)}=e^X e^{2Z}e^X$ at $Z=0$ and cancelling the outer factors and the scalar $2$ gives $S(L_X)\,da_{e^X}(0)=I$ on $\mathfrak p$.

In an orthonormal eigenbasis for $X$, the matrix units have $L_X$-eigenvalues $\xi_i-\xi_j$. The real determinant of $S(L_X)$ on the entire complex matrix space is therefore $\prod_{i,j}S(\xi_i-\xi_j)^2=D(X)^4$. To identify the contribution of $\mathfrak p$, decompose the real matrix space into $\mathfrak p$, $i\mathfrak p$, $\mathfrak k$, and $i\mathfrak k$, where $\mathfrak k$ is the space of skew-Hermitian matrices commuting with $J$. The operator $L_X$ interchanges $\mathfrak p$ and $\mathfrak k$ and likewise their multiples by $i$, since it reverses both the adjoint sign and the $J$-parity. In the real Frobenius inner product $L_X$ is self-adjoint by cyclicity of trace. On each positive eigenspace of $L_X^2$, $L_X$ identifies the portions in $\mathfrak p$ and $\mathfrak k$, with inverse given by $L_X$ divided by that eigenvalue. Thus the even series has equal determinants on these portions. The zero eigenspace contributes factors $1$. Multiplication by $i$ identifies the other two determinants. Taking the positive fourth root gives $\det_{\mathbb R}(S(L_X)|_{\mathfrak p})=D(X)$.

Write $e^Xg=k'e^Y$ where $Y=a_g(X)$. Since $a_{gh}=a_h\circ a_g$, this equality gives $a_g\circ a_{e^X}=a_{e^Y}\circ a_{k'}$. The action of $k'$ is conjugation by its inverse and fixes zero with determinant of absolute value one. Differentiating at zero and using $|\det da_{e^X}(0)|=1/D(X)$ and the same identity for $Y$ proves the lemma.

**From the Jacobian to Haar measure.** Change of variables gives invariance of $D(X)\,dB$ under $a_g$. Right translation replaces $(k,X)$ by $(kk',a_g(X))$, with $k'$ depending on $g,X$. Right invariance of compact Haar removes $k'$ in the inner integral. Inversion sends $(k,X)$ to $(k^{-1},-\operatorname{Ad}(k)X)$. At fixed $k$ the block transformation preserves Lebesgue measure, since it is orthogonal for the Frobenius norm, and preserves $D$, since conjugation preserves eigenvalues and $S$ is even. Compact Haar is inversion invariant. The resulting pushforward is therefore left invariant as well. It is finite on compact sets and positive on nonempty open sets by the global chart and positivity and continuity of $D$. Haar uniqueness now gives $C_\nu$. Tonelli and change of variables apply to nonnegative Borel functions with infinite integrals allowed.

In the archive, `dk` divides `muK` by its positive finite mass. `PCoord` chooses the lower-triangular entry for each opposite-sign pair in the original, possibly interleaved, signature order. The map `phiL` permutes complex coordinates and conjugates the entries whose representatives lie in the adjoint block. Hence it has real absolute determinant one in entrywise Lebesgue coordinates. With arbitrary additive Haar normalizations, its pushforward and the target volume differ by a positive finite constant. This is the equality underlying `lintegral_pmat_le`. The group measure `muPolar` is obtained by transferring the ambient matrix pushforward along the group embedding. The separate `muCD` includes the scalar `cPQ`. The measurable embedding and full-measure support justify integration on the group instead of the ambient matrix space. `IntMuCD.lean:122–146` gives `lintegral_muPolar` and `lintegral_muCD`. The latter is used in `SumInnerBasisSqEqAdjoint.lean:145`. The positive fourth-root calculation is read in `ProdShcSqEqJacPow.lean:20–67`, with `detPa`, `detPb` and `det_shcAdCL_pos` at their interfaces. The measure `muG` of the coefficient consumer is covered by Haar proportionality. [Lean, read] A2, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarHaar.lean:16–40`, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacAll.lean:115–147`, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/CorePInvInUJ.lean:38–62`, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/CasimirCoefficients/HaarPolar.lean:61–190`.

**Exponential bound and the actual coefficient.** Since $S(u)=\int_0^1\cosh(vu)\,dv$, we have $1\le S(u)\le e^{|u|}$. Each eigenvalue appears in $n-1$ pairs. Each off-diagonal block has rank at most $q_0$, so at most $2q_0$ eigenvalues are nonzero. Cauchy–Schwarz and $\sum_i\xi_i^2=r^2$ give
$$
\log D(X)\le\sum_{i<j}|\xi_i-\xi_j|\le(n-1)\sum_i|\xi_i|\le(n-1)cr.
$$
The archive relaxes $n-1$ to $n$. Under the domination hypothesis the remaining integral is bounded by a constant times $\int_0^\infty t^{d-1}e^{-\sqrt2\delta t}\,dt$, with $d=2pq$ and $t=\|B\|_F$. By substitution and integration by parts this is $(d-1)!/(\sqrt2\delta)^d$.

Take $F(g)=\|\Psi_M(g)\|^2$ where $\Psi_M$ is the archive’s continuous operator-valued function on $G$ for a lowest $K$-type $T$, with the shifted integral regular Harish-Chandra parameter and cross-sign gap at least $h$ used in the archive’s integrability theorem. Take as input the bound $\|\Psi_M(k e^X)\|\le \exp[-(h/8)\min(r^2,r/c)]$. The inequality $r^2\ge r/c-1/(4c^2)$ follows by completing the square, so its linearized bound is $\|\Psi_M(k e^X)\|\le A e^{-hr/(8c)}$, $A=e^{h/(32c^2)}$. The residual exponential rate is $\delta=h/(4c)-nc>0$ precisely when $h>8nq_0$. Continuity supplies measurability. This norm-square integral is the middle conjunct of `psiM_integrable` for each Haar measure. The archive carries it through `psiAll` and `psiExists` to the projection `(h6 μ hμ).2.1 h8`, which fills the Haar-quantified $L^2$ field of `IsPsiFor`. With its other hypotheses `dsExistsG` builds `sigLam` on `Hlam` using this witness. In `coef_memLp_all` the vector $w_0$ is the $L^2$ class `uniformisationL2 ε Ψ v₀ T.w`. The seed identity is $\langle w_0,\operatorname{sigLam}(g)w_0\rangle=\|w_0\|^2\langle T.w,\Psi_M(g)T.w\rangle$. It bounds the self-coefficient by $\|w_0\|^2\|T.w\|^2\|\Psi_M(g)\|$. The consumer obtains this seed on `muG` via `datumFunction_isSmoothL2` and uses the established all-vector argument in `sqInt_sigLam`. [Lean, read] A2, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacBound.lean:14–20`, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/CasimirCoefficients/IntegrA.lean:85–144`, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/CasimirCoefficients/Integr.lean:67–87`, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/EqZeroOfDatumEmbeddingEqZero.lean:15–31,61–74`, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SigLamMemLpOfNe.lean:33–105`.

**Rank one.** In $U(1,1)$ the eigenvalues are $t,-t$ with $t=|b|$. With the stipulated flat measure and compact probability measure the radial model $e^{-at}$ has integral, before multiplication by $C_\nu$,
$$
2\pi\int_0^\infty t S(2t)e^{-at}\,dt
=\frac{\pi}{2}\int_0^\infty(e^{-(a-2)t}-e^{-(a+2)t})\,dt
=\frac{2\pi}{a^2-4}\qquad(a>2).
$$
Near zero the density is of order $t$. At infinity the integrand is asymptotic to a positive multiple of $e^{-(a-2)t}$, so it diverges for $a\le2$. A squared profile $e^{-2\gamma t}$ therefore has critical exponent $\gamma=1$. For a locally integrable squared matrix coefficient, comparison of its compact angular average with the model by positive constants on the tail gives the same threshold. An upper comparison suffices for convergence in that range.

**Rank two.** In $U(2,2)$ let $t>s>0$ be the singular values of $B$. The eigenvalues of $X(B)$ are $t,s,-s,-t$, giving $D=S(2t)S(2s)S(t+s)^2S(t-s)^2$. For the flat radial factor write $B=U\operatorname{diag}(t,s)V^\dagger$. At the diagonal the real diagonal changes are $dt,ds$, and the imaginary diagonal changes are the relative phase directions scaled by $t,s$. If $u,v$ are the upper off-diagonal entries of the two infinitesimal skew-Hermitian matrices, the off-diagonal variations, with the lower entry conjugated, are $(su-tv,-tu+sv)$. Their complex determinant is $s^2-t^2$ and their real absolute determinant is $(t^2-s^2)^2$. The omitted common diagonal phases form the stabilizer. The compact action preserves flat volume, so the angular measure is invariant probability on the quotient up to a constant. The ordered chamber counts each regular orbit once, and zero or repeated singular values lie in polynomial zero sets of flat measure zero. To fix the constant with probability angular measure, integrate the flat Gaussian $e^{-\|B\|_F^2}$, whose entrywise integral is $\pi^4$. Substitute $a=t^2$, $b=s^2$ in the radial integral. It becomes $\frac14\int_{a>b>0} e^{-(a+b)}(a-b)^2\,da\,db=\frac14$, since the integral in $z=a-b$ is $\int_0^\infty z^2 e^{-z}\,dz=2$ and the $b$ integral is $1/2$. Thus the flat radial density is $4\pi^4 ts(t^2-s^2)^2$. After multiplying by $D$ the radial density is $\pi^4$ times
$$
\sinh(2t)\sinh(2s)\sinh^2(t+s)\sinh^2(t-s)\,dt\,ds.
$$
With $x=\cosh(2t)$ and $y=\cosh(2s)$, use $x-y=2\sinh(t+s)\sinh(t-s)$ to obtain $\frac{\pi^4}{16}(x-y)^2\,dx\,dy$ on $1\le y\le x$. For the radial model $(xy)^{-\beta}$ the group integral is $C_\nu\pi^4 I_\beta/16$, where
$$
I_\beta=\int_1^\infty\int_1^x (x-y)^2 x^{-\beta}y^{-\beta}\,dy\,dx.
$$
For $\beta>3$ substitute $u=y/x$ and reverse the order by Tonelli. Then
$$
I_\beta=\int_0^1 (1-u)^2u^{-\beta}\int_{1/u}^{\infty}x^{3-2\beta}\,dx\,du
=\frac{1}{2\beta-4}\int_0^1(1-u)^2u^{\beta-4}\,du
=\frac{2}{(2\beta-4)(\beta-3)(\beta-2)(\beta-1)}.
$$
The last equality follows by expanding the square and integrating three powers. For $\beta\le3$, on $1\le y\le2$, $x\ge4$ the integrand is bounded below by a positive constant times $x^{2-\beta}$. This gives divergence, logarithmic at $\beta=3$. Since $\cosh(2t)$ is comparable to $e^{2t}$ on $t\ge0$, the model has critical exponential rate $6$ in $t+s$. It defines a bi-$K$-invariant test function on the group. For an actual locally integrable squared coefficient the corresponding comparison must hold after averaging over the compact left factor and the angular orbit of the block. The critical exponents in these two examples concern the specified profiles.

**Scope.** The coefficient result uses the Casimir and representation inputs `psiM_casimir`, `closGen_stable` and `sigLam_irred` and the lowest-type inputs `HCMultDSG`, `LowKMultOneG` and `ffa_kmap_zero` at the construction and coefficient-identity interfaces. The separate weighted range takes `DiscreteSeriesDecayBound` and `volGrowthR` as inputs, and the comparison of degrees takes `FormalDegreeRatioAlt`. The use of the weighted family on the final RH path remains [Open]. The archive pin is A2, joined SHA-256 listed in [Sources](../sources/SOURCES.md#primary-sources-a).

**The measure in the next step.** For a nonzero vector in a model with a positive Schur degree, the diagonal integral on this Haar is inverted to obtain the degree. The same positive Haar scale must be used for both vectors in a degree comparison. The weighted seed and the two tensor directions have their own hypotheses. [§9.4.7](#947-formal-degree-ratios-under-a-shift-of-the-parameter) · [§9.4.29](#9429-polar-bounds-for-the-weighted-psim-kernel)

---

### 9.4.7 Formal-degree ratios under a shift of the parameter

A Bessel estimate can compare two local data $A$ and $A'$ whose discrete series have neighboring parameters. At a fixed real place the two normalizing degrees enter as $A'.\mathrm{deg}/A.\mathrm{deg}$. A numerical formula for each degree would involve a Haar constant. The comparison can be made with no evaluation of that constant, provided both degrees use the same Haar measure. The reason is that the parameter dependence is a product over roots, and a one-coordinate shift changes only the roots incident to that coordinate.

**First example: weights two and three for $U(1,1)$.** Use the holomorphic lowest-weight convention in which the unit lowest-type self-coefficient on the split radial element has magnitude $(\cosh t)^{-k}$. For the disk model the unit constant vector has self-coefficient $j(g^{-1},0)^{-k}$, where $j(g,z)=cz+d$ for the fractional linear action. On the split radial element the lower-right entry is $\cosh t$, and the compact angular factors act on the constant vector by phases. We use this disk coefficient and the Haar density of §9.4.6. With angular mass absorbed in a fixed $C>0$, the radial measure on the group, or on its scalar-center quotient with probability measure on the center, is $C\sinh(2t)\,dt$ for this integral. In fact, in the single complex polar coordinate of radius $t$, the density in §9.4.6 contributes $\sinh(2t)/(2t)$ and plane polar coordinates contribute $2\pi t\,dt$. Write $u=\cosh^2 t$, so $du=\sinh(2t)\,dt$. The squared coefficient has integral
$$
I_k=C\int_0^\infty(\cosh t)^{-2k}\sinh(2t)\,dt
=C\int_1^\infty u^{-k}\,du=\frac{C}{k-1}\qquad(k>1).
$$
By the diagonal case of Schur orthogonality, the two degrees are $1/C$ and $2/C$. Their ratio is $2$. In the archive's order, take the two parameters $(3/2,1/2)$ and $(5/2,1/2)$. In the basis with the weight-$k$ coordinate first the lowest-type weights are $(2,0)$ and $(3,0)$, since the compact root set is empty and $\rho_N=(1/2,-1/2)$. The sole root gap goes from $1$ to $2$.

Moving the second coordinate of $(3/2,1/2)$ up by one instead makes the entries equal. The corresponding weight-one radial calculation gives $C\int_1^R du/u=C\log R$, which diverges. The integral also illustrates the difference between ordinary and weighted square integrability. Along the radial element the squared Frobenius norm is $2\cosh(2t)=4u-2$. With the Frobenius factor inserted in the coefficient, the norm-square integral at weight two becomes $C\int_1^\infty(4/u-2/u^2)\,du$, which diverges although $I_2$ is finite. The example gives the ordinary degree ratio and illustrates why a consumer asking for the weighted hypothesis needs a separate range argument. [Expository] See the [polar Haar formula](#946-polar-haar-measure-and-the-discrete-series-integrability-bound). The archive's corresponding rank-one polynomial is computed in A2, source table below.

**Definitions and hypotheses.** Fix $G=U(p,q)$, $n=p+q\ge1$, with its signature signs assigned to the ordered diagonal coordinates, and let $m$ be a nonzero positive Haar measure on $G$. Its scalar center $Z=\{zI:|z|=1\}$ is compact. A unitary central character makes $|\langle v,\pi(g)v\rangle|^2$ constant on the cosets of $Z$, even when the coefficient itself acquires a phase along them. Give $Z$ probability Haar and take the compatible Haar $\bar m$ on $G/Z$, equivalently the pushforward of $m$. Quotient integration gives the same integral of this nonnegative function on $G$ and on $G/Z$. If the central Haar has mass $z_0>0$ and the quotient measure is made compatible with it, the group integral is $z_0$ times the quotient integral. Thus the quotient degree is then $z_0$ times the group degree. This convention also works when the two representations have different central characters. Haar quotient integration starts with compactly supported continuous functions and extends to nonnegative measurable functions by equality of the associated Radon measures. [Paper] Knapp, Theorem 8.36 and (8.37), p. 538. [Author PDF](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf)

A parameter $\lambda=(\lambda_1,\ldots,\lambda_n)$ in the archive satisfies $\lambda_1>\cdots>\lambda_n$ and $\lambda_i-(n-1)/2\in\mathbb Z$. It is already a Harish-Chandra parameter in the shifted lattice. A unit shift $\lambda+e_s$ increases coordinate $s$ by one, with the signature signs attached to their original coordinates. There is no further addition of $\rho$ in this operation. The complex root spaces are the off-diagonal matrix units, so their roots have evaluations $\lambda_i-\lambda_j$. Using one root from each pair of opposite roots, set
$$
V(\lambda)=\frac{\prod_{i<j}|\lambda_i-\lambda_j|}{\prod_{i<j}(j-i)}.
$$
Here $\rho_i=(n+1-2i)/2$ has differences $\rho_i-\rho_j=j-i$. Both compact and noncompact roots occur in the numerator. Root differences annihilate the scalar direction, so projecting the parameter onto the trace-zero hyperplane leaves $V$ unchanged. That projection in the root calculation is compatible with integrating coefficient magnitudes on $G/Z$, even for representations with nontrivial central character.

For a supplied irreducible unitary discrete series $\pi$, define $d_m(\pi)>0$ by the usual Schur orthogonality normalization. For each $v\ne0$ its diagonal formula reads
$$
d_m(\pi)=\frac{\|v\|^4}{\int_G|\langle v,\pi(g)v\rangle|^2\,dm(g)}.
$$
This is the archive's $\mathrm{fdegOf}$ whenever the positive formal-degree identity $\mathrm{IsFdeg}$ holds. The numerical hypothesis **HCFdeg** says there is one $c_m>0$ for the fixed group and measure, independent of the parameter and representation, such that $d_m(\pi_\lambda)=c_m V(\lambda)$ for every supplied discrete series with that parameter. In Lean the measure is $\mathrm{muG}(\varepsilon)$ and the hypothesis asserts the full $\mathrm{IsFdeg}$ identity. Existence and identification of the representations at the stated parameters are separate inputs to the comparison. Existence and parameter identification enter through the supplied representations. [Lean, read] A2, source table below.

For a classical example of the numerical formula with a common measure, see Knightly and Li, §A.6, p. 736, remark (1), for the symplectic case. [Paper] [Publisher PDF](https://ems.press/content/serial-article-files/26473)

**Theorem (conditional local ratio).** Suppose the numerical hypothesis holds and discrete series are supplied at the two regular parameters $\lambda$ and $\lambda+\delta$, on the same $G$ and with the same $m$. Then
$$
\frac{d_m(\pi_{\lambda+\delta})}{d_m(\pi_\lambda)}
=\prod_{i<j}\frac{|(\lambda_i-\lambda_j)+(\delta_i-\delta_j)|}{|\lambda_i-\lambda_j|}.
$$
In particular, when $\delta=e_s$ and both parameters satisfy the archive conditions, this simplifies to
$$
\frac{d_m(\pi_{\lambda+e_s})}{d_m(\pi_\lambda)}
=\prod_{t\ne s}\frac{\lambda_s+1-\lambda_t}{\lambda_s-\lambda_t}.
$$

**Proof.** Evaluate the full formal-degree identity with all four vectors equal to $v\ne0$. The coefficient times its complex conjugate is its squared magnitude and the numerator on the Schur side is $\|v\|^4$. The integral is finite and positive, giving the displayed diagonal formula with degree $c_mV(\lambda)$, and the same argument applies to any nonzero vector of the shifted series. Dividing cancels $c_m$ and the positive product $\prod_{i<j}(j-i)$. The original regularity makes every remaining denominator nonzero. Taking the quotient inside the finite product proves the first formula.

For the unit shift, a pair $i<j$ with neither index $s$ contributes $1$. If $i=s$, its factor is $|(\lambda_s-\lambda_j)+1|/|\lambda_s-\lambda_j|$. If $j=s$, negate both differences inside the absolute values to obtain $|(\lambda_s-\lambda_i)+1|/|\lambda_s-\lambda_i|$. These two classes cover each $t\ne s$ once. Now $a=\lambda_s-\lambda_t$ is an integer because the two coordinates belong to the same shifted lattice. Original and shifted regularity say $a\ne0$ and $a\ne-1$. If $a\ge1$, then $a$ and $a+1$ are positive. If $a\le-2$, both are negative. Thus $|a+1|/|a|=(a+1)/a>0$ for every factor, which gives the signed-looking formula with positive value. This is the cancellation used by the archive, including its treatment of pairs where $s$ is the second index. [Lean, read] A2, source table below.

**Second example: the three positive roots for $U(2,1)$.** Take signs $(+,+,-)$ and $\lambda=(5,2,-2)$. The shift lattice is integral here. The pairs $(1,2),(1,3),(2,3)$ have gaps $(3,7,4)$ and $\rho$-gaps $(1,2,1)$. Thus $V(\lambda)=3\cdot7\cdot4/2=42$. After raising coordinate two the gaps become $(2,7,5)$ and the degree polynomial becomes $35$. The ratio is
$$
\frac{35}{42}=\frac{2}{3}\cdot1\cdot\frac54
=\frac{2+1-5}{2-5}\cdot\frac{2+1-(-2)}{2-(-2)}=\frac56.
$$
One changed root is compact and one is noncompact. If we then raise coordinate one, the new gaps are $(3,8,5)$, giving $V(6,3,-2)=60$. This step gives $(3/2)(8/7)=12/7$ and the two steps give $(5/6)(12/7)=10/7=60/42$. The simultaneous shift of coordinates one and two keeps their mutual gap equal to $3$ and changes the other two gaps to $8$ and $5$. It gives $(8/7)(5/4)=10/7$ directly. These are conditional degree ratios when the corresponding series are supplied. Every subset shift of $(5,2,-2)$ has all ordered gaps at least two, so the tuple also witnesses the arithmetic part of the insertion-chain hypotheses. [Expository]

**Regularity and signs.** A collision at the starting parameter makes a root denominator vanish. A collision at the target gives a zero of the polynomial, outside the regular discrete-series hypothesis. The quotient of signed Vandermondes has the sign of the permutation of the target coordinates relative to the starting ordering if a more general shift crosses root walls. The absolute product removes that sign. The unit-step proof uses the integral lattice to rule out a crossing without a collision. To see the role of integrality, take the strictly decreasing real pair $\lambda=(0,-1/2)$ and raise coordinate two. The absolute root quotient is $1$, whereas the signed product is $-1$. Both tuples have distinct entries, but the gap crosses zero without a collision at either endpoint. A genuine failure of square integrability of the self-coefficient also rules out its use in the positive degree identity. Failure to meet a sufficient gap bound in §9.4.6 alone establishes neither divergence nor collision.

**Conditional producers and the actual unit-bound call.** The direct producer `formal_degree_ratio_of_HC_formula` uses the `ds` field of `TensorDS` at an index in `Sm` to obtain the shifted parameter and its discrete-series model. It applies `HCFdeg` twice and uses the diagonal identity and unit-shift lemma just proved. In full, `FormalDegreeRatioAlt D` ranges over every dimension and signature, every parameter and complete complex Hilbert space, each source model $\sigma$, and each `TensorDS` witness $X$. It assumes `IsHCParam`, `IsDS`, and $\operatorname{frob}(g)\operatorname{coefOn}(\sigma,v,w)(g)\in L^2(\mathrm{muG})$ for every pair of $K$-finite vectors. For every $s\in X.\mathrm{Sm}$ and every nonzero source and target vector, it gives the displayed unit quotient of the two `fdegOf` values on `muG`. The `HCFdeg` producer accepts the weighted hypothesis of this interface without using it. The insertion proof `deg_chain` supplies it at each intermediate parameter and uses `adm18` for the `TensorDS` witnesses and their permitted indices. For any subset $I$ let $1_I=\sum_{i\in I}e_i$. When every intermediate $\lambda+1_J$ has gaps at least two, adding a fresh coordinate leaves all ordered gaps positive and preserves shifted integrality. Choose one nonzero vector at each supplied step. For the empty subset the ratio is $1$. For an insertion, multiply the one-step ratio by the ratio already proved from the starting representation to the current one. All degree polynomials are positive, and the induction can divide by the current degree since its ratio to the positive starting degree is positive. Both the degree and the root-polynomial ratios telescope. The result is the comparison between the starting model and the final tensor-branch model at $\lambda+1_I$. [Lean, read] A2, source table below.

**Conditional comparison for `GoodS`.** Fix $D$, $W$, the signature `epsSH D.R` and dimension $2D.R.rS+D.R.k+1$. Take `adm18 D` and `FormalDegreeRatioAlt D`, a parameter $\lambda$ and a finite set $I$ of coordinates. Assume `AllGaps` at least $2$ for every subset shift $\lambda+1_J$. For every $J$ for which $\lambda+1_J$ is an `IsHCParam`, assume that every `IsDS` model at that parameter on any complete complex Hilbert space has Frobenius-weighted $L^2(\mathrm{muG})$ coefficients for all pairs of $K$-finite vectors. At $\lambda+1_I$ assume `GapAtLeast` for some $h_b>\mathrm{thrDS}$ in the original signature. Given $A,A'$ in the same `LocS W` satisfying `GoodS` at $\lambda,\lambda+1_I$, respectively, `up_G` gives the following comparison. Its proof uses the supplied gapped uniqueness at that threshold. In its setting the normalization of $A.\mathrm{deg}$ is $b\,\mathrm{muG}(\varepsilon)$ for $b=\mathrm{cdScale}(D,\varepsilon)>0$. The Cayley matrices in the discrete-series condition and the degree condition can differ. If they are $P'$ and $P$, respectively, then $Q=P(P')^{-1}$ preserves the same signature form since $P^\dagger JP=(P')^\dagger JP'$; conjugation by $Q$ on this group is implemented by the unitary Cayley realization of the representation. Its effect on a coefficient is to replace both vectors by their images under the same isometry. Their norms and inner products are preserved, so the Schur identity keeps its degree on the same measure. The unscaled degree of this Cayley model is consequently $bA.\mathrm{deg}$. A supplied gapped uniqueness isometry identifies the endpoint of the tensor chain with the Cayley model for $A'$. Intertwining gives pointwise identical self-coefficients after transporting the vector, so its unscaled degree is $bA'.\mathrm{deg}$. Cancel $b$ to obtain
$$
\frac{A'.\mathrm{deg}}{A.\mathrm{deg}}=\frac{V(\lambda+1_I)}{V(\lambda)}.
$$
The unit-bound consumer `degree_ratio_unit_bound_of_formal_degree_ratio` also uses the same one-step identity. Its `DegStep` input identifies the two degree ratios and supplies the tensor and weighted hypotheses, so the assumed `ProdBound` bounds the resulting root product. For a downward step it applies the upward bound to the reversed pair, then takes reciprocals of the positive endpoints. [Lean, read] A2, source table below.

**Calls in A2.** A2 has no call to `formal_degree_ratio_of_HC_formula` or `up_G`. The calls to `deg_chain` and `deg_datum` occur inside `up_G`. The actual family unit-bound call in `linkS_all` passes `h90`, `pStep` and `pProd` to `family_degree_ratio_unit_of_degree_and_prodBound`. Here `h90 x i = (h47 x i).2.2.2.2.1` is the fifth conjunct of `aux₃`, supplied through `AllHyp.s47`. Thus this call consumes `FormalDegreeRatioAlt` from a standing hypothesis. The unused `BesselShellOpenHypotheses.p90` is a further interface. [Open] The fulfillment of `AllHyp.s47`, full `GoodS` and declaration-level reachability from `Main` retain their separate proof obligations. [Source record](../sources/SOURCES.md#chapter-9-on-one-haar-measure)

**Classical scope.** Atiyah–Schmid, Theorem (8.1), p. 41, proves Harish-Chandra's formula for the connected semisimple finite-center setting with a compact Cartan, a nonsingular parameter in the shifted character lattice and a common Haar normalization. It multiplies over all roots positive for that parameter. In mixed signature $SU(p,q)$ has finite center and a compact diagonal Cartan. Restricting a unitary representation of $U(p,q)$ with scalar central character to $SU(p,q)$ preserves irreducibility because $U(p,q)=Z\,SU(p,q)$. The compact central factor and the finite overlap $Z\cap SU(p,q)$ are handled by compatible quotient Haar, giving a common normalization factor. The trace-zero restrictions preserve all root evaluations. Hence the numerical quotient here is a classical specialization for identified discrete series. The Lean assumption still names the identification with its own `IsDS` and the normalization on `muG`. [Paper] [Harish-Chandra (1966)](https://doi.org/10.1007/BF02392813) · [Atiyah–Schmid (1977)](https://www.math.utah.edu/~ptrapa/math-library/schmid/atiyah-schmid.pdf)

**Several real places.** On a finite product of real groups, take the product of the chosen quotient Haar measures and use the external Hilbert tensor product of the local discrete series. For a nonzero pure tensor the self-coefficient is the product of the local coefficients and its fourth power of the norm is the product of the fourth powers. Tonelli factors the squared integral into finite positive local integrals. Thus the degree on the product is the product of the local degrees. This conclusion also follows directly for the Schur identity, first on pure tensors by Fubini, then on finite sums by multilinearity and on the Hilbert tensor product by continuity of the resulting $L^2$ coefficient map and pointwise convergence of coefficients. If the finite product of places is denoted by $S_\infty$, the ratio is
$$
\prod_{v\in S_\infty}
\frac{d_{m_v}(\pi'_{v})}{d_{m_v}(\pi_v)}
=\prod_{v\in S_\infty}\frac{V(\lambda'_v)}{V(\lambda_v)}.
$$
Each place may have an independently chosen Haar normalization. Multiplying $m_v$ by $a_v>0$ divides each degree at that place by $a_v$, so it cancels if applied to both families. If one uses $a'_v m_v$ only for the numerator and $a_v m_v$ for the denominator, the ratio instead acquires $\prod_v a_v/a'_v$. A comparison of two different real groups carries their separate degree constants. This product observation concerns the chosen real measures, with no global volume formula assumed. [Expository]

**Source table and reading boundary.** All paths below start at the extraction root of A2. Its joined archive SHA-256 is `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. [Archive record](../sources/SOURCES.md#primary-sources-a)

| Reading | Source | Role |
| --- | --- | --- |
| R3 | `src/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean:2402–2445` | Statement of the numerical hypothesis `HCFdeg`. R3 covers the full bodies of `fdegOf_of_isFdeg`, `hc_int_diff` and `formal_degree_ratio_of_HC_formula`. |
| R3 | `src/Formalism/FormalDegreeBessel/FormalDegreeRatio/DSRatio.lean:10–96`; `src/Formalism/FormalDegreeBessel/FinalDS.lean:16` | Root-factor cancellation, integer sign argument, and the rank-one polynomial. `fdegRatio` calls the proved cancellation. |
| R2 | `src/Formalism/FormalDegreeBessel/StatementDS.lean:11–28,65–71`; `src/Formalism/SharpRestriction/CuspSpanNormBounds/RelevantZeroGramTerms.lean:29–45,72–77`; `src/Formalism/SharpRestriction/CuspSpanNormBounds/LeadMinorK.lean:189–207`; `src/Formalism/SharpRestriction/CuspSpanNormBounds/OnePlaceEstimates.lean:47–54,743–748` | Parameter, polynomial, square integrability, degree, shifted models and comparison interfaces. |
| R3 | `src/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DegreeL2RangeHypothesis.lean:27–92`; `src/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DegIsFdegCayley.lean:16–133` | Insertion induction, extraction of the datum degree, vector transport, Haar scaling and Cayley comparison. |
| R3 | `src/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/DegIUp.lean:121–143`; `src/Formalism/SharpRestriction/CuspSpanNormBounds/AbsoluteAmplitudeSecondOfSource.lean:621–653` | The bodies of `up_G` and the unit-bound consumer. |
| R2 | `src/Formalism/SharpRestriction/CuspSpanNormBounds/NormalizedLocalScale.lean:137–148`; `src/Formalism/RealPlaceAnalysis/InstMeasurableSpaceUJ.lean:21` | `GoodS` and the underlying full-group Haar. |

The general Harish-Chandra classification and its identification with the archive's lowest-type predicate `IsDS` are inputs. The Harish-Chandra numerical formula `HCFdeg` is a separate input. The comparison reads `adm18`, `DegreeL2RangeHypothesis` or the supplied intermediate `hL2`, `deg_DSUniqG` via `BridgeDS3.discrete_series_unique_gapped`, and `DegStep` and `ProdBound` at their interfaces. The auxiliary datum positivity lemma `formal_degree_pos` is used by interface. The induction helper `deg_ind_up` and the positivity helper `deg_fdeg_pos` are also used by interface. The Schur step is developed in [§9.4.8, conditional Schur orthogonality](#conditional-schur-orthogonality-and-formal-degree). Unimodularity, explicit $L^2$ and polar Haar enter with their own hypotheses. The derivation of those inputs and reachability of this comparison from the final RH theorem are outside the reading here [Open].

**Further local producers.** The large-gap translation ray computes the absolute degree on $\mu_{\rm CD}$ under its own family and tie hypotheses. The coordinate-density comparison identifies that Haar, the tensor sandwich supplies the recurrence under its named model and threshold inputs, and the weighted seed supplies the two tensor coefficient slots at $s=2$. These have their own direct calls and recorded scopes. [§9.4.26](#9426-recovering-the-formal-degree-constant-from-a-translation-ray) · [§9.4.27](#9427-paying-the-shared-compact-dual-haar-normalization-from-coordinate-densities) · [§9.4.28](#9428-how-the-tensor-sandwich-determines-a-one-step-formal-degree-ratio) · [§9.4.29](#9429-polar-bounds-for-the-weighted-psim-kernel)

---

### 9.4.8 Analytic orbits and conditional Schur formal degree

For the real-place operator background, the [enveloping algebra companion](09-universal-enveloping-and-complexification.md) constructs the complex associative action from the real Lie operators. It proves the tensor quotient and scalar extension used to evaluate infinitesimal words. [Expository] [Lean, read]

For the finite-place operator background, the [finite-orbit Hecke companion](09-finite-orbit-hecke-operators-and-cartan-spans.md) follows the Cartan span into the local polynomial-identity argument for fixed spaces and proves the finite orbit formula used in Chapter 7. [Expository] [Lean, read]

The degree comparison in [§9.4.7](#947-formal-degree-ratios-under-a-shift-of-the-parameter) starts with representations and square-integrable coefficients on a specified Haar measure. First, an orbit Taylor series passes from the algebraic module generated by a lowest compact type to a closed group-invariant space. Schur orthogonality then computes the coefficient pairing under its square-integrability and measure hypotheses. [Expository]

#### Analytic vectors and the closure of the generated module

Let $M=\mathrm{genSub}(E,V)$ be the algebraic module generated by a lowest $K$-type $V$. The compressed representation uses $H_\lambda=\overline M$. Its group invariance and the rigidity argument both require control of $\sigma(\exp X)v$ from the vectors $X^m\cdot v$ in $M$. The Casimir scalar and the weights of finite word-length layers give a Taylor step that works throughout $M$. Compact directions have a separate estimate, and the polar factorization combines the two. The layer and Casimir inputs enter through the named archive interfaces below. [Expository]

**First example: a finite Fourier vector.** Let $H=L^2(\mathbb R/2\pi\mathbb Z)$ with $\langle f,g\rangle=\frac1{2\pi}\int_0^{2\pi}\overline{f}g\,d\theta$ and orthonormal basis $e_n(\theta)=e^{in\theta}$. Rotation $\sigma(s)f(\theta)=f(\theta-s)$ is unitary, and the derivative of $s\mapsto\sigma(s)f$ at $0$ is $Xf=-f'$, so $Xe_n=-in\,e_n$. Take $f=e_{-1}+2e_0+e_1$, that is $f=2+2\cos\theta$. Then $\lVert f\rVert^2=6$ and $X^mf=i^me_{-1}+(-i)^me_1$ for $m\ge1$, so $\lVert X^mf\rVert=\sqrt2$ for every $m\ge1$. More generally a trigonometric polynomial with frequencies $|n|\le N$ satisfies $\lVert X^mf\rVert\le N^m\lVert f\rVert$. The majorant $\sum_m N^m\lVert f\rVert\,|s|^m/m!=e^{N|s|}\lVert f\rVert$ is finite for every $s$, so the radius is infinite. The Taylor series is
$$
\sum_{m\ge0}\frac{s^m}{m!}X^mf=\sum_n c_n\Big(\sum_{m\ge0}\frac{(-ins)^m}{m!}\Big)e_n=\sum_nc_ne^{-ins}e_n=\sigma(s)f .
$$
Lemma 2 below bounds the error after the term $m=M$ by $\lVert X^{M+1}f\rVert\,|s|^{M+1}/(M+1)!$. At $s=\pi$ and $M=10$ this bound is $\sqrt2\,\pi^{11}/11!\approx0.01042$, while the exact error $\sqrt2\,\big|e^{-i\pi}-\sum_{m\le10}(-i\pi)^m/m!\big|$ is $\approx0.01013$. Here the generated module is $\mathrm{span}\{f,Xf,X^2f\}=\mathrm{span}\{e_{-1},e_0,e_1\}$. Indeed the coefficient matrix of $f,Xf,X^2f$ in this basis is the Vandermonde matrix of the distinct nodes $i,0,-i$ with columns scaled by $1,2,1$, and its determinant is $4i$. The module is finite-dimensional, hence closed, and rotation-stable. The circle is the case $n=1$ of the setting below, with $G=K=U(1)$ and $\mathfrak p=0$. The example shows the mechanism of Theorem F(2), which needs only a finite-dimensional space stable under the operator: one Taylor step with infinite radius suffices. [Expository]

**Second example: an infinite Fourier vector with explicit decay.** Fix $0<r<1$, put $a=\log(1/r)$ and $f_r=\sum_{n\in\mathbb Z}r^{|n|}e_n$, the Poisson kernel. Then $\lVert f_r\rVert^2=\frac{1+r^2}{1-r^2}$ and, for $m\ge1$, $\lVert X^mf_r\rVert^2=2\sum_{n\ge1}n^{2m}e^{-2an}$; for instance $\lVert Xf_r\rVert^2=2r^2(1+r^2)/(1-r^2)^3$. For $b>0$ and $\phi(x)=x^ke^{-bx}$ one has $e^{-b}\phi\le n^ke^{-bn}\le e^b\phi$ on $[n-1,n]$ and on $[n,n+1]$ respectively. Integrating over these intervals and summing gives $e^{-b}k!/b^{k+1}\le\sum_{n\ge1}n^ke^{-bn}\le e^bk!/b^{k+1}$. With $k=2m$, $b=2a$ and $4^m/(2m+1)\le\binom{2m}m\le4^m$ this becomes
$$
\frac{e^{-a}}{\sqrt a}\,\frac{m!}{a^m\sqrt{2m+1}}\ \le\ \lVert X^mf_r\rVert\ \le\ \frac{e^{a}}{\sqrt a}\,\frac{m!}{a^m}\qquad(m\ge1).
$$
Hence the $m$-th Taylor term for a displacement $s$, at any base point, has norm between $\frac{e^{-a}}{\sqrt a}(|s|/a)^m(2m+1)^{-1/2}$ and $\frac{e^a}{\sqrt a}(|s|/a)^m$. For $|s|<a$ the norms are summable, and Corollary 3 below gives norm convergence to $\sigma(s)f_r$. For $|s|>a$ the terms are unbounded and the series diverges. The radius of norm convergence is therefore exactly $a$. It is also the half-width of the strip on which the orbit continues: $z\mapsto\sum_nr^{|n|}e^{-inz}e_n$ has $\lVert\cdot\rVert^2=\sum_nr^{2|n|}e^{2n\operatorname{Im}z}$, finite exactly when $|\operatorname{Im}z|<a$. For $r=\tfrac12$ the radius is $a=\log2\approx0.6931$, with $\lVert f_r\rVert^2=5/3$, $\lVert Xf_r\rVert^2=40/27$ and $\lVert X^2f_r\rVert^2=760/81$. The exact errors of the partial sums up to $m=M$, for $M=10,20,40,60$, are $0.07863$, $0.01560$, $7.313\times10^{-4}$, $3.685\times10^{-5}$ at $s=0.6$, and $1.620$, $5.693$, $84.06$, $1335$ at $s=0.8$. A polynomial $P(X)$ of degree $d$ multiplies the upper bound by at most a polynomial in $m$ of degree $d$, since $(m+j)!/m!\le(m+d)^j$ for $j\le d$. So every vector of the generated module $\{P(X)f_r\}$ has radius at least $a$. To reach the rotation by $\pi$, five steps of length $\pi/5\approx0.628<a$ suffice, while steps of length $\pi/4\approx0.785>a$ do not. At the $j$-th step the expansion point is $s_j=j\pi/5$ and the coefficients are $\sigma(s_j)X^mw$. These are no longer polynomials in $X$ applied to $f_r$; they are limits of such vectors by the previous step. This is the stepping argument of Theorem F(1). The vector $f_r$ is not $K$-finite, so the example lies outside the hypotheses of Theorem F; it isolates the mechanism. It is the classical criterion that a vector of $L^2$ of the circle is weakly analytic exactly when its Fourier coefficients decay exponentially [Paper] (Etingof, *Representations of Lie groups*, Example 6.2, p. 34). [Expository]

**Why smoothness is not enough.** Take $c_n=e^{-\sqrt{|n|}}$ and $f=\sum c_ne_n$. The coefficients decay faster than every power of $|n|$, so $f$ is smooth and every $X^mf$ lies in $L^2$. The single term $n=4m^2$ gives $\lVert X^mf\rVert\ge(2m)^{2m}e^{-2m}$, and with $m!\le m^m$ the $m$-th Taylor term has norm at least $(4m|s|/e^2)^m$. This tends to infinity for every $s\ne0$, so the radius is $0$ and Lemma 2 gives no information. Worse, the conclusion itself can fail for a smooth vector. Let $F\ne0$ be a smooth function on the circle supported in $[\pi/2,3\pi/2]$ with Fourier coefficients $h_n$. Since $F$ vanishes near $0$, $\sum_nh_n(in)^m=F^{(m)}(0)=0$ for every $m$. Put $\phi=\sum_n|h_n|^{1/2}e_n$ and choose $g$ with $\overline{g_n}|h_n|^{1/2}=h_n$; both are smooth. Then $\langle g,X^m\phi\rangle=(-1)^mF^{(m)}(0)=0$ for all $m$, so $g$ is orthogonal to the closure of $\mathrm{span}\{X^m\phi\}$, while $\langle g,\sigma(s)\phi\rangle=F(-s)$ is nonzero for some $s$. The closure of the module generated by $\phi$ is not rotation-stable. Theorem F does not apply to $\phi$. A finite-dimensional subspace stable under $X$ consists of trigonometric polynomials, and $\phi$ is not one, because $F$ has infinitely many nonzero Fourier coefficients (a nonzero trigonometric polynomial cannot vanish on an interval). In Theorem F it is finite-dimensionality, compact stability and the Casimir scalar that produce the factorial growth bound of Lemma 4. [Expository]

**Definitions.** Fix a signature $\varepsilon$ in any order, $J=\operatorname{diag}(\pm1)$, $G=\{g:g^\dagger Jg=J\}$ (`UJset`) and $K=\{k\in U(n):kJ=Jk\}$ (`Kset`). The Lie algebra $\mathfrak g=\{X:X^\dagger J+JX=0\}$ (`inG`) contains $\mathfrak k=\{X\in\mathfrak g:XJ=JX\}$ (`inK`) and $\mathfrak p=\{X\in\mathfrak g:XJ=-JX\}$ (`inP`). An element of $\mathfrak p$ has $X_{ab}=0$ on compact pairs and an element of $\mathfrak k$ has $X_{ab}=0$ on noncompact pairs (`inP_apply_eq_zero`, `inK_apply_eq_zero`). Write $\lVert X\rVert_F=(\sum_{a,b}|X_{ab}|^2)^{1/2}$. Let $H$ be a complex inner product space. It need not be complete. A map $\sigma$ from matrices to bounded operators on $H$ is a unitary representation on $G$ (`IsURepOn`) if $\sigma(1)=1$, $\sigma(ab)=\sigma(a)\sigma(b)$ for $a,b\in G$, each $\sigma(g)$ with $g\in G$ is isometric, and $g\mapsto\sigma(g)v$ is continuous on $G$. A derived representation (`IsDerivedOn`) is a subspace $D\subset H$ with operators $E_{ab}$ on $D$ satisfying the $\mathfrak{gl}_n$ relations (`IsGlRep`), such that $\sigma(k)D\subset D$ for $k\in K$ and, for $X\in\mathfrak g$ and $v\in D$, $t\mapsto\sigma(\exp tX)v$ has derivative $X\cdot v$ at $t=0$. Here $X\cdot v=\sum_{a,b}X_{ab}E_{ab}v$ (`actM`). The generated module $M=\mathrm{genSub}(E,V)$ is the smallest subspace of $D$ containing $V$ and stable under every $E_{ab}$, and $\overline M$ denotes its closure in $H$ (`closGen`). For $V$ stable under the compact-pair operators, $M$ is the union of the layers $L_k$ spanned by words with at most $k$ noncompact factors applied to $V$ (`genSub_eq_iSup_layer`), and $\Omega=\sum_{a,b} E_{ab}E_{ba}$, with $\Omega_K$ the sum over compact pairs and $\rho_c$ the half-sum of positive compact roots in the fixed index order. [Lean, read] `DS/DefsRep.lean:11–48`, `DS/IsInfUnitary.lean:15–96`, `DS/AnalyticVectors/ConjTransposeEqOfInG.lean:74–85`, `src/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/InPApplyEqZero.lean:17–26`, `DS/RigidityTheorems/MultOne.lean:12–14`; the layer identities enter as named inputs (`DS/BochnerInequality/CasValK.lean:15–18`, `DS/BochnerInequality/LayerBasic.lean:86–96`).

**Lemma 1 (orbit calculus).** Assume `IsURepOn` and `IsDerivedOn`, and let $X\in\mathfrak g$, $v\in D$.
1. $\exp(tX)\in G$ for real $t$, so $\lVert\sigma(\exp tX)w\rVert=\lVert w\rVert$ for every $w\in H$.
2. $s\mapsto\sigma(\exp sX)v$ has derivative $\sigma(\exp sX)(X\cdot v)$ at every $s$. It is smooth, and its $m$-th derivative is $\sigma(\exp sX)(X^m\cdot v)$.
3. $\langle E_{ab}x,y\rangle=s_{ab}\langle x,E_{ba}y\rangle$ on $D$, with $s_{ab}=1$ on compact and $-1$ on noncompact pairs (`IsInfUnitary`).

*Proof.* (1) From $X^\dagger J+JX=0$ one gets $(tX)^\dagger=J(-tX)J^{-1}$, so $\exp(tX)^\dagger J\exp(tX)=J\exp(-tX)\exp(tX)=J$ (`exp_smul_mem_UJset`, `norm_orbit_apply`). (2) The exponents $tX$ and $(s-t)X$ commute, so $\exp(sX)=\exp(tX)\exp((s-t)X)$ with both factors in $G$. Multiplicativity gives $\sigma(\exp sX)v=\sigma(\exp tX)\sigma(\exp((s-t)X))v$. The derivative at $s=t$ is the bounded operator $\sigma(\exp tX)$ applied to the derivative at $0$ supplied by `IsDerivedOn` (`hasDerivAt_orbit`). Since $X\cdot v\in D$, induction on $m$ gives the higher derivatives (`iteratedDeriv_orbit`, `contDiff_orbit`). (3) The function $t\mapsto\langle\sigma(e^{tX})v,\sigma(e^{tX})w\rangle$ is constant by (1) (`inner_map_map_of_isURep`). Its derivative at $0$ gives $\langle X\cdot v,w\rangle+\langle v,X\cdot w\rangle=0$ for $X\in\mathfrak g$ (`inner_actM_add_inner_actM`). A complex matrix $Z$ is $\tfrac12(Z-JZ^\dagger J)+\tfrac i2\big(-i(Z+JZ^\dagger J)\big)$ with both brackets in $\mathfrak g$. Combining the two identities gives $\langle Z\cdot x,y\rangle=\langle x,(JZ^\dagger J)\cdot y\rangle$, and $JE_{ab}^\dagger J=s_{ab}E_{ba}$ (`inner_actM_eq`, `theta_single`, `isInfUnitary_of_isDerivedOn`). $\square$ [Lean, read] `DS/AnalyticVectors/ConjTransposeEqOfInG.lean:32–86`, `DS/AnalyticVectors/IteratedDerivOrbit.lean:17–61`, `DS/AnalyticVectors/Unitary.lean:17–125`.

**Lemma 2 (Taylor remainder for an orbit).** Assume `IsURepOn` and `IsDerivedOn`. Let $X\in\mathfrak g$, $v\in D$, and let $a_m\ge\lVert X^m\cdot v\rVert$ for all $m$. Then for real $t_0,t$ and every $N\ge0$,
$$
\Big\lVert\sigma(e^{tX})v-\sum_{m=0}^{N}\frac{(t-t_0)^m}{m!}\,\sigma(e^{t_0X})(X^m\cdot v)\Big\rVert\le a_{N+1}\frac{|t-t_0|^{N+1}}{(N+1)!}.
$$

*Proof.* Let $R$ be the difference inside the norm, and assume $t\ne t_0$. Regard $H$ as a real normed space. Hahn–Banach gives a real-linear functional $\varphi$ with $\lVert\varphi\rVert\le1$ and $\varphi(R)=\lVert R\rVert$ (`exists_dual_vector''`). Put $g(s)=\varphi(\sigma(e^{sX})v)$. By Lemma 1(2) the function $g$ is smooth with $g^{(m)}(s)=\varphi(\sigma(e^{sX})(X^m\cdot v))$ (`iteratedDeriv_dual_orbit`). Hence $\varphi(R)=g(t)-P_N(t)$, where $P_N(t)=\sum_{m\le N}g^{(m)}(t_0)(t-t_0)^m/m!$ is the Taylor polynomial (`taylor_within_apply`). Mathlib's Lagrange form of the remainder is proved as follows. As a function of the base point $u$, the Taylor polynomial $F(u)=\sum_{m\le N}g^{(m)}(u)(t-u)^m/m!$ has derivative $\frac{(t-u)^N}{N!}g^{(N+1)}(u)$, because the derivatives of consecutive terms cancel (`hasDerivWithinAt_taylorWithinEval`, `taylorWithinEval_hasDerivAt_Ioo`). Cauchy's mean value theorem for $F$ and $G(u)=(t-u)^{N+1}$ on the interval between $t_0$ and $t$ (`exists_ratio_hasDerivAt_eq_ratio_slope`) gives a point $\xi$ strictly between them with $(G(t)-G(t_0))F'(\xi)=(F(t)-F(t_0))G'(\xi)$. Now $G(t)=0$, $F(t)=g(t)$, $F(t_0)=P_N(t)$ and $G'(\xi)=-(N+1)(t-\xi)^N\ne0$. Dividing gives $g(t)-P_N(t)=g^{(N+1)}(\xi)(t-t_0)^{N+1}/(N+1)!$ (`taylor_mean_remainder`, `taylor_mean_remainder_lagrange`, `taylor_mean_remainder_lagrange_iteratedDeriv`). Finally $|g^{(N+1)}(\xi)|\le\lVert\sigma(e^{\xi X})(X^{N+1}\cdot v)\rVert=\lVert X^{N+1}\cdot v\rVert\le a_{N+1}$ by Lemma 1(1). $\square$ [Lean, read] `DS/AnalyticVectors/Taylor.lean:17–91`; Mathlib `Analysis/Calculus/Taylor.lean:115–122,139–214,301–361`, `Analysis/Calculus/Deriv/MeanValue.lean:83–94`, `Analysis/Normed/Module/HahnBanach.lean:69–93`.

The scalar reduction is needed because the mean value equality fails for vector-valued functions. Hahn–Banach recovers the norm from one well-chosen functional.

**Corollary 3 (norm convergence).** In Lemma 2, if $\sum_ma_m|t-t_0|^m/m!<\infty$, then the Taylor series $\sum_m\frac{(t-t_0)^m}{m!}\sigma(e^{t_0X})(X^m\cdot v)$ has sum $\sigma(e^{tX})v$ in the norm of $H$.

*Proof.* By Lemma 1(1) the $m$-th term has norm at most $a_m|t-t_0|^m/m!$, so the norms are summable. The terms of a convergent series tend to zero, so by Lemma 2 the partial sums converge to $\sigma(e^{tX})v$. Absolute summability upgrades convergence of the partial sums along $\{0,\ldots,N\}$ to unconditional summation (`hasSum_iff_tendsto_nat_of_summable_norm`). $\square$ [Lean, read] `DS/AnalyticVectors/Taylor.lean:93–117`; Mathlib `Analysis/Normed/Group/InfiniteSum.lean:93–107`.

No completeness of $H$ is used. The limit is not constructed from a Cauchy sequence. It is the orbit vector $\sigma(e^{tX})v$, which exists in advance, and the Mathlib lemma is stated for seminormed groups without a completeness assumption.

**Lemma 4 (noncompact growth along the layers).** Assume `IsGlRep` and `IsInfUnitary`, let $V\subset D$ be finite-dimensional and stable under the compact-pair operators, and let $\Omega v=cv$ on $V$ for a real $c$. Put $d=|\rho_c|^2+c$. There is $R\ge0$ such that for every $k$ and every $x\in L_k$:
1. every nonzero weight vector in $L_k$ of weight $\mu$ satisfies $|\mu+\rho_c|\le R+\sqrt2\,k$;
2. $\operatorname{Re}\langle\Omega_Kx,x\rangle\le\big((R+\sqrt2\,k)^2-|\rho_c|^2\big)\lVert x\rVert^2$;
3. $\sum_{\varepsilon_a\ne\varepsilon_b}\lVert E_{ab}x\rVert^2\le\big((R+\sqrt2\,k)^2-d\big)\lVert x\rVert^2$;
4. for $Y\in\mathfrak p$, $Y\cdot x\in L_{k+1}$ and $\lVert Y\cdot x\rVert\le\lVert Y\rVert_F\,(A+\sqrt2\,k)\lVert x\rVert$, where $A=R+\sqrt{\max(0,-d)}$;
5. for $Y\in\mathfrak p$ and $m\ge0$, $\lVert Y^m\cdot x\rVert\le\lVert Y\rVert_F^m\prod_{l<m}\big(A+\sqrt2\,(k+l)\big)\lVert x\rVert$.

*Proof.* (1) The operators $E_{aa}$ commute and are symmetric on the finite-dimensional space $V$, so they have finitely many joint real weights there, and $R$ bounds $|\nu+\rho_c|$ over them (`exists_weight_bound`). Simultaneous diagonalization and $[E_{cc},E_{ab}]=(\delta_{ca}-\delta_{cb})E_{ab}$ show that $L_k$ is spanned by weight vectors of weight $\nu+\omega$ with $\nu$ a weight of $V$ and $\omega$ a sum of $j\le k$ noncompact roots (`le_span_weightVecs`, `diag_apply_of_weight`, `layer_le_span`). Each root $e_a-e_b$ has length $\sqrt2$, so these weights satisfy the bound. If a weight vector $w\in L_k$ of weight $\mu$ violated it, then $\mu$ would differ from all the spanning weights. A product of factors $E_{aa}-l$ would annihilate a finite spanning family of $w$ and multiply $w$ by a nonzero scalar, forcing $w=0$ (`weight_layer_le`). (2) On the finite-dimensional $K$-stable space $L_k$ the symmetric operator $\Omega_K$ has its quadratic form bounded by the largest $c_K(\mu)=|\mu+\rho_c|^2-|\rho_c|^2$ among $K$-highest weights, by `re_inner_casimirK_le`. Apply (1) (`exists_re_inner_casimirK_layer_le`). (3) Write $\Omega=\Omega_K+\sum_{\varepsilon_a\ne\varepsilon_b}E_{ab}E_{ba}$ (`casimir_apply_eq_casimirK_add`). The sign $s_{ab}=-1$ gives $\operatorname{Re}\langle E_{ab}E_{ba}x,x\rangle=-\lVert E_{ba}x\rVert^2$ on noncompact pairs (`re_inner_casimir_eq`). Since $\Omega$ commutes with every $E_{ab}$, it equals $c$ on every layer (`casimir_eq_smul_on_layer`). Thus $\sum_{\varepsilon_a\ne\varepsilon_b}\lVert E_{ab}x\rVert^2=\operatorname{Re}\langle\Omega_Kx,x\rangle-c\lVert x\rVert^2$, and (2) gives the claim (`exists_sum_nc_norm_sq_le`). (4) Only noncompact entries of $Y$ are nonzero, so $Y\cdot x\in L_{k+1}$ (`actM_mem_layer_succ`). The triangle inequality and Cauchy–Schwarz over index pairs give $\lVert Y\cdot x\rVert\le\lVert Y\rVert_F(\sum_{\varepsilon_a\ne\varepsilon_b}\lVert E_{ab}x\rVert^2)^{1/2}$. Then use (3) and $\sqrt{y^2-d}\le y+\sqrt{\max(0,-d)}$ for $y\ge0$ (`sqrt_sub_le_add`, `norm_actM_le`). (5) Since $Y^l\cdot x\in L_{k+l}$, apply (4) $m$ times (`actM_pow_mem_layer`, `norm_actM_pow_le`). $\square$ [Lean, read] `DS/AnalyticVectors/LayerSpan.lean:16–132`, `DS/AnalyticVectors/WeightBound.lean:32–176`, `DS/AnalyticVectors/NcBound.lean:16–96`, `DS/AnalyticVectors/Growth.lean:17–115`.

This is the only place where the Casimir scalar enters, and any real $c$ is allowed. The gap $h$, $K$-irreducibility of $V$ and the model-specific value $c(\lambda)$ are not used. The archive's own $R$ comes from the finiteness of the weights of $V$; for a $K$-type of highest weight $\Lambda$ one may take $R=|\Lambda+\rho_c|$ by the compact Casimir bound.

**Proposition 5 (a radius independent of the vector).** Under the hypotheses of Lemmas 1 and 4, let $Y\in\mathfrak p$ and $v\in M$, say $v\in L_k$. Put $a_m=\lVert Y\rVert_F^m\prod_{l<m}(A+\sqrt2(k+l))\lVert v\rVert$. Then $\sum_ma_mr^m/m!<\infty$ whenever $r\ge0$ and $\sqrt2\,\lVert Y\rVert_F\,r<1$. Consequently, for all real $t_0,t$ with
$$
|t-t_0|\cdot\sqrt2\,\lVert Y\rVert_F<1,
$$
the Taylor series of $s\mapsto\sigma(e^{sY})v$ at $t_0$ converges in norm to $\sigma(e^{tY})v$. For $Y\ne0$ the admissible step $1/(\sqrt2\lVert Y\rVert_F)$ depends only on $Y$. For $Y=0$ the orbit is constant.

*Proof.* By Lemma 4(5), $a_m\ge\lVert Y^m\cdot v\rVert$. Write $B=\sqrt2$ and $\beta=\lVert Y\rVert_Fr$, so $B\beta<1$. Consecutive terms of $\sum_ma_mr^m/m!$ have ratio $(A+B(k+m))\beta/(m+1)$, which tends to $B\beta$. With $q=(1+B\beta)/2<1$ this ratio is at most $q$ as soon as $m\ge(A+Bk)\beta/(q-B\beta)$, and the comparison with a geometric series gives summability (`summable_prod_mul_pow_div_factorial`, by `summable_of_ratio_norm_eventually_le`; `exists_orbit_bound`). Corollary 3 then applies with $X=Y$ (`orbit_hasSum_taylor`). $\square$ [Lean, read] `DS/AnalyticVectors/Series.lean:11–43`, `DS/AnalyticVectors/Analytic.lean:21–67`; Mathlib `Analysis/SpecificLimits/Normed.lean:631–649`.

The radius of the majorant is exact. With $\alpha=(A+Bk)/B$ one has $\prod_{l<m}(A+B(k+l))=B^m(\alpha)_m$, where $(\alpha)_m$ is the rising factorial, and the binomial series gives $\sum_ma_mr^m/m!=\lVert v\rVert(1-B\lVert Y\rVert_Fr)^{-\alpha}$ for $B\lVert Y\rVert_Fr<1$. For $\alpha>0$, $v\ne0$, and $Y\ne0$ the series diverges at and beyond $r=1/(B\lVert Y\rVert_F)$. The orbit itself may continue further. [Expository]

**Theorem F (closure of the generated module).** Let $H$ be a complex inner product space, not necessarily complete. Assume `IsURepOn` for $\sigma$ on $G$ and `IsDerivedOn` for $(D,E)$. Let $V\subset D$ be finite-dimensional and stable under the compact-pair operators, and let $\Omega v=cv$ on $V$ for some real $c$. Put $M=\mathrm{genSub}(E,V)$.
1. If $Y\in\mathfrak p$ and $w\in M$, then $\sigma(\exp Y)w\in\overline M$ (`exp_apply_mem_topologicalClosure`).
2. If $Z\in\mathfrak k$ and $w\in M$, then $\sigma(\exp Z)w\in\overline M$ (`exp_inK_apply_mem_closure`).
3. $\sigma(g)\overline M\subset\overline M$ for every $g\in G$ (`closure_genSub_stable`).
4. $\overline M$ is the smallest closed subspace of $H$ containing $\sigma(g)v$ for all $g\in G$ and $v\in V$ (with `generatedSub_closure_le`).

*Proof.* (1) Choose an integer $N>\sqrt2\lVert Y\rVert_F$. We prove by induction on $j$ the statement $P(j)$: for every $w\in M$, $\sigma(\exp(\tfrac jNY))w\in\overline M$. The statement quantifies over all of $M$, because the next step uses it at the vectors $Y^m\cdot w$. $P(0)$ holds because $\sigma(1)=1$ and $M\subset\overline M$. Assume $P(j)$ and let $w\in M$. The step from $t_0=j/N$ to $t=(j+1)/N$ has $|t-t_0|\sqrt2\lVert Y\rVert_F=\sqrt2\lVert Y\rVert_F/N<1$, so Proposition 5 gives, in norm,
$$
\sigma\big(e^{\frac{j+1}NY}\big)w=\sum_{m\ge0}\frac{N^{-m}}{m!}\,\sigma\big(e^{\frac jNY}\big)(Y^m\cdot w).
$$
Each $Y^m\cdot w$ lies in $M$ (`closure_actM_pow_mem_genSub`), so each term lies in $\overline M$ by $P(j)$. The partial sums lie in the subspace $\overline M$, and their norm limit lies in $\overline M$ because it is closed. This proves $P(j+1)$, and $P(N)$ is the claim.

(2) Let $w\in M$. By `genSub_eq_iSup_layer` and the monotonicity of the layers, $w\in L_k$ for some $k$. Since $Z_{ab}=0$ on noncompact pairs and the compact-pair operators preserve $L_k$, the operator $Z\cdot$ maps the finite-dimensional space $L_k$ into itself (`actM_mem_layer_of_inK`). With $C$ the operator norm of this restriction, $\lVert Z^m\cdot w\rVert\le C^m\lVert w\rVert$ (`exists_norm_actM_pow_le_of_inK`). The majorant $\sum_mC^m\lVert w\rVert/m!$ converges, so Corollary 3 with $t_0=0$ and $t=1$ writes $\sigma(\exp Z)w$ as the norm limit of the partial sums $\sum_{m\le N}Z^m\cdot w/m!\in L_k\subset M$. Only one step is needed, because the radius is infinite.

(3) First a transfer principle (`closure_mapsTo_of_genSub`). If a bounded operator $T$ maps $M$ into $\overline M$, then $T^{-1}(\overline M)$ is closed and contains $M$, hence contains $\overline M$. Now let $g\in G$. Put $Y=\tfrac12\log(g^\dagger g)$, defined by the functional calculus on the positive definite matrix $g^\dagger g$. From $g^{-1}=Jg^\dagger J$ one gets $(g^\dagger g)^{-1}=Jg^\dagger gJ$. The exponential is injective on Hermitian matrices, so $JYJ=-Y$ and $Y\in\mathfrak p$. Moreover $k=ge^{-Y}$ is unitary and commutes with $J$, so $g=k\,e^Y$ with $k\in K$ (`polar_UJ`). Choose $Z$ by assigning $i\arg z$ to each eigenvalue $z$ in the finite spectrum of $k$. This functional-calculus logarithm satisfies $Z^\dagger=-Z$ because the spectrum lies on the unit circle. It commutes with $J$ because $k$ and $k^\dagger$ do, so $Z\in\mathfrak k$ and $e^Z=k$ (`exists_exp_eq_of_mem_Kset`). Since $K\subset G$ and $k^\dagger g=e^Y\in G$, multiplicativity gives $\sigma(g)=\sigma(e^Z)\sigma(e^Y)$. By (1) and the transfer principle, $\sigma(e^Y)\overline M\subset\overline M$. By (2) and the transfer principle, $\sigma(e^Z)\overline M\subset\overline M$.

(4) By (3), $\sigma(g)V\subset\overline M$ for all $g$. Conversely let $A$ be a closed subspace containing $\sigma(G)V$, and let $T=\{v\in D:\sigma(g)v\in A\text{ for all }g\in G\}$. For $X\in\mathfrak g$ and $v\in T$, the vector $\sigma(g)(X\cdot v)$ is the limit of the difference quotients $t^{-1}\big(\sigma(ge^{tX})v-\sigma(g)v\big)\in A$, so $X\cdot v\in T$. Each $E_{ab}$ is a complex combination of two such $X\cdot$, so $T$ is stable under $E$ and contains $V$. Hence $M\subset T$. Taking $g=1$ gives $M\subset A$ and $\overline M\subset A$. $\square$ [Lean, read] `DS/AnalyticVectors/Closure.lean:20–133`, `DS/AnalyticVectors/ClosureK.lean:19–100`, `DS/AnalyticVectors/PolarJmConjTranspose.lean:87–216`, `DS/AnalyticVectors/ExistsExpEqOfMemKset.lean:22–64`, `DS/RigidityTheorems/MultOneA.lean:92–137`.

**Where each hypothesis is spent.**
1. *Norm convergence* is used in Corollary 3 and in steps (1) and (2). There a vector is shown to lie in $\overline M$ as the norm limit of finite sums of vectors of $\overline M$. The remainder of Lemma 2 is measured in the norm of $H$, and closedness of $\overline M$ is closedness in that norm.
2. *The closure* is unavoidable twice. Already $\sigma(\exp Y)v$ is in general not in $M$: in the $U(1,1)$ example below it has nonzero components on every weight vector $e_m$. In step (1) the coefficients at an intermediate point, $\sigma(e^{\frac jNY})(Y^m\cdot w)$, lie only in $\overline M$, so the induction must be about $\overline M$. The transfer principle in (3) also needs $\overline M$ closed and the operators bounded.
3. *The uniform radius* lets one step size $1/N$ serve every vector of $M$ at every stage. A radius that shrank with the layer index would break the induction, because $Y^m\cdot w$ climbs the layers.
4. *Connectedness of the group* enters only through the factorization $G=\exp(\mathfrak k)\exp(\mathfrak p)$ in (3), that is, through `polar_UJ` and the surjectivity of $\exp:\mathfrak k\to K$ in `exists_exp_eq_of_mem_Kset`. Steps (1) and (2) concern one-parameter subgroups only. For a group with several components they would give stability under the subgroup generated by exponentials, and the other components would need a separate argument. For $U(p,q)$ the group $K=U(p)\times U(q)$ is connected and the logarithm exists. The classical analogue makes the same assumption: Etingof's semisimple groups are connected by definition (*Representations of Lie groups*, §5.3, p. 33) when he proves that the closure of a sub-$(\mathfrak g,K)$-module is invariant (Corollary 6.12, p. 37). [Paper]
5. *Not used:* completeness of $H$, the continuity field of `IsURepOn`, the gap, and the $K$-irreducibility of $V$. Step (2) does not use the Casimir identity either, and step (4) uses neither the Casimir identity nor finite-dimensionality. The archive's wrapper `closGen_stable` carries `CompleteSpace H`, `StdGap` and the integrated $K$-stability of $V$ in its signature, but its proof passes only finite-dimensionality, compact stability and the Casimir identity to `closure_genSub_stable`.

**Corollary G (the actual consumers).** Under the hypotheses of `closGen_stable`, namely `StdGap`, `IsURepOn`, `IsDerivedOn`, `IsKIrrHW` for $\Lambda(\lambda)$, $\Omega=c(\lambda)$ on $V$ and $\sigma(K)V\subset V$:
1. `closGen_stable` is the one-line call `closure_genSub_stable hσ hD hV.1 hV.2.1 hc`. In `rreg_mem_Hlam` it is applied to the right regular representation `rreg` on $L^2(G)$, its smooth domain `smD` with operators `smE`, the datum $V=D_{v_0}$, and the Casimir identity `datumV_casimir` at `DS/DiscreteSeriesExistence/EqZeroOfDatumEmbeddingEqZero.lean:158`. The conclusion is $R(g)H_\lambda\subset H_\lambda$, so the compression `sigLam` is a unitary representation on the closed model.
2. `rigid_orth` takes a linear map $j'$ from $V$ to $H$ that commutes with $K$ and has $j'(V)\perp V$. It proves $\langle j'v',\sigma(g)v\rangle=0$ for all $g\in G$ and $v,v'\in V$. First, `rigid_orth_genSub` gives $j'v'\perp M$ from the layer bound and the $K$-irreducibility of $V$, and `rigid_orth_closure` passes to $j'v'\perp\overline M$ because $(\mathbb Cj'v')^\perp$ is closed. Then the proof repeats Theorem F(3) inline: $g=ke^Y$, $\sigma(g)v=\sigma(k)\sigma(e^Y)v$, with $\sigma(e^Y)v\in\overline M$ by F(1) and $\sigma(k)=\sigma(e^Z)$ preserving $\overline M$ by F(2) and the transfer principle. The same statement is also consumed by `rigid_universal` (`DS/RigidityTheorems/RigidUniversal.lean:65`).
3. `rigid_multOne` combines this with Theorem F(4). The closed space $(\mathbb Cj'v')^\perp$ contains $\sigma(G)V$, hence contains $\overline M$, and it contains $j'v'$ because $j'v'\in\overline M$. So $j'v'=0$. This is the multiplicity-one input of `rigid_irred` (`DS/RigidityTheorems/ClosGenStable.lean:65`) and hence of `sigLam_irred`; `DS/DiscreteSeriesExistence/FunctA.lean:228` calls it directly. $\square$ [Lean, read] `DS/RigidityTheorems/ClosGenStable.lean:13–21`, `DS/DiscreteSeriesExistence/DatumEmbeddingMemHlam.lean:104–138`, `DS/RigidityTheorems/RigidOrth.lean:13–51`, `DS/RigidityTheorems/RorthFunctionalEqZero.lean:246–259`, `DS/RigidityTheorems/MultOne.lean:16–38`.

The compression `sigLam` and the residual test in `formulaF_sigLam` use the projection constructed in [§2.3.2.7.7](02-functional-equations-and-primitive-characters.md#hilbert-projection-and-l2-conditional-expectation).

The hypotheses `rreg_isURepOn` and `isDerivedOn_smE` of the first call, and the datum facts `datumV_isKIrrHW` and `datumV_kStable`, are archive statements used at their interfaces here.

**The archive's radius in $U(1,1)$.** Take $\varepsilon=(+,-)$ and $\lambda=(\tfrac{17}2,-\tfrac{17}2)$, with $V=\mathbb Ce_0$ of weight $\Lambda=(9,-9)$ and the ladder $E_{12}e_m=\sqrt{(m+1)(m+18)}\,e_{m+1}$, $E_{21}e_{m+1}=-\sqrt{(m+1)(m+18)}\,e_m$. The matrix $Y=E_{12}+E_{21}$ is Hermitian with $JYJ=-Y$, so $Y\in\mathfrak p$, and $\lVert Y\rVert_F=\sqrt2$. Proposition 5 allows steps $|t-t_0|<1/2$, and Theorem F(1) reaches $e^Y$ with any $N\ge3$. Here $\rho_c=0$, $c=144$ and $d=144>0$. With the smallest admissible $R=|\Lambda|=9\sqrt2$ one gets $A=9\sqrt2$. On $e_m\in L_m$, Lemma 4(3) is an equality: $\lVert E_{12}e_m\rVert^2+\lVert E_{21}e_m\rVert^2=2m^2+36m+18=2(9+m)^2-144$. Lemma 4(4) bounds $\lVert Y\cdot e_m\rVert=(2m^2+36m+18)^{1/2}$ by $2m+18$. The loss, a factor tending to $\sqrt2$, comes from the triangle inequality: the two components of $Y\cdot e_m$ are orthogonal. For $v=e_0$ one gets $a_m=2^m(9)_m$, and the majorant is $\sum_ma_mr^m/m!=(1-2r)^{-9}$.

The orbit itself is explicit. Put $c_m(t)=(\cosh t)^{-18}\binom{m+17}m^{1/2}\tanh^mt$. These functions satisfy the ladder equations $c_m'=\sqrt{m(m+17)}\,c_{m-1}-\sqrt{(m+1)(m+18)}\,c_{m+1}$ with $c_m(0)=\delta_{m0}$, which are the equations $c'=Y\cdot c$ in coordinates. By induction their $j$-th derivatives at $0$ are the coordinates of $Y^j\cdot e_0$. For $|t|<1/2$, Proposition 5 identifies $\sigma(e^{tY})e_0$ with its Taylor series at $0$, whose coefficients are the same vectors $Y^j\cdot e_0/j!$. So $\langle e_m,\sigma(e^{tY})e_0\rangle=c_m(t)$ for $|t|<1/2$, and analytic continuation along $\mathbb R$ extends this to all real $t$, since both sides are real analytic there by Proposition 5. In particular $\langle e_0,\sigma(e^{tY})e_0\rangle=(\cosh t)^{-18}$ is the weight-$18$ coefficient of §9.4.7. For complex $z=x+iy$ with $|y|<\pi/4$ one finds $\sum_m|c_m(z)|^2=|\cosh z|^{-36}(1-|\tanh z|^2)^{-18}=(\cos2y)^{-18}$. For $\pi/4<|y|<\pi/2$ one has $|\tanh z|>1$ and the series diverges. So the orbit of $e_0$ has radius exactly $\pi/4\approx0.785$ at every real point, and the archive's admissible step $1/2$ is a safe underestimate. Every $c_m(t)$ with $t\ne0$ is nonzero, so $\sigma(e^{tY})e_0\notin M$, which is why Theorem F concerns $\overline M$. The Taylor series at $0$, computed from the ladder with $200$ terms at $t=0.4$, reproduces $c_0,\ldots,c_{39}$ to $10^{-40}$. [Expository]

**Remarks.**
1. *Classical route.* Harish-Chandra's analyticity theorem says that every $K$-finite vector of an admissible representation of a semisimple group is weakly analytic: all its matrix coefficients are real analytic. In Etingof's account (Theorem 6.3 and §6.3, pp. 34–36) a $K$-finite vector is annihilated by a nonzero polynomial in a $K$-invariant elliptic Laplacian, and analytic elliptic regularity makes every matrix coefficient real analytic. Corollary 6.12 then uses Hahn–Banach and the vanishing of all derivatives at the identity, which determines an analytic function on the connected group. The archive does not use elliptic regularity. It proves norm convergence of the orbit's Taylor series with an explicit radius, from the Casimir identity and the layer weights. The price is that it works only on the module generated by a finite-dimensional compact-stable $V$ with a Casimir scalar, as in the generated-module construction above. [Paper] P. Etingof, *Representations of Lie groups*, arXiv:2401.01446v3, pp. 33–37. Harish-Chandra, *Representations of a semisimple Lie group on a Banach space. I*, Trans. Amer. Math. Soc. 75 (1953), 185–243, and E. Nelson, *Analytic vectors*, Ann. of Math. 70 (1959), 572–615, are original sources for analytic vectors. Only their bibliographic records were checked here.
2. *Strong continuity.* The derivative field of `IsDerivedOn` is a strong derivative at $t=0$ for each $v\in D$. Lemma 1(2) moves it to every $t$ with the group law. The continuity field of `IsURepOn` is not used in this subsection.
3. *Other callers.* `closGen_stable` is also called in the trace-formula files of `DS/TensorRepresentations/`, in `DS/DiscreteSeriesExistence/PropsEquiv.lean:141,143,183`, `DS/DiscreteSeriesExistence/InfCharData.lean:38,152`, `DS/DiscreteSeriesExistence/FormulaF.lean:28,33`, `DS/DiscreteSeriesExistence/FunctA.lean:192`, `DS/DiscreteSeriesExistence/ExistsKhwGenSubOfKType.lean:171` and `DS/LaplaceOperators/LaplaceEstimates/ClosedIrreducibleLowestTypeData.lean:78`. `closure_genSub_stable` is called directly in `DS/TensorRepresentations/TraceFormulaG.lean:191` and `DS/LaplaceOperators/LaplaceEstimates/ImageLeClosGen.lean:124`. The compact-direction step reuses `hasSum_orbit_of_bound` in `DS/DiscreteSeriesExistence/BridgeExpK.lean:72`, `DS/TensorRepresentations/TraceFormulaL.lean:29` and `DS/DiscreteSeriesExistence/PropsEquivB.lean:206`, and the tensor-product files use it for general $X$ (`DS/TensorRepresentations/CoefDTensActPow.lean:155`, `DS/TensorRepresentations/CoefETensGrpMul.lean:146`). The $G_2$ directory repeats the chain (`DS/ExceptionalGroupG2/RigidityG2/ClosGenStable.lean:22–30`). These call sites are recorded at statement level.

**Source table and reading boundary.** Paths are relative to the extraction root of A2 (`lean.tar.gz`, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`), with `DS` = `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries`. Mathlib paths are relative to `Mathlib/` at the archive's pinned commit `0df444a360eaa60ab8c11dca51a86af692955474`. [Archive record](../sources/SOURCES.md#primary-sources-a)

| Reading | Source | Role |
| --- | --- | --- |
| R3 | `DS/DefsRep.lean:11–48`; `DS/IsInfUnitary.lean:15–96`; `DS/AnalyticVectors/ConjTransposeEqOfInG.lean:14–86`; `src/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/InPApplyEqZero.lean:3–26`; `DS/AnalyticVectors/IteratedDerivOrbit.lean:17–61`; `DS/AnalyticVectors/Unitary.lean:17–125` | Definitions, $\exp(\mathfrak g)\subset G$, orbit derivatives and infinitesimal unitarity (Lemma 1). |
| R3 | `DS/AnalyticVectors/Taylor.lean:17–117`; Mathlib `Analysis/Calculus/Taylor.lean:61–122,139–214,301–361`, `Analysis/Calculus/Deriv/MeanValue.lean:83–94`, `Analysis/Normed/Module/HahnBanach.lean:60–93`, `Analysis/Normed/Group/InfiniteSum.lean:93–107` | The remainder (Lemma 2) and norm convergence (Corollary 3). |
| R3 | `DS/AnalyticVectors/LayerSpan.lean:16–132`; `DS/AnalyticVectors/WeightBound.lean:13–176`; `DS/AnalyticVectors/NcBound.lean:16–96`; `DS/AnalyticVectors/Growth.lean:17–115` | Noncompact growth along the layers (Lemma 4). |
| R3 | `DS/AnalyticVectors/Series.lean:11–43`; `DS/AnalyticVectors/Analytic.lean:21–67`; Mathlib `Analysis/SpecificLimits/Normed.lean:631–649` | The uniform radius (Proposition 5). |
| R3 | `DS/AnalyticVectors/Closure.lean:20–133`; `DS/AnalyticVectors/ClosureK.lean:19–100`; `DS/AnalyticVectors/PolarJmConjTranspose.lean:14–216`; `DS/AnalyticVectors/ExistsExpEqOfMemKset.lean:11–64`; `DS/RigidityTheorems/MultOneA.lean:71–141` | Theorem F. |
| R3 | `DS/RigidityTheorems/ClosGenStable.lean:13–21`; `DS/DiscreteSeriesExistence/DatumEmbeddingMemHlam.lean:104–138`; `DS/RigidityTheorems/RigidOrth.lean:13–51`; `DS/RigidityTheorems/RorthFunctionalEqZero.lean:246–259`; `DS/RigidityTheorems/MultOne.lean:12–38` | Corollary G. |
| inherited | `DS/BochnerInequality/CasValK.lean:15–25`; `DS/BochnerInequality/LayerBasic.lean:17–116`; `DS/BochnerInequality/KUnitB.lean:112–135`; `DS/BochnerInequality/IsKUnitaryOfIsInfUnitary.lean:19–131`; `DS/CasimirAlgebra/MulMulSubMulMulEqAdd.lean:28–55`; `DS/RigidityTheorems/RorthFunctionalEqZero.lean:29–68,204–244`; `DS/RigidityTheorems/ClosGenStable.lean:23–102`; `DS/RigidityTheorems/RigidUniversal.lean:12–72`; `DS/DiscreteSeriesExistence/EqZeroOfDatumEmbeddingEqZero.lean:158` | Layers, the $\Omega_K$ bound, Casimir commutation, the Casimir transport and the orthogonality chain, consumed at the named interfaces. |
| R2 | `DS/DiscreteSeriesExistence/SquareIntegrableInnerProduct.lean:19`; `DS/DiscreteSeriesExistence/RregRep.lean:118`; `DS/DiscreteSeriesExistence/Smooth.lean:37–55`; `DS/DiscreteSeriesExistence/DatumIrr.lean:42`; `DS/DiscreteSeriesExistence/EqZeroOfDatumEmbeddingEqZero.lean:190`; `DS/DiscreteSeriesExistence/FunctA.lean:192,228`; `DS/DiscreteSeriesExistence/PropsEquiv.lean:141,143,183`; `DS/DiscreteSeriesExistence/InfCharData.lean:38,152`; `DS/DiscreteSeriesExistence/BridgeExpK.lean:72`; `DS/DiscreteSeriesExistence/PropsEquivB.lean:206`; `DS/TensorRepresentations/TraceFormulaG.lean:191`; `DS/TensorRepresentations/TraceFormulaL.lean:29`; `DS/LaplaceOperators/LaplaceEstimates/ImageLeClosGen.lean:124`; `DS/ExceptionalGroupG2/RigidityG2/ClosGenStable.lean:22–30` | Hypotheses of the `rreg` call and further call sites. |

The Hermitian logarithm, its inverse identities and its norm continuity are proved in [Norm continuity of the positive invertible matrix logarithm](09-positive-invertible-matrix-logarithm.md). The calculus commutation rule (`Commute.cfc`), the unit-circle spectrum of unitary matrices, the Hahn–Banach extension `exists_extension_norm_eq` behind `exists_dual_vector`, and Rolle's theorem behind Cauchy's mean value theorem are used at their interfaces. The supplies `rreg_isURepOn`, `isDerivedOn_smE`, `datumV_isKIrrHW` and `datumV_kStable`, the weighted filtration behind `SmoothVectorGrowthBound`, the `BridgeExpK`, `BridgeHW`, and `BridgeWt` inputs, the arbitrary-`IsDS` packages `HCMultDSG` and `LowKMultOneG`, Harish-Chandra's general classification and reachability from `src/Main.lean` remain named inputs at their existing scope [Open]. Source inspection and the book build check the exposition; they are not a Lean kernel check.

**Review.** Local R3 [Lean, read] for the named bodies above. The different-source review upheld the orbit calculus, remainder, radius, closure and named calls under their stated inputs. The Fourier and rank-one checks are finite calculation evidence. [Source and review record](../sources/SOURCES.md#chapter-9-analytic-orbits-and-compact-representation-theory)

#### Conditional Schur orthogonality and formal degree

The period matrices in §9.4.5 pair period vectors. Their local estimates involve pairings of matrix coefficients. To normalize these pairings we need an exact diagonal integral, with its dependence on Haar measure. Throughout this section inner products are conjugate-linear in the first variable.

**Example 1 [Expository] (the two-dimensional representation of $S_3$).** Write $S_3=\{r^j,r^js:0\le j<3\}$, with $r^3=s^2=1$ and $srs=r^{-1}$. Let $r$ act by $\operatorname{diag}(\omega,\omega^{-1})$, $\omega=\exp(2\pi i/3)$, and let $s$ exchange the coordinate vectors. These unitary matrices satisfy the relations, and $s$ interchanges the two eigenlines of $r$, proving irreducibility. For $f_{ab}(g)=\langle e_a,\pi(g)e_b\rangle$, the two diagonal entries on $r^j$ are $\omega^j,\omega^{-j}$, and the off-diagonal entries vanish. On $r^js$ the same values appear off the diagonal and the diagonal entries vanish. Each entry thus has squared sum $3$. Entries on disjoint supports pair to zero, and a pair on the same support has cross sum $\sum_{j=0}^2\omega^{2j}=0$. The four squared norms for probability Haar are $1/2$, so the degree is $2$. For counting Haar they are $3$, so the degree is $1/3$. In particular $\sum_g f_{11}(g)^2=0$ whereas $\sum_g|f_{11}(g)|^2=3$. For the general finite-group theorem see Etingof et al., §3.7, Proposition 3.14, pp. 39–40. [Original text](https://arxiv.org/pdf/0901.0827v5)

**Example 2 [Expository] (a central circle).** On $\mathbb T\times S_3$ take $\pi(z,g)=z\pi_0(g)$ with $\pi_0$ from Example 1. Restriction to $S_3$ proves irreducibility. Every coefficient picks up the phase $z$, which cancels in a product with a conjugated coefficient. Give $\mathbb T$ measure $d\theta$ of mass $2\pi$ and $S_3$ probability Haar. The squared integral of the first diagonal coefficient is $(2\pi)(3/6)=\pi$ on the group and $1/2$ on its quotient by $\mathbb T$. The respective degrees are $1/\pi$ and $2$. Replacing $d\theta$ by $d\theta/(2\pi)$ makes the degrees agree.

**Definition.** Let $G$ be second-countable and locally compact, $Z$ a closed central subgroup, possibly trivial, and $Q=G/Z$. Let $\pi$ be a strongly continuous unitary representation on a nonzero complex Hilbert space $H$ with no proper nonzero closed invariant subspace. Write $c_{v,w}(g)=\langle w,\pi(g)v\rangle$. The bounded Schur lemma gives $\pi(z)=\chi(z)I$ on $Z$, with $\chi$ a continuous unitary character by strong continuity. Thus $|c_{v,w}|^2$ is a continuous scalar function on $Q$. Square integrability over $Q$ means that all these squares have finite integral against a fixed nonzero Haar measure $\nu$.

**Lemma (bounded Schur lemma).** Every bounded operator commuting with $\pi(G)$ is scalar.

*Proof.* The adjoint also commutes because $\pi(g)^\dagger=\pi(g^{-1})$, so it suffices to handle a commuting self-adjoint operator $A$. If its spectrum contained distinct points $s,t$, take continuous functions $f,h$ supported in disjoint neighborhoods of $s,t$, respectively, and nonzero there. Functional calculus makes $f(A),h(A)$ nonzero, commuting with $\pi(G)$, with $f(A)h(A)=0$. The kernel of $f(A)$ is proper and closed, invariant under the representation, and contains the nonzero range of $h(A)$. This contradicts irreducibility. The spectrum is nonempty and therefore a singleton. Functional calculus makes $A$ scalar. Apply this to the real and imaginary self-adjoint parts of an arbitrary commuting operator. $\square$

**Theorem (conditional Schur orthogonality).** Suppose $Q$ is unimodular and all coefficients are square integrable over $Q$. Then $c_{v,w}\overline{c_{v',w'}}$ descends and is integrable, and for a unique $d_\nu>0$ one has

$$
\int_Q c_{v,w}\overline{c_{v',w'}}\,d\nu
=\frac{\langle v',v\rangle\langle w,w'\rangle}{d_\nu}.
$$

For any $e\ne0$, $d_\nu=\|e\|^4/\int_Q|c_{e,e}|^2\,d\nu$. The degree for $a\nu$ is $d_\nu/a$ for $0<a<\infty$. Mixed pairings between inequivalent representations satisfying these hypotheses vanish when their characters on $Z$ agree.

*Proof.* The phases cancel and Cauchy–Schwarz gives integrability. Use a Borel section of $G\to Q$, available for second-countable locally compact groups, to evaluate coefficients in $L^2(Q,\nu)$. The choice changes each coefficient by the same phase and hence leaves the product unchanged. For fixed $v$, $S_v:w\mapsto\overline{c_{v,w}}$ is linear and bounded. Indeed, if $w_n\to w$ and $S_vw_n\to F$ in $L^2$, choose a subsequence for which the sum of squared $L^2$ errors is finite. Tonelli gives convergence to $F$ almost everywhere along that subsequence. Pointwise continuity in $w$ identifies the limit with $S_vw$. The graph is closed, so the [Banach closed graph theorem](09-banach-open-mapping-and-closed-graph.md#the-continuous-inverse-and-the-closed-graph) applies.

Put $A_{v,v'}=S_v^\dagger S_{v'}$. Its matrix entry $\langle w,A_{v,v'}w'\rangle$ equals the integral $I(v,w;v',w')$ in the statement. Replacing $w,w'$ by $\pi(a)w,\pi(a)w'$ translates the descended product by $g\mapsto a^{-1}g$. Left invariance implies $\pi(a)^\dagger A_{v,v'}\pi(a)=A_{v,v'}$. Schur's lemma gives $I(v,w;v',w')=b(v,v')\langle w,w'\rangle$. Since $c_{v,w}(g^{-1})=\overline{c_{w,v}(g)}$ and inversion preserves Haar, $I(v,w;v',w')=I(w',v';w,v)$. Set $w=w'=e\ne0$. This gives $b(v,v')\|e\|^2=b(e,e)\langle v',v\rangle$. The continuous square of the diagonal coefficient is $\|e\|^4$ at the identity coset, so its integral $J$ is positive by positivity of Haar on open sets. It is finite by hypothesis, and $J=b(e,e)\|e\|^2$. Substitution gives the theorem and the Haar scaling follows by multiplying $J$ by $a$.

For two representations, use $B=(S^{(1)}_v)^\dagger S^{(2)}_{v'}$. A common central character gives descent and the same left-translation argument yields $B\pi_2(a)=\pi_1(a)B$. Thus $B^\dagger B$ is scalar. If $B\ne0$, the scalar is positive, and rescaling $B$ gives an isometry with closed nonzero invariant range. This range is the whole target by irreducibility, contradicting inequivalence. With different central characters the mixed product transforms by their quotient, so a nonzero product does not descend as a scalar. $\square$

**Remark (full group Haar).** Choose $dg,dz,d\nu$ compatibly by Weil's integration formula $\int_G F\,dg=\int_Q\int_Z F(gz)\,dz\,d\nu(gZ)$. For compact $Z$ of Haar mass $M$, the full-group integral of a descended product is $M$ times the quotient integral. Consequently $d_{dg}=d_\nu/M$. If $Z$ is noncompact, its Haar mass is infinite, so the full-group integral of $|c_{e,e}|^2$ diverges by Tonelli, even if the quotient integral is finite. For the positive-rank real unitary groups below the scalar center is compact. Haar on the group and Haar on the quotient yield equal degrees with probability Haar on the central fiber. Aniello's Lemma 2 gives this measure decomposition. Theorems 1 and 3, including (42), give the more general orthogonality theorem and its operator for nonunimodular groups. The center-quotient proof here is a teaching extension. [Original text](https://arxiv.org/pdf/quant-ph/0302200)

**Remark (the square-integrability hypothesis).** Unitarity bounds $|c_{v,w}(g)|$ by $\|v\|\|w\|$. This suffices on a compact group. For the trivial representation of $U(1,1)$, the unit-vector coefficient is $1$ even on the quotient by the center, which contains the unbounded image of the hyperbolic one-parameter subgroup
$\begin{pmatrix}\cosh t&\sinh t\\\sinh t&\cosh t\end{pmatrix}$.
Its matrix norm descends through the compact scalar center. A noncompact locally compact group has infinite Haar measure: translates of a relatively compact open identity neighborhood can be chosen inductively disjoint by avoiding a finite union of compact sets. Here $S_v$ does not take values in $L^2$ and the degree formula has no finite positive solution. At a nonarchimedean place the same conditional argument requires square integrability for the actual local coefficients on the stated domain. A finite-group computation checks the normalization for its own counting measure.

**The actual local datum.** All archive paths here are relative to the extracted A2 archive root, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. In `RelevantZeroGramTerms.lean`, `IsURepOn` records the representation law, norm preservation and continuous orbits. `IsFdeg` records both the integrability of the conjugated product and the four-vector identity with a positive denominator. `IsDS` supplies completeness, nontriviality, irreducibility and all-coefficient `IsSqIntOn` against `muG ε`, as well as lowest-$K$-type clauses used elsewhere. Restriction to the group subtype supplies the actual strongly continuous unitary representation, since the operator for $g^{-1}$ is inverse to the isometry for $g$. [Lean, read] `src/Formalism/SharpRestriction/CuspSpanNormBounds/RelevantZeroGramTerms.lean:23–76`. A clause-by-clause reading, the direct Schur producer on `muG ε` and the off-diagonal consumers are in [§9.4.36](#9436-unitary-representations-formal-degrees-and-discrete-series-behind-the-gram-off-diagonal-bounds).

The row interface `IsRowsDS D τ σ` uses `epsSH D.R` and `lamSH D.R (D.hc τ)`. In the local moment proof the actual action is `A.σ` on `A.H`. The `GoodS D lam' A` field `IsDSHpk` supplies `hDSH`. From `GoodW` the proof takes the supported left Haar measure `W.μG` and its witness `hG`. Unpacking `hDSH` gives an invertible unitary matrix $P$ with $P^\dagger J_\epsilon P=H_{\rm pk}$ and `IsDS` for $\sigma_P(g)=\sigma(P^{-1}gP)$. The two form identities give the continuous group isomorphism $\iota_P(g)=P^{-1}gP$ from $U(J_\epsilon)$ onto $U(H_{\rm pk})$, with inverse conjugation by $P$. For $\mu_0=\mathrm{muG}(\epsilon)$, Haar uniqueness compares `W.μG` to $(\iota_P)_*\mu_0$ by a positive finite factor $a$. Pullback preserves the integrable products and their integrals, and multiplication by $a$ scales the integrals. The degree on `W.μG` is $d_{\mu_0}/a$. [Lean, read] `src/Formalism/SharpRestriction/CuspSpanNormBounds/RelevantZeroGramTerms.lean:104–114,144–147,177–180` and `src/Formalism/SharpRestriction/CuspSpanNormBounds/NormalizedLocalScale.lean:127–147`.

**Production proof.** The actual call `DiscreteSeriesInnerProducts.schurH A.σ hDSH hG` uses `BridgeCSchur.fdeg_of_DS` on $\sigma_P$. Its `Tlin` and `Tcl` use the conjugate coefficient and the closed graph argument above. The [Banach companion](09-banach-open-mapping-and-closed-graph.md#back-to-the-same-coefficient-map) follows the original `Tlin_cont` through the sequential closed graph theorem to the bounded map used in `Aop`. `Aop` is the adjoint composition, `Aop_comm` uses left translations, and `Iint_inv` identifies the scalar in the other vector slots. The resulting `IsFdeg` is transported by the measurable Cayley embedding in `DiscreteSeriesInnerProducts.schurH`. A second archive proof, `SqRep.ortho`, fixes $w$ and uses $v\mapsto c_{v,w}$, right translations, and inversion. Its `fdeg_exists` and `schur_hpk` supply `PI.WBL.NIS.schurH`. Both proofs use unimodularity of the signature group and Haar positivity on open sets. The first transport constructs a measurable embedding by composing the closed matrix embedding with the ambient conjugation homeomorphism. Left translation by $s$ in the target pulls back to left translation by $PsP^{-1}$. This proves left invariance of the pushed measure, with support on the target group. Comparing the two supported measures to the same bi-invariant reference with factors $c_1,c_2$ gives $a=c_1/c_2$. [Lean, read] `src/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSchur.lean:18–137,146–385,549–629`, `src/Formalism/SharpRestriction/CuspSpanNormBounds/ExpansionFromLemmaB.lean:20–94` and `src/Formalism/SharpRestriction/CuspSpanNormBounds/SchurRelationsDiscreteSeries.lean:25–387,501–632,657–681`, `src/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FramedTwoCoboundaries.lean:17–93` and `src/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/SchurDecayBounds/SchurH.lean:6–11`. The upstream Haar existence and polar-decomposition dependencies are used at their stated interfaces.

The numerical field `A.deg` in `GoodS` is for $b\mu_0$, with positive $b$ given by `D.s.cdScale` at the given rank and signature. Its Cayley witness can differ from the witness for `IsDSHpk`. For two such matrices $P,P'$, the form identity gives $Q_0=P'P^{-1}\in U(J_\epsilon)$, and $\sigma_P(g)=\sigma_{P'}(Q_0)\sigma_{P'}(g)\sigma_{P'}(Q_0)^{-1}$. The same unitary change of vectors in both slots preserves the four-vector relation. On $b\mu_0$ the diagonal quotient equals `A.deg` for every nonzero vector. On $\mu_0$ it is $b$ times that value, so the degree on `W.μG` is $(b/a)\,\mathrm{A.deg}$. In particular the coefficient bound on the measure actually passed to Schur orthogonality carries $a/(b\,\mathrm{A.deg})$. [Lean, read] `src/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DegIsFdegCayley.lean:16–58,74–133` and `src/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DegreeL2RangeHypothesis.lean:85–92`.

**Corollary (Gram coefficient and moment).** With the Haar degree $d$, the integral of the absolute value of the coefficient product is bounded by $\|v\|\|v'\|\|w\|\|w'\|/d$, by Cauchy–Schwarz and the two diagonal identities. For a finite family $c_i=c_{v_i,w_i}$, the integrated Gram coefficients $G_{ij}=\int\overline{c_i}c_j\,d\nu$ therefore obey
$$
|G_{ij}|\le \frac{\|v_i\|\|w_i\|\|v_j\|\|w_j\|}{d},
\qquad
\int\Big|\sum_i z_i c_i\Big|^2\,d\nu
\le \frac{\big(\sum_i |z_i|\,\|v_i\|\|w_i\|\big)^2}{d}.
$$
The second bound follows by expanding the finite square and applying the first to each term. For two orthonormal lists and all pairs of their indices, the Gram matrix is $d^{-1}$ times the identity.

In `besselSchur'_of_tie` the call `schurH A.σ hDSH hG` is followed by `fdegH_eq`, making the degree independent of the nonzero diagonal test vector. The separately supplied Bessel norm identity `hlb` has the positive scalar $|\ell(\sigma(x_0)w_0)|^2$ on both sides. Cancel it to get $\|\ell(\sigma(\cdot)v)\|_{L^2(\nu_S)}^2=\|v\|^2/d$ for smooth $v$, with zero handled directly. The supplied multiplicity-one relation $B=\gamma\ell$ then gives the squared moment $|\gamma|^2\|v\|^2/d$, using the quotient support and smooth-orbit hypotheses to apply the relation almost everywhere. Comparing with the same squared moment at `A.v0` gives multiplication by $\|v\|^2/\|A.v0\|^2$. Using the supplied `GoodS` identity for $A.\Phi$, the result is
$$
\int \|B(\sigma(g)v)\|^2\,d\nu_S(g)
=A.c_N\,\dim(W.Wp)\,\frac{\|v\|^2}{\|A.v_0\|^2}.
$$
Here $\nu_S$ is the Bessel quotient measure in `GoodW`. The group coefficient integral that defines $d$ uses $W.\mu_G$. [Lean, read] `src/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomSchur.lean:46–109,114–173` for the inputs and the moment step, and `src/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FamilyMomentBoundOfHypotheses.lean:49–54` for its cross-multiplied statement.

**Archimedean product of coefficient pairings.** There is also a direct coefficient consumer on the product of the real signature groups. In `pj_Q_pure`, for each place $j$ apply the supplied formal-degree statement `adm1` to the actual $X.\sigma_j$ and its `IsDS` witness. A nonzero $X.w_j$ identifies the degree with `fdegOf`. The tensor action and tensor inner product turn the integrand for four pure tensors into the product of the local conjugated pairings. All factors are integrable, so Fubini gives the four-vector identity with denominator $\prod_j d_j$ and the product Haar measure. The result extends to the algebraic span of pure tensors by expanding the first and fourth slots linearly and the second and third conjugate-linearly. Each expansion is finite, so every term remains integrable. Taking identical pairs and using $z\overline z=|z|^2$ gives the diagonal identity for $\|c_{v,w}\|_2^2$ on that span and Cauchy–Schwarz gives the same Gram coefficient bound with $d=\prod_j d_j$. [Lean, read] `src/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/SchurRelationAddSecond.lean:16–18,22–164`. The local `adm1` proof is `formal_degree_exists_local` in `src/Formalism/SharpRestriction/CuspSpanNormBounds/SchurRelationsDiscreteSeries.lean:673–684`.

**Reading boundary.** `RelevantZeroGramTerms` selects relevant terms with `Gterm = 0` and unequal flags. `K2` sums their operators. The local coefficient and moment bound gives the analytic normalization before the geometric summations. The block bound still needs the actual pair estimates and vanishing supplied by `TheoremK2PairBound` and `RelevantZeroTermsVanish`. [Lean] `src/Formalism/SharpRestriction/CuspSpanNormBounds/RelevantZeroGramTerms.lean:349–366` and `src/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NormAdditiveCharacterTypePrimeEqOne.lean:380–420`.

The actual discrete-series existence input `DiscreteSeriesExists` to `dsigExT_of`, the classification, and the construction of the all-coefficient `IsSqIntOn` witness for those representations remain further inputs [Lean], as do the weighted `DegreeL2RangeHypothesis` and numerical `HCFormalDegree` comparisons. See `src/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeUnderScaleOfGeneral.lean:144–155`, `src/Formalism/SharpRestriction/CuspSpanNormBounds/DiscreteSeriesWeylDimension.lean:102–105`, `src/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DegreeL2RangeHypothesis.lean:17–23` and `src/Formalism/LocalToGlobal/GlobalTheory/GL5/Statement.lean:69–76`. The Bessel norm identity, nonvanishing and the relation between the Bessel functionals are supplied here, with `AtFormAdmOne`, `BesselNVG` and `ThreeDimData.Inputs` as named boundaries [Lean]. Harish-Chandra's real and nonarchimedean Plancherel formulas remain outside the textbook reading at this node [Open]. The calculation above derives the integration constant from Hilbert space theory and the assumed $L^2$ property.

**Review.** Local R3 [Lean, read] for the named proof bodies and transport steps. Same-source preliminary review upheld the conditional orthogonality, Haar and Cayley normalization, finite tensor pairing, and Bessel moment with the stated external inputs. Different-source review of this Schur part is pending. [Source and review record](../sources/SOURCES.md#chapter-9-analytic-orbits-and-compact-representation-theory)

The coefficient datum uses a finite-dimensional compact type. To test its subspaces with matrix units, we first need to transfer its group irreducibility to the derived action. [Derived irreducibility](#949-derived-irreducibility-of-a-compact-k-type)

---

### 9.4.9 Derived irreducibility of a compact K-type

**Motivation.** The coefficient construction starts from a group-irreducible compact type, but the Casimir eigenspace and the subspaces of the smooth coefficient datum are tested with infinitesimal operators. How can those tests use group irreducibility? The compact logarithm and the operator exponential supply the passage from the derived action back to the compact group.

**Example 1 (the defining representation of $U(2)$).** Differentiating $\exp(tX)v$ gives $Xv$ at zero. After complex extension the four operators $D_{ab}=d\tau(E_{ab})$ act as follows:
$$
\begin{array}{c|cc}
 &e_1&e_2\\\hline
 D_{11}&e_1&0\\
 D_{22}&0&e_2\\
 D_{12}&0&e_1\\
 D_{21}&e_2&0
\end{array}
$$
If a stable subspace contains $xe_1+ye_2\ne0$, a diagonal unit isolates a nonzero coordinate. Then $D_{21}e_1=e_2$ and $D_{12}e_2=e_1$ force both basis vectors into the subspace. Thus the stable subspaces are $0$ and $\mathbb C^2$. The torus $\operatorname{diag}(z_1,z_2)$ acts by $z_1$ on $e_1$ and by $z_2$ on $e_2$. The weights $(1,0),(0,1)$ also appear as the joint diagonal eigenvalues. The upper unit kills $e_1$, making it the highest vector, and the lower unit changes its weight by $(-1,1)$. By differentiation, every group-invariant complex subspace passes the matrix-unit test, so this calculation proves group irreducibility as well. [Expository]

**Example 2 (the cubic symmetric power).** In the symmetric algebra on $e_1,e_2$, put $v_j=e_1^{3-j}e_2^j$ for $0\le j\le3$. Differentiation acts on each factor and adds the results. In order from $v_0$ to $v_3$ the images are
$$
\begin{array}{c|cccc}
D_{11}&3v_0&2v_1&v_2&0\\
D_{22}&0&v_1&2v_2&3v_3\\
D_{12}&0&v_0&2v_1&3v_2\\
D_{21}&3v_1&2v_2&v_3&0
\end{array}
$$
For example $D_{12}$ replaces one of the $j$ copies of $e_2$ by $e_1$, giving $jv_{j-1}$, and $D_{21}$ gives $(3-j)v_{j+1}$ by the reverse replacement. The diagonal torus acts on $v_j$ by $z_1^{3-j}z_2^j$, so the weights are $(3,0),(2,1),(1,2),(0,3)$. To isolate the $v_j$ coordinate of a nonzero vector in a stable subspace, apply the polynomial
$$
P_j(T)=\prod_{0\le r\le3,\ r\ne j}\frac{T-(3-r)}{(3-j)-(3-r)},\qquad T=D_{11}.
$$
Choose a coordinate with nonzero coefficient and divide by that coefficient. Now $D_{12}^jv_j=j!v_0$ and $D_{21}^rv_0=3!v_r/(3-r)!$ for $0\le r\le3$. Thus any nonzero stable subspace is full. The kernel of $D_{12}$ is the highest line $\mathbb C v_0$, and the difference of the highest weight and the $j$th weight is $j(1,-1)$. The symmetric tensor realization inherits unitarity from the tensor power and gives $v_0$ norm one. The group is irreducible here too by the forward implication. [Expository]

**Definitions.** Write $J=J_m(\epsilon)$ for the archive's diagonal signature matrix with signs $s_a$, and call $(a,b)$ compact if $s_a=s_b$. Its compact group $K$ consists of unitary matrices commuting with $J$. The predicate `inK` imposes $X^\dagger J+JX=0$ and $XJ=JX$. These amount to $X^\dagger=-X$ and $XJ=JX$ since $J^2=I$. Differentiating the group equations gives these conditions, and for every such $X$, $\exp(tX)$ satisfies the group equations for real $t$. These matrices constitute the real compact Lie algebra $\mathfrak k$.

The complexification is the space of matrices commuting with $J$. Indeed $(s_b-s_a)Z_{ab}=0$ for each commuting matrix $Z$, and the same-sign units form a complex basis. Every such $Z$ is $X-iY$ with $X=(Z-Z^\dagger)/2$ and $Y=i(Z+Z^\dagger)/2$, both in $\mathfrak k$. The intersection of $\mathfrak k$ and $i\mathfrak k$ is zero by the adjoint condition. The archive gives $d\tau$ as a complex-linear map on all matrices, with compatibility with differentiation imposed along real compact directions. This proof uses its restriction to the compact blocks. A weight is the list of simultaneous eigenvalues of the diagonal units. The highest-vector field adds annihilation by all upper units of compact pairs.

**Lemma (invariance under the identity component).** Let $H$ be a real Lie group acting on a finite-dimensional complex space by $\pi$, with operator derivatives $D(X)$ at zero on real one-parameter subgroups. For a complex subspace $W$, stability under the complexified derived action is equivalent to stability under $H^0$. For full group stability one must also test representatives of $H/H^0$, a vacuous additional test when $H$ is connected.

*Proof.* If $W$ is $H^0$-stable, for $v\in W$ the difference quotients of $\pi(\exp(tX))v$ belong to $W$. Finite-dimensional closedness keeps their limits in $W$. Complex scalar closure gives stability under the complex extension. Conversely, put $F(t)=\pi(\exp(tX))$ and $A=D(X)$. The identity $F(t+h)=F(t)F(h)$ gives $F'(t)=F(t)A$. Since $A$ commutes with $\exp(-tA)$, the derivative of $F(t)\exp(-tA)$ is zero, and its value at zero is $I$. Hence $F(t)=\exp(tA)$. If $A$ preserves $W$, the powers and exponential partial sums preserve it, and closedness gives invariance under the limit. The exponentials lie in $H^0$ and include a neighborhood of the identity by the local exponential chart. The subgroup they generate is open in $H^0$, as are its cosets. Connectedness forces it to equal $H^0$. Multiplication by representatives gives the full group criterion. [Expository] See Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Corollary 0.20, p. 15, for generation in closed linear groups. [Author PDF](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf)

**Theorem (the archived compact bridge).** Let $T$ be an archive `KType` of label $\Lambda$. Its space $V$ is a complete finite-dimensional complex inner-product space carrying the continuous unitary group action $\tau$, irreducible on complex subspaces. Its complex-linear operator map $d\tau$ gives the derivative of $\tau$ at zero along each real compact exponential. For any complex subspace $W\subset V$, stability under $\tau(K)$, stability under $d\tau(\mathfrak k)$, and stability under every $D_{ab}$ of a compact pair are equivalent. Each such $W$ is $0$ or $V$.

*Proof.* For the forward direction, `dτ_stable_of_stable` builds the curve of $\exp(tX)$ with inverse $\exp(-tX)$ for skew-Hermitian $X$ commuting with $J$. The matrices are conjugate transposes and both commute with $J$. Apply the derivative field and evaluate on $v\in W$. The difference quotients and their limit lie in $W$. For $Z=E_{ab}$ of a compact pair, use the two real directions $(Z-Z^\dagger)/2$ and $i(Z+Z^\dagger)$, with coefficients $1,-i/2$. This also works on the diagonal. Conversely, if the units preserve $W$, write $d\tau(X)v=\sum_{s_a=s_b}X_{ab}D_{ab}v$ for $X\in\mathfrak k$. Each term lies in $W$. This is the entrywise step at the start of `dτ_irred`.

The reverse implication to group invariance uses a **single real compact logarithm for each group element**. Diagonalize the unitary $k$ on its orthogonal eigenspaces. Since $kJ=Jk$, $J$ preserves each eigenspace. On the eigenspace for $z$ put $Y=i\arg(z)$ times the identity there. Then $Y^\dagger=-Y$, $YJ=JY$, and $\exp Y=k$. The archive uses functional calculus of the principal complex logarithm on the finite spectrum. The real part is zero there, and composition with the exponential returns the spectral coordinate. The function on this finite spectrum is continuous even when the spectrum contains the branch-cut point.

The supplier proves the additional estimate $\|Y\|_F^2\le3\|k-I\|_F^2$. For $\theta=\arg(z)$, the sine chord bound gives $|z-1|=2\sin(|\theta|/2)\ge 2|\theta|/\pi$, so $\theta^2\le3|z-1|^2$. Sum over eigenvalues with multiplicity. In the source the functional calculus of $3|z-1|^2-|\log z|^2$ is factored as an adjoint times itself before taking the trace. `exists_log` discards the estimate.

For the curve $\gamma(t)$ of $\exp(tY)$, multiplication follows from commutation of the matrices $sY,tY$ and injectivity of the matrix realization. Its image $F(t)=\tau(\gamma(t))$ has the derivative $A=d\tau(Y)$ at zero by the field `hasDeriv`. The product differentiation in the lemma is exactly the argument of `op_curve`. At $t=1$ it gives `op_eq_exp`, the formula $\tau(k)=\exp(d\tau(Y))$. Since $A$ preserves $W$, `exp_mem_of_stable` applies induction on powers and closedness to the evaluated operator exponential series. Thus each $\tau(k)$ preserves $W$. The last step applies the given field `T.irred`. The proof uses the pointwise logarithm and operator exponential identity in place of any connectedness premise. The same logarithms exhibit paths from the identity to every element in this model. [Lean, read]

**The compact Casimir consumer.** In `Compact.lean` the definite signature makes every pair compact. Thus `cmpt_glRep` supplies the full matrix-unit bracket relations, and `casimir_hwVec` gives $Cw=cw$, where $\rho$ is the half-sum of positive roots, $C=\sum_{a,b}D_{ab}D_{ba}$ and $c=\|\Lambda+\rho\|^2-\|\rho\|^2$. To see the scalar, the diagonal terms give $\sum_a\Lambda_a^2$. For $a<b$ the sum of the two ordered off-diagonal terms gives $(\Lambda_a-\Lambda_b)w$ by annihilation by $D_{ab}$ and the bracket with $D_{ba}$. Summing gives the stated scalar since $2\rho$ is the sum of positive roots. The eigenspace $W=\ker(C-cI)$ is stable. In the commutator $[D_{ij},C]$, the first factors give $\sum_bD_{ib}D_{bj}-\sum_aD_{aj}D_{ia}$ by the matrix-unit relations, and the second factors give its negative. Thus $C D_{ij}x=D_{ij}Cx=cD_{ij}x$ on $W$. The call at line 160 gives $W=0$ or $W=V$. The first branch is impossible since $w\in W$ and $\|w\|=1$, so the scalar acts throughout $V$. This argument uses the highest-vector equations for the eigenvalue and the derived irreducibility theorem to extend it. [Lean, read]

**The smooth coefficient consumer.** In `DatumIrr.lean` let $j(v)$ denote `jSm hP v₀ v`, the smooth-domain lift of the $L^2$ coefficient of $g\mapsto\langle v_0,\Psi(g)v\rangle$. The smooth domain and $L^2$ differential bridge enter through `smD`, `smE`, and the right-translation differentiation interface in `DatumA.lean:246–290`. Right equivariance differentiates along each real compact curve by evaluating the operator derivative against the fixed coefficient functional. Decomposing a compact unit into two real directions then gives $\mathrm{smE}_{ab}j(v)=j(D_{ab}v)$ for each compact pair, so the image is finite dimensional and stable. A stable subspace $S$ of the image pulls back to a stable subspace of $V$ by the same identity. Line 55 applies the theorem to that preimage. If the preimage is zero, lifting any element of $S$ shows that the element is zero. If it is full, all image vectors belong to $S$. Both conclusions use surjectivity onto the image.

For the highest weight, the archive needs $j(w)\ne0$. When $v_0\ne0$, the coefficient map is injective. Its continuous coefficients vanish pointwise if their $L^2$ classes are zero, by positivity of Haar on nonempty opens. Right equivariance makes the resulting kernel $K$-stable. At the identity the coefficient for $v=v_0$ is $\|v_0\|^2$ by $\Psi(1)=I$, so group irreducibility forces the kernel to be zero. The intertwining identity transfers the weight and raising equations to $j(w)$. These steps give `datumV_isKIrrHW` at label `lowK ε lam`. The group-level recognition of this datum uses the separate `BridgeKType` interface. [Lean, read]

**Highest-weight boundary.** The unit norm gives `w_ne_zero`. The compact word span contains $w$ by the empty word and is stable by prepending an operator, so `kSpan_eq_top` uses the theorem to make this span all of $V$. With the bracket and highest-vector equations, word ordering in [§9.4.10](#9410-the-highest-weight-line-of-a-compact-k-type) reduces the spanning family to lowering words. Their weights are $\Lambda$ minus sums of compact positive roots. Distinct joint weights are orthogonal because the diagonal operators are Hermitian, as follows by differentiating unitarity along $iE_{aa}$. A nonzero vector with a weight absent from those words would be orthogonal to the full span. This is the argument of `weight_le`. A weight and a normalized highest vector by themselves allow a direct sum of two standard representations with highest vector $(e_1,0)$ and a proper stable first summand. The group irreducibility field supplies cyclicity in the archive. [Lean, read] for the archive mechanism. [Expository] for the direct sum.

**Where the hypotheses matter.** Closedness enters twice, for the difference quotient and for the exponential series. Finite dimension supplies it for all subspaces. On a Banach space the same proof works for a closed subspace with bounded generators and the operator orbit identity. For an algebraic subspace of $L^2([0,1])$, consider multiplication by $e^{itx}$ as the action of $\mathbb R$. The bounded generator multiplies by $ix$ and preserves polynomials. The orbit of $1$ leaves the polynomials for every $t\ne0$, since almost-everywhere agreement with a polynomial implies pointwise agreement by continuity, which is impossible by differentiating beyond its degree. The real Lie algebra criterion also works over real spaces. Complex scalar closure is needed to pass to all complex matrix units and to apply complex irreducibility. For example the real plane $\{(z,\bar z):z\in\mathbb C\}$ is stable under $\operatorname{diag}(e^{it},e^{-it})$ and its real generator $\operatorname{diag}(i,-i)$, but the complex multiple $\operatorname{diag}(1,-1)$ sends $(1,1)$ outside the plane. [Expository]

For the component obstruction take $O(2)$ acting on $\mathbb C^2$ by its real matrices. The rotation generator sends $e_1$ to $e_2$ and $e_2$ to $-e_1$. Its lines $\mathbb C(e_1-i e_2)$ and $\mathbb C(e_1+i e_2)$ have eigenvalues $i$ and $-i$, and rotation characters $e^{it}$ and $e^{-it}$. Both are stable under the complexified Lie algebra. The reflection $\operatorname{diag}(1,-1)$ exchanges them. Every group-invariant line would be a generator eigenspace by differentiation, and reflection excludes both. Thus the compact group action is complex irreducible and its derived action is reducible. The reflection fails the pointwise logarithm test because exponentiating a real skew-symmetric matrix gives a rotation. [Expository]

**Archive map.** Paths are relative to A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Here `DS/` means `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/` and `REAL/` means `src/Formalism/RealPlaceAnalysis/`.

| Scope | Location | Role |
|---|---|---|
| Local [Lean, read] | `DS/CasimirCoefficients/PsiExistsStatement.lean:49–71` and `DS/HighestWeights/SingleMulJmComm.lean:13–157` | Fields, block support, exponential stability and both directions |
| Local [Lean, read] | `DS/HighestWeights/OneParam.lean:13–142` and `DS/HighestWeights/OpEqExp.lean:14–29` | Real curves, operator ODE and evaluation at one |
| Local [Lean, read] | `REAL/RealPlaceTaylor/CompactExponentialSurjective.lean:10–123` and `REAL/QuotientSettingHolds.lean:16` | Finite-spectrum logarithm and bound |
| Local [Lean, read] | Under `DS/DiscreteSeriesExistence/`, `Compact.lean:148–170`, `DatumIrr.lean:13–77`, `DatumInj.lean:20–100`, `DatumA.lean:246–290` and `EqZeroOfDatumEmbeddingEqZero.lean:141–146` | Casimir eigenspace, coefficient intertwining and injectivity |
| Local [Lean, read] | `DS/HighestWeights/Weight.lean:15–39,78–104` | Nonvanishing, cyclic span and lowering weights |

The analytic closure is in [§9.4.8](#948-analytic-orbits-and-conditional-schur-formal-degree). The weighted estimates, cutoff energy, layer Casimir bounds and lowest-type comparison enter as named inputs. Imported functional calculus, operator exponential and compact word machinery supply the named interfaces. `HCMultDSG`, `LowKMultOneG`, classification and final-theorem reachability retain their earlier status.

**Review.** Local R3 [Lean, read] for the proof bodies identified in the section. Same-source preliminary review upheld the compact bridge, both consumers under their stated hypotheses, and the examples. Different-source review is pending. [Source and review record](../sources/SOURCES.md#chapter-9-analytic-orbits-and-compact-representation-theory)

---

### 9.4.10 The highest-weight line of a compact K-type

To identify a vector in a compact type, it can be enough to measure its diagonal eigenvalues. If they equal the highest weight, the vector is a scalar multiple of the chosen highest vector. The same vector, acted on by lowering operators, generates the entire irreducible type. The two assertions come from different steps. Irreducibility makes the generated subspace full. The matrix-unit brackets and the direction of the weight shifts give that subspace a one-dimensional top. [Expository]

**Example 1 (the standard representation of $U(2)$).** Write $x,y$ for the two standard basis vectors. The torus element $\operatorname{diag}(z_1,z_2)$ acts by $z_1$ on $x$ and $z_2$ on $y$. The complexified derivatives $D_{ab}=d\tau(E_{ab})$ act as follows.

| Operator | On $x$ | On $y$ |
|---|---|---|
| $D_{11}$ | $x$ | $0$ |
| $D_{22}$ | $0$ | $y$ |
| $D_{12}$ | $0$ | $x$ |
| $D_{21}$ | $y$ | $0$ |

Thus the weights are $(1,0),(0,1)$, each with multiplicity one. The positive root is $\alpha=(1,-1)$. The lowering orbit is $x,D_{21}x=y,D_{21}^2x=0$, and the differences from $(1,0)$ are $0,\alpha$. A stable subspace containing a nonzero vector contains one of its nonzero coordinates by applying $D_{11}$ or $I-D_{11}$. The off-diagonal units then supply the other basis vector. The kernel of $D_{12}$ is $\mathbb C x$. [Expository]

**Example 2 (the cubic symmetric power).** Work in the degree-three part of the symmetric algebra of $\mathbb C^2$, with $v_j=x^{3-j}y^j$ for $0\le j\le3$. The group acts by applying its standard action to every factor. Its derivative replaces one factor at a time, so the four operators are $x\partial_x,y\partial_y,x\partial_y,y\partial_x$, in the order below.

| Vector | Torus character | Weight | $D_{11}$ | $D_{22}$ | $D_{12}$ | $D_{21}$ |
|---|---|---|---|---|---|---|
| $v_0$ | $z_1^3$ | $(3,0)$ | $3v_0$ | $0$ | $0$ | $3v_1$ |
| $v_1$ | $z_1^2z_2$ | $(2,1)$ | $2v_1$ | $v_1$ | $v_0$ | $2v_2$ |
| $v_2$ | $z_1z_2^2$ | $(1,2)$ | $v_2$ | $2v_2$ | $2v_1$ | $v_3$ |
| $v_3$ | $z_2^3$ | $(0,3)$ | $0$ | $3v_3$ | $3v_2$ | $0$ |

In the inner product inherited by symmetrizing tensors of an orthonormal basis, these vectors are orthogonal and their squared norms are $1,1/3,1/3,1$. Indeed the symmetrization of $x^{3-j}y^j$ is the average of the $\binom{3}{j}$ distinct orthonormal tensors of that content. The displayed coefficients then satisfy $D_{12}^{\dagger}=D_{21}$. For instance $\langle D_{12}v_1,v_0\rangle=1=\langle v_1,3v_1\rangle$.

The lowering powers on $v_0$ give $v_0,3v_1,6v_2,6v_3,0$, with respective nonzero-vector weight differences $0,\alpha,2\alpha,3\alpha$. Applying $D_{12}$ to $\sum_j a_jv_j$ gives $a_1v_0+2a_2v_1+3a_3v_2$, so its kernel is $\mathbb C v_0$. To check irreducibility directly, isolate an occupied coordinate in a stable subspace using the polynomial
$$
P_j(D_{11})=\prod_{k\ne j}\frac{D_{11}-(3-k)I}{(3-j)-(3-k)},
\qquad 0\le k,j\le 3.
$$
Then $D_{12}^jv_j=j!v_0$, and the lowering powers give all four basis vectors. In both examples, group stability implies derived stability by the forward direction of [§9.4.9](#949-derived-irreducibility-of-a-compact-k-type). [Expository]

**Definitions.** Use indices $1,\ldots,n$ and write $\epsilon_a$ for the signature label of index $a$. A compact pair has $\epsilon_a=\epsilon_b$. For a compact pair with $a<b$, let $\alpha_{ab}=e_a-e_b$ in weight coordinates. The raising operator is $D_{ab}$ and its corresponding lowering operator is $D_{ba}$. A real joint weight $\mu$ means that $D_{aa}v=\mu_a v$ for every $a$. Write $V_\mu$ for the simultaneous eigenspace. A highest vector here is a nonzero weight vector killed by every compact raising operator. The Lean predicate `KHighest` specifies the equations and allows zero. [Lean, read] `REAL/StatementA.lean:26–32,46`.

Work with the matrix-unit relations and adjoint law on compact pairs,
$$
[D_{ab},D_{cd}]=\delta_{bc}D_{ad}-\delta_{da}D_{cb},
\qquad D_{ab}^{\dagger}=D_{ba}.
$$
A nonzero term on the right of the bracket is again compact. These are `KRel` and `KUnit` in `REAL/StatementKT.lean:10–16`. Let $M(x)$ be the smallest complex subspace containing $x$ and stable under all compact units, and let $L(x)$ be the span of lowering words applied to $x$, including the empty word. In Lean these are `kSpan` and `lowSpan`. For a list $p::w$, `ew` acts by the tail first and then by the unit indexed by $p$. [Lean, read] `REAL/StatementKT.lean:18–34`.

**Lemma (lowering words span).** If $x$ satisfies the highest equations for weight $\lambda$, then $M(x)=L(x)$. Every word of lowering operators gives either zero or a weight vector of weight $\lambda-\sum\alpha_{ab}$, with a summand for each letter. Moreover $M(x)\cap V_\lambda=\mathbb C x$.

*Proof.* The diagonal bracket gives
$$
D_{cc}D_{ab}v=(\mu_c+\delta_{ca}-\delta_{cb})D_{ab}v
\quad(v\in V_\mu).
$$
Iterate this identity along a word. In particular, each diagonal unit acts by a scalar on a lowering word applied to $x$, and a lowering unit preserves the span by prepending a letter. For a raising unit $R$, use induction on word length, allowing every compact unit in the induction hypothesis. Length zero is the defining highest equation for raisers, the weight equation for diagonals, and the one-letter case for lowerers. Given a word with first lowering operator $B$ and tail value $u$, write
$$
RBu=BRu+[R,B]u.
$$
The first term lies in $L(x)$ by induction on $u$ followed by prepending $B$. The bracket is a linear combination of compact units, each applied to the shorter word. Thus $L(x)$ is stable. It contains $x$, and every lowering word lies in $M(x)$ by stability, proving equality.

Set $h(\mu)=\sum_a a\mu_a$. Each $D_{ba}$ with $a<b$ adds $b-a>0$ to $h$. The empty word gives $x$, and every nonempty nonzero lowering word has strictly greater $h$ than $x$. These values are eigenvalues for $H=\sum_a aD_{aa}$. If $v\in M(x)$ has weight $\lambda$, write it as a finite sum of word values. Apply the polynomial in $H$ taking value $1$ at $h(\lambda)$ and $0$ at the finitely many other eigenvalues in that expression. It fixes $v$ and leaves only the multiple of $x$. The archive uses eigenspace independence at exponent one to separate the $h(\lambda)$ eigenspace from the sum of the others. [Eigenspace independence](#9411-independence-of-generalized-eigenspaces) [Lean, read] `REAL/RealPlaceTaylor/CompactCasimirHighestWeight.lean:36–102,104–228`.

**Lemma (orthogonality).** Distinct real joint weights are orthogonal. If $x,y$ satisfy highest equations of distinct weights, then $M(x)$ and $M(y)$ are orthogonal.

*Proof.* Use the convention that the inner product is linear in the second entry. If weights $\lambda,\nu$ differ at $a$, self-adjointness of $D_{aa}$ gives $(\lambda_a-\nu_a)\langle x,y\rangle=0$. This deals with the empty word in $L(y)$. For a nonempty word with first letter $B=D_{ba}$, move it to the first slot by adjointness:
$$
\langle x,Bu\rangle=\langle D_{ab}x,u\rangle=0.
$$
By linearity, $x$ is orthogonal to $L(y)=M(y)$. To extend to each lowering word on $x$, move its first letter to the second slot as a raising operator. That operator preserves $M(y)$ by definition. Induction on the word length now gives orthogonality to all of $L(x)=M(x)$. [Lean, read] `REAL/RealPlaceTaylor/CompactCasimirHighestWeight.lean:10–20,230–262`.

**Theorem (conditional highest-line uniqueness and cyclicity).** Assume the compact bracket and adjoint laws above. If $x$ satisfies the highest equations of weight $\lambda$ and $y\in M(x)$ satisfies the highest equations of weight $\nu$, then $y=0$ or $\nu=\lambda$ and $y=cx$ for some $c\in\mathbb C$. In particular, let $V$ be a nonzero finite-dimensional unitary compact type with the compact group-to-derived bridge of [§9.4.9](#949-derived-irreducibility-of-a-compact-k-type) and irreducible group action. Then a highest vector exists, every nonzero highest vector generates $V$ by lowering words, and there is a unique highest weight $\lambda$ with $V_\lambda=\mathbb C x$. Each weight $\mu$ of $V$ satisfies
$$
\lambda-\mu=\sum_{a<b,\ \epsilon_a=\epsilon_b} c_{ab}\alpha_{ab},
\qquad c_{ab}\in\mathbb Z_{\ge0}.
$$

*Proof.* In the cyclic assertion, equal weights use $M(x)\cap V_\lambda=\mathbb C x$. For different weights, $y$ belongs to $M(y)$ and by hypothesis to $M(x)$. Orthogonality gives $\langle y,y\rangle=0$, hence $y=0$.

For the finite-dimensional corollary, the diagonal operators commute by the brackets and are self-adjoint by the adjoint law. They have a common orthonormal eigenbasis: diagonalize one and continue on its eigenspaces, which are preserved by the others. Choose a joint weight $\lambda$ minimizing $h$ over the finite weight set. A raiser $D_{ab}$ would send a vector of weight $\lambda$ to weight $\lambda+\alpha_{ab}$ with smaller $h$, so it must kill that vector. For any nonzero highest vector $x$, $M(x)$ is stable and nonzero. The bridge gives derived irreducibility, so $M(x)=V$, and the first lemma gives $L(x)=V$. Now the cyclic assertion applies to every other highest vector. The first lemma also gives the whole eigenspace $V_\lambda$. Finally, if a nonzero vector $v$ of weight $\mu$ had no lowering-word generator of its weight, it would be orthogonal to every generator of $V$. Thus some nonzero word has this weight. Count occurrences of each $D_{ba}$ in it to get $c_{ab}$. [Lean, read] for the cyclic proof and the corresponding conclusions for the archive's supplied highest vector. [Expository] for the finite-dimensional existence argument here.

**The call in the archive.** The proposition `Formalism.REAL.KHiUniq` is stated in `REAL/StatementKT.lean:88–92`. Its proof `kHiUniq_of` in `REAL/RealPlaceTaylor/IsCompactInvariantCompactSpan.lean:58–67` uses `KLow` in the equal-weight branch and `KOrth` in the unequal-weight branch. Its direct `KWtOrth` argument is unused. Weight orthogonality enters through the actual supplier `kOrth_of kLow kWtOrth`. `REAL/QuotientSettingHolds.lean:26–30` installs these proofs and exports `Formalism.REAL.kHiUniq`. The cyclic statement itself needs no finite-dimensionality or irreducibility premise. Its crucial membership premise is $y\in M(x)$.

`DS/HighestWeights/Weight.lean:15–39` supplies that membership. `KType.kHighest_w` packages the given highest equations, and `KType.w_ne_zero` derives nonvanishing from the unit norm. For `KType.kSpan_eq_top`, `KType.dτ_irred` sees a stable subspace, and the bottom branch is impossible because the defining intersection contains $w$. `KType.hw_unique` can therefore pass any candidate $v$ to `kHiUniq`, then discard its zero branch. Separately, `KType.weight_le` at lines 78–104 rewrites the full span as a lowering span, uses `kWtOrth` and span induction to find a word with the target weight shift, and calls `wtw_eq_sum` (lines 41–76) to count reversed pairs by natural numbers.

The distinction matters in `DS/LaplaceOperators/LaplaceFoundations/EqSmulHighestWeightOfIsWeight.lean:17–86`. Its input is a torus weight vector at label $\Lambda$. After differentiating the torus character as in [§9.4.12](#9412-from-torus-characters-to-diagonal-eigenvalues), a nonzero raised image would have weight $\Lambda+\alpha_{ab}$. Applying `weight_le` to that image yields $-\alpha_{ab}$ as a nonnegative sum of compact positive roots. Applying $h$ gives $b-a>0$ on the left and a nonpositive real number on the right. Hence every raising operator kills the original vector. The call to `hw_unique` at line 85 now gives the desired scalar multiple. The case $v=0$ was handled at the start. [Lean, read]

**What fails for a reducible type.** Take the orthogonal direct sum of two standard $U(2)$ representations. The two weights $(1,0)$ and $(0,1)$ now each have multiplicity two. With $X=(x,0)$ and $Y=(0,x)$, the kernel of $D_{12}$ and the top weight space both equal $\mathbb C X\oplus\mathbb C Y$. The lowering chain of $X$ is $X,(y,0),0$. Its generated module is the first summand, and the same-weight highest vector $Y$ lies outside it. The cyclic theorem still applies inside each summand. This shows precisely what breaks upon dropping irreducibility from the corollary. [Expository]

The [enveloping algebra companion](09-universal-enveloping-and-complexification.md#the-tensor-algebra-and-its-lie-relations) proves the universal word relation and the representation-to-module correspondence. Its construction precedes the ordered-basis result used in the classical comparison below. [Expository]

The [PBW companion](09-ordered-monomials-and-pbw.md) proves the classical ordered-basis theorem and follows the original compact lowering-span induction. [Expository] [Lean, read]

**Classical comparison.** Knapp proves the lowering span and one-dimensional top using the ordered products of the Poincaré–Birkhoff–Witt theorem, then counts the weight shifts. The archive instead proves stability of the lowering span directly by the matrix-unit bracket. The classical proof is in *Lie Groups Beyond an Introduction*, 2nd ed., Proposition 5.11, pp. 284–285. [Author PDF](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf)

Here `REAL/` and `DS/` denote `src/Formalism/RealPlaceAnalysis/` and `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/` in A2, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Its `lake-manifest.json:6–13` pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. The reading level is local R3 for the named proof bodies. The compact logarithm and group bridge enter by [§9.4.9](#949-derived-irreducibility-of-a-compact-k-type). Casimir and weighted-energy inputs retain their own hypotheses. The general classification and reachability from the final theorem stay at their prior reading levels.

**Review.** Local R3 [Lean, read] for the proof bodies identified in the section. Different-source review upheld the lowering, orthogonality and uniqueness arguments, including the exponent-one consumer and the two examples. [Source and review record](../sources/SOURCES.md#chapter-9-analytic-orbits-and-compact-representation-theory)

---

### 9.4.11 Independence of generalized eigenspaces

The height argument in [§9.4.10](#9410-the-highest-weight-line-of-a-compact-k-type) separates one eigenspace from a sum of other eigenspaces. On a Jordan chain a polynomial that vanishes at the eigenvalue can still act nontrivially. To isolate an entire chain, the polynomial must account for the chain's length. [Expository]

**Example 1 (two Jordan chains).** Over $\mathbb Q$, take basis $e_0,e_1,f_0,f_1$ and set $Te_0=0$, $Te_1=e_0$, $Tf_0=2f_0$, $Tf_1=2f_1+f_0$. Write $U=\langle e_0,e_1\rangle$ and $W=\langle f_0,f_1\rangle$. On either block write $N$ for the shift from the second vector to the first, so $N^2=0$. Then $T^2$ is zero on $U$ and equals $4I+4N$ on $W$. Its inverse there is $(I-N)/4$. Likewise $(T-2I)^2$ equals $4I-4N$ on $U$, with inverse $(I+N)/4$, and is zero on $W$. Thus the two squared kernels are exactly $U,W$. In a relation $u+w=0$ with $u\in U$, $w\in W$, applying $T^2$ gives $4(I+N)w=0$. Multiplication by $(I-N)/4$ yields $w=0$, and then $u=0$. Applying $T$ once would leave the $e_1$ component contributing a multiple of $e_0$. The ordinary eigenspaces are only $\mathbb Q e_0$ and $\mathbb Q f_0$. [Expository]

**Definitions.** Let $K$ be any field, $V$ any $K$-vector space, and $T$ an endomorphism of $V$. Write $S_\lambda=T-\lambda I$. Set $E_m(\lambda)=\ker S_\lambda^m$ for $m\in\mathbb N$, with $E_0(\lambda)=0$, and put $E_\infty(\lambda)=\bigcup_{m\in\mathbb N}E_m(\lambda)$. The kernels increase because $S_\lambda^n=S_\lambda^{n-m}S_\lambda^m$ when $n\ge m$. The larger of two witness exponents works for both vectors, so the union is a subspace. A family of subspaces is independent if every relation of finite support whose terms lie in their respective subspaces has all terms zero. Equivalently, each member meets the algebraic sum of the others trivially. Both implications follow by moving one term across the equality, using a finite expression for an element of the sum. [Expository]

**Lemma (polynomial separation).** For distinct $\lambda_1,\ldots,\lambda_r\in K$ and positive integers $m_1,\ldots,m_r$, let $p_i(t)=(t-\lambda_i)^{m_i}$, $Q=\prod_i p_i$, and $q_i=Q/p_i$. There are polynomials $P_i$ with $P_i\equiv1\pmod{p_i}$ and $P_i\equiv0\pmod{p_j}$ for $j\ne i$.

*Proof.* The only monic irreducible divisor of $p_i$ is $t-\lambda_i$, and $q_i(\lambda_i)\ne0$. The Euclidean algorithm gives $a_iq_i+b_ip_i=1$. Take $P_i=a_iq_i$. Evaluation at $T$ preserves multiplication because $T^jT^k=T^{j+k}$ and scalar operators commute with $T$. Consequently $P_i(T)$ acts as the identity on $\ker p_i(T)$ and kills $\ker p_j(T)$ for $j\ne i$. [Expository]

**Theorem (finite kernels and generalized eigenspaces).** For every finite list of distinct scalars in $K$ and every choice of finite natural exponents, the corresponding kernel sum is direct. The family $(E_\infty(\lambda))_{\lambda\in K}$ is independent. Each scalar may also carry its own bound $k_\lambda\in\mathbb N\cup\{\infty\}$.

*Proof.* In a finite relation, exponent-zero terms vanish. For any remaining term apply $P_i(T)$ from the lemma to extract that term from the zero sum. For the union statement, take an arbitrary finite subset $F\subset K$ and arbitrary vectors $v_\lambda\in E_\infty(\lambda)$ for $\lambda\in F$. Each membership supplies one finite annihilating exponent $m_\lambda$. Apply the finite result to these witnesses. If a common bound is desired for a nonempty relation, take their finite maximum. The exponents may depend on the chosen vectors. The result for individual bounds follows by inclusion in $E_\infty(\lambda)$. [Expository]

For positive exponents, the congruences give $Q\mid\sum_i P_i-1$ and $Q\mid p_iP_i$. Thus on $\ker Q(T)$ the vectors $P_i(T)v$ lie in the stated summands and add up to $v$. Conversely $Q(T)$ kills each summand. Therefore $\ker Q(T)=\bigoplus_i E_{m_i}(\lambda_i)$, with the displayed polynomials giving coordinate projections on this kernel. [Expository]

**Example 2 (three Chinese remainder projections).** Over $\mathbb Q$ let $T=N\oplus(1)\oplus(2)$ on $\mathbb Q^4$, with $Ne_1=e_0$, $Ne_0=0$ in the first block. Use $p_0=t^2$, $p_1=t-1$, $p_2=t-2$. The complementary product for $p_0$ is $t^2-3t+2$. Solving $2a=1$ and $2b-3a=0$ gives its inverse $a+bt=1/2+3t/4$ modulo $t^2$. The other complementary products are $t^2(t-2)$ and $t^2(t-1)$, with values $-1$ at $1$ and $4$ at $2$, respectively. Multiplying by the respective inverses gives
$$
P_0=1-\tfrac74t^2+\tfrac34t^3,\qquad
P_1=2t^2-t^3,\qquad
P_2=\tfrac14t^3-\tfrac14t^2.
$$
Their sum is $1$. At $N$, their values are $I,0,0$ because $N^2=0$. At $1$ their values are $0,1,0$, and at $2$ their values are $0,0,1$. Thus on $(a,b,c,d)$ their images are $(a,b,0,0)$, $(0,0,c,0)$, and $(0,0,0,d)$. Ordinary interpolation gives $(t-1)(t-2)/2$ for the first projector at the three scalar points. On the chain this operator equals $I-3N/2$. The inverse modulo $t^2$ corrects precisely the action on $e_1$. [Expository]

**The production proof in Mathlib.** The pinned **independent_genEigenspace** is stated for a torsion-free module over a commutative domain, with a common extended-natural bound $k$. Its membership test gives a finite annihilating exponent $\ell\le k$. The supremum in the definition is directed, so membership occurs in one of its kernels. A commuting map preserves that kernel by commuting past the annihilating power and preserving zero. [Lean, read] [Eigenspace/Basic.lean:68–121,367–391](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Eigenspace/Basic.lean#L68-L121)

The two-space supplier first reduces both bounds to finite kernel stages by directed suprema. On the intersection $L$, the two shifted operators restrict to commuting nilpotents. If their respective vanishing powers are $a,b$ and $L\ne0$, then $a,b\ge1$. In the binomial expansion of $(S_\beta-S_\alpha)^{a+b-1}$ every monomial has a vanishing power. But $S_\beta-S_\alpha=(\alpha-\beta)I$, whose positive powers are injective by torsion-freeness and the domain hypothesis. Lean uses injectivity of the scalar algebra map on the nonzero intersection and the fact that a nilpotent scalar in a domain is zero. [Lean, read] [Eigenspace/Basic.lean:631–661](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Eigenspace/Basic.lean#L631-L661)

The main proof fixes $\alpha$ outside a finite set $F$ and inducts on $F$ to show disjointness from the sum over $F$. The empty sum is zero. In the insertion step, write an intersection vector as $x=y+z$, with $y$ in the inserted $\beta$-space and $z$ in the previous sum. Choose a finite $\ell\le k$ with $S_\beta^\ell y=0$. This power preserves the $\alpha$-space and each previous summand. Hence $S_\beta^\ell x=S_\beta^\ell z$ lies in the intersection in the induction hypothesis, and is zero. The same witness $\ell$ puts $x$ in the $\beta$-space. Two-space disjointness gives $x=0$. For each member of a finite family take $F$ to be the other indices. This proves independence. The maximal-space wrapper takes $k=\infty$ and the ordinary-eigenspace wrapper takes $k=1$. [Lean, read] [Eigenspace/Basic.lean:674–722](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Eigenspace/Basic.lean#L674-L722)

**Return to the height operator.** At the call site $T=H=\sum_a aD_{aa}$ over $\mathbb C$, with zero-based indices in the archive. Write $\phi_0=h(\mu)$ as a complex scalar. The preceding lowering-word result writes $y=cx+z$, with $z$ in the sum of ordinary eigenspaces at heights other than $\phi_0$. If $y$ has weight $\mu$, then $Hy=\phi_0 y$ and $H(cx)=\phi_0 cx$, so $Hz=\phi_0 z$. The exponent-one wrapper supplies disjointness at $\phi_0$ from the sum over all other heights. Every element of this algebraic sum uses finitely many heights. Thus $z=0$. Different nonempty words may contribute to the same other height. [Lean, read] A2, src/Formalism/RealPlaceAnalysis/RealPlaceTaylor/CompactCasimirHighestWeight.lean:70–89,104–113,190–228.

| Dependency or consumer | What it supplies or uses |
|---|---|
| mem_genEigenspace, mapsTo_genEigenspace_of_comm | A finite witness per vector and preservation of the bounded space. |
| isNilpotent_restrict_genEigenspace_nat, Commute.isNilpotent_sub, disjoint_genEigenspace | The two-space calculation. |
| independent_maxGenEigenspace, eigenspaces_iSupIndep | Specializations at infinity and at one. |
| lowering_span_weight_scalar, compact_lowering_holds | Exponent-one disjointness proves the scalar conclusion, the second component of KLow. |

**Remarks on the hypotheses.** For a repeated scalar the kernels are nested. For $T=0$ on $\mathbb Q$ and two labels both equal to zero, the vectors $1,-1$ give a nontrivial relation for any two positive exponents. A single scalar can label a generalized eigenspace containing several chains. Over $\mathbb R$, the quarter-turn $T(x,y)=(-y,x)$ satisfies $T^2=-I$. For every real $\lambda$, $(T-\lambda I)(-T-\lambda I)=(1+\lambda^2)I$, so all real generalized eigenspaces vanish. Their sum is independent and equals zero. Over $\mathbb C$ the vectors $(1,-i)$ and $(1,i)$ give eigenlines at $i,-i$. The theorem concerns the sum of the spaces at scalars in the given field. Spanning the whole space requires a further argument.

A single bound for an entire generalized eigenspace can fail in infinite dimension. Take a vector space with basis $e_0,e_1,\ldots$ and let $Te_0=0$, $Te_j=e_{j-1}$ for $j\ge1$. Each vector is a finite linear combination and is killed by some power, yet $T^m e_m=e_0$ for every $m$. Thus $E_\infty(0)=V$ and each finite kernel is proper. Even over an algebraically closed field, spanning can fail in infinite dimension: on $K[t]$ let $T$ act by multiplication by $t$. Every $(T-\lambda I)^m$ is injective because it multiplies by a nonzero polynomial. [Expository]

Axler's fourth edition, Theorems 8.11–8.12 (pp. 302–303), proves uniqueness of the scalar for a generalized eigenvector and independence by eliminating one term from a shortest relation. His finite-dimensional complex decomposition in Theorem 8.22 (p. 309) also proves spanning. The polynomial separation and worked examples above are the book's exposition. The archive hash is A2, SHA-256 **9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc**. The Mathlib revision is **0df444a360eaa60ab8c11dca51a86af692955474**. The reading applies to the named proof bodies. Discrete-series classification, HCMultDSG and LowKMultOneG remain [Open] in this reading. [Axler's author PDF](https://linear.axler.net/LADR4e.pdf)

**Review.** Local R3 [Lean, read] for the proof bodies identified in the section. Different-source review upheld the arbitrary-field separation, finite-witness quantifiers, Mathlib production and height consumer. [Source and review record](../sources/SOURCES.md#chapter-9-analytic-orbits-and-compact-representation-theory)

---

### 9.4.12 From torus characters to diagonal eigenvalues

**Motivation.** On the compact group a weight gives a phase. In the highest-weight argument it supplies the eigenvalues of diagonal matrix units. The bridge uses real curves of unitary matrices and a complex-linear differential. [Expository]

**Example 1 (the standard representation).** In $\mathbb C^2$ let $u_1,u_2$ be the coordinate basis. Matrix multiplication by $\operatorname{diag}(z_1,z_2)$ multiplies $u_1$ by $z_1$ and $u_2$ by $z_2$. With $z_j=e^{i\theta_j}$ the weights are $(1,0),(0,1)$. Put $\gamma_1(t)=\operatorname{diag}(e^{it},1)$ and $\gamma_2(t)=\operatorname{diag}(1,e^{it})$. The difference quotient on $u_1$ along $\gamma_1$ is $(e^{it}-1)u_1/t\to i u_1$ and the quotient on $u_2$ is zero. Along $\gamma_2$ the quotients are zero and $(e^{it}-1)u_2/t\to i u_2$, respectively. Thus $d\tau(iE_{11})=i\operatorname{diag}(1,0)$ and $d\tau(iE_{22})=i\operatorname{diag}(0,1)$. The differential extends by $d\tau(X)=X$ and gives the two real diagonal matrices on $E_{11},E_{22}$. At $t=\pi/2$ the phases are $(i,1)$ and $(1,i)$. Each real curve returns to the identity at $2\pi$. [Expository]

**Example 2 (the symmetric square).** In $(\mathbb C^2)^{\otimes 2}$ use $b_0=u_1\otimes u_1$, $b_1=(u_1\otimes u_2+u_2\otimes u_1)/2$, and $b_2=u_2\otimes u_2$. Applying the same matrix to both tensor factors preserves the symmetric subspace. The two factors on $b_0$ both contribute $z_1$, the factors in each summand of $b_1$ contribute $z_1z_2$, and the factors on $b_2$ both contribute $z_2$. Thus the weights are $(2,0),(1,1),(0,2)$. Along $\gamma_1$ the three multipliers are $e^{2it},e^{it},1$, and along $\gamma_2$ they are $1,e^{it},e^{2it}$. Subtract the identity and divide by $t$. Using $(e^{imt}-1)/t\to im$, the limits on the ordered basis are $(2i b_0,i b_1,0)$ and $(0,i b_1,2i b_2)$. The tensor product rule gives the complex-linear extension $d\tau(X)=(X\otimes I+I\otimes X)|_{\operatorname{Sym}^2\mathbb C^2}$. Dividing the two real-axis derivatives by $i$ gives $d\tau(E_{11})=\operatorname{diag}(2,1,0)$ and $d\tau(E_{22})=\operatorname{diag}(0,1,2)$. At $t=\pi/2$ the phases are $(-1,i,1)$ and $(1,i,-1)$. At $2\pi$ all phases are one. [Expository]

**Definition (coordinates and derivative).** Let $A$ be the $n$ coordinate indices and $\epsilon$ a Boolean signature on $A$. Put $s_a=1$ when $\epsilon_a$ is true and $s_a=-1$ otherwise. With $J=\operatorname{diag}(s_a)$, the compact group $K$ consists of unitary matrices commuting with $J$. Its real compact Lie algebra is specified by $X^\dagger J+JX=0$ and $XJ=JX$. Every $q(\theta)=\operatorname{diag}(e^{i\theta_b})$ for $\theta\in\mathbb R^A$ is unitary and commutes with $J$. The two archive matrix definitions of $K$ agree. On $K$, `torepSig` acts by evaluating $\tau$ on the element of $\mathrm{KG}(\epsilon)$ with that matrix. Writing $\tau$ on matrices through these representatives, the archive's `IsWtOn` condition is therefore $\tau(q(\theta))v=\exp(i\sum_b\mu_b\theta_b)v$ for every $\theta\in\mathbb R^A$, for the given real tuple $\mu$. The `KType` interface supplies a complex-linear $d\tau$ on all matrices. Its derivative field gives $\frac{d}{dt}|_{t=0}\tau(\gamma(t))=d\tau(X)$ in operator norm whenever $X$ satisfies the real compact conditions and $\gamma(t)$ represents $\exp(tX)$ for every real $t$. [Lean, read]

**Lemma (weight differentiation).** For every $n$, signature $\epsilon$, real label $\Lambda$, $T:\mathrm{KType}(\epsilon,\Lambda)$, real tuple $\mu$, and $v\in T.V$ satisfying the group weight equation, $d\tau(E_{aa})v=\mu_a v$ for every $a\in A$, with $\mu_a$ viewed in $\mathbb C$. The statement includes $v=0$ and assumes arbitrary real $\mu$. [Lean, read]

**Proof.** Fix $a$. Take $\theta_b(t)=t$ for $b=a$ and zero otherwise. The real compact generator is $X=iE_{aa}$. It commutes with $J$ and $X^\dagger=-X$, so $X^\dagger J+JX=0$ for either sign at $a$. The diagonal matrix exponential is entrywise by its power series. Thus $\exp(tX)=q(\theta(t))$, with entry $e^{it}$ at $a$ and $1$ on every other diagonal entry. These matrices lie in $K$ and multiply by adding their parameters. Their group representatives give the curve required by the derivative field. [Lean, read]

The map $B\mapsto Bv$ is continuous since $\|Bv\|\le\|B\|\|v\|$. Regard it as real-linear to compose with the real orbit derivative. This gives $\frac{d}{dt}|_{t=0}\tau(\gamma(t))v=d\tau(X)v$. On the other hand, the group weight equation on this curve reduces the sum to $\mu_a t$. Its vector difference quotient is $(e^{it\mu_a}-1)v/t\to i\mu_a v$. Uniqueness of the real derivative gives $d\tau(X)v=i\mu_a v$. Complex linearity gives $d\tau(X)v=i\,d\tau(E_{aa})v$. Cancel $i\ne0$. In Lean, lines 333–363 build the curve and identify its matrix exponential, lines 364–375 compose with evaluation and specialize the weight equation, and lines 376–387 compare derivatives and cancel the scalar. [Lean, read]

**Remark (periodicity and normalization).** The map $q$ is onto the diagonal torus with kernel $(2\pi\mathbb Z)^A$. If $v\ne0$, evaluating the group equation at $\theta=2\pi e_a$ gives $e^{2\pi i\mu_a}=1$, so $\mu_a\in\mathbb Z$. Conversely, the exponential of the real tuple descends precisely if it is trivial on the kernel. For integer $\mu$ it descends to the continuous homomorphism $(z_a)_a\mapsto\prod_a z_a^{\mu_a}$. This is the diagonal case of Knapp's Proposition 4.58: the differential takes the kernel of the torus exponential into $2\pi i\mathbb Z$. Here the real compact functional takes $iE_{aa}$ to $i\mu_a$ and its complex-linear extension takes $E_{aa}$ to $\mu_a$. Parameterizing by turns via $t=2\pi s$ changes the generator to $2\pi iE_{aa}$ and the derivative eigenvalue to $2\pi i\mu_a$. [Expository] [Knapp, 2nd ed., pp. 264–265](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf).

On the cover $\mathbb R$ of a circle, $t\mapsto e^{it/2}$ is a continuous unitary character with derivative $i/2$ at zero. Its values at $0$ and $2\pi$ are $1$ and $-1$ although the angles describe the same circle point. Dropping descent permits this half-integer weight. Dropping $v\ne0$ likewise loses the integrality conclusion, since the zero vector satisfies the equation for every tuple. The turn derivative of $z\mapsto z$ is $2\pi i$ while its radian derivative is $i$, so the parameter scale matters even for weight one. The separate archive theorem `kType_int` starts with a derived highest weight and uses the operator exponential to obtain periodicity. The period argument here starts with a group weight. [Expository]

**Remark (highest-weight consumers).** For a nonzero group weight vector, the lemma gives all the simultaneous eigenvector hypotheses for `KType.weight_le`. Hence $\Lambda-\mu$ is a sum of $e_a-e_b$ with nonnegative integer coefficients supported on $a<b$ and $\epsilon_a=\epsilon_b$. This supplies the dominance field in `KType.exists_rep` and in the compact case of `isDS_compact`. The restricted-torus consumer `wt_cdom` first applies `wt_full` to obtain the full weight, then makes the same application. For $\mu=\Lambda$, the Laplace consumer takes the diagonal eigenvalues and invokes the highest-line argument of [§9.4.10](#9410-the-highest-weight-line-of-a-compact-k-type). A nonzero compact raised image would have the forbidden weight $\Lambda+e_a-e_b$, so the raising operators vanish and `hw_unique` puts $v$ in $\mathbb C T.w$. [Lean, read]

The general independence result of [§9.4.11](#9411-independence-of-generalized-eigenspaces) separates the blocks. The next section supplies a spanning criterion and projections for finite-dimensional invariant spaces. [Primary decomposition](#9413-primary-decomposition-for-a-split-characteristic-polynomial)

The following citations use archive A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Here `DS/` abbreviates `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/`.

| Source | Role |
|---|---|
| `DS/DefsRep.lean:11–26`, `src/Formalism/RealPlaceAnalysis/Complexify.lean:9–25`, `src/Formalism/SharpRestriction/CuspSpanNormBounds/RelevantZeroGramTerms.lean:47–55` | Signature, compact conditions, and exact group weight predicate. |
| `DS/HighestWeights/ContinuousTorepK.lean:14–35,46–57,139–183,329–387` | Group representatives, diagonal exponential and membership, and the production proof of `torep_dτ_of_wt`. |
| `DS/CasimirCoefficients/PsiExistsStatement.lean:49–71` | Given derivative field and complex-linear map. |
| `DS/HighestWeights/Weight.lean:34–39,78–104`, `DS/LaplaceOperators/LaplaceFoundations/EqSmulHighestWeightOfIsWeight.lean:18–86` | Inherited dominance and highest-line results with the differentiated weight as input. |
| `DS/HighestWeights/ContinuousTorepK.lean:389–405`, `DS/DiscreteSeriesExistence/Compact.lean:277–295`, `DS/LaplaceOperators/LaplaceFoundations/RootSumApply.lean:56–66` | Group-level dominance and the compact and restricted-weight applications. |

**Review.** Local R3 [Lean, read] for the proof bodies identified in the section. Same-source preliminary review upheld the real differentiation, periodicity and the stated applications. Different-source review is pending. [Source and review record](../sources/SOURCES.md#chapter-9-analytic-orbits-and-compact-representation-theory)

---

### 9.4.13 Primary decomposition for a split characteristic polynomial

The preceding independence theorem separates the terms of a finite relation, even when the ambient space contains vectors outside the sum. To recover every vector from its primary components by polynomial evaluation, look for a product of powers of linear factors that annihilates the whole operator. A split characteristic polynomial supplies such a product. [Expository]

**Example 1 (two primary blocks in a basis that mixes them).** On $\mathbb Q^3$ put
$$
A=\begin{pmatrix}0&1&0\\0&0&1\\0&0&2\end{pmatrix}.
$$
The triangular determinant gives $\chi_A=t^2(t-2)$. We have $A(x,y,z)=(y,z,2z)$, $A^2(x,y,z)=(z,2z,4z)$ and $A^3=2A^2$. Thus $\ker A^2=\{z=0\}$. Solving $A(x,y,z)=2(x,y,z)$ gives $y=2x$ and $z=2y$, so the second block is the line through $(1,2,4)$. On the first block $Ae_2=e_1$ and $Ae_1=0$, so an annihilator must be divisible by $t^2$. On the second it must vanish at $2$. Thus the minimal polynomial is $t^2(t-2)$. Modulo $t-2$ the inverse of $t^2$ is $1/4$, and modulo $t^2$ the inverse of $t-2$ is $-1/2-t/4$. Multiplying by the complementary factors gives $p_2=t^2/4$ and $p_0=1-t^2/4$. The resulting projections are
$$
p_2(A)(x,y,z)=(z/4,z/2,z),\qquad
p_0(A)(x,y,z)=(x-z/4,y-z/2,0).
$$
The first fixes the line and kills the plane, the second fixes the plane and kills the line, and their images sum to the input. Scalar interpolation at $0,2$ would use $t/2$ for the projection to the line. It sends $e_2$ to $e_1/2$, so interpolation must account for the length-two chain. [Expository]

**Definitions.** Let $K$ be a field, $V$ a $K$-vector space and $T$ an endomorphism. Write $S_\lambda=T-\lambda I$, $E_j(\lambda)=\ker S_\lambda^j$ and $E_\infty(\lambda)=\bigcup_{j\ge0}E_j(\lambda)$. The zeroth kernel is zero. In finite dimension $n$, $\chi_T(t)=\det(tI-T)$ in any basis. The minimal polynomial $m_T$ is the monic generator of the ideal of polynomials $q$ with $q(T)=0$. For $V=0$ both polynomials are $1$. [Expository]

**Lemma (stable kernel and range).** For every endomorphism $S$ of an $n$-dimensional space, $\ker S^j=\ker S^n$ for every $j\ge n$, and $V=\ker S^n\oplus\operatorname{im} S^n$.

*Proof.* Write $K_j=\ker S^j$. If $K_j=K_{j+1}$, taking inverse images under $S$ gives $K_{j+1}=K_{j+2}$ and so on. If the first $n$ inclusions are strict, $\dim K_n\ge n$, so $K_n=V$. This includes $n=0$. For $x=S^ny\in K_n$, we have $y\in K_{2n}=K_n$, so $x=0$. Rank–nullity makes the sum of the dimensions $n$. Both subspaces are invariant under any endomorphism commuting with $S$. In particular $E_\infty(\lambda)=E_n(\lambda)$ for every $\lambda$, with or without splitting. [Expository]

**Theorem (split primary decomposition and polynomial projections).** For every field $K$, every finite-dimensional $K$-space $V$ and every endomorphism $T$, assume
$$
\chi_T(t)=\prod_{i=1}^r(t-\lambda_i)^{a_i}
$$
with distinct $\lambda_i\in K$ and positive integers $a_i$. The empty product occurs for $V=0$. The $\lambda_i$ are exactly the eigenvalues, and
$$
V=\bigoplus_{i=1}^r E_\infty(\lambda_i),\qquad
m_T(t)=\prod_{i=1}^r(t-\lambda_i)^{b_i},\qquad
1\le b_i\le a_i\le n .
$$
Each summand is $T$-invariant, has dimension $a_i$, and $b_i$ is the least integer $j$ with $E_j(\lambda_i)=E_\infty(\lambda_i)$. Put $f_i=(t-\lambda_i)^{b_i}$ and $g_i=m_T/f_i$. Compute the inverse $u_i$ of $g_i$ modulo $f_i$ by the Euclidean algorithm, taking $\deg u_i<b_i$. The projection to the $i$th summand along the others is $u_i(T)g_i(T)$, and its polynomial representative of degree less than $\deg m_T$ is unique. The projections commute with every endomorphism commuting with $T$.

*Proof.* Cayley–Hamilton gives $\chi_T(T)=0$. Indeed, in a basis write $(tI-A)B(t)=\chi_T(t)I$ with $B(t)$ the adjugate of $tI-A$. Apply the additive rule $t^j C\mapsto A^j C$ to the identity. The terms from $tB(t)$ and $AB(t)$ both give $\sum_j A^{j+1}B_j$, where $B_j$ is the coefficient of $t^j$ in $B$. They cancel, leaving $\chi_T(A)=0$. For the zero space the result follows from $I=0$ there.

A monic annihilator of least degree exists by normalization and Cayley–Hamilton. Dividing any annihilator by it leaves an annihilating remainder of lower degree, hence zero. This proves the generator assertion and uniqueness. In particular $m_T$ divides $\chi_T$, so unique factorization gives the indicated factors with $0\le b_i\le a_i$. The determinant criterion gives a nonzero eigenvector $v$ for each root $\lambda_i$ of $\chi_T$, and $m_T(\lambda_i)v=m_T(T)v=0$ forces $b_i>0$. Off these roots the shifted operator is invertible.

Apply the [product-kernel lemma of §9.4.11](#9411-independence-of-generalized-eigenspaces) to the coprime factors $f_i$. Its kernel is now $\ker m_T(T)=V$, and its summands are $U_i=\ker f_i(T)$. The inherited Bézout construction gives the stated projections. They sum to $I$, each squares to itself, and distinct ones multiply to zero because they extract different coordinates. Their polynomial expressions commute with any operator commuting with $T$. The product $u_i g_i$ has degree less than $\deg m_T$. Two expressions for the same operator differ by a multiple of $m_T$, proving uniqueness of this representative. For $V=0$ the direct sum is empty and the sum of the projections is the zero identity.

For $k\ne i$ the polynomials $t-\lambda_i$ and $f_k$ are coprime. An inverse of $t-\lambda_i$ modulo $f_k$ evaluates to an inverse of $S_{\lambda_i}$ on $U_k$. Thus every vector killed by a power of $S_{\lambda_i}$ lies in $U_i$, proving $U_i=E_\infty(\lambda_i)$. If $S_{\lambda_i}^{b_i-1}$ annihilated $U_i$, then $(m_T/(t-\lambda_i))(T)$ would kill $U_i$ by that power and every other $U_k$ by its factor $f_k$. This contradicts least degree. Finally, choose a basis of $U_i$ adapted to the increasing kernels of the nilpotent $S_{\lambda_i}|_{U_i}$. That shift maps each kernel to the previous one, so its matrix is strictly upper triangular. The determinant across the direct sum gives $\chi_T(t)=\prod_i(t-\lambda_i)^{\dim U_i}$ and hence $\dim U_i=a_i$. [Expository]

**Example 2 (a repeated root and an exponent below its multiplicity).** Take $B=3I+N$ on $\mathbb Q^4$, where $Ne_3=e_2$, $Ne_2=e_1$ and $Ne_1=Ne_4=0$. For $v=(x,y,z,w)$, the images under $N$, $N^2$ and $N^3$ are $(y,z,0,0)$, $(z,0,0,0)$ and zero. The kernels have dimensions $2,3,4$. The characteristic polynomial is $(t-3)^4$. Reduce any annihilator modulo $(t-3)^3$. Its remainder $c_0+c_1(t-3)+c_2(t-3)^2$ takes $e_3$ to $c_0e_3+c_1e_2+c_2e_1$, which vanishes only if all three coefficients vanish. Thus $m_B=(t-3)^3$. The complementary factor is $1$, giving the identity projector. The ordinary eigenspace has dimension $2$, so $B$ is not diagonalizable. The vector $e_3$ witnesses the sharp exponent $3$. [Expository]

**The pinned production proof.** At the Mathlib revision pinned by A2, `Eigenspace/Triangularizable.lean` contains `Module.End.iSup_maxGenEigenspace_eq_top`. It assumes finite dimension and an algebraically closed field. Strong induction starts at the zero space. In positive dimension, it takes an eigenvalue $\mu$ and forms $L=\ker S_\mu^n$ and $R=\operatorname{im}S_\mu^n$. The eigenvector makes $\dim L>0$. The range is invariant by commutation and rank–nullity gives $\dim R<n$. Induction on the restricted operator puts $R$ in the ambient span since shifted powers commute with inclusion. That span already contains $L$. Stable kernel disjointness and rank–nullity make their sum equal to $V$. Directness comes from the previously read independence theorem. This production proof of spanning uses dimension induction. The polynomial construction above gives the projectors. [Lean, read] [Pinned Mathlib, lines 63–137](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Eigenspace/Triangularizable.lean#L63-L137)

The archive's `hfs_iSup_maxGen_of_splits` uses the same induction for a split minimal polynomial over the given field. In positive dimension $m_T$ has positive degree because $1(T)=I\ne0$. For a root $\mu$, put $q=m_T/(t-\mu)$. Minimal degree gives $q(T)\ne0$. Choose $w$ with $q(T)w\ne0$. Then $S_\mu q(T)w=0$ gives the required eigenvector. Since powers and scalar combinations restrict, $m_T$ annihilates the restriction to $R$. The restriction's minimal polynomial divides $m_T$ and splits. This transports the hypothesis for the inductive call. In the algebraically closed Mathlib version, eigenvalue existence comes via the spectrum: factor a monic annihilator into linear terms and use that a product of units in the nontrivial endomorphism algebra could never equal the zero operator. [Lean, read] A2, `src/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSLin.lean:19–76`. [Mathlib spectrum proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/FieldTheory/IsAlgClosed/Spectrum.lean#L147-L157)

**Restriction and simultaneous weights.** A $T$-invariant subspace $W$ is preserved by every polynomial in $T$. Consequently each projection maps $W$ into $W$ and the direct sum restricts to the intersections $W\cap E_\infty(\lambda_i)$. These are the generalized eigenspaces of $T|_W$. The pinned bounded-space restriction proof works with a finite sum of vectors and the maximum of their witness exponents. For a chosen support index, multiply all other support shifts to that power. Their components disappear. The product kernel is the sum of the other power kernels, so independence makes the product injective on the chosen bounded space. It preserves the intersection of that space with $W$, and finite dimension gives surjectivity on the intersection. Pulling back the isolated image there and using injectivity puts the original component in $W$. The two wrappers pass from this intersection equality to spanning on the restriction. [Lean, read] [Pinned Mathlib, lines 145–244](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Eigenspace/Triangularizable.lean#L145-L244)

For a finite commuting family with split characteristic polynomials, the polynomial projections commute. Products of one projector per operator give joint projections. They sum to $I$ by distributivity. For distinct tuples, a pair of distinct factors for one operator makes the product zero. A product of commuting idempotents lands in the intersection of their ranges and fixes every vector there. Its range is therefore the joint generalized weight space. Hermitian commuting operators in finite dimension already have ordinary eigenspaces by the spectral theorem. A single height can coincide on distinct weights. [Expository]

**Boundary of the spanning assertion.** Independence quantifies over finitely supported relations and uses exponents chosen for the particular vectors. Finite dimension gives a uniform bound and a global annihilator. Splitting allows its factors to be taken linear over $K$. For the real quarter-turn $J(x,y)=(-y,x)$, $\chi_J=t^2+1$ and $\det(J-\lambda I)=1+\lambda^2$ for every real $\lambda$. All real generalized eigenspaces are zero on a nonzero plane. On $\mathbb C[t]$, the forward shift $T(p)=tp$ has injective $(T-\lambda I)^j$ for all $\lambda,j$ by the integral-domain property. Thus algebraic closedness alone gives no spanning. Conversely, one finite split annihilating polynomial suffices in any dimension by the preceding product-kernel lemma. [Expository]

Axler works in finite dimension. Theorems 8.1, 8.3–8.4 give stabilization and a complementary range. At 8.9, $K=\mathbb C$ ensures an eigenvalue at each inductive restriction. Theorem 8.20 gives the dimension exponent and 8.22(a)–(c) gives invariance, nilpotence of the shifted restrictions and the direct sum. Here divisibility of the restricted minimal polynomial supplies the eigenvalue at each stage over the given $K$. The characteristic multiplicities and polynomial representatives use the annihilator ideal and the preceding Bézout lemma. [Expository] [Axler, fourth edition, pp. 297–301 and 308–309](https://linear.axler.net/LADR4e.pdf)

**Return to height and Casimir.** A2 is the Alpöge–Claude archive, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. `DS/` stands for `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/`.

| Interface | Space and applicable argument |
|---|---|
| `lowering_span_weight_scalar` | `KLow` quantifies over arbitrary complex modules. The exponent-one independence argument separates a single height from the algebraic sum of other heights. The lowering span comes with its own weight-vector generators. [Lean, read] A2, `src/Formalism/RealPlaceAnalysis/StatementKT.lean:69–75` and `RealPlaceTaylor/CompactCasimirHighestWeight.lean:190–228`. |
| `KType.V` | `instFD` gives a finite-dimensional complex space. The finite theorem applies there, including the joint version for commuting diagonals. Highest-line and torus arguments supply their own uniqueness and weight assertions. A2, `DS/CasimirCoefficients/PsiExistsStatement.lean:49–69`. |
| `compact_casimir_span_holds` | The ambient complex module is arbitrary. The Casimir takes its highest-vector scalar value and commutes with the compact generators, so its ordinary eigenspace contains the cyclic compact span. [Lean, read] A2, `StatementKT.lean:76–79` and `CompactCasimirHighestWeight.lean:359–386`. |
| `dc_symm_nodal` | This tensor-representation consumer applies Mathlib spanning to a finite-dimensional invariant subspace $W$ of the ambient space. Its separate positivity and symmetry argument promotes generalized eigenvectors in $W$ to ordinary eigenvectors with real scalars. It then checks the nodal annihilator on the spanning family. [Lean, read] A2, `DS/TensorRepresentations/DecompA.lean:173–212`. |
| Bochner layers and the smooth regular action | Each fixed word-length layer from a finite-dimensional seed is finite-dimensional. Apply the theorem to endomorphisms preserving that layer. The layer result supplies no global dimension bound for their union or Hilbert closure. The smooth-domain Casimir equation is a scalar identity, and its transport uses the named smooth-domain inputs and the closure argument in [§9.4.8](#948-analytic-orbits-and-conditional-schur-formal-degree). A2, `DS/BochnerInequality/LayerBasic.lean:87–117`, `DS/DiscreteSeriesExistence/SmoothDefs.lean:16–36` and `DS/DiscreteSeriesExistence/EqZeroOfDatumEmbeddingEqZero.lean:158–188`. |
| `HCMultDSG` and `LowKMultOneG` | The former asks for finite-dimensionality of the sum of ranges of intertwining maps given a finite-dimensional stable type. The latter asks that two subspaces of the prescribed lowest type coincide. A scalar primary block can contain any number of copies. These interfaces and general discrete-series classification remain [Open] here. A2, `src/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeLitG.lean:47–51,89–92`. |

For $n\ge1$ the diagonal circle makes the real unitary group positive-dimensional. A coordinate neighborhood contains infinitely many disjoint relatively compact open balls. Haar measure is positive on each and finite on its compact closure. Their characteristic functions give independent $L^2$ vectors. Smooth nonzero bumps supported in the same balls give independent vectors in the smooth right regular domain. Locally in the translating group element, all their derivatives have support in a common compact set and are bounded there, so the orbit derivatives exist in $L^2$ by dominated convergence. For $n=0$ the group is a point. A generated subspace requires its own dimension or annihilator check. The abstract height and compact Casimir interfaces allow either dimension: a finite-dimensional instance can be enlarged by an infinite-dimensional summand on which the generators act by zero, with all the original cyclic-vector equations preserved. [Expository]

**Review.** Local R3 [Lean, read] for the proof bodies identified in the section. Same-source preliminary review upheld the split theorem, projections, restriction and finite-dimensional consumer. Different-source review is pending. [Source and review record](../sources/SOURCES.md#chapter-9-analytic-orbits-and-compact-representation-theory)

**From a compact type to a tensor product.** The next argument uses the finite-dimensional compact tensor with its diagonal weights and highest cyclic spans. The primary decomposition supplies the linear algebra distinction between independent blocks and a spanning family. The Pieri proof uses highest-line uniqueness to bound the occurrence spaces and a separate dimension identity to fill them. [§9.4.21](#9421-compact-pieri-branching-and-the-tensor-step)

---

### 9.4.14 Constructing a compact K-type from an integral dominant label

**Motivation.** A lowest-type argument starts with a tuple of numbers. To form its matrix coefficients one needs a Hilbert space, an action, and a unit highest vector. The highest-line theorem identifies vectors inside an existing type. Here a product of determinants supplies the first vector and right translation supplies the space. [Expository]

**Example 1 (a negative last coordinate on $U(2)$).** Take $\Lambda=(1,-1)$. The archive shifts by $C=2$ to the polynomial label $(3,1)$. Write $(a,b)$ for the first row of $x\in U(2)$ and $\delta(x)=\det x$. The seed is $f_0(x)=\delta(x)a^2$. Its right translates span
$$
v_0=\delta a^2,\qquad v_1=\delta ab,\qquad v_2=\delta b^2.
$$
Choose the first column of the translating matrix to be $(1,0)$, $(0,1)$ or $(1,1)/\sqrt2$. Each choice extends to a unitary matrix. The first two translates give the squares up to nonzero scalars and the third gives the mixed term by subtraction. Every translate lies in the displayed span. The first row ranges over the unit sphere, so evaluations on the same three pairs force the coefficients of any vanishing linear combination to be zero.

For $k=\begin{pmatrix}p&q\\r&s\end{pmatrix}$, the final action $\det(k)^{-2}R_k$ sends the ordered basis to
$$
\frac{\delta(x)}{\det k}\big((ap+br)^2,\ (ap+br)(aq+bs),\ (aq+bs)^2\big).
$$
The diagonal multipliers are $z_1/z_2,1,z_2/z_1$ and the weights are $(1,-1),(0,0),(-1,1)$. The off-diagonal derivatives act on the monomials as $a\partial_b,b\partial_a$, since the determinant contributes zero trace on these units. Hence $D_{12}$ sends the basis to $(0,v_0,2v_1)$ and $D_{21}$ sends it to $(2v_1,v_2,0)$. Distinct characters give orthogonality. A column swap equates the squared norms of $v_0,v_2$, and adjointness gives $\|v_0\|^2=2\|v_1\|^2$. Integrating $(|a|^2+|b|^2)^2=1$ for probability Haar gives the Gram diagonal $(1/3,1/6,1/3)$. The highest unit vector is $\sqrt3v_0$. In a nonzero invariant subspace a polynomial in $D_{11}$ isolates an occupied weight coordinate. Raising and lowering then give the whole basis. In tensor coordinates the action is $\det^{-1}\otimes\operatorname{Sym}^2\mathbb C^2$. The symmetrized tensor inner product has the same Gram matrix after scaling by $1/3$. [Expository]

**Example 2 (two interleaved signature blocks).** Take ordered blocks $(1,3)$ and $(2,4)$, and global label $(1,-1,0,-2)$. The block labels are $(1,0)$ and $(-1,-2)$, so the coordinates at $2<3$ increase across signs. Let $g,h$ denote the two blocks of the translating element, and let $a=(a_1,a_2)$, $b=(b_1,b_2)$ and $\delta_+,\delta_-$ be the first rows and determinants of the two blocks of the variable $x$. The common shift is $4$, so the polynomial block labels are $(5,4)$ and $(3,2)$. The seed is $v_{11}$ in the basis
$$
v_{ij}=\delta_+^4\delta_-^2 a_i b_j,\qquad 1\le i,j\le2.
$$
Independent right translations with first columns chosen from the two coordinate vectors give the four basis functions up to nonzero scalars. Evaluating at independently chosen coordinate first rows proves independence. Every translate is bilinear in the rows times the fixed determinant factors. After twisting the action sends $v_{ij}$ to
$$
(\det h)^{-2}\sum_{\ell,m=1}^{2}g_{\ell i}h_{mj}v_{\ell m}.
$$
Thus this is the exterior tensor product of the standard first block and $\det^{-2}\otimes\mathbb C^2$ on the second block, with each group acting on its own factor. The diagonal multipliers on $v_{11},v_{12},v_{21},v_{22}$ are $z_1z_2^{-1}z_4^{-2},z_1z_2^{-2}z_4^{-1},z_3z_2^{-1}z_4^{-2},z_3z_2^{-2}z_4^{-1}$, respectively. The global weights are
$$
(1,-1,0,-2),\quad(1,-2,0,-1),\quad(0,-1,1,-2),\quad(0,-2,1,-1).
$$
The raiser $D_{13}$ sends $v_{2j}$ to $v_{1j}$ and kills $v_{1j}$. The raiser $D_{24}$ sends $v_{i2}$ to $v_{i1}$ and kills $v_{i1}$. The lowerers reverse the arrows and kill their terminal vectors. The distinct characters give orthogonality and independent column swaps equate the norms. The pointwise sum of squared magnitudes is $(|a_1|^2+|a_2|^2)(|b_1|^2+|b_2|^2)=1$, so the Gram matrix is $I_4/4$ for probability Haar. This is the product of the two row-function Gram matrices $I_2/2$. The unit highest vector is $2v_{11}$. Joint diagonal projections isolate a basis vector in any nonzero invariant subspace, and the arrows reach all four. [Expository]

**Definitions.** For the ordered indices of $\mathrm{Fin}(n)$ set $I_\sigma=\{a:\epsilon_a=\sigma\}$ for each sign. Since $J$ has different eigenvalues on the two signs, commuting with $J$ forces every cross-block entry to vanish. Thus $K=\mathrm{KG}(\epsilon)$ is the product of the unitary groups on $I_+$ and $I_-$, with the inherited order in each, even when the indices interleave. An empty block contributes a trivial group. A real tuple $\Lambda$ is integral if each coordinate is the real cast of an integer. It is dominant if $\Lambda_a\ge\Lambda_b$ whenever $a<b$ lie in one block. Adjacent comparisons within a block suffice and ties are permitted. Write $P_\epsilon Z$ for the matrix obtained by setting the cross-block entries of $Z$ to zero. The real compact directions are the skew-Hermitian matrices in this block subalgebra. [Lean, read]

**Lemma (the polynomial seed).** Let the dominant integer tuple $m$ have nonnegative coordinates. In a block $I_\sigma=(a_1<\cdots<a_d)$ put $e_{a_j}=m_{a_j}-m_{a_{j+1}}$ for $j<d$ and $e_{a_d}=m_{a_d}$. Let $\Delta_{a_j}(x)$ be the determinant on the first $j$ rows and columns of that block. Define
$$
F_m(x)=\prod_\sigma\prod_{j=1}^{|I_\sigma|}\Delta_{a_j}(x)^{e_{a_j}} .
$$
It is one at the identity. For $a<b$ in one block, $F_m(x(1+sE_{ab}))=F_m(x)$ for every complex $s$. Replacing $E_{ab}$ by $E_{aa}$ multiplies $F_m(x)$ by $(1+s)^{m_a}$.

*Proof.* Dominance and the terminal nonnegativity give $e_{a_j}\ge0$, so taking natural exponents in the archive preserves the integer values. Right multiplication adds $s$ times column $a$ to column $b$. A prefix containing $b$ contains $a$, so its determinant is unchanged by this column operation. All other prefixes omit the changed column. For $E_{aa}$, each prefix containing $a$ acquires a factor of $1+s$ in its minor. The tail sum of the exponents telescopes to $m_a$. Each identity minor is one. The identities hold for ambient complex matrices, so the complex line derivatives are available even though the lines themselves need not lie in $K$. [Lean, read]

**Theorem (integral dominant existence).** For every $n\ge0$, Boolean signature $\epsilon$ on $\mathrm{Fin}(n)$ and tuple $\Lambda:\mathrm{Fin}(n)\to\mathbb R$, assume
$$
(\forall a\ \exists m\in\mathbb Z:\ \Lambda_a=m)
\quad\text{and}\quad
(\forall a<b:\ \epsilon_a=\epsilon_b\ \Longrightarrow\ \Lambda_b\le\Lambda_a).
$$
Then $\mathrm{KType}(\epsilon,\Lambda)$ is nonempty. This is `kType_exists_of_dom`. [Lean, read]

*Proof.* First suppose the integer label $m$ has $m_a\ge0$ and set $f_0=F_m|_K$. Let $V$ span $R_k f_0$ for $k\in K$, with $R_k f(x)=f(xk)$. Substitution of $(xk)_{ij}=\sum_l x_{il}k_{lj}$ preserves the degree bound $\sum_{\sigma,j}j e_{a_j}$. Polynomials of this bounded degree have finitely many spanning monomials, and their restriction image contains $V$. Hence $V$ is finite-dimensional and each member has a polynomial extension to all matrices. Since $f_0(1)=1$, the space is nonzero.

Use the inner product $\langle f,g\rangle=\int_K\overline{f(x)}g(x)\,d\mu_K(x)$, linear in the second entry. Compactness gives integrability. A continuous nonzero function has modulus bounded below on a nonempty open set of positive Haar measure, so the inner product is definite. It supplies the normed additive group and inner-product instances, and finite dimension gives completeness. The archive uses its chosen Haar measure. To convert the example Gram matrices to that normalization multiply by the total mass $\mu_K(K)$.

Associativity gives $R_kR_l=R_{kl}$ and $R_1=1$, proving stability and the representation law. Right invariance gives $\langle R_k f,R_k g\rangle=\langle f,g\rangle$, and $R_{k^{-1}}$ is the inverse, hence the adjoint. In the archive right translation preserves left invariance and finite positive total mass, which fixes the scalar in Haar uniqueness. For continuity, all evaluations $f\mapsto f(x_i)$ together separate points. They span the dual of $V$, which is finite-dimensional, so finitely many suffice for coordinates. Orbit coordinates are continuous since $k\mapsto f(x_i k)$ is continuous. Evaluating on a basis gives operator-norm continuity. The source uses the finite-dimensional embedding into the pointwise function space and `continuous_clm_apply`.

For real compact $X$, take the unique representatives $\gamma_X(t)$ of $\exp(tX)$ in $K$. To differentiate the continuous one-parameter operator group $\phi(t)=R_{\gamma_X(t)}$, the archive takes $B(t)=\int_0^t\phi(s)\,ds$. Then $B'(t)=\phi(t)$ and $B(h)/h\to 1$, so $B(h)$ is invertible for sufficiently small $h\ne0$. The identity $\phi(t)B(h)=B(t+h)-B(t)$ gives differentiability. Write $A(X)$ for the operator derivative at zero. For $f\in V$ with polynomial extension $F$, evaluation gives $A(X)f(x)=dF_x(xX)$. In particular $A$ is real-linear on the compact directions.

For arbitrary $Z$, decompose $P_\epsilon Z=X+iY$ into compact real directions $X=(P_\epsilon Z-(P_\epsilon Z)^\dagger)/2$ and $Y=(P_\epsilon Z+(P_\epsilon Z)^\dagger)/(2i)$. Define $d\tau(Z)=A(X)+iA(Y)$. Its evaluation on $f$ at $x$ is $dF_x(xP_\epsilon Z)$ by complex linearity of the polynomial differential, so $d\tau$ is complex-linear. This formula depends only on $f$ because both real derivatives do. For real compact $X$, $d\tau(X)=A(X)$. Any curve of compact elements representing $\exp(tX)$ at every real $t$ is pointwise equal to $\gamma_X$. This proves the full `hasDeriv` field. The matrix units in the lemma survive $P_\epsilon$. Differentiating the two identities gives $d\tau(E_{aa})f_0=m_a f_0$ and $d\tau(E_{ab})f_0=0$ for compact $a<b$. The unit vector $w=f_0/\|f_0\|$ retains the equations.

For irreducibility use the cyclic highest-vector argument of [§9.4.10](#9410-the-highest-weight-line-of-a-compact-k-type). Group-stable subspaces are closed by finite dimension, so real difference quotients and complexification give stability under compact units. Conversely a subspace stable under the compact units is stable under $d\tau(X)$ for compact $X$, hence under its exponential. The compact logarithm and operator identity from [§9.4.9](#949-derived-irreducibility-of-a-compact-k-type) give group stability. The derived span of $w$ is therefore group-stable and contains the seed, so it is all of $V$. A nonzero group-stable subspace contains a nonzero highest vector by the finite-dimensional criterion of §9.4.10. The cyclic uniqueness statement and the [compact bracket and adjoint laws](#9410-the-highest-weight-line-of-a-compact-k-type) place that vector in $\mathbb Cw$. The subspace contains $w$ and all its translates, hence equals $V$. This is the `pre_kSpan_stable` and `kIrr` route of `kTypeOfGen`. The source uses the bracket and adjoint laws at the level of the action and differential before constructing the irreducible record. We have supplied $V$ and its four instances, the continuous unitary homomorphism $\tau$, `irred`, the linear map $d\tau$, `hasDeriv` and $w$ with `w_norm`, `w_wt` and `w_hw`.

Now choose integer representatives $m_a=\Lambda_a$ and set $C=\sum_a|m_a|$. The tuple $m+C$ is nonnegative and has the same within-block differences. Build the polynomial model at $m+C$ and set $c=-C$. The new action on the same space is $\tau_c(k)=(\det k)^c\tau(k)$. The full determinant is the product of the block determinants. Its integer powers define continuous characters of modulus one, including when $c<0$ since $\det k\ne0$. The character is invertible, so invariance under one action is equivalent to invariance under the other. Thus irreducibility persists. In the first-order determinant expansion at the identity the identity permutation supplies $\operatorname{tr}X$ and each other permutation has at least two off-diagonal factors. Consequently $(\det\exp(tX))^c$ has derivative $c\,\operatorname{tr}X$ at zero. The product rule gives the complex-linear map
$$
d\tau_c(Z)=d\tau(Z)+c\,\operatorname{tr}(Z)I_V .
$$
It is the real operator derivative for each curve in `hasDeriv`. The trace of $E_{aa}$ is one and that of $E_{ab}$ with $a<b$ is zero. The same unit vector has the shifted label exactly $\Lambda$ and remains highest. The empty index set has $C=0$, seed $1$ and a one-dimensional trivial model. [Lean, read]

**Boundary and use.** The archive's `kType_int` starts from `w_wt`. By the operator exponential along $iE_{aa}$ the action on $w$ at $t=2\pi$ is $e^{2\pi i\Lambda_a}w$. The power series gives this scalar because $w$ is an eigenvector. The matrix curve returns to one, so the unit norm forces $e^{2\pi i\Lambda_a}=1$. This complements the group-to-derived argument of [§9.4.12](#9412-from-torus-characters-to-diagonal-eigenvalues). The label $(1/2)$ on $U(1)$ would force $w=-w$. The dominance input `kType_dom` follows from the already established compact bracket and adjoint laws. The integer label $(0,1)$ on a single $U(2)$ block would give $\|D_{21}w\|^2=-1$. Its first minor exponent is negative and a common shift leaves it unchanged. These examples give strict nonexistence on dropping either hypothesis. Negative coordinates alone are allowed. The highest-line theorem concerns vectors in a supplied type. The existence theorem gives a type at a prescribed label. Comparing two models or obtaining a noncompact discrete series requires additional results. [Lean, read]

**The handoff.** The wrapper `kType_exists` obtains the two label hypotheses from `lowK_int_dom` under `IsHCParam lam`. In zero-based coordinates, write $A_a$ and $B_a$ for the numbers of same-sign indices strictly after and before $a$. The formula used by the adapter is
$$
\mathrm{lowK}_a=\lambda_a+(n-1)/2-a-A_a+B_a .
$$
The shifted lattice condition $\lambda_a-(n-1)/2\in\mathbb Z$ gives coordinatewise integrality. Strict decrease on that lattice gives $\lambda_a-\lambda_b\ge b-a$. For same-sign $a<b$, both $A_a-A_b$ and $B_b-B_a$ are at most $b-a$, which yields $\mathrm{lowK}_a\ge\mathrm{lowK}_b$.

The Laplace proof `closed_irreducible_lowest_type_data` calls `kType_exists_of_dom` directly to obtain $T'$ at exactly $\mathrm{lowK}(\epsilon,\lambda')$. It obtains an integral parameter $\mu'$ separately and passes $T',\mu'$ together with the parameter, gap and size hypotheses to `isPsiFor_psiM`. The nonzero unit vector of $T'$ supplies the seed for the model datum. [§9.4.15](#9415-the-unitary-identification-of-two-compact-k-types) compares complete compact model records at a common label. In the Laplace assembly, compact isomorphism and rigidity compare the given $W'$ with that datum, using the independent hypotheses on $W'$ and its Casimir. [Lean, read] for the handoff.

**Classical comparison.** In Knapp's Theorem 5.110 take the product of the two unitary blocks. Each is connected by diagonalizing a unitary matrix and varying its eigenvalue phases continuously. The diagonal torus is maximal because its centralizer is diagonal. Proposition 4.58 identifies analytical integrality with triviality on the exponential kernel, generated here by $2\pi i E_{aa}$. The simple coroots for the upper-triangular positive system are the adjacent differences within each block, giving precisely the displayed dominance condition. Knapp constructs the representation on the universal cover and checks descent on its central kernel. The archive constructs a concrete model on $K$ using the minor seed. [Expository] [Knapp, second edition, pp. 264–265 and 335–337](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf).

The source is Alpöge and Claude's archive A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Paths start at `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/`.

| Source | Use |
|---|---|
| `HighestWeights/Exists.lean:15–43` and `HighestWeights/ModelFun.lean:16–47,166–376` | Shift, prefix minors, weights and raising equations. |
| `HighestWeights/ModelSpace.lean:17–208`, `HighestWeights/ModelInner.lean:13–121` and `HighestWeights/ModelTau.lean:14–259` | Translation span, Haar inner product, continuous action, differential and normalized seed. |
| `HighestWeights/ModelCext.lean:13–166`, `HighestWeights/ModelDer.lean:27–132`, `HighestWeights/ModelGen.lean:63–177` and `HighestWeights/ModelTwist.lean:13–143` | Block complexification, real curve derivative, cyclic irreducibility and determinant twist. |
| `CasimirCoefficients/PsiExistsStatement.lean:46–69`, `HighestWeights/PieriRules/KtintExpApplyOfEig.lean:13–122` and `HighestWeights/PieriRules/InnerLowerSelf.lean:13–48` | Type fields and necessary label conditions. |
| `HighestWeights/HcParamGapGeIndex.lean:85–154` and `LaplaceOperators/LaplaceEstimates/ClosedIrreducibleLowestTypeData.lean:34–84` | Parameter label and direct downstream handoff. |

Local R3 covers the named production bodies and handoff. Pieri and PRV branching, general discrete-series classification and reachability from the final theorem retain their previous status.

**Review.** Same-source preliminary review upheld the compact construction, determinant twist, and parameter handoff. Different-source review of this section is pending. [Source and review record](../sources/SOURCES.md#chapter-9-compact-model-supply)

---

### 9.4.15 The unitary identification of two compact K-types

**Motivation.** [§9.4.14](#9414-constructing-a-compact-k-type-from-an-integral-dominant-label) gives a concrete compact model at an integral dominant label. A lowest-type subspace obtained independently can have different coordinate operators and a different Gram matrix. To transport its rank-one projection we need an isometry respecting the group action. To match the chosen highest vectors we also need to fix the phase. [Expository]

**Example 1 (one standard $U(2)$ model in two bases).** Let $e_1,e_2$ be orthonormal in the source. In a second copy use the basis $b_1=e_1$, $b_2=e_1+e_2$. Its basis and Gram matrices are
$$
S=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad H=S^\dagger S=\begin{pmatrix}1&1\\1&2\end{pmatrix}.
$$
For $g=\begin{pmatrix}p&q\\r&s\end{pmatrix}$ the target action has matrix $S^{-1}gS=\begin{pmatrix}p-r&p+q-r-s\\r&r+s\end{pmatrix}$. Differentiation gives $S^{-1}XS$ for the complexified action. For the units in order $11,22,12,21$ this gives
$$
\begin{pmatrix}1&1\\0&0\end{pmatrix},\quad
\begin{pmatrix}0&-1\\0&1\end{pmatrix},\quad
\begin{pmatrix}0&1\\0&0\end{pmatrix},\quad
\begin{pmatrix}-1&-1\\1&1\end{pmatrix}.
$$
The highest vectors $e_1,b_1$ are unit of label $(1,0)$. Lowering gives $e_2,b_2-b_1$, respectively. The four derived units span the full endomorphism algebra in either basis, so both types are irreducible. Matching the two chains forces the coordinate matrix $M=\begin{pmatrix}1&-1\\0&1\end{pmatrix}=S^{-1}$, with determinant one. Then $(S^{-1}gS)M=Mg$ and $HM=\begin{pmatrix}1&0\\1&1\end{pmatrix}$ gives $M^\dagger HM=I$. In particular $\|b_2-b_1\|^2=2+1-2=1$ and $\langle b_1,b_2-b_1\rangle=1-1=0$. [Expository]

**Example 2 (changing both phases).** Use the standard action in orthonormal bases $e_j,f_j$, and designate $\alpha e_1,\beta f_1$ with $\alpha=(3+4i)/5$, $\beta=i$. The raisers kill the designated vectors and the diagonal units give eigenvalues $1,0$. The lowered vectors are $\alpha e_2,\beta f_2$. The two chains span, so matching them forces $e_j\mapsto cf_j$ for both $j$, where
$$
c=i/\alpha=(4+3i)/5,\qquad \overline c c=(16+9)/25=1.
$$
The matrix $cI$ commutes with every group and derived matrix. Its inverse is $\overline c I$ and its Hermitian pairing is $\langle cx,cy\rangle=\overline c c\langle x,y\rangle$. For $g=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ the coefficient $\langle e_2,ge_1\rangle=1$ becomes $\langle cf_2,gcf_1\rangle=1$. The projection for $if_1$ sends $(x,y)$ to $(if_1)(-ix)=xf_1$. [Expository]

**Definitions.** Fix $n\ge0$, a Boolean signature $\epsilon$ on $\mathrm{Fin}(n)$, and $\Lambda:\mathrm{Fin}(n)\to\mathbb R$. Put $J=J_m(\epsilon)=\operatorname{diag}(s_a)$ with $s_a=\pm1$ according to the sign. Write $(V,\tau,d\tau,w)$ for the finite-dimensional complex inner-product space, unitary action of $K=\mathrm{KG}(\epsilon)$, complex-linear differential and unit highest vector in a record $T\in\mathrm{KType}(\epsilon,\Lambda)$. For equal-sign pairs put $F_{ab}=d\tau(E_{ab})$. Stability means invariance under these units. The stable span $M(x)$ is the smallest stable subspace containing $x$. The highest equations are $F_{aa}w=\Lambda_a w$ and $F_{ab}w=0$ for equal-sign $a<b$. The Hermitian form is linear in the second entry. [§9.4.10](#9410-the-highest-weight-line-of-a-compact-k-type) states the compact matrix-unit commutator law and $F_{ab}^\dagger=F_{ba}$. Lowering units have $a>b$. [Lean, read]

**Lemma (bijectivity on the cyclic span).** Let $P$ be a finite-dimensional complex inner-product space with operators $G$ satisfying those two laws and highest vector $x$. Let $p:P\to U$ be a complex-linear intertwiner on equal-sign units into a space $U$ with a family of operators. If $px\ne0$ and $M(px)=U$, then $p:M(x)\to U$ is bijective. This is uq_bij. [Lean, read]

*Proof.* Let $B$ be the smallest lowering-stable subspace containing $x$ and put $B_0=\{y\in B:G_{cd}y\in B\text{ for every equal-sign pair }c,d\}$. The highest equations put $x$ in $B_0$. If $G_{ab}$ is a lowerer and $y\in B_0$, then $G_{ab}y\in B$ and
$$
G_{cd}G_{ab}y=G_{ab}G_{cd}y+\delta_{da}G_{cb}y-\delta_{bc}G_{ad}y\in B .
$$
The first term belongs by lowering stability. Each surviving Kronecker match makes the corresponding pair equal-sign, so its term belongs by the condition on $y$. Thus $B_0$ is lowering-stable and equals $B$. Now $B=M(x)$ by minimality in both directions.

The image $p(M(x))$ is stable and contains $px$, so equals $U$. For injectivity put $N=\ker p\cap M(x)$. The intertwining makes $N$ stable and the transpose-pair adjoint law makes $N^\perp$ stable. Write $x=n_0+m_0$ along this orthogonal decomposition. Both summands belong to $B$ since $n_0\in M(x)$ and $m_0=x-n_0$. Each raising unit kills $n_0$: it kills $x$ and its two summand images lie in complementary subspaces. The relation
$$
\langle n_0,y\rangle\|x\|^2=\langle n_0,x\rangle\langle x,y\rangle
$$
defines a complex subspace in $y$ containing $x$. Every lowering image satisfies it because the adjoint raiser kills both $x$ and $n_0$. Hence it holds on $B$. With $y=m_0$ this gives $\|n_0\|^2\|m_0\|^2=0$. Since $pm_0=px\ne0$, we get $n_0=0$. Stability now gives $M(x)\subseteq N^\perp$, so $N=0$. This is injectivity. $\square$

**Theorem (the pointed isometry).** For every $n,\epsilon,\Lambda$ as above and every $T,T'\in\mathrm{KType}(\epsilon,\Lambda)$ there exists exactly one complex-linear group intertwiner $U:V\to V'$ with $Uw=w'$. It is bijective, preserves every Hermitian pairing and satisfies $U d\tau(X)=d\tau'(X)U$ for every $X$ with $XJ=JX$. The Lean declaration kType_unique gives an existential linear isometric equivalence with these three identities. The unique quantifier and phase formula are deductions below. [Lean, read] for existence. [Expository] for the deductions.

*Proof.* In either record a stable subspace is stable under $d\tau(Y)$ for every real compact $Y$ by expansion in equal-sign units. Closedness in finite dimension gives stability under the operator exponential. By the compact logarithm and one-parameter identity of [§9.4.9](#949-derived-irreducibility-of-a-compact-k-type), it is group-stable. Thus the record's irreducibility makes the stable span of its nonzero highest vector the whole space. This is KType.kSpan_eq_top via KType.dτ_irred.

On the Hilbert sum $P=V\oplus V'$ the diagonal operators $G_{ab}=F_{ab}\oplus F'_{ab}$ satisfy both laws componentwise, and $x=(w,w')$ is highest because the labels agree. Both coordinate projections intertwine and send $x$ to a nonzero cyclic vector. The lemma gives two bijections $p_1:M(x)\to V$ and $p_2:M(x)\to V'$. The linear bijection $U=p_2p_1^{-1}$ takes $w$ to $w'$ and intertwines equal-sign units, since the two projections do so on the stable subspace.

For the isometry step first consider any proper stable subspace $L$ of $V$. Cyclicity gives $w\notin L$. The quotient map $q:V\to V/L$ intertwines the induced equal-sign units. The stable span of $qw$ is the whole quotient because its inverse image is stable and contains $w$. Since $qw\ne0$, the lemma makes $q$ injective on $M(w)=V$, so $L=0$. This is the quotient test inside UniqueA. It derives irreducibility from the cyclic highest-vector assumptions.

Set $A=U^\dagger U$. Applying adjoints to $UF_{ba}=F'_{ba}U$ gives $F_{ab}U^\dagger=U^\dagger F'_{ab}$. Thus $A$ commutes with every $F_{ab}$. A complex endomorphism of the nonzero finite-dimensional $V$ has an eigenvalue $c$. Its eigenspace is stable and nonzero, so the quotient test makes it all of $V$. Hence $A=cI$. Evaluating on $w$ gives
$$
1=\langle Uw,Uw\rangle=\langle Aw,w\rangle
=\overline c\langle w,w\rangle=\overline c .
$$
Therefore $A=I$ and $\langle Uv,Uz\rangle=\langle v,z\rangle$ for all $v,z$.

For $XJ=JX$, the entry equation $(s_b-s_a)X_{ab}=0$ gives $X=\sum_{\epsilon_a=\epsilon_b}X_{ab}E_{ab}$. Complex linearity gives derived intertwining on this whole domain. For each $k\in K$ choose a real compact logarithm $Y$ representing $k$ as $\exp Y$. The one-parameter identity gives $\tau(k)=\exp(d\tau(Y))$ and the analogous formula for $T'$. Conjugation by $U$ commutes with the norm-convergent exponential series. This gives group intertwining.

Conversely any complex-linear group intertwiner $D:V\to V'$ is continuous by finite dimension. Differentiate its intertwining identity along the real compact curve for $Y$ at zero to get $D d\tau(Y)=d\tau'(Y)D$. A commuting matrix $X$ decomposes as $Y+iZ$ with $Y=(X-X^\dagger)/2$ and $Z=(X+X^\dagger)/(2i)$ both real compact. Thus $D$ intertwines the entire commuting domain. If $Dw=w'$, then $\ker(D-U)$ is stable and contains $w$, hence equals $V$. The same argument gives uniqueness among maps intertwining equal-sign units. $\square$

**Phase and boundaries.** An arbitrary complex-linear group intertwiner $D$ sends $w$ to zero or a highest vector of label $\Lambda$. By [§9.4.10](#9410-the-highest-weight-line-of-a-compact-k-type), write $Dw=cw'$ with $c$ unique. Cyclicity applied to $D-cU$ gives $D=cU$. The unitary intertwiners are precisely $cU$ with $|c|=1$. For designated vectors $\alpha w,\beta w'$ with unit phases, the pointed map is $(\beta/\alpha)U$. [Expository]

- Without cyclicity, take $V$ standard and $V'=V\oplus V$ with diagonal action, highest vector $(e_1,0)$ and the same unit label $(1,0)$. Every pointed intertwiner has image in the first copy, since this holds on the generating chain. Surjectivity fails. On the doubled model itself $I\oplus cI$ gives distinct pointed isometries for different unit scalars $c$. In the abstract lemma and theorem cyclicity can replace record irreducibility because the quotient test derives it.
- For $w=e_1$ and $w'=2e_1$ in the same irreducible model the unique matching linear map is $2I$ by lowering. It doubles norms. For nonzero highest vectors of equal label in irreducible unitary spaces, first compare the normalized vectors. The pointed linear equivalence is the normalized one multiplied by $\|w'\|/\|w\|$. It is an isometry exactly when the two norms agree.
- For a mixed two-index signature use two trivial one-dimensional actions of weight $(0,0)$ with $w=w'=1$. Take $d\tau=0$ and $d\tau'(X)=X_{12}I$. Both derivative fields hold since real compact directions are diagonal. The identity map intertwines the groups and fails at $E_{12}$. [Expository]

**Lowest-type transport.** If $P_w(v)=w\langle w,v\rangle$, then $UP_wU^{-1}=P_{w'}$ by the pointed identity and the Hermitian equation. Conjugation takes each group operator to its counterpart. In `psiM_iso`, surjectivity turns these pointwise identities into operator equalities. Conjugation preserves composition and commutes with the operator-valued integral defining `psM` on the same compact Haar measure. The scalar kernel is common, and the dimension prefactor is preserved by the linear equivalence. The two branches and the selected polar factors depend on the ambient matrix and signature. The two branches in PsiM therefore give
$$
\mathrm{PsiM}_{T'}(\mu,g)Uv=U\mathrm{PsiM}_T(\mu,g)v
$$
for every integer tuple $\mu$, ambient matrix $g$ and $v\in V$. The proof calls `kType_unique` for the group equation and the highest-vector identity and uses the isometry to preserve the pairing. At `Transport.lean:404–411`, this operator equality and the Hermitian identity transport the coefficient in `aaFun`. Matching the unit highest lines already matches their projections, since a unit phase cancels in the projection and in conjugation by $U$. [Lean, read] for transport. [Expository] for phase cancellation.

**Classical comparison.** Knapp's Theorem 5.110 gives equivalence for irreducible finite-dimensional representations of a compact connected Lie group with equal highest weight. Here $K$ is the product of the unitary signature blocks, connected by varying diagonalized eigenvalue phases. The diagonal torus is maximal since its centralizer is diagonal. The positives are the same-block roots $e_a-e_b$ for $a<b$. The complex torus differential on $w$ is the functional with coordinates $\Lambda_a$. Knapp's proof compares the central torus scalars and semisimple differentials, using Theorem 5.5. The pointed normalization follows from the proof above. The comparison is nonvacuous at every integral dominant label by [§9.4.14](#9414-constructing-a-compact-k-type-from-an-integral-dominant-label), including the trivial one-dimensional empty-rank model. [Expository] [Knapp, second edition, pp. 335–336](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf).

The source is Alpöge and Claude's A2 archive, joined SHA-256 **9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc**. The following paths start at **src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/**.

| Source | Use |
|---|---|
| HighestWeights/UniqueA.lean:17–63,72–209 | Stable span, pair operators, lowering span and projection bijectivity. |
| HighestWeights/UniqueA.lean:211–266,268–344 | Double projection, quotient test and Gram operator. |
| HighestWeights/Unique.lean:14–81 | Pointed isometry, complex block domain and passage to the group. |
| HighestWeights/Weight.lean:15–39 and HighestWeights/OneParam.lean:74–142 | Cyclicity, highest line and compact one-parameter bridge. |
| LaplaceOperators/Transport.lean:75–116 | Lowest-type operator conjugation. |

Local R3 applies to the named production and transport proofs.

**Review.** Same-source preliminary review upheld the cyclic projection argument, Gram normalization, and operator transport. Different-source review of this section is pending. [Source and review record](../sources/SOURCES.md#chapter-9-compact-model-supply)

---

### 9.4.21 Compact Pieri branching and the tensor step

**Motivation.** In a discrete-series tensor step, shifting one parameter coordinate asks for a compact intertwiner into a tensor product of the old lowest type and a finite-dimensional representation. A highest-vector calculation identifies the possible labels by testing a single tensor coordinate. A separate dimension identity decides which possibilities actually occur. Together these give the complete compact branching rule. [Lean, read]

**First example.** Let $x_1,x_2$ denote the standard basis in the symmetric algebra and put $V=\det^{-1}\operatorname{Sym}^2\mathbb C^2$, with label $(1,-1)$. Write $e_j$ for the standard tensor basis and $f_j$ for its dual. Suppress the common determinant factor. The raiser is $x_1\partial_{x_2}$ in the polynomial factor. On the standard factor it sends $e_2$ to $e_1$, and on the dual it sends $f_1$ to $-f_2$. Thus $x_1^2 e_1$ and $x_1^2 e_2-x_1x_2 e_1$ are highest, the latter by cancellation of $x_1^2 e_1$. In the dual tensor $x_1^2 f_2$ and $x_1^2 f_1+x_1x_2 f_2$ are highest, the latter by cancellation of $x_1^2 f_2$. All are nonzero by their displayed coordinates. The complete lists, with $\dim V_{(a,b)}=a-b+1$, are

| Factor | Labels in order of displayed vectors | Dimensions |
|---|---|---|
| Standard | $(2,-1),(1,0)$ | $4+2=3\cdot2$ |
| Dual | $(1,-2),(0,-1)$ | $4+2=3\cdot2$ |
| $\bigwedge^2$ | $(2,0)$, with vector $x_1^2(e_1\wedge e_2)$ | $3=3\cdot1$ |

The polynomial model is irreducible. Its monomial weights are distinct. A stable subspace containing any weight vector contains each of the three monomials by repeated application of $x_i\partial_{x_j}$. A stable subspace splits into its torus weight spaces by diagonal spectral projection. [Expository]

**Second example.** For $U(3)$ use $V=\det^{-1}\operatorname{Sym}^2\mathbb C^3$ of label $(1,-1,-1)$. Its six distinct monomial weights are connected by the same transfer operators, so the model is irreducible. Put $e_{ij}=e_i\wedge e_j$ for $i<j$. The simple raisers are $E_{12},E_{23}$, and $E_{13}=[E_{12},E_{23}]$. In the standard tensor take $x_1^2e_1$ and $x_1^2e_2-x_1x_2e_1$. The first raiser kills both by the same computation as in rank two, and the second has no nonzero action on their entries. The third candidate label $(1,-1,0)$ is forbidden. In the dual tensor take $x_1^2 f_3$ and $\sum_j x_1x_j f_j$. The contraction $\sum_j x_j f_j$ is invariant, because $E_{ab}$ acts on its polynomial factor by $x_a f_b$ and on its dual factor by $-x_a f_b$. The shift at index two gives $(1,-2,-1)$ and is forbidden.

For $\bigwedge^2$ take $x_1^2 e_{12}$ and
$$
x_1^2 e_{23}-x_1x_2 e_{13}+x_1x_3 e_{12}.
$$
The first vector is killed by both simple raisers. On the second, $E_{12}$ produces $x_1^2 e_{13}-x_1^2 e_{13}$, and $E_{23}$ produces $-x_1x_2 e_{12}+x_1x_2 e_{12}$. The omitted subset $\{1,3\}$ gives $(2,-1,0)$. The listed vectors have nonzero displayed coordinates, and vectors in each row have different torus weights. The three numerator factors in the rank-three dimension formula are $a-b+1$, $a-c+2$, $b-c+1$, with denominator $2$.

| Factor | Labels in order of displayed vectors | Dimensions |
|---|---|---|
| Standard | $(2,-1,-1),(1,0,-1)$ | $(4\cdot5\cdot1+2\cdot4\cdot2)/2=10+8=6\cdot3$ |
| Dual | $(1,-1,-2),(0,-1,-1)$ | $(3\cdot5\cdot2+2\cdot3\cdot1)/2=15+3=6\cdot3$ |
| $\bigwedge^2$ | $(2,0,-1),(1,0,0)$ | $(3\cdot5\cdot2+2\cdot3\cdot1)/2=15+3=6\cdot3$ |
| $\bigwedge^3$ | $(2,0,0)$, with vector $x_1^2(e_1\wedge e_2\wedge e_3)$ | $6=6\cdot1$ |

In both examples $\bigwedge^0$ gives the original type. The polynomial formula uses the standard unitary symmetric tensor inner product and the determinant character of modulus one. [Expository]

**Definitions.** Let $n\ge0$ and let $B_+,B_-$ partition the ordered set $\{1,\ldots,n\}$, possibly with empty blocks. Put $K=U(B_+)\times U(B_-)$ and use the original index order in each block. Write $\mathbf e_i$ for the $i$th unit weight. A label is dominant if $\mu_a\ge\mu_b$ whenever $a<b$ are in one block. For a finite-dimensional unitary representation the complexified matrix units $F_{ab}$ are used on this block domain, with $F_{ab}^\dagger=F_{ba}$ and the matrix-unit bracket. The highest space $H_\nu$ is the joint $\nu$-eigenspace of the diagonal units intersected with the kernels of the same-block $F_{ab}$ for $a<b$. An archive KType of label $\Lambda$ gives a unit highest vector $w$ spanning its highest line. The compact group supplies the same-block derived laws via `KType.kRel` and `KType.kUnit`. The highest-line input is `KType.hw_unique`: any nonzero compact highest vector in this cyclic record has label $\Lambda$ and lies in $\mathbb Cw$. These are named inputs from the separate, unpublished drafts on the compact derived action and the highest line. For a finite unitary tensor factor $Q$ with an orthonormal weight basis $(q_i)_{i\in I}$ of real weights $\gamma_i$, write a tensor as $(x_i)_{i\in I}$ with $x_i\in V$. The group acts by the tensor product and its differential is
$$
(F_{ab}x)_i=A_{ab}x_i+\sum_j M_{ab,ij}x_j.
$$
Indeed the group matrix acts by $\sum_j \rho(k)_{ij}\tau(k)x_j$, and differentiation at the identity splits the two factors. This is tensAct and the compact coordinate model of tensRep. [Lean, read]

**Lemma (highest coordinates).** For each real tuple $\nu$ the map
$$
H_\nu\longrightarrow\mathbb C^{\{i:\nu=\Lambda+\gamma_i\}},
\qquad x\longmapsto(\langle w,x_i\rangle)_i
$$
is injective. In particular a nonzero highest vector has an allowed shift and, for injective $\gamma$, its matching coordinate is a nonzero scalar multiple of $w$.

*Proof.* Give weights the order statistic $L(\gamma)=\sum_a a\gamma_a$. For $a<b$ in one block, the diagonal commutator implies $M_{ab,ij}\ne0$ only if $\gamma_i=\gamma_j+\mathbf e_a-\mathbf e_b$, so $L(\gamma_j)>L(\gamma_i)$. Choose $i$ maximizing $L(\gamma_i)$ among $x_i\ne0$. Every incoming tensor-factor term in the raising equation at $i$ vanishes by maximality. Thus $x_i$ is killed by the first-factor raisers and, by the diagonal equations, has weight $\nu-\gamma_i$. The [highest-line theorem of §9.4.10](#9410-the-highest-weight-line-of-a-compact-k-type) gives $\nu-\gamma_i=\Lambda$ and $x_i=cw$ with $c\ne0$. Its inner product with $w$ in the displayed map is $c$. This proves triviality of the kernel and gives the dimension bound also when several basis vectors have the same weight. The archive uses zero-based indices in its statistic, with the same strict difference $b-a$. [Lean, read]

**Lemma (the finite-dimensional supply).** In the tensor representation there is an orthogonal decomposition into irreducible highest cyclic spans. Every nonzero stable subspace admits a nonzero highest vector. Indeed the diagonal units commute and are self-adjoint, so simultaneous diagonalization on the subspace gives real weights. Choose a weight maximizing $-\sum_a a\nu_a$. Each raiser would strictly increase this statistic, hence kills the chosen vector. Stable subspaces have stable orthogonal complements by the transpose adjoint law. In the cyclic span of a highest vector $x$, a nonzero stable subspace has a highest vector. The [cyclic highest-line theorem](#9410-the-highest-weight-line-of-a-compact-k-type) makes it a scalar multiple of $x$. Hence this cyclic span is irreducible. Split it off and repeat by induction on dimension, with the zero space giving the empty sum. Compact group invariance and derived stability agree by differentiation on `KType.op_curve` and the compact logarithm `exists_log` used in `KType.dτ_irred`, as in [§9.4.9](#949-derived-irreducibility-of-a-compact-k-type). These arguments give the finite-dimensional supply used by compRed, with the normalized seed $x/\|x\|$ in kRepPiece. [Lean, read]

Any cyclic piece of highest label $\mu$ has integral dominant label. The relation between the group and diagonal conventions is in [§9.4.12](#9412-from-torus-characters-to-diagonal-eigenvalues). The diagonal group curve $\exp(itE_{aa})$ acts on its highest line by $\exp(it\mu_a)$, and identity at $2\pi$ forces integrality. For $a<b$ in one block the squared norm of $F_{ba}x$ is $(\mu_a-\mu_b)\|x\|^2$ by adjointness and the bracket. This proves dominance, also for any nonzero highest vector of the tensor. The same reasoning applies to $\Lambda$. The dimension input is the Weyl product
$$
D(\mu)=\prod_{B\in\{B_+,B_-\}}\prod_{a<b\text{ in }B}
\frac{(\mu_a+\rho_a)-(\mu_b+\rho_b)}{\rho_a-\rho_b},
\qquad
\rho_{b_j}=(|B|+1)/2-j
$$
for $b_1<\cdots<b_{|B|}$ in $B$. It is positive for dominant $\mu$. The archive's kType_finrank converts the factorial denominator in weylForK_closed to the product of compact root gaps. Within a block $\rho_{b_j}-\rho_{b_k}=k-j$, so the product is $\prod_{k=1}^{|B|}(k-1)!$. [Lean, read] for the adapter and finite-dimensional supply.

For the classical dimension input, apply Knapp's Theorem 5.84 to the restriction to $\bigoplus_B\mathfrak{sl}_{|B|}(\mathbb C)$. The complexified compact algebra is $\bigoplus_B\mathfrak{gl}_{|B|}(\mathbb C)$, and each block center acts by a scalar by irreducibility. Invariance under the semisimple differential therefore implies invariance under the whole differential and then the group, so the restriction is irreducible. Rank-zero summands contribute an empty product. The positive roots are the same-block differences $\mathbf e_a-\mathbf e_b$, and pairings with a root are differences of coordinates, with any common root normalization canceling in its quotient. Restricting $\mu$ to trace-zero diagonals removes a constant on each block and leaves those differences unchanged. This gives exactly $D(\mu)$. The proof below uses this classical dimension value. [§9.4.22](#9422-the-polynomial-model-behind-compact-weyl-dimensions) follows the polynomial-model supply used in A2. [Paper] [Knapp, second edition, p. 323, Theorem 5.84](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf)

**Proposition (dimension saturation).** Suppose $\gamma:I\to\mathbb R^n$ is injective, $D(\Lambda+\gamma_i)=0$ for each nondominant shift, and $\sum_iD(\Lambda+\gamma_i)=|I|D(\Lambda)$. Then for every real $\nu$, $H_\nu$ is one-dimensional exactly at the dominant shifts $\nu=\Lambda+\gamma_i$ and zero otherwise. Choosing any nonzero vector on each of those lines gives independent vectors and an orthogonal direct sum of their irreducible cyclic spans equal to $V\otimes Q$.

*Proof.* Decompose by the preceding lemma. Each piece has a nonzero highest vector, hence a dominant label and an index $i$ by the highest-coordinate test. Two orthogonal pieces with the same index would give two independent vectors in a highest space of dimension at most one. Therefore the labels inject into the dominant indices. Add their dimensions. The total is $|I|D(\Lambda)$ by the tensor dimension, and the hypothesized sum over all dominant indices has that same value. Each term is strictly positive, so every dominant index occurs. The nonzero seed for a given index can be taken from the orthogonal decomposition at that index, or uniquely scaled to $x_i=w$ using the coordinate test. Its cyclic span is the whole piece. The highest spaces for all other labels vanish by the coordinate and dominance tests. Orthogonality of the pieces proves independence and exhaustiveness. This construction through compact splitting and counting specifies a nonzero witness and allows normalization. A pure highest tensor works for the Cartan shift when the chosen factor vector is itself highest, since the two terms of each raising equation then vanish separately. [Lean, read] for the counting proof. [Expository] for coordinate normalization.

**Theorem (compact Pieri).** For every such $K$ and every KType $V_\Lambda$, the proposition applies to each of the following factors, with the indicated full weight list.

| Tensor factor $Q$ | Basis weights $\gamma$ | Source scope |
|---|---|---|
| $\mathbb C^n$ | $\mathbf e_i$ for all $i$ | pieriStd |
| $(\mathbb C^n)^\vee$ | $-\mathbf e_i$ for all $i$ | pieriDual |
| $\operatorname{Hom}(\mathbb C^{B_{-\beta}},\mathbb C^{B_\beta})$ for either sign $\beta$ | $\mathbf e_i-\mathbf e_j$ for $i\in B_\beta,\ j\in B_{-\beta}$ | pPlus |
| $\bigwedge^r\mathbb C^n$ for every integer $r\ge0$ | $\sum_{i\in S}\mathbf e_i$ for $|S|=r$ | Expository extension |

*Proof for the archive factors.* The matrices of the three actions on a basis of weight vectors are the standard matrix units, the negative transposed units, and the commutator on directed block matrix units. In the third case the group acts by $Z\mapsto k_\beta Z k_{-\beta}^{-1}$, preserving the Hilbert–Schmidt form. Its differential sends $Z$ to $X_\beta Z-ZX_{-\beta}$ and gives pAdM. In the dual case the unitary group action is entrywise conjugation and has complexified differential $X\mapsto-X^{\mathsf T}$. These are continuous unitary actions with pairwise distinct basis weights. The sign of each nonzero coordinate recovers its index in the directed block case.

Put $u_a=\Lambda_a+\rho_a$. On each block these coordinates are strictly decreasing. Shifting $u_s$ by $c$ changes the Weyl product by the factor
$$
R_s(c)=\prod_{b\ne s\text{ in its block}}\frac{u_s-u_b+c}{u_s-u_b}.
$$
This follows by dividing the factors involving $s$, reversing the signs of numerator and denominator when needed. For a block of size $m>0$, take $P(z)=\prod_{b\in B}(z-u_b)$. The leading coefficient of degree $m-1$ in $P(z+c)-P(z)$ is $mc$. At $z=u_s$ its value is $c\prod_{b\ne s}(u_s-u_b+c)$. Interpolating at the $m$ distinct $u_s$ and comparing the coefficient of $z^{m-1}$ gives $\sum_{s\in B}R_s(c)=m$ for $c=\pm1$. For the empty block the empty sum gives zero. This proves the dimension sum for standard and dual. For directed block matrix units the change factor is $R_i(1)R_j(-1)$, since there are no cross-block root factors. The sum factors and gives $|B_\beta||B_{-\beta}|D(\Lambda)$.

A nondominant shift has an inversion across consecutive entries within a block. The integral original difference is nonnegative and can decrease by at most one across that pair, so the original gap is zero and the shifted gap is $-1$. The compact $\rho$ gap is one for such a pair. The numerator vanishes. This proves the remaining hypothesis for each archive factor. [Lean, read]

*Proof for exterior powers.* Wedge monomials are an orthonormal weight basis for the exterior action and their subsets determine distinct weights. Differentiating on decomposable wedges gives the sum of $X$ acting on one slot at a time, which is a Lie action by the product rule. Any consecutive label gap in a block can decrease by at most one under a subset shift, so the same wall argument applies. For the sum, in a block of size $m$ use the Vandermonde determinant $P_B(u)=\det(u_{b_j}^{\,m-k})_{j,k=1}^m=\prod_{j<k}(u_{b_j}-u_{b_k})$. Sum all subset shifts with a formal marker $t$ per shifted row. Multilinearity makes this the determinant whose $j,k$ entry is $u_{b_j}^{m-k}+t(u_{b_j}+1)^{m-k}$. Each column is $(1+t)$ times the original column plus a linear combination of columns of lower degrees. The determinant thus equals $(1+t)^m P_B(u)$ as a polynomial in $t$. The empty determinant is one. Divide the two block determinants by their constant compact-root denominators, multiply and compare the coefficient of $t^r$. This gives $\sum_{|S|=r}D(\Lambda+\sum_{i\in S}\mathbf e_i)=\binom nrD(\Lambda)$, with the binomial coefficient taken as zero for $r>n$. This proves the rule for all exterior powers, including the determinant twists and the zero space. For a single block $\bigwedge^{n-1}\mathbb C^n\simeq\det\otimes(\mathbb C^n)^\vee$ by the wedge pairing. In one block, after a determinant twist to a partition, the subset condition adds a vertical strip, with at most one box per row. This is the dual Pieri rule for multiplying a Schur function by an elementary symmetric function. [Symmetric Functions Catalog, Pieri rule](https://www.symmetricfunctions.com/schur.htm#schurPieriRule) [Expository]

**Remarks on existence and the block boundary.** `kType_exists_of_dom` supplies a complete KType for each integral dominant label, including the scalar module in rank zero. [§9.4.14](#9414-constructing-a-compact-k-type-from-an-integral-dominant-label) gives the construction. For any such input the standard and dual tensors are nonzero exactly when $n>0$, the directed block tensor exactly when both blocks are nonempty, and the exterior tensor exactly when $r\le n$. Each nonzero case has a dominant shift by the positive dimension sum. The forbidden shift from $(0,0)$ to $(0,1)$ for $U(2)$ already has the formal dimension $0$. Its weight vector in the standard module is $e_2$ and $E_{12}e_2=e_1$. Also, the squared-norm identity would force a negative norm square for a highest vector of this label, so the required highest space is strictly zero. For signature $(+,-,+)$ and trivial $V$, the standard tensor has two highest lines, $\mathbb Ce_1$ and $\mathbb Ce_2$. The cross-block operator $E_{12}$ carries the latter to the former in the ambient standard model. Projection onto $\mathbb Ce_2$ commutes with the compact group and fails to commute with this operator on $e_2$. The block restriction in the isometry and embedding contracts is therefore essential.

The same interleaved signature illustrates both directed block tensors. Take $V$ standard in the plus block with basis $v_1,v_3$ and trivial on the minus block, giving label $(1,0,0)$. For the plus-oriented matrix units $u_i=E_{i2}$, the highest vectors are $v_1u_1$ and $v_1u_3-v_3u_1$. The raiser $E_{13}$ kills the first and cancels the two terms of the second. The labels are $(2,-1,0)$ and $(1,-1,1)$ of dimensions $3,1$. For the opposite orientation take $f_i=E_{2i}$. The same raiser sends $f_1$ to $-f_3$ and kills $f_3$. The highest vectors $v_1f_1+v_3f_3$ and $v_1f_3$ give $(0,1,0)$ and $(1,1,-1)$ of dimensions $1,3$. Each list sums to $4=2\cdot2$. [Expository]

**The discrete-series handoff.** In TensorRepresentations/ExistsKEquivariantMap, pieri_standard_embedding takes two actual KType records $T,T'$ with shifted labels $\Lambda'=\Lambda\pm\mathbf e_s$. Dominance comes from $T'$. The call projects only the existence field for that index from pieriStd or pieriDual. It turns the witness into a normalized cyclic piece and applies the pointed isometry `kType_unique` of two complete same-signature, equal-label records with chosen unit highest vectors. [§9.4.15](#9415-the-unitary-identification-of-two-compact-k-types) gives the proof. Inclusion of the piece and removal of the Hilbert coordinate wrapper give a nonzero linear map $\iota_0:T'.V\to\prod_cT.V$ with
$$
\bigl(\iota_0(T'(k)v)\bigr)_c
=\sum_d \rho(k)_{cd} T(k)\bigl(\iota_0(v)_d\bigr).
$$
Here $\rho(k)$ is the compact matrix $k$ or its entrywise conjugate. The proof uses the group identity of the isometry. Its stated output only requires nonzero and equivariant. The shift identity lowWeight_shifted relates the two lowest-type labels because the fixed signature correction in lowK cancels. The call occB_pairing_ne uses this map in a positive trace pairing and obtains a nonzero coefficient pairing by contradiction with spreading of vanishing. CoefEmbed.occ_exists then uses that pairing with its other analytic hypotheses in the coefficient embedding and eigenvalue steps. [Lean, read]

The separate cns_cpt_dec consumes all three fields, together with an injective weight list, the dominant index set, and a model of the required label at every active index. Compact splitting and the same-label isometry give orthogonal isometric equivariant embeddings with spanning images. Its explicit standard and dual calls appear in ExceptionalGroupG2/TensorProductsG2/ConsumerD. The one-shift consumer above uses a different contract. [Lean, read]

The pinned source is Alpöge and Claude's archive A2, joined SHA-256 **9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc**. The paths in this table are relative to **src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/**.

| Source | Local reading |
|---|---|
| HighestWeights/PieriRules/KTypeIntDomStatement.lean:11–56,138–183 | Tensor coordinates and precise branching statements. |
| HighestWeights/PieriRules/LowComp.lean:11–106 and TensHW.lean:14–74 | Maximal support coordinate and its injectivity bound. |
| HighestWeights/PieriRules/CountNotTwoOfFinrankLeOne.lean:34–177 and CartanKType.lean:16–26 | Dimension saturation and main entry points. |
| HighestWeights/PieriRules/BlockSum.lean:7–96, WeylRatio.lean:117–173, WeylSum.lean:15–98 and WeylVanish.lean:49–176 | Local products, interpolation and wall vanishing. |
| HighestWeights/Finrank.lean:16–51 and WeylBridge.lean:20–21 | Direct dimension input and normalization. |
| HighestWeights/ContinuousRepresentations/Decomp.lean:12–43 and EntryEqZeroOfComm.lean:150–234 | Orthogonal decomposition and cyclic-piece packaging. |
| TensorRepresentations/ExistsKEquivariantMap.lean:13–83, OccBLowKShiftF.lean:23–31,72–90, CoefEmbed.lean:49–68 and ConsumerC.lean:17–153 | One-shift and full compact consumers. |

Local R3 covers the named compact production and the indicated consumer arguments. The same-source preliminary review upheld the compact branching proof and the textbook exterior-power extension. In the noncompact handoff, positivity and weighted square integrability are separate premises of `occB_pairing_ne` and `occ_exists`. The compact exhaustion concerns the finite tensor only. The actual weighted estimates in this route are discussed in [§9.4.29](#9429-polar-bounds-for-the-weighted-psim-kernel), and [§9.4.28](#9428-how-the-tensor-sandwich-determines-a-one-step-formal-degree-ratio) uses the two one-shift maps. General discrete-series classification and declaration-level `Main` reachability are [Open] in this reading.

[Source and review ledger](../sources/SOURCES.md#chapter-9-compact-pieri-weyl-model-and-physical-fock-degree) · [Contributions](../CONTRIBUTIONS.md#chapter-9-compact-pieri-weyl-model-and-physical-fock-degree)

---

### 9.4.22 The polynomial model behind compact Weyl dimensions

**Motivation.** The dimension-saturation argument of [§9.4.21](#9421-compact-pieri-branching-and-the-tensor-step) (`pieriCount_of_st`) needs two facts about every irreducible compact cyclic piece: its dimension equals the formal compact Weyl product `weylK`, and that product is strictly positive. Classical Lie theory obtains the formula by evaluating the Weyl character quotient via l'Hôpital's rule. Inside archive A2, the proof takes an algebraic-combinatorial route instead: cleared matrix coefficients map a single-block $U(n)$ type injectively onto a normalized square dual Weyl polynomial module $W_\nu$, column-lexicographic leading monomials index a basis of $W_\nu$ by semistandard exponent arrays, row-and-column deletion turns the array count into Gelfand–Tsetlin box summation, a falling-factorial Vandermonde identity evaluates that recursion, and a commutant-slice induction multiplies dimensions across the two signature blocks.

**Worked model calculations.** Use one-based row and column indices $1\le a,t\le n$ and write $X_{at}$ for the indeterminate at row $a$, column $t$. Let $\mathcal R(g)f(X)=f(g^{\mathsf T}X)$, which is a left action since $(gh)^{\mathsf T}X=h^{\mathsf T}(g^{\mathsf T}X)$.

* *A nontrivial negative label on $U(2)$.* Take $\Lambda=(-1,-4)$. Subtracting its last coordinate $d=\Lambda_2=-4$ gives the normalized column shape $\nu=\Lambda-d\mathbf 1=(3,0)$. (If matrix coefficients are first cleared by $K=5$ powers of the determinant, the unnormalized column shape is $\mu=\Lambda+5\mathbf 1=(4,1)$, its last entry is $c=\mu_2=d+K=1$, and $W_{(4,1)}=\det(X)W_{(3,0)}$.) A polynomial in $W_{(3,0)}$ has degree $3$ in column $1$ and degree $0$ in column $2$, so the single column-addition condition $X_{a2}\mapsto X_{a2}+uX_{a1}$ acts trivially. Thus $W_{(3,0)}$ has the four-element monomial basis $X_{11}^3,X_{11}^2X_{21},X_{11}X_{21}^2,X_{21}^3$. Under $\mathcal R(g)$, $(g^{\mathsf T}X)_{11}=g_{11}X_{11}+g_{21}X_{21}$ and $(g^{\mathsf T}X)_{21}=g_{12}X_{11}+g_{22}X_{21}$, which is $\operatorname{Sym}^3\mathbb C^2$. Twisting by $\det(g)^{-4}$ gives `sqAct` and shifts the four row weights $(3,0),(2,1),(1,2),(0,3)$ to $(-1,-4),(-2,-3),(-3,-2),(-4,-1)$. Distinct torus weights split any stable subspace, and the derived operators $X_{11}\partial_{X_{21}}$ and $X_{21}\partial_{X_{11}}$ connect adjacent monomials with nonzero coefficients $1,2,3$, so the model is irreducible with highest seed $X_{11}^3$. The interlacing condition $f_{12}\le 0$ and $f_{12}+f_{22}\le f_{11}$ with column sums $(3,0)$ forces $f_{12}=f_{22}=0$ and leaves the four arrays $\begin{pmatrix}\kappa_1&0\\3-\kappa_1&0\end{pmatrix}$ for $\kappa_1\in\{0,1,2,3\}$. Deleting row $2$ and column $2$ leaves $\kappa_1\in B((3,0))=\{0,1,2,3\}$, each extending uniquely from the empty array, so $A_2(3,0)=4$. The Weyl quotient is $((-1)-(-4)+1)/1=4$. [Expository]

* *A chamber-wall label on $U(3)$.* Take $\Lambda=(2,2,-1)$ on the wall $\Lambda_1=\Lambda_2$. Removing $d=-1$ gives $\nu=(3,3,0)$ (and with clearing $K=2$, $\mu=(4,4,1)$ factors as $\det(X)W_{(3,3,0)}$). Write $M_{ab}=X_{a1}X_{b2}-X_{b1}X_{a2}$ for $1\le a<b\le 3$. Each $M_{ab}$ has column degrees $(1,1,0)$ and is fixed by all three upper column additions $X_{\cdot t}\mapsto X_{\cdot t}+uX_{\cdot s}$ ($s<t$), so all $\binom{3+3-1}{3}=10$ degree-three monomials $M_{12}^p M_{13}^q M_{23}^r$ ($p+q+r=3$) lie in $W_{(3,3,0)}$. In three dimensions every alternating $3\times 3$ matrix has even rank at most $2$, so every bivector in $\bigwedge^2\mathbb C^3$ is a pure wedge of two columns; hence $(M_{12},M_{13},M_{23})$ surjects onto $\mathbb C^3$ and its degree-three monomials are linearly independent. Conversely, any product of initial minors of shape $(3,3,0)$ consists of three size-$2$ minors (aside from size-$0$ factors equal to $1$), so those $10$ monomials span $W_{(3,3,0)}$. Under $\det(g)^{-1}\mathcal R(g)\simeq\det^{-1}\otimes\operatorname{Sym}^3(\bigwedge^2\mathbb C^3)$, the minor weights $(1,1,0),(1,0,1),(0,1,1)$ give $10$ distinct twisted weights $(p+q-1,p+r-1,q+r-1)$, off-diagonal derivations transfer one factor between any two minors, and $M_{12}^3$ is highest of weight $(2,2,-1)$. For $r=0,1,2,3$, $(p,q)$ has $4,3,2,1$ choices. Equivalently, $B((3,3,0))=\{(3,b):0\le b\le 3\}$ and $B((3,b))=\{b,\ldots,3\}$ has $4-b$ elements, summing to $4+3+2+1=10$. The Weyl factors are $\frac{2-2+1}{1}=1$, $\frac{2-(-1)+2}{2}=\frac{5}{2}$, and $\frac{2-(-1)+1}{1}=4$, with product $10$: a zero adjacent label gap stays positive because the $\rho_C$ shift adds $1$. [Expository]

* *An interior weight of multiplicity two on $U(3)$.* Take $\Lambda=(1,0,-1)$, giving $d=-1$ and $\nu=(2,1,0)$. In a $3\times 3$ array $f$ of column sums $(2,1,0)$, column $3$ vanishes and $f_{12}=0$. If $(f_{12},f_{22},f_{32})=(0,1,0)$, then $f_{12}+f_{22}=1\le f_{11}$ allows $(f_{11},f_{21},f_{31})\in\{(2,0,0),(1,1,0),(1,0,1)\}$, giving $X_{11}M_{12}$, $X_{21}M_{12}$, $X_{31}M_{12}$. If $(f_{12},f_{22},f_{32})=(0,0,1)$, then $1\le f_{11}+f_{21}$ excludes only $(0,0,2)$ and gives $X_{11}M_{13}$, $X_{21}M_{13}$, $X_{31}M_{13}$, $X_{21}M_{23}$, $X_{31}M_{23}$. Two of these eight basis polynomials share row weight $(1,1,1)$ and hence twisted weight $(0,0,0)$, namely $b_1=X_{31}M_{12}=X_{11}X_{31}X_{22}-X_{21}X_{31}X_{12}$ (from interlacing row $\kappa=(1,1)$) and $b_2=X_{21}M_{13}=X_{11}X_{21}X_{32}-X_{21}X_{31}X_{12}$ (from $\kappa=(2,0)$). The remaining candidate $X_{11}M_{23}=X_{11}X_{21}X_{32}-X_{11}X_{31}X_{22}$ satisfies $\det(X_{\cdot 1},X_{\cdot 1},X_{\cdot 2})=X_{11}M_{23}-X_{21}M_{13}+X_{31}M_{12}=0$: its column-lexicographic leading monomial $X_{11}X_{21}X_{32}$ collides with that of $b_2$, and subtracting $b_2$ leaves $-b_1$. Summing $A_2(\kappa)=\kappa_1-\kappa_2+1$ over $\kappa\in B((2,1,0))=\{(2,1),(2,0),(1,1),(1,0)\}$ gives $2+3+1+2=8=\frac{2\cdot 4\cdot 2}{1\cdot 2\cdot 1}$. [Expository]

**Definitions and single-block statement.** Fix $n\in\mathbb N$, a complex inner-product space $H$ (conjugate-linear in the first slot and $\mathbb C$-linear in the second), an operator map $\sigma:M_n(\mathbb C)\to(H\to_L H)$, a $\mathbb C$-submodule $S\le H$, and $\Lambda\in\mathbb R^n$. Write $U(n)=\mathrm{Kset}(\mathrm{allPos}\ n)$ and $T(\theta)=\operatorname{diag}(e^{i\theta_1},\ldots,e^{i\theta_n})$. In `PI.UpqRep`, `IsURepOn U(n) σ` means $\sigma(1)=1$, $\sigma(gh)=\sigma(g)\circ\sigma(h)$ for $g,h\in U(n)$, $\|\sigma(g)x\|=\|x\|$ for $g\in U(n)$ and $x\in H$, and continuity of $g\mapsto\sigma(g)x$ on $U(n)$ for each $x\in H$. A vector $v\in H$ has torus weight $\eta\in\mathbb R^n$ (`IsWtOn`) if $\sigma(T(\theta))v=e^{i\sum_a\eta_a\theta_a}v$ for all $\theta\in\mathbb R^n$. The predicate `IsKTypeOf (allPos n) σ Λ S` requires five clauses: $S$ is finite-dimensional over $\mathbb C$; $S$ is $U(n)$-stable; $S$ has no proper nonzero $U(n)$-stable $\mathbb C$-submodule; there exists $v_0\in S$ with $v_0\ne 0$ of torus weight $\Lambda$; and every nonzero $v\in S$ of torus weight $\eta$ satisfies `CDom`, namely
$$
\Lambda-\eta=\sum_{1\le a<b\le n} c_{ab}(\mathbf e_a-\mathbf e_b)\qquad(c_{ab}\in\mathbb N).
$$
Notice that $\sigma$ is only used on $U(n)$, and $S=\mathbb C$ with the empty root sum satisfies `IsKTypeOf` when $n=0$.

For $\nu\in\mathbb N^n$, the square dual Weyl submodule $W_\nu=\mathrm{dualWeyl}\ \mathbb C\ n\ n\ \nu\le\mathbb C[X_{at}]_{1\le a,t\le n}$ consists of polynomials with column multi-degree $\nu_t=\sum_{a=1}^n\deg_{X_{at}}$ that lie in the kernel of $X_{aj}\mapsto X_{aj}+uX_{al}$ minus the inclusion into $\mathbb C[X_{at},u]$ for every $1\le l<j\le n$ (`colAddGen`). Over the infinite domain $\mathbb C$, `DualWeylPoint` identifies the second clause with $f(X(1+cE_{lj}))=f(X)$ for all $l<j$ and $c\in\mathbb C$. A `DomWeight n` is a weakly decreasing tuple $\lambda\in\mathbb Z^n$ (`Antitone`), with signed shift $d=\lambda_n$ if $n>0$ and $d=0$ if $n=0$ (`detShift`), normalized natural tuple $\nu=\lambda-d\mathbf 1\in\mathbb N^n$ (`natW`), module $\mathrm{nablaSq}\ \mathbb C\ n\ \lambda=W_\nu$, and $\mathrm{GL}_n(\mathbb C)$-action $\mathrm{sqAct}(\lambda,g)f=\det(g)^d\mathcal R(g)f$.

**Theorem (single-block compact Weyl dimension, `weylForU_closed`).** For every $n\in\mathbb N$, $\Lambda\in\mathbb R^n$, complex inner-product space $H$, $\sigma:M_n(\mathbb C)\to(H\to_L H)$, and $S\le H$, if `IsURepOn U(n) σ` and `IsKTypeOf (allPos n) σ Λ S` hold, then $\Lambda\in\mathbb Z^n$ is weakly decreasing, $\dim_{\mathbb C}S=\dim_{\mathbb C}W_{\Lambda-d\mathbf 1}$ (`modelIso_closed`), and
$$
\dim_{\mathbb C}S=D_n(\Lambda)
=\frac{\prod_{1\le a<b\le n}(\Lambda_a-\Lambda_b+b-a)}{\prod_{k=0}^{n-1}k!}
=\prod_{1\le a<b\le n}\frac{\Lambda_a-\Lambda_b+b-a}{b-a},
$$
with empty products equal to $1$ for $n\le 1$. [Lean, read]

**Lemma 1 (cleared polynomial matrix coefficients and monoid extension).** Assume `IsURepOn U(n) σ`, $\dim_{\mathbb C}S<\infty$, and $U(n)$-stability of $S$. Then there exist $K\in\mathbb N$ and $P:M_n(\mathbb C)\to\operatorname{End}_{\mathbb C}(S)$ (`IsPolyMon P`) such that $P(1)=\mathrm{id}_S$, $P(gh)=P(g)P(h)$ for all $g,h\in M_n(\mathbb C)$, every matrix coefficient $g\mapsto\langle y,P(g)x\rangle$ ($x,y\in S$) is a polynomial in $(g_{at})$, and $P(u)x=\det(u)^K\sigma(u)x$ for all $u\in U(n)$ and $x\in S$.

*Proof.* The archive feeds `polynomial_coefficients` (`PI.PolyCoef`) and `unitaryGroupDense_holds` (`PI.UnitaryDense`) into `polyExt_of` (`PolyExt.lean:10–112`). First we give the direct complex proof of the two inputs. On the compact space $U(n)$, restrictions of polynomials in $(u_{at})$ and $\det(u)^{-1}$ contain the constants, separate points, and are closed under complex conjugation because $\overline{u_{at}}=(u^{-1})_{ta}$ is a cofactor divided by $\det(u)$, so the Stone–Weierstrass theorem makes this algebra $\mathcal A$ uniformly dense in $C(U(n))$. Against normalized Haar measure $du$ on $U(n)$, define $T_a x=\int_{U(n)}a(u)\sigma(u)x\,du\in S$ for $a\in\mathcal A$ and $x\in S$. For any $w\in H$ and $g\in U(n)$, left invariance of $du$ gives
$$
\langle w,\sigma(g)T_a x\rangle=\int_{U(n)}a(g^{-1}z)\langle w,\sigma(z)x\rangle\,dz.
$$
By matrix multiplication and Cramer's rule, $a(g^{-1}z)$ is a finite sum $\sum_r b_r(g)c_r(z)$ with $b_r,c_r\in\mathcal A$, so $\langle w,\sigma(g)T_a x\rangle\in\mathcal A$. The subspace $S_0=\operatorname{span}\{T_a x:a\in\mathcal A,\,x\in S\}\le S$ equals $S$: if a linear functional $\ell:S\to\mathbb C$ vanishes on $S_0$, then $\int_{U(n)}a(u)\ell(\sigma(u)x)\,du=0$ for all $a\in\mathcal A$; uniform approximation of $\overline{\ell(\sigma(u)x)}$ gives $\int_{U(n)}|\ell(\sigma(u)x)|^2\,du=0$, and continuity plus full Haar support force $\ell(\sigma(u)x)=0$ at $u=1$, hence $\ell=0$ (matching `Ugood_eq_top` in `IsPositiveDefiniteMatrixCoefficientOfMemAlgA.lean:160–188`). Clearing $\det(u)^{-1}$ yields `PolyCoef`. Next, if $Q\in\mathbb C[X_{at}]$ vanishes on $U(n)$, fix unitaries $u,v$ and restrict $Q(u\operatorname{diag}(z_1,\ldots,z_n)v)$ to $|z_a|=1$: a single-variable polynomial vanishing on $S^1$ vanishes on $\mathbb C$, so coordinatewise induction gives $Q(u\operatorname{diag}(z)v)=0$ for all $z\in\mathbb C^n$, and singular value decomposition covers all $M_n(\mathbb C)$, proving `UnitaryDense`.

Now follow `polyExt_of`. Choose an orthonormal basis $(b_i)_{i=1}^r$ of $S$ ($r=\dim_{\mathbb C}S$) and clearing witnesses $\langle b_i,\sigma(u)b_j\rangle\det(u)^{k_{ij}}=P_{ij}(u)$ on $U(n)$. Set $K=\sum_{i,j}k_{ij}$ and $Q_{ij}=P_{ij}\det(X)^{K-k_{ij}}$, and define $P(g)\in\operatorname{End}_{\mathbb C}(S)$ in the basis $(b_i)$ by the matrix $(Q_{ij}(g))$. On $u\in U(n)$, orthonormal expansion gives $P(u)x=\det(u)^K\sigma(u)x$, so $P(1)=\mathrm{id}_S$ and $P(uv)=P(u)P(v)$ for $u,v\in U(n)$. Fix $v\in U(n)$; each entry of $g\mapsto P(gv)-P(g)P(v)$ is a polynomial in $g$ vanishing on $U(n)$, hence identically zero by `UnitaryDense`. Then fix arbitrary $g\in M_n(\mathbb C)$; each entry of $h\mapsto P(gh)-P(g)P(h)$ is a polynomial in $h$ vanishing on $U(n)$, hence zero for all $h\in M_n(\mathbb C)$. Linearity in $x$ and conjugate linearity in $y$ give polynomiality of $\langle y,P(g)x\rangle$. [Expository] for the Stone–Weierstrass and SVD inputs; [Lean, read] for `polyExt_of` and the `Ugood_eq_top` tail.

**Lemma 2 (integrality, dominance, and comparison with $W_{\lambda-d\mathbf 1}$).** Under the hypotheses of the theorem, $\Lambda$ equals a weakly decreasing tuple $\lambda\in\mathbb Z^n$, and $x\mapsto\det(X)^{-c}F_x(X)$ defines a $\mathbb C$-linear isomorphism $S\xrightarrow{\sim}W_{\lambda-d\mathbf 1}$ intertwining $\sigma(u)|_S$ with $\mathrm{sqAct}(\lambda,u)$ for $u\in U(n)$, where $F_x(X)=\langle v_0,P(X^{\mathsf T})x\rangle$ and $c=\lambda_n+K$ for $n>0$ ($c=0$ for $n=0$).

*Proof.* Evaluating `IsWtOn` at $\theta=2\pi\mathbf e_a$ gives $T(\theta)=1$, so $v_0=\sigma(1)v_0=e^{2\pi i\Lambda_a}v_0$; since $v_0\ne 0$, $e^{2\pi i\Lambda_a}=1$ and $\Lambda_a=\lambda_a\in\mathbb Z$ (`lambda_integrality`, `TorusEigenvalueFormula.lean:10–42`). Using unitarity $\langle v_0,\sigma(T(\theta))x\rangle=\langle\sigma(T(-\theta))v_0,x\rangle$ and $\det(T(\theta))=e^{i\sum_a\theta_a}$, we obtain for all $\theta\in\mathbb R^n$ and $x\in S$ (`torus_eigenvalue_formula`, lines 44–65)
$$
\langle v_0,P(T(\theta))x\rangle=e^{i\sum_a(\lambda_a+K)\theta_a}\langle v_0,x\rangle.
$$
Next fix $1\le a<b\le n$ (`lower_triangular_invariance`, `LowerInv.lean:155–268`). For each $y\in S$, $c\mapsto\langle v_0,P(1+cE_{ba})y\rangle$ is a polynomial $\sum_{m\ge 0}\psi_m(y)c^m$ with $\psi_m\in S^\vee$. Since $(1+cE_{ba})T(\theta)=T(\theta)(1+ce^{i(\theta_a-\theta_b)}E_{ba})$, multiplicativity of $P$ and the torus formula above give
$$
\psi_m(P(T(\theta))y)=e^{i\sum_r(\lambda_r+K)\theta_r+im(\theta_a-\theta_b)}\psi_m(y).
$$
Let $y_m\in S$ represent $\psi_m$ by $\langle y_m,z\rangle=\psi_m(z)$. Replacing $\theta$ by $-\theta$, cancelling $\det(T(-\theta))^K\ne 0$, and moving $\sigma(T(-\theta))$ to $y_m$ shows that $y_m$ has torus weight $\Lambda+m(\mathbf e_a-\mathbf e_b)$. If $m\ge 1$ and $\psi_m\ne 0$, then $y_m\ne 0$ and `CDom` writes $-m(\mathbf e_a-\mathbf e_b)=\sum_{p<q}c_{pq}(\mathbf e_p-\mathbf e_q)$ with $c_{pq}\in\mathbb N$; pairing with $\sum_{r=1}^n r\mathbf e_r$ gives $m(b-a)>0$ on the left and $\sum_{p<q}c_{pq}(p-q)\le 0$ on the right (`lowerInv_not_cdom`), a contradiction. Hence $\psi_m=0$ for all $m\ge 1$, and evaluating at $c=0$ gives $\langle v_0,P(1+cE_{ba})x\rangle=\langle v_0,x\rangle$.

Now define $F:S\to\mathbb C[X_{at}]$ by $F_x(X)=\langle v_0,P(X^{\mathsf T})x\rangle$ (`Fl` in `ModelMap.lean:131–226`). Linearity in the second inner-product slot makes $F$ $\mathbb C$-linear, and $F_{v_0}(1)=\langle v_0,v_0\rangle=\|v_0\|^2\ne 0$. Because $(g^{\mathsf T}X)^{\mathsf T}=X^{\mathsf T}g$ and $P(X^{\mathsf T}g)=P(X^{\mathsf T})P(g)$, we get $F_{P(g)x}=\mathcal R(g)F_x$. Because $(X(1+cE_{lj}))^{\mathsf T}=(1+cE_{jl})X^{\mathsf T}$, lower invariance for $l<j$ gives $F_x(X(1+cE_{lj}))=F_x(X)$. Because $(XT(\theta))^{\mathsf T}=T(\theta)X^{\mathsf T}$, scaling column $t$ by $e^{i\theta_t}$ multiplies $F_x$ by $e^{i\sum_a(\lambda_a+K)\theta_a}$; comparing each nonzero monomial $m$ at $\theta=\tau\mathbf e_t$ gives $e^{i\tau\sum_a m_{at}}=e^{i\tau(\lambda_t+K)}$ for all $\tau\in\mathbb R$, which forces $\sum_a m_{at}=\lambda_t+K$ (apply $\tau=\pi/\delta$ if the difference $\delta$ were nonzero, `real_eq_of_exp`). Since $F_{v_0}\ne 0$ has at least one monomial in its support, $\mu_t=\lambda_t+K\ge 0$ for every $t$, and $F(S)\le W_\mu$.

We establish dominance of $\mu$ and irreducibility of $W_\nu$. Suppose $f\in W_\mu$ is fixed by $\mathcal R(g)$ for all upper unitriangular $g$ ($g^{\mathsf T}$ lower unitriangular). On the nonempty Zariski-open locus where all leading principal minors $\Delta_j(X)$ ($1\le j\le n$, $\Delta_0=1$) are nonzero, Gaussian elimination writes $X=LDU$ with $L$ lower unitriangular, $D=\operatorname{diag}(\Delta_1/\Delta_0,\ldots,\Delta_n/\Delta_{n-1})$, and $U$ upper unitriangular. Right column invariance kills $U$ and left lower-unitriangular invariance ($\mathcal R((L^{-1})^{\mathsf T})f=f$) kills $L$, leaving $f(X)=f(D)=f(1)\prod_{j=1}^n(\Delta_j(X)/\Delta_{j-1}(X))^{\mu_j}$. Thus $f\ne 0$ implies $f(1)\ne 0$. If $\mu_j<\mu_{j+1}$ for some $j<n$, specialize $X$ to the matrix $X(t)$ obtained from $I_n$ by replacing the $\{j,j+1\}$ principal block with $\begin{pmatrix}t&1\\1&0\end{pmatrix}$: then $\Delta_k(X(t))=1$ for $k<j$, $\Delta_j(X(t))=t$, and $\Delta_k(X(t))=-1$ for $k>j$, so $f(X(t))=f(1)(-1)^{\mu_{j+1}}t^{\mu_j-\mu_{j+1}}$ for all $t\ne 0$, impossible for a polynomial with $f(1)\ne 0$. Conversely, for weakly decreasing $\mu$, $\mathrm{hw}(\mu)=\prod_{j=1}^n\Delta_j^{\mu_j-\mu_{j+1}}$ ($\mu_{n+1}=0$) lies in $W_\mu$, is fixed by upper unitriangular $\mathcal R(g)$, and satisfies $\mathrm{hw}(\mu)(1)=1$. Now let $0\ne M\le W_\mu$ be stable under $\mathcal R(\mathrm{GL}_n(\mathbb C))$. Since $\sum_{a,t}\deg_{X_{at}}=\sum_t\mu_t$, $W_\mu$ is finite-dimensional (`bC_fd`, `ConstructionB.lean:58–64`); diagonal torus projections decompose $M$ into row-weight spaces, and a nonzero vector $f\in M$ maximizing $-\sum_{a=1}^n a\,\mathrm{rowDeg}_a(f)$ is killed by all raising derivations $\sum_t X_{at}\partial_{X_{bt}}$ ($a<b$), hence fixed by $\mathcal R(1+uE_{ab})=\exp(u\sum_t X_{at}\partial_{X_{bt}})$ and therefore by all upper unitriangular $g$. By the elimination uniqueness above, $\mu$ is weakly decreasing — forcing $W_\mu=0$ whenever $\mu$ has an inversion (`dualWeylNonDom`) and hence $\lambda$ weakly decreasing (`Assembly.lean:58–74`) — and $f\in\mathbb C\,\mathrm{hw}(\mu)$ (`hwLine`), so $\mathrm{hw}(\mu)\in M$. Equip $\mathbb C[X_{at}]$ with the Fock pairing $\langle p,q\rangle_{\mathrm{Fock}}=\sum_m \overline{p_m}q_m\prod_{a,t}m_{at}!$ (matching `fockF` up to conjugation convention in `ConstructionB.lean:65–196`): it is positive definite, and $\mathcal R(g)^\dagger=\mathcal R(g^\dagger)$ because on homogeneous degree $r$ it agrees with $r!$ times the standard inner product on $(\mathbb C^{n\times n})^{\otimes r}_{\mathrm{sym}}$ (equivalently, $(X_{at}\partial_{X_{bt}})^\dagger=X_{bt}\partial_{X_{at}}$ on monomials). If $M<W_\mu$, its Fock orthogonal complement $P=M^\perp\cap W_\mu$ is nonzero by dimension counting and still $\mathcal R(\mathrm{GL}_n(\mathbb C))$-stable (since $g\mapsto g^\dagger$ permutes $\mathrm{GL}_n(\mathbb C)$), so $P$ would also contain $\mathrm{hw}(\mu)$, forcing $\langle\mathrm{hw}(\mu),\mathrm{hw}(\mu)\rangle_{\mathrm{Fock}}=0$, a contradiction. Twisting by the scalar $\det(g)^d$ preserves stability, proving the irreducibility clause of `HwIrred` on $W_\nu$.

Set $c=\mu_n=\lambda_n+K\in\mathbb N$ if $n>0$ and $c=0$ if $n=0$, so $\mu=\nu+c\mathbf 1$ with $\nu=\lambda-d\mathbf 1$ and $\nu_n=0$ when $n>0$. Lemma 3 below proves unconditionally over $\mathbb C$ that $W_\mu$ is spanned by products of initial minors $\det(X_{I_p,q})_{1\le p,q\le s_k}$ ($s_k\le n$) whose sizes satisfy $|\{k:s_k>t-1\}|=\mu_t$ (`standardMonomialSpanDomain`). For $n>0$, evaluating at $t=n$ gives $|\{k:s_k=n\}|=\mu_n=c$; each size-$n$ minor is $\pm\det(X)$ (`detSplit_fullMinor`, `DetSplit.lean:10–30`), while the remaining factors have column counts $\mu_t-c=\nu_t$ and stay in $W_\nu$ (`detSplit_prodMem`, lines 31–54), proving $W_\mu=\det(X)^c W_\nu$ (`determinant_splitting_formula`, lines 55–119; immediate for $n=0$ since $\det(X)^0=1$). Multiplication `mulD` by $\det(X)^c$ is injective because $\det(I_n)=1\ne 0$ (`detPoly_ne_zero`). Following `modelIso_of_steps` (`Assembly.lean:98–177`), put $U=\{f\in W_\nu:\det(X)^c f\in F(S)\}$. Because $F_{v_0}\ne 0$ writes as $\det(X)^c f_0$ with $0\ne f_0\in U$, $U\ne 0$. For $g\in\mathrm{GL}_n(\mathbb C)$ and $\det(X)^c f=F_x$, $\mathcal R(g)(\det(X)^c)=\det(g^{\mathsf T})^c\det(X)^c=\det(g)^c\det(X)^c$ (`rowAct_detPoly`), so
$$
\det(X)^c\,\mathrm{sqAct}(\lambda,g)f=\det(g)^{d-c}\mathcal R(g)(\det(X)^c f)=F_{\det(g)^{d-c}P(g)x}\in F(S),
$$
making $U$ $\mathrm{GL}_n(\mathbb C)$-stable under `sqAct` and forcing $U=W_\nu$ by irreducibility. Meanwhile $\ker F\le S$ is $U(n)$-stable since $F_{\sigma(u)x}=\det(u)^{-K}\mathcal R(u)F_x$ and $\det(u)\ne 0$, while $v_0\notin\ker F$, so irreducibility of $S$ gives $\ker F=0$. Since $d-c=-K$ for $n>0$ and $\det(u)=1$ for $n=0$, $\det(X)^{-c}F_x$ intertwines $\sigma(u)|_S$ with $\mathrm{sqAct}(\lambda,u)$ and gives $\dim_{\mathbb C}S=\dim_{\mathbb C}F(S)=\dim_{\mathbb C}U=\dim_{\mathbb C}W_\nu$. [Expository] for the Gaussian elimination step; [Lean, read] for `TorusEigenvalueFormula`, `LowerInv`, `ModelMap`, `DetSplit`, `ConstructionB`, and `Assembly`.

**Lemma 3 (column-lexicographic leading exponents and the semistandard basis).** For every $\nu\in\mathbb N^n$, $W_\nu$ has a $\mathbb C$-basis of initial-minor products indexed by the finite set $\mathrm{ssIdx}(n,n,\nu)$ of $n\times n$ arrays $f=(f_{at})\in\mathbb N^{n\times n}$ satisfying $\sum_{a=1}^n f_{at}=\nu_t$ ($1\le t\le n$) and
$$
\sum_{b\le a} f_{b,t+1}\le\sum_{b<a} f_{b,t}\qquad(1\le t<n,\ 1\le a\le n).
$$

*Proof.* Order variables by column first and row second (`cmIdx`: $(a,t)\mapsto a+n(t-1)$), and give exponent arrays the lexicographic monomial order `colLex` (`StatementC.lean:9–26`): $m\prec m'$ when $m_{at}<m'_{at}$ at the first pair $(t,a)$ (smallest $t$, then smallest $a$) where they differ, and write $\deg_{\mathrm{colLex}}(h)$ for the `colLex`-largest exponent in $\operatorname{supp}(h)$.

First we prove `leadInterlaced` (`LeadInterlaced.lean:30–63`, `TwoColumn.lean:47–214`, `PeelDecomp.lean:9–48`, `PeelHomog.lean:97–109`, `PeelLead.lean:32–88`, `EvalDeg.lean:10–40`, `PeelDegBound.lean:30–182`). Fix $1\le l<j=l+1\le n$ and write $\Phi:\mathbb C[X]\to\mathbb C[X,u]$ (`colAddGen`) for $X_{bj}\mapsto X_{bj}+uX_{bl}$ ($X_{bt}\mapsto X_{bt}$ for $t\ne j$). For $0\ne h\in W_\nu$, $\Phi(h)=h$ has $u$-degree $0$. Grade $\mathbb C[X]$ by `pairW`, recording $(m_{bt})_{t\notin\{l,j\}}$ together with the paired row sums $\omega_b=m_{bl}+m_{bj}$. Because $\Phi$ is homogeneous for this grading, taking the `pairW`-component $g$ of $h$ at the weight of $m=\deg_{\mathrm{colLex}}(h)$ preserves $m\in\operatorname{supp}(g)$ inside $\operatorname{supp}(h)$, so $g\ne 0$, $\deg_{\mathrm{colLex}}(g)=m$ (`LeadComp`), and $\deg_u\Phi(g)\le\deg_u\Phi(h)=0$ (`CompDeg`). We show by downward induction on $n+1-a_0$ ($1\le a_0\le n+1$) that for any $s\in\mathbb N$ and any nonzero `pairW`-homogeneous $g$ with $\omega_b=0$ for $b<a_0$ and $\deg_u\Phi(g)\le s$, its leading exponent $m=\deg_{\mathrm{colLex}}(g)$ satisfies $\sum_{b\le a}m_{bj}\le s+\sum_{b<a}m_{bl}$ for all $1\le a\le n$ (`lctwo_main`). For $a_0=n+1$, $\omega_b=0$ forces $m_{bj}=0$ everywhere. For $1\le a_0\le n$, let $K\le\omega_{a_0}$ be the largest value of $d_{a_0,l}$ among $d\in\operatorname{supp}(g)$ and put $e=\omega_{a_0}-K\ge 0$. Grouping monomials by $d_{a_0,l}=k$ writes
$$
g=\sum_{k=0}^K X_{a_0,l}^k X_{a_0,j}^{e+(K-k)}w_k,
$$
where no $w_k$ (`peel`) involves $X_{a_0,l}$ or $X_{a_0,j}$, each $w_k$ is `pairW`-homogeneous with $\omega_{a_0}$ erased to $0$, and $w_K\ne 0$. Since all $d\in\operatorname{supp}(g)$ agree in columns $<l$ and vanish at $(b,l)$ for $b<a_0$, `colLex` first maximizes $d_{a_0,l}$ to $K$ (fixing $d_{a_0,j}=e$) and then maximizes inside $w_K$, giving $m=K\mathbf e_{a_0,l}+e\mathbf e_{a_0,j}+m'$ with $m'=\deg_{\mathrm{colLex}}(w_K)$ (`sliceLeading`). Applying $\Phi$ gives $\Phi(g)=Y^e Q$ where $Y=X_{a_0,j}+uX_{a_0,l}$ and $Q=\sum_{k=0}^K X_{a_0,l}^k Y^{K-k}\Phi(w_k)$, with neither $X_{a_0,l}$ nor $X_{a_0,j}$ appearing in $\Phi(w_k)$. Specializing $\psi:X_{a_0,l}\mapsto 1$, $X_{a_0,j}\mapsto -u$ (fixing $u$ and all other variables) sends $Y\mapsto 0$, kills every $k<K$ summand of $Q$, and fixes $\Phi(w_k)$, so $\psi(Q)=\Phi(w_K)$. Evaluating $\Phi(w_K)$ at $u=0$ recovers $w_K\ne 0$, so $\Phi(w_K)\ne 0$ and $Q\ne 0$. Because $\mathbb C[X,u]$ is a domain and $\deg_u Y=1$, $e+\deg_u Q=\deg_u(Y^e Q)=\deg_u\Phi(g)\le s$, whence $e\le s$ and $\deg_u Q\le s-e$. On each monomial of $Q$, $\psi$ turns each $X_{a_0,j}$ into $-u$, so $\deg_u\psi(Q)\le\deg_u Q+\deg_{X_{a_0,j}}Q\le(s-e)+K$ (`evalDegree`, `peelDegBound_of`). Applying the induction hypothesis to $w_K$ at $a_0+1$ with $s'=s-e+K$ gives $\sum_{b\le a}m'_{bj}\le(s-e+K)+\sum_{b<a}m'_{bl}$. Since $m'_{bl}=m'_{bj}=0$ for $b\le a_0$, the partial sum $\sum_{b\le a}m_{bj}$ is $0$ for $a<a_0$, $e\le s$ for $a=a_0$, and $e+\sum_{b\le a}m'_{bj}\le e+(s-e+K)+\sum_{b<a}m'_{bl}=s+\sum_{b<a}m_{bl}$ for $a>a_0$ (using $e\le s$). Taking $a_0=1$ and $s=0$ proves $m\in\mathrm{ssIdx}(n,n,\nu)$.

Second, every $f\in\mathrm{ssIdx}(n,n,\nu)$ satisfies $0\le f_{at}\le\nu_t$, so $\mathrm{ssIdx}(n,n,\nu)$ is finite (`SSIdxFinite.lean:7–21`). Setting $a=n$ in the interlacing inequality gives $\nu_{t+1}\le\nu_t$, so the positive columns form an initial prefix $1,\ldots,h$ ($h\le n$). When $f\ne 0$, let $c_t=\min\{a:f_{at}>0\}$ for $1\le t\le h$: for $t<h$, $1\le f_{c_{t+1},t+1}\le\sum_{b\le c_{t+1}}f_{b,t+1}\le\sum_{b<c_{t+1}}f_{bt}$ produces some $b<c_{t+1}$ with $f_{bt}>0$, forcing $c_t\le b<c_{t+1}$. Subtracting $1$ at $(c_t,t)$ ($1\le t\le h$) preserves interlacing (in each column $t\le h$, the partial sum up to $S$ drops by $1$ if $c_t\in S$ and by $0$ if $c_t\notin S$, in which case the sum over $b\le\max S$ was already $0$) and reduces $\sum_t\nu_t$, so induction decomposes $f$ into strictly increasing column-index tuples $I^{(k)}$ on prefixes $1,\ldots,s_k$ (`SSYTPeel.lean:58–256`, `SSYTExists.lean:10–63`). For each initial minor $\det(X_{I_p,q})_{1\le p,q\le s}$ with $I_1<\cdots<I_s$, any permutation $\sigma\ne\mathrm{id}$ has a smallest $q_0$ with $\sigma(q_0)\ne q_0$, hence $\sigma(q_0)>q_0$ and $I_{\sigma(q_0)}>I_{q_0}$; its monomial matches the diagonal monomial $\prod_{q=1}^s X_{I_q,q}$ before column $q_0$ and above row $I_{q_0}$ in column $q_0$, and has exponent $0<1$ at $(I_{q_0},q_0)$ (`MinorExpLt.lean:102–155`). Thus each initial minor lies in $W_{(1^s,0^{n-s})}$ with `colLex`-leading exponent $\sum_{q=1}^s\mathbf e_{I_q,q}$ and leading coefficient $1$ (`ColLexInitMinor.lean:22–53`), and multiplying over $k$ gives $b_f\in W_\nu$ with $\deg_{\mathrm{colLex}}(b_f)=f$ and leading coefficient $1$ (`ColumnLexBideterminant.lean:11–28`). Distinct leading exponents give linear independence; if $h\in W_\nu$ were outside $\operatorname{span}(b_f)$, well-founded induction on `colLex` (finite since $0\le d_{at}\le\nu_t$) subtracts $\operatorname{lc}(h)b_{\deg_{\mathrm{colLex}}(h)}$ to strictly lower the `colLex` degree until reaching $0$ (`SSBasis.lean:10–68`, `SMSAssembly.lean:11–50`, both valid over any integral domain, supplying `standardMonomialSpanDomain` as well). [Lean, read]

**Lemma 4 (interlacing box recursion, `AdmissibleModel/WeylDim.lean:15–264`).** For $\mu\in\mathbb Z^n$, define $d_{\mathrm{GT}}(0,\mu)=1$ and, for $\mu\in\mathbb Z^{n+1}$,
$$
d_{\mathrm{GT}}(n+1,\mu)=\sum_{\kappa\in B(\mu)} d_{\mathrm{GT}}(n,\kappa),\qquad
B(\mu)=\{\kappa\in\mathbb Z^n:\mu_{i+1}\le\kappa_i\le\mu_i\text{ for }1\le i\le n\}.
$$
Then $\dim_K(\mathrm{dualWeyl}\ K\ n\ n\ \nu)=|\mathrm{ssIdx}(n,n,\nu)|=d_{\mathrm{GT}}(n,\nu)$ for every field $K$ and $\nu\in\mathbb N^n$.

*Proof.* By induction on $t$, interlacing forces $f_{at}=0$ whenever $a<t$ (`intl_zero`, lines 49–65): for $t=1$ this is vacuous, and if $f_{bt}=0$ for all $b<t$, then for any $a<t+1$ every $b<a$ satisfies $b<t$, so $\sum_{b\le a}f_{b,t+1}\le\sum_{b<a}f_{bt}=0$. For $\mu\in\mathbb Z_{\ge 0}^{n+1}$ and $f\in\mathrm{SSZ}(n+1,\mu)$ (the integer-sum curried form of `ssIdx` via `ssEquiv`), let $\rho(f)_{at}=f_{at}$ ($1\le a,t\le n$) delete row $n+1$ and column $n+1$. Its column sums $\kappa_t=\sum_{a=1}^n f_{at}$ satisfy $\kappa_t=\mu_t-f_{n+1,t}\le\mu_t$ and, by the row-$(n+1)$ interlacing inequality $\mu_{t+1}=\sum_{b\le n+1}f_{b,t+1}\le\sum_{b\le n}f_{bt}=\kappa_t$, lie in $B(\mu)$ (`restr_mem`, lines 77–95). Conversely, given $\kappa\in B(\mu)$ and $g\in\mathrm{SSZ}(n,\kappa)$, define $\operatorname{ext}(\mu,g)$ by keeping $g$ on $\{1,\ldots,n\}^2$, setting $f_{a,n+1}=0$ for $a\le n$ (matching `intl_zero` at column $n+1$), $f_{n+1,t}=\mu_t-\kappa_t\ge 0$ for $t\le n$, and $f_{n+1,n+1}=\mu_{n+1}\ge 0$. Because column $n+1$ vanishes on rows $\le n$ and $\mu$ determines the last row from the remaining column sums, $\rho$ and $\operatorname{ext}$ are mutually inverse bijections between $\mathrm{SSZ}(n+1,\mu)$ and $\bigsqcup_{\kappa\in B(\mu)}\mathrm{SSZ}(n,\kappa)$ (`rho_inj`, `rho_surj`, `fibEquiv`, lines 98–216). Induction from the unique empty array at $n=0$ gives $|\mathrm{SSZ}(n,\mu)|=d_{\mathrm{GT}}(n,\mu)$ whenever $\mu\ge 0$ (`card_SSZ`, lines 217–238), and Lemma 3 over $K$ gives $\dim_K(\mathrm{dualWeyl}\ K\ n\ n\ \nu)=d_{\mathrm{GT}}(n,\nu)$ (`finrank_dualWeyl`, lines 259–264). [Lean, read]

**Lemma 5 (falling-factorial Vandermonde evaluation and shift cancellation).** For every $n\in\mathbb N$ and every weakly decreasing $\mu\in\mathbb Z^n$, $d_{\mathrm{GT}}(n,\mu)=D_n(\mu)$.

*Proof.* Switch to zero-based indices $0\le i,j<n$ to match `Branch.lean:12–197` and `WeylGT.lean:105–120`. Set $z_i=i-\mu_i\in\mathbb R$, so $\prod_{0\le i<j<n}(\mu_i-\mu_j+j-i)=\prod_{0\le i<j<n}(z_j-z_i)=\det(z_i^j)_{0\le i,j<n}$. Replace $z^j$ in column $j$ by the monic degree-$j$ falling factorial $p_j(z)=\prod_{k=0}^{j-1}(z-k)$ ($p_0(z)=1$); unit upper-triangular column operations leave the determinant unchanged (`det_vandermonde_eq_ff`). Factoring $p_j(w)$ gives
$$
p_{j+1}(w+1)-p_{j+1}(w)=(w+1)p_j(w)-p_j(w)(w-j)=(j+1)p_j(w),
$$
so for integers $a\le b$ and $c\in\mathbb R$, telescoping $x\in[a,b]\cap\mathbb Z$ yields $(j+1)\sum_{x=a}^b p_j(c-x)=p_{j+1}(c+1-a)-p_{j+1}(c-b)$ (`ff_diff`, `sum_ff`, lines 16–56). Given weakly decreasing $\mu\in\mathbb Z^{n+1}$, $\mu_{i+1}\le\mu_i$ holds for each $0\le i<n$. Summing $\det(p_j(i-\kappa_i))_{0\le i,j<n}$ over $\kappa\in\prod_{i=0}^{n-1}[\mu_{i+1},\mu_i]$ by row multilinearity of the determinant (`sum_det`), then multiplying column $j$ by $j+1$ (total multiplier $\prod_{j=0}^{n-1}(j+1)=n!$), gives the $n\times n$ determinant with $(i,j)$-entry
$$
p_{j+1}(i+1-\mu_{i+1})-p_{j+1}(i-\mu_i)=p_{j+1}(z_{i+1})-p_{j+1}(z_i).
$$
In the $(n+1)\times(n+1)$ matrix $M_{r,s}=p_s(z_r)$ ($0\le r,s\le n$), column $0$ is all ones, so subtracting row $r$ from row $r+1$ from bottom to top and cofactor-expanding along column $0$ identifies $\det M$ with that $n\times n$ difference determinant (`det_diff`, `core`, lines 75–145). Dividing by $\prod_{0\le i<j\le n}(j-i)=n!\prod_{0\le i<j<n}(j-i)$ (`W_id_succ`, `denom_range`) proves $D_{n+1}(\mu)=\sum_{\kappa\in B(\mu)}D_n(\kappa)$ (`branchingDimensionFormula`). Because $\kappa\in B(\mu)$ implies $\kappa_i\ge\mu_{i+1}\ge\kappa_{i+1}$, every summand remains weakly decreasing, and induction from $D_0=1=d_{\mathrm{GT}}(0,\cdot)$ gives $d_{\mathrm{GT}}(n,\mu)=D_n(\mu)$ (`weyl_dim_eq_gelfand_tsetlin`, `weylQ`, `weyl_dualWeyl`, specialized to $K=\mathbb C$ in `nablaDim_closed`).

To close the single-block theorem (`weylForU_of` in `NatWCastReal.lean:60–96`), combine `modelIso_closed` ($\dim_{\mathbb C}S=\dim_{\mathbb C}W_\nu$ with $\nu=\lambda-d\mathbf 1$) and `nablaDim_closed` ($\dim_{\mathbb C}W_\nu=D_n(\nu)$ in $\mathbb Q$, cast to $\mathbb R$). For every pair $a<b$ in $\mathrm{Fin}\ n$ (vacuous when $n=0$), $\nu_a-\nu_b=(\lambda_a-d)-(\lambda_b-d)=\Lambda_a-\Lambda_b$ cancels $d$, and `denom_fin` rewrites $\prod_{a<b}(b-a)$ as $\prod_{k=0}^{n-1}k!$. Conversely, every weakly decreasing $\Lambda\in\mathbb Z^n$ is non-vacuously realized by $S=W_{\Lambda-d\mathbf 1}$ with the Fock inner product, unitary action $\mathrm{sqAct}(\Lambda)|_{U(n)}$, and nonzero highest vector $\mathrm{hw}(\Lambda-d\mathbf 1)$: each size-$s$ initial minor on rows $i_1<\cdots<i_s$ ($i_q\ge q$) has weight $\sum_{q=1}^s\mathbf e_{i_q}=\sum_{q=1}^s\mathbf e_q-\sum_{q=1}^s(\mathbf e_q-\mathbf e_{i_q})$, so every monomial in the standard-monomial span satisfies `CDom` before and after the uniform shift $d\mathbf 1$ (agreeing with the separate integral dominant-type supply `kType_exists_of_dom` in `HighestWeights/Exists.lean:15–43`). [Lean, read] for `Branch`, `WeylGT`, `WeylDim`, `NatWCastReal`, and `ExplicitFormulaCounts/WeylForU`; [Expository] for the direct Fock realization check.

**Two-block assembly and the Pieri positive-factor handoff.** Now let $\epsilon:\mathrm{Fin}\ N\to\mathrm{Bool}$ be any signature, with $p=\mathrm{nPl}(\epsilon)$ true indices and $q=\mathrm{nMi}(\epsilon)$ false indices enumerated in increasing order by $e_+:\mathrm{Fin}\ p\to\mathrm{Fin}\ N$ and $e_-:\mathrm{Fin}\ q\to\mathrm{Fin}\ N$ (`SMinus.lean:11–44`). Block diagonal embeddings $i_+:M_p(\mathbb C)\to M_N(\mathbb C)$ and $i_-:M_q(\mathbb C)\to M_N(\mathbb C)$ place the other block at the identity, so $s_+(\sigma)=\sigma\circ i_+$ and $s_-(\sigma)=\sigma\circ i_-$ define commuting unitary actions of $U(p)$ and $U(q)$ whose products exhaust $\mathrm{Kset}(\epsilon)=\{g\in U(N):gJ_\epsilon=J_\epsilon g\}$ (`Blocks`, used in `WeylForKOfSteps.lean:9–32`), even when $\epsilon$ interleaves signs.

Given `IsURepOn (Kset ε) σ` and `IsKTypeOf ε σ Λ S` with highest-weight witness $v\in S\setminus\{0\}$, restrict $v$ to $U(p)$ of weight $\Lambda_+=\Lambda\circ e_+$ (`isWtOn_sPl`) and pick a $U(p)$-stable subspace $X\le S$ of minimal `finrank` containing a nonzero vector $x$ of weight $\Lambda_+$ (`minimal_irreducible_exists`, `Weights.lean:186–246`). If $X'\le X$ is $U(p)$-stable, $X'^\perp\cap X$ is also $U(p)$-stable and decomposing $x=y+z$ orthogonally forces $(T_+(\theta)y-e^{i\Lambda_+\cdot\theta}y)+(T_+(\theta)z-e^{i\Lambda_+\cdot\theta}z)=0$ with orthogonal summands, so both $y$ and $z$ inherit weight $\Lambda_+$; minimality of $\dim_{\mathbb C}X$ forces $X'=0$ (if $y=0$) or $X'=X$ (if $y\ne 0$), proving $U(p)$-irreducibility of $X$. For `CDom` on $X$ (`typePl_of`, `TypePlOf.lean:51–105`), let $0\ne w\in X$ have $U(p)$-torus weight $\mu$. The full $U(p)$-weight space $W_\mu=\{u\in S:\forall\theta,\,s_+(\sigma)(T_+(\theta))u=e^{i\mu\cdot\theta}u\}$ is nonzero ($w\in W_\mu$) and stable under the full $N$-torus because diagonal matrices commute; finite-dimensional simultaneous diagonalization (`TorusWt`) produces $0\ne u\in W_\mu$ of full weight $\nu\in\mathbb R^N$. Restricting $\nu$ to the plus block matches $\mu$ by character uniqueness (`WtUniq`), and projecting $\Lambda-\nu=\sum_{a<b,\,\epsilon_a=\epsilon_b}c_{ab}(\mathbf e_a-\mathbf e_b)$ onto `ePl` drops the minus-block roots and preserves strict index order (`dominant_restriction_holds`), yielding `IsKTypeOf (allPos p) (sPl ε σ) Λ_+ X` and analogously `Y ≤ S` for $\Lambda_-=\Lambda\circ e_-$ (`typeMi_of`).

To prove $\dim_{\mathbb C}S=\dim_{\mathbb C}X\cdot\dim_{\mathbb C}Y$ (`DimStep.lean:35–46`, `DimStepA.lean:46–242`, `DimStepB.lean:13–237`), fix $x_0\in X\setminus\{0\}$ and $y_0\in Y\setminus\{0\}$, write $\rho,\rho'$ for the $U(p),U(q)$ actions, and define the commutant slice $\mathrm{slice}(\rho,x_0)=\{c(x_0):c\in\operatorname{End}_{\mathbb C}(H),\,\forall g,\,c\circ\rho(g)=\rho(g)\circ c\}$. First (`exists_hit`), for any nonzero $\rho$-stable $W\le S$ with orthogonal projection $P_W$ (which commutes with $\rho$ by unitarity), some $j\in U(q)$ has $(P_W\circ\rho'(j))(x_0)\ne 0$: otherwise irreducibility of $X$ kills $P_W\circ\rho'(j)$ on all of $X$ (`kill`), putting the joint span $\sum_j\rho'(j)(X)=S$ inside $\ker P_W$ and contradicting $W\ne 0$. Second (`schur2`), if $c,c'$ commute with $\rho$, send $x_0$ into a $\rho$-irreducible $W'$, and $c(x_0)\ne 0$, then $c|_X:X\to W'$ is a linear isomorphism, and an eigenvalue $\mu\in\mathbb C$ of $(c|_X)^{-1}\circ(c'|_X)$ kills $c'-\mu c$ on a nonzero eigenvector and hence on $X$, giving $c'(x_0)=\mu c(x_0)$. Third (`count`), strong induction on $\dim_{\mathbb C}W$ for $\rho$-stable $W\le S$ picks $c$ with $0\ne c(x_0)\in W$, splits $W=c(X)\oplus(c(X)^\perp\cap W)$, and uses `schur2` on $P_{c(X)}\circ d$ to split $\mathrm{slice}(\rho,x_0)\cap W=\mathbb C c(x_0)\oplus(\mathrm{slice}(\rho,x_0)\cap c(X)^\perp\cap W)$, yielding $\dim_{\mathbb C}W=\dim_{\mathbb C}X\cdot\dim_{\mathbb C}(\mathrm{slice}(\rho,x_0)\cap W)$. At $W=S$, put $U=\mathrm{slice}(\rho,x_0)\cap S$: $x_0=\mathrm{id}(x_0)\in U$ so $U\ne 0$, $\rho'$ preserves $U$ by postcomposition, and $U$ is $\rho'$-irreducible — if $0<U'<U$ were $\rho'$-stable, pick $0\ne w\in U'^\perp\cap U$; for any $z=d'(x_0)\in U'$ ($z\ne 0$), `schur2` gives $P_{d'(X)}w=\mu d'(x_0)\perp w$, forcing $\mu=0$, hence $w\perp d'(\rho(g)x_0)=\rho(g)z$ and $w\perp\sum_g\rho(g)(U')=S$, impossible. Swapping the roles of $(\rho,X)$ and $(\rho',Y)$ in `exists_hit` and `schur2` against the $\rho'$-irreducible $U$ gives $\dim_{\mathbb C}Y=\dim_{\mathbb C}U$, so $\dim_{\mathbb C}S=\dim_{\mathbb C}X\cdot\dim_{\mathbb C}Y$ (including $p=0$ or $q=0$, where $\dim_{\mathbb C}X=1$ or $\dim_{\mathbb C}Y=1$).

Applying `weylForU_closed` to $X$ and $Y$ (`weylForK_of_steps`, `WeylForKOfSteps.lean:42–47`) and rewriting $\rho_C(\epsilon)(e_\pm(i))=(|\text{block}|-1-2i)/2$ (`rhoC_ePl`, `rhoC_eMi`, `weyl_formula_compact` in `Formula.lean:128–195`) yields `weylForK_closed` (`ExplicitFormulaCounts/WeylForK.lean:4`):
$$
\dim_{\mathbb C}S=\frac{\prod_{a<b,\,\epsilon_a=\epsilon_b}((\Lambda_a+\rho_{C,a})-(\Lambda_b+\rho_{C,b}))}{\prod_{i=0}^{p-1}i!\,\prod_{j=0}^{q-1}j!}.
$$
In `HighestWeights/Finrank.lean:16–51`, `hwfin_weyl` applies `weylForK_closed` (via `WeylBridge.lean:20–21`) to `T.V` (`S = ⊤`) for any complete record `T : KType ε Λ`; `hwfin_denom` evaluates `hwfin_weyl` on the one-dimensional `trivialKType ε` ($\Lambda=0$) to equate $\prod_{i=0}^{p-1}i!\,\prod_{j=0}^{q-1}j!$ with $\prod_{a<b,\,\epsilon_a=\epsilon_b}(\rho_{C,a}-\rho_{C,b})$; and `kType_finrank` divides termwise to obtain $\dim_{\mathbb C}T.V=\mathrm{weylK}(\epsilon,\Lambda)$. Finally, `CountNotTwoOfFinrankLeOne.lean:68–103` defines `count_weylK_eq` as `kType_finrank T` and deduces `0 < weylK ε μ` (`count_weylK_pos`) from `T.w ≠ 0` (`Nontrivial T.V`), feeding both into lines 93–103 of `pieriCount_of_st` (and line 149 on the input type `T` in the ambient tensor dimension count) to supply the exact positive Weyl summands inherited in [§9.4.21](#9421-compact-pieri-branching-and-the-tensor-step). [Lean, read]

**Non-dominant boundaries and deleted-premise counterexamples.** Although $D_n(\Lambda)$ is defined as a polynomial with rational coefficients for all $\Lambda\in\mathbb R^n$, its dimension interpretation holds only on actual compact types:
1. *Non-dominant formal values (zero, negative, and positive).* On $U(2)$, $\Lambda=(0,1)$ has $D_2(0,1)=0$ and $\Lambda=(0,2)$ has $D_2(0,2)=-1$; on $U(3)$, the forbidden Pieri wall shift $\Lambda=(2,3,-1)$ has $D_3(2,3,-1)=0$ because $(\Lambda_1-\Lambda_2)+1=0$. Even formal positivity fails to detect dominance in rank $\ge 3$: at $\Lambda=(1,0,4)$ on $U(3)$, two negative numerator factors cancel signs to give $D_3(1,0,4)=\frac{2\cdot(-1)\cdot(-3)}{1\cdot 2\cdot 1}=3>0$. Yet for every integral tuple with $\Lambda_a<\Lambda_b$ ($a<b$), no `IsKTypeOf` exists, $W_{\Lambda-\min(\Lambda)\mathbf 1}=0$ by the $LDU$ pole argument, and $\mathrm{ssIdx}$ is strictly empty ($\nu_{t+1}\le\nu_t$ fails). (Vanishing at the specific one-step Pieri shifts is inherited from §9.4.21.)
2. *Deleting the positive-root cone premise (`CDom`) in `IsKTypeOf`.* Take the irreducible standard action of $U(2)$ on $S=\mathbb C^2$, which satisfies `IsURepOn`, finite dimension, stability, and irreducibility, but designate the lower weight vector $v_0=e_2\ne 0$ of torus weight $\Lambda=(0,1)$. Every clause of `IsKTypeOf` holds except `CDom` at $e_1$ (since $(0,1)-(1,0)=-(\mathbf e_1-\mathbf e_2)\notin\mathbb N(\mathbf e_1-\mathbf e_2)$): the model map sends $e_1\mapsto\langle e_2,X^{\mathsf T}e_1\rangle=X_{12}$, which fails column-addition invariance $X_{12}\mapsto X_{12}+cX_{11}$, and $\dim_{\mathbb C}S=2\ne 0=D_2(0,1)$.
3. *Deleting irreducibility of $S$ while keeping `CDom`.* Take $S=\operatorname{Sym}^2\mathbb C^2\oplus\det\mathbb C^2$ under $U(2)$ with designated vector $v_0=(e_1^2,0)\ne 0$ of dominant weight $\Lambda=(2,0)$. Every nonzero torus weight vector of $S$ has weight $(2,0)$, $(1,1)$, or $(0,2)$, whose differences from $(2,0)$ are $0$, $\mathbf e_1-\mathbf e_2$, and $2(\mathbf e_1-\mathbf e_2)$, so `FiniteDimensional`, `IsKStableOn`, $v_0\ne 0$ of weight $\Lambda$, and `CDom` on all of $S$ hold! Only irreducibility fails: the coefficient map $F_x(X)=\langle v_0,P(X^{\mathsf T})x\rangle$ kills the entire second summand $0\oplus\det\mathbb C^2$, and $\dim_{\mathbb C}S=3+1=4\ne 3=D_2(2,0)$. [Expository]

**Classical comparison and reading scope.** In Anthony W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Theorem 5.84, printed p. 323, $\dim V=\prod_{\alpha\in\Delta^+}\langle\lambda+\delta,\alpha\rangle/\langle\delta,\alpha\rangle$ is proved for an irreducible finite-dimensional representation of a complex semisimple Lie algebra $\mathfrak g$ with highest weight $\lambda$ by applying a directional derivative version of l'Hôpital's rule at $0$ to the Weyl character formula. Restricting a compact $K=U(p)\times U(q)$ representation to $\mathfrak{sl}_p(\mathbb C)\oplus\mathfrak{sl}_q(\mathbb C)$ preserves irreducibility because the block centers act by scalars and compact derived stability matches group stability by the inherited compact logarithm and differentiation on `KType.op_curve`; subtracting each block's trace mean leaves all same-block differences $\Lambda_a-\Lambda_b$ unchanged, and empty or size-$1$ blocks contribute empty products equal to $1$. Unlike Knapp's character limit, A2 proves the formula directly from matrix-coefficient embedding into $W_\nu$, `colLex` tableau bases, and falling-factorial Vandermonde summation. [Paper] [Knapp, author PDF](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf)

| Archive A2 source (relative to `lean/src/`) | Production read |
|---|---|
| `Formalism/PeriodIntegrals/WeylForU.lean:10–37`, `WeylForK.lean:9–21`, `UpqRep.lean:224–302`, `LocalRingCardinality/DataCoeff.lean:13–64` | Quantified interfaces `WeylForU`, `NablaDim`, `ModelIso`, `PolyCoef`, `WeylForK`, `IsKTypeOf`, `DomWeight`, `nablaSq`, `sqAct`. |
| `Formalism/PeriodIntegrals/ExplicitFormulaCounts/WeylForU.lean:7–11`, `WeylForK.lean:4`, `OrbitalBoundsConclusion/ModelIso.lean:8–13`, `WeylForU.lean:5`, `WeylForK.lean:7–10` | Closed single-block and two-block producers and their assembly calls. |
| `Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PolynomialModelIsometry/IsPolyMon.lean:14–76`, `PolyExt.lean:10–112`, `TorusEigenvalueFormula.lean:10–65`, `LowerInv.lean:10–268`, `ModelMap.lean:12–226`, `DetSplit.lean:10–119`, `Assembly.lean:10–177`, `HighestWeightIrreducible/Assembly.lean:10–32`, `ConstructionB.lean:10–196` | Monoid extension, torus integrality, lower-unipotent invariance, transposed model map, minor-counting determinant division, Fock complement irreducibility, and `ModelIso` assembly. |
| `Formalism/GradedWeylDivisibility/StatementA.lean:10–236`, `StatementC.lean:9–159`, `StatementD.lean:9–34`, `FinalC.lean:22–41`, `FinalD.lean:17–19`, `FockSpaceTableaux/LeadInterlaced.lean:10–63`, `CompDeg.lean:10–14`, `LeadComp.lean:11–33`, `TwoColumn.lean:9–214`, `PeelDecomp.lean:9–48`, `PeelHomog.lean:9–109`, `PeelLead.lean:10–88`, `EvalDeg.lean:10–40`, `PeelDegBound.lean:10–182`, `MinorExpLt.lean:11–155`, `ColLexInitMinor.lean:11–53`, `ColumnLexBideterminant.lean:11–28`, `ColSums.lean:9–22`, `SSYTPeel.lean:10–256`, `SSYTExists.lean:10–63`, `SMSAssembly.lean:11–50`, `SSBasis.lean:10–68`, `SSIdxFinite.lean:7–21` | Complete `colLex` leading-exponent interlacing proof, row peeling, initial-minor basis `sSBasis`, and `standardMonomialSpanDomain`. |
| `Formalism/PeriodIntegrals/AdmissibleModel/WeylDim.lean:15–312`, `ThetaLogCoordinates/ResidueClassEstimates/VandermondeRankEstimates/Branch.lean:12–197`, `WeylGT.lean:15–120`, `PeriodIntegrals/UnitaryGroupMassFormula/WeylFormulaUnitary/NatWCastReal.lean:10–96` | Deletion/extension bijection to `dGT`, falling-factorial Vandermonde recurrence, `weyl_dualWeyl`, shift cancellation, and factorial denominator. |
| `Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeylFormulaCompact/Assemble.lean:8–12`, `WeylForKOfSteps.lean:9–48`, `SMinus.lean:11–44`, `TypePlOf.lean:10–160`, `Weights.lean:186–246`, `DimStep.lean:9–46`, `DimStepA.lean:13–242`, `DimStepB.lean:13–237`, `Formula.lean:128–196`, `ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/WeylBridge.lean:10–22`, `Finrank.lean:14–51`, `PieriRules/CountNotTwoOfFinrankLeOne.lean:68–103` | Minimal irreducible block subspaces, full-torus weight lifting, commutant-slice multiplicity induction, $\rho_C$ product conversion, and exact Pieri positive-factor handoff. |

Archive A2 joined SHA-256 **9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc**; Mathlib revision **0df444a360eaa60ab8c11dca51a86af692955474** (`lean/lake-manifest.json:6–16`). Reading is local to the listed files; the archive's general frame-density and divided-power leaf developments (`UnitaryDensity/`, `CompactGroupIntegrability/` helpers, `HighestWeightIrreducible/ConstructionA.lean`, `DualWeylNonDom.lean`, and `WeylFormulaCompact/Blocks.lean`, `Weights.lean:1–185`) remain named at their interfaces without kernel replay.

The same-source preliminary review upheld the model comparison, the semistandard and counting arguments, and the two-block Pieri handoff. The model endpoint `PI.ModelIso` exports a dominant model label and an equality of dimensions. The pointed unitary comparison of two compact records is the `kType_unique` input of [§9.4.15](#9415-the-unitary-identification-of-two-compact-k-types).

[Source and review ledger](../sources/SOURCES.md#chapter-9-compact-pieri-weyl-model-and-physical-fock-degree) · [Contributions](../CONTRIBUTIONS.md#chapter-9-compact-pieri-weyl-model-and-physical-fock-degree)

---

### 9.4.23 The PRV extremal component and the highest-weight graph

**Motivation.** A highest vector in the first factor and a lowest vector in the second already have the desired sum of weights. Raising their tensor generally gives a nonzero contribution from the second factor. The archive constructs the correction terms by pairing two highest vectors in a different space. Their cyclic submodule becomes the graph of an intertwiner. Evaluating it on vectors supported in single coordinates produces the required tensor in the original space. [Expository]

**Two worked tensors.** We use one-based root indices, take all signs equal, and use the polynomial module itself as the ambient $M=V$ in both examples. On degree-$d$ polynomials the operators are $F_{ab}=x_a\partial_{x_b}$. The monomials are orthogonal with $\|x^\alpha\|^2=\alpha!/d!$, from the symmetrization of the orthonormal tensor basis. For $a\ne b$ and $\alpha_b>0$, put $\beta=\alpha+e_a-e_b$. The equality $\alpha_b\beta!=(\alpha_a+1)\alpha!$ proves $F_{ab}^\dagger=F_{ba}$ on monomial pairs. Both sides vanish when there is no matching transfer. The diagonals have real eigenvalues. The product rule gives the matrix-unit bracket. Each weight has a single monomial, and polynomial projections in the commuting diagonal operators recover each monomial component of a vector in a stable subspace. Transfers connect all degree-$d$ monomials with nonzero coefficients, so the symmetric power is irreducible.

1. **Two symmetric squares for $U(2)$.** Take the first square on the $x$ variables, with $w=x_1^2$. In the second square use the orthonormal basis $q_0=y_1^2$, $q_1=\sqrt2\,y_1y_2$, $q_2=y_2^2$. Raising sends $q_2$ to $\sqrt2\,q_1$, $q_1$ to $\sqrt2\,q_0$, and $q_0$ to zero. Lowering acts by transpose. The lowest column $f=(0,0,1)$ gives $\nu=(0,2)$, and the sum with $\Lambda=(2,0)$ is $(2,2)$, on the dominance wall. Its weight coordinates have the form $(A x_2^2,Bx_1x_2,Cx_1^2)$. Raising gives $(2A+\sqrt2 B)x_1x_2$ in row $0$, $(B+\sqrt2 C)x_1^2$ in row $1$, and zero in row $2$. Taking $C=1$ gives $A=1$ and $B=-\sqrt2$. The tensor is
   $$
   x_2^2y_1^2-2x_1x_2y_1y_2+x_1^2y_2^2=(x_1y_2-x_2y_1)^2.
   $$
   The auxiliary highest module can be taken to be the determinant square, with vector $p=1$. In its tensor with the dual, use the single-coordinate vectors $s_0,s_1,s_2$ with value $p$. The lowering operator sends $s_2$ to $-\sqrt2\,s_1$ and $s_1$ to $-\sqrt2\,s_0$. Starting from $(s_2,w)$, the first two lowered pairs are $(-\sqrt2\,s_1,2x_1x_2)$ and $(2s_0,2x_2^2)$. They and the starting pair span the graph over the entire auxiliary space. The three graph values recover the coordinates just computed.

2. **A symmetric square and an exterior square for $U(3)$.** Take $V=\operatorname{Sym}^2\mathbb C^3$ and $w=x_1^2$. In the second factor use the orthonormal basis $q_{12},q_{13},q_{23}$, where $q_{ij}=e_i\wedge e_j$. Acting on the two slots gives exactly one nonzero basis image for each raising operator: $G_{12}q_{23}=q_{13}$, $G_{23}q_{13}=q_{12}$, $G_{13}q_{23}=-q_{12}$. Lowering is by transpose, and $G_{aa}$ counts occurrences of $a$ in each pair. This action inherits the bracket from the two commuting slot actions on the tensor square. The lowering operators kill $q_{23}$ because $e_1$ is absent and replacing $e_2$ by $e_3$ repeats an exterior factor. The lowest column for $q_{23}$ gives $\nu=(0,1,1)$ and $\mu=(2,1,1)$ lies on the second wall. The full weight equations give coordinates $(A x_1x_3,Bx_1x_2,Cx_1^2)$. Raising by $12$ gives $(B+C)x_1^2$ in the $q_{13}$ row. Raising by $23$ gives $(A+B)x_1x_2$ in the $q_{12}$ row, and raising by $13$ gives $(A-C)x_1^2$ in that row. All other rows in these three tests vanish. Taking $C=1$ gives
   $$
   x_1x_3\otimes q_{12}-x_1x_2\otimes q_{13}+x_1^2\otimes q_{23}.
   $$
   In this case the auxiliary module can be $T=\det\otimes\mathbb C^3$, with $p=\det\otimes e_1$ in determinant-line notation. The volume pairing identifies $q_{12}^*,q_{13}^*,q_{23}^*$ with $e_3,-e_2,e_1$ tensored with the inverse determinant line. The determinants cancel in $P$, identifying it with $\mathbb C^3\otimes\mathbb C^3$. The generator $x_0$ becomes $e_1\otimes e_1$. Its cyclic span is the symmetric square by the monomial irreducibility argument above, and the alternating square is its orthogonal complement. Multiplication $e_a\otimes e_b\mapsto x_ax_b$ intertwines by the product rule. It sends $x_0$ to $w$ and kills the alternating complement, so its graph is exactly the extension in Lemma 1. Evaluating it on $s_{12},s_{13},s_{23}$ gives $x_1x_3,-x_1x_2,x_1^2$.

   Its lowest-column contraction is $w$, the graph normalization proved below. Adding $\tfrac12 I$ to every diagonal $F_{aa}$ gives another legal algebraic instance with the same coordinates and weight $(5/2,3/2,3/2)$. Here the auxiliary compact model has integral label $(2,1,1)$ and the proof shifts its derived action by $1/2$.

**Definitions.** Fix $n\ge0$ and a signature $\epsilon:\operatorname{Fin}n\to\{\mathrm{true},\mathrm{false}\}$. Call $(a,b)$ compact if $\epsilon_a=\epsilon_b$. Within these pairs, $a<b$ is raising and $b<a$ lowering. A ring-valued family $B$ satisfies `KRel` when for all $a,b,c,d$ with both pairs compact,
$$
[B_{ab},B_{cd}]=\delta_{bc}B_{ad}-\delta_{da}B_{cb}.
$$
A nonzero Kronecker term also has a compact pair. For an inner-product space with first slot conjugate linear, `KUnit` requires $\langle B_{ab}u,v\rangle=\langle u,B_{ba}v\rangle$ for every compact pair and every $u,v$. Weight $\lambda\in\mathbb R^n$ means $B_{aa}v=\lambda_a v$ for every $a$. The predicates `KHighest` and `IsKHWVec` add $B_{ab}v=0$ for every raising pair. Nonzero is a separate condition. Compact stability of a subspace means stability under every compact operator. Write $\operatorname{kSpan}(B,v)$ for the smallest compact-stable subspace containing $v$. We write the weight equations with real scalars acting through the inclusion $\mathbb R\subset\mathbb C$.

For a complex vector space $M$, `IsKIrrHW` at $(\epsilon,F,\Lambda,V)$ requires that $V\le M$ be finite-dimensional and compact-stable, that every compact-stable subspace $V'\le V$ be $0$ or $V$, and that some $w\in V$ be nonzero and satisfy `IsKHWVec` at $\Lambda$. The ambient $M$ is an algebraic complex vector space. Write DS for `ReciprocityTheory/ReductiveGroups/DiscreteSeries` and HW for `DS/HighestWeights`. See `Formalism/RealPlaceAnalysis/StatementKT.lean:10–34`, `StatementA.lean:26–32` and `DS/IsInfUnitary.lean:28–29,72–79`.

**Lemma 1 (the highest-weight graph, `highest_weight_graph_submodule`).** Let $P$ be a finite-dimensional complex inner-product space and $M$ a complex vector space. Suppose $E$ on $P$ satisfies `KRel` and `KUnit`, and $F$ on $M$ satisfies `KRel`. Assume `IsKIrrHW` at $(\epsilon,F,\Lambda,V)$. Take any nonzero highest vectors $x_0\in P$ and $w\in V$ for $E$ and $F$ of the same full weight $\Lambda$. Under $Q_{ab}(y,v)=(E_{ab}y,F_{ab}v)$ on $P\times M$, there is a compact-stable subspace $\Gamma\subseteq P\times V$ containing $(x_0,w)$, for which the first projection is onto $P$ and has zero kernel. Equivalently, $\Gamma$ is the graph of a complex-linear $L:P\to V$ with $Lx_0=w$ and $LE_{ab}=F_{ab}L$ for every compact pair.

*Proof.* The product family has `KRel` componentwise. Let $Z=\operatorname{kSpan}(E,x_0)$ and $\Gamma_0=\operatorname{kSpan}(Q,(x_0,w))$. The stable product $Z\times V$ contains the generator and hence $\Gamma_0$. The first projection image lies in $Z$, contains $x_0$ and is stable because the projection intertwines. By minimality its image is $Z$. The second projection likewise has stable image in $V$ containing $w$, so irreducibility makes it onto $V$.

Put $N=\{v\in M:(0,v)\in\Gamma_0\}$. It lies in $V$ and is stable by applying $Q_{ab}$ to $(0,v)$. Irreducibility gives $N=0$ or $N=V$. In the latter case $(0,w)$ has weight $\Lambda$ in $\Gamma_0$. Apply the previously established algebraic lemmas `compact_span_eq_lowering` and `lowering_span_weight_scalar` to the product action. Their hypotheses are the compact bracket and the full highest-weight equations of the paired generator. They identify the part of the cyclic span of weight $\Lambda$ with the line of the generator. See `Formalism/RealPlaceAnalysis/RealPlaceTaylor/CompactCasimirHighestWeight.lean:178–222`. Thus $(0,w)=c(x_0,w)$. The first coordinate forces $c=0$, contradicting $w\ne0$ in the second.

For $z\in Z$, $y\in Z^\perp$, one has $\langle z,E_{ab}y\rangle=\langle E_{ba}z,y\rangle=0$. Thus the complement is stable. Finite dimension gives $P=Z\oplus Z^\perp$. Set $\Gamma=\Gamma_0+(Z^\perp\times\{0\})$. Lift $y=z+z'$ by choosing a lift $(z,v)\in\Gamma_0$ and adding $(z',0)$. If the resulting first coordinate is zero, the two first coordinates lie in $Z\cap Z^\perp=\{0\}$ and the second is zero by the result for $N$. The sum is stable, lies over $V$ and contains the pair. Subtracting lifts proves uniqueness of the value at each point of $P$. Taking linear combinations or applying a compact operator to a lift gives linearity and intertwining. In particular the cyclic graph already gives a surjective intertwiner $Z\to V$, which this construction extends by zero on $Z^\perp$. `HW/PRVComponents/ParthasarathyTensorMatrix.lean:20–141`. [Lean, read]

**Lemma 2 (finite root strings and central shifts).** Let $F$ satisfy the compact bracket law and let $w\ne0$ be highest of full weight $\Lambda$ in a finite-dimensional compact-stable $V\le M$. Let $G$ be a finite matrix family with `KRel` and $f\ne0$ a column of real diagonal weight $\nu$, killed by every compact lowering matrix. For all compact $a<b$, $\Lambda_a-\Lambda_b$ and $\nu_b-\nu_a$ are nonnegative integers. Thus for every compact pair, $(\Lambda+\nu)_a-(\Lambda+\nu)_b$ is integral.

*Proof.* Evaluating the bracket at a vector gives
$$
F_{ab}F_{cd}v=F_{cd}F_{ab}v+\delta_{bc}F_{ad}v-\delta_{da}F_{cb}v.
$$
For any ordered pair of distinct same-sign indices put $R=F_{ab}$, $S=F_{ba}$ and $H_j=F_{jj}$. Then $[R,S]=H_a-H_b$, $[H_a,S]=-S$, and $[H_b,S]=S$. If $u\ne0$ is killed by $R$ and has diagonal eigenvalues $\ell_a,\ell_b$, then $u_k=S^ku$ has eigenvalues $\ell_a-k,\ell_b+k$. For each $k\ge0$,
$$
Ru_{k+1}=(k+1)(\ell_a-\ell_b-k)u_k.
$$
At $k=0$ this is $RSu=(H_a-H_b)u$. For the induction, commute $R$ across the outer $S$ and use the formula at $k$ and the diagonal eigenvalues at $k+1$. The new coefficient is $(k+1)(\ell_a-\ell_b-k)+\ell_a-\ell_b-2(k+1)=(k+2)(\ell_a-\ell_b-k-1)$. If the string stays in a finite-dimensional subspace, distinct eigenvalues $\ell_a-k$ force a first zero $u_{m+1}$. The formula then gives $\ell_a-\ell_b=m$. Apply this to $w$ in $V$ and to $f$ in the full finite column space with $a,b$ exchanged. Reversing a pair negates its integer difference and equal indices give zero. This also proves the adjacent archive endpoint `kIrrHW_int`. The tensor proof calls the general root-string supplier. `HW/PRVComponents/CompactRelationsApplyComm.lean:14–106` and `HighestWeightDifferencesNat.lean:19–170`. [Lean, read]

Now suppose $\mu=\Lambda+\nu$ is blockwise dominant. Put $\lambda_a=\lfloor\mu_a\rfloor$ and $t_a=\mu_a-\lambda_a$. The root strings imply that $t$ is constant on each block. Floors preserve weak order. The integral dominant existence theorem `HW.kType_exists_of_dom` (`HW/Exists.lean:15–43`) supplies a compact model on a finite-dimensional inner-product space $T$ with nonzero highest vector $p$ of weight $\lambda$. Its derived family $B$ satisfies both laws by `KType.kRel` and `KType.kUnit` (`HW/HasDerivAtRealOfComplex.lean:254–281`). Put $A_{ab}=B_{ab}+\delta_{ab}t_aI$. The scalars commute, and the extra bracket term on the right is $\delta_{bc}\delta_{ad}(t_a-t_c)I$, zero because $b=c$ puts $c$ in the block of $a$. The real diagonal shifts preserve `KUnit` and give $p$ the full weight $\mu$, with raising still zero. `HW/PRVComponents/TensorActionLieRelations.lean:22–61` and `ParthasarathyTensorMatrix.lean:157–173`. [Lean, read]

**Theorem (matrix PRV existence, `parthasarathy_tensor_matrix`).** Let $M$ be any complex vector space, $F$ an endomorphism family satisfying `KRel`, and $\Lambda\in\mathbb R^n$ and $V\le M$ satisfy `IsKIrrHW` at $(\epsilon,F,\Lambda,V)$. Let $\iota$ be a finite index type with decidable equality and $G_{ab}\in\operatorname{Mat}_\iota(\mathbb C)$ satisfy `KRel` and $G_{ba}=G_{ab}^\dagger$ for every compact pair. Assume $\nu\in\mathbb R^n$ and $f\ne0$ satisfy
$$
G_{aa}f=\nu_a f\quad(\forall a),\qquad
G_{ab}f=0\quad(\forall a,b:\ b<a,\ \epsilon_a=\epsilon_b).
$$
Suppose $\mu=\Lambda+\nu$ satisfies $\mu_b\le\mu_a$ for every $a<b$ with $\epsilon_a=\epsilon_b$. Then there is a nonzero $x\in M^\iota$ with $x_i\in V$ for all $i$ such that
$$
\begin{aligned}
F_{aa}x_i+\sum_{j\in\iota}(G_{aa})_{ij}x_j&=\mu_a x_i
  &&(\forall a,\ \forall i\in\iota),\\
F_{ab}x_i+\sum_{j\in\iota}(G_{ab})_{ij}x_j&=0
  &&(\forall a<b,\ \epsilon_a=\epsilon_b,\ \forall i\in\iota).
\end{aligned}
$$

*Proof.* Choose the target $w$ and the auxiliary $(T,A,p)$ above. Define $D_{ab}=-G_{ab}^{\mathsf T}$ and $g=\overline f$ componentwise. Transposition reverses multiplication, hence $[D_{ab},D_{cd}]=-[G_{ab},G_{cd}]^{\mathsf T}$ and `KRel` transfers to $D$. The matrix adjoint premise gives $D_{ba}=D_{ab}^\dagger$ and $D_{ab}g=-\overline{G_{ba}f}$ for compact pairs. The latter identity follows by writing its $i$th component $-\sum_j(G_{ab})_{ji}\overline{f_j}$. Thus $g$ is nonzero of weight $-\nu$ for $D$, and the raising matrices kill it by the lowering equations for $f$.

Use $P=T^\iota$ with sum inner product (finite `PiLp 2` in Lean) and
$$
(E_{ab}y)_i=A_{ab}y_i+\sum_j(D_{ab})_{ij}y_j.
$$
The pointwise $A$ and matrix $D$ actions commute by complex linearity, so the commutator contains only the two separate commutators and gives `KRel`. In $\langle E_{ab}y,z\rangle$ the pointwise part equals $\sum_i\langle y_i,A_{ba}z_i\rangle$. The matrix part is $\sum_{i,j}\overline{(D_{ab})_{ij}}\langle y_j,z_i\rangle=\sum_j\langle y_j,\sum_i(D_{ba})_{ji}z_i\rangle$. This proves `KUnit`. Now $x_0=(g_i p)_i$ is nonzero because some $g_i\ne0$ and $p\ne0$. Each diagonal eigenvalue is $\mu_a-\nu_a=\Lambda_a$, and each summand of every raising operator kills $x_0$. Lemma 1 gives the graph and $Lx_0=w$.

Let $s_i$ have value $p$ in slot $i$ and zero elsewhere. If $A_{ab}p=cp$ for a compact pair, the $k$th coordinate of $E_{ab}s_i$ is $\delta_{ki}cp-(G_{ab})_{ik}p$. This explains the row index $i$ in the original tensor equations. Thus
$$
E_{ab}s_i=cs_i-\sum_j(G_{ab})_{ij}s_j.
$$
Put $x_i=L(s_i)\in V$. Applying the intertwining identity yields $F_{ab}x_i=c x_i-\sum_j(G_{ab})_{ij}x_j$. Take $c=\mu_a$ on the diagonal and $c=0$ for raising pairs. Finally,
$$
\sum_i\overline{f_i}x_i=L\Big(\sum_i g_i s_i\Big)=L(x_0)=w\ne0.
$$
The proof gives this normalization. The public wrapper exposes membership in $V$, nonvanishing and the coordinate equations. See `HW/PRVComponents/ParthasarathyTensorMatrix.lean:145–251`, `TensorActionLieRelations.lean:67–179` and `HW/PRVComponents.lean:16–27`. [Lean, read]

**Failure when dominance is deleted.** Keep the first symmetric square of the $U(2)$ example and take $\operatorname{Sym}^3\mathbb C^2$ in the second factor, with its symmetric-power inner product and lowest vector $y_2^3$. The proposed weight is $(2,3)$. In unnormalized monomials, its weight basis is $u_k=x_1^{2-k}x_2^k y_1^k y_2^{3-k}$ for $k=0,1,2$. At weight $(3,2)$ use $v_k=x_1^{2-k}x_2^k y_1^{k+1}y_2^{2-k}$. Raising sends $u_k$ to $(3-k)v_k+k v_{k-1}$ with the second term absent at $k=0$. The triangular matrix has diagonal $3,2,1$, so the proposed highest space is zero even though all other hypotheses hold. More generally, a negative compact gap forces zero, by the finite root-string calculation on $V^\iota$ with its tensor bracket.

Deleting `KUnit` from the graph lemma can also fail. For $n=1$ let $E_{11}e_2=e_1$ and $E_{11}e_1=0$ on $P=\mathbb C^2$, and let $F_{11}=0$ on $V=M=\mathbb C$. The bracket holds and $x_0=e_1,w=1$ have weight zero. An invariant graph on all of $P$ would give $L(e_1)=F_{11}L(e_2)=0$ despite $Lx_0=1$. The pair still generates a graph over the line $Z=\mathbb C e_1$.

**Zero-rank and empty-index cases.** If $n=0$, stability is automatic and irreducibility together with $w\ne0$ forces $V=\mathbb Cw$. The tuple with $w$ in any single slot and zero elsewhere satisfies the vacuous weight equations. Some slot exists since $f\ne0$. For empty $\iota$, the sole column is zero, so the premises cannot hold.

**Scope and consumers.** For two ordinary compact unitary representations the tensor cyclic span of the resulting vector is irreducible. Indeed, in any orthogonal stable splitting of this span, both projections of the generator have its diagonal weight. The same-weight part is its line by the lowering argument, so orthogonality forces one projection to vanish and cyclicity forces the other summand to be the whole span. Compact group stability follows from the derived action by exponentiation on the connected compact blocks. The wrapper gives the coordinate witness for the algebraic target $F$. The compact Pieri results in `HW/PieriRules/`, the Weyl dimension formula in `HW/Finrank.lean:14–51`, and the pointed isometry in `HW/Unique.lean:30–81` are separate suppliers with their own hypotheses.

The two direct archive calls use the matrices `lfMat` on the exterior Fock basis indexed by physical subsets. Their chosen column is supported on the wedge indexed by all modes $(i,j)$ with $\epsilon_i=\mathrm{true}$, $\epsilon_j=\mathrm{false}$ and $j<i$. The tuples $\rho_C$ and $\rho_N$ count, at each index, half the number of later indices minus half the number of earlier ones among equal and opposite signs, respectively. For $p$ true and $q$ false indices, $\rho_{\mathrm{Hol}}$ is $q/2$ on true indices and $-p/2$ on false ones. Counting occurrences with sign gives the wedge weight $\rho_{\mathrm{Hol}}-\rho_N$. In the positive block, a lowering move removes an occupied $(b,j)$ and inserts $(a,j)$ with $b<a$. Whenever the removal succeeds, $j<b<a$ and the new mode is already occupied. In the negative block the move is from $(i,a)$ to $(i,b)$, where $b<a<i$, with the same duplication. Failed removals and repeated insertions both give zero. This supplies all compact lowering equations. The matrix bracket and adjoint are the physical restrictions of the signed Fock action. `DS/TensorRepresentations/LowFockB.lean:108–159` and `LowFockC.lean:11–97`.

In `lowFock_exists` the full bracket `IsGlRep` restricts to `KRel`. Assume `StrictAnti lam`, meaning strict decrease over the full index order, and the given `IsKIrrHW` at $\operatorname{lowK}(\epsilon,\lambda)=\lambda+\rho_N-\rho_C$. For consecutive indices $a<b$ in a sign block, $\rho_{C,a}-\rho_{C,b}=1$ and $k=\rho_{N,a}-\rho_{N,b}$ counts the opposite-sign indices strictly between $a$ and $b$. Write $m=\operatorname{lowK}_a-\operatorname{lowK}_b$, an integer by the finite root string. Then $m+1-k=\lambda_a-\lambda_b>0$, so $m\ge k$. Since $\rho_{\mathrm{Hol}}$ is constant on each block, $m-k$ is exactly the gap in the desired tensor label. Summing consecutive gaps gives every required dominance comparison. In the second consumer the premise `BlockAnti ε lam` says $\lambda_a-\lambda_b\ge1$ for every compact $a<b$. It directly gives the nonnegative gap $\lambda_a-\lambda_b-1$ at consecutive pairs. `DS/TensorRepresentations/LowFockD.lean:59–106` and `DS/TraceGap/ExistsNonzeroPhysicalHighestWeightVectorTensFock.lean:12–36`.

The lift `lfLift` sends the output tuple to $\sum_S x_S\otimes b_S$ in the original Fock basis. Coefficient extraction recovers each $x_S$ and proves nonvanishing. The matrix action on each $b_S$ transports the tuple equations to the diagonal action on the tensor, and unphysical annihilators kill every participating $b_S$. Thus both calls give a nonzero point in `tensFock V` and `physicalSubspace ε` of weight $\lambda-\rho_C+\rho_{\mathrm{Hol}}$ killed by all compact raising operators. Then `line_exists` packages the first witness in its specified intersection. The subsequent `dirac_sharp` uses the second witness at $\lambda-\operatorname{phSum}(Ph)$, retaining tensor-range membership, nonvanishing and the compact highest-weight equations. Its hypotheses include `Gap3`, the full bracket, infinitesimal unitarity, a nonempty set of positive noncompact pairs and the scalar Casimir at the unshifted parameter on the entire shifted compact seed. The proof uses those fields with the square identity and positivity in the shifted-weight contradiction. `DS/TensorRepresentations/LowFock.lean:14–41`, `LowFockE.lean:37–105`, `DS/TraceGap/SignedActionTensor.lean:58–62`, `FockWeightWedgeLowerModes.lean:105–162`. [Lean]

**Classical context.** Parthasarathy, Ranga Rao and Varadarajan's 1966 announcement, §2, Theorem 1, p. 522, takes two dominant integral labels and restricts the corresponding irreducible two-factor representation to the diagonal $X\mapsto(X,X)$ specified in §1. In tensor-product notation its second restricted factor has lowest weight $-\mu_2^\ast$, where the star here denotes the highest weight of the dual. Equivalently this lowest weight is $w_0\mu_2$, with $w_0$ the longest Weyl element. The announced theorem gives multiplicity one for the dominant representative of the orbit of $\Lambda+w_0\mu_2$ in the complex semisimple setting. The matrix producer above treats an already dominant sum, allows a finite matrix family with a chosen lowest column, and accommodates blockwise real central shifts in the derived action. [Paper] [1966 announcement](https://doi.org/10.1090/S0002-9904-1966-11528-8) · [1967 paper](https://annals.math.princeton.edu/1967/85-3/p03)

**Review and scope.** The local proof reading is author-level R3. Same-source initial review R023 upheld the cyclic graph, the original-coordinate witness and the Fock dominance handoff, with the diagonal terminology correction incorporated above. Different-source review of this section is pending. [Source ledger](../sources/SOURCES.md#chapter-9-prv-extremal-component-and-dirac-kernel)

**From existence to degree.** On the witness of `line_exists`, [§9.4.24](#9424-the-exterior-degree-of-the-physical-fock-highest-weight-line) uses the tensor highest weight `gaW`, the first-factor compact type at `lowK`, physical membership, and the bracket hypothesis of `line_deg` to place the tensor in a single exterior degree. The infinitesimal-unitarity hypothesis is part of the `line_deg` interface but is not used in that proof. [§9.4.25](#9425-when-the-casimir-puts-the-physical-highest-weight-line-in-the-dirac-kernel) uses the same witness and an extra Casimir premise for Dirac annihilation.

---

### 9.4.24 The exterior degree of the physical Fock highest-weight line

**Motivation.** The extremal tensor of [§9.4.23](#9423-the-prv-extremal-component-and-the-highest-weight-graph) has a specified compact highest weight and lies in the physical subspace of a tensor product with the full exterior algebra. To see which wedge degrees occur, sum the diagonal operators over the positive signature block. The sum acts by one scalar throughout the compact type in the first factor. In the physical Fock factor it counts occupied modes, since each physical mode has exactly one positive endpoint. The difference between the total weight and the first-factor scalar counts the wedge factors in each surviving coordinate. [Expository]

**Worked signatures.** Use one-based indices and signs $+$ and $-$ for the two Boolean values. Write $b_{ij}$ for a mode generator, $b_s$ for an ordered wedge and $b_\varnothing=1$. A physical mode $(i,j)$ contributes the weight $e_i-e_j$ in the standard coordinate vectors.

1. **Signature $(-,+)$.** The sole physical mode is $(2,1)$, and $1<2$ gives $\mathrm{sDeg}=1$. Take $M=W=\mathbb C u$, $\|u\|=1$, and $E_{ab}=\delta_{ab}I$ on all pairs. The commutator is zero, and the two terms on the right of the matrix-unit law are both $\delta_{bc}\delta_{ad}I$. The real diagonal operators and zero off-diagonals give the signed adjoint law. The one-dimensional $W$ is irreducible of highest weight $(1,1)$. The counts are $\rho_C=(0,0)$, $\rho_N=(1/2,-1/2)$ and $\rho_{\mathrm{Hol}}=(-1/2,1/2)$. With $\lambda=(1/2,3/2)$ one obtains $\mathrm{lowK}=(1,1)$ and $\mathrm{gaW}=(0,2)$. The vacuum tensor has weight $(1,1)$ and $u\otimes b_{21}$ has weight $(1,1)+(-1,1)=(0,2)$. There are no compact raising pairs, and each forbidden contraction kills $b_{21}$. The positive coordinate equation reads $2=1+1$. The only nonzero coefficient is $u$ at $\{(2,1)\}$, and using the two factors in $W$ and the degree-one subspace gives an explicit preimage.
2. **Signature $(-,+,+)$.** Use the same trace character on $\mathbb C u$. The counts give $\rho_C=(0,1/2,-1/2)$, $\rho_N=(1,-1/2,-1/2)$ and $\rho_{\mathrm{Hol}}=(-1,1/2,1/2)$. Set $\lambda=(0,2,1)$, giving $\mathrm{lowK}=(1,1,1)$ and $\mathrm{gaW}=(-1,2,2)$. Both physical modes $(2,1),(3,1)$ count toward $\mathrm{sDeg}=2$. Their double wedge has weight $(-2,1,1)$ and hence total weight $(-1,2,2)$. The positive sum at indices $2,3$ reads $4=2+2$. The sole compact raising operator replaces $(3,1)$ by the already occupied $(2,1)$, so it kills the wedge. Forbidden contractions vanish. The double wedge is nonzero, and the tensor of the two factors in the subspaces gives the degree-two preimage.

These two examples realize the full algebraic and inner-product premises below. The statement has no global number-field or automorphic parameter. To see what two surviving slots can look like, take $(-,+,-)$ and the local compact model with basis $u_1,u_3$, standard matrix units on the negative block and $E_{22}=0$. Then $\rho_C=\rho_N=(1/2,0,-1/2)$ and $\rho_{\mathrm{Hol}}=(-1/2,1,-1/2)$. At $\lambda=(1,0,0)$ the labels are $\mathrm{lowK}=(1,0,0)$ and $\mathrm{gaW}=(0,1,0)$. The singleton Fock weights $(-1,1,0)$ and $(0,1,-1)$ require first-factor weights $(1,0,0)$ and $(0,0,1)$, respectively. Thus $u_1\otimes b_{21}+u_3\otimes b_{23}$ has the desired diagonal weight. The compact raising operator $A_{13}$ gives $-u_1\otimes b_{23}$ on the first term and $u_1\otimes b_{23}$ on the second. Each slot contributes one at index $2$ and the first factor contributes zero there. Only $(2,1)$ has second index less than first, so $\mathrm{sDeg}=1$ even though both singleton slots occur. The zero extension to mixed pairs fails $[E_{12},E_{21}]=E_{11}-E_{22}$ on $u_1$. This last example models the compact coordinate calculation. [Expository]

**Definitions.** Take $n\ge0$ and any $\epsilon:\operatorname{Fin}n\to\{\mathrm{true},\mathrm{false}\}$. Let $P=\mathrm{plusIdx}(\epsilon)$ and $Q=\mathrm{minusIdx}(\epsilon)$ be the true and false indices. Put $B=\mathbb C^{\operatorname{Fin}n\times\operatorname{Fin}n}$, $\mathrm{Fock}(n)=\bigwedge B$ and $F_d=\bigwedge^d B\subseteq\mathrm{Fock}(n)$. The archive labels pairs by $\mathrm{finProdFinEquiv}$ in $\operatorname{Fin}(n^2)$. A basis index $s$ ranges over all finite subsets of that type. We write $b_s=\mathrm{fockBasis}(n)(s)$ using the transported order, and identify sets of pairs with their images under the equivalence.

Write $c^+_{ij}$ for exterior multiplication by $b_{ij}$ on the left and $c^-_{ij}$ for contraction by its coordinate functional. The signed Fock operator $S_{ab}=\mathrm{sgE}(\epsilon,c^+,c^-)_{ab}$ is
$$
S_{ab}=\begin{cases}
\sum_{j\in Q}c^+_{aj}c^-_{bj} & a,b\in P,\\
-\sum_{i\in P}c^+_{ib}c^-_{ia} & a,b\in Q,\\
0 & \epsilon_a\ne\epsilon_b .
\end{cases}
$$
The diagonal action $\mathrm{diagE}(\epsilon,\mathrm{eT}(E),\mathrm{cpT},\mathrm{cmT})$ is $A_{ab}=E_{ab}\otimes 1+1\otimes S_{ab}$. The index set $\mathrm{lfPhysModes}(\epsilon)$ is $P\times Q$ in pair notation. The subspace $\mathrm{physicalSubspace}(\epsilon)$ is the intersection of the kernels of $1\otimes c^-_{ij}$ over all forbidden modes $(i,j)\notin P\times Q$. Define $\mathrm{modeWt}(\epsilon,(i,j))=e_i-e_j$ on $P\times Q$ and zero elsewhere. Then $\mathrm{fockWt}(\epsilon,s)=\sum_{m\in s}\mathrm{modeWt}(\epsilon,m)$.

Let $b_s^\vee$ denote the dual basis functional. Write $x_s=\mathrm{tcoef}(b_s^\vee)(z)$ for the coefficient in $M$. On $u\otimes f$ the coefficient is $b_s^\vee(f)u$. Linearity and the basis expansion on the second factor give $z=\sum_s x_s\otimes b_s$. The map $\iota_W:W\hookrightarrow M$ denotes the subspace inclusion, so $\mathrm{tensFock}(W)$ is the range of $\mathrm{TensorProduct.map}(\iota_W,\mathrm{id}_{\mathrm{Fock}(n)})$.

At index $a$, $\rho_C(\epsilon)_a$ is half the number of same-sign indices after $a$ minus half the number before $a$. The tuple $\rho_N$ uses opposite signs in the same count. The coordinate $\rho_{\mathrm{Hol}}(\epsilon)_a$ is $|Q|/2$ for $a\in P$ and $-|P|/2$ for $a\in Q$. Use
$$
\begin{aligned}
\mathrm{lowK}(\epsilon,\lambda)&=\lambda+\rho_N(\epsilon)-\rho_C(\epsilon),\\
\mathrm{gaW}(\epsilon,\lambda)&=\lambda-\rho_C(\epsilon)+\rho_{\mathrm{Hol}}(\epsilon),\\
\mathrm{sDeg}(\epsilon)&=|\{(i,j)\in P\times Q:j<i\}|.
\end{aligned}
$$
The predicate $\mathrm{IsKHWVec}(\epsilon,A,\gamma,z)$ imposes $A_{aa}z=\gamma_a z$ for all $a$ and $A_{ab}z=0$ for all same-sign $a<b$. Real labels act through $\mathbb R\hookrightarrow\mathbb C$. These simultaneous kernel conditions define $\mathrm{khwSub}(\epsilon,A,\gamma)$. The archive's $\mathrm{lineSub}(\epsilon,E,\lambda,W)$ is $(\mathrm{khwSub}(\epsilon,A,\mathrm{gaW}(\epsilon,\lambda))\cap\mathrm{tensFock}(W))\cap\mathrm{physicalSubspace}(\epsilon)$.

**Lemma (physical Fock degree concentration).** For every $n,\epsilon$ as above, every real tuple $\lambda$, every complex inner-product space $M$, and every family $E_{ab}$ of complex-linear endomorphisms of $M$, assume $\mathrm{IsGlRep}(E)$ and $\mathrm{IsInfUnitary}(\epsilon,E)$. The former is the matrix-unit bracket $[E_{ab},E_{cd}]=\delta_{bc}E_{ad}-\delta_{da}E_{cb}$ for all $a,b,c,d$. The latter means
$$
\langle E_{ab}u,v\rangle=\operatorname{adjSign}(\epsilon,a,b)\langle u,E_{ba}v\rangle
\qquad (a,b\in\operatorname{Fin}n,\ u,v\in M),
$$
where the sign is $1$ for equal signs and $-1$ for opposite signs. Let $W\le M$ satisfy $\mathrm{IsKIrrHW}(\epsilon,E,\mathrm{lowK}(\epsilon,\lambda),W)$. Thus $W$ is finite-dimensional, is stable under every same-sign $E_{ab}$, and its only subspaces stable under all these operators are $0$ and $W$. It contains a nonzero $w$ satisfying $\mathrm{IsKHWVec}(\epsilon,E,\mathrm{lowK}(\epsilon,\lambda),w)$.

For every $z\in\mathrm{lineSub}(\epsilon,E,\lambda,W)$ and every basis index $s$, if $x_s\ne0$ then $s\subseteq\mathrm{lfPhysModes}(\epsilon)$ and $|s|=\mathrm{sDeg}(\epsilon)$. In particular, with $d=\mathrm{sDeg}(\epsilon)$ and $\iota_d:F_d\hookrightarrow\mathrm{Fock}(n)$, there exists $y\in W\otimes_{\mathbb C}F_d$ satisfying
$$
\mathrm{TensorProduct.map}(\iota_W,\iota_d)(y)=z .
$$
The range membership is the formal conclusion of `line_deg`, and the coordinate equality is its intermediate assertion. [Lean, read]

**Proof.** Coefficient extraction commutes with a linear map on the left. A linear map $T$ on the right changes $b_s^\vee$ to $b_s^\vee\circ T$. These identities follow on pure tensors and extend by linearity. In particular $z\in\mathrm{tensFock}(W)$ implies $x_s\in W$: extract the coordinate of a preimage with values in $W$ and then apply $\iota_W$.

For a mode $m$ put $N_m=c_m^+c_m^-$. If $m$ occurs at position $r$ in an ordered wedge, contraction deletes it with sign $(-1)^{r-1}$, and reinserting it at the front and reordering contributes the same sign. If $m$ is absent, contraction is zero. Therefore $N_m b_t=\mathbf 1_{m\in t}b_t$, which implies $b_s^\vee N_m=\mathbf 1_{m\in s}b_s^\vee$ on the basis. For a forbidden $m$, physical membership implies $(1\otimes c_m^-)z=0$ and hence $(1\otimes N_m)z=0$. Extracting the $s$ coordinate gives $\mathbf 1_{m\in s}x_s=0$. If $x_s\ne0$ this excludes every forbidden mode. Conversely, wedges supported on physical modes are killed by every forbidden contraction.

For $a\in P$, $S_{aa}$ sums $N_{(a,j)}$ over $Q$. For $a\in Q$, it is the negative sum of $N_{(i,a)}$ over $P$. Thus $S_{aa}b_t=\mathrm{fockWt}(\epsilon,t)_a b_t$ even if $t$ contains forbidden modes. Applying $b_s^\vee$ gives $b_s^\vee S_{aa}=\mathrm{fockWt}(\epsilon,s)_a b_s^\vee$. This proves the tensor coefficient identity for all $a,s,z$:
$$
\mathrm{tcoef}(b_s^\vee)(A_{aa}z)=E_{aa}x_s+\mathrm{fockWt}(\epsilon,s)_a\,x_s .
$$
Applying it to the highest diagonal equation gives, for each $a$,
$$
E_{aa}x_s=\big(\mathrm{gaW}(\epsilon,\lambda)_a-\mathrm{fockWt}(\epsilon,s)_a\big)x_s .
$$

Set $Z_+=\mathrm{zPlus}(\epsilon,E)=\sum_{a\in P}E_{aa}$ and $C_W=\sum_{a\in P}\mathrm{lowK}(\epsilon,\lambda)_a$. The matrix-unit bracket yields $[Z_+,E_{ab}]=(\mathbf 1_{a\in P}-\mathbf 1_{b\in P})E_{ab}$. This vanishes for every same-sign pair. Therefore $W\cap\ker(Z_+-C_W I)$ is compact-stable. It contains $w\ne0$, by the diagonal weight of $w$. Irreducibility forces this intersection to be $W$, so $Z_+x_s=C_Wx_s$ for every $s$.

Fix $s$ with $x_s\ne0$. Summing the coordinate equations over $P$ gives a second scalar for $Z_+x_s$. Using injectivity of scalar multiplication on the fixed nonzero vector $x_s$ equates the two complex scalars. Injectivity of $\mathbb R\hookrightarrow\mathbb C$ gives the real identity
$$
\sum_{a\in P}\mathrm{fockWt}(\epsilon,s)_a
=\sum_{a\in P}\big(\mathrm{gaW}(\epsilon,\lambda)_a-\mathrm{lowK}(\epsilon,\lambda)_a\big).
$$
For each $(i,j)\in s$, physical support gives $\sum_{a\in P}(e_i-e_j)_a=1$. Interchanging finite sums therefore evaluates the left side as $|s|$. The difference of labels on the right is $\rho_{\mathrm{Hol}}-\rho_N$. For $a\in P$, partition $Q$ into the indices before and after $a$. The difference $|Q|/2-\rho_N(\epsilon)_a$ is exactly the number of $j\in Q$ with $j<a$. The right side counts each pair in $\mathrm{sModes}(\epsilon)$ once. Here `sModes` is the set of physical pairs with second index less than first. The natural numbers $|s|$ and $d$ have equal real casts, and hence are equal.

Finally, $b_s$ is the image of the ordered $|s|$ mode vectors under the alternating wedge map $\iota_{\mathrm{multi}}$, which takes values in $F_{|s|}$. For $x_s\ne0$ use $|s|=d$ and tensor $x_s$ as an element of $W$ with $b_s$ as an element of $F_d$. For a zero coefficient take zero in $W\otimes F_d$. Summing gives a preimage whose image, by the pure-tensor rule and linearity, is $\sum_s x_s\otimes b_s=z$. [Lean, read]

**Zero and empty cases.** The assertion includes $z=0$, with zero preimage and vacuous implications for its coefficients. If $P$ or $Q$ is empty, the only physical set is $\varnothing$ and $d=0$. For $n=0$ the exterior algebra is $\mathbb C$ in degree zero, there are no weight conditions and every $z\in\mathrm{tensFock}(W)$ is physical and highest. For a single sign in positive rank the two labels coincide and the vacuum tensor's highest equations are those on $W$. With both signs present one can still have $d=0$ when all positive indices precede all negative indices.

**Failure tests.** In the full $(-,+)$ trace model, delete physical membership and take $u\otimes(b_{21}+b_{\{(1,1),(2,1)\}})$. The forbidden mode $(1,1)$ has zero weight, so both terms have total weight $(0,2)$ and there are no compact raising pairs. Contraction at $(1,1)$ leaves a nonzero multiple of $u\otimes b_{21}$. The two nonzero coefficients have degrees $1$ and $2$. Any vector in a single-degree range has zero coordinates outside that degree, by the wedge basis and the pure-tensor rule. This mixed tensor misses the claimed range.

For the second deletion, when both blocks are present, express the diagonal constraints by their traceless parts in each block, the total trace and the positive-block trace. These equations recover the individual diagonals by taking block averages. In the same trace model retain the traceless equations, total trace, compact raising and physical conditions, and omit the positive-block trace constraint. Then $u\otimes(1+b_{21})$ has degrees $0$ and $1$. Both terms have total trace $2$, and there are no traceless or raising equations for these singleton blocks. The positive diagonal $A_{22}$ has eigenvalues $1$ and $2$ on the two terms respectively. Keeping all original individual diagonal equations would imply the omitted sum again by addition. [Expository]

**Use in the archive.** The compact raising equations and infinitesimal unitarity are retained in the original interface. The concentration calculation uses the diagonal equations, physical support and the scalar action on $W$. Existence of a nonzero $z$ comes separately from `line_exists` under its own $\mathrm{StrictAnti}(\lambda)$, $\mathrm{IsGlRep}$ and $\mathrm{IsKIrrHW}$ assumptions via the PRV construction of [§9.4.23](#9423-the-prv-extremal-component-and-the-highest-weight-graph).

The derived action provides `IsGlRep` and `IsInfUnitary` to this call. On its common witness the first-factor type supplies `lowK`, the tensor equations supply `gaW`, and physical membership restricts every nonzero wedge coordinate to $P\times Q$. The direct call is in `lean/src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/GeneratedSubStable.lean:79–83`. It gets the witness from `line_exists`, uses `line_ker` separately with the Casimir hypothesis, and returns the range field from `line_deg` at line 191. `lean/src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/SupTrace.lean:87,206–215` uses that field through `gradT_range_ext` for the parity factor $(-1)^d$, then transports parity through `gradT_kLowSpan` and the separately supplied kernel identification. [§9.4.25](#9425-when-the-casimir-puts-the-physical-highest-weight-line-in-the-dirac-kernel) gives the separate proof of `line_ker` with the prescribed Casimir scalar on all of $W$. The kernel identification used in the parity transport, including reverse inclusion and exhaustion, and a quantitative spectral gap are [Open] in this reading. [Lean]

**Sources and reading level.** Archive A2, joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The calculation is local R3 at `lean/src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/SignedActionTensor.lean:20–52,64–118`, `lean/src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/CFPrimeB.lean:12–56,64–73,174–225`, `lean/src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemHighestWeightSubIff.lean:12–20,123–133` and `lean/src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/GsBasisPhys.lean:48–54,101–113`. The exterior basis also has a human proof in Keith Conrad, *Exterior Powers*, Theorem 4.2, pp. 11–12, for a free module with an ordered basis. [A2](../sources/SOURCES.md#a2) · [Conrad's notes](https://kconrad.math.uconn.edu/blurbs/linmultialg/extmod.pdf#page=11)

**Review.** Author-level local R3 for `line_deg` and the indicated production and parity bodies. The original examples and deletion tests passed 464 exact finite checks. Dedicated same-source and different-source proof reviews are pending. The review of the separate Dirac inclusion applies to §9.4.25.

[Source and review ledger](../sources/SOURCES.md#chapter-9-compact-pieri-weyl-model-and-physical-fock-degree) · [Contributions](../CONTRIBUTIONS.md#chapter-9-compact-pieri-weyl-model-and-physical-fock-degree)

---

### 9.4.25 When the Casimir puts the physical highest-weight line in the Dirac kernel

**Motivation.** The PRV construction in [§9.4.23](#9423-the-prv-extremal-component-and-the-highest-weight-graph) gives a physical highest-weight tensor. To use it in the Dirac trace, we need a second fact: the Dirac operator kills it. The square compares the ambient Casimir with a scalar computed from the tensor's compact weight. When the scalars agree, the tensor inner product converts the equation for the square into an equation for the operator itself. [Expository]

**Worked examples.** Use one-based indices and write $b_{ia}$ for a mode, with vacuum $1$.

1. **Rank two with nonzero Dirac action.** In signature $(-,+)$ take $M$ to consist of finite sums of $u_j$, $j\ge0$, with orthogonal squared norms $g_0=1$, $g_j=j(j+3)g_{j-1}$. Define
   $$
   \begin{aligned}
   E_{11}u_j&=(2+j)u_j,& E_{22}u_j&=-(2+j)u_j,\\
   E_{12}u_j&=u_{j+1},& E_{21}u_j&=-j(j+3)u_{j-1}.
   \end{aligned}
   $$
   The last term is zero at $j=0$. The diagonal commutators with $E_{12}$ have coefficients $1,-1$, those with $E_{21}$ have coefficients $-1,1$, and $[E_{12},E_{21}]u_j=((j+1)(j+4)-j(j+3))u_j=(4+2j)u_j$. The diagonals commute, which completes the matrix-unit check. The norm recursion gives $E_{12}^{\dagger}=-E_{21}$ as a pairing identity on $M$, and the real diagonals are symmetric. For $W=\mathbb C u_0$ and $\lambda=(3/2,-3/2)$, the shifts are $\rho_C=0$, $\rho_N=(1/2,-1/2)$ and $\rho_{\rm Hol}=(-1/2,1/2)$. The compact seed weight is $(2,-2)$ and the target weight is $(1,-1)$. The Casimir on $W$ is $8-4=4$, equal to $9/2-1/2$. The tensor $z=u_0\otimes b_{21}$ adds weight $(-1,1)$ to the seed, has no compact raising equations and is killed by every forbidden contraction. The compact Casimir at $z$ contributes $2$, and the holomorphic diagonal correction contributes $2$. Creation repeats the occupied mode, and the contraction term contains $E_{21}u_0=0$. To see that the operator acts elsewhere, set $x=u_0\otimes1$ and $y=u_1\otimes b_{21}$. Then $Dx=y$ and $Dy=4x$. The squared norms of $x,y$ are $1,4$, so $t(Dx,y)=t(x,Dy)=4$.
2. **Rank three with two occupied modes.** Take signature $(-,+,+)$, $M=W=\mathbb C u$ with $\|u\|=1$, and $E_{ab}=\delta_{ab}I$. The bracket has zero left side and equal right-hand terms. The real diagonals and zero off-diagonals satisfy the signed adjoint law. The seed has weight $(1,1,1)$. Here $\rho_C=(0,1/2,-1/2)$, $\rho_N=(1,-1/2,-1/2)$ and $\rho_{\rm Hol}=(-1,1/2,1/2)$. For $\lambda=(0,2,1)$ we get $\mathrm{lowK}=(1,1,1)$ and $\mathrm{gaW}=(-1,2,2)$. The tensor $z=u\otimes(b_{21}\wedge b_{31})$ adds weight $(-2,1,1)$. The sole compact raising operator replaces $(3,1)$ by the already occupied $(2,1)$, and forbidden contractions vanish. The ambient Casimir is $3I$ and $\mathrm{casVal}(\lambda)=5-2=3$. The compact Casimir at $z$ contributes $9$ and the diagonal correction contributes $-6$. Both Dirac terms vanish because every mixed matrix unit acts as zero.

Both examples realize the complete local representation hypotheses with the full exterior factor and a one-dimensional irreducible seed $W$. As an abstract illustration of the last positivity step, take the ordinary inner product on $\mathbb C^2$, $T=\begin{pmatrix}1&1\\1&1\end{pmatrix}$ and $v=(1,-1)$. Then $T$ is symmetric, $T^2=2T$, $T^2v=0$, and $\|Tv\|^2=\langle v,T^2v\rangle=0$. This third example concerns only the form and operator in that step. [Expository]

**Definitions.** Let $n\ge0$, $I=\operatorname{Fin}n$, $\epsilon:I\to\{\mathrm{true},\mathrm{false}\}$, and let $P,Q$ be the true and false sets of sizes $p,q$. Let $M$ be a complex inner-product space. Set $F=\mathrm{Fock}(n)=\bigwedge(\mathbb C^{I\times I})$ and $X=M\otimes_{\mathbb C}F$, with algebraic tensor product. On $X$ write $L_{ab}=E_{ab}\otimes1$, $P_{ia}=1\otimes c^+_{ia}$ and $Q_{ia}=1\otimes c^-_{ia}$ for the left action, exterior multiplication on the left by $b_{ia}$, and contraction by its coordinate functional, respectively. Products act right to left. Let
$$
S_{ab}=\begin{cases}
\sum_{j\in Q}P_{aj}Q_{bj}&a,b\in P,\\
-\sum_{i\in P}P_{ib}Q_{ia}&a,b\in Q,\\
0&\epsilon_a\ne\epsilon_b,
\end{cases}
\qquad A_{ab}=L_{ab}+S_{ab}.
$$
The archive's Dirac operator is $D=D_++D_-$, where
$$
D_+=\sum_{i\in P,\,a\in Q}L_{ai}P_{ia},\qquad
D_-=-\sum_{i\in P,\,a\in Q}L_{ia}Q_{ia}.
$$
For an operator family $B$, put $C_B=\sum_{a,b}B_{ab}B_{ba}$ and let $C_K(B)$ be the sum over equal signs. For real tuples use $u\cdot v=\sum_a u_av_a$, $\mathrm{nsq}(u)=u\cdot u$, and, in zero-based indices, $\rho_a=(n-1)/2-a$. The coordinate $\rho_{C,a}$ is half the number of same-sign indices after $a$ minus half the number before it. The tuple $\rho_N$ counts opposite signs in the same way. Put $r=\rho_{\rm Hol}$ with entries $q/2$ on $P$ and $-p/2$ on $Q$. Define
$$
\mathrm{lowK}=\lambda+\rho_N-\rho_C,\qquad
\gamma=\mathrm{gaW}=\lambda-\rho_C+r,\qquad
\mathrm{casVal}(\lambda)=\mathrm{nsq}(\lambda)-\mathrm{nsq}(\rho).
$$
The predicate $\mathrm{IsKHWVec}(\epsilon,B,\nu,v)$ means $B_{aa}v=\nu_av$ for every $a$ and $B_{ab}v=0$ for every same-sign $a<b$. The subspace $\mathrm{lineSub}(\epsilon,E,\lambda,W)$ of $X$ is the intersection of this highest-weight subspace for $(A,\gamma)$, the range $\mathrm{tensFock}(W)=\operatorname{im}(\iota_W\otimes1)$ for the inclusion $\iota_W:W\hookrightarrow M$, and $\mathrm{physicalSubspace}(\epsilon)=\bigcap_{(i,a)\notin P\times Q}\ker Q_{ia}$.

Write $b_s$ for the ordered wedge on a subset $s$ of the $n^2$ modes, with order transported from $\operatorname{Fin}(n^2)$, and $x_s(v)=(1\otimes b_s^\vee)v$ for its coefficient in $M$. The archive's `tform` is $t(v,v')=\sum_s\langle x_s(v),x_s(v')\rangle_M$, conjugate linear in the first argument. Real scalars on complex spaces act through their complex images.

**Lemma (physical highest-weight tensors in the Dirac kernel).** For every $n,\epsilon,M$ above, every real tuple $\lambda$ on $I$, and every family $E$ of complex-linear endomorphisms of $M$, assume the following.

1. $\mathrm{IsGlRep}(E)$ holds, meaning $[E_{ab},E_{cd}]=\delta_{bc}E_{ad}-\delta_{da}E_{cb}$ for all $a,b,c,d\in I$.
2. $\mathrm{IsInfUnitary}(\epsilon,E)$ holds, meaning $\langle E_{ab}u,v\rangle_M=\operatorname{adjSign}(\epsilon,a,b)\langle u,E_{ba}v\rangle_M$ for all $a,b\in I$ and $u,v\in M$. The sign is $1$ for equal signs and $-1$ otherwise.
3. The complex subspace $W\le M$ satisfies $\mathrm{IsKIrrHW}(\epsilon,E,\mathrm{lowK},W)$. It is finite dimensional and stable under every same-sign $E_{ab}$. Every subspace of $W$ stable under all these operators is $0$ or $W$. There is a nonzero $w\in W$ satisfying $\mathrm{IsKHWVec}(\epsilon,E,\mathrm{lowK},w)$.
4. For every $v\in W$, $C_Ev=\mathrm{casVal}(\lambda)v$, with the same $\lambda$ used in $\mathrm{lowK}$ and $\mathrm{gaW}$.

Then for every $z\in\mathrm{lineSub}(\epsilon,E,\lambda,W)$ one has $Dz=0$ in $X$. This is `TRGap.line_ker`. [Lean, read]

**Proof.** On pure tensors $L_{ab}L_{ba}$ applies $E_{ab}E_{ba}$ to the first factor and keeps the second. Summing and extending by linearity gives $C_L=C_E\otimes1$ (`ssh_casimir_eT`). Choose $y\in W\otimes F$ with $(\iota_W\otimes1)y=z$. Put $c=\mathrm{casVal}(\lambda)$. The scalar premise says $C_E\circ\iota_W=c\iota_W$, as maps out of $W$. Thus
$$
C_L z=(C_E\otimes1)(\iota_W\otimes1)y
=((C_E\circ\iota_W)\otimes1)y=c(\iota_W\otimes1)y=cz.
$$
Composition and scaling commute with the tensor map by the pure-tensor rule. This argument uses the whole scalar premise on $W$ because $y$ may have several independent first-factor coefficients.

The operators $L$ inherit the matrix-unit law. Lifted creations anticommute with one another, as do lifted contractions, and $Q_\alpha P_\beta+P_\beta Q_\alpha=\delta_{\alpha\beta}I$ for mode pairs $\alpha,\beta$. These are the canonical anticommutation relations, from exterior antisymmetry and the contraction rule $c^-_\alpha(b_\beta\wedge f)=\delta_{\alpha\beta}f-b_\beta\wedge c^-_\alpha f$. Operators on different factors commute. These are the three inputs to `two_D_sq`.

Put $U=\sum_{i\in P,\,a\in Q}L_{ia}L_{ai}$ and $B=\sum_{\epsilon_a=\epsilon_b}L_{ab}S_{ba}$. Within either mixed block the $L$'s commute, since the two Kronecker terms of their bracket vanish. Anticommutation then gives $D_+^2=D_-^2=0$. In the sum of the two mixed products the summand before the overall minus sign is
$$
[L_{ai},L_{jb}]P_{ia}Q_{jb}+\delta_{ij}\delta_{ab}L_{jb}L_{ai}.
$$
The bracket $\delta_{ij}L_{ab}-\delta_{ab}L_{ji}$ gives $B$ after taking the minus sign and summing. The contraction delta gives $-U$, so $D^2=B-U$. Reversing the mixed products $L_{ai}L_{ia}$ gives the correction $p\sum_{a\in Q}L_{aa}-q\sum_{i\in P}L_{ii}$, hence $C_L=C_K(L)+2U-2\sum_a r_a L_{aa}$. Expanding $C_K(A)$ gives $C_K(L)+2B+C_K(S)$. In $C_K(S)$, moving a contraction past a creation gives $p$ copies of the occupation sum from the positive block and $q$ from the negative block. The quartic sums have terms $P_{ix}P_{jy}Q_{jx}Q_{iy}$ and $P_{ix}P_{jy}Q_{iy}Q_{jx}$ over $i,j\in P$ and $x,y\in Q$. They cancel by anticommutation. Thus $C_K(S)=(p+q)\sum_{i\in P,\,a\in Q}P_{ia}Q_{ia}=2\sum_a r_a S_{aa}$. Substituting gives
$$
2D^2=-C_L+C_K(A)-2\sum_a r_a A_{aa}.
$$

To evaluate on a highest vector, use $[A_{ab},A_{ba}]=A_{aa}-A_{bb}$ for equal signs. The left-family bracket gives the $L$ part. For the $S$ part, anticommuting gives $[P_\alpha Q_\beta,P_\eta Q_\theta]=\delta_{\beta\eta}P_\alpha Q_\theta-\delta_{\theta\alpha}P_\eta Q_\beta$. For a positive pair $a,b$, summing gives the occupation at $a$ minus the occupation at $b$. For a negative pair, contraction and insertion interchange $a,b$ in the defining formula, giving the occupation at $b$ minus that at $a$, which is again $S_{aa}-S_{bb}$. The diagonal terms of $C_K(A)z$ give $\sum_a\gamma_a^2 z$. For same-sign $a<b$ the term $A_{ba}A_{ab}z$ vanishes, and commuting the other product gives $A_{ab}A_{ba}z=(\gamma_a-\gamma_b)z$. These differences sum to $2\rho_C\cdot\gamma$. The resulting coefficient in $2D^2z$ is
$$
\mathrm{nsq}(\gamma+\rho_C)-\mathrm{nsq}(\rho_C)-2r\cdot\gamma-c.
$$
Each block's $\rho_C$ entries sum to zero by pair cancellation, so $\rho_C\cdot r=0$. Listing $P$ then $Q$, in their original internal order, lists $\rho_C+r$ in the order of $\rho$. At zero-based block position $k$, its entry is $(p-1)/2-k+q/2$ on $P$ and $(q-1)/2-k-p/2$ on $Q$. These equal the corresponding $\rho$ entries at positions $k$ and $p+k$. Consequently $\mathrm{nsq}(\rho)=\mathrm{nsq}(\rho_C)+\mathrm{nsq}(r)$. With $\gamma=\delta+r$, expansion gives the coefficient of `two_D_sq_khw`:
$$
2D^2z=\big(\mathrm{nsq}(\delta+\rho_C)-\mathrm{nsq}(\rho)-c\big)z.
$$
In `line_ker`, $\delta=\lambda-\rho_C$. The two compact shifts cancel pointwise and $c$ is exactly $\mathrm{nsq}(\lambda)-\mathrm{nsq}(\rho)$. The real difference and its complex image are zero. Invertibility of $2$ gives $D(Dz)=0$.

On the tensor form the signed adjoint law for $L$ holds coefficient by coefficient. Inserting a mode at position $k$ yields the same sign $(-1)^{k-1}$ as deleting it at that position, so creation and contraction are adjoint in the wedge basis. Expanding the coefficient sums gives $t(P_{ia}v,v')=t(v,Q_{ia}v')$. Moving $L_{ai}$ across the form contributes $-L_{ia}$ because $i,a$ have opposite signs. The right-factor operator $Q_{ia}$ commutes with $L_{ia}$, so moving both factors and summing gives $t(D_+v,v')=t(v,D_-v')$. Hermitian symmetry gives the reverse relation, and adding yields $t(Dv,v')=t(v,Dv')$ (`tform_D`).

The real part of $t(v,v)$ is $\sum_s\|x_s(v)\|^2$. If it vanishes then every coefficient is zero and the basis expansion $v=\sum_s x_s(v)\otimes b_s$ gives $v=0$. This is `tform_self_re_pos`. It follows that $t(Dz,Dz)=t(z,D(Dz))=0$ implies $Dz=0$. The entire proof takes place on the algebraic tensor domain. [Lean, read]

**Failure tests.** Let $N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$ on $\mathbb C^2$. For the ordinary positive form one has $N^2e_2=0$ and $Ne_2=e_1$. The two symmetry pairings $\langle Ne_2,e_1\rangle$ and $\langle e_2,Ne_1\rangle$ are $1,0$. With $G=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ and the Hermitian form $t_G(x,y)=\overline{x}^{\,t}Gy$, both $GN$ and $N^\dagger G$ are $\operatorname{diag}(0,1)$. Thus symmetry holds for $t_G$, while $e_1$ is nonzero and isotropic. These two examples isolate symmetry and positivity in the final inference. In the rank-two representation one can also test the scalar premise: use $W'=\mathbb C u_1$, $\lambda'=(5/2,-5/2)$ and $z'=u_1\otimes b_{21}$. The seed and tensor weights are $(3,-3)$ and $(2,-2)$. The compact and physical equations still hold, but the actual Casimir is $18-4-10=4$ and the required value is $12$. Directly $Dz'=4u_0\otimes1$. [Expository]

**Scope and consumers.** The proof takes the highest-weight and tensor-range components of line membership. The original interface retains physical membership and compact irreducibility. Zero tensors are included. If a sign block is empty, both Dirac sums are empty, including in rank zero. The nonzero witness is supplied separately by `line_exists` under $\mathrm{StrictAnti}(\lambda)$, the bracket and compact irreducibility. The existence proof is in §9.4.23. The degree range comes separately from `line_deg` in [§9.4.24](#9424-the-exterior-degree-of-the-physical-fock-highest-weight-line) (`TraceGap/SignedActionTensor.lean:70–118`). The Dirac inclusion uses `lineSub` and the Casimir condition. The degree range serves the parity calculation in the later supertrace.

In `GeneratedSubStable.lean:50–83` the ambient $M$ is a derived domain $D_0\le H$ of a unitary representation on a complete $H$. The derived action supplies the bracket and infinitesimal unitarity. The calls `line_exists hanti hE hV`, `line_ker hE hU hV hc hzL` and `line_deg hE hU hV hzL` use the same $V,\lambda$ and witness. The Dirac equation, $V\le\mathrm{genSub}(E,V)$ and physical membership give
$$
z\in KK=\ker D\cap\mathrm{tensFock}(\mathrm{genSub}(E,V))\cap\mathrm{physicalSubspace}(\epsilon).
$$
Compact stability puts the lowering span of $z$ in $KK$. The reverse inclusion in `ker_D_eq_kLowSpan` uses `lowestKType_casimir_cone`, `casimir_scalar_on_generated`, `khw_lowK_mem`, `highestWeight_uniqueness` and finite-layer exhaustion via `genSub_eq_iSup_layer`. The producer also takes group stability of $V$, integrality of $\lambda_a-(n-1)/2$, $\mathrm{StrictAnti}(\lambda)$, $\mathrm{GapAtLeast}(\epsilon,\lambda,h)$, $\mathrm{thrStar}(\epsilon)<h$ and both sign blocks nonempty. At line 191 the archive returns equality with the lowering span and its compact irreducibility. [Lean] The reverse inclusion and full kernel classification remain [Open] in this reading.

In `SupTrace.lean:75–87,195–215` the domain is the smooth one, and `arb_datum` and `casOnSmooth_of_isDS` supply $V$ and its scalar. The equality puts $KK$ in the finite trace layer $Y_0$ and transports parity from the degree field to all of $KK$. The call to `str_YY` takes the layer inclusion, parity equation and scalar on the generated module. `WKTensFockGenSub.lean:119` takes kernel equality and irreducibility. [Lean]

A uniform lower bound for $D^2$ on the orthogonal complement of the kernel would need control of all remaining compact weights and a uniform bound on their positive square scalars. The related `dirac_sharp` uses `Gap3` and `kernel_lemma` to exclude specified nonempty noncompact shifts by a negative square scalar. The estimate `casimir_gap_at_noncompact_weight` bounds the compact Casimir of the generated first factor under its own weight-gap premises. For a Dirac bound one still needs control of the diagonal tensor Casimir with the $r$ correction and an estimate or decomposition covering the complement. A Hilbert-space spectral statement also needs a closed realization and domain control. These are [Open] boundaries of this reading.

**Classical context.** Proposition 3.1 of Parthasarathy's 1972 article computes the square on equivariant twisted spinors over $G/K$ as a negative ambient Casimir plus a highest-weight scalar. The signed exterior model and its normalization here come from A2. [Paper] [Parthasarathy 1972, pp. 13–14](https://www.math.utah.edu/~ptrapa/math-library/parthasarathy-dirac-operator.pdf#page=14)

The reading is pinned to A2 SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Under `lean/src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/` see `TraceGap/SignedActionTensor.lean:20–28,120–153`, `TensorRepresentations/CARUnit.lean:179–274`, `TensorRepresentations/CsqDdPt.lean:10–208` and `DiscreteSeriesExistence/SchSharpA.lean:13–138,200–204`. [A2](../sources/SOURCES.md#a2) · [Reading record](../sources/SOURCES.md#chapter-9-prv-extremal-component-and-dirac-kernel)

**How the degree proofs use these results.** [§9.4.26](#9426-recovering-the-formal-degree-constant-from-a-translation-ray) applies `thmFD` in `fdc_cd` with the recurrence supplied by `fdc_step` and with the lowest-type coefficient data supplied by `anyF`. The recurrence calls `fdeg_ratio_V` on the compact-dual Haar. The coefficient construction uses `equiv_sigLam_of_isDS`, and the choice of degree uses `isDS_props_of_gap`. Both go through `casOnDatum_of_isDS` and `casimir_eq_casVal_of_no`. The latter calls `lowFock_exists` at the original parameter, consuming the §9.4.23 tensor-range membership, nonvanishing and highest-weight equations to establish its own scalar Casimir. Its physical membership field is discarded. [Lean] (`FormalDegree/FdCons.lean:39–52`, `FormalDegree/FdConsA.lean:94–110,128–141`, `DiscreteSeriesExistence/RangeDatumEmbedding.lean:95–104`, `EquivSigLamOfIsDS.lean:32–54,65–83`, `CFPrime.lean:81–89`.)

In [§9.4.28](#9428-how-the-tensor-sandwich-determines-a-one-step-formal-degree-ratio), `fdeg_ratio_V` obtains the model ratio through `swC_main` and `cc_gk`. Inside `cc_gk` the two model scalars come from `datumV_casimir` on the smooth right-regular datum. The tensor occurrence starts with compact Pieri in [§9.4.21](#9421-compact-pieri-branching-and-the-tensor-step). The embedding, partial traces and Schur equality give the model ratio and eigenspace description. The two calls to `equiv_sigLam_of_isDS` in `swC_main` consume the §9.4.23 witness indirectly through the scalar route above, when transporting the numerical ratio to the caller's representations. The §9.4.25 inclusion `line_ker` is consumed by `ker_D_eq_kLowSpan` in the separate `supTrace` route. The cited degree-limit and tensor-ratio handoffs take neither that kernel equality nor the `line_ker` equation as an input. [Lean] (`TensorRepresentations/Sandwich.lean:17–26`, `SandwichA.lean:157–186`, `CcARatioZero.lean:108–141`, `OccBLowKShiftF.lean:72–89`, `DiscreteSeriesExistence/EqZeroOfDatumEmbeddingEqZero.lean:158–185`, `TraceGap/GeneratedSubStable.lean:79–81`, `SupTrace.lean:75–87,195–215`.)

**Review and scope.** The local proof reading is author-level R3. Same-source initial review R083 upheld the signed square, weight cancellation and kernel inclusion on the algebraic domain. Different-source review of this section is pending. [Source ledger](../sources/SOURCES.md#chapter-9-prv-extremal-component-and-dirac-kernel)

---

### 9.4.26 Recovering the formal-degree constant from a translation ray

A ratio of two discrete-series degrees cancels their common Haar constant. In the size estimates of Chapter 9 the field `D.dsig` enters on its own. Its compact-dual normalization fixes the absolute scale of the Vandermonde factor used there. The archive recovers the constant by translating the Harish–Chandra parameter away from the root walls. On this ray, the compact-type dimension has a computable leading term, and a rescaling of the noncompact coordinates makes two coefficient estimates meet at the same Gaussian mass.

**First example.** Let the ordered signature be $(+,-)$ and take $\lambda=(101/2,1/2)$. Its sole gap is $50$, and translation gives $\lambda_t=(101/2+t,1/2)$. The lowest compact type is one-dimensional, of weight $(51+t,0)$. The exponential of the $2$ by $2$ off-diagonal Hermitian matrix with entries $z,\bar z$ has both diagonal entries equal to $\cosh r$, where $r=|z|$. Compact conjugation preserves $r$. The one-dimensional lowest-type compression thus has self-coefficient $(\cosh r)^{-(51+t)}$ by the principal-minor formula below. On the compact-dual Haar, the angular measures have mass one after multiplying the plane polar element $2\pi r\,dr$ by the Jacobian $\sinh(2r)/(2r)$ and the prefactor $1/\pi$. The squared coefficient integral is
$$
\int_0^\infty (\cosh r)^{-2(51+t)}\sinh(2r)\,dr
=\int_1^\infty u^{-51-t}\,du=\frac1{50+t},
\qquad u=\cosh^2 r.
$$
Schur orthogonality gives degree $50+t$. In particular $t/(50+t)\to1$. In the general proof the limit comes from the plane Gaussian of mass $\pi$ and the factor $1/\pi$. Here $\lambda_i-1/2$ is integral, and $h=50>\max\{3,32+8\sqrt2\}+1$ since $\sqrt 2<3/2$. The Vandermonde is $50+t$, the denominator $F_2$ is $1$, and the single step $e_0$ multiplies the degree by $(51+t)/(50+t)$. The lowest type is the torus character $(u,v)\mapsto u^{51+t}$, and the archived compressed family is available at every $t$ by the supplies described below. [Expository]

**Definitions.** Fix a sign pattern $\varepsilon$ on $0,\ldots,n-1$, with $p$ positive and $q$ negative entries, both at least one. Put $m=pq$, $q_0=\min(p,q)$ and $F_j=\prod_{i=0}^{j-1}i!$. Let $\mathcal C$ and $\mathcal N$ be the pairs $i<j$ of equal and unequal signs respectively, so $|\mathcal N|=m$. The archive's `PCoord` stores an unequal-sign pair in reverse order. We denote its coordinate by $z_{ij}$, and the Hermitian matrix $P(z)=\mathrm{pmat}(z)$ has that entry at $(j,i)$ and its conjugate at $(i,j)$, with all other entries zero. The real coordinate dimension is $2m$. For $G=U(\varepsilon)$, the group preserving the diagonal Hermitian form with signs $\varepsilon$, write the polar decomposition as $k\exp P(z)$, let $dk$ be probability Haar on $K=U(p)\times U(q)$, and give each complex coordinate ordinary plane Lebesgue measure. The compact-dual Haar $\mu_{\rm CD}$ on the full group is
$$
d\mu_{\rm CD}=c_{p,q}J(z)\,dz\,dk,\qquad
c_{p,q}=\frac{F_n}{\pi^m F_p F_q}.
$$
Here $J$ is the product over $i<j$ of $\operatorname{sinhc}$ of the eigenvalue differences of $P(z)$, with $\operatorname{sinhc}(0)=1$. The polar measure and its identification with the matched compact-dual density are measure inputs. [Lean] A2, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PmatIsHermitian.lean:19–25,40–43,75–92`, `HaarMirror.lean:14–42` and `HaarVolumes/OmegaDensityUnique.lean:298–337` under the same directory.

An archive Harish–Chandra parameter is strictly decreasing and satisfies $\lambda_i-(n-1)/2\in\mathbb Z$. Write $\rho_A$ for the half sum of the positive roots in a set $A$. Fix such a $\lambda$ with $|\lambda_i-\lambda_j|\ge h$ for every unequal-sign pair and
$$
h>1+\max\{npq+1,16nq_0+8\sqrt{2q_0}\}=\mathrm{thrStar}(\varepsilon)+1.
$$
Define $D_i=n-1-i$, $\lambda_t=\lambda+tD$ for $t\in\mathbb N$, and $V(\lambda)=\prod_{i<j}(\lambda_i-\lambda_j)$. The lowest compact weight is $\mathrm{lowK}_\varepsilon(\lambda)=\lambda+\rho_{\mathcal N}-\rho_{\mathcal C}$, where the two half sums are over $\mathcal N$ and $\mathcal C$. At each $t$ give an archive compact type $T_t$ at $\mathrm{lowK}_\varepsilon(\lambda_t)$. Its underlying space is finite-dimensional and complex, with a continuous irreducible unitary action of $K$, the complex-linear differential of that action, and a unit vector $w_t$ of the specified diagonal weight killed by the compact positive-root operators. Put $N_t=\dim_\mathbb C T_t$.

For a parameter vector $\mu$ put $\Phi_\mu(z)=\mathrm{Ph}(\mu,P(z))$. It is the sum for $1\le i\le n-1$ of $(\mu_{i-1}-\mu_i+1)\log\Delta_i(\exp P(z))$, where $\Delta_i$ is the leading $i$ by $i$ principal determinant. These determinants are positive because $\exp P(z)$ is positive definite. The operator $\mathcal F_t(z)$, called `fF` in the archive, is $N_t$ times the $dk$-average of the projector on $T_t(k)w_t$ weighted by $\exp[-\mathrm{Ph}(\lambda_t,k^{-1}P(z)k)]$. Write $a_t(z)=\langle w_t,\mathcal F_t(z)w_t\rangle$, with the inner product linear in the second slot. Set
$$
Q(y)=\sum_{(i,j)\in\mathcal N}(j-i)|y_{ij}|^2,\qquad
M=\prod_{(i,j)\in\mathcal N}(j-i),\qquad
\Pi=\frac{\pi^m}{M}.
$$
These are the quadratic form `Qf 0`, the noncompact slope product, and `PiW ε 0`, respectively. The zero in `Qf 0` labels a quadratic form. [Lean, read] A2, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdDefs.lean:15–19`, `PmatIsHermitian.lean:45–71,94–110` and `FdConst.lean:17–52` under the same directory.

**Theorem (conditional local calibration).** Let $d$ be a real function on all real parameter vectors. Assume, for every archive parameter $\mu$ and coordinate $s$,
$$
d(\mu+e_s)=d(\mu)\prod_{j\ne s}\frac{\mu_s+1-\mu_j}{\mu_s-\mu_j}
$$
whenever both endpoints have gap at least $h$ and the target is strictly decreasing. For all natural $t$ give complex Hilbert spaces $H_t$, matrix-to-operator maps $\sigma_t$ into bounded complex-linear operators, and continuous linear maps $j_t:T_t\to H_t$. Impose the following three conditions on an eventual tail of $t$.

1. `FData` holds. The restriction of $\sigma_t$ to the group is a strongly continuous unitary representation, $j_t$ is an isometric $K$-intertwiner, and $j_t^\dagger\sigma_t(\exp P(z))j_t=\mathcal F_t(z)$ for every $z$.
2. There are a complex inner-product space $H'_t$, a matrix-to-operator map $\sigma'_t$ into bounded complex-linear operators whose group restriction is a strongly continuous unitary representation, and a unit vector $w'_t$ in its smooth derived domain of compact highest weight $\mathrm{lowK}_\varepsilon(\lambda_t)$ and Casimir eigenvalue $\mathrm{casVal}(\lambda_t)$. Its self-coefficient on $\exp P(z)$ equals $a_t(z)$ for every $z$. This is the archive's `IsHWSmooth` witness. Assume the uniform tangent pairing estimate stated in the lower-bound proof, with $\mathrm{casVal}(\mu)=\sum_i\mu_i^2-\sum_i\rho_i^2$ and $\rho=\rho_{\mathcal C}+\rho_{\mathcal N}$.
3. `IsFdeg` holds for $\sigma_t$ on $\mu_{\rm CD}$ with degree $d(\lambda_t)$. For $d_t=d(\lambda_t)$ this means $d_t>0$ and for every $v,w,v',w'\in H_t$ the product in the integral below is integrable and satisfies
   $$
   \int_G \langle w,\sigma_t(g)v\rangle\overline{\langle w',\sigma_t(g)v'\rangle}\,d\mu_{\rm CD}(g)
   =\frac{\langle v',v\rangle\langle w,w'\rangle}{d_t}.
   $$

Then $d(\lambda_t)/V(\lambda_t)=d(\lambda)/V(\lambda)>0$ for every $t$, and
$$
\lim_{t\to\infty}\frac{t^mN_t}{d(\lambda_t)}
=c_{p,q}\Pi,\qquad
d(\lambda)=\frac{V(\lambda)}{F_n}=\mathrm{fdegHC}(\lambda).
$$
[Lean, read] A2, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/ThmFD.lean:21–103`.

**Proof of the translation assertion.** On the ray the $i,j$ gap increases by $(j-i)t$. More generally, adding any weakly decreasing vector $c$ of nonnegative integers maintains the order and shifted integrality and increases each ordered gap by $c_i-c_j\ge0$. Induct on $\sum_i c_i$ to reach $\lambda+c$ by legal unit steps. For a positive sum, let $s$ be the last index with $c_s>0$. Subtracting one there preserves weak decrease, since every entry to its right is zero and every entry to its left was at least $c_s$. The recurrence applies from this predecessor to $\lambda+c$. Each root factor incident to $s$ changes by the corresponding factor in the recurrence, including when $s$ is the second index, since negating both differences preserves their ratio. All other factors cancel. Both Vandermondes are positive, so the quotient by Vandermonde is invariant. Take $c=tD$. The Schur degree is positive at some index in the tail, so the constant quotient transports positivity to every index, including $0$. [Lean, read] A2, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdStep.lean:14–154` and `ProdSubLtEqFactorial.lean:88–158` under the same directory.

**Lemma (rescaled integral bounds).** Use nonnegative integrals, allowing $+\infty$, and set $s_t=t^{-1/2}$ for $t\ge1$. Then
$$
\begin{aligned}
\Pi
&\le \liminf_{t\to\infty} t^m\int |a_t(z)|^2J(z)\,dz,\\
\limsup_{t\to\infty}t^m\int e^{-2\Phi_{\lambda_t}(z)}J(z)\,dz
&\le\Pi.
\end{aligned}
$$

**Proof of the lower bound.** The `TangentPairingStatement` fixes $n,\varepsilon$, a real direction vector $D$, an initial compact weight $\Lambda_0$ and a real radius $R$ first. It gives a constant $C$ uniform in real $t\ge1$, the inner-product space, the representation and parameter and the smooth highest vector of compact weight $tD+\Lambda_0$, and every Lie-algebra direction $Y$ of squared Frobenius norm at most $R^2$. The self-coefficient on $\exp(s_tY)$, multiplied by $\exp(-\sqrt t\operatorname{tr}(\operatorname{diag}(D)Y))$, differs from $\exp(-\mathrm{qForm}(\varepsilon,D,Y)/2)$ by at most $C/\sqrt t$.

Take $\Lambda_0=\mathrm{lowK}_\varepsilon(\lambda)$ and $Y=P(y)$, with $R=\|P(y)\|_F^2+1$ for each fixed $y$. The matrix is Hermitian and anticommutes with the signature matrix, so it is a permitted Lie-algebra direction. Its diagonal vanishes, eliminating the phase. The quadratic form is $-\operatorname{tr}(\operatorname{diag}(D)[Y,\mathrm{partNM}(\varepsilon,D,Y)])$. The projection `partNM` keeps only the upper entry of each unequal-sign pair of $Y$. In the trace the product of lower and upper entries contributes $(D_i-D_j)|y_{ij}|^2=(j-i)|y_{ij}|^2$ once. Thus the coefficient agreement gives $a_t(s_ty)\to e^{-Q(y)/2}$ for every $y$ and $|a_t(s_ty)|^2\to e^{-Q(y)}$.

Each $a_t$ is continuous because the compact-average integrand is jointly continuous and is uniformly continuous on a compact neighborhood of a given $z$ times $K$. The real dilation $z=s_ty$ has determinant $s_t^{2m}=t^{-m}$. Every Jacobian factor is at least one, by $\sinh x\ge x$ for $x\ge0$ and evenness of $\operatorname{sinhc}$. Fatou's lemma then yields
$$
\int e^{-Q(y)}\,dy\le\liminf_t\int |a_t(s_ty)|^2\,dy
\le\liminf_t t^m\int |a_t(z)|^2J(z)\,dz.
$$
For $b=j-i>0$ the plane integral is $2\pi\int_0^\infty r e^{-br^2}\,dr=\pi/b$. Tonelli on the finite product gives $\int e^{-Q(y)}\,dy=\Pi$. [Lean, read] A2, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdPointwise.lean:16–169`, `FdLower.lean:18–72`, `FdLowerA.lean:17–100` and `FdScale.lean:14–33` under the same directory.

**Proof of the upper bound.** Write $k_0=\sqrt{2q_0}$ and $r(z)=\|P(z)\|_F$. To obtain the potential estimates, let $A$ be the first $i$ coordinate indices and write $P(z)=U\operatorname{diag}(\xi)U^\dagger$. Cauchy–Binet gives
$$
\Delta_i(e^{uP(z)})=\sum_{|S|=i} w_S e^{u y_S},\qquad
w_S=|\det U_{A,S}|^2,\qquad y_S=\sum_{j\in S}\xi_j.
$$
The weights sum to one by setting $u=0$. Define $P_{AA}$ to be the leading compression of $P=P(z)$. Comparing coefficients in the identical Cauchy–Binet expansion of $\det(I_A+uP_{AA})$ gives $\sum_S w_S y_S=\operatorname{tr}(P_{AA})=0$. The coefficient of $u^2$ is $\sum_S w_S\sum_{j<k\in S}\xi_j\xi_k=-\operatorname{tr}(P_{AA}^2)/2$. The linear coefficient for the same expansion with $P^2$ gives $\sum_S w_S\sum_{j\in S}\xi_j^2=\operatorname{tr}((P^2)_{AA})$. Hence the second moment is
$$
V_i=\sum_S w_S y_S^2=\operatorname{tr}((P^2)_{AA})-\operatorname{tr}(P_{AA}^2)
=\sum_{b<i\le a}|P_{ab}|^2.
$$
After grouping the signs, $P$ has off-diagonal blocks $B,B^\dagger$. Its nonzero eigenvalues are the positive and negative singular values of $B$, as is seen by applying it to the paired singular vectors. There are at most $q_0$ positive eigenvalues and their squares sum to $r(z)^2/2$. Therefore $|y_S|\le k_0r(z)/2$ for every $S$ by Cauchy–Schwarz.

The inequality $e^x\ge 1+x$ proves $\log\Delta_i(e^P)\ge0$. The log of the weighted exponential sum is convex as a function of $u$, since its second derivative is the variance under the weights proportional to $w_S e^{uy_S}$. Its value at zero is zero. This proves $\Phi_0(uz)\ge u\Phi_0(z)$ for $u\ge1$. For the local inequality assume $k_0r(z)\le e\le 1$. Taylor's formula with integral remainder gives $e^x\ge1+x+(1-e/2)x^2/2$ for $|x|\le e/2$, since $e^{vx}\ge1-e/2$ for $0\le v\le1$. Put $u_0=(1-e/2)V_i/2\le e^2/8$. Then
$$
\log\Delta_i(e^P)\ge \log(1+u_0)\ge u_0(1-u_0/2)
\ge (1-e)V_i/2.
$$
The middle inequality follows by integrating $1/(1+s)\ge 1-s$ on $[0,u_0]$. The last uses $e^2/16\le e/16$, so $(1-e/2)(1-e^2/16)\ge1-e/2-e/16\ge1-e$. Summing the $V_i$ counts each unequal-sign root $j-i$ times. This yields $2\Phi_0(z)\ge(1-e)Q(z)$, while $\Phi_\lambda\ge0$ follows from the nonnegative log determinants and positive adjacent-gap coefficients. The archive uses the same weighted moments with a cubic remainder bound. [Lean, read] A2, `EigenvectorUnitaryMulStar.lean:66–165`, `FiPmatEqFiOneSmulPmat.lean:18–73`, `LseConvexOn.lean:11–143`, `PSpecB.lean:272–318` and `SCoefGeTwoOfHc.lean:34–141,191–199` under `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/`.

If $k_0r(z)\le1/2$, then $Q(z)\ge r(z)^2/2$ gives $\Phi_0(z)\ge r(z)^2/8$. If $k_0r(z)>1/2$, apply the small-ball bound at $z/(2k_0r(z))$ and the scaling inequality. Together they give
$$
\Phi_0(z)\ge\frac1{16}\min\{r(z)^2,r(z)/k_0\}.
$$
The adjacent-gap coefficients give $\Phi_{\lambda_t}=\Phi_\lambda+t\Phi_0$. For each real $x$, $\operatorname{sinhc}(x)=\int_0^1\cosh(ux)\,du\le e^{|x|}$. Each eigenvalue occurs in $n-1$ pairwise differences, so the exponent is bounded by $(n-1)\sum_i|\xi_i|\le(n-1)k_0r(z)$ by the paired singular values above. This gives $J(z)\le\exp((n-1)k_0r(z))$. For fixed $y$, eventually $s_t\rho_P(y)\le1$. The local quadratic estimate and $ts_t^2=1$ thus bound $e^{-2\Phi_{\lambda_t}(s_ty)}J(s_ty)$ above by
$$
\exp\!\bigl(-(1-s_t\rho_P(y))Q(y)+(n-1)k_0s_tr(y)\bigr),
$$
whose limit is $e^{-Q(y)}$.

For a uniform majorant on the tail choose $T=16nq_0+1$, $X=\sqrt T$ and $a=X/k_0$. With $r=r(y)$ and $t\ge T$, the global bound gives
$$
2\Phi_{\lambda_t}(s_ty)\ge\tfrac18\min\{r^2,\sqrt t\,r/k_0\}
\ge \frac{ar}{8}-\frac{a^2}{32}.
$$
The last step uses $(r-a/2)^2\ge0$ for the first term and $\sqrt t\ge X$ for the second. Combining with the Jacobian bound and $s_t\le1/X$ gives an integrand at most $e^{a^2/32}e^{-br}$, where
$$
b=\frac{X}{8k_0}-\frac{(n-1)k_0}{X}=\frac{16q_0+1}{8Xk_0}>0.
$$
Each $|y_{ij}|\le r$, so $e^{-br}\le\prod_{\mathcal N}e^{-b|y_{ij}|/(m+1)}$. The product has finite integral since $\int_{\mathbb C}e^{-c|y|}\,dy=2\pi/c^2$ for $c>0$. The rescaled potential integrands are continuous and nonnegative. The majorant permits reverse Fatou on the shifted sequence starting at $T$. Indeed the integral of a tail supremum dominates the supremum of the tail integrals, and the decreasing tail suprema converge under the integral by domination. The pointwise upper limit, the Gaussian mass, and the same change of variables prove the second inequality. [Lean, read] A2, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdUpper.lean:22–136`, `FdUpperA.lean:14–77`, `FdUpperB.lean:17–206`, `FdCons.lean:14–32` and `HsEighthLeOfSmall.lean:27–93` under the same directory. The continuity and conjugation invariance of the polar Jacobian are used at their cited interfaces.

**Proof of the squeeze.** Put $S_t=t^mN_t/d(\lambda_t)$. The two finite-parameter Schur estimates give, eventually,
$$
c_{p,q}\,t^m\int |a_t(z)|^2 J(z)\,dz
\le S_t\le c_{p,q}\,t^m\int e^{-2\Phi_{\lambda_t}(z)}J(z)\,dz.
$$
To see the factors, sum the group Schur identity over the $N_t^2$ matrix entries on the embedded compact type. In polar coordinates the compact factor is unitary on the compression and drops from its Hilbert–Schmidt norm. This gives $N_t^2/d(\lambda_t)=c_{p,q}\int\|\mathcal F_t(z)\|_{\rm HS}^2J(z)\,dz$. For the rotated vector $v_k=T_t(k)w_t$, compact Schur gives $N_t\int|\langle v_k,v\rangle|^2dk=\|v\|^2$. Apply Cauchy–Schwarz to the product of $\langle u,v_k\rangle$ and $e^{-\mathrm{Ph}(\lambda_t,k^{-1}P(z)k)}\langle v_k,v\rangle$ in the compact average. Taking the supremum over unit $u$ and summing over an orthonormal basis of $v$ bounds the Hilbert–Schmidt square above by $N_t$ times the compact average of the squared potential factor. For the lower bound apply $|\langle v_k,\mathcal F_t(z)v_k\rangle|^2\le\|\mathcal F_t(z)v_k\|^2$, then average and use compact Schur to get $\|\mathcal F_t(z)\|_{\rm HS}^2/N_t$ on the right. Compact conjugation preserves $J(z)\,dz$ in both estimates. Equivariance moves the rotated vector back to $w_t$ in the lower integral. Divide by $N_t>0$. This accounts for the two inequalities using the existing Schur and polar identities. Hence
$$
c_{p,q}\Pi\le\liminf_t S_t\le\limsup_t S_t\le c_{p,q}\Pi.
$$
The archive uses extended nonnegative reals here. The sequence is nonnegative and the limit finite, so the same limit holds in real numbers. The eventual comparison with $S_t$ also bounds the lower integral's limsup and the upper integral's liminf. Thus each of the two rescaled integrals in the lemma converges to $\Pi$ under the theorem's hypotheses. [Lean, read] A2, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/ThmFD.lean:38–103`, `SumInnerBasisSqEqAdjoint.lean:77–157`, `SumNormAdjointSqEqHsOp.lean:52–166` and `IntegrableOfContinuousCompact.lean:239–359` under the same directory.

**Proof of uniqueness of the constant.** For $(i,j)\in\mathcal C$ let $b_{ij}$ count the opposite-sign indices strictly between $i$ and $j$. Write $g_{ij}(t)=\lambda_i-\lambda_j+t(j-i)$. The compact Weyl formula, applied block by block, gives
$$
N_t=\frac{\prod_{\mathcal C}(g_{ij}(t)+b_{ij})}{F_p F_q}.
$$
Indeed each opposite-sign index outside the interval contributes equally to $\rho_{\mathcal N}(i)$ and $\rho_{\mathcal N}(j)$, and each one inside contributes a difference of one. The compact Weyl shift cancels $-\rho_{\mathcal C}$ in the lowest weight. After dividing by $V(\lambda_t)$ each compact factor therefore contributes $(g_{ij}(t)+b_{ij})/g_{ij}(t)\to1$. Each noncompact factor contributes $t/g_{ij}(t)\to1/(j-i)$. The constant quotient gives
$$
S_t=\frac{V(\lambda)}{d(\lambda)F_pF_q}
\prod_{\mathcal C}\frac{g_{ij}(t)+b_{ij}}{g_{ij}(t)}
\prod_{\mathcal N}\frac{t}{g_{ij}(t)}
\longrightarrow \frac{V(\lambda)}{d(\lambda)F_pF_qM}.
$$
Equating this to $c_{p,q}\Pi=F_n/(F_p F_q M)$ gives $V(\lambda)/d(\lambda)=F_n$. All canceled factors are positive. The root denominator $\prod_{i<j}(j-i)$ is exactly $F_n$ by collecting the factors for each fixed $j$. [Lean, read] A2, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/RhoNSubNab.lean:15–55`, `FdConst.lean:78–153` and `ProdSubLtEqFactorial.lean:160–205` under the same directory.

**Second example.** Take $U(2,1)$ in ordered signature $(+,-,+)$ and $\lambda=(128,64,0)$. Its coordinates belong to the required shifted lattice. Set $h=64$, since $\mathrm{thrStar}+1=\max\{7,48+8\sqrt2\}+1<61<64$. For $\lambda_t=(128+2t,64+t,0)$ the gaps at $(0,1),(0,2),(1,2)$ are $64+t,128+2t,64+t$. The first and last are noncompact, so
$$
V(\lambda_t)=2(64+t)^3,\qquad
Q(y)=|y_{01}|^2+|y_{12}|^2,\qquad M=1,\qquad \Pi=\pi^2.
$$
The compact root $(0,2)$ passes over the negative coordinate, giving $b_{02}=1$. The two half sums agree, so $\mathrm{lowK}(\lambda_t)=\lambda_t$ and $N_t=129+2t$. Since $F_3=2$ and $F_2F_1=1$, the polar prefactor is $2/\pi^2$ and the squeezed limit is $2$. The root-side limit is $524288/d(\lambda)$. Thus $d(\lambda)=262144$ and $d(\lambda_t)=(64+t)^3$. Writing $u=64+t$, translation from $t$ to $t+1$ uses $e_0,e_0,e_1$ in order. The triples of gaps $(g_{01},g_{02},g_{12})$ are
$$
(u,2u,u),\quad (u+1,2u+1,u),\quad (u+2,2u+2,u),\quad (u+1,2u+2,u+1).
$$
Every noncompact gap stays at least $64$. Multiplying the changed root factors gives
$$
\frac{(u+1)(2u+1)}{u(2u)}\,
\frac{(u+2)(2u+2)}{(u+1)(2u+1)}\,
\frac{(u+1)^2}{(u+2)u}=\frac{(u+1)^3}{u^3}.
$$
The compact model here is $\operatorname{Sym}^{128+2t}(\mathbb C^2)$ on indices $0,2$ with the $U(1)$ character of weight $64+t$ on index $1$. The monomials of degree $128+2t$ give its dimension $129+2t$. In both examples the archive supplies the compact types and representation families at every $t$ by the following interfaces, since the rays have gap at least $h+t$. The examples concern the real-group theorem. The ambient $D7$ record has rank $n=D.R.r\ge6$. [Expository]

**The family and its consumers.** The function `fdcD` chooses an `IsDS` degree on $\mu_{\rm CD}$ at the parameter, with a zero fallback when no witness exists. `fdc_ds_exists` and `fdcGood_unique` supply existence and choice independence on the original gap domain. `fdc_step` chooses both representations and applies `fdeg_ratio_V` on the same Haar, then uses uniqueness at the target. The tensor argument in `Sandwich` supplies this ratio by the two-sided comparison in [§9.4.28](#9428-how-the-tensor-sandwich-determines-a-one-step-formal-degree-ratio). The [conditional ratio in §9.4.7](#947-formal-degree-ratios-under-a-shift-of-the-parameter) derived from `HCFdeg` takes the numerical formula as input. Its unused producer and `up_G` are distinct from the calls traced here. The unit-bound application in `linkS_all` takes its ratio from `AllHyp.s47`. This is the boundary of the previous ratio audit.

For each $t$, `fdc_cd` uses the gap bound $h+t$, which exceeds $\mathrm{thrStar}+1$. This implies the standard gap threshold $npq+1$ and the seed's threshold $8nq_0$. `HW.kType_exists`, `fdc_model` and `fdc_ds_exists` supply the compact type, the explicit `PsiM` satisfying `IsPsiFor`, and a Hilbert model with degree. `anyF` gives the isometric compression. The identities `psiM_exp_pmat` and `psM_exp_pmat` identify the compressed operator with $\mathcal F_t(z)$. `Lap.Base.link` works in the right regular $L^2$ model. It divides the nonzero image of the seed highest vector by its norm and uses the smooth embedding derivative and the seed Casimir identity for `IsHWSmooth`. The coefficient formula cancels the squared norm against this normalization. `Lap.Base.b3` assembles the uniform tangent estimate from highest-weight bounds, conjugation, differentiation, a second-order bound, and infinitesimal unitarity. These deeper supplies are used at their named interfaces. [Lean, read] for the assembly. A2, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdConsA.lean:69–141`, `FdCons.lean:17–86` under the same directory, and `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/Imports.lean:12–13`, `ImportsAlt.lean:13–44`.

Choice independence and diagonal Schur give the degree of any supplied gapped `IsDS` base model. Here `IsDS` includes a complete nonzero Hilbert space, an irreducible strongly continuous unitary action, full-group square-integrability of every coefficient, and an irreducible compact type of highest weight $\mathrm{lowK}_\varepsilon(\mu)$, and minimality of $\|\mathrm{lowK}_\varepsilon(\mu)+2\rho_{\mathcal C}\|^2$ against $\|\eta+2\rho_{\mathcal C}\|^2$ for every occurring compact highest weight $\eta$. The all-parameter seed premise of `fdCons_cd` is supplied in `fdeg_gap` by `psiFor` at the fixed bound $h$. The body of `fdCons_cd` obtains its actual family from `fdc_cd`. In the `FlagMeasures` consumer, `fdeg_gap` identifies $\mu_{\rm CD}$ with $\mathrm{sc}(n,\varepsilon)\mu_G$ using the `CDHaar` compact probability and common exponential-coordinate density and the tie for every sign-respecting reindexing of every measurable set. For fixed signs, choose the reindexing that puts all positive indices first. The tied measure and the polar measure agree on each measurable set by their common `CDHaar` value under this reindexing. Measure extensionality gives equality. The scalar is positive because $\mu_{\rm CD}$ is nonzero. The full Schur identity on the scaled measure now has degree $\mathrm{fdegHC}(\lambda)$ by uniqueness of the diagonal degree.

For each $D$ of type `D7` keep all of `Ties D`, the original parameter $\lambda=\mathrm{lamSH}(D.R,D.\mathrm{hc}(\tau))$, signature $\varepsilon=\mathrm{epsSH}(D.R)$ and threshold $\mathrm{thrE}(\varepsilon)+1<h$. `dsExistsG_closed` supplies the base representation, `minpq_pos` gives both sign blocks, and `Ties.dsig_tie` identifies its degree with $D.\mathrm{dsig}(\tau)$. This is `dsig_eq_fdegHC_of_gap`, called by `DsigSize.dsigHC` and directly in `TypeFrameAllMembers.lean:42`. The size-stage normalization `vv_eq_vand_of_sizes` uses the exported wrapper at line 46. There $\mathrm{VV}(D,\tau)=D.\mathrm{dsig}(\tau)F_{D.R.r}$ and $D.R.r=2D.R.rS+D.R.k+1=n$, so the denominator cancels. A separate call in `DegLine.deg_eq_fdegHC` takes an existing `GoodS` datum. It conjugates between its two Cayley realizations and obtains the value of its field `A.deg` on the same scaled measure. The two Cayley actions are related by conjugation by $QP^{-1}\in U(\varepsilon)$, implemented by a unitary on the representation space. The four-vector formula keeps its degree under this transport, and evaluating it on a nonzero vector identifies the two degrees. The subsequent `deg_eq_near` uses the gap after an $\ell^1$ displacement and `deg_VandLine_of_gap` uses the two numerical values in the line comparison. Its wrapper is consumed in `RowAmplitudeBoundsUniformSingletonWidth.lean:104`. On $\mu_G$ the gapped degree is $\mathrm{sc}(n,\varepsilon)\mathrm{fdegHC}(\lambda)$. The universal `LowestKTypeMultiplicity.HCFdeg` asks for every signature and every regular parameter on $\mu_G$. Here the numerical supply covers the large-gap mixed-signature range. [Lean, read] for the handoff. A2, `src/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraFormalDegreeCompactDualLargeGaps.lean:29–106`, `FormalDegreeEqHarishChandraOfGap.lean:11–35`, `ThrEAddOneLt.lean:38–41`, `NormalizedFormalDegreeEqVandermondeOfSizes.lean:41–46` and `FormalDegreeRatioEqVandermondeRatioAlongLine.lean:65–103` under the same directory.

**What the hypotheses control.** Replacing $\mu_{\rm CD}$ by $a\mu_{\rm CD}$ for $a>0$ divides every Schur degree by $a$, since all coefficient integrals are multiplied by $a$. The quotient is now $1/(aF_n)$ and the squeezed limit is $a c_{p,q}\Pi$. With $a=2$ the two base degrees become $25$ and $131072$. Using the old degree in the rescaled Schur identity gives twice the predicted integral.

To test the base gap, keep the recurrence domain at $h=50$ in signature $(+,-)$. Take the regular $\nu=(3/2,1/2)$ of gap $1$. Set $d(\mu)=V(\mu)$ for $\mu\ne\nu$ and set $d(\nu)=2$. The modified value appears in neither endpoint of a legal recurrence. On the ray $\nu_t$ the gap is $1+t$. For all $t\ge49$ the archive supplies the same eventual families and degrees $1+t$, and the two limiting bounds still meet at $1$ in compact-dual normalization. Yet $d(\nu)/V(\nu)=2$ and the tail quotient is $1$. This refutes the inference with the base-gap hypothesis removed and the recurrence domain fixed. For the small-gap disk representation at $\nu$, weight two gives degree one by the same radial integral. At a collision the parameter fails regularity itself, and the putative weight-one disk coefficient has squared integral $\int_1^\infty du/u=\infty$. [Expository]

**Classical attribution and scope.** Harish-Chandra's Theorem 16 gives a fixed-Haar constant times the absolute root product for the regular discrete series. The positive degree is defined by a coefficient integral in §37. Theorem 16 uses the connected reductive setting with compact Cartan from §7 and Part III, and the acceptability assumption retained from §38. [Paper] [Harish-Chandra, *Acta Mathematica* 116 (1966), pp. 87–88, 96–100](https://doi.org/10.1007/BF02392813)

Atiyah and Schmid's Theorem (8.1), p. 41, gives the positive-root product for connected real semisimple groups of finite center with compact Cartan and nonsingular shifted integral parameter. Their (3.15) and Theorem (3.16), p. 14, specify probability on the compact factor and a compact-dual symmetric space of volume one. Theorem (8.5), p. 42, gives the lowest-type weight $\lambda+\rho_{\mathcal N}-\rho_{\mathcal C}$. For the usual parameter convention on $U(p,q)$, restriction of the shifted weight to the compact torus of $SU(p,q)$ preserves shifted integrality because the weight lattice restricts and the roots restrict to the same type-$A$ roots. It preserves regularity and root differences, represented by subtracting the coordinate mean. With the order given by $\lambda$, pairing a root with the ordered $\rho$ gives $j-i$ in the same metric units as its pairing with $\lambda$. Multiplication $U(1)\times SU(p,q)\to U(p,q)$ is a finite covering of degree $n$. An irreducible unitary representation has scalar action on the central circle. The restricted $SU(p,q)$ representation is irreducible since the product map is onto and the circle acts by scalars. Push forward probability on the circle times the semisimple Haar under the covering. The squared coefficient magnitude is constant in the circle coordinate, so its integral equals the integral on $SU(p,q)$. On the compact side the corresponding covering of $U(n)$ also has degree $n$, and the compact-dual symmetric spaces identify with the same Grassmannian. The central circle lies in the compact subgroup. On the compact Grassmannian the quotient of probability Haar is the invariant measure of total mass one. Identify the tangent spaces using the shared off-block matrices $P(z)$, with $iP(z)$ on the compact side. The compact-dual match uses the same local exponential-coordinate density at the identity, with compact factors given probability. This is the normalization in `CDHaar` used above. Thus the classical theorem gives the same numerical root formula for the classical discrete series with the compact-dual normalization, including smaller regular gaps. Identifying the archive's lowest-type predicate with the classical parameter throughout the regular range is a separate representation-theoretic input. Atiyah and Schmid use the $L^2$ index and character translation. The archive uses the recurrence and two integral bounds above and identifies the concrete tied Haar. The textbook contribution is this reconstruction and the handoff to the tied degree. [Paper] [Atiyah–Schmid, pp. 5, 12–14, 41–46](https://www.math.utah.edu/~ptrapa/math-library/schmid/atiyah-schmid.pdf)

The indicated proof bodies have author-level local R3. The deeper family, smooth-domain and tangent-estimate proofs remain at the stated interfaces. Public archival compilation and kernel replay are separate from this source reading. Reachability from the corresponding Main exports, same-source initial review, different-source mathematical review, and peer review of the RH argument are separate open items for this exposition. [Source and verification record](../sources/SOURCES.md#chapter-9-translation-and-the-formal-degree-constant)

---

### 9.4.27 Paying the shared compact-dual Haar normalization from coordinate densities

In §9.4.26 the translation-ray limit fixed the discrete-series formal degree $d(\lambda) = V(\lambda)/F_n$ on the explicit polar measure $d\mu_{\rm CD} = c_{p,q} J(z)\,dz\,dk$, and then passed that value to the global period and flag-measure consumers through `muCD_eq_cd_vol`. Abstract Haar uniqueness on $U(\varepsilon) \cong U(P,Q)$ cannot supply that step on its own: left invariance relates two Haar measures on a noncompact group only up to an unknown positive constant, and scaling the measure by $a > 0$ divides every Schur formal degree by $a$. Worse, the two measures are normalized on different compact groups and in different coordinate charts. The polar measure $\mu_{\rm Polar}$ uses probability Haar $dk$ on $K_\varepsilon \cong U(p) \times U(q)$ as the angular factor and integrates over flat noncompact coordinates $z \in \mathbb C^{pq}$, whereas the global Siegel and CM volume ties package a compact-dual family `CDHaar` that gives probability one to the *ambient* compact unitary group $U(P+Q)$ and transports normalization to $U(P,Q)$ by matching local exponential densities at the identity against the complexified Frobenius volume on $\mathfrak u(P,Q)$.

To prove that the prefactor $c_{p,q} = F_n / (\pi^{pq} F_p F_q)$ pays the exact ratio between these two normalizations, the archive computes three coordinate quantities from scratch and cancels them at the identity: first, the complexification Jacobian $\kappa_n = 2^{n(n-1)/2}$ comparing lower-triangular Lie coordinates with the intrinsic $\Omega$-Lebesgue measure on $\mathfrak u(P,Q)$; second, the Hurwitz–Macdonald volume $\mathrm{volU}(N) = 2^N \pi^{N(N+1)/2} / F_N$ of $U(N)$ via the complex QR Jacobian and matrix Gaussian integral; and third, the identity polar-to-exponential derivative showing that $J(z)\,dz\,dk$ has coordinate density $(\mathrm{volU}(p)\,\mathrm{volU}(q))^{-1}$. Multiplying by $c_{p,q} = \mathrm{volU}(p)\,\mathrm{volU}(q)/\mathrm{volU}(n)$ turns the product-block density into $\mathrm{volU}(n)^{-1}$, and dividing both sides by the same $\kappa_n$ matches the compact-dual $\Omega$-density across every legal sign-splitting chart.

**First worked example: $(P,Q)=(1,1)$ across ordered and swapped charts.** Take $n=2$ and $(P,Q)=(1,1)$, so $\dim_{\mathbb R}\mathfrak u(1,1) = 4$, $F_1 = F_2 = 1$, and $m = pq = 1$. In the ordered signature $\varepsilon = (+,-)$ on $\{0,1\}$, the sole strict-lower pair $(1,0)$ has opposite signs, so $|\mathcal C| = 0$, $|\mathcal N| = 1$, $\dim_{\mathbb R}\mathfrak k = 2$, and $\dim_{\mathbb R}\mathfrak p = 2$. Let us check the volumes, chart factor, and densities term by term.

On $\operatorname{Mat}_N(\mathbb C)$ the Gaussian integral $\int e^{-\operatorname{tr}(Z^\dagger Z)}\,dZ$ equals $\pi^{N^2}$. Under the QR decomposition $Z = k R$ with $k \in U(N)$ of probability Haar mass one and $R$ upper-triangular with positive real diagonal $t_0, \ldots, t_{N-1} > 0$, the Lebesgue Jacobian is a positive constant times $\prod_{j=0}^{N-1} t_j^{2(N-j)-1}$. For $N = 1$, $\int_0^\infty t_0 e^{-t_0^2}\,dt_0 = 1/2$ divides $\pi^1$ to give $\mathrm{volU}(1) = 2\pi$. For $N = 2$, writing $R = \begin{pmatrix} t_0 & u \\ 0 & t_1 \end{pmatrix}$ with $u \in \mathbb C$, the triangular Gaussian integral is
$$
\left(\int_0^\infty t_0^3 e^{-t_0^2}\,dt_0\right)
\left(\int_0^\infty t_1 e^{-t_1^2}\,dt_1\right)
\left(\int_{\mathbb C} e^{-|u|^2}\,du\right)
= \frac{1!}{2} \cdot \frac{0!}{2} \cdot \pi = \frac{\pi}{4}.
$$
Dividing $\pi^4$ by $\pi/4$ gives $\mathrm{volU}(2) = 4\pi^3$.

In Lie coordinates $(w_0, w_1, z) \in \mathbb R^2 \times \mathbb C$, a matrix in $\mathfrak u(+,-)$ has the form $\begin{pmatrix} i w_0 & \bar z \\ z & i w_1 \end{pmatrix}$. Complexifying $(w^{(1)}, z^{(1)}) + i(w^{(2)}, z^{(2)})$ multiplies the two diagonal complex combinations $w_a^{(1)} + i w_a^{(2)}$ by $i$ (real determinant $|i|^2 = 1$ each) and sends the off-diagonal pair $(z^{(1)}, z^{(2)}) \in \mathbb C^2$ to $(Z_{10}, \overline{Z_{01}}) = (z^{(1)} + i z^{(2)},\ z^{(1)} - i z^{(2)})$, followed by complex conjugation in the $(0,1)$ slot. Because $H_0 = \begin{pmatrix} 1 & i \\ 1 & -i \end{pmatrix}$ has $\det_{\mathbb C} H_0 = -2i$, its real determinant on $\mathbb R^4$ is $|-2i|^2 = 4$, and conjugation has unit Jacobian modulus. Thus complexification pushes coordinate Lebesgue measure forward with factor $4^{-1}$, forcing the $\Omega$-Lebesgue measure $\lambda_{1,1}$ to carry the chart-change factor $\kappa_2 = \sqrt{4} = 2^{2\cdot 1/2} = 2$ relative to $dw_0\,dw_1\,dz$. Equivalently, $\|\begin{pmatrix} i w_0 & \bar z \\ z & i w_1 \end{pmatrix}\|_F^2 = w_0^2 + w_1^2 + 2|z|^2$ has Riemannian volume element $\sqrt{1 \cdot 1 \cdot 2 \cdot 2}\,dw_0\,dw_1\,dx\,dy = 2\,dw_0\,dw_1\,dx\,dy$.

On compact $U(2)$, probability Haar has `UCo` coordinate density $1/\mathrm{volU}(2) = 1/(4\pi^3)$ and therefore $\Omega$-density
$$
c_\Omega(2) = \frac{1}{\kappa_2\,\mathrm{volU}(2)} = \frac{1}{2 \cdot 4\pi^3} = \frac{1}{8\pi^3}.
$$
On $U(+,-)$, at $z = 0$ the polar Jacobian is $J(0) = \operatorname{sinhc}(0) = 1$, and probability Haar on $K = U(1) \times U(1)$ has coordinate density $d = 1/\mathrm{volU}(1)^2 = 1/(4\pi^2)$. Multiplying by the polar constant $c_{1,1} = F_2 / (\pi^1 F_1 F_1) = 1/\pi$ and dividing by $\kappa_2 = 2$ gives
$$
\frac{c_{1,1}\,d}{\kappa_2} = \frac{(1/\pi)\cdot (1/(4\pi^2))}{2} = \frac{1}{8\pi^3} = c_\Omega(2).
$$
If instead we work in the swapped signature $\varepsilon' = (-,+)$, the unique sign-splitting bijection $e_{\rm swap} : \operatorname{Fin} 1 \oplus \operatorname{Fin} 1 \simeq \operatorname{Fin} 2$ sends $\mathrm{inl}\,0 \mapsto 1$ and $\mathrm{inr}\,0 \mapsto 0$. Pulling $\begin{pmatrix} i w'_0 & \overline{z'} \\ z' & i w'_1 \end{pmatrix}$ back by $e_{\rm swap}$ swaps the diagonal entries $(w'_0, w'_1) \mapsto (w'_1, w'_0)$ (determinant $-1$) and conjugates the off-diagonal coordinate $x' + i y' \mapsto x' - i y'$ (determinant $-1$), giving real $4 \times 4$ Jacobian determinant $(-1)(-1) = +1$ and preserving the $\ell^1$ ball norm $|w'_0| + |w'_1| + 2|z'|$. Both legal charts yield the same density $1/(8\pi^3)$. [Expository]

**Second worked example: interleaved $(P,Q)=(2,1)$ in signature $(+,-,+)$.** Take $n=3$, $(P,Q)=(2,1)$, and the interleaved sign pattern $\varepsilon = (+,-,+)$ from the second example of §9.4.26, paired with the non-identity sign-splitting bijection $e : \operatorname{Fin} 2 \oplus \operatorname{Fin} 1 \simeq \operatorname{Fin} 3$ defined by
$$
e(\mathrm{inl}\,0) = 0,\qquad e(\mathrm{inl}\,1) = 2,\qquad e(\mathrm{inr}\,0) = 1.
$$
Here $\dim_{\mathbb R}\mathfrak u(2,1) = 9$, $F_1 = F_2 = 1$, $F_3 = 0!\,1!\,2! = 2$, and $m = pq = 2$. Among the $\binom{3}{2} = 3$ strict-lower index pairs $(1,0), (2,0), (2,1)$, the pair $(2,0)$ has equal signs $+$ and forms $\mathrm{KPair}(\varepsilon)$ ($|\mathcal C| = 1$), while $(1,0)$ and $(2,1)$ have opposite signs and form $\mathrm{PCoord}(\varepsilon)$ ($|\mathcal N| = 2$). The compact Lie coordinate space $\mathrm{KCo}(\varepsilon)$ has real dimension $3 + 2(1) = 5 = \dim_{\mathbb R} U(2) + \dim_{\mathbb R} U(1) = 4 + 1$, and the noncompact space $\mathbb C^2$ has real dimension $4$, summing to $9$.

For $N = 3$, the matrix Gaussian has mass $\pi^9$. On $\mathrm{triPos}(3)$, the three positive diagonal entries $(t_0, t_1, t_2)$ carry QR exponents $2(3-j)-1 = 5, 3, 1$, while the three strict-upper complex entries contribute $\pi^3$:
$$
\pi^3 \prod_{j=0}^2 \int_0^\infty t_j^{2(2-j)+1} e^{-t_j^2}\,dt_j
= \pi^3 \cdot \frac{2!}{2} \cdot \frac{1!}{2} \cdot \frac{0!}{2}
= \frac{\pi^3}{4},
\qquad
\mathrm{volU}(3) = \frac{\pi^9}{\pi^3 / 4} = 4\pi^6 = \frac{2^3 \pi^6}{F_3}.
$$
Complexification acts by $i$ on the three diagonal $\mathbb C$-slots ($|i|^6 = 1$) and by $H_0$ on all $\binom{3}{2} = 3$ off-diagonal $\mathbb C^2$-slots, with real determinant $|-2i|^{2\cdot 3} = 4^3 = 64$, so the chart-change factor is $\kappa_3 = 2^{3\cdot 2/2} = 8$.

Write $(w_0, w_1, w_2;\ u_{20}+i v_{20};\ x_{10}+i y_{10},\ x_{21}+i y_{21}) \in \mathbb R^9$ for $\mathrm{GCo}(\varepsilon)$, representing
$$
\mathrm{gMat}(s) = \begin{pmatrix}
i w_0 & x_{10}-i y_{10} & -u_{20}+i v_{20} \\
x_{10}+i y_{10} & i w_1 & x_{21}-i y_{21} \\
u_{20}+i v_{20} & x_{21}+i y_{21} & i w_2
\end{pmatrix} \in \mathfrak u(+,-,+).
$$
Pulling back along $e$ transposes indices $1$ and $2$ to land in block-ordered $\mathfrak u(2,1)$: the diagonal coordinates permute as $(w_0, w_1, w_2) \mapsto (w_0, w_2, w_1)$ ($\det = -1$); the compact pair $(2,0)$ maps order-preservingly to $(\mathrm{inl}\,1, \mathrm{inl}\,0)$ as $(u_{20}, v_{20}) \mapsto (u_{20}, v_{20})$ ($\det = +1$); the mixed pair $(1,0)$ maps to $(\mathrm{inr}\,0, \mathrm{inl}\,0)$ as $(x_{10}, y_{10}) \mapsto (x_{10}, y_{10})$ ($\det = +1$); and the mixed pair $(2,1)$ reverses order because $e(\mathrm{inr}\,0) = 1 < 2 = e(\mathrm{inl}\,1)$, sending $(x_{21}, y_{21}) \mapsto (x_{21}, -y_{21})$ ($\det = -1$). The $9 \times 9$ real Jacobian matrix has determinant $(-1)(+1)(+1)(-1) = +1$ and preserves the $\ell^1$ entry sum.

Now check the constants: compact $U(3)$ probability Haar has $\Omega$-density $c_\Omega(3) = 1/(8 \cdot 4\pi^6) = 1/(32\pi^6)$. On the polar side, $J(0) = 1$ and $K_\varepsilon \cong U(2) \times U(1)$ gives coordinate density $d = (\mathrm{volU}(2)\,\mathrm{volU}(1))^{-1} = ((4\pi^3)(2\pi))^{-1} = 1/(8\pi^4)$. The polar prefactor is
$$
c_{2,1} = \frac{F_3}{\pi^{2\cdot 1} F_2 F_1} = \frac{2}{\pi^2} = \frac{8\pi^4}{4\pi^6} = \frac{\mathrm{volU}(2)\,\mathrm{volU}(1)}{\mathrm{volU}(3)},
$$
so $c_{2,1} d / \kappa_3 = (2/\pi^2)(1/(8\pi^4))/8 = 1/(32\pi^6) = c_\Omega(3)$. In §9.4.26's second example ($\lambda = (128,64,0)$, $\Pi = \pi^2$), this exact prefactor $c_{2,1} = 2/\pi^2$ multiplies $\Pi$ to give the limit $c_{2,1}\Pi = 2$, calibrating $d(128,64,0) = 262144$. [Expository]

**Definitions.** For $P, Q \in \mathbb N$, put $I_{P,Q} = \operatorname{Fin} P \oplus \operatorname{Fin} Q$ and $J_{P,Q} = \operatorname{diag}(I_P, -I_Q)$. The archive group `UpqT P Q` is $\{g \in \mathrm{GL}(I_{P,Q}, \mathbb C) : g^\dagger J_{P,Q} g = J_{P,Q}\}$ with the subspace Borel $\sigma$-algebra, and its real Lie algebra `lieU P Q` is $\{X \in \operatorname{Mat}_{I_{P,Q}}(\mathbb C) : X^\dagger J_{P,Q} + J_{P,Q} X = 0\}$. A Borel measure $\lambda$ on `lieU P Q` satisfies `IsOmegaLeb` if it is an additive Haar measure such that pushing $\lambda \times \lambda$ forward under complexification $(A, B) \mapsto A + i B$ yields standard complex Euclidean Lebesgue measure on $I_{P,Q} \times I_{P,Q} \to \mathbb C$. With the $\ell^1$ matrix-entry ball $\mathrm{ballU}(P,Q,r) = \{X \in \mathrm{lieU}(P,Q) : \sum_{a,b} \|X_{ab}\| < r\}$, a measure $\mu$ on `UpqT P Q` has `OmegaDensity μ c` ($c \in [0,\infty]$) if for some `IsOmegaLeb` measure $\lambda$,
$$
\lim_{r \to 0^+} \frac{\mu\bigl(\{g \in \mathrm{UpqT}(P,Q) : g.\mathrm{mat} \in \exp '' \mathrm{ballU}(P,Q,r)\}\bigr)}{\lambda(\mathrm{ballU}(P,Q,r))} = c.
$$
A datum `cd : CDHaar` assigns to every $(P,Q)$ a left Haar measure `cd.cd P Q` on `UpqT P Q` such that `cd.cd N 0` is a probability measure on compact $U(N)$ (`cd.prob N`) and, for every $(P,Q)$, there exists $c \in (0,\infty)$ satisfying both `OmegaDensity (cd.cd P Q) c` and `OmegaDensity (cd.cd (P+Q) 0) c` (`cd.trick P Q`). [Lean, read] A2, `src/Formalism/LocalRingCardinality/DataCD.lean:10–62`.

For $N \in \mathbb N$, let $\mathrm{UCo}(N) = \mathbb R^N \times \mathbb C^{\{(a,b) : b < a\}}$ parameterize skew-Hermitian matrices via `skMat` (diagonal $i x_a$, strict-lower $w_{ab}$, strict-upper $-\overline{w_{ab}}$), and let $\mathrm{TriCo}(N) = \mathbb R^N \times \mathbb C^{\{(a,b) : a < b\}}$ parameterize upper-triangular matrices via `upMat`, with open cone $\mathrm{triPos}(N) = \{t : \forall j,\ t_{1,j} > 0\}$. For a sign pattern $\varepsilon : \operatorname{Fin} n \to \mathrm{Bool}$ with $p$ positive and $q$ negative entries, set $\mathrm{KPair}(\varepsilon) = \{(a,b) : b < a,\ \varepsilon(a)=\varepsilon(b)\}$, $\mathrm{KCo}(\varepsilon) = \mathbb R^n \times \mathbb C^{\mathrm{KPair}(\varepsilon)}$, and $\mathrm{GCo}(\varepsilon) = \mathrm{KCo}(\varepsilon) \times \mathbb C^{\mathrm{PCoord}(\varepsilon)}$, mapped to $\mathfrak u(\varepsilon)$ by $\mathrm{gMat}(w,z) = \mathrm{kMat}(w) + P(z)$. Put
$$
\mathrm{volU}(N) = \prod_{i=0}^{N-1} \frac{2\pi^{i+1}}{i!} = \frac{2^N \pi^{N(N+1)/2}}{F_N},\qquad
\kappa_n = 2^{n(n-1)/2},\qquad
c_\Omega(N) = \frac{1}{\kappa_N\,\mathrm{volU}(N)}.
$$
A bijection $e : \operatorname{Fin} P \oplus \operatorname{Fin} Q \simeq \operatorname{Fin} n$ is *sign-splitting* for $\varepsilon$ if $\varepsilon(e(\mathrm{inl}\,i)) = \mathrm{true}$ for all $i$ and $\varepsilon(e(\mathrm{inr}\,j)) = \mathrm{false}$ for all $j$. Reindexing $g \mapsto \operatorname{reindex}_{e,e}(g.\mathrm{mat})$ embeds `UpqT P Q` onto `REAL.UJ ε`, and $\mu_{\rm CDtr}(e,\varepsilon)$ denotes the pullback of $\mu_{\rm CD}(\varepsilon) = c_{p,q}\mu_{\rm Polar}(\varepsilon)$ along this embedding. [Lean, read] A2, `TriDens.lean:13–49`, `DensOn.lean:13–35`, `Bridge.lean:15–26`, `OmegaDensityMuCDtr.lean:20–23` under `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/`, and `VolUFactProdMulLe.lean:14–62` in the parent directory.

**Lemma 1 ($\Omega$-Lebesgue uniqueness and the $\kappa_n$ coordinate factor).** For every $(P,Q)$ there is a unique measure $\lambda_{P,Q}$ on `lieU P Q` satisfying `IsOmegaLeb`. Consequently `OmegaDensity μ c` determines $c$ uniquely, and if $\mu(E)\,b = a\,\nu(E)$ for all measurable $E$ with `OmegaDensity μ c`, `OmegaDensity ν d`, $b \neq \infty$, and $d \neq 0$, then $c\,b = a\,d$. Moreover, for any sign-splitting bijection $e : \operatorname{Fin} P \oplus \operatorname{Fin} Q \simeq \operatorname{Fin} n$ of $\varepsilon$ (with $n = P+Q$) and coordinate map $\mathrm{gToLie}(e)(s) = \operatorname{reindex}_{e^{-1},e^{-1}}(\mathrm{gMat}\,s)$,
$$
\lambda_{P,Q} = \kappa_n\,\operatorname{map}\bigl(\mathrm{gToLie}(e)\bigr)\,\mathrm{volume}_{\mathrm{GCo}(\varepsilon)}.
$$
[Lean, read] A2, `OmegaDensityUnique.lean:216–294`, `OmegaPQA.lean:96–255`, `OmegaPQ.lean:69–127`, `OmegaA.lean:142–276` and `IntegralGaussEOmPhiOmE.lean:122–173` under `FormalDegree/HaarVolumes/`.

**Lemma 2 (Complex QR integration, unitary group volume, and compact $\Omega$-density).** Let $\mu_N$ be probability Haar on $U(N)$. For every measurable $f : \operatorname{Mat}_N(\mathbb C) \to [0,\infty]$,
$$
\int_{\operatorname{Mat}_N(\mathbb C)} f(Z)\,dZ
= \mathrm{volU}(N) \int_{U(N)} \int_{\mathrm{triPos}(N)} f\bigl(k\,\mathrm{upMat}(t)\bigr) \prod_{j=0}^{N-1} t_{1,j}^{2(N-j)-1}\,dt\,d\mu_N(k).
$$
Probability Haar $\mu_N$ has exponential coordinate density $\mathrm{volU}(N)^{-1}$ on $\mathrm{UCo}(N)$, and for every `cd : CDHaar` and $P, Q \in \mathbb N$ one has `OmegaDensity (cd.cd P Q) (cOmega (P+Q))`. [Lean, read] A2, `QRHaar.lean:17–102`, `LintegralGaussTri.lean:35–86`, `ChartWR.lean:15–89`, `VolUDensity.lean:16–137` and `Bridge.lean:28–37` under `FormalDegree/HaarVolumes/`.

**Lemma 3 (Polar-to-exponential identity derivative and noncompact $\Omega$-density).** For every sign pattern $\varepsilon : \operatorname{Fin} n \to \mathrm{Bool}$ with $p$ positive and $q$ negative entries, $\mu_{\rm Polar}(\varepsilon)$ has equal coordinate densities along shrinking exponential balls $\exp(\mathrm{gMat}\,S)$ and polar sets $\{\exp(\mathrm{kMat}\,w)\exp P(z) : (w,z) \in S\}$ on $\mathrm{GCo}(\varepsilon)$, given by $d = (\mathrm{volU}(p)\,\mathrm{volU}(q))^{-1}$. Since $c_{p,q} = \mathrm{volU}(p)\,\mathrm{volU}(q) / \mathrm{volU}(n)$, every sign-splitting bijection $e : \operatorname{Fin} P \oplus \operatorname{Fin} Q \simeq \operatorname{Fin} n$ for $\varepsilon$ satisfies `OmegaDensity (muCDtr e ε) (cOmega n)`. [Lean, read] A2, `HaarExp.lean:19–91`, `HaarPol.lean:14–94`, `KdMeasImageProd.lean:54–140` and `OmegaDensityMuCDtr.lean:66–239` under `FormalDegree/HaarVolumes/`.

**Theorem (compact-dual coordinate-density agreement).** Let `cd : CDHaar`, $n, P, Q \in \mathbb N$, $\varepsilon : \operatorname{Fin} n \to \mathrm{Bool}$, and $e : \operatorname{Fin} P \oplus \operatorname{Fin} Q \simeq \operatorname{Fin} n$ satisfy $\varepsilon(e(\mathrm{inl}\,i)) = \mathrm{true}$ for all $i$ and $\varepsilon(e(\mathrm{inr}\,j)) = \mathrm{false}$ for all $j$. Then for every measurable set $A \subseteq \mathrm{REAL.UJ}(\varepsilon)$,
$$
\mu_{\rm CD}(\varepsilon)(A)
= \mathrm{cd}.\mathrm{cd}(P,Q)\bigl(\{g \in \mathrm{UpqT}(P,Q) : \operatorname{reindex}_{e,e}(g.\mathrm{mat}) \in \mathrm{Subtype.val} '' A\}\bigr).
$$
[Lean, read] A2, `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaDensityUnique.lean:298–337`.

**Proof of Lemma 1.** Because `lieU P Q` is a closed real linear subspace of $\operatorname{Mat}_{I_{P,Q}}(\mathbb C)$, any two additive Haar measures $\lambda, \lambda'$ satisfying `IsOmegaLeb` obey $\lambda = c\,\lambda'$ for some $c \in [0,\infty)$ (finiteness follows by evaluating on a bounded ball). Pushing $\lambda \times \lambda = c^2(\lambda' \times \lambda')$ forward under $(A,B) \mapsto A + i B$ gives $\mathrm{volume} = c^2\,\mathrm{volume}$ on $I_{P,Q}^2 \to \mathbb C$. Evaluating on the Euclidean unit ball, whose Lebesgue measure lies strictly between $0$ and $\infty$, yields $c^2 = 1$ and hence $c = 1$. Dividing $\mu(E_r)\,b = a\,\nu(E_r)$ on $E_r = \{g : g.\mathrm{mat} \in \exp '' \mathrm{ballU}(P,Q,r)\}$ by $\lambda_{P,Q}(\mathrm{ballU}(P,Q,r))$ and letting $r \to 0^+$ gives $c\,b = a\,d$.

For the coordinate pushforward, write $\mathrm{Qp}(n) = \{(a,b) \in (\operatorname{Fin} n)^2 : b < a\}$, which has cardinality $\binom{n}{2} = n(n-1)/2$ and is the disjoint union $\mathrm{KPair}(\varepsilon) \sqcup \mathrm{PCoord}(\varepsilon)$. Consider $\mathrm{pairMap}(\varepsilon) : \mathrm{GCo}(\varepsilon) \times \mathrm{GCo}(\varepsilon) \to (\operatorname{Fin} n \times \operatorname{Fin} n \to \mathbb C)$, $(s,t) \mapsto \mathrm{gMat}(s) + i\,\mathrm{gMat}(t)$. It factors as $\mathrm{Amap}(\varepsilon) \circ \mathrm{Gl}(\varepsilon) \circ \mathrm{Fmap}(\varepsilon)$: first $\mathrm{Fmap}(\varepsilon)$ pairs the two real diagonal vectors into $\mathbb C^n$ and merges $\mathrm{KPair}(\varepsilon)$ and $\mathrm{PCoord}(\varepsilon)$ into $\mathrm{Qp}(n) \to \mathbb C^2$, preserving Lebesgue measure; next the $\mathbb C$-linear isomorphism $\mathrm{Gl}(\varepsilon)$ multiplies each of the $n$ diagonal $\mathbb C$-coordinates by $i$ and applies $H_0 = \begin{pmatrix} 1 & i \\ 1 & -i \end{pmatrix}$ to each of the $\binom{n}{2}$ off-diagonal $\mathbb C^2$-blocks; finally $\mathrm{Amap}(\varepsilon)$ applies complex conjugation and sign $\mp 1$ (`sgc`, preserving plane Lebesgue measure) to the upper-triangular partner $\mp\overline{z^{(1)}} \pm i\overline{z^{(2)}} = \mp\overline{(z^{(1)} - i z^{(2)})}$ and places all $n + 2\binom{n}{2} = n^2$ entries into the matrix. Since restricting scalars from $\mathbb C$ to $\mathbb R$ squares complex determinant moduli,
$$
\det_{\mathbb R}\bigl(\mathrm{Gl}(\varepsilon)\bigr)
= \bigl|i^n (\det_{\mathbb C} H_0)^{\binom{n}{2}}\bigr|^2
= \bigl|i^n (-2i)^{\binom{n}{2}}\bigr|^2 = 4^{n(n-1)/2}.
$$
Pushing Lebesgue measure forward by a real linear isomorphism scales `volume` by $|\det_{\mathbb R}|^{-1}$, so $\operatorname{map}(\mathrm{pairMap}\,\varepsilon)\,\mathrm{volume} = 4^{-n(n-1)/2}\,\mathrm{volume}$. Reindexing matrix entries by $e^{-1}$ preserves `volume`, and multiplying each factor of $\operatorname{map}(\mathrm{gToLie}\,e)\,\mathrm{volume}$ by $\kappa_n = 2^{n(n-1)/2}$ multiplies their product pushforward by $\kappa_n^2 = 4^{n(n-1)/2}$, proving `IsOmegaLeb`. (On the compact side $Q = 0$, `OmegaA` and `IntegralGaussEOmPhiOmE` also check this factor by comparing $\int e^{-\|Z\|_F^2}\,dZ = \pi^{N^2}$ with $(\int_{\mathrm{UCo}(N)} e^{-\|\mathrm{skMat}\,x\|_F^2}\,dx)^2 = (\pi^{N/2}(\pi/2)^{\binom{N}{2}})^2 = \pi^{N^2} 4^{-\binom{N}{2}}$.) [Lean, read] A2, `OmegaDensityUnique.lean:216–294`, `OmegaPQA.lean:105–255` and `OmegaPQ.lean:69–127` under `FormalDegree/HaarVolumes/`.

**Proof of Lemma 2.** If $\det Z = 0$, one row of $Z$ lies in the $\mathbb C$-span of the remaining $N-1$ rows; slicing by Tonelli's theorem along those $N-1$ rows leaves a proper $\mathbb C$-subspace of $\mathbb C^N$ of Lebesgue measure zero, so $\{\det Z = 0\}$ is null (`DetNull.lean:32–107`). On $\mathrm{GL}_N(\mathbb C)$, Gram–Schmidt orthonormalization of columns expresses $Z = k\,\mathrm{upMat}(t)$ with $(k,t) \in U(N) \times \mathrm{triPos}(N)$, uniquely because an upper-triangular unitary matrix with positive real diagonal equals $I_N$ (`QrMapMeasurableSetImage.lean:81–265`).

Left or right multiplication by $g \in \mathrm{GL}_N(\mathbb C)$ on $\operatorname{Mat}_N(\mathbb C)$ has complex determinant $(\det g)^N$ and real determinant $|\det g|^{2N}$, making $\mathrm{gmMeas}(N) = |\det Z|^{-2N}\,dZ$ bi-invariant (`LeftMulMapEqTransposeConj.lean:43–154`). On `TriCo N`, right multiplication by $R_0 = \mathrm{upMat}(t_0) = U_0 \operatorname{diag}(d_0,\ldots,d_{N-1})$ factors into unipotent right multiplication `rmulL U_0`, whose difference from the identity is nilpotent so $\det_{\mathbb R}(\mathrm{rmulL}\,U_0) = 1$, followed by `scaleL d`, which scales column $j$'s real diagonal by $d_j$ and its $j$ strict-upper complex entries by $d_j$ (real factor $d_j^2$ each), giving $\det_{\mathbb R}(\mathrm{scaleL}\,d) = \prod_{j=0}^{N-1} d_j^{2j+1}$ (`TriHaarA.lean:95–183`). Thus $\mathrm{triMeas}(N) = (\prod_{j=0}^{N-1} t_{1,j}^{-(2j+1)})\,dt$ is right-invariant on `triPos N` (`TriHaar.lean:52–109`). Pulling $\mathrm{gmMeas}(N)$ back under `qrMap` and applying Haar uniqueness first on compact $U(N)$ and then on the opposite triangular group `TG N` identifies the pullback as $\mu_N \times (C\,\mathrm{triMeas}(N))$ for a constant $C \ge 0$ (`TriUniq.lean:113–256`, `QRHaarA.lean:181–312`). Restoring $|\det(k\,\mathrm{upMat}\,t)|^{2N} = \prod_{j=0}^{N-1} t_{1,j}^{2N}$ yields the QR density $C\prod_{j=0}^{N-1} t_{1,j}^{2(N-j)-1}$.

Evaluating this QR integral at $f(Z) = e^{-\operatorname{tr}(Z^\dagger Z)}$ gives $\pi^{N^2}$ on the left and, by unitary invariance $\operatorname{tr}((kR)^\dagger(kR)) = \sum_j t_{1,j}^2 + \sum_{a<b} |t_{2,ab}|^2$,
$$
C \cdot 1 \cdot \pi^{N(N-1)/2} \prod_{j=0}^{N-1} \int_0^\infty r^{2(N-1-j)+1} e^{-r^2}\,dr
= C\,\pi^{N(N-1)/2} \prod_{m=0}^{N-1} \frac{m!}{2}
= C\,\frac{\pi^{N(N-1)/2} F_N}{2^N}
$$
on the right, forcing $C = 2^N \pi^{N(N+1)/2} / F_N = \mathrm{volU}(N)$ (`GaussA.lean:60–116`, `GaussB.lean:33–115`, `LintegralGaussTri.lean:35–86`). Near $(0,0) \in \mathrm{UCo}(N) \times \mathrm{TriCo}(N)$, the map $\mathrm{chartWR}(x,t) = \exp(\mathrm{skMat}\,x)(I_N + \mathrm{upMat}\,t)$ has strict derivative $\mathrm{lamE}(x,t) = \mathrm{skMat}\,x + \mathrm{upMat}\,t$ (`ChartWRB.lean:39–72`). Because $(\mathrm{skMat}\,x + \mathrm{upMat}\,t)_{ab} = t_{2,ab} - \overline{x_{2,ba}}$ for $a < b$, `lamE` is the composition of a unipotent shear in the upper entries with a coordinate permutation, hence preserves Lebesgue measure ($|\det_{\mathbb R}(\mathrm{lamE})| = 1$, `ChartWRA.lean:109–184`, `ChartWR.lean:15–89`). Comparing `chartWR(B_r × ball(0,ρ))` with `qrMap(exp(skMat B_r) × ball(I,ρ))` where the QR weight tends to $1$, and canceling $0 < \mathrm{volume}(\mathrm{ball}(0,\rho)) < \infty$, yields $\mu_N(\exp(\mathrm{skMat}\,B_r))/\mathrm{volume}(B_r) \to \mathrm{volU}(N)^{-1}$ (`VolUDensity.lean:16–137`). Dividing by $\kappa_N$ from Lemma 1 gives `OmegaDensity (cd.cd N 0) (cOmega N)`, and `cd.trick P Q` with uniqueness in Lemma 1 transfers $c_\Omega(P+Q)$ to `cd.cd P Q` (`BridgeA.lean:64–336`, `Bridge.lean:28–37`).

**Proof of Lemma 3.** Using the local matrix logarithm inverse to $\exp$ near $I_n$, the translated map $y \mapsto \log(\exp(-x)\exp(x+y))$ has derivative $\mathrm{id}$ at $(x,y)=(0,0)$ in the $y$ variable, and that derivative varies continuously near $(0,0)$. The resulting uniform local error estimate implies that the pullback of left-invariant $\mu_{\rm Polar}(\varepsilon)$ to $\mathrm{GCo}(\varepsilon)$ satisfies $(1-\delta)$-quasi-translation invariance near $0$ (`HaarExpB.lean:68–321`). Besicovitch differentiation on the finite-dimensional real vector space $\mathrm{GCo}(\varepsilon)$ then produces a positive finite exponential density $d > 0$ (`HaarExpA.lean:84–244`, `HaarExp.lean:19–91`). Next, the polar-to-exponential transition $\mathrm{Lm}(w,z) = \mathrm{cLin}(\varepsilon)(\log(\exp(\mathrm{kMat}\,w)\exp P(z)))$ satisfies $\mathrm{Lm}(0,0) = 0$ and has strict Fréchet derivative $\mathrm{id}_{\mathrm{GCo}(\varepsilon)}$ at $(0,0)$ by the chain rule on $d(\exp)_0 = \mathrm{id}$, $d(\log)_I = \mathrm{id}$, and matrix multiplication at $(I_n, I_n)$ (`HaarPolB.lean:85–147`). Shrinking polar balls are therefore sandwiched between $(1\mp\delta)$-rescaled exponential balls, giving $\mu_{\rm Polar}(\varepsilon)$ the same density $d$ on polar sets (`HaarPol.lean:14–94`).

On small product balls $B_r \times C_r \subseteq \mathrm{KCo}(\varepsilon) \times \mathbb C^{\mathrm{PCoord}(\varepsilon)}$, polar uniqueness factors the measure into $(\int_{C_r} J(z)\,dz)\cdot \mathrm{dk}(\varepsilon)(\exp(\mathrm{kMat}\,B_r))$ (`ContinuousMatrixExpCompact.lean:137–186`). At $z = 0$, $P(0) = 0$ has all eigenvalues zero, so $J(0) = \prod_{b<a}\operatorname{sinhc}(0) = 1$ and $(\int_{C_r} J(z)\,dz)/\mathrm{volume}(C_r) \to 1$ (`JacobianNearOneOfSmall.lean:15–48`). On the compact subgroup, block embedding $U(p) \times U(q) \simeq K_\varepsilon$ pushes $\mu_p \times \mu_q$ to probability Haar $\mathrm{dk}(\varepsilon)$ (`KDensA.lean:203–278`), while splitting $\mathrm{KCo}(\varepsilon)$ by sign into $\mathrm{UCo}(p) \times \mathrm{UCo}(q)$ permutes real and complex coordinates and preserves `volume` (`KDensB.lean:166–191`). Applying Lemma 2 to $U(p)$ and $U(q)$ gives $\mathrm{dk}(\varepsilon)(\exp(\mathrm{kMat}\,B_r))/\mathrm{volume}(B_r) \to (\mathrm{volU}(p)\,\mathrm{volU}(q))^{-1}$, hence $d = (\mathrm{volU}(p)\,\mathrm{volU}(q))^{-1}$ (`KdMeasImageProd.lean:54–140`, `OmegaDensityMuCDtr.lean:66–139`). Since $p+q=n$, $2^p 2^q = 2^n$, and $\frac{1}{2}(p(p+1)+q(q+1)-n(n+1)) = -pq$, we have
$$
\frac{\mathrm{volU}(p)\,\mathrm{volU}(q)}{\mathrm{volU}(n)} = \frac{F_n}{\pi^{pq} F_p F_q} = c_{p,q}
$$
(`VolUFactProdMulLe.lean:59–61`). Scaling $\mu_{\rm Polar}(\varepsilon)$ by $c_{p,q}$ yields coordinate density $c_{p,q} d = \mathrm{volU}(n)^{-1}$. Because reindexing by $e$ preserves the $\ell^1$ sum defining `ballU P Q r`, dividing by $\kappa_n$ from Lemma 1 proves `OmegaDensity (muCDtr e ε) (cOmega n)` (`OmegaDensityMuCDtr.lean:141–239`).

**Proof of the theorem.** Sign-splitting of $e$ forces $P = p$, $Q = q$, $P + Q = n$, and $\operatorname{reindex}_{e,e}(J_{P,Q}) = J_\varepsilon$, so matrix reindexing defines a topological group isomorphism `psiC e he1 he2 : UpqT P Q ≃ₜ* UJ ε` (`OmegaDensityUnique.lean:20–115`). Pushing `cd.cd P Q` forward gives a left Haar measure on `UJ ε`, which by Haar uniqueness against $\mu_{\rm Polar}(\varepsilon)$ is $s\,\mu_{\rm Polar}(\varepsilon)$ for some $s \in [0,\infty)$. Multiplying by $c_{p,q} \in (0,\infty)$ and pulling back along `upqMat e` yields $a = \mathrm{ENNR.ofReal}(s) \neq \infty$ such that $\mathrm{cd}.\mathrm{cd}(P,Q)(E)\,c_{p,q} = a\,\mu_{\rm CDtr}(e,\varepsilon)(E)$ for all measurable $E \subseteq \mathrm{UpqT}(P,Q)$ (`key`, `:187–215`). Lemmas 2 and 3 give both `cd.cd P Q` and $\mu_{\rm CDtr}(e,\varepsilon)$ the same $\Omega$-density $c_\Omega(n) \in (0,\infty)$. Applying Lemma 1 gives $c_\Omega(n)\,c_{p,q} = a\,c_\Omega(n)$, whence $a = c_{p,q}$ and $\mathrm{cd}.\mathrm{cd}(P,Q)(E) = \mu_{\rm CDtr}(e,\varepsilon)(E)$ since $0 < c_{p,q} < \infty$. Evaluating at $E = \{g : \operatorname{reindex}_{e,e}(g.\mathrm{mat}) \in \mathrm{Subtype.val} '' A\}$ completes the proof. [Lean, read] A2, `OmegaDensityUnique.lean:187–215,298–337`.

**Remarks: nonempty witnesses, consumer constant direction, counter-controls, and classical attribution.**

1. *Unconditional witnesses.* The `CDHaar` axioms are inhabited unconditionally by `Examples₂.CD.cdHaar` (`src/Formalism/LocalRingCardinality/SpanPowerMembership/HaarDensityNeZero.lean:207–225`): starting from base Haar measures $\mu_0(P,Q)$ with finite positive $\Omega$-densities $c_0(P,Q) \in (0,\infty)$ and compact total mass $m_N = \mu_0(N,0)(U(N)) \in (0,\infty)$, setting $\mathrm{cd}(P,Q) = \frac{c_0(P+Q,0)}{m_{P+Q}\,c_0(P,Q)}\,\mu_0(P,Q)$ normalizes $(N,0)$ to mass one and gives $(P,Q)$ and $(P+Q,0)$ the common density $c_0(P+Q,0)/m_{P+Q}$. Likewise `SignSplitEquivInl.lean:193–249` constructs for every $(n,\varepsilon)$ a canonical sign-splitting equivalence `e0 ε` and a strictly positive real scalar `cdScaleOf cd n ε > 0` satisfying `cdScaleTie` across all sign-splitting bijections. [Lean, read]
2. *Real consumers and direction of the scale constant.* Four archive wrappers call `muCD_eq_cd_vol` directly, each instantiating $e$ with a concrete sign-splitting bijection (`plusFirst ε`, `signEquiv ε`, or `e0 ε`) and combining the theorem with `cdScaleTie` via measure extensionality to obtain
   $$
   \mu_{\rm CD}(\varepsilon) = s(n,\varepsilon)\,\mu_G(n,\varepsilon),\qquad s(n,\varepsilon) > 0.
   $$
   Specifically: (i) `src/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraFormalDegreeCompactDualLargeGaps.lean:29–40,53–106` (`muCD_eq_scaled` $\to$ `fdeg_gap`, with `muCD_eq_scaled` also called in `src/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/NormIndOfSteps.lean:49`) feeds `FormalDegreeEqHarishChandraOfGap.lean:11–35` (`dsig_eq_fdegHC_of_gap`), supplying `D.dsig` and `A.deg` in §9.4.26; (ii) `src/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FormalDegreeGap/HCFdegRGapHolds.lean:16–35,83–112` (`muCD_eq_smul` $\to$ `hCFdegRGap_holds : HCFdegRGap`) supplies the universal large-gap degree package consumed in `src/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/HCFdegRGap.lean:10–19`, `DimensionBoundOfGapUniform.lean:37–98` and `DimensionFamilyOfWeylMultiplicity.lean:41–108` in `FormalDegreeGap/`, and `src/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeFamilyOfGappedMultiplicity.lean:67–206`, where the local Haar scale $s(n,\varepsilon)\mu_G$ cancels against the global CM/Siegel fundamental-domain volume built from $\prod_\rho \mathrm{cd}.\mathrm{cd}(P_\rho, Q_\rho)$ (`src/Development/AbelianVarietyTheory/Definitions/Foundations/CdScaleTieIff.lean:24–68`); and (iii)–(iv) `src/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/FdegUniqG.lean:38–63` (`muCD_eq_cdScale`) and `src/Formalism/LocalToGlobal/SiegelLatticeTheory/WeightedGaugeFactors/FactsFD.lean:15–22` (`cdScale_eq_muCD`) supply the Siegel–Bessel uniqueness and weighted gauge-factor bridges. Notice the direction of $s = s(n,\varepsilon)$: because $\int |\langle w,\sigma(g)v\rangle|^2\,d(s\mu_G) = s\int |\langle w,\sigma(g)v\rangle|^2\,d\mu_G$, multiplying $\mu_G$ by $s$ *divides* the Schur formal degree by $s$. On the scaled measure $s(n,\varepsilon)\mu_G = \mu_{\rm CD}$ the calibrated degree is $V(\lambda)/F_n$ with no extra factor; on unscaled $\mu_G$ it is $s(n,\varepsilon)\,V(\lambda)/F_n$. [Lean, read]
3. *What the nonsingularity, normalization, and sign-splitting premises control.*
   - *Dropping `cd.prob N`:* Scaling `cdHaar` by $\alpha > 0$ ($\alpha \neq 1$) preserves `haar` and `trick` (with shared density $\alpha\,c_\Omega(P+Q)$), but changes the compact mass to $\alpha$. Then $\mathrm{cd}_\alpha(P,Q) = \alpha\,\mu_{\rm CDtr}$, shifting $s(n,\varepsilon)\mu_G$ to $\alpha\,\mu_{\rm CD}$ and dividing every calibrated formal degree by $\alpha$ (for $\alpha = \mathrm{volU}(2) = 4\pi^3$ in the first example, $\lambda=(101/2,1/2)$ gets degree $50/(4\pi^3)$ instead of $50$).
   - *Dropping positivity or nondegeneracy:* Omitting $t_{1,j} > 0$ in `triPos N` while keeping invertibility lets diagonal signs $S \in \{\pm 1\}^N \le U(N)$ act via $(kS, SR)$, making `qrMap` $2^N$-to-$1$ and miscalibrating $C$ to $\mathrm{volU}(N)/2^N$ (or creating an infinite-measure $U(1)^N$ torus fiber for complex diagonals); omitting $\det Z \neq 0$ collapses $U(N) \times \{0\}$ onto $Z=0$ where $|\det Z|^{-2N}$ blows up; and omitting $d \neq 0$ or $b \neq \infty$ in Lemma 1 allows $0 = a \cdot 0$ or $\infty = \infty$ to hold for arbitrary $a > 0$.
   - *Dropping sign-splitting on $e$:* Even when $P + Q = n$, taking $P=2, Q=0$ against $\varepsilon = (+,-)$ maps $J_{2,0} = I_2$ to $I_2 \neq J_\varepsilon$, sending $\begin{pmatrix}0&1\\1&0\end{pmatrix} \in U(2)$ outside $U(1,1)$ while $\mu_{\rm CD}(+,-)(U(1,1)) = \infty \neq 1 = \mathrm{cd}(2,0)(U(2))$. Even at matching $(P,Q)=(2,1)$ and $\varepsilon=(+,-,+)$, the non-splitting map $\mathrm{inl}\,0\mapsto 0, \mathrm{inl}\,1\mapsto 1, \mathrm{inr}\,0\mapsto 2$ sends $J_{2,1}$ to $\operatorname{diag}(1,1,-1) \neq \operatorname{diag}(1,-1,1)$, so compact $0,1$ rotations leave $U(+,-,+)$. [Expository]
4. *Classical attribution and scope.* The invariant volume $\mathrm{volU}(N) = 2^N\pi^{N(N+1)/2}/F_N$ goes back to Hurwitz (1897) and is placed in the general Chevalley-exponent product by Macdonald (1980). Its evaluation by integrating the matrix Gaussian against the complex triangular Jacobian $\prod_{j=0}^{N-1} t_{jj}^{2(N-j)-1}$ appears explicitly in Edelman (1989, §3.2–3.3, Theorem 3.1). Matching noncompact and compact-dual Haar measures at the identity through $\mathfrak p \mapsto i\mathfrak p$ with probability on $K$ and unit-mass compact-dual symmetric space $M/K$ is the Hirzebruch proportionality normalization (Hirzebruch 1958; Atiyah–Schmid 1977, §3, (3.6)–(3.16)), combined with standard Cartan/Iwasawa Haar decompositions (Knapp 2002, Ch. V & VIII). No new measure-theoretic theorem is claimed; the archive contributes a self-contained Lean formalization tailored to the $\ell^1$-ball `OmegaDensity` interface and arbitrary sign-splitting reindexings via Besicovitch differentiation. [Paper] [Hurwitz, *Nachr. Ges. Wiss. Göttingen* (1897), 71–90](https://eudml.org/doc/58382) · [Hirzebruch (1958), pp. 129–144](https://www.math.uni-bonn.de/people/hirzebruch/publications/) · [Atiyah–Schmid, *Invent. Math.* 42 (1977), pp. 12–14](https://www.math.utah.edu/~ptrapa/math-library/schmid/atiyah-schmid.pdf) · [Macdonald, *Invent. Math.* 56 (1980), 93–95](https://doi.org/10.1007/BF01392542) · [Edelman (1989), pp. 31–35](https://dspace.mit.edu/handle/1721.1/14322) · [Knapp (2002), pp. 535–540](https://doi.org/10.1007/978-1-4757-2453-0)

Author-level local R3 covers `OmegaDensityUnique`, the entire `FormalDegree/HaarVolumes/` directory, `VolUFactProdMulLe`, `DataCD`, `HaarDensityNeZero`, `SignSplitEquivInl`, and the four direct consumer bridges listed above. [Polar Haar invariance (§9.4.6)](#946-polar-haar-measure-and-the-discrete-series-integrability-bound) and the translation-ray calibration (§9.4.26) are consumed at their previously recorded scope, while universal `LowestKTypeMultiplicity.HCFdeg`, `AllHyp.s47`, full `GoodS` construction, and `Main` call-graph reachability remain unchanged. Community Lean kernel replay, same-source initial review, different-source mathematical audit, and peer review of the RH argument are accounted separately. [Source and verification record](../sources/SOURCES.md#chapter-9-compact-dual-coordinate-density-and-haar-normalization)

---

### 9.4.28 How the tensor sandwich determines a one-step formal-degree ratio

The [tensor characteristic identities companion](09-tensor-characteristic-identities.md) derives the shifted annihilators for the standard and dual coordinate operators using a cyclic lowest vector and the two invariant filtrations.

A translation ray needs a recurrence before its limiting calculation can determine a constant. The step in [§9.4.26](#9426-recovering-the-formal-degree-constant-from-a-translation-ray) compares two discrete-series representations on one Haar measure. Its source is a tensor projection. Tensoring with the defining representation gives an upper bound for the forward degree ratio. Tensoring back with the dual gives an upper bound for the reciprocal, so both bounds are attained. The compact-dual density of [§9.4.27](#9427-paying-the-shared-compact-dual-haar-normalization-from-coordinate-densities) is a separate input to the calibration. [Lean, read]

**Two examples.** Use zero-based indices and keep the sign vector fixed. On $U(1,1)$ take $\varepsilon=(+,-)$, $\mu=(101/2,1/2)$, $s=0$, and $h=50$. The coordinates minus $1/2$ are integers. The source gap is $50$ and the two shifted gaps are $51$ and $49$, both at least $h-1$. All three parameters strictly decrease. Here the threshold plus one is $33+8\sqrt2<45$ since $\sqrt2<3/2$. The lowest compact weights are $(51,0)$, $(52,0)$ and $(50,0)$, respectively, since $\rho_C=0$ and $\rho_N=(1/2,-1/2)$. The defining step has $\operatorname{ratioV}(\mu,0)=51/50$ and the return has ratio $50/51$. The dual step from the same source has ratio $49/50$ and its defining return has $\operatorname{ratioV}=50/49$. Both return applications can use $h=49$. By §9.4.26 the degrees on $\mu_{\mathrm{CD}}$ are $50,51,49$, so on the single measure $\nu=2\mu_{\mathrm{CD}}$ they are $25,51/2,49/2$. The two products of forward and return ratios are one. [Expository]

On $U(2,1)$ choose the interleaved signature $\varepsilon=(+,-,+)$, $\mu=(140,65,0)$, $s=1$, and $h=65$. The lattice offset is $1$, and the ordered gaps $(01,02,12)$ are $(75,140,65)$, $(74,140,66)$ and $(76,140,64)$ for the source, defining step and dual step. The first and last gaps are noncompact. The threshold plus one is $49+8\sqrt2<61$, so $h-1=64$ also works as the source height for each return. All parameters strictly decrease. Both half-sums are $(1/2,0,-1/2)$, so the three lowest compact weights are the parameters themselves. For the defining step the two factors using slot $1$ are $(-74)/(-75)$ and $66/65$. For the dual step they are $(-76)/(-75)$ and $64/65$. Thus the defining and dual ratios are $4884/4875=1628/1625$ and $4864/4875$. At the defining target the dual return has factors $(-75)/(-74)$ and $65/66$, giving $4875/4884$. At the dual target the defining return has factors $(-75)/(-76)$ and $65/64$, giving $\operatorname{ratioV}=4875/4864$. The compact root $02$ contributes $140$ at each endpoint. The inherited compact-dual degree formula gives $140\cdot4875/2=341250$, $140\cdot4884/2=341880$, and $140\cdot4864/2=340480$. On $\nu=2\mu_{\mathrm{CD}}$ the degrees are $170625,170940,170240$, with the same four ratios. In both examples the gapped model supplies give the original $\operatorname{IsDS}$ witnesses at all three parameters. The selected compact highest-weight vectors can be taken to be unit vectors. The numerical degrees here use the previously calibrated formula. [Expository]

**Definitions and the unit-step theorem.** Write $G=\mathrm{UJ}(\varepsilon)$ for the archive's group preserving $J_\varepsilon=\operatorname{diag}(\pm1)$, and $\mu_G=\texttt{Formalism.REAL.muG}\ \varepsilon$ for its fixed Haar measure. Let $p,q$ count the signs and $q_0=\min(p,q)$. The condition $\operatorname{GapAtLeast}(\varepsilon,\mu,h)$ requires $h\le|\mu_i-\mu_j|$ for every pair of opposite signs. A Harish–Chandra parameter is strictly decreasing with $\mu_i-(n-1)/2\in\mathbb Z$ at every index. Put
$$
\begin{aligned}
T_\varepsilon&=\max\{npq+1,\ 16nq_0+8\sqrt{2q_0}\},\\
\mu'&=\operatorname{shiftF}(b,\mu,s)=\mu+\delta_b e_s,\qquad
\delta_{\rm false}=1,\quad\delta_{\rm true}=-1,\\
R_b(\mu,s)&=\operatorname{ratioF}(b,\mu,s)=
\prod_{i\ne s}\frac{\mu_s+\delta_b-\mu_i}{\mu_s-\mu_i}.
\end{aligned}
$$
Here $T_\varepsilon$ is `thrStar`. The branches of $R_b$ are `ratioV` and `ratioVd`, respectively. The tensor actions are on the defining module and its algebraic dual. Both actions keep the same group, sign vector and coordinate index. [Lean, read] (`IsInfUnitary.lean:88–96`, `PsiExistsStatement.lean:44–47`, `Transported.lean:9–11`, `HidaSetting.lean:15–31`, `Residue.lean:11–15`.)

**Lemma (one unit shift on a common Haar measure).** Fix any $n$, $\varepsilon$, $\mu$, real $h$, $s\in\operatorname{Fin}n$ and Boolean $b$. Assume $p,q\ge1$, $\operatorname{IsHCParam}(\mu)$, $\operatorname{GapAtLeast}(\varepsilon,\mu,h)$, $T_\varepsilon+1<h$ and $\operatorname{StrictAnti}(\mu')$. Let $\sigma,\sigma'$ act on complex inner product spaces and satisfy the archive's $\operatorname{IsDS}(\varepsilon,\mu,\sigma)$ and $\operatorname{IsDS}(\varepsilon,\mu',\sigma')$. For one Haar measure $\nu$ on $G$, if $\operatorname{IsFdeg}(\nu,\sigma,d)$ then $\operatorname{IsFdeg}(\nu,\sigma',d R_b(\mu,s))$. The $\operatorname{IsDS}$ predicates include completeness, nontriviality, continuous unitary irreducibility, square-integrable coefficients on $\mu_G$, and a lowest compact type of the specified weight and minimal shifted norm. The $\operatorname{IsFdeg}$ predicate includes positivity and the integrable four-vector Schur identity. In the defining direction the lemma is `fdeg_ratio_V`. [Lean, read] (`SandwichA.lean:141–186`, `Sandwich.lean:17–26`, `RelevantZeroGramTerms.lean:30–76`.)

**Proof, from shift to model.** The new difference between any two coordinates changes by $0$ or $\pm1$. The reverse triangle inequality therefore gives the original opposite-sign gap test with $h-1$ at the target. The two thresholds used for the models are $T_\varepsilon<h$ and $T_\varepsilon<h-1$. The shifted coordinate still lies in the required lattice, and the separately assumed strict decrease completes $\operatorname{IsHCParam}(\mu')$. In particular the two lists of coordinates are injective. The gap condition ranges only over opposite signs and cannot by itself certify the behavior of adjacent coordinates of the same sign. [Lean, read] (`SandwichA.lean:96–160`.)

For each endpoint $\lambda$, `HW.kType_exists` gives a compact type $T$ of weight $\operatorname{lowK}(\varepsilon,\lambda)$ with unit vector $v_0=T.w$. In `swA_model`, `S7.exists_mu` gives the auxiliary integer tuple $m$ for this endpoint and the kernel is $\Psi=\texttt{PsiM}\,T\,m$. The $npq+1$ bound gives `StdGap`, which consists of strict ordering and a gap witness strictly above $npq+1$. The other threshold implies the ordinary $L^2$ condition at $8nq_0$ and the weighted estimate at $8nq_0+8\sqrt{2q_0}$. The named equivariance, identity, smoothness, Casimir and ordinary $L^2$ supplies give `IsPsiFor`. The exponential formula gives positivity on $\exp(\mathfrak p_\varepsilon)$, `weighted_datum` gives $L^2(\mu_G)$ for every generated matrix coefficient multiplied by $\sqrt{\texttt{hs}(g)}$, and `hasGelfandChar_sigLam` gives the Gelfand character on that same generated space. Here `hs` is the squared Frobenius norm. Write $D$ for the smooth right-regular domain, $E$ for its derived action and $M,M'$ for the two algebraic spaces `genSub` from the lowest-type data `datumV`. Their closures carry the two `sigLam` models. The unit seed vectors are nonzero. The model nontriviality supplied by `isDS_sigLam` also provides nonzero test vectors in both closures for `fdegOf`. [Lean, read] (`SandwichA.lean:24–56,150–169`; deeper kernel, estimates and model existence enter by the named calls.)

**Proof, the tensor projection and its trace.** On $M^n=\texttt{tensSub}(M)$ write $A=\texttt{eeF}(b,E)$ and $z_s=\delta_b\mu_s+(1-n)/2$. The nonzero occurrence used in `occ_exists` starts with the compact Pieri map into the defining or dual tensor. The compact weight shifts by the same $\delta_b e_s$ because the two root half-sums depend only on $\varepsilon$. Positivity gives a strictly positive trace of the compressed kernel pairing. If all pairings with the fixed nonzero seed of the target vanished, compact equivariance would spread this vanishing to the whole target compact type, contradicting that trace. The resulting nonzero $L^2$ pairing gives a nonzero map to $M'$ by projecting the tensor coefficient onto the target model. The algebraic adjoint construction gives an injective $(\mathfrak g,K)$-map $\iota:M'\to M^n$ on the indicated generated spaces. On its image the tensor Casimir is the target Casimir. The tensor identity $C_{\rm tensor}=C_{\rm source}+n+2A$ and the shift identity $\operatorname{casVal}(\mu')-\operatorname{casVal}(\mu)=n+2z_s$ put the image in the $z_s$ eigenspace. [Lean, read] (`CoefEmbed.lean:49–68`, `OccBLowKShiftF.lean:72–89`, `OccCExistsPs.lean:66–end`, `OccDAdj.lean:145–155`, `OccDTensKStable.lean:51–76`.)

The weighted tensor unitarization supplies a positive form for the spectral decomposition. On a finite-dimensional invariant subspace containing the tensor of the lowest type, symmetry gives a polynomial annihilator with distinct real roots. Commutation with the tensor derived action propagates that polynomial identity to all of $M^n$. Interpolation then gives an idempotent $P$ for $z_s$, fixing that eigenspace and annihilating the other eigenspaces. If $z_s$ is absent the interpolating projection is zero. For the trace calculation there is also the signed form
$$
 B(f,f')=\sum_i J_{\varepsilon,ii}\langle f_i,f'_i\rangle.
$$
The operator $A$ is symmetric for $B$. Distinct real eigenspaces are $B$-orthogonal by $(a-a') B(f,f')=0$ on vectors of eigenvalues $a,a'$. Hence $P$ is $B$-symmetric and $P\iota=\iota$. [Lean, read] (`Decomp.lean:14–76`, `DecompA.lean:91–120,138–212`, `TraceFormula.lean:223–288`.)

For a tensor endomorphism $Q$, $\operatorname{ptr}Q$ is the sum of its diagonal slot maps. Commutation and the scalar endomorphism lemma make $\operatorname{ptr}P_a=c_a I$ on $M$ for each spectral projection. For each integer $k\ge0$, compare $\operatorname{ptr}A^k$ by the spectral decomposition and by the Gelfand character. The former gives $\sum_a c_a a^k$, and the latter gives $\sum_i r_i z_i^k$ where
$$
r_i=\prod_{j\ne i}\frac{z_i-z_j+1}{z_i-z_j}.
$$
The character side uses the coefficient of $X^{k+1}$ in $\prod_i(1+X/(1-z_iX))-1$. Its expansion into $\sum_i r_i X/(1-z_iX)$ follows by repeatedly using $g_j-g_i=(z_j-z_i)g_jg_i$ for $g_i=X/(1-z_iX)$. A nonzero vector in $M$ lets us equate the scalar coefficients. Evaluating the polynomial which is one at $z_s$ and zero at every other point in the union of the two finite sets isolates the mass there. The injectivity of the $z_i$ gives $\operatorname{ptr}P=R_b(\mu,s)I$. For the dual branch, $z_i-z_j=-(\mu_i-\mu_j)$ accounts for the minus sign in the numerator. [Lean, read] (`PtrScalar.lean:158–166`, `Residue.lean:17–117`, `Resolvent.lean:59–97`, `PoleMatchA.lean:72–156`, `MomentMatch.lean:9–46`, `PoleMatch.lean:13–39`.)

**Proof, the Schur bound and its equality case.** The Schur step uses the source model’s degree and integrability on $\mu_G$ as in the [conditional pairing of §9.4.8](#conditional-schur-orthogonality-and-formal-degree). Let $d_1,d_2>0$ be the model degrees on $\mu_G$. Fix a nonzero $y$ in the source lowest type inside $M$, distinct in role from the test vectors used for `fdegOf`. The map $\Phi_y=\texttt{tfPh}$ assigns to a tensor its vector of coefficients against the single-slot vectors $e_i\otimes J_{\varepsilon,ii}y$ in the tensor action. It takes values in $L^2(G,\mu_G)^n$ with the coordinatewise right regular action $\rho$. Write $J$ for the sign operator on that Hilbert space. Pointwise preservation of the signed form by the defining or dual group matrix, followed by source Schur orthogonality on that Haar, gives
$$
 \langle \Phi_y(f),J\Phi_y(f')\rangle
 = B(f,f')\frac{\|y\|^2}{d_1}.
$$
Taking $f$ to be the coordinatewise sign change of $f'$ shows that $\Phi_y(f')=0$ forces the sum of the squared norms of all slots of $f'$ to be zero. Thus $\Phi_y$ is injective on $M^n$. Weighted integrability ensures that the coefficients used here are genuine $L^2$ classes. [Lean, read] (`TraceFormulaC.lean:94–127`, `TraceFormulaD.lean:30–72`, `TraceFormulaF.lean:96–125`, `TraceFormulaI.lean:11–53`.)

Let $H_P$ be the closed span of $\Phi_y(PM^n)$ and let $H'$ be the closure of $\Phi_y(\iota M')$. The first is $\rho$-invariant by the coefficient intertwining on the smooth domain. Specifically the projected tensor of the lowest type is finite dimensional, is stable under the compact derived operators, and has one Casimir scalar $\operatorname{casVal}(\mu)+n+2z_s$. Its generated space is the image of $\Phi_y P$, so the archive's stable-closure lemma applies. The image of the target lowest type under $\Phi_y\iota$ is nonzero, has the same compact type and Casimir as the target, and generates the image of $M'$. The model equivalence and Schur transport give degree $d_2$ on $H'$. It is contained in $H_P$ since $P\iota=\iota$. [Lean, read] (`TraceFormulaG.lean:71–191`, `TraceFormulaM.lean:12–88`, `TraceFormula.lean:168–209`.)

Set $N=\|y\|^2$, $\kappa=d_1/N$, $u_i=\Phi_y(P(e_i\otimes y))$, and $W_i=\kappa\,\operatorname{proj}_{H_P}Ju_i$. The coefficient representation and trace identity are
$$
 v_i(g)=\langle W_i,\rho(g)v\rangle\quad\text{a.e. for }v\in H_P,
 \qquad
 \operatorname{ptr}P=\frac{\sum_i\|W_i\|^2}{d_1}I.
$$
For the first identity, $J\Phi_y(\eta-P\eta)$ is orthogonal to $H_P$ by the signed Schur formula and $B$-symmetry of the idempotent. Taking $\eta=e_i\otimes y$ in the formula, using right translation on $\Phi_y(Pf)$, replacing the test $\eta$ by $P\eta$ and cancelling $N/d_1$ gives the coordinate identity on generators. It extends linearly, then to the closure by using an $L^2$-convergent sequence. For the finite coordinate family, one strict subsequence converges almost everywhere outside a single null set. The same indices preserve the norm convergence on the coefficient side. [Subsequence theorem and closure argument](02-functional-equations-and-primitive-characters.md#convergence-in-measure-ae-subsequence) For the second identity, write $\operatorname{ptr}P=rI$. Pairing its diagonal slots against $y$ and using $P^2=P$ and signed symmetry gives $rN=\sum_i J_{\varepsilon,ii}\langle u_i,W_i\rangle$. Inversion invariance of $\mu_G$, the coordinate identity, unitarity and $J\rho=\rho J$ transpose the two slot indices with conjugation:
$$
 \langle (u_i)_j,(W_i)_j\rangle
 =\overline{\langle (u_j)_i,(W_j)_i\rangle}.
$$
Indeed after $g\mapsto g^{-1}$ both coefficient factors transpose by moving $\rho(g)$ to the other argument. For the factors involving $u_i$, move the orthogonal projection and $J$ as well, using invariance of $H_P$. Summing with the signs gives $\sum_i\overline{\langle Ju_i,W_i\rangle}=\sum_i\|W_i\|^2/\kappa$. Cancelling $N$ gives the stated trace identity. This step converts the signed trace calculation to a sum of ordinary squared Hilbert norms. [Lean, read] (`TraceFormulaH.lean:11–284`, `TraceFormulaF.lean:20–66`, `TraceFormulaB.lean:9–30`.)

Project $W_i$ orthogonally onto $H'$, writing $W_i'= \operatorname{proj}_{H'} W_i$. For a nonzero $v\in H'$, invariance lets $W_i'$ replace $W_i$ in the coordinate identity. Integrating its squared modulus gives $\|v_i\|^2=\|W_i'\|^2\|v\|^2/d_2$. Sum over $i$ and cancel $\|v\|^2$ to obtain $\sum_i\|W_i'\|^2=d_2$. Pythagoras then gives the exact bound with its nonnegative remainder
$$
 R_b(\mu,s)=\frac{d_2}{d_1}+
 \frac{\sum_i\|W_i-W_i'\|^2}{d_1}.
$$
If equality holds, each $W_i$ belongs to $H'$. For $v\in H_P$, the residual $v-\operatorname{proj}_{H'}v$ has every coordinate zero almost everywhere by the same coefficient representation and invariance of $H'$. This gives $H_P=H'$. To recover equality on the algebraic domain, put any $f\in M^n$ in a finite-dimensional $K$-stable subspace of $M^n$. Its image under $\Phi_y P$ is finite-dimensional and $K$-stable in $H'$. The [target $K$-finite recovery lemma](#9430-recovering-the-k-finite-vectors-of-the-generated-closure) `data_kfin_le` puts that image in the generated space of the target datum. Write $\Phi_y(Pf)=\Phi_y(\iota x)$ there with $x\in M'$, and use injectivity to obtain $Pf=\iota x$. In particular a $z_s$ eigenvector, which $P$ fixes, already belongs to the image on the generated domain. [Lean, read] (`TraceFormulaJ.lean:9–85`, `TraceFormula.lean:129–221`, `TraceFormulaM.lean:90–148`.)

**Proof, returning in the dual direction.** Run the same construction starting at $\mu'$ with Boolean $\neg b$ and index $s$. It uses the primed weighted coefficient and Gelfand data, the two original model thresholds in reversed order, and the opposite tensor. It recovers $\mu$ because the increments have opposite signs. The second bound is $d_1/d_2\le R_{\neg b}(\mu',s)$. For every $i\ne s$, the forward numerator is the backward denominator and the forward denominator is the backward numerator. Both are nonzero, hence $R_b(\mu,s)R_{\neg b}(\mu',s)=1$. Since $d_1,d_2$ are positive, the two bounds give
$$
 R_b(\mu,s)\le\frac{d_2}{d_1}\le R_b(\mu,s).
$$
The result fixes the ratio and triggers the equality case just proved. The proof of `cc_gk` returns both the algebraic eigenspace description and the ratio. [Lean, read] (`CcARatioZero.lean:26–67,82–141`, `Residue.lean:219–235`.)

**Proof, transport to the caller's Haar measure.** The two gapped model equivalences give equivariant complex linear isometries from the models to $\sigma,\sigma'$ respectively. On the identical $g\in G$ they preserve each four-vector matrix coefficient and inner product, so Schur's full identity pulls back on the source and pushes forward on the target. Haar uniqueness gives $\nu=c\mu_G$ with $c>0$ on the fixed $G$. A change of measure multiplies each coefficient integral by $c$, giving model degrees $d_1/c$ and $d_2/c$. For a nonzero test vector $w$ the diagonal integral is $\|w\|^4/d$, so the pulled-back input degree $d$ equals $d_1/c$. The same $c$ therefore gives $dR_b=(d_1/c)(d_2/d_1)=d_2/c$. Pushing forward proves the four-vector target identity. [Lean, read] (`SandwichA.lean:58–94,167–186`, `FdegTransfer.lean:14–23,40–58`.)

**Remarks.** At $h=T_\varepsilon+1$ the bound on the target supplied by the shift is only $h-1=T_\varepsilon$. The invocation of `swA_model` there needs a strict inequality. A separate larger gap witness can rescue a particular pair. With the large-gap threshold omitted entirely, take $(5/2,1/2)$ on $(+,-)$ with $h=2$, and add at slot $1$. The target $(5/2,3/2)$ is still regular on the same lattice, but its gap $1$ cannot supply even the target `StdGap` witness above $3$. With the strict ordering of the target omitted, take $\varepsilon=(+,+,-)$, $\mu=(70,69,0)$, $h=69$ and add at slot $1$. The mixed gap remains at least $68$, but the target is singular, the forward factor at $0$ is zero and the reverse denominator there is zero. These diagnose failures of the indicated proof steps. At $\nu=0$ any nonzero test vector has zero diagonal integral, contradicting the positive-degree Schur identity, so this deletion also destroys the input degree witness. If two different positive measures are used instead, the true ratio acquires the factor $c_{\mathrm{source}}/c_{\mathrm{target}}$. For instance the rank-two step from $\mu_{\mathrm{CD}}$ to $2\mu_{\mathrm{CD}}$ gives $51/100$ instead of $51/50$. [Expository]

The actual degree consumer `fdc_step` calls `fdeg_ratio_V` with $\nu=\mu_{\mathrm{CD}}$ and additionally requires gap at least $h$ at both endpoints for its existence and choice-independence steps. Other direct consumers of `cc_gk` use its algebraic result. `cns_term` uses surjectivity onto the eigenspace, `cns_ofSum_core` uses the embedding, and `regular_term_bound` uses the embedding and the full eigenspace identification in `form_cc`. [Lean, read] (`FormalDegree/FdConsA.lean:128–141`, `ConsumerA.lean:139–153`, `ConsumerB.lean:127–140`, `InfinitesimalDecay/SquareIntegrableGeneratedVectors.lean:125–136`.)

Gould's characteristic-matrix calculation already gives the two algebraic trace products. In his notation the matrices are $(E_{ij})$ and $(-E_{ji})$, so they correspond to the archive's dual and defining operators after a sign change in each case. His roots $\alpha_i=\lambda_i+n-i$ in one-based indexing are the Harish–Chandra coordinates plus a common shift when $\lambda$ here denotes his highest weight. That common shift cancels in each factor of the trace products on p. 408. [Paper] [Gould, §§2–3, pp. 403–408](https://doi.org/10.1017/S1446181100001784)

Harish-Chandra's discrete-series degree formula already gives the numerical ratio as the quotient of all positive-root products with the same Haar normalization. Atiyah–Schmid's Theorem (8.1) gives that formula for the finite-center semisimple group with compact Cartan and a regular shifted-lattice parameter. On $SU(p,q)$ subtract the coordinate mean to represent restriction of the parameter. The integral character part and half-root sum both restrict to the compact torus there. The root values are still $\mu_i-\mu_j$. The pushforward under $U(1)	imes SU(p,q)	o U(p,q)$ of probability Haar on the circle times a fixed Haar on the semisimple group gives one Haar measure for both representations. The scalar central character cancels in coefficient products, and the restriction is irreducible because the product map is onto. This keeps the degree ratio on passing to $U(p,q)$. Their §8 also gives a finite-dimensional and dual translation precedent in the form of a character comparison using an extremal finite-dimensional weight, with the specific scaling $\lambda\mapsto m\lambda$ in (8.10). Zuckerman's appendix gives the dominant integral translation functors and their composition. The numerical recurrence is thus a classical specialization. The archive's signed partial-trace and Schur equality argument explains how its own local consumer obtains it. [Paper] [Harish-Chandra, §37 and Theorem 16](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6013-11511_2006_Article_BF02392813.pdf) · [Atiyah–Schmid, pp. 41–47](https://www.math.utah.edu/~ptrapa/math-library/schmid/atiyah-schmid.pdf#page=41) · [Zuckerman, pp. 493–495](https://www.math.stonybrook.edu/~aknapp/pdf-files/annals1982.pdf) · [Source ledger](../sources/SOURCES.md#chapter-9-unit-shift-tensor-sandwich)

The seed integrability used by both tensor directions is proved in [§9.4.29](#9429-polar-bounds-for-the-weighted-psim-kernel). [Open] Model existence and equivalence, the separate Casimir and Gelfand supplies, and the domain and stability suppliers enter through the named calls. The [conditional ratio from `HCFdeg`](#947-formal-degree-ratios-under-a-shift-of-the-parameter) has its own audit and consumer boundary. Separate open checks concern the full `GoodS` supply, universal `HCFdeg`, `AllHyp.s47` and declaration-level reachability from `Main`. [Community] Public archive replay reports remain independent of the local source reading. [Community verification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

### 9.4.29 Polar bounds for the weighted PsiM kernel

The tensor comparison in [§9.4.28](#9428-how-the-tensor-sandwich-determines-a-one-step-formal-degree-ratio) uses genuine $L^2$ classes in both directions. A matrix in the defining or dual tensor factor can grow in the noncompact directions. Its entries are controlled by the Frobenius norm. The analytic input therefore bounds the seed after multiplication by that norm and accounts for the growth of Haar volume. [§9.4.28](#9428-how-the-tensor-sandwich-determines-a-one-step-formal-degree-ratio)

**Two examples.** Use the original parameters of §9.4.28. Let $t$ be the Euclidean norm of the complex off-diagonal block in the noncompact logarithm, and put $u=\cosh t$. On $U(1,1)$ take $\varepsilon=(+,-)$, $\lambda=(101/2,1/2)$ and $h=50$. The compact and noncompact half-sums are $0$ and $(1/2,-1/2)$. The lowest compact type is the character of weight $(51,0)$ and the shifted integer tuple is $\mu=(51,0)$. The logarithm has eigenvalues $t,-t$ and the leading minors of its exponential are $u,1$. Compact conjugation leaves the minors fixed, and the projection in the one-dimensional type is the identity. The kernel norm is $u^{-51}$ and the squared Frobenius norm of the group matrix is $4u^2-2$. The actual Haar density is $\sinh(2t)/(2t)$ times the flat radial element $2\pi t\,dt$ and the measure scale $a_\nu>0$. Substituting $u=\cosh t$ gives $2\pi a_\nu u\,du$ on $[1,\infty)$. On this one Haar measure the $L^1$ integral, squared $L^2$ norm, and weighted integral at $s=2$ are
$$
\frac{2\pi a_\nu}{49},\qquad
\frac{2\pi a_\nu}{100},\qquad
2\pi a_\nu\left(\frac4{98}-\frac2{100}\right).
$$
These are integrals of $u^{-50}$, $u^{-101}$ and $4u^{-99}-2u^{-101}$ times $2\pi a_\nu$. The archive tests hold since $50>32$ and $50>16+8\sqrt2$. [Expository]

On $U(2,1)$ choose $\varepsilon=(+,-,+)$, $\lambda=(140,65,0)$ and $h=65$. The mixed gaps are $75$ and $65$. Both root half-sums are $(1/2,0,-1/2)$, so the lowest compact weight is $(140,65,0)$ and $\mu=(141,65,-1)$. The compact type is $\operatorname{Sym}^{140}(\mathbb C^2)$ on the positive block and the weight-$65$ character on the negative block. In the original order the noncompact logarithm is
$$
X=\begin{pmatrix}0&b_0&0\\ \overline{b_0}&0&\overline{b_2}\\0&b_2&0\end{pmatrix}.
$$
For $t^2=|b_0|^2+|b_2|^2>0$, the eigenvalues are $t,0,-t$ and $X^3=t^2 X$. The exponential is $I+(\sinh t/t)X+((u-1)/t^2)X^2$. Put $x=|b_0|^2/t^2$. The first minor is $A=1+(u-1)x$. The second is $uA-(u^2-1)x=1+(u-1)(1-x)=D$. The full determinant is $1$. The scalar in the compact average is $A^{-76}D^{-66}$. Since $AD=u+(u-1)^2x(1-x)\ge u$ and $A\ge1$, the kernel norm is at most $u^{-66}$ after normalized positive averaging, uniformly in the angle. At $t=0$ the norm is $1$. [Expository]

For an exact radial expression, take $b=(t,0)$, since compact conjugation acts transitively on the $b$ of fixed length and preserves the kernel norm. The average is diagonal in the normalized monomials of bidegree $(140-j,j)$, by invariance under the diagonal phases. The squared component of the rotated highest unit vector in that monomial is $\binom{140}{j}x^{140-j}(1-x)^j$. Here $x$ is uniform on $[0,1]$: a uniform complex unit vector is a normalized pair of independent complex Gaussians, and the ratio of the first squared norm to their sum is uniform by changing variables in the product of two exponential densities. Thus the norm is the maximum over $0\le j\le140$ of the positive diagonal entries
$$
141\binom{140}{j}\int_0^1 \frac{x^{140-j}(1-x)^j}{(1+(u-1)x)^{76}(1+(u-1)(1-x))^{66}}\,dx .
$$
The factor $141$ is the dimension of the type, and integrating the same numerator against $dx$ with the denominator set to $1$ gives $1$ after this normalization. [Expository]

The three spectral differences give $J=\sinh(2t)/(2t)\cdot(\sinh t/t)^2$. Multiplying by the flat radial element $2\pi^2t^3dt$ gives the Haar pushforward $2\pi^2 a_\nu u(u^2-1)\,du$. Here the original squared Frobenius norm is $4u^2-1$. Using the uniform bound $u^{-66}$, the three original integrals at $s=2$ are bounded respectively by
$$
2\pi^2 a_\nu\left(\frac1{62}-\frac1{64}\right),\qquad
2\pi^2 a_\nu\left(\frac1{128}-\frac1{130}\right),\qquad
2\pi^2 a_\nu\left(\frac4{126}-\frac5{128}+\frac1{130}\right).
$$
For example, the last integrand after the constant is bounded by $(4u^5-5u^3+u)u^{-132}$. These formulas include the origin by continuity. The tests $65>48$ and $65>24+8\sqrt2$ hold. In each group $a_\nu$ is fixed throughout, with probability compact measure in the polar formula and the compact average. [Expository]

**Definitions.** Index from zero. Fix $n$, signs $\varepsilon$, $G=U(J_\varepsilon)$, its compact subgroup $K$, and a Haar measure $\nu$ on $G$. Write $p,q$ for the sign counts, $q_0=\min(p,q)$, and $\rho_i=(n-1)/2-i$. Fix a strictly decreasing $\lambda$ with $\lambda_i-(n-1)/2\in\mathbb Z$ (`IsHCParam`), the integer tuple $\mu$ with $\mu_i=\lambda_i+\rho_i$ (`IsMu`), and a compact type $T$ of highest weight $\operatorname{lowK}(\varepsilon,\lambda)=\lambda+\rho_N-\rho_C$ with unit highest vector $w$. The half-sums $\rho_N,\rho_C$ use opposite-sign and same-sign positive roots, respectively. Fix a real $h$ with $|\lambda_i-\lambda_j|\ge h$ on all opposite signs (`GapAtLeast`), and assume $q_0\ge1$. Put $f(g)=\operatorname{PsiM}(T,\mu)(g)$, with operator norm on $T.V$, and set $\operatorname{hs}(A)=\sum_{i,j}|A_{ij}|^2$. [Lean, read] [Source ledger](../sources/SOURCES.md#chapter-9-weighted-psim-integrability)

**Lemma (polar integrability).** For the fixed data above,
$$
\begin{aligned}
h>16nq_0 &\ \Longrightarrow\ f\in L^1(\nu),\\
h>8nq_0 &\ \Longrightarrow\ f\in L^2(\nu),\\
s\ge0,\quad h>8nq_0+4s\sqrt{2q_0}
&\ \Longrightarrow\ \int_G\|f(g)\|^2\operatorname{hs}(g)^{s/2}\,d\nu(g)<\infty .
\end{aligned}
$$
The last integral is the squared $L^2$ norm of $\operatorname{hs}^{s/4}f$. The three implications use the same $h$, kernel and Haar, and hold for every choice of that data. [Lean, read] (`CasimirCoefficients/Integr.lean:22–133`.)

**Proof.** Let $r=\sqrt{\operatorname{hs}(X)}$ and $c=\sqrt{2q_0}$. The noncompact space $\mathfrak p$ consists of Hermitian matrices with zero same-sign blocks. In sign-block order $X=X(B)=\left(\begin{smallmatrix}0&B\\B^\dagger&0\end{smallmatrix}\right)$ for $B\in\mathbb C^{p\times q}$. The original order is retained when forming minors. With $y_i$ the real eigenvalues of $X(B)$, the actual density in the chart $(k,B)\mapsto k e^{X(B)}$ is
$$
J(X)=\prod_{i<j}S(y_i-y_j),\qquad S(v)=\frac{\sinh v}{v}\ (v\ne0),\quad S(0)=1.
$$
The [polar Haar construction](#946-polar-haar-measure-and-the-discrete-series-integrability-bound) uses $J(X)$, probability compact Haar $dk$ and entrywise Lebesgue $dB$. The lower-entry coordinates `PCoord` and $B$ differ by a permutation and conjugations with absolute real determinant one. The polar Haar theorem and Haar uniqueness give the exact integration rule $d\nu=a_\nu\,dk\,J(X(B))\,dB$ in the chart. `haar_polar_le` uses measurable extension from the closed matrix realization of $G$, Tonelli and additive Haar comparison to implement this change of variables with an upper bound on $J$. The polar Haar density is inherited from the prior polar-coordinate proof. In the two examples the scale may be fixed to the very measure $\nu=2\mu_{\mathrm{CD}}$ used in §9.4.28. The factor of §9.4.27 then gives $a_\nu=2/\pi$ on $U(1,1)$ and $a_\nu=4/\pi^2$ on $U(2,1)$. In this normalization the front factors in the two radial integrals above are $4$ and $8$. [Lean, read] (`PmatIsHermitian.lean:19–43,80–92`, `IntMuCD.lean:122–131`, `PolarHaar.lean:16–38`, `HaarPolar.lean:42–190`.)

As $S(v)=\int_0^1\cosh(av)\,da\le e^{|v|}$, $\log J(X)\le(n-1)\sum_i|y_i|$. The off-diagonal blocks each have rank at most $q_0$, so $X$ has at most $2q_0$ nonzero eigenvalues. Since $\sum_i y_i^2=r^2$, Cauchy–Schwarz gives $\sum_i|y_i|\le cr$. `jac_le_exp` gives $J(X)\le e^{(n-1)cr}$ and `haar_polar_le` uses $e^{ncr}$. Repeated eigenvalues and $X=0$ are included by the value $S(0)=1$. [Lean, read] (`FormalDegree/JacobianLeExp.lean:39–109,111–297`, `JacBound.lean:14–20`.)

For the seed estimate let $D_m=\det((e^X)_{[0,m)})$ for $1\le m\le n$. These minors are positive and $D_n=1$ since $X$ has zero trace. The scalar of `psM` is $\prod_{m=1}^n D_m^{-(\mu_{m-1}-\mu_m)}$ with $\mu_n=0$. For $r>0$ put $\tau=\min(1,1/(cr))$. Diagonalize $X=U\operatorname{diag}(y)U^\dagger$. Cauchy–Binet writes $D_m=\mathbb E e^{Z_m}$ where $Z_m=\sum_{j\in I}y_j$ with probabilities $|\det U_{[0,m),I}|^2$ for $|I|=m$. The mean is $\operatorname{tr}X_{[0,m)}=0$. Write $P=U^\dagger P_m U$ for the conjugate of the first-$m$ coordinate projection. In the generating determinant $\det(U_{[0,m),:}\operatorname{diag}(1+z_i)U_{[0,m),:}^\dagger)$ the coefficients of $z_i$ and $z_i z_j$ are $P_{ii}$ and $P_{ii}P_{jj}-|P_{ij}|^2$. This follows by expanding the determinant of the identity plus the weighted sum of column rank-one operators. They are the one- and two-index inclusion probabilities. The variance is therefore $\operatorname{tr}(P\operatorname{diag}(y)^2)-\operatorname{tr}((P\operatorname{diag}(y))^2)$, which in the original basis is
$$
V_m=\sum_{b<m\le a}|X_{ab}|^2 .
$$
Also $|Z_m|\le cr$. For $|z|\le1$, the exponential series through degree four has absolute remainder at most $|z|^5/100$, by bounding the factorial series tail by a geometric series of ratio $1/6$. The quadratic and cubic terms sum to at least $z^2/3$, and the fourth term dominates the remainder. Hence $\mathbb E e^{\tau Z_m}\ge1+\tau^2 V_m/3$. For $a=\tau^2V_m/3\le1/3$, integration of $(1+x)^{-1}$ gives $\log(1+a)\ge a/(1+a)\ge3a/4$. Convexity of the power $1/\tau$ gives $\mathbb E e^{Z_m}\ge(\mathbb E e^{\tau Z_m})^{1/\tau}$ and hence $\log D_m\ge\tau V_m/4$. [Lean, read] (`DecMoments.lean:122–149`, `DecALogLower.lean:63–92`, `DecLog.lean:16–97`.)

For $m<n$ the exponent differences $\mu_{m-1}-\mu_m$ are nonnegative. In the weighted sum of the $V_m$, each entry with $b<a$ appears from cut $b+1$ through cut $a$, receiving coefficient $\mu_b-\mu_a=(\lambda_b-\lambda_a)+(a-b)$. For a nonzero entry this coefficient is at least $h$ by the opposite-sign condition. The lower-triangular squared mass is $r^2/2$. The last cut vanishes and $\log D_n=0$, including when $\mu_{n-1}<0$. Exponentiation gives $\Phi_M(\mu,e^X)\le e^{-(h/8)\min(r^2,r/c)}$. All minors are $1$ at the origin. The kernel on $k e^X$ is $T(k)$ times the average on $e^X$. This average integrates the nonnegative scalars at $\ell^{-1}e^X\ell$ against conjugates of the rank-one projection onto $w$, with probability Haar and the factor $\dim T$. Conjugation preserves $r$ and $\mathfrak p$. The normalized average of the projections is the identity by compact Schur and trace, so positivity gives operator domination by the same scalar bound times the identity. Left multiplication by $T(k)$ preserves the operator norm. This proves `psiM_dec`. [Lean, read] (`DecSum.lean:91–127`, `PhiDecayCore.lean:24–109,131–202`, `DecPos.lean:128–182`, `ToMKMulInv.lean:38–43`.)

Completing the square gives $\min(r^2,r/c)\ge r/c-1/(4c^2)$ on the whole half-line. Each threshold implies $h\ge0$. With $A_h=e^{h/(32c^2)}$ we get $\|f(k e^X)\|\le A_h e^{-hr/(8c)}$. Left unitarity gives $\operatorname{hs}(k e^X)=\sum_i e^{2y_i}\le n e^{2r}$. Thus the weight costs at most $n^{s/2}e^{sr}$ for $s\ge0$. Multiplying by the Haar bound, the three densities are at most $M e^{-\delta r}$ with the following constants. [Lean, read] (`IntegrA.lean:146–162`, `Integr.lean:29–133`, `IntegrableOfDecayVG.lean:278–302`.)

| Integrand | $M$ | $\delta$ |
|---|---|---|
| $\|f\|$ | $A_h$ | $(h-16nq_0)/(8c)$ |
| $\|f\|^2$ | $A_h^2$ | $(h-8nq_0)/(4c)$ |
| $\|f\|^2\operatorname{hs}^{s/2}$ | $A_h^2 n^{s/2}$ | $(h-8nq_0-4sc)/(4c)$ |

Let $d=2pq$. For $t=\|B\|_F$ one has $r=\sqrt2 t$. The compact factor has mass one. In each row the required inequality gives $\delta>0$, and the norm integral on the original group is bounded by
$$
a_\nu M\,\frac{2\pi^{pq}}{(pq-1)!}\,\frac{(d-1)!}{(\sqrt2\,\delta)^d}.
$$
The sphere area follows by computing the Euclidean Gaussian integral both as a product of planar Gaussians and radially. Integration by parts gives $\int_0^\infty t^{d-1}e^{-\sqrt2\delta t}dt=(d-1)!/(\sqrt2\delta)^d$. In `IntegrA` the finiteness proof uses the entrywise supremum norm $\|B\|\le r$. For $N=d+1$ and $\eta=\min(1,\delta/(N+1))$, the exponential is bounded by $\eta^{-N}(1+\|B\|)^{-N}$ since $\eta(1+t)\le e^{\delta t/(N+1)}$ for $t\ge0$. The pinned Mathlib finite-integral theorem applies with $N>d$. The explicit sphere-area bound uses the Euclidean radius with the exact normalization above. [Lean, read] (`IntegrA.lean:35–144`.) [Expository] (explicit integral bound.)

In Lean the local smooth extension supplies continuity after composition with `toM`. In the polar formula one can also see continuity directly: $P=(g^\dagger g)^{1/2}$ and $k=gP^{-1}$ depend continuously on $g$. The minors of $\ell^{-1}P\ell$ stay positive, and the integrand in the compact average is jointly continuous in $P$ and $\ell$. On a compact neighborhood of any positive $P$ this gives uniform continuity over $\ell\in K$, so the integral is continuous in operator norm. Its finite-dimensional target makes this strongly measurable, including almost-everywhere strong measurability for each $\nu$. The squared norm and the nonnegative real power of the continuous function `hs` give a continuous weighted integrand, including the constant power at $s=0$. Together with the finite norm integrals this proves Bochner $L^1$, the square-norm criterion for `MemLp` at $2$, and integrability with the original weight. [Lean, read] (`LholClmEventually.lean:57–75`, `Integr.lean:35–37,67–104`.) [Pinned supplies](../sources/SOURCES.md#chapter-9-weighted-psim-integrability)

**Remarks on the endpoints.** In the first example, keep $h=50$ and choose $s_0=34/(4\sqrt2)$. Then $\delta=0$ in the third row, and the product of the three coarse bounds is constant as a function of $B$ and has infinite flat-volume integral. The tighter density estimate $e^{(n-1)cr}$ would still leave margin $c$ here. The true rank-one density at arbitrary $s\ge0$ is $2\pi a_\nu u^{-101}(4u^2-2)^{s/2}$. The inequalities $2u^2\le4u^2-2\le4u^2$ give convergence exactly for $s<100$. Thus at $s_0<100$ the comparison fails and the actual integral remains finite. Deleting the weighted height condition allows $s=100$, for which the same kernel has logarithmically divergent weighted integral. Deleting `IsMu` allows $\mu=(0,0)$ at the same $T,\lambda,h,\nu$. Then $\Phi_M=1$, so the normalized compact average is the identity and the norm is identically one. All three integrals diverge even at $s=2$. [Expository]

For a second boundary check keep the original $U(2,1)$ data. The exact diagonal expression above has norm comparable to $u^{-67}$ for $u\ge2$. For the upper bound, on $x\le1/2$ one has $D\ge u/2$ and $\int_0^{1/2} A^{-76}\,dx\le 1/(75(u-1))$. On $x\ge1/2$ use $A\ge u/2$ and $\int_{1/2}^1 D^{-66}\,dx\le1/(65(u-1))$. The binomial factors are bounded over the finite set of indices. For the lower bound use $j=140$ on $0\le x\le1/u$. There $A\le2$, $D\le u$ and $(1-x)^{140}\ge2^{-140}$. The exact weighted density on $u\ge2$ is consequently comparable to $u^{s-131}du$. At $s=(65-24)/(4\sqrt2)$ the archive's coarse product bound has zero remaining decay, while the actual integral converges. At $s=130$ the actual integral diverges logarithmically. [Expository]

**The tensor consumer.** `swA_model` chooses $\mu=\lambda+\rho$ and fills the ordinary $L^2$ field of `IsPsiFor` with the second branch. Its hypothesis $h>\operatorname{thrStar}(\varepsilon)$ implies $h>8nq_0+8c$, so it supplies `weighted_datum` by the third branch at $s=2$ for every Haar. `wd_psi_memLp` applies this at `Formalism.REAL.muG` through `integrable_muG_of_haar`. The group matrices `S7.toM g` and `umat g` agree here. The squared norm of $\sqrt{\operatorname{hs}}\,\|\Psi_M\|$ is exactly $\operatorname{hs}\,\|\Psi_M\|^2$. The lowest-type identity `formulaF` and the operator norm bound control coefficients on two lowest-type vectors. `wd_key` applies the named `r0bG` at exponent $1/2$ for $\log(\operatorname{hs})$ on the finite-dimensional seed coefficient space and its derived words. Inversion preserves `muG` and $\operatorname{hs}$, so conjugation after inversion exchanges the slots and permits the second generated-space extension. The output is weighted $L^2$ for every pair of algebraically generated vectors. Each defining matrix entry is bounded by $\sqrt{\operatorname{hs}}$. The dual has the same bound by $g^{-1}=J_\varepsilon g^\dagger J_\varepsilon$. `cc_gk` takes these estimates from `hW` and `hW'` in the two directions on `muG`, and `swC_main` transports the resulting degree comparison to the caller's one Haar $\nu$ by the comparison of §9.4.28. [Lean, read] (`WeightedA.lean:65–95`, `WeightedB.lean:47–167`, `Weighted.lean:16–35`, `SandwichA.lean:24–56,150–186`, `CcARatioZero.lean:82–141`.)

**Sources and scope.** Knapp's polar homeomorphism applies to $U(J_\varepsilon)$ because the group is defined by real polynomial equations and is stable under adjoints. The classical Cartan density applies on the connected semisimple finite-center group $SU(p,q)$ with maximal compact subgroup $S(U(p)\times U(q))$. In our examples the positive restricted root $2t$ has multiplicity one, and on $U(2,1)$ the root $t$ has multiplicity two. Multiplying the two displayed $J$ by the respective flat radial factors $t$ and $t^3$ gives the corresponding Cartan densities up to Haar scale. The central circle restores $U(p,q)$ by pushing forward probability Haar on the circle times Haar on $SU(p,q)$. Harish-Chandra's square-integrable coefficient theorem concerns an already realized irreducible unitary representation. Atiyah–Schmid's discrete series theorem takes a finite-center semisimple group with compact Cartan and a regular parameter in the translated character lattice. These supply the classical context for the density and ordinary square-integrability. The displayed sufficient constants come from the archive's explicit kernel, minor bound and choice of Haar majorant. [Paper] [Knapp, Proposition 1.143](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf) · [Anker–Papageorgiou–Zhang, §2.1, (2.3)](https://arxiv.org/abs/2112.01323) · [Harish-Chandra, §37 and Theorem 16](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6013-11511_2006_Article_BF02392813.pdf) · [Atiyah–Schmid, Theorem (8.1)](https://www.math.utah.edu/~ptrapa/math-library/schmid/atiyah-schmid.pdf)

[Open] The local smooth formula supplies measurability. The separate Casimir eigenvalue identity is used by the coefficient handoff, with the prior Casimir reading at its conditional scope. The weighted derivative theorem `r0bG` has its original local R3 proof reading in [§9.4.31](#9431-weighted-smooth-growth-and-integrating-the-lowest-k-type). The local differentiability suppliers `casL_psM` and `psiM_local` enter through their stated interfaces. Stable closure and compact-finite recovery enter at their inherited interfaces. Declaration-level reachability from `Main` and independent review retain separate status. [Community] Archive replay is tracked in the public verification record. [Source ledger](../sources/SOURCES.md#chapter-9-weighted-psim-integrability) · [Community verification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

---

### 9.4.30 Recovering the K-finite vectors of the generated closure

[Peter–Weyl: matrix coefficients and compact-group Fourier series](09-peter-weyl.md) proves the classical compact-group density theorem and compares it with the exact membership in the fixed layer used here. [Expository]

**Motivation.** The tensor argument in [§9.4.28](#9428-how-the-tensor-sandwich-determines-a-one-step-formal-degree-ratio) moves between an algebraic module, on which a characteristic matrix and its spectral projection act, and a Hilbert space, on which Schur orthogonality can compare degrees. Equality in the Hilbert-space bound puts a projected coefficient in the *closure* of the target module. To pull that equality back through the injective coefficient map, we need an algebraic preimage. There is another use before the comparison: the occurrence proof projects to the target Hilbert space and needs its projected vectors in the target algebraic module. In both cases the image of a finite-dimensional $K$-stable space supplies the required finiteness. [Expository]

The global application reads the degree field of a supplied large-gap `GoodS` datum in the row-amplitude comparison. The calibrated degree is also an input to the comparison of nearby parameters. The actual producer `fdc_cd` calls `thmFD` with the recurrence `fdc_step`. That recurrence uses `fdeg_ratio_V`, whose proof reaches `cc_gk` and the algebraic recovery proved here. The `Main` export uses the row comparison through the open-parameter construction. In the conditional `linkS_all` route, `AllHyp.s47` supplies the one-place family data from which the proof extracts `FamilyBesselFormulas`, the memberwise `FormalDegreeRatioAlt` assumption. The older `formal_degree_ratio_of_HC_formula` in [§9.4.7](#947-formal-degree-ratios-under-a-shift-of-the-parameter) starts with universal `HCFdeg` and has zero source callers. [Lean, read] for these source calls and the field extraction. [Declaration map](../sources/SOURCES.md#chapter-9-compact-finite-recovery)

**Example 1. A rank-one ladder.** Take the usual lowest-weight ladder for $U(1,1)$ with $\lambda=(17/2,-17/2)$, compact weight $\Lambda=(9,-9)$ and gap witness $h=17$. In the algebraic ladder with orthogonal basis $e_j$ for $j\ge0$, write $A=E_{12}$ and $B=E_{21}$. The formulas $A e_j=e_{j+1}$ and $B e_j=-j(17+j)e_{j-1}$ (with $B e_0=0$) give $[A,B]e_j=(18+2j)e_j$. With $\|e_0\|=1$ and $\|e_j\|^2=j!\,18\cdot19\cdots(17+j)$, $A^*=-B$ on this algebraic domain. The weights are $\mu_j=(9+j,-9-j)$. On the seed the trace-form Casimir has value $9^2+(-9)^2-18=144$, as does $\|\lambda\|^2-\|\rho\|^2$. The semisimple trace-form part has value $144$ here, since the central operator acts by zero. On $\mathfrak{sl}_2$ the Killing form is four times the trace form, so its Casimir has value $36$.

Here $L_m$ is spanned by $e_0,\ldots,e_m$. The two characters on $S=\mathbb C e_0+\mathbb C e_2$ have compact Casimir values $162$ and $242$, since the compact subgroup is a torus. The bound below takes the maximum of $0$ and $\lceil(242-162)/32\rceil=3$. Direct inspection gives $S\subset L_2$. For any torus weight vector in the Hilbert completion, comparing coordinates with the torus character shows that only its matching coordinate can be nonzero. Thus finite-dimensional invariant subspaces, which are sums of character spaces, recover finite linear combinations of the $e_j$. The bound predicts a finite cutoff even without diagonalizing the infinite-dimensional Hilbert space. [Expository]

**Example 2. Two copies of a compact type.** Let $K=U(2)$ act diagonally on $W\oplus W$, with $W=\mathbb C^2$ the defining representation. Take $S=\{(u,2u):u\in W\}$ and use all of $W\oplus W$ as the finite-dimensional test space $F$. A vector $(a,b)$ pairs against $(u,2u)$ through $a+2b$, so $F\cap S^\perp=\{(-2v,v):v\in W\}$. Its orthogonal complement in $F$ is $\{(v,2v):v\in W\}$. With $u_1=(1,0)$, projecting $(u_1,0)$ gives $(u_1,2u_1)/5$, a nonzero highest-weight vector of weight $(1,0)$, and the residual is $(4u_1,-2u_1)/5$. The projection commutes with every diagonal $K$-action by its formula $(a,b)\mapsto(a+2b,2a+4b)/5$. The two copies have identical weight sets. The orthogonal complement step is what guarantees that the chosen highest vector is visible in $S$. [Expository]

**Definitions.** Use $G=U(J_\varepsilon)$ and $K=K_\varepsilon$ as in [§9.4.8](#948-analytic-orbits-and-conditional-schur-formal-degree). Work in a complex Hilbert space $H$ with `IsURepOn` action $\sigma$. Let $D\subset H$ carry `IsDerivedOn` for operators $E_{ab}$ on $D$, and write $\jmath:D\hookrightarrow H$. A compact pair has $\varepsilon_a=\varepsilon_b$. An algebraic subspace of $D$ is compact-derived stable when every compact $E_{ab}$ preserves it. A highest-weight vector of weight $\mu\in\mathbb R^n$ satisfies $E_{aa}w=\mu_a w$ and $E_{ab}w=0$ for compact pairs with $a<b$. A torus weight $\mu$ of a subspace $S\subset H$ means there is a nonzero $s\in S$ on which $\sigma(\operatorname{diag}(e^{i\theta_a}))$ acts by $e^{i\sum_a\mu_a\theta_a}$ for all real $\theta$. Let $M=\operatorname{genSub}(E,V)$ be the smallest space containing $V\subset D$ and stable under every $E_{ab}$. Put $L_0=V$ and $L_{j+1}=L_j+\sum_{\varepsilon_a\ne\varepsilon_b}E_{ab}L_j$, and set $H_M=\overline{\jmath M}$. A $K$-finite vector belongs to a finite-dimensional $K$-stable subspace, equivalently its $K$-orbit spans a finite-dimensional space. [Lean, read] (`DS/DefsRep.lean:11–48`, `DS/IsInfUnitary.lean:23–29,75–96`, `DS/BochnerInequality/CasValK.lean:15–25`, `DS/DiscreteSeriesExistence/PropsKfin.lean:111–142,296–309`.)

**Lemma 1 (projection and weights).** If a linear isometry $U$ preserves a finite-dimensional subspace $S$, it preserves $S^\perp$ and commutes with the orthogonal projection $P_S$. For a unitary $K$-action, the set of torus weights of a finite-dimensional $S$ is finite. [Lean, read] (`PropsKfin.lean:17–48,52–126`.)

*Proof.* The restriction $U|_S$ is injective and hence surjective on $S$. For any $s\in S$ choose $s_0\in S$ with $Us_0=s$. If $y\perp S$, then $\langle s,Uy\rangle=\langle s_0,y\rangle=0$. Decompose a vector into its $S$ and $S^\perp$ parts to obtain $P_SU=UP_S$. For distinct weights $\mu,\nu$ choose an index $a$ where they differ. Use the diagonal element with $\theta_a=\pi/(\nu_a-\mu_a)$ and all other angles zero. This matrix is unitary and commutes with $J_\varepsilon$. Our inner product is conjugate-linear in its first slot, so the relative character on the inner product of two weight vectors is $e^{i(\nu_a-\mu_a)\theta_a}=-1$. Since the action is isometric that inner product must vanish. Choosing a nonzero vector for each weight gives an orthogonal and hence linearly independent family in $S$. Its cardinality is at most $\dim S$. This is the choice of representatives and the finite independent family used in `kfin_wts_finite`. [Lean, read]

**Lemma 2 (one weight has a finite layer bound).** Assume `IsKIrrHW` for $V$ at $\Lambda=\operatorname{lowK}(\varepsilon,\lambda)=\lambda+\rho_N-\rho_C$. This comprises finite dimension, compact-derived stability, compact-derived irreducibility and a nonzero highest vector of weight $\Lambda$. Assume the trace-form Casimir $\Omega=\sum_{a,b}E_{ab}E_{ba}$ acts on $V$ by $c(\lambda)=\|\lambda\|^2-\|\rho\|^2$. Assume `StdGap`: $\lambda$ is strictly decreasing and there is $h>npq+1$ with $|\lambda_a-\lambda_b|\ge h$ on opposite signs, where $p,q$ count the signs. Write $c_K(\mu)=\|\mu+\rho_C\|^2-\|\rho_C\|^2$. Every highest-weight vector in $M$ of weight $\mu$ belongs to the same finite-dimensional layer $L_{k(\mu)}$. For $pq>0$ one may take
$$
k(\mu)=\left\lceil\frac{c_K(\mu)-c_K(\Lambda)}{2(h-n+1)}\right\rceil_+ ,
$$
where the ceiling is truncated below at zero. When $pq=0$ all layers equal $V$ and one may use zero. [Lean, read] for the layer cutoff, using the named layer estimate. (`DS/BochnerInequality/CasimirGapAtNoncompactWeight.lean:16–37,99–118`.)

*Proof.* The increasing layers exhaust $M$ and are finite dimensional and compact-derived stable. Apply `k_highest_weight_layer_decomp`, the orthogonal layer decomposition followed by `khw_layer_succ_bound`. It writes a highest vector as $w_0+\sum_j w_j$ with $w_0\in V$ and $w_j\in L_{j+1}\cap L_j^\perp$. For every nonzero $w_j$ it gives $h-n+1>0$ and
$$
c_K(\Lambda)+2(j+1)(h-n+1)\le c_K(\mu).
$$
In Lean the positivity is obtained from an opposite-sign pair in the noncompact root sum of the nonzero increment. Dividing by the positive factor gives $j+1\le k(\mu)$. Zero summands already belong to the layer, and $V$ belongs to it by monotonicity. The decomposition therefore belongs to $L_{k(\mu)}$. This is the witness and the two summand branches in `khw_mem_layer`. [Lean, read] [Layer inputs](../sources/SOURCES.md#chapter-9-compact-finite-recovery)

**Theorem (compact-finite recovery, `data_kfin_le`).** Under the action and datum assumptions above, include the integrated stability hypothesis that for each $k\in K$ and $v\in V$ there is $w\in V$ with $\jmath w=\sigma(k)\jmath v$. If a finite-dimensional $K$-stable subspace $S\subset H$ is contained in $H_M$, then $S\subset \jmath M$. In fact one layer suffices for the whole subspace. [Lean, read] (`DS/DiscreteSeriesExistence/PropsKfin.lean:136–286,296–309`.)

*Proof.* We follow `kfin_key` with any $m$ for which every highest vector of $M$ whose weight occurs in $S$ lies in $L_m$. Lemma 1 makes the weight set finite, so Lemma 2 provides such an $m$ by taking the maximum of the corresponding cutoffs, with empty supremum zero.

1. Put $F_m=\jmath L_m$. Suppose $x\in S$ lies outside $F_m$. Then $y=x-P_{F_m}x$ is a nonzero element of $H_M\cap F_m^\perp$. Some $z_0\in M$ has $\langle\jmath z_0,y\rangle\ne0$. Otherwise $\jmath M$, and then its closure by continuity, would be orthogonal to $y$, even though the closure contains $y$. Choose a layer $L_\ell$ containing $z_0$, and let $F=L_{\max(\ell,m)}\cap L_m^\perp$ inside $D$. The vector $z=z_0-P_{L_m}z_0$ belongs to $F$. Since $\jmath z\perp F_m$ and $y\perp \jmath L_m$, we have $\langle\jmath z,x\rangle=\langle\jmath z,y\rangle=\langle\jmath z_0,y\rangle\ne0$. Finite-dimensional subspaces have the projections used here even when $D$ is incomplete. This is the construction of `y`, `GD`, and `z'`. [Lean, read] (`PropsKfin.lean:143–205`.)

2. The derived action is infinitesimally unitary, with $E_{ab}^*=E_{ba}$ on compact pairs in the sense of the inner-product identity on $D$. Thus the orthogonal complement of a compact-derived stable space is stable under compact units. It follows that $F$ is compact-derived stable, and the finite-dimensional compact exponential bridge gives its integrated $K$-stability under $\jmath$. Form $F_0=F\cap\jmath^{-1}(S^\perp)$. Lemma 1 applied to $\sigma(k)$ shows that $S^\perp$ is $K$-stable, so $F_0$ is also $K$-stable in the ambient realization. The reverse bridge gives compact-derived stability of $F_0$ by differentiating in the finite-dimensional closed subspace and complexifying. Therefore $F_1=F\cap F_0^\perp$ is compact-derived stable. It is nonzero: $z\notin F_0$, so its residual after projection to $F_0$ is a nonzero vector in $F_1$. These are `GD`, `G0` and `G1`; the adjoint argument is made once for each new orthogonal complement. [Lean, read] (`PropsKfin.lean:206–261`; the compact bridges are `BridgeExpK.lean:63–83` and `Bridge.lean:121–262` in the same directory.)

3. The commuting compact diagonal operators on $F_1$ are Hermitian. They have a common eigenvector, and their finitely many joint weights are real. Choose a joint weight maximizing $\sum_a(n-a)\mu_a$ with indices starting at zero. A nonzero compact raising operation $E_{ab}$ with $a<b$ would shift the weight by $e_a-e_b$ and increase this sum by $b-a$. Thus its joint eigenvector $w$ is highest. This is the finite-dimensional lemma `exists_khw`. Its projection $P_S\jmath w$ is nonzero. A zero projection would put $w$ in $F_0$, while $w$ is already orthogonal to $F_0$. The diagonal-weight bridge integrates $E_{aa}w=\mu_a w$ to the torus character, and Lemma 1 makes $P_S$ commute with that torus. Thus $P_S\jmath w$ is a nonzero weight vector in $S$ of weight $\mu$. Since $w\in M$, the choice of $m$ gives $w\in L_m$. But $w\in F\subset L_m^\perp$, contradicting $w\ne0$. This executes the final call to the cutoff hypothesis in `kfin_key`. [Lean, read] (`PropsKfin.lean:262–286`, `BridgeWt.lean:135–172`.)

4. In `data_kfin_le` the compact adjoint relation comes from `isInfUnitary_of_isDerivedOn`, the cutoffs are chosen via `khw_mem_layer`, and `toFinset.sup` gives $m$. Layer monotonicity fits each cutoff into the hypothesis of `kfin_key`, and $\jmath L_m\subset\jmath M$ gives the claimed conclusion. The signature includes integrated stability of $V$; this particular proof body uses the derived stability from `IsKIrrHW`. [Lean, read] (`PropsKfin.lean:296–309`.)

**Consumers and scope.** In `occurrence_projection_mem`, the coordinates of a finite tensor lie in a common algebraic layer on the source side. The projected coefficient map from the finite power of that layer has finite-dimensional range and is $K$-equivariant with the defining or dual compact action. Its range lies in the target closure by projection. Applying the theorem to that range lands the projection in the target generated space, as required by `occC_exists_ps` and `occ_exists`. In `tf_eq_case`, equality in the Hilbert comparison gives $\Phi_y(Pf)$ in the target closure for every algebraic tensor $f$. Choose a finite-dimensional stable envelope $W$ of $f$ in the generated tensor space. Then $\Phi_y(PW)$ is a finite-dimensional $K$-stable subspace of the target closure. The theorem places its image in the generated target datum, represented there by $\Phi_y(\iota M')$. Injectivity of $\Phi_y$ on the algebraic tensor space gives $Pf=\iota x$ for some $x\in M'$. The reverse comparison in `cc_gk` toggles the defining/dual choice and swaps the same two endpoint witnesses. The ratio and eigenspace conclusion both follow, and `swC_main` transports the ratio with the same Haar scale at both endpoints. [Lean, read] for the use of recovery and the indicated calls. (`DS/TensorRepresentations/OccurrencePhiKEquivariant.lean:67–117`, `OccCExistsPs.lean:66–106`, `CoefEmbed.lean:49–68`, `TraceFormulaM.lean:90–148`, `TraceFormula.lean:199–221`, `CcARatioZero.lean:117–141`, `SandwichA.lean:167–186`.)

The conclusion is an equality of $K$-finite vectors with the algebraic generated module in this model. For the other inclusion, every vector of $M$ lies in a finite-dimensional derived-stable layer, which is $K$-stable by the compact bridge. Knapp's Peter–Weyl theorem gives density of the compact matrix coefficients in $L^2(K)$. Here the fixed layer for each highest weight gives the extra control needed to recover vectors exactly from a particular dense submodule. In a trivial circle representation on $\ell^2$, finite-support sequences are a dense invariant subspace and every vector of the completion is $K$-finite. This example shows why density and compact stability alone do not give recovery. [Lean, read] for the layer inclusion. [Expository] for the comparison and example. [Knapp, Theorem 4.20, pp. 245–247](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf)

[Open] This is author-level local R3 for the recovery argument and its layer-cutoff and projection steps. The Bochner inequality, the seed Casimir and the analytic and weighted supplies enter at the named interfaces. The deep weighted derivative proof has a separate existing draft and review; the published polar bounds are in [§9.4.29](#9429-polar-bounds-for-the-weighted-psim-kernel). The source calls from `Main` use the degree of a supplied `GoodS` datum with the large-gap and measure ties. Independent mathematical review of this section and kernel-level inspection of the dependency chain are separate checks. [Pinned source ledger](../sources/SOURCES.md#chapter-9-compact-finite-recovery)

### 9.4.31 Weighted smooth growth and integrating the lowest K-type

A square-integrable seed coefficient gives a vector in the right regular representation. To compare its Casimir there with the pointwise differential operator, we need every formal derivative in $L^2$. The tensor comparison in [§9.4.28](#9428-how-the-tensor-sandwich-determines-a-one-step-formal-degree-ratio) needs the same conclusion with an extra matrix-entry weight. A separate step recognizes the derived highest-weight space as a subspace carrying an irreducible action of the compact group.

**Example 1 (the circle).** Let $G=K=U(1)$ with probability Haar, and take the seed $f(z)=z^3$, extended polynomially to the ambient matrix space. Write $W=\mathbb C f$. Use the strongly continuous unitary right regular action $R(k)[f]=[g\mapsto f(gk)]$. On the circle, invariance of Haar gives unitarity, and uniform continuity on continuous functions and their $L^2$ density give strong continuity. The orbit of $f$ is $z\mapsto z^3[f]$, which gives an ambient smooth extension. Differentiation of $f(ze^{it})$ gives $dR(iE_{11})[f]=3i[f]$, so $E_{11}f=3f$. Thus the only compact-pair operator preserves $W$, $\Omega|_W=9$, and $h=\log\|z\|_F^2=0$ on the group. For every $a\ge0$, every word of length $j$ has squared weighted norm $9^j$ on $f$. The unweighted adjoint identity holds because the operator is the real scalar $3$. For the label $\lambda=3$, both half-sums of roots vanish, and $\Lambda=3$ and $c(\lambda)=9$. The cross-sign gap condition is vacuous, with witness $2>1$, and strict decrease is vacuous in one coordinate. The line $\mathbb C[f]$ is nonzero and invariant under actual right translation, with no proper nonzero subspaces. Its only torus weight is $3$, as equality of the exponentials for every $t$ implies equality of their derivatives at zero. Its generated closure is that same line, so its only type is lowest there. The seed-existence wrapper for noncompact signatures requires $q_0\ge1$ and is outside this compact calculation. [Expository]

**Example 2 (a seed in $U(1,1)$).** Use $J=\operatorname{diag}(1,-1)$ and $K=U(1)\times U(1)$. Take $\lambda=(17/2,-17/2)$, so $\lambda-(1/2,1/2)=(8,-9)$ and $\lambda$ is strictly decreasing. Here $p=q=q_0=1$, $\rho_c=0$, and $\rho_n=(1/2,-1/2)$, giving $\Lambda=(9,-9)$ and $c(\lambda)=144$. The cross-sign gap is $17$, exceeding both $npq+1=3$ and $8nq_0=16$. On $\mathbb C$ take the unitary character $\tau(k)=k_1^9k_2^{-9}$ and $w=1$. This is a continuous irreducible action on a complete one-dimensional space. Its operator derivative at $\operatorname{diag}(ix,iy)$ is $9i(x-y)$, with complex-linear extension $9(Z_{11}-Z_{22})$. There are no compact raising pairs. These data realize the compact input of the seed.

Write $A=g_{11}$ and $B=g_{12}$. The seed of [§9.4.29](#9429-polar-bounds-for-the-weighted-psim-kernel) is the scalar function $f(g)=(\det g)^{-9}\overline A^{-18}$. Indeed, for $g=k e^{X(b)}$ the leading minor of $e^{X(b)}$ is $\cosh |b|$, its determinant is $1$, and conjugation by $K$ leaves both minors fixed. The compact integral therefore gives $f(k e^{X(b)})=\tau(k)\cosh^{-18}|b|$. Since $|A|^2=1+|B|^2$ and $|\det g|=1$, the formula is smooth on an ambient open neighborhood of the group, with arbitrary values outside its domain of definition. It has $f(1)=1$. Multiplying $g$ on the left and right by $k,l\in K$ multiplies $A$ by $k_1l_1$ and $\det g$ by $k_1k_2l_1l_2$, so $f(kgl)=\tau(k)\tau(l)f(g)$.

For $X\in\mathfrak g$ the derivative of $\bar g$ is $\bar g\bar X$, and $\bar X=-JX^{\mathsf T}J$. Complex linear extension therefore acts on $g$ by $gZ$ and on $\bar g$ by $-\bar g JZ^{\mathsf T}J$. The determinant contributes $-9\operatorname{tr} Z$ to the logarithmic derivative. Consequently
$$
E_{11}f=9f,\quad E_{22}f=-9f,\quad E_{21}f=0,\quad E_{12}f=-18(\overline B/\overline A)f .
$$
The commutator $[E_{12},E_{21}]=E_{11}-E_{22}$ gives $E_{21}E_{12}f=-18f$, so $\Omega f=(81+81-18)f$. In particular $W=\mathbb C f$ is compact-pair stable with the required scalar. For the seed's pointwise estimate, write $r=|b|$ and use $h_{\rm gap}=17$ for the parameter gap. Concavity of $\tanh$ on $[0,1]$ and $\tanh(1)>1/2$ give $\tanh r\ge r/2$ there and $\tanh r\ge1/2$ for $r\ge1$. Integration gives $\log\cosh r\ge \tfrac14\min(r^2,r)$. Thus $18\log\cosh r\ge(17/8)\min(2r^2,r)$, the archive’s pointwise bound at gap $h_{\rm gap}=17$ and $\|X\|_F^2=2r^2$.

For the integrals set $s=|B|^2$. By [§9.4.6](#946-polar-haar-measure-and-the-discrete-series-integrability-bound) the radial Haar density is $C_\nu\,ds$ for a positive normalization constant $C_\nu$, and $\|g\|_F^2=2+4s$. Thus $|f|^2=(1+s)^{-18}$ and
$$
\|f\|_a^2=C_\nu\int_0^\infty (2+4s)^{2a}(1+s)^{-18}\,ds .
$$
For $a\ge0$ this converges exactly for $a<17/2$ by comparison with $(1+s)^{2a-18}$. At $a=0$ the answer is $C_\nu/17$. At the tensor weight $a=1/2$ it is $C_\nu(4/16-2/17)=9C_\nu/68$. In the archive’s sufficient bound $8nq_0+4s_0\sqrt{2q_0}<17$, its exponent $s_0/2$ equals $2a$. At $a=1/2$ this sufficient test reads $16+8\sqrt2<17$, which fails. To exhibit a positive weight within that sufficient range for the same parameter, one can instead take $a=1/32$, hence $s_0=1/8$ and $16+\sqrt2/2<17$. The exact radial integral proves the stronger rank-one range independently. The seed's $L^1$ integral is $C_\nu/8$. The separate sufficient $L^1$ gap in `PsiExistsStatement` is $h_{\rm gap}>32$. For an instance satisfying both that gap and the sufficient bound at $a=1/2$, take $\lambda=(33/2,-33/2)$. The same calculation replaces $9,18,17$ in the character, decay power and gap by $17,34,33$. The shifted parameters $(16,-17)$ are integral, $33>32$ and $33>16+8\sqrt2$, and $c(\lambda)=544=17^2+17^2-34$. The squared norm at $a=1/2$ is $C_\nu(4/32-2/33)=17C_\nu/264$, and the squared norm of $E_{12}f$ at this weight is $34^2C_\nu(4/32-6/33+2/34)=51C_\nu/22$. The pointwise bound follows from $34/4>2(33/8)$. The unweighted squared norm and $L^1$ integral are $C_\nu/33$ and $C_\nu/16$.

For a check on derivative growth, the squared norm of $E_{12}f$ at $a=1/2$ is
$$
324 C_\nu\int_0^\infty (2+4s)s(1+s)^{-19}\,ds
=324 C_\nu(4/16-6/17+2/18)=45C_\nu/17 .
$$
The unweighted signed pairing is $\|E_{12}f\|_0^2=18\|f\|_0^2=18C_\nu/17$, since the swapped derivative gives $-18f$ and the sign is $-1$. For arbitrary words there is a direct check. Each ratio $\overline{g_{ij}}/\overline A$ has modulus at most one on $G$. Its derivative under a matrix unit is a linear combination of such ratios and their products by the quotient rule. Each $E_{ij}f/f$ is a polynomial in these ratios, by the determinant and leading-minor derivatives. Induction shows $E_w f/f$ is a polynomial in bounded ratios for each fixed word $w$. Thus every word has the same weight range as far as the upper estimate is concerned. The right-regular domain transfer below then puts $[f]$ in the smooth derived domain.

Finally $R(k)[f]=\tau(k)[f]$ on the actual $L^2$ class, which is nonzero by its norm. The one-dimensional line is irreducible for both the compact-pair operators and $K$, has highest vector $[f]$, and has only the weight $(9,-9)$ by differentiating the two coordinate characters. The Casimir and gap give the scalar and size hypotheses used by the lowest-type comparison below. In this rank one calculation one can also see the ordering directly. Put $r_0=\overline{B}/\overline{A}$. Then $E_{12}r_0=-r_0^2$, so $E_{12}^j f=(-1)^j(18)(19)\cdots(17+j)r_0^j f$, with the empty product equal to one. The commutator with $E_{21}$ sends each such vector to a scalar multiple of the preceding one, since $E_{21}f=0$ and the diagonals act by its weight. Hence these vectors span the generated module. Their actual right $K$-weights are $(9+j,-9-j)$ by the transformation law of $r_0$. They are nonzero and mutually orthogonal by integration over the torus. In the closure, pairing with this dense span forces any nonzero weight vector to have one of these weights, and at each weight forces it to lie on the corresponding line. Here the comparison norm is $2(9+j)^2$, so $j=0$ is the unique lowest type. The five fields of `IsPsiFor` are the bi-equivariance, normalization, ambient smoothness, Casimir scalar and Haar-quantified $L^2$ property proved above. Taking $v_0=1$ identifies its datum with this line. [Expository]

**Definitions.** Use the right derivatives and trace Casimir $\Omega=\sum_{i,j}E_{ij}E_{ji}$ of [§9.4.8](#948-analytic-orbits-and-conditional-schur-formal-degree). Write $s_{ij}=1$ for compact pairs and $-1$ otherwise. The two differential operators used below are the compact Casimir $\Omega_K=\sum_{s_{ij}=1}E_{ij}E_{ji}$ and the signed sum $T=\sum_{i,j}s_{ij}E_{ji}E_{ij}=2\Omega_K-\Omega$. Write $h(g)=\log\mathrm{hs}(g)=\log\|g\|_F^2$ and $\|u\|_a^2=\int_G e^{2ah}|u|^2$. All integrals in the estimate use the fixed archive Haar $\mu_G$ on $G$. The input functions have local smooth ambient extensions. Work modulo equality on $G$. Every $E_{ij}$ descends to this quotient, since the two real curves defining it stay on $G$. Let $F_j$ be the span there of all words of length at most $j$ applied to the initial space $W$. Membership of $F_j$ in weighted $L^2$ means that its representatives and hence their restrictions have finite weighted norm. For $n=0$ use the archive's convention $\log 0=0$ and the empty family of derivatives.

**Lemma L (cutoff energy).** If $a\ge0$, $u$ is smooth on $G$, and $\|u\|_a$ and $\|Tu\|_a$ are finite, then
$$
\sum_{i,j}\|E_{ij}u\|_a^2\le
\left(1+\sum_{i,j}\big[(2B_0+2a)L_{ij}\big]^2\right)\|u\|_a^2+\|Tu\|_a^2 .
$$
Here $B_0$ is a bound on the absolute derivative of the archive's smooth nonincreasing step $\chi(t)=\mathrm{smoothTransition}(2-t)$ from $1$ on $t\le1$ to $0$ on $t\ge2$. For the real-form decomposition $E_{ij}=X_{ij}+iY_{ij}$ as matrices, $L_{ij}=2(\|X_{ij}\|_F+\|Y_{ij}\|_F)$.

*Proof.* In dimension zero the sum of derivatives is empty. In positive dimension the squared Frobenius norm is at least $n$ on $G$, from the column identities for $g^\dagger Jg=J$. Along $g\exp(tX)$ the derivative of $h$ at zero is $2\operatorname{Re}\langle g,gX\rangle_F/\|g\|_F^2$. Its modulus is at most $2\|X\|_F$ by Cauchy–Schwarz and Frobenius submultiplicativity. The logarithm is smooth where the norm is positive. This supplies `HhLip`.

For smooth $\phi$ supported in a Frobenius sublevel, $\int_G R(X)\phi=0$. Indeed, right Haar invariance makes $\int_G\phi(g\exp(tX))$ constant. For $|t|\le1$, the translated supports of its differentiated integrands lie in one compact Frobenius sublevel, by multiplication by $\exp(-tX)$ and the boundedness of this matrix path. The derivative is bounded on the original compact support and vanishes outside it, so its translates admit a single integrable bound. Differentiation under the integral gives `IntRdZero` on the fixed $\mu_G$. The archive obtains right invariance from the measure-preserving right multiplication in the right regular model.

For $R\ge1$ put $q_R=\chi(h/R)$ and $b_R=q_R^2 e^{2ah}$. These cutoffs vanish on $h\ge2R$. The scalar chain rule gives $|E_{ij}b_R|\le (2B_0+2a)L_{ij}q_R e^{2ah}$ and $|E_{ij}q_R|\le B_0 L_{ij}/R$. Complex conjugation satisfies $E_{ij}\bar v=-s_{ij}\overline{E_{ji}v}$ by the real-form decomposition. Apply the zero integral of a derivative to $b_Ru\overline{E_{ij}u}$, a smooth product with compact support, and sum the resulting identities.
$$
I_R=\sum_{i,j}\int_G b_R|E_{ij}u|^2
=\operatorname{Re}\int_G b_R u\overline{Tu}
 -\operatorname{Re}\sum_{i,j}\int_G (E_{ij}b_R)u\overline{E_{ij}u}.
$$
The first term is bounded by $(\|u\|_a^2+\|Tu\|_a^2)/2$. For the second, put $C_{ij}=(2B_0+2a)L_{ij}$. The absolute value of each summand is at most $\tfrac12\int_G b_R|E_{ij}u|^2+\tfrac12 C_{ij}^2\|u\|_a^2$ by $2xy\le x^2+y^2$. Subtract $I_R/2$ and multiply by two. For integer $R\to\infty$, $b_R$ increases pointwise to $e^{2ah}$ because $h\ge0$. Monotone convergence proves the claimed estimate. The same constant works at every cutoff radius and for every input $u$ with the two stated norms finite. [Lean, read]

**Theorem M (the weighted word filtration).** Let $W$ be a finite-dimensional complex space of smooth functions with ambient extensions on $G$. Suppose $a\ge0$, every $u\in W$ has finite $\|u\|_a$, the compact-pair derivatives send $W$ into itself on $G$, and $\Omega u=cu$ on $G$ with one common $c\in\mathbb C$. Then all formal words on $W$ are smooth and remain in the same weighted $L^2$. For any two words applied to elements of $W$, giving $u,v$, one has the unweighted pairing
$$
\int_G E_{ij}u\,\overline v=s_{ij}\int_G u\,\overline{E_{ji}v}.
$$

*Proof.* Differentiating an ambient extension along $gX$ gives another local smooth extension. The Lie brackets on restrictions are the matrix-unit brackets, by the symmetry and cancellation of the second derivatives as for the derived bracket in [§9.4.8](#948-analytic-orbits-and-conditional-schur-formal-degree). In the quotient by functions vanishing on $G$, compact operators preserve $F_j$. Indeed commute a compact operator past the first letter of a word, using $[E_{cd},E_{ij}]=\delta_{di}E_{cj}-\delta_{jc}E_{id}$. The commutator has length at most one and the compact operator eventually reaches $W$, where it preserves the initial space. The Casimir commutes with each $E_{cd}$ because the four sums in the bracket with $\sum E_{ij}E_{ji}$ cancel in pairs after reindexing. It follows that $\Omega=c$ on $F_j$. Thus $T=2\Omega_K-\Omega$ preserves $F_j$.

The input gives $F_0\subset L^2(e^{2ah}d\mu_G)$. If the inclusion holds at $j$, an element $u\in F_j$ and its image $Tu$ have the two finite norms in Lemma L. Every $E_{ij}u$ therefore belongs to the same space. Taking spans gives the inclusion at $j+1$. The Lean induction uses the linear subspace of weighted square-integrable classes and preserves the same $a$ at each step. The finite-dimensional hypothesis is retained in the statement. At fixed order $j$, $F_j$ is finite dimensional, and its weighted norm is a norm by positivity of Haar on open sets and continuity. If $M_j$ is the operator norm of $T|_{F_j}$ in this norm, Lemma L bounds the next sum of squared norms by $(1+\sum C_{ij}^2+M_j^2)\|u\|_a^2$. Multiplying the successive square roots gives a bound uniform across all words up to any fixed length, with length-dependent constants.

For the pairing, $u,v,E_{ij}u,E_{ji}v$ belong to ordinary $L^2$ since $e^{2ah}\ge1$. Their needed pairwise products are in $L^1$ by Cauchy–Schwarz. Integrate the derivative of $q_Ru\bar v$ and use the conjugation formula. The boundary term has modulus at most $(B_0L_{ij}/R)\int_G|u\bar v|$, hence tends to zero. The other terms converge by dominated convergence. This is `integrable_lie_derivative_pairing`. [Lean, read]

**The same weight parameter in the two consumers.** `ClassTwoEntries.lean:13–14` constructs `r0bG` by passing `log_frobenius_lipschitz_holds` and `integral_right_derivative_zero` to `square_integrable_of_lipschitz`. The weight on a squared coefficient is $e^{2ah}=\operatorname{hs}^{2a}$ for $n>0$. The corresponding multiplier on the coefficient itself is $\operatorname{hs}^a$. In §9.4.29 the notation for the squared-coefficient weight is $\operatorname{hs}^{s_0/2}$, so $s_0=4a$.

| Consumer | Seed coefficient space | Weight on squared magnitude | Output |
|---|---|---|---|
| `isSmoothL2_of_casimir_eigen`, $a=0$ | Image of $v\mapsto j_v(g)=\langle v_0,\Psi(g)v\rangle$ in `datumFunction_isSmoothL2` | $1$ | Ordinary `IsSmoothL2` on $\mu_G$ for each seed coefficient |
| `wd_key`, $a=1/2$ | Image of $x\mapsto\langle w,R(g)x\rangle$ on `datumV` for fixed $w\in L^2(\mu_G)$ | $\operatorname{hs}$, from the multiplier $\sqrt{\operatorname{hs}}$ | `MemLp` at exponent $2$ with this multiplier for every $x$ in `genSub`, on the same $\mu_G$ |

At $a=0$, right equivariance gives $E_{ij}j_v=j_{d\tau(E_{ij})v}$ for compact pairs. The five `IsPsiFor` fields supply equivariance, identity normalization, ambient smoothness, the same scalar $\operatorname{casVal}(\lambda)$, and ordinary $L^2$ on each Haar measure. The last field is specialized to $\mu_G$. Evaluating a smooth word gives a continuous, hence almost-everywhere strongly measurable, function. The square-norm criterion converts each word estimate to `MemLp`. The right-regular transfer `slm_mem_smD` and `slm_smE` then sends a coefficient class into the smooth derived domain and identifies each strong matrix-unit derivative with its formal derivative class. As a result `datumV_casimir` transports the two-letter Casimir identity, and `rreg_mem_Hlam` uses it to obtain the invariant closure on which `sigLam` acts. [Lean, read]

At $a=1/2$, compact stability and the scalar for `wdCoef` come from the same derived datum and coefficient intertwining. The input of `wd_key` is already weighted for every seed vector and the fixed test vector $w$. The word estimates give a subspace of vectors whose every word has the same weighted bound. Appending one letter shows its stability, so it contains `genSub`. To get both generated slots, `wd_gen_datum` first starts from two seed vectors using the $s_0=2$ branch of [§9.4.29](#9429-polar-bounds-for-the-weighted-psim-kernel). It extends one slot and exchanges slots via $g\mapsto g^{-1}$ and conjugation. Inversion preserves $\mu_G$ and $\operatorname{hs}$. The final call in `weighted_datum` extends the second slot. For $n=0$ that wrapper uses $\sqrt{\operatorname{hs}}=0$ directly. The finite-vector recovery used later by the tensor comparison is `data_kfin_le` in [§9.4.30](#9430-recovering-the-k-finite-vectors-of-the-generated-closure). [Lean, read]

**Theorem N (from a derived datum to a group type).** Let $\sigma$ be a strongly continuous unitary representation on $H$, with `IsDerivedOn` data $(D,E)$. Let $V\subset D$ satisfy `IsKIrrHW` of real label $\Lambda$, and suppose its image in $H$ is $K$-stable. The image is an actual `IsKTypeOf` of label $\Lambda$. In particular, `data_isKTypeOf` applies at $\Lambda=\lambda+\rho_n-\rho_c$ under the original `StdGap` and seed Casimir hypotheses.

*Proof.* Inclusion preserves finite dimension and nonvanishing. If a complex subspace of the image is $K$-stable, the forward implication of [§9.4.9](#949-derived-irreducibility-of-a-compact-k-type) applies to its strong orbit difference quotients. The subspace is finite dimensional and closed in $H$. For each compact pair, the real compact directions $X=E_{ij}-E_{ji}$ and $Y=i(E_{ij}+E_{ji})$ give $(X-iY)/2=E_{ij}$, including the diagonal case. Thus the pullback is invariant under the compact derived action, and derived irreducibility makes it either zero or $V$.

To integrate the highest weight of $w$, take $X=i\operatorname{diag}(\theta_j)$ and $b=i\sum_j\Lambda_j\theta_j$. Translating the strong derivative at zero by the bounded operator $\sigma(\exp(tX))$ gives $F'(t)=bF(t)$ for $F(t)=\sigma(\exp(tX))w$. Hence $(e^{-bt}F(t))'=0$, and evaluation at $1$ gives $\sigma(\exp X)w=e^b w$. Conversely, the coordinate differentiation of [§9.4.12](#9412-from-torus-characters-to-diagonal-eigenvalues) takes every nonzero torus weight vector of weight $\mu$ to the joint equations $E_{jj}v=\mu_jv$. It uses strong differentiation on this domain, where the derivative is part of `IsDerivedOn`.

By the lowering-span lemma of [§9.4.10](#9410-the-highest-weight-line-of-a-compact-k-type) and derived irreducibility, the compact lowering words on $w$ span $V$. Their nonzero values have weights obtained by subtracting sums of compact positive roots. Each $E_{jj}$ is symmetric on $D$ by differentiated unitarity, so a nonzero joint weight vector is orthogonal to all words of weights different from its own. Some word must have its weight. This supplies the dominance field `CDom`: $\Lambda-\mu$ is a nonnegative integral sum of $e_i-e_j$ for compact pairs $i<j$. In `BridgeKType` this field enters as `hwt`. The wrapper supplies it with `weights_le_of_irr_hw`. Its gap and scalar assumptions are used in the neighboring lowest-type comparison. [Lean, read]

**The lowest type in the restricted action.** In `sigLam_lowK`, `data_isKTypeOf` supplies existence in the ambient regular representation. The inclusion $H_\lambda\hookrightarrow L^2(G)$ is injective and $K$-equivariant. Under that inclusion the image of `lowKSubLam` is the ambient datum image. Stability and invariant subspaces transport by image and preimage, and injectivity reflects each torus eigenvector equation. This gives existence in the restriction. The equal-label uniqueness branch applies `data_lowK_eq` to the image of a candidate and then uses injectivity on subspaces. The comparison of $\|\mu+2\rho_c\|^2$ and the compact Casimir gap use `data_vogan` and `data_casValK_gap` via `sigLam_kType_bounds`. The compact models and pointed identifications of [§§9.4.14–15](#9414-constructing-a-compact-k-type-from-an-integral-dominant-label) start from a label or two already supplied types. Here the subspace inside the regular representation is given in advance. [Lean, read]

**Failure without the scalar condition.** On $U(1,1)$ put $u(g)=(1+s)^{-1}\sin(s^2)$, with $s=|g_{12}|^2$. The line $W=\mathbb C u$ is smooth, right $K$-invariant, and square integrable at $a=0$. To check derivative failure, $u'(s)=2s(1+s)^{-1}\cos(s^2)-(1+s)^{-2}\sin(s^2)$. On the disjoint intervals where $s^2\in[2\pi m-\pi/6,2\pi m+\pi/6]$ at large $m$, $|u'|$ is bounded below by a positive constant. For $s\ge2$ on these intervals, $\cos(s^2)\ge\sqrt{3}/2>3/4$, so the displayed formula gives $|u^\prime|\ge 1-1/9>1/2$. Writing $\alpha=2\pi m$, each interval has length $(\pi/3)/(\sqrt{\alpha+\pi/6}+\sqrt{\alpha-\pi/6})$, bounded below by a positive constant times $m^{-1/2}$. On that interval $s(1+s)\ge s^2\ge 2\pi m-\pi/6$. The derivative rules in Example 2 give $E_{12}s=A\overline B$ and $E_{21}s=B\overline A$. Hence $|E_{12}u|^2=s(1+s)|u'|^2$, the first derivative contributes at least a positive constant times $\sqrt m$ on each such interval for the fixed radial Haar $C_\nu\,ds$. The disjoint contributions have infinite sum. To check the scalar condition, both diagonal derivatives vanish and each mixed term contributes $(s(1+s)u^\prime)^\prime$. Near $s=0$, $\Omega u=2(s(1+s)u')'$ is $8s+O(s^2)$, whereas $u$ vanishes to second order. A torus character by itself likewise gives no irreducibility certificate: the direct sum of two copies of the circle line has the same character on every vector and has invariant coordinate lines. [Expository]

**Classical comparison.** Knapp's highest-weight theorem gives the lowering assertion for an irreducible finite-dimensional complex module over a complex semisimple Lie algebra, with a Cartan subalgebra and chosen positive roots. Here the semisimple summands are the trace-zero compact blocks. The scalar block centers act by scalars by complex irreducibility and remain part of the torus character. The simple roots in each block are consecutive differences in that block's index order. That classical assertion accounts for the lowering direction of \x60CDom\x60. The strong orbit derivative and the restriction transport above specify the A2 realization of the type. [Paper] [Knapp, 2nd ed., Theorem 5.5(b–d), pp. 279–280](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf)

For the table write `DS/` for `src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/`, and `RA/` for `src/Formalism/RealPlaceAnalysis/`. The pinned source is A2, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. [Archive record](../sources/SOURCES.md#a2)

| Read level | Archive file and lines | Role |
|---|---|---|
| R3 | `DS/DiscreteSeriesExistence/BridgeKType.lean:16–374`, `ExistsKhwGenSubOfKType.lean:154–158`, `VNormSqLowKSubRootLt.lean:101–165` in the same directory | Integrated irreducibility, torus ODE and dominance wrapper. |
| R3 | `RA/SmoothVectorGrowthBound.lean:11–49`, `DS/DiscreteSeriesExistence/ClassTwoEntries.lean:13–14`, `RA/RealPlaceTaylor/RightDerivativeZeroOutsideSupport.lean:81–185,308–413` | Weighted proposition, wrapper, log derivative and compact-support derivative integral. |
| R3 | `RA/RealPlaceTaylor/IntegrableComplexContinuousBoundedSupport.lean:363–457,521–561,579–632,661–900,956–1069,1072–1505` | Cutoff bounds, energy, adjoint pairing, quotient and word filtration. |
| Direct consumers | `DS/DiscreteSeriesExistence/IsSmoothL2OfCasimirEigen.lean:32–50`, `EqZeroOfDatumEmbeddingEqZero.lean:15–31,49–84,158–188`, `DatumEmbeddingMemHlam.lean:135–168,230–257` in the same directory, `DS/TensorRepresentations/WeightedA.lean:65–95`, `WeightedB.lean:47–167` and `Weighted.lean:16–35` in the same directory | Seed weight zero, restriction and lowest-type statements, and tensor weight one half. |
| Inherited | §§9.4.6, 9.4.8–9.4.15, 9.4.29–30 and `DS/DiscreteSeriesExistence/SlmPhiCont.lean:315–392` | Polar Haar, compact proofs and analytic closure, weighted seed, compact-finite recovery, and right-regular transfer. |
| R2 / [Open] | `kLowSpan_kStable`, `lowWord_wt`, `HW.KType.dτ_irred`, `Lp.simpleFunc.dense`, `HCMultDSG`, `LowKMultOneG` | Deeper formal suppliers kept at their named interfaces, together with general classification and final-theorem reachability. The two CFCoreA suppliers are read in [§9.4.32](#9432-lowering-word-weights-and-stability-of-the-lowest-k-type-span). |

Local R3 here follows the original reading of the named A2 bodies. The original review accepted the mathematical argument and identified a rendering defect in the ladder formula. The fixed formula appears above. General classification, declaration-level reachability from `Main` for this module, and kernel replay retain separate status. [Source and attribution record](../sources/SOURCES.md#chapter-9-weighted-smooth-growth)

### 9.4.32 Lowering-word weights and stability of the lowest K-type span

**Motivation.** A highest vector in a lowest $K$-type sits at the top of its own compact weight diagram. To recover the type from that vector, one would like to apply only compact lowering operators. A lowering operator simply adds a letter to a word. The difficulty is to apply a raising operator and still obtain a linear combination of lowering words. The general compact word argument in [§9.4.10](#9410-the-highest-weight-line-of-a-compact-k-type) gives the background. Here we follow the list recursion and sign checks in the discrete-series producer `CFCoreA` used by [§9.4.31](#9431-weighted-smooth-growth-and-integrating-the-lowest-k-type). This producer works on an algebraic module, before any passage to the group.

**Example 1 (one block, the symmetric square).** On the degree-two polynomials in $x_1,x_2$, put $E_{ab}=x_a\partial_{x_b}$ and take the two indices to have the same sign. For $y=x_1^2$, the only lowering letter is $F=E_{21}$ and the raising operator is $R=E_{12}$. Differentiation gives $Fy=2x_1x_2$ and $F^2y=2x_2^2$. The table gives all words, with $w_j=F^jy$ and the diagonal eigenvalues in coordinate order.

| Word length $j$ | $w_j$ | Weight when nonzero | $Rw_j$ | $Fw_j$ |
|---|---|---|---|---|
| $0$ | $x_1^2$ | $(2,0)$ | $0$ | $w_1$ |
| $1$ | $2x_1x_2$ | $(1,1)$ | $2w_0$ | $w_2$ |
| $2$ | $2x_2^2$ | $(0,2)$ | $2w_1$ | $0$ |
| $j\geq 3$ | $0$ | — | $0$ | $0$ |

The list weight is $(2-j,j)$ for every $j$, including the zero values. To see the exchange at work, $[R,F]=E_{11}-E_{22}$ acts on $w_0,w_1,w_2$ by $2,0,-2$. Thus $RF^2y=F(RFy)+(E_{11}-E_{22})Fy=2Fy$. The three nonzero words form a basis. [Expository]

**Example 2 (two interleaved sign blocks).** Use the same differential operators on degree-three polynomials in $x_1,x_2,x_3,x_4$, with $\epsilon_1=\epsilon_3$ and $\epsilon_2=\epsilon_4$ of opposite signs. The formula
$$
[x_a\partial_{x_b},x_c\partial_{x_d}]
=\delta_{bc}x_a\partial_{x_d}-\delta_{da}x_c\partial_{x_b}
$$
follows by the product rule, since the terms with two derivatives cancel. Thus the full matrix-unit hypotheses hold. Take $y=x_1^2x_2$. The compact lowerers are $F=E_{31}$ and $G=E_{42}$, and the compact raisers are $R=E_{13}$ and $Q=E_{24}$. Both raisers kill $y$. The two lowerers commute, so every word with $p$ copies of $F$ and $q$ copies of $G$ acts by $w_{pq}=F^pG^qy$, regardless of order. The complete list of nonzero values is as follows.

| $(p,q)$ | $w_{pq}$ | Joint diagonal weight | $Rw_{pq}$ | $Qw_{pq}$ | $Fw_{pq}$ | $Gw_{pq}$ |
|---|---|---|---|---|---|---|
| $(0,0)$ | $x_1^2x_2$ | $(2,1,0,0)$ | $0$ | $0$ | $w_{10}$ | $w_{01}$ |
| $(1,0)$ | $2x_1x_2x_3$ | $(1,1,1,0)$ | $2w_{00}$ | $0$ | $w_{20}$ | $w_{11}$ |
| $(2,0)$ | $2x_2x_3^2$ | $(0,1,2,0)$ | $2w_{10}$ | $0$ | $0$ | $w_{21}$ |
| $(0,1)$ | $x_1^2x_4$ | $(2,0,0,1)$ | $0$ | $w_{00}$ | $w_{11}$ | $0$ |
| $(1,1)$ | $2x_1x_3x_4$ | $(1,0,1,1)$ | $2w_{01}$ | $w_{10}$ | $w_{21}$ | $0$ |
| $(2,1)$ | $2x_3^2x_4$ | $(0,0,2,1)$ | $2w_{11}$ | $w_{20}$ | $0$ | $0$ |

Each $F$ replaces one $x_1$ by $x_3$, with the current $x_1$ exponent as multiplier, and $G$ does the same for $x_2,x_4$. Hence $p\geq3$ or $q\geq2$ gives zero, and the formal list weight is $(2-p,1-q,p,q)$ even then. Multiplying the reverse derivatives by their exponents gives the two raising columns. In particular, $[R,G]=[Q,F]=0$, while $[R,F]=E_{11}-E_{33}$ and $[Q,G]=E_{22}-E_{44}$. Each monomial in the span has degree $2$ in the first block and $1$ in the second. The cross-sign operator $E_{21}$ sends $y$ to $2x_1x_2^2$, whose block degrees are $1$ and $2$. This gives a proper compact-stable span inside a genuine full matrix-unit representation. [Expository]

**Definitions.** Let $M$ be a complex vector space and let $E_{ab}$ be complex-linear endomorphisms indexed by the ordered set $\mathrm{Fin}(n)$, with indices starting at $0$ in Lean. The examples use indices starting at $1$. Write $\epsilon_a$ for a Boolean sign, and $e_a$ for the coordinate vector in the real weight space. In `IsGlRep`, multiplication is composition, and the asserted law for every four indices is
$$
[E_{ab},E_{cd}]=E_{ab}E_{cd}-E_{cd}E_{ab}
=\delta_{bc}E_{ad}-\delta_{da}E_{cb}.
$$
The predicate `IsKHWVec` at $\mu\in\mathbb R^n$ asserts $E_{aa}y=\mu_a y$ for every $a$, with the real scalar cast to $\mathbb C$, and $E_{ab}y=0$ for $a<b$ with $\epsilon_a=\epsilon_b$. A nonzero witness is a separate hypothesis where needed. The stability predicate used here is `IsKStableSub`. It requires $E_{ab}S\subseteq S$ for every same-sign pair, including the diagonals. The group predicate `IsKStableOn` in the group bridge asks for $\sigma(k)S\subseteq S$ for each group element in the specified compact subgroup. The generic group predicate `IsKStable` elsewhere in A2 uses $k\in\operatorname{maxCpt}(G)=G\cap U(n)$ and requires $\pi(k)S\subseteq S$. [Lean, read]

A pair $(c,d)$ is a compact lowering letter, `IsKLow`, when $d<c$ and $\epsilon_c=\epsilon_d$. Write $L(y)=\operatorname{kLowSpan}(\epsilon,E,y)$. It is the complex span of the following word values for lists of such letters:
$$
v_{\varnothing}=y,\qquad v_{(c,d)::w}=E_{cd}v_w .
$$
This is `lowWord`, with the tail applied first. The companion recursion `lowWt` begins at $\mu$ and adds $\operatorname{root}(c,d)=e_c-e_d$ at each letter. Thus a lowering letter adds the negative of the positive root $e_d-e_c$. In particular the sum of weight coordinates in each sign block is preserved, even when the order interleaves the signs. [Lean, read]

**Lemma (the word has the recursively assigned weight).** Assume `IsGlRep` and the diagonal equations for $y$. For *every* list $w$, including lists of arbitrary pairs, the word satisfies
$$
E_{aa}v_w=\mu(w)_a v_w,\qquad
\mu(w)=\mu+\sum_{(c,d)\text{ in }w}(e_c-e_d).
$$
Each occurrence contributes, and $\mu(w)$ describes a genuine weight of a word value when that value is nonzero. [Lean, read]

**Proof.** For the empty list the claim is the starting equation. For a first letter $(c,d)$, the bracket with $E_{aa}$ gives $[E_{aa},E_{cd}]=(\delta_{ac}-\delta_{ad})E_{cd}$. Indeed, the first delta term survives when $a=c$, where $E_{ad}=E_{cd}$. The second survives when $a=d$, where $E_{ca}=E_{cd}$. When both survive they cancel. If $v_w$ is the shorter word, commute $E_{aa}$ to its right and use linearity:
$$
E_{aa}E_{cd}v_w
=E_{cd}E_{aa}v_w+(\delta_{ac}-\delta_{ad})E_{cd}v_w
=(\mu(w)_a+\delta_{ac}-\delta_{ad})E_{cd}v_w.
$$
This is the recursion, coordinate by coordinate. The Lean proof applies the endomorphism identity to $v_w$ before splitting the two index equalities. The diagonal equations suffice for this step. [Lean, read] `CFCoreA.lean:37–59`.

**Lemma (compact cyclic span).** Assume `IsGlRep` and `IsKHWVec`. Then $L(y)$ is the smallest `IsKStableSub` subspace containing $y$. [Lean, read]

**Proof.** Fix a compact pair $(a,b)$ and a compact lowering word $w$. If $b<a$, then $E_{ab}v_w$ is the word obtained by prepending $(a,b)$. If $a=b$, the weight lemma makes the image a scalar multiple of $v_w$. These are the two branches of `lowWord_mem_of_ge`. Prepending also shows that each compact lowerer preserves the entire span by linearity.

For compact raisers, induct on the length of the word, simultaneously for *all* compact raisers. On the empty word the image is zero by the raising equation. Let the first letter be $(c,d)$ and the tail value be $u=v_w$. The exchange is
$$
E_{ab}E_{cd}u
=E_{cd}(E_{ab}u)+\delta_{bc}E_{ad}u-\delta_{da}E_{cb}u .
$$
The induction hypothesis puts $E_{ab}u$ in $L(y)$, and prepending preserves that span. For the first bracket term, if $b=c$, the equalities $\epsilon_a=\epsilon_b=\epsilon_c=\epsilon_d$ give $\epsilon_a=\epsilon_d$. For the second term, if $d=a$, the same hypotheses give $\epsilon_c=\epsilon_b$. The zero terms require no operator membership. In particular, distinct sign blocks commute, and if both deltas are one the two surviving terms are diagonal. In each surviving term the operator acts on the shorter word $u$. If it raises, use the induction hypothesis for that pair. If it is diagonal or lowers, use the preceding $b\leq a$ argument with the new indices. This is the auxiliary assertion for every compact pair on the tail in `lowWord_raise`. Even when a bracket replaces the original raiser with a different raising unit, the length of its argument has decreased.

To pass from generators to the whole span, the inverse image $E_{ab}^{-1}(L(y))$ is a subspace containing every generator. It contains $L(y)$ by the span property, which is precisely the `comap` step of `kLowSpan_kStable`. The empty word puts $y$ in $L(y)$. In any compact-stable subspace containing $y$, a separate induction using the tail recursion puts every word value in that subspace. Taking the span proves minimality. [Lean, read] `CFCoreA.lean:29–35,61–144`.

**Remarks on the hypotheses.**

- *Delete the raising equation.* In Example 1 take $y=x_1x_2$. It still has joint diagonal weight $(1,1)$ and the full bracket law holds. Its words span $\mathbb C x_1x_2+\mathbb C x_2^2$, since $Fy=x_2^2$ and $F^2y=0$. But $Ry=x_1^2$ is outside that span.
- *Delete the Lie relation, keeping the highest equations and the diagonal commutators.* Give the vectors $u,z,v$ in a basis the respective diagonal weights $(1,0),(1,0),(0,1)$. With both indices of one sign, let $Fu=v$, $Fz=Fv=0$, $Rv=u+z$, and $Ru=Rz=0$. Each nonzero arrow has the prescribed diagonal shift. The vector $u$ satisfies both highest equations and $L(u)=\mathbb C u+\mathbb C v$. Here $Rv$ lies outside $L(u)$ and $[R,F]u=u+z$ differs from $(E_{11}-E_{22})u=u$.
- *Finite dimension is an extra input.* With one sign block, the degree $-1$ subspace of $\mathbb C[x_1,x_1^{-1},x_2]$ carries $E_{ab}=x_a\partial_{x_b}$ and has the highest vector $y=x_1^{-1}$. Its lowering powers are $F^jy=(-1)^j j! x_1^{-1-j}x_2^j$. They are linearly independent. Example 2 exhibits the separate limit on stability under cross-sign operators. [Expository]

**Where the span is used.** [§9.4.33](#9433-highest-weight-lines-compact-irreducibility-and-casimir-transfer) proves the consumer results. The height argument and nonempty-word exclusion are in `CFCoreA.lean:146–170`. At `CFCoreA.lean:235`, `khw_line_of_kIrrHW` applies the irreducibility clause of an *already supplied* compact irreducible space $S$ to $L(y)\subseteq S$. Stability and the nonzero empty word force $L(y)=S$. At line 242 it invokes `kLowSpan_line` for the scalar conclusion. The latter takes infinitesimal unitarity: its use of the word-weight formula at line 213 is under that hypothesis. In the other direction, `kLowSpan_kIrrHW` inserts the independently supplied finite-dimensionality and the new stability result into the output at line 248. The remaining irreducibility step uses the signed adjoint law, orthogonal projection and the highest-line lemma. Thus the algebraic result supplies a field of `IsKIrrHW`. The full predicate also requires finite dimension, absence of proper nonzero compact-stable subspaces, and a nonzero highest vector of the specified weight. [Lean, read] for the calls and hypotheses.

There are two concrete finite-dimensional inputs. In `VNormSqLowKSubRootLt.lean:132–137`, `exists_irr_sub_of_khw` starts with a finite-dimensional compact-stable $S$ containing $y$. Minimality puts $L(y)$ inside $S$ and dimension descends before invoking `kLowSpan_kIrrHW`. `FinalA.lean:25–36` uses this extraction in its finite-dimensional induction. In `CFCore.lean:75–94`, `casimir_eq_casVal_of_model` uses the paired highest vector in the product of the two supplied compact spaces. It bounds its lowering span inside that finite-dimensional product before calling the same irreducibility result. The resulting compact type is passed to the separate Casimir argument at lines 109–112. [Lean, read] for the calls.

**Return to the lowest type.** The right-regular datum has its own finite-dimensional input. In `DatumIrr.lean:42–77`, `datumV_isKIrrHW` takes the range of the smooth embedding of an existing compact model and transfers derived irreducibility from that model. For the compact highest weight $\operatorname{lowK}(\epsilon,\lambda)=\lambda+\rho_N-\rho_C$, `weights_le_of_irr_hw` uses compact stability at line 145 of `VNormSqLowKSubRootLt.lean:139–165` to identify the compact span with the supplied irreducible datum, and uses the word-weight equation at line 156. Under the adjoint law the diagonal operators are symmetric, so a weight vector is orthogonal to word values at different weights. Some word must have its weight, which gives compact dominance by counting the reversed pairs in the list. The wrapper `data_isKTypeOf` passes this dominance proof at `ExistsKhwGenSubOfKType.lean:158` to the [group integration bridge of §9.4.31](#9431-weighted-smooth-growth-and-integrating-the-lowest-k-type). `sigLam_lowK` consumes the result at `DatumEmbeddingMemHlam.lean:236–240` for existence and calls `data_lowK_eq` at lines 244–245 for uniqueness.

The uniqueness call uses the already established [compact-finite recovery of §9.4.30](#9430-recovering-the-k-finite-vectors-of-the-generated-closure). Specifically, `PropsLowK.lean:27` applies `data_kfin_le` to the finite-dimensional group $K$-type $S$ in the closed generated representation. This moves $S$ into the image of the *full* algebraically generated module, where lines 31–37 extract a highest vector and locate it in the lowest datum $V$. `sigLam_kfin` also consumes `data_kfin_le` directly at `DatumEmbeddingMemHlam.lean:288–291`. The recovery uses the given Casimir scalar, the gap and group stability. Its full generated module and the compact lowering span constructed here have different generating operators. The weighted estimate `r0bG` and the strong derivative and group transport inputs are inherited from [§9.4.31](#9431-weighted-smooth-growth-and-integrating-the-lowest-k-type). [Lean, read] for the indicated handoffs.

The classical finite-dimensional comparison is Knapp’s Theorems 5.5(b–d) and 5.110 and its remark. Within the trace-zero part of each sign block, the familiar highest-weight description gives the lowering direction, and the block centers act by scalars. Here the new reading is the archive's specific algebraic recursion and producer-to-consumer path. [Knapp, pp. 279–280, 335–336](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf) · [Pinned sources and attribution](../sources/SOURCES.md#chapter-9-compact-lowering-word-stability)

The named algebraic proofs are at author-level local R3 [Lean, read]. The exact example checks are finite arithmetic. The prior reviews of the group bridge and compact-finite recovery apply within their published scope. The deeper supplies `HW.KType.dτ_irred`, `HCMultDSG` and `LowKMultOneG`, a global spectral gap, general classification, and declaration-level reachability and kernel replay from `Main` remain outside this reading. [Open]

---

### 9.4.33 Highest-weight lines, compact irreducibility, and Casimir transfer

**Motivation.** The compact lowering words of [§9.4.32](#9432-lowering-word-weights-and-stability-of-the-lowest-k-type-span) produce a stable cyclic space $L(y)$ from a highest vector $y$. We now identify its top weight, test its irreducibility, and locate all of its weights in an integral compact root cone. This gives the compact type needed for a comparison of Casimir eigenvalues. In the comparison, one compact type lies in the target representation and the other lies in a model with a known Casimir scalar. The paired highest vector generates a single compact type in the product. The first-layer condition is what lets the Casimir image return to that type.

**Example 1 (orthogonal projections and the weight lattice).** Let all three indices have the same sign, and act on $U=\operatorname{Sym}^2(\mathbb C^3)$ by $E_{ab}=x_a\partial_{x_b}$. The product rule gives the matrix-unit brackets. Give monomials $x^m$ squared norm $m_1!m_2!m_3!$ and make them orthogonal. If $a\ne b$ and $m_b>0$, the squared norm of the monomial with shifted exponent $m+e_a-e_b$ is $(m_a+1)/m_b$ times the original squared norm. Since the forward coefficient is $m_b$ and the reverse coefficient is $m_a+1$, this proves $E_{ab}^{\dagger}=E_{ba}$. The diagonals act by real exponents.

Put $u=x_1^2$ and use $M=U\oplus U$ with the sum inner product. For $y=(u,2u)$, the first derivatives $E_{21}u=2x_1x_2$ and $E_{31}u=2x_1x_3$ give the mixed terms with $x_1$. Applying the same lowerers again gives $2x_2^2$, $2x_2x_3$, and $2x_3^2$ from $E_{21}^2$, $E_{21}E_{31}$, and $E_{31}^2$ respectively. Hence $L(y)=\{(v,2v):v\in U\}$. In the table $\alpha_{12}=e_1-e_2$ and $\alpha_{23}=e_2-e_3$. The last column gives one integral witness $(c_{12},c_{23})$ for $\mu-\nu$ with $\mu=(2,0,0)$.

| Monomial $v$ | Weight $\nu$ of $(v,2v)$ | Squared norm in $U$ | $c_{12},c_{23}$ |
|---|---|---|---|
| $x_1^2$ | $(2,0,0)$ | $2$ | $0,0$ |
| $x_1x_2$ | $(1,1,0)$ | $1$ | $1,0$ |
| $x_2^2$ | $(0,2,0)$ | $2$ | $2,0$ |
| $x_1x_3$ | $(1,0,1)$ | $1$ | $1,1$ |
| $x_2x_3$ | $(0,1,1)$ | $1$ | $2,1$ |
| $x_3^2$ | $(0,0,2)$ | $2$ | $2,2$ |

In general $(2-i-j,i,j)$ has difference $(i+j)\alpha_{12}+j\alpha_{23}$, with $i,j\ge0$ and $i+j\le2$. Counting the letters $E_{21}^iE_{31}^j$ instead gives $i\alpha_{12}+j(e_1-e_3)$. The two witnesses use different generators of the same cone.

For the orthogonal decomposition, the ambient compact-stable copy $A=U\oplus0$ gives $y_1=(u,0)$ and $y_2=(0,2u)$, with squared norms $2$ and $8$. Both have weight $\mu$. This illustrates why the inclusion of the test submodule in $L(y)$ matters. In the cyclic copy, $L(y)^\perp=\{(-2v,v):v\in U\}$ and the projection onto $L(y)$ is
$$
P(r,s)=(t,2t),\qquad t=(r+2s)/5.
$$
Indeed the pair $(r-t,s-2t)$ has first coordinate equal to $-2$ times its second. In particular $Py=y$ and $(I-P)y=0$. The zero subspace gives $y_1=0$, $y_2=y$.

These are the only two possibilities for a compact-stable $S'\subseteq L(y)$. In a nonzero vector of $S'$, isolate a monomial coordinate using $\prod_{\sigma\ne\tau}(T-\sigma I)/(\tau-\sigma)$, where $T=E_{22}+3E_{33}$ and $\sigma,\tau$ run through $0,1,2,3,4,6$. The eigenvalue $\tau=i+3j$ singles out $x_1^{2-i-j}x_2^i x_3^j$. Applying $E_{12}^iE_{13}^j$ to that pair gives $i!j!\,y$, so $S'$ contains $y$ and all six lowering vectors. One can also see exactly where stability enters the projection proof. The line spanned by $b=(u+x_1x_2,2u+2x_1x_2)$ lies inside $L(y)$ and gives $y_1=2b/3$, $y_2=y-2b/3$, since $\langle b,y\rangle=10$ and $\langle b,b\rangle=15$. These components are orthogonal, but $E_{22}b=(x_1x_2,2x_1x_2)$ is outside the line and $y_1$ has two weights. [Expository]

**Example 2 (a two-dimensional target and a three-dimensional model).** Take $n=2$ with one sign, target $M_1=\mathbb C^2$, and model $M_2=\mathbb C^3$. Write $e_1,e_2$ and $f_1,f_2,f_3$ for orthonormal bases. In the target use the defining representation with reversed basis order, and in the model use the defining representation in the first two coordinates with a trivial third coordinate. Explicitly,
$$
\begin{aligned}
E^{(1)}_{11}&=\begin{pmatrix}0&0\\0&1\end{pmatrix},&
E^{(1)}_{22}&=\begin{pmatrix}1&0\\0&0\end{pmatrix},&
E^{(1)}_{12}&=\begin{pmatrix}0&0\\1&0\end{pmatrix},&
E^{(1)}_{21}&=\begin{pmatrix}0&1\\0&0\end{pmatrix},\\
E^{(2)}_{11}&=\begin{pmatrix}1&0&0\\0&0&0\\0&0&0\end{pmatrix},&
E^{(2)}_{22}&=\begin{pmatrix}0&0&0\\0&1&0\\0&0&0\end{pmatrix},&
E^{(2)}_{12}&=\begin{pmatrix}0&1&0\\0&0&0\\0&0&0\end{pmatrix},&
E^{(2)}_{21}&=\begin{pmatrix}0&0&0\\1&0&0\\0&0&0\end{pmatrix}.
\end{aligned}
$$
These matrix units satisfy the brackets and transpose adjoints. Take $V_1=M_1$, $V_2=\operatorname{span}(f_1,f_2)$, and $w_1=e_2$, $w_2=f_1$. The diagonal units isolate a basis vector and the off-diagonal units exchange the two basis directions, proving compact irreducibility of each $V_i$. Both seeds have weight $(1,0)$ and are killed by their upper unit. Here $\rho=\rho_C=(1/2,-1/2)$, $\rho_N=0$, and $\lambda=(3/2,-1/2)$, so $\Lambda=\lambda-\rho_C=(1,0)$ and $c_\lambda=(9+1-1-1)/4=2$. The order is strict and the opposite-sign gap and first-layer tests are vacuous. For the gap witness one can use $h=2>1$.

In the product basis ordered by target then model, take the columns of
$$
B=\begin{pmatrix}
0&1\\
1&0\\
1&0\\
0&1\\
0&0
\end{pmatrix}.
$$
They are $y=(e_2,f_1)$ and $z=(e_1,f_2)=E_{21}y$, with $E_{21}z=0$ and $E_{12}z=y$. Thus the paired cyclic subspace has dimension two inside the four-dimensional $V_1\times V_2$. Its diagonal units have matrices $\operatorname{diag}(1,0)$ and $\operatorname{diag}(0,1)$ in the basis $(y,z)$. In this basis the two squares sum to $I_2$ and the two products $E_{12}E_{21}$ and $E_{21}E_{12}$ sum to $I_2$ as well. Hence $CB=2B$. On the model, the same four terms give $C_2=2\operatorname{diag}(1,1,0)$, with $C_2 f_1=2f_1$. The first column of $CB$ projects to $C_1e_2=2e_2$, and the second projects to $C_1e_1=2e_1$. Direct multiplication in the ambient product gives $C=\operatorname{diag}(2,2,2,2,0)$, confirming the transfer and the distinction between the cyclic type and the whole product. [Expository]

**Definitions.** Keep the ordered matrix units and signs $\epsilon$ from §9.4.32 and write $v_\ell$ and $\mu(\ell)$ for the lowering word and its formal weight, starting at weight $\mu$. Use a positive-definite complex inner product, conjugate-linear in the first slot. The law `IsInfUnitary` says
$$
\langle E_{ab}x,z\rangle=s_{ab}\langle x,E_{ba}z\rangle,\qquad
s_{ab}=\begin{cases}1&\epsilon_a=\epsilon_b,\\-1&\epsilon_a\ne\epsilon_b.\end{cases}
$$
A compact type `IsKIrrHW` is a finite-dimensional compact-stable subspace whose compact-stable subspaces are zero and itself, with a nonzero compact highest vector of the specified weight. For weights $\nu,\mu$, write $\operatorname{CDom}_\epsilon(\nu,\mu)$ if $\mu-\nu=\sum_{a,b}c_{ab}(e_a-e_b)$ for $c_{ab}\in\mathbb Z_{\ge0}$ supported on $a<b$ with equal signs. This is the integral order witnessing a weight below $\mu$.

Write $C_E=\sum_{a,b}E_{ab}E_{ba}$, $\Lambda=\operatorname{lowK}(\epsilon,\lambda)=\lambda+\rho_N-\rho_C$ and $c_\lambda=\|\lambda\|^2-\|\rho\|^2$, where $\rho=\rho_N+\rho_C$ and the two summands are half-sums of positive roots of opposite signs and equal signs respectively. The standard gap `StdGap` means $\lambda$ is strictly decreasing and there is $h>npq+1$ with $|\lambda_a-\lambda_b|\ge h$ whenever the signs differ, where $p,q$ are the two sign counts. Let $G_E(V)=\operatorname{genSub}(E,V)$ be the submodule generated under all units. Its first layer is $V+\sum_{\epsilon_a\ne\epsilon_b}E_{ab}V$. The hypothesis `hNo` says that every compact highest vector in this layer at weight $\Lambda-(e_a-e_b)$ is zero for each $a<b$ of opposite sign. [Lean, read]

**Lemma (height and orthogonality).** For a lowering word of length $m$, the function $H(\nu)=\sum_i i\nu_i$ satisfies $H(\mu(\ell))\ge H(\mu)+m$. Under `IsInfUnitary`, two vectors of distinct real diagonal weights are orthogonal.

**Proof.** A letter $(c,d)$ contributes $c-d\ge1$ to $H$, even with interleaved signs. Summing gives the inequality, with equality of the two heights possible for the empty word alone. Using indices starting at zero as in Lean gives the same differences. This proves `lowWt_ht` and `lowWt_ne`. For the second statement choose a differing coordinate $a$ of the two weights $\mu,\nu$. Symmetry of $E_{aa}$ and the reality of both eigenvalues give $(\mu_a-\nu_a)\langle x,z\rangle=0$. Thus $\langle x,z\rangle=0$. The argument covers the zero word **value** as well, since its diagonal equations are automatic. [Lean, read] `CFCoreA.lean:146–170,179–190`.

**Lemma (the seed line).** For a nonzero compact highest vector $y$ satisfying the matrix-unit and adjoint laws, the weight-$\mu$ subspace of $L(y)$ is $\mathbb C y$. In a supplied compact irreducible type of weight $\mu$, this holds for every nonzero highest vector $y$ of that weight in the type.

**Proof.** Write $W$ for the span of the nonempty word values. The empty word supplies the other summand, so $z\in L(y)$ can be written $z=cy+w$ with $w\in W$. Every vector of weight $\mu$ is orthogonal to $W$ by the word-weight formula and the height and orthogonality lemma. If $z$ has weight $\mu$, then $\langle z,w\rangle=\langle y,w\rangle=0$. Subtracting gives $\langle w,w\rangle=0$, and positive definiteness implies $w=0$. Conversely every multiple of $y$ has the seed weight. In a supplied irreducible type $S$, minimality in §9.4.32 gives $L(y)\subseteq S$, stability makes it a candidate for the irreducibility test, and the empty word excludes zero. Thus $L(y)=S$. This is `khw_line_of_kIrrHW`, whose proof uses only the diagonal equations for the input vector to be compared. [Lean, read] `CFCoreA.lean:192–242`.

**Lemma (compact irreducibility and extraction).** If $L(y)$ in the seed-line lemma is finite-dimensional, it is a compact irreducible highest-weight type. Consequently every nonzero highest vector lying in a finite-dimensional compact-stable $S$ lies in such a type inside $S$.

**Proof.** Let $S'\subseteq L(y)$ be compact-stable. If $z\in S'^\perp$ and $x\in S'$, then for each compact pair
$$
\langle x,E_{ab}z\rangle=\langle E_{ba}x,z\rangle=0.
$$
Thus the orthogonal complement in the ambient inner-product space is compact-stable. The subspace $S'$ is finite-dimensional by inclusion, so it is complete and we may write $y=y_1+y_2$ with $y_1\in S'$ and $y_2\in S'^\perp$. The ambient space can be incomplete. Since $y,y_1\in L(y)$, also $y_2\in L(y)$. Now
$$
(E_{aa}-\mu_a I)y_1=-(E_{aa}-\mu_a I)y_2\in S'\cap S'^\perp=0.
$$
The seed-line lemma gives $y_1=cy$. If $c=0$, the seed lies in $S'^\perp$, so minimality gives $L(y)\subseteq S'^\perp$ and $S'=0$. If $c\ne0$, the seed lies in $S'$ and minimality gives $S'=L(y)$. The other fields are finite dimension, stability from §9.4.32 and the nonzero highest seed itself. For extraction, first put $L(y)$ inside $S$ by minimality, descend finite dimension along the inclusion and apply the result. [Lean, read] `CFCoreA.lean:244–286` and `VNormSqLowKSubRootLt.lean:132–137`.

At the pinned Mathlib revision the call at line 262 is `S'.exists_add_mem_mem_orthogonal y`. Its typeclass premise is `S'.HasOrthogonalProjection`, obtained from completeness of $S'$ via `HasOrthogonalProjection.ofCompleteSpace`. The first term is the coerced subtype-valued `orthogonalProjectionOnto`, equivalently the ambient-valued `starProjection`. The second is its residual. [Pinned projection API](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L420-L430)

**Lemma (compact cone bound).** If a compact irreducible type has highest weight $\mu$, each of its weights $\nu$ satisfies $\operatorname{CDom}_\epsilon(\nu,\mu)$ under the matrix-unit and adjoint laws.

**Proof.** For `CDom_lowWt`, take all counts zero for the empty word. On prepending a lowerer $(c,d)$, increase $c_{dc}$ by one. This adds the positive root $e_d-e_c$ to $\mu-\mu(\ell)$. The support condition is retained because $d<c$ and the signs agree. This proves the bound for the formal weight of every word. For a genuine weight $\nu$, let $x\ne0$ be a vector of that weight in the type. The highest seed spans the type by §9.4.32 and irreducibility. If $\operatorname{CDom}_\epsilon(\nu,\mu)$ failed, each word would have formal weight different from $\nu$. The diagonal adjoint calculation would make $x$ orthogonal to every word and hence to itself, a contradiction. A word of matching formal weight with nonzero pairing with $x$ therefore exists. This also explains the group bridge's use of the derived weight order in §9.4.31. [Lean, read] `VNormSqLowKSubRootLt.lean:98–125,139–165`. The wrapper `khw_line_of_irr` at lines 167–170 forwards the scalar-line result.

**Lemma (product space and generated membership).** On $M=\operatorname{WithLp}_2(M_1\times M_2)$ let $E=E^{(1)}\oplus E^{(2)}$ act componentwise, with the sum inner product. For two finite-dimensional compact-stable spaces $V_i\subseteq M_i$, the subspace $P=V_1\times V_2$ in $M$ is finite-dimensional and compact-stable. In any representation, $w\in V$ implies $C_Ew\in G_E(V)$.

**Proof.** The linear equivalence from `WithLp` to the ordinary product identifies $P$ with the inverse image of the ordinary product submodule. Its dimension is the sum of the two dimensions. In Lean, bases give finite generating sets for the factors, their product submodule is finitely generated, and the inverse equivalence maps it to `prodSub`. Componentwise action proves its stability. The matrix-unit bracket and signed adjoint laws pass to the product by the two component identities. Each projection intertwines all units and therefore the Casimir, carries highest-vector equations to the same equations, and sends each layer from $P$ into the corresponding layer from $V_i$. The same layer inclusion holds starting from any subspace of $P$. The last assertion follows by taking images of the generating terms of each layer. For generated membership, every all-unit stable space containing $V$ contains each $E_{ab}E_{ba}w$ and their sum. Intersect these spaces to obtain the claim. [Lean, read] `CFCore.lean:17–62` and `CFCoreB.lean:16–101`.

**Theorem (Casimir transfer from a model).** Assume the standard gap, the bracket and signed adjoint laws in both representations, and compact irreducible types $V_1,V_2$ of weight $\Lambda=\operatorname{lowK}(\epsilon,\lambda)$. Assume `hNo` for $V_1$ and $C_{E^{(2)}}v=c_\lambda v$ for all $v\in V_2$. Then $C_{E^{(1)}}v=c_\lambda v$ for all $v\in V_1$.

**Proof.** Choose nonzero highest vectors $w_i\in V_i$ and put $y=(w_1,w_2)$ in the $\ell^2$ product. The component equations show that $y$ is nonzero and highest of weight $\Lambda$. Its compact cyclic span $D=L(y)$ lies inside $P=V_1\times V_2$ by minimality, so $D$ is finite-dimensional and the compact irreducibility lemma applies.

We use the two `SchForm` interfaces cited in the earlier §9.4.9 layer manuscript. The current chapter places the filtration in §9.4.8 and the derived compact bridge in §9.4.9. The first, `no_of_casimir`, gives the model's first-layer vanishing from its known scalar and the gap. Take a compact highest vector in the first layer from $D$ at $\Lambda-(e_a-e_b)$ for an opposite-sign positive root. Each projection belongs to the first layer from the corresponding $V_i$ and satisfies the same highest equations. Its first component vanishes by `hNo` and its second by `no_of_casimir`. Thus first-layer vanishing holds for $D$. [Layer setup](#948-analytic-orbits-and-conditional-schur-formal-degree) · [Compact bridge](#949-derived-irreducibility-of-a-compact-k-type)

The Casimir commutes with all units, so $C_Ey$ satisfies the same highest equations as $y$. The product lemma puts it in $G_E(D)$. The second interface, `khw_lowK_mem_of_no`, now applies with $D$, the inherited first-layer vanishing and the gap. It puts $C_Ey$ in $D$. The seed-line lemma gives $C_Ey=cy$. Projecting to $M_2$ gives $c w_2=C_{E^{(2)}}w_2=c_\lambda w_2$. Hence $c=c_\lambda$ since $w_2\ne0$. Projection to $M_1$ gives the desired equation on $w_1$.

Finally $V_1\cap\ker(C_{E^{(1)}}-c_\lambda I)$ is compact-stable by commutation. It contains the nonzero $w_1$ and therefore equals $V_1$ by irreducibility. The computation follows `casimir_eq_casVal_of_model`, including its final eigenspace argument. [Lean, read] `CFCore.lean:64–142`. The layer inputs are `SchForm.lean:273–344,346–353`.

**Remarks on the hypotheses.**

**Deleting infinitesimal unitarity.** On the basis $v_0=x_1^2$, $v_1=x_1x_2$, $v_2=x_2^2$ take the polynomial symmetric square and conjugate all its units by the invertible map $T$ with $Tv_0=v_0$, $Tv_1=v_0+v_1$, $Tv_2=v_2$. The resulting weights of $Tv_0$ and $Tv_1$ are $(2,0)$ and $(1,1)$, but their inner product is $1$ for the standard orthonormal metric, so the orthogonality lemma fails. The projection argument can also lose compact stability in finite dimension. Take the defining two-dimensional module on $e_1,e_2$ with a trivial summand $\mathbb C f$. Give the three basis vectors norm one and set $\langle f,e_1\rangle=1/2$, with all other distinct pairings zero except the conjugate pairing. This form is positive definite since the two affected Gram eigenvalues are $1/2,3/2$. The compact-stable line $\mathbb C f$ has complement containing $e_2$, yet $E_{12}e_2=e_1$ is outside that complement. The projection of the highest vector $e_1$ onto $\mathbb C f$ is $f/2$, with weight $(0,0)$ instead of $(1,0)$.

The cyclic space still has its algebraic top line. Indeed, even without the adjoint law, a vector in $L(y)$ involves just finitely many word weights. For each distinct nonseed weight $\nu$ in its expression, choose a differing coordinate $a$ and apply the factor $(E_{aa}-\nu_a I)/(\mu_a-\nu_a)$. The product fixes every seed-weight vector and kills all terms at nonseed weights. In finite dimension the irreducibility conclusion itself also survives deletion of the adjoint law. Each block center acts on $L(y)$ by the scalar it has on $y$, since it commutes with all compact units. By complete reducibility for the semisimple sum of the trace-zero blocks, split $L(y)$ into irreducible summands. Every summand projection commutes with the diagonal units and its value on $y$ is in the seed line. At most one projection can be nonzero on $y$, since the summands intersect trivially. That summand contains $y$ and hence the whole cyclic space. [Knapp, Theorem 5.29, p. 296](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf)

**Deleting finite dimension and testing the Laurent ladder.** The finite-dimensional premise supplies a complete $S'$ in the archived projection argument. With the other hypotheses retained, finite dimension follows by a separate algebraic argument. For a compact pair $a<b$, let $R=E_{ab}$, $F=E_{ba}$ and $d=\mu_a-\mu_b$. The rank-one brackets give $RF^jy=j(d-j+1)F^{j-1}y$ by induction, using $[R,F]=E_{aa}-E_{bb}$ and $[E_{aa}-E_{bb},F]=-2F$. The compact transpose adjoint then gives
$$
\|F^jy\|^2=j(d-j+1)\|F^{j-1}y\|^2 .
$$
If no power vanished, the coefficient would eventually be negative. Hence every compact lowerer kills the seed after sufficiently many iterations. Each lowerer also acts locally nilpotently on $L(y)$. Its commutator action is nilpotent on the matrix units, since on matrices $\operatorname{ad}(e_{ba})^3=0$ by $e_{ba}^2=0$. By the product rule for commutators, the action is locally nilpotent on any finite word $U$ in the units. In $F^mUy=\sum_{k=0}^m\binom{m}{k}(\operatorname{ad}F)^k(U)F^{m-k}y$, each term vanishes for all sufficiently large $m$. Finally the Poincaré–Birkhoff–Witt theorem spans the compact lowerer algebra by ordered monomials in finitely many lowerers. Starting with the rightmost lowerer, only finitely many powers give a nonzero vector at each step, by local nilpotence. This gives a finite spanning set for $L(y)$. Thus removing the explicit finite-dimensional hypothesis alone gives no counterexample to this compact irreducibility statement. This argument is an expository supplement to the archived proof. [Knapp, Theorem 3.8, pp. 217–218](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf)

For comparison, the Laurent ladder of §9.4.32 has $d=-1$ and $Rw_j=-j^2w_{j-1}$ for $w_j=F^jy$. Already $RFy=-y$ would give $\|Fy\|^2=-\|y\|^2$ with the compact adjoint. Its algebraic cyclic span is irreducible: diagonal weight interpolation isolates one word in any nonzero vector of a stable subspace, the nonzero raising coefficients return that word to $y$, and lowering gives the whole span.

The rank-one construction at $d=0$ gives a reducible infinite ladder and an exact failure of projection when the compact adjoint is absent too. On the space of finite sums of $v_j$ for $j\ge0$, set $E_{11}v_j=-jv_j$, $E_{22}v_j=jv_j$, $Fv_j=v_{j+1}$ and $Rv_j=j(1-j)v_{j-1}$, with $Rv_0=0$. The diagonal shifts are the required ones, and $[R,F]v_j=-2jv_j=(E_{11}-E_{22})v_j$. The seed $v_0$ is highest, and $S'=\operatorname{span}\{v_j:j\ge1\}$ is a proper compact-stable subspace since $Rv_1=0$. Give the ladder the Gram matrix $\langle v_i,v_j\rangle=\delta_{ij}+1$. It is positive definite, since the squared norm is the sum of the squared coordinate magnitudes plus the squared magnitude of their sum. If $x=\sum_j x_jv_j\in S'^\perp$, then $x_j+\sum_i x_i=0$ for all $j\ge1$. Finite support forces the sum to be zero, and then every coordinate is zero. Hence $S'^\perp=0$ in this space and $v_0$ has no decomposition into $S'$ and $S'^\perp$. With the orthonormal metric the projection onto the tail exists and its orthogonal complement is the seed line. The lowerer sends that line into the tail. [Expository]

**Deleting first-layer vanishing.** Choose opposite signs with $n=2$, $p=q=1$, and $\lambda=(17/2,-17/2)$. Then $\Lambda=(9,-9)$, $c_\lambda=144$ and $h=17>3$. For any positive integer $k$, use the space of finite sums of an orthonormal basis $b_j$ for $j\ge0$, with
$$
\begin{aligned}
E_{11}b_j&=(k+j)b_j,&E_{22}b_j&=-(k+j)b_j,\\
E_{12}b_j&=A_jb_{j+1},&E_{21}b_j&=-A_{j-1}b_{j-1},&
A_j^2&=(j+1)(2k+j),
\end{aligned}
$$
where $A_j$ is the positive square root and the backward term is zero for $j=0$. The diagonal shifts give their brackets with the off-diagonal units, and $[E_{12},E_{21}]b_j=(A_j^2-A_{j-1}^2)b_j=2(k+j)b_j$, taking $A_{-1}=0$. The off-diagonal operators are negative transposed adjoints. The Casimir on $b_j$ is
$$
\bigl(2(k+j)^2-A_j^2-A_{j-1}^2\bigr)b_j=2k(k-1)b_j .
$$
Apply the rank-one comparison from the earlier layer manuscript to the paired span. Take $k=9$ in the model and $V_2=\mathbb C b_0$. It has scalar $144$ and the negative-root step from $b_0$ vanishes. In the target take $k=8$ and $V_1=\mathbb C b_1$. Both lines are irreducible compact types at $\Lambda$ because the compact units are diagonal. But $E_{21}b_1=-4b_0$ has weight $(8,-8)=\Lambda-(e_1-e_2)$ and lies in the target's first layer. It is compact highest because there are no compact strictly upper units. The target Casimir is $112$. In the product, $D=\mathbb C(b_1^{(1)},b_0^{(2)})$ and $C_Ey=(112b_1^{(1)},144b_0^{(2)})$ has weight $\Lambda$ and lies in $G_E(D)$, while lying outside $D$. All other transfer hypotheses hold in this example. The failure occurs at `hNo`. [Expository]

**Source and proof status.** In the finite-dimensional semisimple setting, Knapp's Theorem 5.5(b–d) gives the highest line and weights obtained by subtracting nonnegative integral sums of simple roots. Theorem 5.110 and its remark give the compact connected group comparison. Scalar action of the block centers reduces the comparison to the trace-zero blocks. The archive argument above follows its own projection and two layer interfaces. The new production reading is author-level local R3, and the worked arithmetic is checked separately. The independent verdict on §9.4.32 concerns its own proof and handoffs. Independent review of this section and Lean kernel replay remain open. [Knapp, pp. 279–280, 335–336](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf) · [Pinned source ledger](../sources/SOURCES.md#chapter-9-compact-highest-weight-and-casimir-transfer)

---

### 9.4.34 How the top-level wrappers close LinkG and LinkS

**Motivation.** A local divisibility gain can bound an arithmetic quantity only after the gain, the height of the relevant maps, and the slopes of their common target have been compared on the same family. P9 supplies height and divisor bounds. P10 controls a height-adjusted average slope using the geometry of the period columns. The top-level theorems restrict choices to one subclass, transport the chosen period data to the row model, and synchronize the thresholds before using the bounds together.

**Example (the rank-two lattice of §9.2.1).** Use $L_x=\mathbb Z e_0\oplus\mathbb Z(2e_1)$ with the Euclidean metric. Set $T_1 e_0=e_0$ and $T_1 e_1=(7e_0+24e_1)/25$. Then $T_1(L_x)\subseteq L'=25^{-1}L_x$. Equip $L'$ with the same metric at both stages and take $T_2=25I$ from $L'$ to $L_x$. The two columns of $T_1$ have norm one and inner product $7/25$. For a matrix $B$ of two unit columns with inner product $\rho$, the Gram eigenvalues are $1\pm|\rho|$. The frame operator $Q=BB^{\dagger}$ has $2\operatorname{tr}(Q^2)/\operatorname{tr}(Q)^2=1+|\rho|^2$, and each column has zero diagonal isometry defect. In this example the normalized trace defect is $49/625$, whereas the squared operator norm is $32/25$. This conversion explains the role of normalization in passing from squared Hilbert–Schmidt estimates to metric inequalities.

In the one-place squared-norm height convention of §9.4.3,
$$
h(T_2T_1)\le\log(32/25)+\log 625=\log 800.
$$
Equality holds because $T_2$ is scalar. The orthogonal pair gives $\log 625$. The extra height $\log(1+|\rho|)$ is at most $|\rho|$. To see what this controls on the image, take $M=T_2T_1(L_x)$ with the induced metric. Applying the injective slope inequality to $L_x\to M$ gives $\mu_{\max}(M)\ge-\tfrac12\log800$, since $\mu_{\max}(L_x)=0$. The factor $1/2$ converts squared-norm height to log norm. In the arithmetic assembly, the individual heights and a bound for the slope span come from `LinkDIV` and the dual slope identity. The period defects from `LinkS` enter the frame inequality on the *height-adjusted* slopes and are multiplied by that span. The rank-two calculation illustrates the metric estimates at these interfaces. [Expository] [Bost 1996, Proposition 4.3(1), p. 131](https://www.numdam.org/item/SB_1994-1995__37__115_0/)

**Definitions.** Write $\mathcal D=D3\,3\,\mathcal A$, the class `Des (WithChN 𝒜) 3`. The exact membership is

$$
((\mathcal C(Fm)\wedge\mathrm{DGamSmooth}(Fm))\wedge\mathrm{TwGood}(Fm))
\wedge(\exists CH\in\mathbb R,\ \mathrm{ChosenE}(Fm,3,CH))
\wedge\mathrm{TuSize}(Fm)\wedge\mathrm{DGamSize}(Fm),
$$

where `𝒞 = WithChN 𝒜` requires, in order, membership in $\mathcal A$, `DGamDvdF`, `TameDistinctF`, `BoxesF`, `QDRowsF` and $Fm.\mathrm{CYL}\le9$. The projection `d3_a` takes four left branches to retrieve the underlying membership. The proof supplying duty to this underlying class appears in [§9.4.35](#9435-from-duty7-to-duty-on-the-same-family). The predicate `Closed 𝒟 P` gives an $\varepsilon_1>0$ and for each $0<\varepsilon\le\varepsilon_1$ a `TransportedAlt` threshold record $K$. Then $\mathcal D$-membership and `Fm.Large K CH` imply $P(Fm,CH)$. Conjunction takes the smaller of the two $\varepsilon_1$ and the supremum of the threshold records. Implication maps the pointwise conclusions. `Closed.of_class` lifts a membership-only proof and `closed_of_mem` supplies membership to a closed implication. [Lean, read] `src/Formalism/LocalToGlobal/ClassOfRecordOfChoice.lean:34–59`, `src/Formalism/SharpRestriction/SmoothDesignExistence/DesignExistsDes.lean:10–11`, `src/Formalism/SharpRestriction/ParamsHeightRankConstant.lean:157–178`, `src/Formalism/SharpRestriction/SmoothDesignExistence/DGamSmooth.lean:34–36`.

A `TwistSelection` chooses a threshold and tied records above it. At scale $x$ and index $i$, let $D=Fm.D(x,i)$ and $L=Fm.L(x,i)$. This $L$ is the local `BasicNotions.SizeData₂ D` carried by `FamCore`. `LinkG` supplies eventual local inclusions and length bounds, upper bounds and nonnegativity for gains, and a lower bound on the total gain minus $\tau(w)$ at the eligible places, given by the indicated von Mangoldt sums after losses. It also carries served-orbit and mean-kappa conditions. `LinkS` supplies defects $\eta_0,\eta_1,e_0$ with $e_0\ge0$ and $\eta_0,\eta_1,\sqrt{e_0}\le\exp(-x^{\varepsilon/8})$. Its local estimate assumes that every $d_u\Gamma^2/D_\star$ lies in $[1/C_0,C_0]$, with $d_u=D.\mathrm{duS}(u)$ and $\Gamma=\mathrm{GamOf}(L)$. Under that proviso the defects control, respectively, the off-diagonal squared Hilbert–Schmidt norms, the ratio $D_{\mathrm{all}}/D_\star$, and the squared diagonal defect. [Lean, read] `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TSelF.lean:12–15`, `src/Formalism/SharpRestriction/FamCore.lean:76–83`, `src/Formalism/LocalRingCardinality/DataParams₂.lean:76`, `src/Formalism/SharpRestriction/GlobalTheoremInputs.lean:97–164`.

**Lemma (four closure interfaces).** Each output in the third column is closed over $\mathcal D$. The second column gives every input after the common class and traces its immediate source on the archived assembly path. The upstream producer bodies are [Open] here.

| Wrapper | Inputs and immediate source | Output |
|---|---|---|
| `closed_linkG_of_duty` | `sel` from the raw selection $\sigma$, and `hduty` from `sevenDuties_of_class` in `classSel`, converted by `duty_seven_library` inside `copies_frozen` when `NonemptyHypsOfAllRows.lean:60` fills `HypsAlt.hduty`, then forwarded by `ShapeOf`. See [§9.4.35](#9435-from-duty7-to-duty-on-the-same-family). | `LinkG Fm`. `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LinkG.lean:13–24` |
| `link_alt_alt_bis` | `sel,selS` from $\sigma$. The named supplies `wuDecayOfGap`, `rowsFinDim_link`, `rowsPos_typeP`, `rowNGP_of_siegelWeil` and `rowMainEqP_of_siegelWeil` give, in order, `hWu,hRF,sTy,sNG,sM`. The row `lg1_sLp_sO_hTF` supplies loop and selected-order inputs `sLp,sO` and the closed `hTF` for `PX.TFrame Fm (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu 3`. The counting row `row_counts_of_labels_alt` via `classSel` supplies `c30,hc30,h30`, the constants indexed by `Fm.cOut`, their bounds $C\ge0$ and $A\ge2(\mathrm{CYL}+1)$, and the closed all-points count at `PLevT'`. The row `row_hInstR_of_hU` supplies `hInstR`, volume-signature independence and the class items at the rank of `D.sp.Y 0`. | `TuSize Fm → LinkS Fm 3`. `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LinkAltAltBis.lean:16–48` |
| `link_gl` | `hduty` as above. `tie` is the closed `RealPlaceSecondLayerConditions` supplied by `period_entries_tie_and_level_valuations_at_built` via the period rows. `hU` is `MassRatioUnderVolume` for every $D$, from `VolRatioFromSiegelWeil.volumeRatio`. `hG` is `GenusMassAt D 2` for every $D$, from `genusMassAt_two`. | Two closures, `ChosenE Fm 3 CH → NuFullF Fm ∧ J.MuRank Fm` and `TuSize Fm → DGamSize Fm → LinkGLOBAL Fm 2 CH 3 2 0`. `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LinkGl.lean:14–31` |
| `link_alt_alt_alt` | From $\sigma$, take `sel,selS`, the tied base-level choice `selP`, the definite-height condition `selDH`, the compatible column choice `selC` and the dependent realization bundle `selB`. The linked bundle rows give `hPA` (all selected realizations primitive), `hLamP` (selected `RowsHoldLam3`) and `hDivG` (selected `DivRows3G`, via an interface equivalence in `ShapeOf`). The producer `ZLAt.zL_of_hPA` gives the row used as `zL`, which closes eventual surjectivity of the chosen `lPrj.mulVec` at the distinguished base tuple for all $i$ and $k\in\operatorname{Fin}(m)$. | `SmallLevelRankEq Fm`, eventual $L.\mathrm{dZ0}(j)=D.\mathrm{what}_2.\mathrm{D0}$ for every lift index $j$. `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/Link.lean:20–54`, `src/Formalism/SharpRestriction/GlobalTheoremInputs.lean:52–53` |

The producer calls pass through `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/ShapeOf.lean:24–30`, `NonemptyHypsOfAllRows.lean:19–51,55–101`, `LinkROfIsLinked.lean:50–79` and `HypothesesNonemptyOfUnramifiedExponents.lean:54–61` in that directory. `TFrame` is a standing input to Theorem S. The Hermitian frame bound of §9.4.4 applies downstream to the realized maps and their slopes.

**Proof.**

1. **Finite-place gain.** Restrict the selection and the duty to $\mathcal D$. The duty consists of `PageFix`, `PageWin`, `SmallFirstModulusBelowScale`, `TameDistinctF`, `ChosenWall`, `TupUsedF` and `TwAllF`. The wrapper uses the chosen tied families with `PageFix`, `SmallFirstModulusBelowScale` and `ChosenWall` to form `LinkedFamiliesAligned'`. It combines that with the selection's tied record to make `SecondLayerFamilyClass`, then lifts its `GroupCompatibilityFamily` consequence to a closure. Independently take the existential `ChosenE` witness from membership, form `TopsF` with `topsF_of_chosenE`, and use `admissible_tops_mertens` to close `Adm2F`. Now `linkG_concrete5` consumes these two closures over the same class. [Lean, read] `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LinkG.lean:16–24`, `ClassOfRecordOfChoice.lean:14–19` and `LayerTwoFamilyClass.lean:35` in that directory, and `src/Formalism/LocalToGlobal/ClassOfRecordOfChoice.lean:77–78`. The group-compatibility and Mertens estimates and the gain calculation under `linkG_concrete5` are [Open] here.

2. **Period near-orthogonality.** Take $C_0=3$ and discharge $1\le C_0$. The intermediate checks $3\le3$, $0<3$ and $\exp(1)\le3$ also appear in the body. The transport takes the $1\le C_0$ bound. Close the residual eigenvalue input with `residEv_closed_free`. Form one `SSel` from the threshold of `sel` and the `toSTies` projections of `selS`. With that selection, pass the local ties from `selS.locTied`. To form `InstTie`, combine the selected instance identity, the volume tie from the selected real-place data, both parts of `hInstR` and the family's `cdScale_tie`. The same instance identity gives $1\le\mathrm{qqI}(I)$ via `one_le_qqI_of_inst`. With these transports, `theoremS_transport_link_zero` applies the frame, counting and row inputs on the selected period model. `TuSize` remains a premise in the output. [Lean, read] `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LinkAltAltBis.lean:34–48`. The transport signature and its degenerate diagonal branch are at `src/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LinkSPos.lean:131–161`. See §9.4.5 for the relevant positive-semidefinite estimate. The deeper spectral, counting and row supplies are [Open] here.

3. **Global assembly interface.** Install the `HermRepUnram` fact using `GlobalTheory.hermRepUnram`. Feed the real-place tie, volume ratio and genus mass to `famGLmin_of_realPlaceSecondLayer`. Its result gives `muRank` at $C_0=3>0$. Close `TuSize` by projecting it from $\mathcal D$, join the closures, and apply the rank result at that size and the supplied `ChosenE Fm 3 CH`. For the second output specialize `link8` at $C_{\mathrm{abs}}=2$ and $C_0=3$, supplying $0\le2$, $3\le3$ and the `ChosenWall` projection of duty. The `link8` adapter accepts `DGamSize` and discards it at line 75. The resulting `LinkGLOBAL` takes `ChosenE` at the given $CH$ and the five `GlobalTheoremInputs` and gives eventual `ChainTied` on the window. [Lean, read] `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LinkGl.lean:19–31`, `src/Formalism/SharpRestriction/GlobalSchurBounds/LogXLowerFamilyOfTheorems.lean:56–75,83–91`, `src/Formalism/SharpRestriction/GlobalTheoremInputs.lean:158–164`. The arithmetic supplies inside `FamGLmin` are [Open] here.

4. **Small-level ranks.** Specialize `DivRows3G` to `DivRows3` using the all-tuples-used proof from the selected realization `selB.Q`. Unpack $x_r$ from `zL` and take $x_*=\max(x_{\rm sel},x_r)$. The first bound from this maximum retrieves all selected records and their row conditions. The second supplies the threshold for surjectivity. Primitivity supplies `RowsHold0_3` via `selP_condition_zero_of_primAll`, and the witness tuple is the selected $\mu_0$ with its recorded tuple identity. Apply `rank_zero_of_row_conditions_alt` and discharge the membership implication by `closed_of_mem`. [Lean, read] `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/Link.lean:37–54`. See the rank supplier interface in `RankZeroOfRowConditions.lean:14–27` in that directory. The theory behind the supplied row facts is [Open] here.

**Remark (where the height and frame enter).** `TopShape` calls all four wrappers and separately closes `LinkDIVt` from the kernel-bridge bounds. In `topDesWin` the closures are combined before the large design is chosen. Small-level ranks enter `divinN_of_hypV` with `LinkN` and the class hypothesis. The resulting `DIVinN` and `LinkEta` discharge the premises of `LinkDIVt`. The rank output of `link_gl` provides fullness and $\mu$-rank to `J.linkMu_of_linkDIV`, which also uses two size-derived conditions. Finally `topDesWin` applies the other output of `link_gl` to the chosen design and the tuple `⟨LinkG, LinkS, LinkIRR, LinkDIV, LinkMu⟩`. [Lean, read] `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopShape.lean:33–55`, `DIVRecBridgeSel.lean:197–205` in that directory, and `src/Development/AutomorphicArithmetic/CharacterBoxes/DesWin.lean:11–31`.

On the `link8` route, `linkGLOBAL7_items` uses `LinkG` with `LinkMu` for the finite-place slope estimates and uses `LinkG` again in the loss bound. On the archimedean side it passes `LinkDIV`, `LinkIRR`, `LinkS` and the chosen and rank data through `matKF_of`, `frameRealF_of''` and `frameF_of`. At `matKF_of`, the chosen proviso unlocks `LinkS_at` and `LinkDIV` supplies `BesselId` to identify the matrix realization. At `frameF_of` the realized error satisfies $(\eta_B+4\sqrt{e_B})x^{CH}\le5+1=6$. It therefore contributes at most $6b$ inside the slope penalty when $HH\le x^{CH}b$, before the factor $(1-\mathrm{delp})^{-1}$. Here $s=\mathrm{sFrame}$ is the rank-weighted mean of $\mu(N_u)-h_u$, with $h_u$ the height bound supplied by `LinkDIV`. Writing $\nu=u_{\mathrm{Frame}}$ for the slope excess parameter and $I$ for the word set gives
$$
s-\log|I|-\frac{4\nu\log(1+HH/\nu)+(\eta+4\sqrt e)HH}{1-\mathrm{delp}}
\le\mu_{\mathrm{dual}}(RR).
$$
The local defects satisfy $0\le\eta\le\eta_B$ and $0\le e\le e_B$. This realizes the frame mechanism of §9.4.4. The deeper realization and arithmetic estimates remain [Open]. [Lean, read] `src/Formalism/SharpRestriction/GlobalSchurBounds/LinkMin.lean:693–721`, `src/Formalism/SharpRestriction/GlobalSchurBounds/TopDensityNGeSixteen.lean:538–600,638–646,988–991,1348–1361`, `src/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean:188–193,258–260,699–718`.

The second use of the name `SizeData₂` is the chain proposition `LFunctionChainParameters.LChain.SizeData₂ Dd C Xpp`. The local record $L$ carries the input quantities. In `linkCore`, `LinkDIV` supplies the height comparisons and the bound used for the span, and the realized frame proof becomes the `Dd.SlopeIneq` field through `data_SlopeIneq`. Both are included in the `ChainTied` witness. With the required host facts, `ChainTied.core_of` passes the inequalities to `ChainCore`. [Lean, read] `src/Formalism/SharpRestriction/GlobalSchurBounds/LossesSmallShares.lean:38–53,96–99,169–209,290–296`, `src/Formalism/SizeWindowBrackets/SChain.lean:17–19`, `src/Formalism/SharpRestriction/GlobalSchurBounds/TieGlobal.lean:97–123`. The reading covers the four wrappers and the cited handoffs. The deep 12,612- and 15,578-module cones retain their R2 / [Open] classifications.

---

### 9.4.35 From Duty7 to Duty on the same family

**Motivation.** The rank-two calculation in [§9.4.34](#9434-how-the-top-level-wrappers-close-linkg-and-links) uses a single lattice and its realized maps. The squared operator norm of the composition is $800$, and Bost's injective-map inequality gives the lower bound $-\tfrac12\log 800$ for the maximal slope of the image. The four closures in that section likewise need compatible data on one family. The gain closure and the global assembly in particular ask for `Duty`. The class that produced the rows originally certifies `Duty7`. The two seven-part propositions differ in what they ask about the auxiliary modulus and the weight estimate. The bridge between them explains which facts the two consumers may use on their common family. [Expository] [Bost1996, Proposition 4.3(1), p. 131](https://www.numdam.org/item/SB_1994-1995__37__115_0/).

**Example 1 (one cutoff for several tails).** Model the base cutoff by $x_1=5/2$ and take two indices $i=0,1$ at every real $x$. Suppose the wall estimate is available for both indices at every $x>5/2$. Its transported witness is $x_W=7/2$. For a model of the other eventual fields, take
$T(x,i): x\ge 7/2+i$, $U(x,i): x\ge 4-i/2$, and $V(x,i): x\ge 13/4+i/2$.
Their witnesses valid for both indices are respectively $9/2$, $4$ and $15/4$. The maximum of these and $7/2$ is $9/2$. At $x=9/2$ the margins for $(T,U,V)$ are $(1,1/2,5/4)$ at index $0$ and $(0,1,3/4)$ at index $1$. Every margin increases by $x-9/2$ above it. At that common endpoint the wall input is already available because $9/2-5/2=2>0$. At $x=4$, $T(4,1)$ fails by $1/2$. The weak inequality at the common endpoint and the strict inequality at the base cutoff serve different purposes. [Expository]

**Example 2 (pointwise cutoffs can escape).** Set $x_1=5/2$ again, now with index set $\mathbb N$ at each scale, and let $P(x,i)$ mean $x\ge i+5/2$. For each fixed $i$, the cutoff $x_i=i+5/2$ works. At $x=13/2$, index $4$ satisfies the inequality with equality, and index $5$ fails by $1$. For any proposed common real cutoff $X$, take $x=\max(X,7/2)$ and $i=\lfloor x-5/2\rfloor+1$. Then $x\ge X$, $x>x_1$, and $i+5/2>x$, so $P(x,i)$ fails. Thus $\forall i\,\exists x_i\,\forall x\ge x_i\,P(x,i)$ does not imply $\exists X\,\forall x\ge X\,\forall i\,P(x,i)$. For a varying index set such as `Fm.Ix x`, the required order is still a cutoff chosen before $x$ and before the index at $x$. [Expository]

**Definitions.** Fix $\varepsilon$ and one `Fm : FamP ε`, with $x_1=Fm.x_1$ and index sets $I_x=Fm.\mathrm{Ix}(x)$. At $(x,i)$ put $D=Fm.D(x,i)$, $L=Fm.L(x,i)$, $X=Fm.Gx(x,i)$ and $K=Fm.GK$. In expressions involving `Fm.ex`, the strict inequality $x_1<x$ also licenses the selected record. All thresholds below are real and are chosen for this fixed family. The two records have the following fields in conjunction order. [Lean, read] [A2 source ledger](../sources/SOURCES.md#chapter-9-duty7-to-duty).

| Field | `GlobalTheory.EX.DQ.Duty7` | `GlobalTheory.Cp.Duty` |
|---|---|---|
| 1 | `DC.PageFix` | `PageFix`, the same constants and fixed point data |
| 2 | `DC.PageWin` | `PageWin`, the same windows for $n,m,k$ |
| 3 | `DC.globalTwisting_fact` | `DIV.Align.SmallFirstModulusBelowScale` |
| 4 | `DC.TameDistinctF` | `TameDistinctF`, the library copy |
| 5 | `DC.WallAll` | `ChosenWall` |
| 6 | `DQ.TupUsedF` | `Cp.TupUsedF`, eventual use of every tuple |
| 7 | `DQ.TwAllF` | `Cp.TwAllF`, eventual conjugacy and good twists for every coprime integral power |

The third input holds for every $x>x_1$ and $i\in I_x$. Its point record `GlobalTwistingFacts L` includes level-prime membership, primality, a congruence, the log-size bound, the strict bound $(q_0^{\rm Av}(D):\mathbb R)<L.\mathrm{sc}.X'$, a tame-generator bound and the recorded exclusions. The third output asks only for $(q_0(D):\mathbb R)<L.\mathrm{sc}.X'$ on the same strict tail. Here $q_0$ is `AbsolutelyIrreducibleSpan.q0`. Its infimum definition and that of the auxiliary prime $r_{\rm Pr}$ agree with `q0Av` and `rPrAv` upon unfolding. The prime and congruence facts are part of the input.

The fifth input is
$$
\forall x>x_1\ \forall i\in I_x,\quad \operatorname{admW}(D,L,X,K).
$$
At a point `AuxBlock8.admW` supplies membership of the chosen weights $a_L,b_L$ in their respective boxes and the estimate `WReq X K a_L b_L`. The fifth output is
$$
\exists x_W\in\mathbb R\ \forall x\ge x_W\ \forall i\in I_x,\quad \operatorname{ChW\_at}(X,K).
$$
The point condition `ChW_at` keeps the chosen weighted sum bound. The other two conjuncts of `admW` concern the boxes. `ChosenWall` contains no additional $x>x_1$ binder.

**Lemma (seven duties and a common threshold).** For any $\varepsilon$ and $Fm$, assume the seven original fields of `DQ.Duty7 Fm`. Then `Cp.Duty Fm` holds, with the third field on the entire original strict tail and the fifth field witnessed by $x_W=x_1+1$. Moreover, one can choose $X_*$ such that at every $x\ge X_*$ and every $i\in I_x$ the point assertions of all seven fields apply together, along with the scale-independent constants of `PageFix`. If $x_T,x_U,x_A$ are the witnesses for `DC.TameDistinctF`, `DQ.TupUsedF` and `DQ.TwAllF`, one may take
$$
X_*=\max\{x_1+1,x_T,x_U,x_A\}.
$$
The first implication with its displayed wall witness is [Lean, read], from `GlobalTheory.EX.DQ.duty_seven_library` and `GlobalTheory.Fc.copies_frozen`. The common scalar cutoff is an [Expository] consequence of their output. [A2 source ledger](../sources/SOURCES.md#chapter-9-duty7-to-duty).

**Proof.** Write $a,b,c,d,e,f,g$ for the input fields in order.

1. Use $a$ for the first field. The library's `PageFix` unfolds to the same equalities and the same assertions for $x>x_1$, including the parameter that uses the proof of $x_1<x$.
2. Use $b$ for `PageWin`. Its three pairs of bounds have the same exponents and constants on both sides.
3. Take any $x>x_1$ and $i\in I_x$. The conjunction $c(x,x_1<x,i)$ has the strict bound on $q_0^{\rm Av}$ as its fifth field, obtained by four right projections and a left projection, `.2.2.2.2.1`. The defining prime infima identify the two expressions for $q_0$. Thus this very inequality gives `SmallFirstModulusBelowScale` for this $x,i$ with the original quantifiers.
4. Keep the witness $x_T$ from $d$. For each $x\ge x_T$ and each of its indices, apply the pointwise `tameDistinct_iff` for the same $k\in\operatorname{Fin}(2)$ and tame place $v$. The lists agree at the empty option, at $(j,\mathrm{true})$ and at $(j,\mathrm{false})$, where they take the values $1,\chi_j,\chi_j^{-1}$. Substituting this equality transports injectivity, injectivity of the prescribed prime-to parts and the square condition.
5. Choose $x_W=x_1+1$. If $x\ge x_W$ then $x>x_1$. Apply $e$ at that $x$ and any $i\in I_x$. In `weightAdmissible_smallShares_at_point`, the last conjunct of `admW` supplies the inequality `WReq`. The two candidate sets are definitionally the same finite filter of $\operatorname{range}(\lceil L.\mathrm{sc}.X'\rceil_+)$ by the same candidate predicate. To compare the summands, put $s=\operatorname{Sig}(X,K,a_L,b_L,p)$ and let $E$ be the test $L.\mathrm{sc}.x^{-L.\mathrm{sc}.\varepsilon}<s$. When $E$ holds, the bracket in `WReq` is $2\cdot 1+4s=2+4s$, the bracket in `ChW_at`. When $E$ fails it is $2\cdot 0+4s=0+4s$, again the same bracket. Both have the multiplier $(\log p)/p$. Summing the equalities gives the same left-hand side and the same bound $L.\mathrm{sc}.x^{-9}$. This proves `ChW_at` on the specified tail with witness $x_W$.
6. Use $f$ directly in the library result and then in `Cp.Duty`. The predicates for `TupUsedF` unfold to the same quantifiers and the same `DV.Used` assertion. The witness $x_U$, the strict base premise and the premise $x_U\le x$ all survive.
7. The library returns $g$ as `DQ.TwAllF`. In `copies_frozen` unpack its witness $x_A$. Given $x\ge x_A$, $x_1<x$ and $i\in I_x$, pass those very arguments to the original proof. Keep its conjugacy clause, its witnesses $N_0,S$, and its place and power conditions. The output predicate `TwGoodAtAll` unfolds through `TwGoodAll` to the same condition for every integer $a$ with $\gcd(|a|,\ell)=1$ at every place whose tuple differs from the distinguished tuple, using its recorded modulus $\ell$. This is exactly the `GoodAllAt` in the input after unfolding. The witnesses $N_0,S$ are inside the point quantifiers. The cutoff $x_A$ is outside them.

The first six fields thus go into `Cp.Duty` unchanged from the library result. Its seventh field has the same cutoff as $g$. For the final common-tail claim, $x\ge X_*$ gives each of the four weak bounds by transitivity and gives $x>x_1$ from $x_1+1\le x$. Use the latter for fields 1, 2 and 3 and wherever a selected record is required. Each input threshold already works for every index at its scale. Taking a finite maximum therefore synchronizes the seven assertions with their original pointwise quantifiers. This cutoff is for evaluation in the fixed family, alongside the separate threshold records `K : TransportedAlt` of `Closed` in §9.4.34. [Lean, read] for the seven-field conversion. [Expository] for the displayed common cutoff. [A2 source ledger](../sources/SOURCES.md#chapter-9-duty7-to-duty).

**Remarks.** `classSel` chooses $\mathcal A$ and the raw selection $\sigma$ together. Its call to `sevenDuties_of_class` supplies `DQ.Duty7 Fm ∧ DQ.MtStableF Fm` for each $Fm\in\mathcal A$. `sevenDuties_of_class` unpacks the parameter witness of `clsP` and invokes `familyClass_sevenDuties_and_stableLattices`. That body gets the first five fields from `DC.duty_of_cls` and projects tuple use and all-power twisting from the selected point package via `DC.classOf_of_cls`. In this producer the two latter fields take $x_1$ as their witness and keep the strict base premise, while the original tame field takes $x_1+1$. The row assembler `nonempty_hyps_of_allRows_alt` builds `HypsAlt`. At line 60 it projects the first conjunct of that supply and applies the second component of `GlobalTheory.T.workingFamClass_copies_eq_frozen`, whose proof calls `GlobalTheory.Fc.copies_frozen`. The lattice-stability conjunct has its own consumer, `hMt` at line 84. The first component of `copies_frozen` obtains the two frozen-class equivalences from `working_classes_frozen` and puts the $D3\leftrightarrow W3$ equivalence first. The row assembler uses those two equivalences to restrict rows at lines 52–54. Its `hduty` at line 60 uses the duty implication. [Lean, read] [A2 source ledger](../sources/SOURCES.md#chapter-9-duty7-to-duty).

`ShapeOf` passes this `hduty` with the same $\mathcal A$ and $\sigma$ to the shape theorem. In the two duty consumers of [§9.4.34](#9434-how-the-top-level-wrappers-close-linkg-and-links), an input $h:D3\,3\,\mathcal A(Fm)$ first gives $\mathcal A(Fm)$ by `d3_a`. The four left projections are `Des` to its smoothed and twisted class, then to the smoothed class, then to `WithChN 𝒜`, then to $\mathcal A$. The gain wrapper uses this membership to access the family alignment built from fields **1, 3 and 4**: `PageFix`, `SmallFirstModulusBelowScale` and `TameDistinctF`. In particular, the fourth field is not the chosen-wall estimate. In `link_gl`, the additional projection `.2.2.2.2.1` out of the converted duty gives `ChosenWall` to `link8`. The period and small-level rank wrappers keep their inputs from §9.4.34. [Lean, read] [A2 source ledger](../sources/SOURCES.md#chapter-9-duty7-to-duty).

**Which hypotheses each consumer actually uses.** The following table separates the two uses of the same duty record. Paths are in pinned A2; `TS` abbreviates `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/`, and `GI` abbreviates `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/`.

| Theorem / source | Duty fields and projections | Additional input and exact output | Reading |
|---|---|---|---|
| `linkedFamiliesAligned_of_duty`, TS `ClassOfRecordOfChoice.lean:16–17` | 1: `h.1`; 3: `h.2.2.1`; 4: `h.2.2.2.1` | A `TwistSelectionFunctions Fm` supplies the tied data through `tied_families_of_choice_alt` at lines 14–15; together these construct `LinkedFamiliesAligned' Fm`. | Local R3 [Lean, read] |
| `class_duties_of_choice`, `src/Formalism/LocalToGlobal/ClassOfRecordOfChoice.lean:80–81` | The same fields 1, 3, 4 | The older `TSelF Fm` supplies `LinkedFamiliesLevelClass Fm`; this copy constructs `LinkedFamiliesAligned Fm`. Its field order is defined at lines 77–78. | Local R3 [Lean, read] for this body, not its imported suppliers |
| `closed_linkG_of_duty`, TS `LinkG.lean:18` | Passes the duty record to the first row above | Selection and the separate concrete gain supply remain necessary; this call does not substitute a wall bound for tame distinctness. | Inherited wrapper R3 [Lean, read] |
| `GlobalTheory.Top.link_gl`, GI `LinkGl.lean:29–31` | 5: `(hduty Fm (d3_a hc)).2.2.2.2.1`, namely `ChosenWall` | Under its real-place tie, mass and genus-volume hypotheses, passes the wall estimate to `hGLm.link8`; the resulting closure still takes `TuSize` and `DGamSize`. | Local R3 for the projection; deeper supplies retain their prior boundary |

**Proof of the separation.** For a right-associated conjunction with fields $A_1,\ldots,A_7$, one right projection discards $A_1$. Thus two right projections followed by a left projection select $A_3$, and three followed by a left select $A_4$. Substituting the actual field order gives `SmallFirstModulusBelowScale` and `TameDistinctF`. Four right projections followed by a left select $A_5$, which is `ChosenWall`. The alignment constructor uses the former two projections with `PageFix` and the tied data; the `link8` call uses the latter. This identifies the hypotheses used by these displayed bodies, not a claim that the full downstream gain proof has no other hypotheses. [Lean, read] / [Expository]

| Retained supply | Where it enters | Reading boundary |
|---|---|---|
| Selected prime and its full `GlobalTwistingFacts` | The class provides field 3 | The cutoff proof projects the given strict bound. Arithmetic construction of the prime and the bound is [Open] here. |
| Chosen weights in their boxes and `AuxBlock8.WReq` | The class provides field 5 | The point transport reads an existing estimate. Upstream `WOK` and `wreq_of_wok` are named inputs to this reading [Lean] / [Open]. |
| `PageFix`, `PageWin`, tame distinctness, used tuples and all-power twists | The same selected family provides fields 1, 2, 4, 6 and 7 | Their copies and witness transport are read. The estimates and existence proofs supplying the rows are [Open] here. |
| Gain, period, mass and rank supplies | The closures of §9.4.34 | The existing wrapper reading applies. The deeper `linkG_concrete5`, Theorem S, mass and rank proofs retain their stated scope [Lean] / [Open]. |

The standard order-theoretic comparison is the tail-filter formula `Filter.eventually_atTop`: $\exists t\,\forall x\ge t$ describes eventual truth, and finite intersections of tails are handled by a common upper bound. The A2 proof constructs the real witness directly. [Expository] [Pinned Mathlib formulation](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Order/Filter/AtTopBot/Basic.lean#L59-L86)

The LUMI guide records the downstream setting for heights, gains and period defects. [Community] [LUMI guide](https://github.com/aapolipponen/rh-lean-check-lumi/blob/c6d0e2bc06ae4562d6656c6ef118739670d19eeb/docs/04-chain-and-one-half.md#L118-L134)

R3 here is author-level reading of the named conversion bodies and the cited handoffs. R2 identifies the stated inputs and first proof calls for deeper supplies. R1 is used for locations identified without reading the proof body. The source ledger records these boundaries per declaration. The conditional derivation and hand calculations are [Expository]. The [Paper] input is Bost's classical inequality in the preceding section. The existing correction review accepted the conditional seven-field transport and common-threshold argument, but identified the alignment-field misstatement and the damaged inequalities in Example 1; those two errata are corrected here. This publication consumes that review and the existing proof, and is not a new formal review of the whole subsection. Lean kernel replay and the retained deep supplies remain [Open].

### 9.4.36 Unitary representations, formal degrees and discrete series behind the Gram off-diagonal bounds

**Motivation.** The period rows of [§9.4.5](#945-a-positive-semidefinite-bound-for-the-period-rows) are compared through Gram matrices whose entries are integrals of products of matrix coefficients over a real signature group $U(J_\varepsilon)$. A diagonal entry has size $\lVert v\rVert^2\lVert w\rVert^2/d$. An off-diagonal entry should vanish for orthogonal data and stay small for nearly orthogonal data. All of this rests on three predicates in one file: `IsURepOn` (a unitary representation on a set of matrices), `IsFdeg` (an exact four-vector Schur identity with a positive constant $d$) and `IsDS` (the archive's record of a discrete series representation). [§9.4.8](#conditional-schur-orthogonality-and-formal-degree) used them through the Cayley transport and the Bessel moment. This section reads the definitions clause by clause. It proves the implication from `IsURepOn`, irreducibility and square integrability to `IsFdeg` exactly as the archive proves it on its own Haar measure `muG ε`. It then follows the consumers that decide the off-diagonal Gram entries: the uniqueness of $d$, the Gram identity, the reproducing convolution behind cusp-integral vanishing, and the Schur lemma behind off-diagonal zero-Gram vanishing.

**Example 1 [Expository] (the holomorphic discrete series of $SU(1,1)$, by hand).** Let $SU(1,1)$ be the matrices with rows $(a,b)$ and $(\bar b,\bar a)$, where $\lvert a\rvert^2-\lvert b\rvert^2=1$. It acts on the unit disc $D$ by $g\cdot z=(az+b)/(\bar bz+\bar a)$. For an integer $k\ge2$ let $H_k$ be the space of holomorphic $f$ on $D$ with $\lVert f\rVert^2=\frac{k-1}{\pi}\int_D\lvert f(z)\rvert^2(1-\lvert z\rvert^2)^{k-2}\,dA(z)<\infty$. The monomials are orthogonal. Polar coordinates and the beta integral give $\lVert z^n\rVert^2=(k-1)\,B(n+1,k-1)=1/\binom{n+k-1}{n}$. In particular $\lVert 1\rVert=1$, and $\langle 1,f\rangle=f(0)$. Put $(\pi_k(g)f)(z)=(a-\bar bz)^{-k}f\big((\bar az-b)/(a-\bar bz)\big)$. This is the standard unitary action through $g^{-1}$.

1. *The coefficient.* The constant term of $\pi_k(g)1=(a-\bar bz)^{-k}$ is $a^{-k}$, so $c(g)=\langle 1,\pi_k(g)1\rangle=a^{-k}$. At $z=g\cdot0=b/\bar a$ one has $1-\lvert z\rvert^2=1/\lvert a\rvert^2$. Hence $\lvert c(g)\rvert^2=(1-\lvert z\rvert^2)^k$, and this depends only on the coset $gK$, where $K$ is the diagonal circle.
2. *The integral.* Take Haar measure $dg=dA(z)/(1-\lvert z\rvert^2)^2$ on $G/K=D$ times the probability measure on $K$. Then $\int\lvert c\rvert^2\,dg=\int_D(1-\lvert z\rvert^2)^{k-2}\,dA=\pi\int_0^1(1-t)^{k-2}\,dt=\pi/(k-1)$. The formal degree is $d_k=\lVert1\rVert^4/(\pi/(k-1))=(k-1)/\pi$.
3. *Failure at $k=1$.* The same coefficient $a^{-1}$ belongs to the Hardy-space representation, which is irreducible and unitary. Its square integral is $\pi\int_0^1(1-t)^{-1}\,dt=\infty$. This limit of discrete series is excluded by the square-integrability clause, not by irreducibility.
4. *The lowest $K$-type.* For $k_\theta=\operatorname{diag}(e^{i\theta},e^{-i\theta})$ one computes $\pi_k(k_\theta)z^n=e^{-i(k+2n)\theta}z^n$. Each $K$-type is a line, with weights of absolute value $k+2n$. The smallest is $k$, on the constants. There are no compact roots, so the norm $\lVert\mu+2\rho_c\rVert^2$ used below is just $\mu^2$, and the constants are its minimizer.
5. *The archive's normalization.* For $U(1,1)$ with $\varepsilon=(\mathrm{true},\mathrm{false})$, `rhoC` vanishes and `rhoN` is $(1/2,-1/2)$. Take $\lambda=((k-1)/2,-(k-1)/2)$. For odd $k$, shift both entries by $1/2$ to meet the integrality in `IsHCParam`. The shift is a central character and changes neither the differences nor `fdegHC`. The parameter $\lambda$ has `lowK ε λ` $=(k/2,-k/2)$, up to the same shift, which pairs with $(\theta,-\theta)$ to $k\theta$. This is the weight of item 4 up to the holomorphic/antiholomorphic sign convention. Its Harish-Chandra degree is $\mathrm{fdegHC}(\lambda)=k-1$ (`formalDegreeTwoByTwo_holds`). So $d_k=\mathrm{fdegHC}(\lambda)/\pi$ for this Haar measure. The factor $1/\pi$ is a Haar normalization and is exactly the kind of constant the comparison `HCFdeg` of [§9.4.7](#947-formal-degree-ratios-under-a-shift-of-the-parameter) must carry. On the upper half-plane with $y^{-2}\,dx\,dy$ the same representation has degree $(k-1)/(4\pi)$. The Cayley map accounts for the factor $4$.

**Example 2 [Expository] (a cyclic group).** On $\mathbb Z/m$ with counting measure, the characters $\chi_j(x)=e^{2\pi ijx/m}$ act on $H=\mathbb C$. For unit vectors the coefficient is $\chi_j$ itself. Then $\sum_x\lvert\chi_j(x)\rvert^2=m$, so the degree is $1/m$. For $j\ne j'$ one has $\sum_x\chi_j(x)\overline{\chi_{j'}(x)}=0$. A Gram matrix of distinct characters is $m$ times the identity, so its off-diagonal entries vanish because the representations are inequivalent. The four-vector identity below covers the case of one representation with orthogonal vectors. The two-dimensional representation of $S_3$ in [§9.4.8](#conditional-schur-orthogonality-and-formal-degree) shows both at once.

**Definitions (aligned with the Lean text).** Fix $n$, a complex inner-product space $H$ whose inner product $\langle x,y\rangle$ is conjugate-linear in $x$, and a function $\sigma$ from all of $M_n(\mathbb C)$ to the bounded operators on $H$. Every condition is imposed only on a set $G$ of matrices. [Lean, read]

1. `IsCRepOn G σ`: $\sigma(1)=1$, and $\sigma(ab)=\sigma(a)\sigma(b)$ for $a,b\in G$. The identity clause is stated for the matrix $1$ whether or not it lies in $G$.
2. `IsURepOn G σ`: `IsCRepOn G σ`, $\lVert\sigma(g)v\rVert=\lVert v\rVert$ for $g\in G$ and all $v$, and $g\mapsto\sigma(g)v$ is continuous on $G$ for each $v$.
3. `IsIrredOn G σ`: every closed subspace that $\sigma(g)$ maps into itself for all $g\in G$ is $0$ or $H$.
4. `UJset ε` is the set of $g$ with $g^\dagger J_\varepsilon g=J_\varepsilon$, where $J_\varepsilon=\operatorname{diag}(\pm1)$. `UJ ε` is the same group as a subgroup of the units, and `umat` returns the underlying matrix. `Kset ε` consists of the unitary matrices commuting with $J_\varepsilon$.
5. `coefOn σ v w` is the function $g\mapsto\langle w,\sigma(g)v\rangle$ on `UJ ε`. We write $c_{v,w}$.
6. `IsSqIntOn ε σ`: every $c_{v,w}$ lies in $L^2$ of `muG ε`. Here `muG ε` is Mathlib's `Measure.haar` on `UJ ε`, the Haar measure normalized on an arbitrarily chosen positive compact set. No numerical normalization is fixed.
7. `IsFdeg μ σ d`, for any measure $\mu$ on `UJ ε`: $0<d$, and for all $v,w,v',w'$ the product $c_{v,w}\overline{c_{v',w'}}$ is $\mu$-integrable with $\int c_{v,w}\overline{c_{v',w'}}\,d\mu=\langle v',v\rangle\langle w,w'\rangle/d$.
8. `fdegOf μ σ w` is $\lVert w\rVert^4/\int\lvert c_{w,w}\rvert^2\,d\mu$.
9. `IsKTypeOf ε σ Λ S`: $S$ is finite dimensional, stable under `Kset ε` and irreducible for it. It contains a nonzero vector of weight $\Lambda$ under the diagonal torus of `Kset ε` (`IsWtOn`). Every weight $\mu$ of a nonzero vector in $S$ satisfies `CDom ε μ Λ`: $\Lambda-\mu$ is a combination with coefficients in $\mathbb N$ of the roots $e_a-e_b$ with $a<b$ and $\varepsilon_a=\varepsilon_b$.
10. `vNormSq ε μ` is $\lVert\mu+2\rho_c\rVert^2$, and `lowK ε λ` is $\lambda+\rho_n-\rho_c$. Here $\rho_c$ (`rhoC`) and $\rho_n$ (`rhoN`) are the half-sums of positive compact and noncompact roots in the coordinate order.
11. `IsDS ε λ σ`: $H$ is complete and nonzero; `IsURepOn`, `IsIrredOn` and `IsSqIntOn` hold for `UJset ε`; some $S$ satisfies `IsKTypeOf` with highest weight `lowK ε λ`; and every $K$-type $\mu$ that occurs satisfies $\mathrm{vNormSq}(\mathrm{lowK}(\lambda))\le\mathrm{vNormSq}(\mu)$.

`IsDS` does not contain `IsFdeg`, and it does not say that $\lambda$ is a Harish-Chandra parameter (`IsHCParam` is separate). The lowest-type clauses do not enter Theorem A below. In the archive the first five clauses of `IsDS` are called `IsSqIntIrr`.

**Lemma 1 (what `IsURepOn` gives on the group).** Assume `IsURepOn (UJset ε) σ`. Then $\pi(g)=\sigma(\mathrm{umat}\,g)$ is a homomorphism from `UJ ε` to the bounded operators. Each $\pi(g)$ is unitary with inverse and adjoint $\pi(g^{-1})$. Every coefficient is continuous on `UJ ε`, and $c_{v,w}(g^{-1})=\overline{c_{w,v}(g)}$.

*Proof.* Each `umat g` lies in `UJset ε`, so the two multiplicativity clauses apply. Then $\pi(g)\pi(g^{-1})=\sigma(1)=1$. An isometry with a right inverse is bijective, and by polarization it preserves inner products. Hence $\langle a,\pi(g)b\rangle=\langle\pi(g^{-1})a,b\rangle$, which gives the inversion formula. Continuity follows by composing `ContinuousOn` with the continuous inclusion of `UJ ε` into matrices, whose image lies in `UJset ε`. $\square$

The Hilbert-space Schur lemma (`hilbert_schur`) is the bounded Schur lemma proved in [§9.4.8](#conditional-schur-orthogonality-and-formal-degree). The archive applies functional calculus to the two cutoffs $\max(m-x,0)$ and $\max(x-m,0)$ at the midpoint $m$ of two spectral points. It treats the self-adjoint parts $A+A^\dagger$ and $i(A-A^\dagger)$ separately.

**Theorem A (the formal degree from three predicates, `schur_orthogonality_unitary`).** Let $H$ be a nonzero complex Hilbert space. Assume `IsURepOn (UJset ε) σ`, `IsIrredOn (UJset ε) σ` and `IsSqIntOn ε σ`. Then `IsFdeg (muG ε) σ d` holds with $d=\big(\int\lvert c_{u,u}\rvert^2\,d\,\mathrm{muG}\big)^{-1}$ for any unit vector $u$.

*Proof.* The proof follows the archive and uses right translations. [§9.4.8](#conditional-schur-orthogonality-and-formal-degree) uses left translations instead.

0. *Invariances.* Write $\mu=\mathrm{muG}\,\varepsilon$ and let $R_g$ denote right translation by $g$. The modular character $\Delta$ is defined by $(R_g)_*\mu=\Delta(g)\mu$. Right multiplication by an element of `Kset ε` preserves the Hilbert–Schmidt norm and maps the compact set $B=\{g:\sum_{ij}\lvert g_{ij}\rvert^2\le n+1\}$ onto itself. The set contains an identity neighbourhood, so $0<\mu(B)<\infty$. Evaluating at $B$ gives $\Delta=1$ on `Kset ε`.

   For $p=\exp X$ with $X$ in the noncompact part, $p$ is Hermitian and $J_\varepsilon pJ_\varepsilon=J_\varepsilon p^\dagger J_\varepsilon=p^{-1}$. Since $J_\varepsilon$ belongs to `Kset ε`, this gives $\Delta(p)^{-1}=\Delta(p)$ and hence $\Delta(p)=1$ by positivity. The polar decomposition $g=k\exp X$ gives $\Delta(g)=1$, so $\mu$ is right invariant. The matrix factorization used here is recovered in [Norm continuity of the positive invertible matrix logarithm](09-positive-invertible-matrix-logarithm.md). This right-invariance step holds conditionally on `polar_decomposition_holds`, `hermitian_small_ball`, `maximal_compact_facts`, `parabolic_character_holds` and `exp_indefinite_unitary_holds`, which are used at their stated interfaces.

   Now set $\iota(x)=x^{-1}$. Since $(gx)^{-1}=x^{-1}g^{-1}$, right invariance of $\mu$ makes the pushforward $\iota_*\mu$ left invariant. By regular left-Haar uniqueness (`isMulLeftInvariant_eq_smul_of_regular`), $\iota_*\mu=c\mu$ for an extended nonnegative scalar $c\in[0,\infty]$. In particular $\mu(E^{-1})=c\mu(E)$ for every set $E$. Choose a reference positive compact set $K$ (`PositiveCompacts`), whose nonempty interior and compactness give $0<\mu(K)<\infty$. Applying the identity twice via $(K^{-1})^{-1}=K$ gives $\mu(K)=c\mu(K^{-1})=c^2\mu(K)$. Cancel the finite positive factor $\mu(K)$ in $[0,\infty]$ to get $c^2=1$, hence $c=1$ by strict monotonicity of squaring on $[0,\infty]$, so $\iota_*\mu=\mu$. This general lemma is `haar_map_inv` in `InvolutionInvariants.lean:794–813`, specialized to `UJ ε` in `InvolutionInvariants.invInvariant_of` at lines 815–821, to which `Formalism.REAL.invInvariant_of` forwards at `ModularCharacterEqOneOnExpHermitian.lean:122–123`. At `SchurOrthogonalityIndefiniteUnitaryGroup.lean:138–140`, these two results supply `IsMulRightInvariant` for Step 3 and `IsInvInvariant` for Step 4.
1. *Coefficient maps.* For fixed $w$, the map $T_w:v\mapsto c_{v,w}$ into $L^2$ is linear. Its graph is closed: if $v_i\to v$ and $T_wv_i\to F$ in $L^2$, a subsequence converges almost everywhere, and pointwise continuity in $v$ identifies the limit with $T_wv$. By the [closed graph theorem](09-banach-open-mapping-and-closed-graph.md#the-continuous-inverse-and-the-closed-graph) $T_w$ is bounded.
2. *The pairing.* Put $I(v,w;v',w')=\int c_{v,w}\overline{c_{v',w'}}$. It is integrable as an $L^2$ inner product, and $I=\langle v',T_{w'}^\dagger T_wv\rangle$.
3. *Commutation.* The substitution $y=xg$ and right invariance give $I(\pi(g)v,w;v',w')=I(v,w;\pi(g^{-1})v',w')$. Thus $A=T_{w'}^\dagger T_w$ commutes with every $\pi(g)$. Schur's lemma gives a scalar $\gamma(w,w')$ with $I(v,w;v',w')=\gamma(w,w')\langle v',v\rangle$.
4. *Symmetry.* Lemma 1 and inversion invariance give $I(v,w;v',w')=I(w',v';w,v)$.
5. *The constant.* Fix a unit vector $u$. The function $\lvert c_{u,u}\rvert^2$ is continuous, nonnegative, integrable and equal to $1$ at the identity. Haar measure is positive on open sets, so $J=\int\lvert c_{u,u}\rvert^2>0$, and $\gamma(u,u)=J$. By step 4, $\gamma(w,w')=I(u,w;u,w')=I(w',u;w,u)=\gamma(u,u)\langle w,w'\rangle$. Hence $I(v,w;v',w')=J\langle v',v\rangle\langle w,w'\rangle$, and $d=1/J$. $\square$

The hypothesis `IsSqIntOn` asks for every coefficient. Classically one nonzero square-integrable coefficient suffices. Knapp's §IX.3 collects such equivalent definitions of the discrete series. The archive takes the stronger hypothesis and avoids that argument.

**Lemma B (uniqueness of the degree, `fdegOf_eq`).** If `IsFdeg (muG ε) σ d` and $w\ne0$, then `fdegOf (muG ε) σ w` $=d$.

*Proof.* Put $v=w=v'=w'$. Since $c\bar c=\lvert c\rvert^2$, the identity reads $\int\lvert c_{w,w}\rvert^2=\lVert w\rVert^4/d$. Solve for $d$. $\square$

The consumer `fdeg_of_schur` takes the first five fields of `IsDS` at each infinite place and obtains some $d$ from `DSSchurOrth`. It then replaces $d$ by `fdegOf` evaluated at the unit lowest vector. The vector is nonzero because its norm is $1$. Downstream statements therefore use one canonical number. `DSSchurOrth` has the same content as Theorem A. Its archive proof calls a second producer, `formal_degree_abstract_form`, which is not read here. [Lean]

**Corollary C (the Gram matrix of coefficients).** Assume `IsFdeg μ σ d`. For finite lists $(v_i)$ and $(w_i)$ put $G_{ij}=\int c_{v_i,w_i}\overline{c_{v_j,w_j}}\,d\mu$, $A_{ij}=\langle v_i,v_j\rangle$ and $B_{ij}=\langle w_i,w_j\rangle$. Then:

1. $G_{ij}=\overline{A_{ij}}\,B_{ij}/d$. Thus $dG$ is the entrywise (Hadamard) product of $\overline A$ and $B$, and it is positive semidefinite by Schur's product theorem.
2. If either list is orthogonal, every off-diagonal entry of $G$ vanishes. If both are orthonormal, $G=d^{-1}I$.
3. $\lvert G_{ij}\rvert\le\lVert v_i\rVert\lVert v_j\rVert\lVert w_i\rVert\lVert w_j\rVert/d$, and $\sum_{i\ne j}\lvert G_{ij}\rvert^2=d^{-2}\sum_{i\ne j}\lvert A_{ij}\rvert^2\lvert B_{ij}\rvert^2$.

*Proof.* Item 1 is the defining identity with $(v,w,v',w')=(v_i,w_i,v_j,w_j)$, using $\langle v_j,v_i\rangle=\overline{A_{ij}}$. Items 2 and 3 follow from item 1 and Cauchy–Schwarz for the two inner products. $\square$

For instance, with $v_1=v_2=e$ and unit vectors $w_1,w_2$ having $\langle w_1,w_2\rangle=\delta$, one gets $G_{12}=\lVert e\rVert^2\delta/d$. The off-diagonal entry is linear in the overlap. This is the exact form of "nearly orthogonal data give a nearly diagonal Gram matrix". The integral bound of [§9.4.8](#conditional-schur-orthogonality-and-formal-degree) is item 3. The Hadamard formulation is [Expository].

**Proposition D (reproducing convolution, `conv_coef`).** Assume `IsURepOn (UJset ε) σ` and `IsFdeg (muG ε) σ d`. With $(f\ast h)(x)=\int f(g)\,h(g^{-1}x)\,d\,\mathrm{muG}(g)$, every coefficient is continuous and $c_{v,v}\ast c_{a,v}=(\lVert v\rVert^2/d)\,c_{a,v}$.

*Proof.* By Lemma 1, $c_{a,v}(g^{-1}x)=\langle\pi(g)v,\pi(x)a\rangle=\overline{c_{v,\pi(x)a}(g)}$. So the convolution is $I(v,v;v,\pi(x)a)$, which `IsFdeg` evaluates as $\lVert v\rVert^2\langle v,\pi(x)a\rangle/d=\lVert v\rVert^2c_{a,v}(x)/d$. $\square$

For a unit vector $v$, the function $e_v=d\,c_{v,v}$ therefore satisfies $e_v\ast e_v=e_v$. It is an idempotent of the convolution algebra that reproduces every coefficient $c_{a,v}$. In Example 1, $e=\frac{k-1}{\pi}a^{-k}$.

**Consumer: cusp-integral vanishing (`integral_coef_eq_zero`).** Assume `IsSqIntIrr ε σ`. Assume that $c_{v,v}$ and $c_{a,v}$ satisfy the archive's weighted decay bound `Decays`. Let $N_W$ be the unipotent group of an isotropic flag $W$, and let $\nu$ be a measure on `UJ ε` that is a Haar measure on $N_W$ with the stated support and invariances. Then $\int_{N_W}\langle v,\sigma(xmy)a\rangle\,d\nu(m)=0$ for all $x,y$. The local proof is the following glue. Theorem A gives $d$. Proposition D is applied twice. The scale $\kappa=d/\lVert v\rVert^2$ makes $\kappa c_{v,v}$ a convolution idempotent fixing $c_{a,v}$. The abstract lemma `average_eq_zero` turns these two convolution identities and the decay into the vanishing of the $N_W$-integral. The glue is [Lean, read]. `average_eq_zero`, `continuous_average`, `flagN_eq_NW` and `exists_isRay` are used at their stated interfaces [Lean].

**Consumers: off-diagonal vanishing.** Fix distinct words $u,u'$ in the data $D$, and write $s=D.s$. The predicate `RelevantZeroTermsVanish D` (`NormAdditiveCharacterTypePrimeEqOne.lean:386–387`) asks that for every $t$ in `s.Term u u'`, if `s.relevant t` and `s.Gterm t = 0`, then `s.aTerm u u' t = 0`. It omits $\neg\,s.\mathrm{FeqF}(t)$ and therefore covers equal-flag terms as well. By contrast, `RelevantZeroGramTerms` (`RelevantZeroGramTerms.lean:351`) adds $\neg\,s.\mathrm{FeqF}(t)$ (unequal flags), and `K2 u u'` (`:366`) is `KOf s u u' (RelevantZeroGramTerms s)`.

The producer `off_relation_of_tie` (`KappaEndpoints.lean:888–889`) proves `RelevantZeroTermsVanish D` conditionally on `ATie X` and `AmpOK X`, turning $J_t=0$ into zero amplitude. It obtains $J_t=0$ from `off_diagonal_amplitude_zero` (`:870–875`), which unpacks `AmpOK X` and calls `tj_Jt_off` (`:758–777`). The final step `tj_schur_off` (`:497–511`) is the inequivalent-representation Schur lemma in twisted form. Suppose $\rho_u(h)J=J\rho_{u'}(\theta^{-1}h\theta)$ for all $h$ in a group $S$ and some $\theta\in S$. Then $P=J\rho_{u'}(\theta^{-1})$ satisfies $\rho_u(h)P=P\rho_{u'}(h)$. The `AmpOK` field `hno` forces $P=0$, so $J=P\rho_{u'}(\theta)=0$. This is the inequivalence mechanism of Example 2. The diagonal scalar counterpart `tj_schur_diag` (`:513–531`) is read at its interface.

For operator sums, `off_kernel_sum_zero` (`:891–893`) calls `tj_KOf_zero` (`:842–850`) and `tj_hs_zero` (`:819–829`) on any set $\Phi$ of relevant terms with `Gterm = 0` for $u\ne u'$, conditionally on `AmpOK X` and `Ineq2a D Φ c`. Once every $J_t$ in $\Phi$ vanishes, all pair weights `pval` in `pairsIn s Φ` vanish and are summable, so `Ineq2a` bounds the squared Hilbert–Schmidt norm of `KOf s u u' Φ` by zero and forces `KOf s u u' Φ = 0`. Specializing $\Phi$ to `RelevantZeroGramTerms` gives `K2 u u' = 0` under `AmpOK X` and `Ineq2a`. In the archive itself, however, neither `off_kernel_sum_zero` nor `K2` is called downstream.

Instead, the archive's actual downstream consumers read `off_relation_of_tie` (`RelevantZeroTermsVanish D`) along two paths. First, `off_diagonal_vanishing_of_tie` (`:908–909`, via `first_statement_iff_off_relation` at `:897–906`) feeds `Conclusion1` and `Conclusion1Family` (`:928–930`). Second, `third_statement_of_tie` (`:918–920`) passes `off_relation_of_tie` to `kernel_third_part_of_relevant_case` (`NormAdditiveCharacterTypePrimeEqOne.lean:399–406`), which combines it on `relevant` terms with `ArchimedeanSignatureMatching` on non-relevant terms to prove `PointsLemma` (`NonGenericAndKTwoTheorems.lean:59–61`): under `KTwoHypotheses`, every term with `Gterm t = 0` for $u\ne u'$ has `aTerm u u' t = 0`. In the Theorem S assembly, `AdmissibleBoundsFromSource.integrality_of_commutation` (`ThresholdCubicInequalitySignPattern.lean:464–466`) packages `PointsLemma` as `adm3` (`cK2off D` at `CongruenceAtSplitFrobeniusHolds.lean:660–662`), and `theorem_S_of_numerical_inequalities` (`ShiftedParametersOfDifferingLetters.lean:327–338,361–365`) uses `cK2off D` to sum the zero amplitudes termwise in `Kpp D u u' = 0` over `{t | Gterm t = 0 ∧ ¬ isId t}`. All of these off-diagonal vanishing conclusions hold only conditionally on their stated `[Lean]` inputs (`ATie`, `AmpOK` with its covariance and inequivalence fields, `Ineq2a` for `KOf`, and `ArchimedeanSignatureMatching` plus `KTwoHypotheses` for `PointsLemma` and `Kpp`).

**Remarks.**

1. *Lean counterpart.* The definitions are in `src/Formalism/SharpRestriction/CuspSpanNormBounds/RelevantZeroGramTerms.lean:23–76`, with `IsCRepOn` and `lowK` in `src/Formalism/FormalDegreeBessel/StatementBF.lean:40–42` and `StatementDS.lean:14`. Theorem A is `GlobalTheory.schur_orthogonality_unitary` with `SchurOrth.exists_coefMap`, `inner_rep` and `schur_orthogonality`, and Lemma B is `fdegOf_eq`. Proposition D is `UpperTheory.Lit.Cusp.conv_coef`. Exact lines and review levels are in the [source ledger](../sources/SOURCES.md#chapter-9-gram-predicates).
2. *Classical sources.* Bargmann found the orthogonality relations for the discrete series of the Lorentz group (Ann. of Math. 48 (1947), 568–640). Godement proved them for square-integrable representations of unimodular groups in two notes (C. R. Acad. Sci. Paris 225 (1947), 521–523 and 657–659). Harish-Chandra's formula $d=c^{-1}[W_G]\lvert\varpi(\lambda)\rvert$ for the formal degree is stated in the introduction of *Discrete series II* (Acta Math. 116 (1966), p. 4) and proved in §41, Lemma 82, p. 99. `fdegHC` is its Vandermonde form, and Example 1 shows the Haar constant. Vogan's lowest $K$-type minimizes $\lVert\mu+2\rho_c\rVert$ (Ann. of Math. 109 (1979), Definition 5.1). That is the `vNormSq` clause. The Blattner parameter $\lambda+\rho_n-\rho_c$ is `lowK`. In Knapp's *Representation Theory of Semisimple Groups* (Princeton, 1986), the holomorphic discrete series of $SU(1,1)$ is in §VI.1 (p. 150), equivalent definitions and orthogonality of the discrete series are in §IX.3 (p. 284, Proposition 9.6; §IX.1 Corollary 9.2 is unitary equivalence from infinitesimal equivalence), the discrete series are constructed in §IX.7 (p. 309, Theorem 9.20), and minimal $K$-types are treated in §XV.1 (p. 626). [Paper]
3. *Differences from the classical setting.* The representation is a function on all matrices, constrained only on `UJset ε`. Square integrability is asked of every coefficient. The degree is measured against an unnormalized Mathlib Haar measure, so every numerical use passes through `fdegOf` or an explicit scale, as in the Cayley comparison of [§9.4.8](#conditional-schur-orthogonality-and-formal-degree) and `HCFdeg` in [§9.4.7](#947-formal-degree-ratios-under-a-shift-of-the-parameter). The lowest-type clause of `IsDS` follows Vogan's minimality criterion.
4. *Masullo's counterpart.* Masullo works on the abelian idele class group (Chapters 10–12, pp. 441–520) [Paper]. There every irreducible unitary representation is a character. A noncompact abelian group has no square-integrable characters, so formal degrees appear only on compact pieces, as $1/\mathrm{vol}$ in Example 2. The continuous Plancherel measure takes their place. The off-diagonal problem he meets is biorthogonality of zero eigenmodes, recalled in [§9.5.2](#952-masullos-counterpart). The archive's off-diagonal Gram terms are removed instead by Schur's lemma for inequivalent representations and by orthogonality of vectors inside one discrete series representation. [Expository]

**Review.** Local R3 [Lean, read] covers the definitions, Lemma 1, Theorem A and its two invariance steps (conditional on the named Step 0 geometric interfaces), Lemma B and `fdeg_of_schur` (conditional on `DSSchurOrth`), Proposition D, the cusp-integral glue (conditional on `Decays` and `average_eq_zero`), and the displayed off-diagonal deductions from their named inputs (`ATie`, `AmpOK`, `Ineq2a`, `ArchimedeanSignatureMatching`, `KTwoHypotheses`). The polar decomposition and other geometric inputs in Step 0, `average_eq_zero`, `formal_degree_abstract_form`, `tj_tie`, `tj_schur_diag` and the supply of `AmpOK` remain read at their interfaces [Lean]. The examples and the Hadamard form of Corollary C are [Expository]. The independent, different-source audit of `3162823` was partial: it confirmed Definitions 1–11, Lemma 1 and both examples, accepted the local Schur, unimodularity, formal-degree, Gram, convolution, cusp-glue and twisted-Schur arguments within their stated inputs, and supplied the three corrections incorporated here; the revised build and Pages check are publication self-checks rather than a new final audit. [Source and review record](../sources/SOURCES.md#chapter-9-gram-predicates)

### 9.4.37 Flag normal forms, isotropic quotient alignment, and the amplitude covariance interface

**Motivation.** In [§9.4.36](#9436-unitary-representations-formal-degrees-and-discrete-series-behind-the-gram-off-diagonal-bounds), the off-diagonal vanishing step `tj_schur_off` eliminated a local amplitude operator $J_t : H_{\pi_{u'}} \to H_{\pi_u}$ ($u \ne u'$) as soon as some isometry $\theta$ of the definite Hermitian space $W_0 = (D.\mathrm{sp}.X\,0).V$ satisfied the twisted intertwining relation $\rho_u(h)\,J_t = J_t\,\rho_{u'}(\theta^{-1} h \theta)$ for every $h \in \mathrm{isom}(h_{X_0})$. Why does a double-coset term $t$ between two isotropic flags $F = (X.\mathrm{fl}\,t).\mathrm{fl}$ and $F' = (X.\mathrm{fl}'\,t).\mathrm{fl}$ in the ambient space $V = (\mathrm{hS}\,D).V$ produce such a twist $\theta$, and why must the intertwining pass through a quotient modulo isotropic flag vectors? Two geometric obstacles stand in the way. First, $W_0$ sits inside $V$ in two different ways: via the reference embedding $\iota_0 = D.\mathrm{sp}.\mathrm{iXY}\,0$ on the left flag $F$, and via the transported embedding $\delta \circ \iota_0$ on the right flag $F'$. Second, an ambient isometry $\sigma \in \mathrm{isom}(h_T)$ that fixes both extended flags $F.X^+ \sqcup F'.X^+$ pointwise cannot map $\iota_0(W_0)$ into itself in general; it preserves $\iota_0(W_0)$ only modulo the isotropic flag span $H_{\mathrm{hyp}} = \operatorname{span}_E(e^{\mathrm{hyp}})$ (the predicate `IndW`). This section reads `tj_tie` (`KappaEndpoints.lean:622–739`), its normal-form and definite-quotient suppliers (`nf_core`, `perpS`, `tj_Q`, `tj_zm`, `tj_W_zm`, `tj_lift`, `tj_mk`, `tj_side`, `tj_cov`, and the lifting bodies in `LiftingDecomposition.lean`), the diagonal counterpart `tj_schur_diag` / `tj_Jt_diag`, and every clause of the structural hypothesis `AmpOK` (`LatticeIndexAndWeightTheory.lean:119–135`).

**Example [Expository] (non-trivial twist $\theta \ne I_2$ and non-zero quotient errors in $\mathbb Q(i)^5$).** Take $F = \mathbb Q$, $E = \mathbb Q(i)$ with conjugation $\overline{a+bi} = a-bi$ and $\operatorname{Tr}_{E/F}(x) = x + \bar{x}$, ranks $k = 2$ and $r = 1$, and prime scale $T_0 = 5$. On $V = E^5$ with standard basis $(w_1, w_2, e_0, f_0, z_m)$, define the Hermitian form (conjugate-linear in the first slot, $E$-linear in the second, matching `HSpace.hT`)
$$h_T(x, y) = \bar{x}_1 y_1 + \bar{x}_2 y_2 + \bar{x}_3 y_4 + \bar{x}_4 y_3 - 5 \bar{x}_5 y_5,$$
of signature $(3, 2) = (k+r, r+1)$. Here $W_0 = E^2$ carries $h_{X_0}(u, v) = \bar{u}_1 v_1 + \bar{u}_2 v_2$ and embeds via $\iota_0(u_1, u_2) = (u_1, u_2, 0, 0, 0)$, $(e_0, f_0)$ is a hyperbolic pair ($h_T(e_0, e_0) = h_T(f_0, f_0) = 0$, $h_T(e_0, f_0) = 1$), and $h_T(z_m, z_m) = -5$. Set $c_{\mathrm{Of}}(u) = 1$ and $c_{\mathrm{Of}}(u') = i$, so $z_m(u) = z_m$ and $z_m(u') = -i z_m$ (`zmOf`).

1. *The two flags and their zero-Gram normal form.* Compose four elementary isometries of $h_T$: the block unitary $U_{\mathrm{blk}}(w_1, w_2, e_0, f_0, z_m) = (i w_2, w_1, e_0, f_0, i z_m)$, the Eichler shear $N_2$ sending $w_2 \mapsto w_2 + e_0$ and $f_0 \mapsto f_0 - w_2 - \frac{1}{2} e_0$, the hyperbolic swap $S_{\mathrm{hyp}}$ exchanging $e_0 \leftrightarrow f_0$, and the Eichler shear $N_1$ sending $w_1 \mapsto w_1 + e_0$ and $f_0 \mapsto f_0 - w_1 - \frac{1}{2} e_0$. Put $\delta = N_1 S_{\mathrm{hyp}} N_2 U_{\mathrm{blk}} \in \mathrm{isom}(h_T)$. The left flag is $F = (e_0, z_m)$; the right flag is $F' = (\delta(e_0), \delta(-i z_m)) = (-w_1 - \frac{1}{2} e_0 + f_0,\, z_m)$. Their relative Gram matrix $\hat{Z}(F, F')_{ab} = h_T(F.\mathrm{fvec}_a, F'.\mathrm{fvec}_b)$ is $\operatorname{diag}(1, -5)$, with leading minors $D_1 = 1 \ne 0$ and $D_2 = -5$. Hence $G_{\mathrm{flag}}(F, F') = \lvert D_2 \rvert^2 - 25 \lvert D_1 \rvert^2 = 25 - 25 = 0$. Moreover $F.X \cap F'.X = \{0\}$, which forces $F.\mathrm{LieN} \cap F'.\mathrm{LieN} = \{0\}$, so `Relevant` holds ($j = 1$, $c = 1$).
2. *The common lift complement $W_t$ and the twist $\theta$.* The joint base span $V_0(F, F') = F.X^+ + F'.X^+ = \operatorname{span}_E\{e_0, F'.e_0, z_m\}$ has dimension $3$. Because $\mathrm{II}(F, F') = F.X \cap F'.X = \{0\}$, its orthogonal complement $W_t = \operatorname{perpS}(V_0(F, F'))$ is $2$-dimensional and anisotropic, with orthonormal basis $w_{t,1} = w_1 + e_0$ and $w_{t,2} = w_2$. Modulo $F.X = E e_0$ on the left and $F'.X = E F'.e_0$ on the right, the two embeddings of $u = (u_1, u_2) \in W_0$ split uniquely as
   $$\iota_0(u) = \underbrace{(u_1 w_{t,1} + u_2 w_{t,2})}_{b(u) \in W_t} - u_1 e_0, \qquad \delta(\iota_0(u)) = \underbrace{(u_2 w_{t,1} + i u_1 w_{t,2})}_{b'(u) \in W_t} + i u_1 F'.e_0.$$
   Both projections $b, b' : W_0 \xrightarrow{\sim} W_t$ are isometries, and neither quotient error vanishes when $u_1 \ne 0$. Comparing them on $W_0$ gives the non-trivial unitary twist
   $$\theta = b^{-1} \circ b' : (u_1, u_2) \mapsto (u_2, i u_1), \qquad \theta = \begin{pmatrix} 0 & 1 \\ i & 0 \end{pmatrix} \in U_2(\mathbb Q(i)), \qquad \theta^{-1} = \begin{pmatrix} 0 & -i \\ 1 & 0 \end{pmatrix}.$$
3. *Ambient extension $\sigma$, $\theta^{-1} h \theta$, and quotient-error cancellation.* Take the non-commuting isometry $h = \frac{1}{5}\begin{pmatrix} 3 & 4 \\ -4 & 3 \end{pmatrix} \in U_2(\mathbb Q(i))$. Conjugating by $\theta$ yields a genuinely distinct matrix:
   $$\theta^{-1} h \theta = \begin{pmatrix} 0 & -i \\ 1 & 0 \end{pmatrix} \frac{1}{5}\begin{pmatrix} 3 & 4 \\ -4 & 3 \end{pmatrix} \begin{pmatrix} 0 & 1 \\ i & 0 \end{pmatrix} = \frac{1}{5}\begin{pmatrix} 3 & 4i \\ 4i & 3 \end{pmatrix} \ne h.$$
   Transport $h$ to $h_t = b \circ h \circ b^{-1}$ on $W_t$ ($w_{t,1} \mapsto \frac{3}{5} w_{t,1} - \frac{4}{5} w_{t,2}$, $w_{t,2} \mapsto \frac{4}{5} w_{t,1} + \frac{3}{5} w_{t,2}$) and extend by the identity on $W_t^\perp = V_0(F, F')$. In the standard basis $(w_1, w_2, e_0, f_0, z_m)$, using $w_1 = w_{t,1} - e_0$ and $f_0 = w_{t,1} + F'.e_0 - \frac{1}{2} e_0$, this unique ambient isometry is
   $$\sigma = \frac{1}{5}\begin{pmatrix} 3 & 4 & 0 & -2 & 0 \\ -4 & 3 & 0 & -4 & 0 \\ -2 & 4 & 5 & -2 & 0 \\ 0 & 0 & 0 & 5 & 0 \\ 0 & 0 & 0 & 0 & 5 \end{pmatrix} \in \mathrm{isom}(h_T).$$
   By construction $\sigma$ fixes $e_0$, $F'.e_0$ and $z_m$ pointwise. At $u = (1, 0) \in W_0$, one checks both quotient errors directly:
   $$\sigma(\iota_0(1, 0)) - \iota_0(h(1, 0)) = \left(\frac{3}{5}, -\frac{4}{5}, -\frac{2}{5}, 0, 0\right) - \left(\frac{3}{5}, -\frac{4}{5}, 0, 0, 0\right) = -\frac{2}{5} e_0 \in E e_0,$$
   $$(\delta^{-1} \sigma \delta)(\iota_0(1, 0)) - \iota_0\bigl((\theta^{-1} h \theta)(1, 0)\bigr) = \left(\frac{3}{5}, \frac{4i}{5}, \frac{2i}{5}, 0, 0\right) - \left(\frac{3}{5}, \frac{4i}{5}, 0, 0, 0\right) = \frac{2i}{5} e_0 \in E e_0.$$
   Both differences are non-zero multiples of $e_0$ that disappear in the Levi quotient modulo $E e_0$. If one omits the $\theta$-conjugation on the right and subtracts $\iota_0(h(1, 0))$ instead, the second coordinate becomes $\frac{4+4i}{5} \ne 0$, leaving $E e_0$.

**Definitions (aligned with `BlockEnds.lean`, `MemOfOrthogonalAnisotropic.lean`, `KappaEndpoints.lean`, and `LatticeIndexAndWeightTheory.lean`).** Let $E/F$ be a CM quadratic extension with involution $x \mapsto \bar{x}$ (`star`) and let $S = \mathrm{hS}\,D = D.\mathrm{sp}.Y\,0$ be the ambient Hermitian space of dimension $k + 2r + 1$ (`p_rankV`, `LatticeGluingRadicals.lean:336–344`), whose form $h_T : V \times V \to E$ is conjugate-linear in the first variable and $E$-linear in the second (`DataSpaces.lean:34`, `a_herm` at `LatticeGluingRadicals.lean:408–410`). Write $\mathrm{isom}(h_T)$ for the subgroup of $E$-linear equivalences preserving $h_T$ (`StatementLat.lean:15–27`). [Lean, read]

1. *Orthogonal complements and geometric flags (`BlockEnds.lean:14–82`).* For a submodule $U \subseteq V$, `perpS S U` (`:16–25`) is $\{y \in V : \forall x \in U,\, h_T(x, y) = 0\}$. A flag `F : FlagG S r T` (`:26–33`) consists of an $E$-linearly independent $r$-tuple $F.e : \mathrm{Fin}\,r \to V$ of pairwise orthogonal isotropic vectors and a last vector $F.z \in V$ satisfying $h_T(F.e_a, F.z) = 0$ and $h_T(F.z, F.z) = -T$; `F.fvec` (`:36`) appends $F.z$ to $F.e$. Its partial spans are $F.X_a = \operatorname{span}_E\{F.e_i : i < a\}$ (`FlagG.Xa`, `:38–39`), $F.X = \operatorname{span}_E(\operatorname{range} F.e)$ (`:41`), $F.X^+ = F.X \sqcup E F.z$ (`FlagG.Xplus`, `:43`), and $F.X^{+,\perp} = \operatorname{perpS}(S, F.X^+)$ (`:45`). For two flags $F, F'$ with parameters $T, T'$, put $\mathrm{Isp}(F, F') = F.X \cap F'.X$ (`:65`), $\hat{Z}(F, F')_{ab} = h_T(F.\mathrm{fvec}_a, F'.\mathrm{fvec}_b)$ (`:14, 53–54`), leading $l \times l$ minors $D_l(F, F')$ (`Dl`, `:56–60`), and (`Gflag`, `:62–63`)
   $$G_{\mathrm{flag}}(F, F') = D_{r+1}(F, F')\,\overline{D_{r+1}(F, F')} - T T'\,D_r(F, F')\,\overline{D_r(F, F')}.$$
   The unipotent Lie algebra `F.LieN` (`:67–71`) consists of skew-Hermitian $Y \in \operatorname{End}_E(V)$ mapping $F.X_a \to F.X_{a-1}$ ($1 \le a \le r$) and $\operatorname{perpS}(S, F.X) \to F.X$. Its linear functional is $\ell_F(Y) = \sum_{i < r} \mathrm{coef}_X(Y(F.\mathrm{fvec}_{i+1}), i)$ (`:73–74`), and `Relevant F F'` over $F$ (`:76–81`) asks that $\operatorname{Tr}_{E/F}(\ell_F(Y)) = \operatorname{Tr}_{E/F}(\ell_{F'}(Y))$ for all $Y \in F.\mathrm{LieN} \cap F'.\mathrm{LieN}$. For each word $u$, `D.zmOf u` (`RhoDetPrimeEqMuTildeMulChiPow.lean:348–349`) is $(D.\mathrm{cOf}\,u)^{-1} z_m$.
2. *Slot-flipped normal-form records (`MemOfOrthogonalAnisotropic.lean:11–128` and `KappaEndpoints.lean:31–46`).* The counting library `S6.HermSpace` takes its form $B$ to be $E$-linear in the first slot and conjugate-linear in the second (`:12`). Accordingly, `nfH S` (`KappaEndpoints.lean:31–35`) sets $B(x, y) = h_T(y, x)$ (`S.hT.flip`), and `nfF F hT` (`:36–46`) packages `F : FlagG S r T` ($T \ne 0$) as a `FlagD (nfH S) r`. On `FlagD`, `F.Aniso` (`MemOfOrthogonalAnisotropic.lean:40–41`) means that every $w \in V$ orthogonal to all $F.e_a$ ($0 \le a \le r$) with $B(w, w) = 0$ lies in $F.X$. For $F, F' : \mathrm{FlagD}$, put $\mathrm{II}(F, F') = F.X \cap F'.X$ (`:72`) and $V_0(F, F') = F.X \sqcup F'.X \sqcup \operatorname{span}_E\{F.z, F'.z\}$ (`:94–95`). Given $j \le r$ and $c \in E$, `NFFull F F' j hj c` (`:101–121`) records: `NFShape` ($c \ne 0$, $\dim_E \mathrm{II} = r - j$, common level structure above $j$, $F.X = F.X_j \oplus \mathrm{II}$, $F'.X = F'.X_j \oplus \mathrm{II}$, and $F'.z - c F.z \in F.X \sqcup F'.X$), norm compatibility $c \bar{c} T = T'$, non-vanishing $j$-th minor $D_j \ne 0$, $\dim_E V_0 = r + j + 1$, the radical characterizations $\{x \in F.X : B(V_0, x) = 0\} = \mathrm{II}$ (`hk`, `:117`) and $\{x \in F'.X : B(V_0, x) = 0\} = \mathrm{II}$ (`hk'`, `:118`), and the quotient splittings (`hs, hs'`, `:119–120`) asserting that every $w$ orthogonal to $F.\mathrm{fvec}$ (respectively $F'.\mathrm{fvec}$) differs by an element of $F.X$ (respectively $F'.X$) from a vector in $V_0^\perp$. A submodule $W_t \subseteq V$ satisfies `IsLift F F' Wt` (`:125–127`) if $W_t \subseteq V_0(F, F')^\perp$, $W_t \cap \mathrm{II}(F, F') = \{0\}$, and $V_0(F, F')^\perp \subseteq W_t \sqcup \mathrm{II}(F, F')$.
3. *Induced Levi action `IndW` and the `AmpOK` interface (`LatticeIndexAndWeightTheory.lean:116–138, 426`).* Write $\iota_0 = D.\mathrm{sp}.\mathrm{iXY}\,0 : W_0 \to V$ and $H_{\mathrm{hyp}} = \operatorname{span}_E(\operatorname{range} D.\mathrm{sp}.\mathrm{hypE})$. For $\sigma \in (V \simeq_E V)$ and $h \in (W_0 \simeq_E W_0)$, define (`:116–117`)
   $$\mathrm{IndW}\,D\,\sigma\,h \iff \forall w \in W_0,\ \sigma(\iota_0 w) - \iota_0(h w) \in H_{\mathrm{hyp}}.$$
   For a term-tie datum `X : TermTie D` (`FlagEEqHyperbolic.lean:18–78`), `AmpOK X` (`LatticeIndexAndWeightTheory.lean:119–135`) is the conjunction of one outer frame-pinning clause and an existential package $(\rho, \delta)$ with six structural clauses:
   - `hfl` (`:120`): for all words $u, u'$ and every $t : D.s.\mathrm{Term}\,u\,u'$, the left flag is pinned to the standard hyperbolic basis and word vector: $(X.\mathrm{fl}\,t).\mathrm{fl}.e = D.\mathrm{sp}.\mathrm{hypE}$ and $(X.\mathrm{fl}\,t).\mathrm{fl}.z = D.\mathrm{zmOf}\,u$.
   - `hρ` (`:123–124`): for each word $u$, $\rho_u : (W_0 \simeq_E W_0) \to \mathcal B(H_{\pi_u})$ satisfies $\rho_u(1) = \mathrm{id}$ and $\rho_u(h h') = \rho_u(h) \circ \rho_u(h')$ for all $h, h' \in \mathrm{isom}(h_{X_0})$.
   - `hirr` (`:125`): for each $u$, $H_{\pi_u}$ has no $\mathbb C$-submodule other than $\{0\}$ and $H_{\pi_u}$ invariant under $\rho_u(\mathrm{isom}(h_{X_0}))$.
   - `hno` (`:126–127`): for $u \ne u'$, any $P \in \mathcal B(H_{\pi_{u'}}, H_{\pi_u})$ satisfying $\rho_u(h) P = P \rho_{u'}(h)$ on $\mathrm{isom}(h_{X_0})$ is $0$.
   - `hδ` (`:128–129`): for each $(u, u', t)$, $\delta_{u, u', t} \in \mathrm{isom}(h_T)$ transports the standard frame to the right flag: $\delta_{u, u', t}(e_a^{\mathrm{hyp}}) = (X.\mathrm{fl}'\,t).\mathrm{fl}.e_a$ for all $a$ and $\delta_{u, u', t}(D.\mathrm{zmOf}\,u') = (X.\mathrm{fl}'\,t).\mathrm{fl}.z$.
   - `hcov` (`:130–133`): for each $(u, u', t)$, every $\sigma \in \mathrm{isom}(h_T)$ fixing $X^+(X.\mathrm{fl}\,t) \sqcup X^+(X.\mathrm{fl}'\,t)$ pointwise, and all $h, h' \in \mathrm{isom}(h_{X_0})$, if $\mathrm{IndW}\,D\,\sigma\,h$ and $\mathrm{IndW}\,D\,(\delta_{u, u', t}^{-1} \sigma \delta_{u, u', t})\,h'$ hold, then $\rho_u(h) \circ X.J_t(t) = X.J_t(t) \circ \rho_{u'}(h')$.
   - `hnorm` (`:134`): on the diagonal $u = u'$, if $t$ is a relevant non-identity zero-Gram term (`IsInertiaCyclotomicGeneratorElement t`, `:34–35`) satisfying the unpacked normal form `NF X t` (`:81–90`), then $\delta_{u, u, t}(x) - x \in (X.\mathrm{fl}'\,t).\mathrm{fl}.X$ for every $x \in \operatorname{perpS}(S, X^+(X.\mathrm{fl}\,t) \sqcup X^+(X.\mathrm{fl}'\,t))$.

   In the same file, `TieOK X u` (`:136–138`) bundles diagonal `FrameHyp`, `TermInj`, `NormOK`, and `AmpOK X`, while `AmpF Fm At` (`:426`) asserts `AmpOK (At x hx i)` across a family `Fm` above $x_1$.

**Lemma 1 (slot-flip dictionary and normal-form invocation, `nf_core` and `normal_form_of_identity_cell`, `KappaEndpoints.lean:47–309`).** Fix `X : TermTie D` and $t : D.s.\mathrm{Term}\,u\,u'$ with `D.s.relevant t` and `D.s.Gterm t = 0`. Then there exist $j \le r$ and $c \in E$ such that `NFFull` holds for `(nfF (X.fl t).fl _, nfF (X.fl' t).fl _)`. If moreover $u = u'$, $\neg D.s.\mathrm{isId}\,t$, and $T_u$ avoids the two excluded host primes $g_0, g_1$, then $1 \le j$ and `NF X t` holds. [Lean, read]

*Proof.* Under $B = h_T.\mathrm{flip}$, lines 49–96 verify `(nfF F).Xa a = F.Xa a`, `(nfF F).X = F.X`, `(nfF F).z = F.z`, `II = Isp F F'`, `V0 = F.Xplus ⊔ F'.Xplus`, and $D_l(F, F') = \overline{D_l^{\mathrm{S6}}(\mathrm{nfF}\,F, \mathrm{nfF}\,F')}$ (since entrywise conjugation commutes with determinants), whence $G_{\mathrm{val}}^{\mathrm{S6}} = G_{\mathrm{flag}}(F, F')$ (`nf_G`, `:91–96`). Similarly, `nf_LieN` (`:98–115`), `nf_ell` (`:116–127`), and `nf_rel` (`:128–136`) translate `Relevant` using the CM trace identity $\operatorname{Tr}_{E/F}(x) = x + \bar{x}$ (`tie_trace`, `CellFin.lean:16–64`, proved from $[E : F] = 2$ and $\operatorname{Gal}(E/F) = \{1, \mathrm{star}\}$). Choosing any complex embedding $\sigma : E \hookrightarrow \mathbb C$, `nf_core` (`:269–284`) feeds positivity $T_u > 0$ (`tie_Tu_pos`), conjugation compatibility `p_starConj`, positive definiteness on $X^{+,\perp} \setminus X$ (`p_posX` via `nf_pos`, `:137–143`), `X.rel_iff`, and `X.G_eq` into `Final.S6.normalForm` (`AutBoundOfMinkowskiBound.lean:20–23`, traced into its degenerate branch in [§9.4.38](#9438-why-the-degenerate-flag-branch-is-impossible)) to obtain $(j, c, \mathrm{NFFull})$. When $u = u'$ and $\neg D.s.\mathrm{isId}\,t$, if $j = 0$ then `Final.S6.nFJZero` (`:15–18`, `[Lean]`) forces equal partial flags $F'.X_a = F.X_a$ and $F'.z - c F.z \in F.X$, so $F'.X^+ = F.X^+$ (`nf_Xplus_eq`, `:240–258`), contradicting $\neg D.s.\mathrm{isId}\,t$ via `cIdFlag_of_tie` (`IdentityCellAdmissibleOfNormalisation.lean:14`, `[Lean]`); thus $1 \le j$ (`nf_j_pos`, `:285–298`), and `nf_gen` (`:144–239`) unpacks `NFFull` into `NF X t` (`normal_form_of_identity_cell`, `:299–309`). $\square$

**Prime condition for one diagonal term.** The archived interfaces `nf_j_pos`, `normal_form_of_identity_cell`, `amplitude_scalar_on_diagonal`, and `cIdFlag_of_tie` ask for the exclusion at every word. The single-word version above specializes the underlying proof. Fix the current $u$ and $t$ in `cIdFlag_of_steps` (`UnitriangularFrameLift.lean:60–101`). The only uses of the all-word hypothesis are at lines 83–84. They make each prime $g_i$ coprime to the prime $T_u$, so a prime ideal over $g_i$ excludes $T_u$. The resulting two congruences force the root of unity to be $1$. Applying the supplied frame lift then gives $\mathrm{isId}(t)$ from equality of the partial and enlarged flags and relevance at this term. For $j=0$ those flag equalities are exactly the inputs of the preceding contradiction, so the same fixed-word argument gives $1\le j$ and supplies `NF X t` to `hnorm` in Corollary B. [Expository] [Source locators](../sources/SOURCES.md#chapter-9-the-degenerate-normal-form-branch)

**Lemma 2 (definite-quotient surjectivity and scalar-shifted orthogonality, `tj_Q`, `tj_zm`, `tj_W_zm`, `KappaEndpoints.lean:539–620`).** Assume $e^{\mathrm{hyp}}$ is $E$-linearly independent in $V = (\mathrm{hS}\,D).V$.

1. For every $u$ and $w \in W_0$, $h_T(\iota_0 w, D.\mathrm{zmOf}\,u) = 0$ (`tj_W_zm`), and $h_T(y, D.\mathrm{zmOf}\,u) = 0$ implies $h_T(z_m, y) = 0$ (`tj_zm`).
2. If $y \in V$ satisfies $h_T(e_a^{\mathrm{hyp}}, y) = 0$ for all $a < r$ and $h_T(z_m, y) = 0$, then $y - \iota_0 w \in H_{\mathrm{hyp}}$ for some $w \in W_0$ (`tj_Q`). [Lean, read]

*Proof.* Since $D.\mathrm{zmOf}\,u = (D.\mathrm{cOf}\,u)^{-1} z_m$ with $D.\mathrm{cOf}\,u \ne 0$, $E$-linearity of $h_T$ in its second slot and $h_T(\iota_0 w, z_m) = 0$ give item 1 after Hermitian symmetry. For item 2, $m \ge 2 > 0$ makes $\iota_0$ an isometric—hence injective, by non-degeneracy of $h_{X_0}$—embedding (`:543–549`). Define $L : V \to E^r \times E$ by $L(v) = \bigl((h_T(e_a^{\mathrm{hyp}}, v))_{a < r},\, h_T(z_m, v)\bigr)$. For any $(c, d) \in E^r \times E$, the prime $T_0 = D.\mathrm{sp}.T$ is non-zero in $E$, and the vector $v = \sum_{a < r} c_a f_a^{\mathrm{hyp}} + (-T_0)^{-1} d\,z_m$ satisfies $L(v) = (c, d)$ because $h_T(e_b^{\mathrm{hyp}}, f_a^{\mathrm{hyp}}) = \delta_{ba}$, $h_T(z_m, z_m) = -T_0$, and $z_m \perp e^{\mathrm{hyp}}, f^{\mathrm{hyp}}$ (`:554–565`). Thus $L$ is surjective. Rank–nullity and $\dim_E V = k + 2r + 1$ (`p_rankV`) yield $\dim_E \ker L = (k + 2r + 1) - (r + 1) = k + r$ (`:566–570`). Because $H_{\mathrm{hyp}} \perp \iota_0(W_0)$ and $h_{X_0}$ is non-degenerate, $H_{\mathrm{hyp}} \cap \iota_0(W_0) = \{0\}$ (`:571–581`), so $\dim_E(H_{\mathrm{hyp}} \oplus \iota_0(W_0)) = r + k = \dim_E \ker L$ (`:582–589`). Both summands lie in $\ker L$, hence $H_{\mathrm{hyp}} \oplus \iota_0(W_0) = \ker L$, decomposing any $y \in \ker L$ as $x + \iota_0 w$ with $x \in H_{\mathrm{hyp}}$ (`:590–608`). $\square$

**Lemma 3 (common lift complement, two-sided isometric projections, and anisotropic extension, `KappaEndpoints.lean:350–421` and `LiftingDecomposition.lean:49–173`).** Let $H = (V, B)$ be a finite-dimensional `S6.HermSpace` over a field $K$ with involution, and let $F, F' : \mathrm{FlagD}\,H\,r$ satisfy `NFFull F F' j hj c`.

1. *Common lift (`tj_lift`, `:404–421`, and `lifting_isometry_weight`, `LiftingDecomposition.lean:135–173`).* There exists $W_t \subseteq V$ satisfying `IsLift F F' Wt` ($V_0(F, F')^\perp = W_t \oplus \mathrm{II}(F, F')$). For every $w$ orthogonal to $F.e$ (respectively $F'.e$), there is a unique $w_t \in W_t$ with $w - w_t \in F.X$ (respectively $w - w_t \in F'.X$).
2. *Isometric side equivalences (`tj_mk`, `:350–369`, and `tj_side`, `:371–402`).* Suppose $q : U \times U \to K$ has trivial left radical and $\kappa : U \to V$ is $K$-linear with $B(\kappa w, \kappa w') = q(w, w')$, $B(F.e_a, \kappa w) = 0$, and every $y \perp F.e$ lies in $\kappa(U) + F.X$. Then assigning to $w \in U$ the unique $b(w) \in W_t$ with $\kappa w - b(w) \in F.X$ defines a $K$-linear bijection $b : U \xrightarrow{\sim} W_t$ preserving the form: $B(b w, b w') = q(w, w')$.
3. *Anisotropic extension fixing $V_0$ (`lifting_anisotropic`, `lifting_unitary`, `lifting_fixes_base_vector`, `LiftingDecomposition.lean:87–134`).* If $F$ and $F'$ satisfy `Aniso`, then $W_t$ is anisotropic, $V = W_t \oplus \operatorname{perpL}(H, W_t)$, and every $B$-isometry $h_t : W_t \to W_t$ extends uniquely to a bijective $B$-isometry $g : V \to V$ acting as the identity on $\operatorname{perpL}(H, W_t)$; in particular $g(y) = y$ for all $y \in V_0(F, F')$. [Lean, read]

*Proof.* (1) By the radical clause `hk` of `NFFull`, every $i \in \mathrm{II}(F, F')$ pairs to zero with $V_0(F, F')$, so $\mathrm{II}(F, F') \subseteq P := V_0(F, F')^\perp$. Choose any $K$-linear complement $C$ of $\mathrm{II}(F, F')$ in $V$ and set $W_t = C \cap P$. Clearly $W_t \subseteq P$ and $W_t \cap \mathrm{II} = \{0\}$; decomposing $w \in P$ as $i + c$ ($i \in \mathrm{II}, c \in C$) gives $c = w - i \in P$, so $P = W_t \oplus \mathrm{II}$ (`tj_lift`). Given $w \perp F.e$, the `NFFull` clause `hs` supplies $x \in F.X$ with $w - x \in P = W_t \oplus \mathrm{II}$; writing $w - x = w_t + i$ ($w_t \in W_t, i \in \mathrm{II} \subseteq F.X$) gives $w - w_t = x + i \in F.X$. If $w'_t \in W_t$ also satisfies $w - w'_t \in F.X$, then $w'_t - w_t \in W_t \cap F.X \subseteq P \cap F.X = \mathrm{II}$ (by `hk`), hence $w'_t - w_t \in W_t \cap \mathrm{II} = \{0\}$ (`lifting_isometry_weight`, forwarded as `liftIsoW` at `LiftFixesBaseVector.lean:8`). The $F'$ case is identical via `hs'` and `hk'`.

(2) Uniqueness makes $b : U \to W_t$ $K$-linear (`tj_mk`): since $\kappa(w + w') - (b w + b w') = (\kappa w - b w) + (\kappa w' - b w') \in F.X$ and $b w + b w' \in W_t$, uniqueness forces $b(w + w') = b w + b w'$, and similarly for scalars. Expanding $\kappa w = (\kappa w - b w) + b w$ gives
$$B(\kappa w, \kappa w') = B(b w, b w') + B(\kappa w - b w, \kappa w') + B(b w, \kappa w' - b w').$$
Both cross terms vanish by `tj_X_perp` (`:328–334`) because $\kappa w - b w, \kappa w' - b w' \in F.X$ while $\kappa w'$ and $b w \in W_t \subseteq V_0^\perp$ are orthogonal to $F.X$. Hence $B(b w, b w') = q(w, w')$. If $b w = 0$, then $\kappa w \in F.X$, so $q(w, w') = B(\kappa w, \kappa w') = 0$ for all $w'$, forcing $w = 0$. For $p \in W_t$, the hypothesis $W_t \perp F.e$ gives $w \in U$ with $p - \kappa w \in F.X$, so $\kappa w - p \in F.X$ and uniqueness gives $p = b w$ (`tj_side`).

(3) If $w \in W_t$ satisfies $B(w, w) = 0$, then $w \in V_0^\perp$ is orthogonal to all $F.e_a$ and $F'.e_a$; `F.Aniso` and `F'.Aniso` force $w \in F.X \cap F'.X = \mathrm{II}$, so $w \in W_t \cap \mathrm{II} = \{0\}$ (`lifting_anisotropic`). On a finite-dimensional anisotropic subspace $W_t$, the pairing map $W_t \to K^{\dim W_t}$ against a basis is injective and hence surjective (`repr_aniso`, `ExistsHasLeadingCoeffOfMemSpanBelow.lean:1597–1624`), yielding $V = W_t \oplus \operatorname{perpL}(H, W_t)$ (`aniso_decomp`, `aniso_isCompl`, `LiftingDecomposition.lean:49–82`). Defining $g = h_t \oplus \mathrm{id}_{W_t^\perp}$ via `LinearMap.ofIsCompl` preserves $B$ because the two summands are orthogonal, is injective by non-degeneracy of $B$ (hence bijective in finite dimension), and is unique (`lifting_unitary`, forwarded as `liftUnitary` at `LiftFixesBaseVector.lean:7`). Since $W_t \subseteq V_0^\perp$, every $y \in V_0(F, F')$ lies in $\operatorname{perpL}(H, W_t)$ and satisfies $g(y) = y$ (`lifting_fixes_base_vector`, forwarded at `:6`). $\square$

**Theorem A (twisted quotient alignment across two flags, `tj_cov` and `tj_tie`, `KappaEndpoints.lean:423–479, 622–739`).** Let `X : TermTie D`, words $u, u'$, and $t : D.s.\mathrm{Term}\,u\,u'$ satisfy `D.s.relevant t`, `D.s.Gterm t = 0`, $(X.\mathrm{fl}\,t).\mathrm{fl}.e = D.\mathrm{sp}.\mathrm{hypE}$, and $(X.\mathrm{fl}\,t).\mathrm{fl}.z = D.\mathrm{zmOf}\,u$. Let $\delta : V \simeq_E V$ satisfy $\delta \in \mathrm{isom}(h_T)$, $\delta(e_a^{\mathrm{hyp}}) = (X.\mathrm{fl}'\,t).\mathrm{fl}.e_a$ for all $a$, and $\delta(D.\mathrm{zmOf}\,u') = (X.\mathrm{fl}'\,t).\mathrm{fl}.z$. Then there exists $\theta \in \mathrm{isom}(h_{X_0})$ such that:

1. *Diagonal triviality:* if $\delta x - x \in (X.\mathrm{fl}'\,t).\mathrm{fl}.X$ for every $x \in \operatorname{perpS}(S, X^+(X.\mathrm{fl}\,t) \sqcup X^+(X.\mathrm{fl}'\,t))$, then $\theta = 1$;
2. *Simultaneous quotient alignment:* for every $h \in \mathrm{isom}(h_{X_0})$, there exists $\sigma \in \mathrm{isom}(h_T)$ fixing $X^+(X.\mathrm{fl}\,t) \sqcup X^+(X.\mathrm{fl}'\,t)$ pointwise and satisfying both $\mathrm{IndW}\,D\,\sigma\,h$ and $\mathrm{IndW}\,D\,(\delta^{-1} \sigma \delta)\,(\theta^{-1} h \theta)$. [Lean, read]

*Proof.* Lemma 1 supplies $(j, c, \mathrm{NFFull})$ on the flipped flags $F = \mathrm{nfF}\,((X.\mathrm{fl}\,t).\mathrm{fl})$ and $F' = \mathrm{nfF}\,((X.\mathrm{fl}'\,t).\mathrm{fl})$ (`:633`). Both flags satisfy `Aniso` by `tie_aniso` (`CellFin.lean:65–85`, proved by contradiction from `p_posX` at `:656–663`). Apply `tj_cov` (`:423–479`) to $U = W_0$ with flipped form $q(w, w') = h_{X_0}(w', w)$, left embedding $\kappa = \iota_0$, and right embedding $\kappa' = \delta \circ \iota_0$ (`:664–710`):
- $\kappa$ and $\kappa'$ preserve $q$ because $\iota_0$ and $\delta$ are isometries (`:666`);
- $\kappa(W_0) \perp F.\mathrm{fvec}$ and $\kappa'(W_0) \perp F'.\mathrm{fvec}$ follow from $e^{\mathrm{hyp}} \perp \iota_0(W_0)$, Lemma 2(1) (`tj_W_zm`), and $\delta$-invariance (`:667–678`);
- quotient surjectivity holds on the left by Lemma 2(2) (`tj_Q` and `tj_zm`, `:679–689`) and on the right by applying Lemma 2(2) to $\delta^{-1} y$ and pushing forward along $\delta(H_{\mathrm{hyp}}) \subseteq (X.\mathrm{fl}'\,t).\mathrm{fl}.X$ (`hδX`, `:639–646, 690–710`).

Inside `tj_cov`, Lemma 3(1)–(2) builds a common lift $W_t$ and two $q$-isometric equivalences $b, b' : W_0 \xrightarrow{\sim} W_t$ with $\kappa w - b w \in F.X$ and $\kappa' w - b' w \in F'.X$ (`:435–440`). Define $\theta = b^{-1} \circ b'$ (`b'.trans b.symm`, `:441`), so $b(\theta w) = b'(w)$ and $\theta \in \mathrm{isom}(h_{X_0})$ (`:442–444, 711`).

For conclusion (1), assume $\delta p - p \in F'.X$ for all $p \in V_0(F, F')^\perp$. For any $w \in W_0$, $p = b w \in W_t \subseteq V_0^\perp$ satisfies $\kappa w - p \in F.X = H_{\mathrm{hyp}}$, hence $\delta(\kappa w - p) \in F'.X$, and (`:712–722`)
$$\kappa' w - b w = \delta(\iota_0 w - b w) + (\delta(b w) - b w) \in F'.X.$$
Uniqueness of $b' w$ forces $b w = b' w$, so $\theta w = b^{-1}(b' w) = w$ (`:445–447`).

For conclusion (2), given $h \in \mathrm{isom}(h_{X_0})$, transport $h$ to the $B$-isometry $h_t = b \circ h \circ b^{-1}$ on $W_t$ (`:449–453`). Lemma 3(3) extends $h_t$ to $\sigma \in \mathrm{isom}(h_T)$ acting as the identity on $W_t^\perp \supseteq V_0(F, F') = X^+(X.\mathrm{fl}\,t) \sqcup X^+(X.\mathrm{fl}'\,t)$, which in particular fixes $F.X$ and $F'.X$ pointwise (`:454–456, 725–726`). On the left, writing $\kappa w = (\kappa w - b w) + b w$ with $\kappa w - b w \in F.X$ and $\sigma(b w) = h_t(b w) = b(h w)$ gives (`:457–465, 727–729`)
$$\sigma(\kappa w) - \kappa(h w) = (\kappa w - b w) - (\kappa(h w) - b(h w)) \in F.X = H_{\mathrm{hyp}}.$$
On the right, set $v = (\theta^{-1} h \theta)(w) = b'^{-1}(b(h(b^{-1}(b' w))))$. Then $\sigma(b' w) = h_t(b' w) = b(h(b^{-1}(b' w))) = b' v$, so decomposing $\kappa' w = (\kappa' w - b' w) + b' w$ gives (`:466–478`)
$$\sigma(\kappa' w) - \kappa' v = (\kappa' w - b' w) - (\kappa' v - b' v) \in F'.X.$$
Applying $\delta^{-1}$, which maps $F'.X$ into $H_{\mathrm{hyp}}$ (`hδX'`, `:647–655`), and simplifying $\delta^{-1}(\kappa' v) = \delta^{-1}(\delta(\iota_0 v)) = \iota_0((\theta^{-1} h \theta) w)$ yields $(\delta^{-1} \sigma \delta)(\iota_0 w) - \iota_0((\theta^{-1} h \theta) w) \in H_{\mathrm{hyp}}$ (`:730–738`). $\square$

**Corollary B (how `AmpOK` splits into off-diagonal vanishing and diagonal scalarity, `KappaEndpoints.lean:513–531, 758–801, 870–885`).** Assume `AmpOK X`. [Lean, read]

1. *Off-diagonal (`tj_Jt_off`, `off_diagonal_amplitude_zero`, `:758–777, 870–875`).* For $u \ne u'$ and any relevant $t : D.s.\mathrm{Term}\,u\,u'$ with `D.s.Gterm t = 0`, unpacking `hfl`, `hδ`, and `hcov` with Theorem A(2) yields $\rho_u(h) \circ X.J_t(t) = X.J_t(t) \circ \rho_{u'}(\theta^{-1} h \theta)$ for all $h \in \mathrm{isom}(h_{X_0})$; feeding `hρ` and `hno` into `tj_schur_off` ([§9.4.36](#9436-unitary-representations-formal-degrees-and-discrete-series-behind-the-gram-off-diagonal-bounds)) gives $X.J_t(t) = 0$ without using `hirr` or `hnorm`.
2. *Diagonal (`tj_schur_diag`, `tj_Jt_diag`, `amplitude_scalar_on_diagonal`, `:513–531, 779–801, 877–885`).* Assume $T_u \notin \{g_0, g_1\}$. For any $t : D.s.\mathrm{Term}\,u\,u$ satisfying `IsInertiaCyclotomicGeneratorElement t`, Lemma 1 gives `NF X t`, so `hnorm` supplies the hypothesis of Theorem A(1) and forces $\theta = 1$. Then `hcov` gives $\rho_u(h) \circ X.J_t(t) = X.J_t(t) \circ \rho_u(h)$ on $\mathrm{isom}(h_{X_0})$. Since $H_{\pi_u}$ is finite-dimensional over $\mathbb C$, $X.J_t(t)$ has an eigenvalue $s \in \mathbb C$ (if $H_{\pi_u} \ne \{0\}$; if $H_{\pi_u} = \{0\}$, take $s = 0$), its $s$-eigenspace is $\rho_u(\mathrm{isom}(h_{X_0}))$-invariant and non-zero, and `hirr` forces the eigenspace to be all of $H_{\pi_u}$, so $X.J_t(t) = s\,\mathrm{id}_{H_{\pi_u}}$ (`tj_schur_diag`) without using `hρ` or `hno`.

**Single-hypothesis deletion counterexamples in the simplified geometric model [Expository] ($\mathbb Q(i)^5$).** Keep the same space $V = \mathbb Q(i)^5$ ($k = 2, r = 1, T_0 = 5$) and left flag $F = (e_0, z_m)$ ($u = u'$, $c_{\mathrm{Of}} = 1$) from the Worked Example, and let $\Lambda_{9,4} \in \mathrm{isom}(h_T)$ act as $\begin{pmatrix} 9 & 20 \\ 4 & 9 \end{pmatrix}$ on $\operatorname{span}\{w_1, z_m\}$ ($9^2 - 5 \cdot 4^2 = 1$) and as the identity on $\operatorname{span}\{w_2, e_0, f_0\}$. Each modification deletes one condition of the simplified geometric model and keeps the other geometric conditions displayed here. The source theorem also requires `X : TermTie D` with `D : D7`. Its ranks satisfy $k\ge m+3\ge5$, whereas $k=2$ here. Its `IsCMUnram` condition also requires an integer whose difference from its conjugate avoids each maximal ideal. Every $a+bi\in\mathbb Z[i]$ has difference $2bi\in(1+i)$. These examples therefore address independence only in the simplified model. [Source locators](../sources/SOURCES.md#chapter-9-the-degenerate-normal-form-branch)

1. *Dropping only `Gterm = 0`.* Set $\delta_{\mathrm{bad}} = S_{\mathrm{hyp}} \Lambda_{9,4} \in \mathrm{isom}(h_T)$ and $F'_{\mathrm{bad}} = (\delta_{\mathrm{bad}}(e_0), \delta_{\mathrm{bad}}(z_m)) = (f_0, 20 w_1 + 9 z_m)$. Then $F'_{\mathrm{bad}}$ satisfies `FlagG` and `PosX`, and $F.\mathrm{LieN} \cap F'_{\mathrm{bad}}.\mathrm{LieN} = \{0\}$ (any common $Y$ kills $e_0, f_0$ and sends $\operatorname{span}\{w_1, w_2, z_m\}$ into $E e_0 \cap E f_0 = \{0\}$), so `Relevant` holds. Only `Gterm = 0` fails: $\hat{Z}(F, F'_{\mathrm{bad}}) = \operatorname{diag}(1, -45)$ gives $G_{\mathrm{flag}} = (-45)^2 - 25 \cdot 1^2 = 2000 \ne 0$. Now $w_1 = \frac{1}{20}(F'_{\mathrm{bad}}.z - 9 F.z) \in F.X^+ + F'_{\mathrm{bad}}.X^+$, so any $\sigma$ fixing $F.X^+ + F'_{\mathrm{bad}}.X^+$ satisfies $\sigma(w_1) = w_1$. For $h = -I_2 \in U_2(\mathbb Q(i))$ at $w = (1, 0)$, left alignment would require $\sigma(w_1) - (-w_1) = 2 w_1 \in E e_0$, which is impossible.
2. *Dropping only `relevant`.* Set $\delta_{\mathrm{irrel}} = \Lambda_{9,4} \in \mathrm{isom}(h_T)$ and $F'_{\mathrm{irrel}} = (e_0, 20 w_1 + 9 z_m)$. Again `FlagG`, `PosX`, and $\delta_{\mathrm{irrel}} \in \mathrm{isom}(h_T)$ hold, and now $\hat{Z}(F, F'_{\mathrm{irrel}}) = \operatorname{diag}(0, -45)$ has $D_1 = D_2 = 0$, so $G_{\mathrm{flag}}(F, F'_{\mathrm{irrel}}) = 0$ holds as well! Only `Relevant` fails: the skew-Hermitian operator $Y(v) = h_T(w_1, v) e_0 - h_T(e_0, v) w_1$ (`xv`) lies in $F.\mathrm{LieN} \cap F'_{\mathrm{irrel}}.\mathrm{LieN}$ with $Y(z_m) = 0$ and $Y(20 w_1 + 9 z_m) = 20 e_0$, so $\operatorname{Tr}_{\mathbb Q(i)/\mathbb Q}(\ell_F(Y)) = 0 \ne 40 = \operatorname{Tr}_{\mathbb Q(i)/\mathbb Q}(\ell_{F'_{\mathrm{irrel}}}(Y))$. Once more $w_1 \in F.X^+ + F'_{\mathrm{irrel}}.X^+$, so no map fixing $F.X^+ + F'_{\mathrm{irrel}}.X^+$ can align $h = -I_2$.
3. *Dropping only $\delta \in \mathrm{isom}(h_T)$.* Keep $F' = F = (e_0, z_m)$—so `Relevant`, $G_{\mathrm{flag}}(F, F) = 0$, and `PosX` all hold—and take the bijective $E$-linear map $\delta_{\mathrm{scale}} = \operatorname{diag}(2, 1, 1, 1, 1)$, which still satisfies $\delta_{\mathrm{scale}}(e_0) = e_0$ and $\delta_{\mathrm{scale}}(z_m) = z_m$ (`hδe`, `hδz`) but stretches $w_1$. For the unitary swap $h_{\mathrm{swap}}(u_1, u_2) = (u_2, u_1)$, any $\sigma$ satisfying $\mathrm{IndW}\,D\,\sigma\,h_{\mathrm{swap}}$ sends $2 w_1 \mapsto 2 w_2 + \alpha e_0$, so $(\delta_{\mathrm{scale}}^{-1} \sigma \delta_{\mathrm{scale}})(w_1) = 2 w_2 + \alpha e_0 = \iota_0(0, 2) + \alpha e_0$. Any $h'$ with $\mathrm{IndW}\,D\,(\delta_{\mathrm{scale}}^{-1} \sigma \delta_{\mathrm{scale}})\,h'$ must therefore map $(1, 0) \mapsto (0, 2)$ of squared norm $4 \ne 1$, which cannot equal $\theta^{-1} h_{\mathrm{swap}} \theta$ for any $\theta \in U_2(\mathbb Q(i))$.

**Remarks.**

1. *Lean counterpart.* Theorem A is `Formalism.MainNotions.KappaEndpoints.tj_tie` (`src/Formalism/SharpRestriction/CuspSpanNormBounds/KappaEndpoints.lean:622–739`) built over `tj_cov` (`:423–479`), `tj_Q` (`:539–608`), `tj_zm` (`:611–616`), `tj_W_zm` (`:618–620`), `tj_mk` (`:350–369`), `tj_side` (`:371–402`), `tj_lift` (`:404–421`), and `nf_core` (`:269–284`). Note that `LiftFixesBaseVector.lean:6–8` is a thin forwarding wrapper: the actual proof bodies `lifting_anisotropic`, `lifting_unitary`, `lifting_fixes_base_vector`, and `lifting_isometry_weight` live in `src/Formalism/FlagUnipotentLattices/MinkowskiFactorialBounds/LiftingDecomposition.lean:87–173` (using `repr_aniso` in `ExistsHasLeadingCoeffOfMemSpanBelow.lean:1597–1624`). The interface `AmpOK` is at `LatticeIndexAndWeightTheory.lean:119–135`. Full declaration ranges are in the [source ledger](../sources/SOURCES.md#chapter-9-flag-normal-forms-quotient-alignment-and-ampok).
2. *Classical context.* Scharlau's publisher contents (roman p. IX) locates Hermitian Witt extension in *Quadratic and Hermitian Forms*, Chapter 7, §9, beginning on p. 265. Lemma 3(3) above uses the elementary orthogonal-summand argument, and the shear formulas are supplied by the worked example and A2's `eich`. Gan, Gross and Prasad's *Astérisque* **346** (2012), pp. 43–44 (§12), describe the odd-codimension Bessel decomposition with a non-isotropic last line, the semidirect stabilizer, and its character. The proof of Theorem 15.1 (§15, p. 59) uses Mackey theory on the open and closed orbits. The two-flag trace compatibility used here is specified by A2's `Relevant` in `BlockEnds.lean:86–87` and transmitted by `nf_rel`. [Paper] [Springer contents](https://link.springer.com/content/pdf/bfm:978-3-642-69971-9/1) · [Published Gan–Gross–Prasad text](https://www.numdam.org/item/AST_2012__346__1_0.pdf)
3. *Exact supply boundary of `AmpOK` and `ATie`.* A full search of `lean/src/` in the pinned archive shows that `LatticeIndexAndWeightTheory.AmpOK`, its family wrapper `AmpF`, and `KappaEndpoints.ATie` appear only in `LatticeIndexAndWeightTheory.lean` and `KappaEndpoints.lean`, always as hypotheses (`TieOK`, `IntegralityFromMetric`, `FamilyGlobalDerivation`, `off_diagonal_amplitude_zero`, `amplitude_scalar_on_diagonal`, `off_relation_of_tie`, `off_diagonal_vanishing_of_tie`, `third_statement_of_tie`, `first_statement_family_of_ties`) or inside implications in `Conclusion1`. No declaration in the pinned archive constructs a witness of `AmpOK X` or `KappaEndpoints.ATie X` (parallel modules such as `LoopTieOf.lean` and `RowsNDF.lean` define separate predicates `AmpFibreConst` and `rows_AmpF` on different structures). Accordingly, the upstream supply of `AmpOK`, `AmpF`, and `ATie` remains `[Open]`.
4. *Masullo's counterpart.* Because Masullo's trace-formula draft works over the abelian idele class group $\mathbb A_F^\times / F^\times$ ([§9.5.2](#952-masullos-counterpart)), parabolic unipotent radicals are trivial, there are no double-coset flag intersections or quotient errors modulo isotropic subspaces, and the Levi twisting automorphism $\theta$ collapses to the identity on one-dimensional characters. [Expository]

**Review.** Author-level local R3 `[Lean, read]` covers the definitions (`perpS`, `FlagG`, `nfH`, `nfF`, `NFFull`, `IsLift`, `IndW`, `AmpOK`, `TieOK`, `AmpF`), Lemma 1 (`nf_core`, `nf_j_pos`, `normal_form_of_identity_cell`, `tie_trace`), Lemma 2 (`tj_Q`, `tj_zm`, `tj_W_zm`, `p_rankV`), Lemma 3 (`tj_lift`, `tj_mk`, `tj_side`, `lifting_anisotropic`, `lifting_unitary`, `lifting_fixes_base_vector`, `lifting_isometry_weight`, `repr_aniso`, `aniso_decomp`, `aniso_isCompl`), Theorem A (`tj_cov`, `tj_tie`, `tie_aniso`), and Corollary B (`tj_schur_diag`, `tj_Jt_diag`, `amplitude_scalar_on_diagonal`, `tj_Jt_off`, `off_diagonal_amplitude_zero`). The degenerate branch of `Final.S6.normalForm` is read in [§9.4.38](#9438-why-the-degenerate-flag-branch-is-impossible); its remaining producers, `Final.S6.nFJZero`, the arithmetic inputs to the localized identity-cell proof, `p_posX`, `p_starConj`, and `tie_Tu_pos` retain named interfaces `[Lean]`, while the upstream supplies of `AmpOK`, `AmpF`, and `ATie` remain `[Open]`. The $\mathbb Q(i)^5$ worked example and the three single-hypothesis deletion counterexamples in the simplified geometric model are `[Expository]` (checked by exact Gaussian-rational arithmetic); the independent review of §9.4.37 was partially favorable and its corrections are incorporated above. Pinned Lean kernel replay remains `[Open]`. [Source and review record](../sources/SOURCES.md#chapter-9-flag-normal-forms-quotient-alignment-and-ampok)

### 9.4.38 Why the degenerate flag branch is impossible

**Motivation.** The quotient alignment of [§9.4.37](#9437-flag-normal-forms-isotropic-quotient-alignment-and-the-amplitude-covariance-interface) starts with a normal form for two flags. When their isotropic spaces meet trivially, the normal-form proof needs an invertible pairing between those spaces before it can adjust the last vectors. A zero Gram defect alone says that two determinant norms agree up to a scalar. If the smaller determinant vanishes, the larger one must vanish as well. The point of `NFCaseC` is that the two resulting kernel vectors cannot coexist for the flags in question.

**Examples over the Gaussian rationals [Expository].** Write $K=\mathbb Q(i)$ and put the conjugation in the second slot. A hyperbolic pair $e,f$ has $B(e,e)=B(f,f)=0$ and $B(e,f)=B(f,e)=1$. In all four examples $r=1$, $F=(e_0,z)$ and $F'=(e'_0,z')$. Write $X=Ke_0$, $X'=Ke'_0$, $I=X\cap X'$, $S=X+X'$ and $V_0=S+Kz+Kz'$. For a subspace $U$, its radical is $U\cap U^\perp$. The mixed matrix $M$ has rows from $F$ and columns from $F'$. Its leading principal minors are $D_0=1$, $D_1=M_{11}$ and $D_2=\det M$. We also give the Gram matrix $\Gamma$ of the concatenated list $(e_0,z,e'_0,z')$, which can be dependent. The defect is $G=|D_2|^2-TT'|D_1|^2$, where $-T$ and $-T'$ are the norms of the last vectors.

**1. Positive control with a nonzero smaller minor.** In the basis $(e,f,z,w)$ take the ambient Gram matrix
$$
J=\begin{pmatrix}0&1&0&0\\1&0&0&0\\0&0&-1&0\\0&0&0&1\end{pmatrix}.
$$
Use $F=(e,z)$ and $F'=(if,iz)$, so $T=T'=1$. The pairings $B(e,if)=-i$ and $B(z,iz)=i$ give
$$
M=\begin{pmatrix}-i&0\\0&i\end{pmatrix},
\qquad
\Gamma=\begin{pmatrix}0&0&-i&0\\0&-1&0&i\\i&0&0&0\\0&-i&0&-1\end{pmatrix}.
$$
Thus $(D_0,D_1,D_2)=(1,-i,1)$ and $G=1-1=0$. The frame complements are $Ke+Kw$ and $Kf+Kw$. In either, the norm of the $w$ component is $|b|^2$ and vanishes precisely when $b=0$. Hence both flags satisfy positivity on their frame complements modulo $X$ and $X'$, and both satisfy anisotropy in the sense defined below. Here $I=0$, $S=Ke+Kf$ has hyperbolic Gram matrix, and $V_0=S+Kz$ has Gram matrix $\operatorname{diag}(\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right),-1)$ on a basis. Both radicals are zero. The last vectors satisfy $z'=iz$, which accounts for the dependence of the four-vector list.

**2. Positive control with a common line.** Keep $J$ and use $F=(e,z)$ and $F'=(e,z+e)$. Again $T=T'=1$. Since $e\perp z$ and $e$ is isotropic,
$$
M=\begin{pmatrix}0&0\\0&-1\end{pmatrix},
\qquad
\Gamma=\begin{pmatrix}0&0&0&0\\0&-1&0&-1\\0&0&0&0\\0&-1&0&-1\end{pmatrix}.
$$
Now $(D_0,D_1,D_2)=(1,0,0)$ and $G=0$. Both frame complements equal $Ke+Kw$ and have the same positive quotient as above. Here $I=S=Ke$, $\operatorname{rad}S=Ke$, and $V_0=Ke+Kz$ has matrix $\operatorname{diag}(0,-1)$ and radical $Ke$. The common line accounts for the kernel in the mixed pairing.

**3. A zero smaller minor with two positive quotients.** In the ordered basis $(e_1,f_1,e_2,f_2)$ use the orthogonal sum of two hyperbolic pair matrices. Take $F=(e_1,z)$ with $z=f_2-e_2$ and $F'=(e_2,z')$ with $z'=f_1-e_1$. The two last norms are $-2$ and each last vector is orthogonal to its own isotropic line. The frame complements are $Ke_1+K(e_2+f_2)$ and $Ke_2+K(e_1+f_1)$, with quotient norms $2|b|^2$. Direct pairings give
$$
M=\begin{pmatrix}0&1\\1&0\end{pmatrix},
\qquad
\Gamma=\begin{pmatrix}0&0&0&1\\0&-2&1&0\\0&1&0&0\\1&0&0&-2\end{pmatrix}.
$$
Here $I=0$, $S=Ke_1+Ke_2$ has zero Gram matrix and radical $S$, and $V_0=V$ has radical zero. The minors are $(1,0,-1)$, so $G=|-1|^2-4|0|^2=1$. If $G=0$ were also imposed, the mixed pairing would need a nonzero kernel vector $y'=a e_2+\beta z'$ orthogonal to the left frame. The two equations are
$$
B(e_1,y')=\overline\beta=0,\qquad B(z,y')=\overline a=0.
$$
They force $\beta=a=0$. The smaller matrix is already singular, with $x=e_1$ as its left radical vector and $B(x,z')=1$. Testing the full kernel against this $x$ produces the first equation.

**4. Both minors zero with trivial intersection.** In $(e_1,f_1,e_2,f_2,z)$ take the two hyperbolic pair matrices and the extra block $(-1)$. Use $F=(e_1,z)$ and $F'=(e_2,z)$, with $T=T'=1$. The matrices are
$$
M=\begin{pmatrix}0&0\\0&-1\end{pmatrix},
\qquad
\Gamma=\begin{pmatrix}0&0&0&0\\0&-1&0&-1\\0&0&0&0\\0&-1&0&-1\end{pmatrix}.
$$
The minors are $(1,0,0)$ and $G=0$. Here $I=0$, $S=Ke_1+Ke_2$ has zero Gram matrix and radical $S$, and the basis $(e_1,e_2,z)$ of $V_0$ gives $\operatorname{diag}(0,0,-1)$ and radical $S$. The isotropic vector $e_2$ is in the left frame complement $Ke_1+Ke_2+Kf_2$ and lies outside $X$. Likewise $e_1$ is in the right frame complement $Ke_2+Ke_1+Kf_1$ and lies outside $X'$. Thus both anisotropy hypotheses fail. The same mixed and concatenated matrices as in Example 2 arise from a different configuration of subspaces.

**Definitions [Lean, read].** Let $K$ be a field with involution $a\mapsto\bar a$, and $V$ a $K$-vector space. An `S6.HermSpace` is a nondegenerate Hermitian pairing $B$ on $V$, linear in the first argument and conjugate-linear in the second. A `FlagD H r` is a list $(e_0,\ldots,e_{r-1},z)$ whose first $r$ vectors are independent and span a totally isotropic space $X=F.X$, with $B(X,z)=0$ and $B(z,z)=-T$ for $T\ne0$. Put $X^+=X+Kz$ and define $X',X'^+,T'$ from $F'$ in the same way. The norms of vectors of $X^+$ are $B(x+\beta z,x+\beta z)=-T\beta\overline\beta$. Thus its isotropic vectors are exactly $X$. This also makes $X^+=X\oplus Kz$.

Set $I=\mathrm{II}(F,F')=X\cap X'$. Let $D_\ell$ be the determinant of the leading $\ell$-by-$\ell$ submatrix of the mixed pairing matrix $\widehat Z(F,F')=(B(F.e_a,F'.e_b))_{a,b=0}^{r}$. The identity
$$
G_{\mathrm{val}}(F,F')=D_{r+1}\overline{D_{r+1}}-TT'D_r\overline{D_r}
$$
defines the Gram defect of §9.4.37. With $I=0$, the two isotropic prefixes together form a basis of $S=X+X'$. If $A$ is their $r$-by-$r$ mixed matrix, the Gram matrix on that basis is
$$
\begin{pmatrix}0&A\\ \overline A^{\,t}&0\end{pmatrix}.
$$
Thus $D_r=0$ detects degeneracy of $B$ on $S$ even when the intersection $I$ is zero. The full mixed determinant $D_{r+1}$ tests the pairing $X^+\times X'^+$. The radical of $V_0$ comes from the restriction of $B$ to the entire joint span. [§9.4.37](#9437-flag-normal-forms-isotropic-quotient-alignment-and-the-amplitude-covariance-interface)

The flag predicate `F.Aniso` means that $w\in(X^+)^\perp$ and $B(w,w)=0$ imply $w\in X$. Equivalently the induced form on $(X^+)^\perp/X$ is anisotropic, since $X\subseteq (X^+)^\perp$ pairs to zero with the whole complement. Given $\sigma:K\hookrightarrow\mathbb C$, `F.PosDefAt σ` says $\operatorname{Re}\sigma(B(w,w))>0$ for all $w\in(X^+)^\perp\setminus X$. A zero norm maps to zero, so `isAnisotropicOfPosDef` derives `F.Aniso` from this strict inequality. [Pinned definitions and proof](../sources/SOURCES.md#chapter-9-the-degenerate-normal-form-branch)

**Lemma (degenerate branch, `normalFormDegenerateImpossible`) [Lean, read].** For two flags as above, assume anisotropy of both frame quotients, $I=0$, $D_r=0$, and $G_{\mathrm{val}}=0$. These hypotheses imply a contradiction. The archive signature, with its original quantifiers and conclusion, is:

```lean
def NFCaseC : Prop :=
  ∀ (K V : Type) [Field K] [StarRing K] [AddCommGroup V] [Module K V] (H : HermSpace K V) (r : ℕ)
    (F F' : FlagD H r), F.Aniso → F'.Aniso → II F F' = ⊥ → Dl F F' r (Nat.le_succ r) = 0 →
      Gval F F' = 0 → False
```

*Proof.* From $D_r=0$ and $G_{\mathrm{val}}=0$ we get $D_{r+1}\overline{D_{r+1}}=0$ and hence $D_{r+1}=0$, since the field has no zero divisors and the involution preserves nonzero elements. Interchanging $F$ and $F'$ takes the conjugate transpose of the mixed matrix, so its determinant is still zero. A singular square matrix over a field has a nonzero row vector in its left kernel. For a mixed pairing matrix $M_{ab}=B(u_a,v_b)$, this means that the coefficients $c_a$ of that row satisfy $B(\sum_a c_a u_a,v_b)=\sum_a c_a M_{ab}=0$ for each $b$. This is `gram_zero`. Interchanging the flags as above gives a nonzero coefficient row on the primed frame. Let its vector be $y'=x'_0+\beta z'$ with $x'_0\in X'$. Hermitian symmetry gives $B(F.e_a,y')=0$ for every $a$, so $y'\in(X^+)^\perp$.

If $\beta=0$, then $y'\in X'$ and $B(y',y')=0$. The left anisotropy hypothesis gives $y'\in X$, so $I=0$ forces $y'=0$. Independence of the first $r$ primed vectors then makes every coefficient zero, contradicting the choice of row. Hence $\beta\ne0$.

Apply the same left-kernel argument to the first $r$ rows and columns of the original matrix. By independence of the first $r$ left vectors the kernel row represents a nonzero $x\in X$. Its pairings against the first $r$ primed vectors vanish, hence $B(x,X')=0$ by sesquilinearity. This is `Dl_zeroL` at $j=r$. The vector $x$ is isotropic and belongs to $\operatorname{rad}S$, because $X$ is totally isotropic and $x$ pairs to zero with $X'$. If $\gamma=B(x,z')$ vanished, we would have $x\in(X'^+)^\perp$. Right anisotropy would give $x\in X'$, contrary to $I=0$ and $x\ne0$. Thus $\gamma\ne0$.

Now $x\in X$ and $y'\in(X^+)^\perp$ give $B(x,y')=0$. The same pairing computed using the primed decomposition gives
$$
B(x,y')=B(x,x'_0)+\overline\beta B(x,z')=\overline\beta\gamma\ne0.
$$
The two values contradict one another. For $r=0$ the premise $D_r=0$ is itself impossible by the empty determinant convention. The argument uses neither relevance nor an ambient finite-dimensionality or signature assumption. $\square$

**From this branch back to alignment.** The statement type `NormalForm` quantifies over finite-dimensional $V$, an embedding $\sigma:K\hookrightarrow\mathbb C$ commuting with the involutions, and flags of the same length. It assumes positive real parts of $\sigma(T),\sigma(T')$, both `PosDefAt σ` predicates, `Relevant F F'` and $G_{\mathrm{val}}=0$. It returns $j\le r$ and $c\in K$ satisfying `NFFull`. The primary arm of `Final.S6.normalForm` forwards to `P.existsNormalForm`. That proof first derives both anisotropy predicates from the two positivity hypotheses and splits on $I=0$. In that branch `NFCaseC` discharges the hypothetical equality $D_r=0$, so the proof has $D_r\ne0$ for the ensuing signature and scalar arguments. Those give the branch with $j=r$ via `nf_full`. When $I\ne0$, the separate producer `normalFormMeetNeBot` supplies the shape with $j<r$. The slot-flipped `nf_core` consumes the assembled `NFFull`, which `tj_tie` takes as its first proof step for quotient alignment. The prime exclusions of the diagonal identity-cell argument enter separately in §9.4.37. [Pinned call sites](../sources/SOURCES.md#chapter-9-the-degenerate-normal-form-branch)

**Notes on proof coverage.** The local production reading covers `normalFormDegenerateImpossible`, its kernel and orthogonality steps, and `isAnisotropicOfPosDef`. The following producers remain at their stated interfaces for this argument [Lean].

- The $I\ne0$ branch `NFCaseA` uses `normalFormMeetNeBot`, with the flag-level recurrence `nFCaseA_of_lastVectorNotMemSup` and `normalFormStep`.
- For $I=0$ after the nonzero minor, `normalFormMinorNeZero` (`NFCaseB`) supplies the corrections of the last vectors. `signatureOneComplementOfMinorNeZero` (`NFCaseBSig`) and `existsScalarOfGramDefectZero` (`NFCaseBConcl`, using `reverseCS_gen`) supply the signature and scalar relation.
- The two branches share `nf_full` as assembly. Its substantive inputs are `leadingMinorNeZero` (`NFDj`), `normSqScalarMulEq` (`NFAbsC`), `jointSpanRadical` and `jointSpanComplement`. The last two supply the joint-span and projection statements used in §9.4.37.
- The separate diagonal producer `Final.S6.nFJZero` forwards to `normalFormZero`. The diagonal arithmetic producers beneath `cIdFlag_of_steps` and the `nf_core` inputs `p_posX`, `p_starConj` and `tie_Tu_pos` retain their named interfaces. Supplies for `AmpOK`, `AmpF` and `ATie` remain [Open].

Examples 1 and 2 are feasible neighbors of the branch. Example 1 has $D_r\ne0$, and Example 2 has $I\ne0$. Example 3 satisfies both positivity conditions, $I=0$ and $D_r=0$, and its explicit kernel equations contradict the additional demand $G_{\mathrm{val}}=0$. Example 4 shows the two vanishing determinants with both quotient anisotropy conditions absent. These are exact linear algebra checks [Expository]. The proof above records author-level local production reading, with fixed-version Lean replay and independent review of this subsection [Open]. [Source and review record](../sources/SOURCES.md#chapter-9-the-degenerate-normal-form-branch)

### 9.4.39 Normal forms when the isotropic flags meet

**Motivation.** After passing from the ordered lattice flags to vector spaces over the coefficient field, suppose their isotropic spans $X,X'$ meet in $I=X\cap X'\ne0$. If $\Lambda,\Lambda'$ are the two prefix lattices over a domain with fraction field $K$, then $I=K(\Lambda\cap\Lambda')$. Indeed, for $x\in I$ one can clear its denominators in both lattices at once, so some nonzero multiple of $x$ lies in their intersection. The proof below takes place over $K$. A common vector has one expansion in each frame. Relevance constrains the first subdiagonal of every infinitesimal transformation common to the two flags. The production proof uses this constraint to move a common vector one step up the flags, preserving its two leading coefficients. At the last step it compares the terminal vectors modulo $X+X'$. The Bessel character in Gan–Gross–Prasad gives context for such subdiagonal data. [§9.4.37](#9437-flag-normal-forms-isotropic-quotient-alignment-and-the-amplitude-covariance-interface) · [Gan–Gross–Prasad, §12, pp. 43–44](https://www.numdam.org/item/AST_2012__346__1_0.pdf)

**Two examples over the Gaussian rationals [Expository].** Use $K=\mathbb Q(i)$ and let $B$ be linear in the first slot. For each pair $(e,f)$ or $(x,u)$ or $(y,v)$ the Gram block is $\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$. Distinct pairs are orthogonal, and two additional mutually orthogonal vectors $z,w$ have norms $-1,1$.

1. **One common direction.** Use two pairs $(e,f),(x,u)$, set $d=1+i$, and take
   $$
   F=(e,x,z),\qquad F'=(f,dx+f,dz+x).
   $$
   Here $X=Ke+Kx$, $X'=Kf+Kx$, $I=Kx$, and $S=X+X'=Ke+Kf+Kx$. The mixed matrix is $M=\operatorname{diag}(1,0,-\bar d)+E_{01}$, where $E_{01}$ has a single $1$ in row $0$, column $1$ and the frame parameters are $T=1$, $T'=2$. The only nonzero leading minors are $D_0=D_1=1$, so the Gram defect is zero. The full-frame perpendiculars are $X+Kw$ and $X'+Kw$, with positive quotient norm $|b|^2$ for the class of $bw$. For every $\lambda\ne0$, $\lambda x$ has level $1$ in each frame with coefficients $\lambda$ and $\lambda/d$. Thus $j=1$ and $c=d$ give both direct-sum decompositions in the normal form, and $z'-cz=x\in S$. Modulo $L=Kx$, the space $L^\perp/L$ has basis $(\bar e,\bar f,\bar z,\bar w)$ with the displayed hyperbolic block and norms $-1,1$. Here bars on vectors denote quotient classes. The reduced flags are $(\bar e,\bar z)$ and $(\bar f,d\bar z)$, with zero isotropic intersection. Their terminal relation lifts with remainder $x$.

2. **Two common directions.** Use all three pairs, set $d=2-i$, and take
   $$
   F=(e,x,y,z),\qquad F'=(f,dx+f,dy+x,dz+y).
   $$
   Here $X=Ke+Kx+Ky$, $X'=Kf+Kx+Ky$, and $I=Kx+Ky$. The mixed matrix is $\operatorname{diag}(1,0,0,-\bar d)+E_{01}$, so again $D_0=D_1=1$ and the other leading minors vanish. Now $T'=5$, and the full-frame perpendiculars again give quotient norm $|b|^2$. The vector $x$ has level $1$ in both frames and leading coefficients $1,1/d$. The successor difference is $y-(dy+x)/d=-x/d$. Subtracting this left-prefix term yields $y+x/d=(dy+x)/d$ at level $2$ with the same two coefficients. A general $ax+by\ne0$ has level $2$ and coefficients $b,b/d$ when $b\ne0$, and level $1$ and coefficients $a,a/d$ when $b=0$. Thus $j=1$, $c=d$, both direct sums hold, and $z'-cz=y$. Quotient first by $Ky$. The projected flags are $(\bar e,\bar x,\bar z)$ and $(\bar f,d\bar x+\bar f,d\bar z)$, and their intersection is $K\bar x$. This projection lowers the ambient dimension from $8$ to $6$ and preserves the level-$1$ coefficients. Quotienting by the remaining common line gives the four-dimensional model of the preceding calculation with terminal coefficient $d$.

In both examples relevance can be checked for every common $Y$ in the definition below. It kills $e,f$ by the first prefix condition and then kills $x$ because $Yx\in Ke\cap Kf$. In the first example $Yz\in I$ because $z\in X^\perp\cap X'^\perp$. If $Yz=b x$, then $Y(dz+x)=d b x$, whose level-$1$ coefficient in the primed frame is $b$. Both character sums are $b$. In the second example $Yy=A x$ since $Yy$ belongs to both second prefixes, and $Yz=B_0 x+C y\in I$. On the primed side $Y(dy+x)=d A x$ and $Y(dz+y)=(d B_0+A)x+d C y$. The two surviving subdiagonal coefficients in each frame are $A,C$, so both sums are $A+C$. These rational Hermitian examples instantiate the abstract flag signature below. The arithmetic application carries additional lattices, tower and term data through $D:\mathrm{D7}$ and $\mathcal X:\mathrm{TermTie}(D)$ in §9.4.37. [Source record](../sources/SOURCES.md#chapter-9-the-common-direction-normal-form-branch)

**Definitions [Lean, read].** Write $F=(e_0,\ldots,e_{r-1},z)$, with $e_r=z$. As in §9.4.38, `FlagD` gives independent isotropic prefix vectors spanning a totally isotropic space $X$, with $z\perp X$ and $B(z,z)=-T\ne0$. Set $X_a=\langle e_b:b<a\rangle$ for $0\le a\le r$. Level $a$ with leading coefficient $\alpha$ means $\alpha\ne0$ and $x-\alpha e_a\in X_a$. Every nonzero vector of $X$ has a unique level and coefficient by its basis expansion. Use primes for the second flag.

The predicate `F.LieN Y` requires $Y$ to be $K$-linear and skew-adjoint for $B$, with $Ye_b\in X_b$ for $b<r$ and $Y(X^\perp)\subseteq X$. The relation `F.DPsi Y s` means there are $\lambda_b$ with $Ye_{b+1}-\lambda_b e_b\in X_b$ and $s=\sum_{b<r}\lambda_b$. `Relevant F F'` requires $s+\bar s=s'+\bar s'$ for each common $Y$ and each such pair of sums. Put $S=X+X'$. The nine fields of `NFShape F F' j c` have the following content.

- $c\ne0$ and $\dim_K I=r-j$.
- Each nonzero $x\in I$ has a common level $a\ge j$ and coefficients $\alpha=c\alpha'$.
- Every $j\le a<r$ occurs in $I$ at that level in both flags.
- $I\cap X_j=I\cap X'_j=0$.
- $X=X_j+I$ and $X'=X'_j+I$.
- $z'-cz\in S$. [Pinned definitions](../sources/SOURCES.md#chapter-9-the-common-direction-normal-form-branch)

**Lemma (successor relation, `normalFormStep`) [Lean, read].** Let the ambient Hermitian space be nondegenerate and finite-dimensional over a field with involution. Assume there is a $\mu\in K$ with $\mu+\bar\mu\ne0$ and the flags are relevant. If $x\in I$ has levels $a,a'$ and coefficients $\alpha,\alpha'$, then
$$
\alpha e_{a+1}-\alpha'e'_{a'+1}\in X_{a+1}+X'_{a'+1}.
$$

*Proof.* Put $U=X_{a+1}+X'_{a'+1}$ and fix $v\in U^\perp$. Define
$$
Y_{x,v}q=B(q,v)x-B(q,x)v.
$$
Hermitian symmetry makes this operator skew-adjoint by cancellation of the four terms. On the left prefix it sends $e_b$ to $B(e_b,v)x$ because $x$ is orthogonal to that whole frame. For $b\le a$ this is zero, and for $b>a$ it is in $X_b$ because $x\in X_{a+1}$. On $X^\perp$ its image lies in $Kx\subseteq X$. The same reasoning works on the right at $a'$. For the left subdiagonal, terms at $b<a$ vanish and terms at $b>a$ lie in $X_b$. The coefficient at $b=a$ is $\alpha B(e_{a+1},v)$ by the level decomposition. The right sum is $\alpha'B(e'_{a'+1},v)$. These are the `wedgeMapInLieAlgebra` calculations.

Write $d_v$ for the difference of the two sums. Replace $v$ by $\bar t v$ for arbitrary $t\in K$. The sums scale by $t$ since the second slot is conjugate-linear, and relevance gives $td_v+\overline{td_v}=0$. At $t=\mu\bar d_v$ this gives $(\mu+\bar\mu)\bar d_v d_v=0$. Hence $d_v=0$ by the field and involution axioms. The successor difference therefore pairs to zero with $U^\perp$.

For the last inference, `memOfOrthogonalOrthogonal` uses the linear quotient $V/U$. If the successor difference were outside $U$, a linear functional on $V/U$ would have nonzero value on its class. Pull it back to $V$. Every linear functional on $V$ has the form $B(-,v)$. In a basis the linear map $v\mapsto (B(v,b_i))_i$ is injective by nondegeneracy, hence onto by finite dimensionality, and conjugating the chosen values gives the assertion. The representing $v$ for the pullback lies in $U^\perp$ and detects the successor difference, a contradiction. $\square$ [Pinned production body](../sources/SOURCES.md#chapter-9-the-common-direction-normal-form-branch)

**Theorem (intersection branch, `normalFormMeetNeBot`) [Lean, read].** Under the same field, space and relevance assumptions, if $I\ne0$ then there exist $j<r$ and $c\in K$ such that `NFShape F F' j c`. The exact quantifiers are

~~~lean
def NFCaseA : Prop :=
  ∀ (K V : Type) [Field K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (H : HermSpace K V) (r : ℕ) (F F' : FlagD H r),
    (∃ μ : K, μ + star μ ≠ 0) → Relevant F F' → II F F' ≠ ⊥ →
      ∃ (j : ℕ) (c : K), j < r ∧ NFShape F F' j c
~~~

*Proof.* First, the terminal vector of either flag is outside $S$. Indeed, if $z=u+u'$ with $u\in X$ and $u'\in X'$, then
$$
B(z,z)=B(z,u')=B(u,u'),\qquad
B(z,z)=B(u,u')+B(u',u).
$$
The first equality uses $z\perp X$ and the isotropy of $u'$. It follows that $B(u',u)=0$, and by symmetry $B(u,u')=0$, contrary to $T\ne0$. This proves `lastVectorNotMemSup` and shows that at most one $c$ can satisfy $z'-cz\in S$, by subtraction and division by the difference of two putative scalars.

Start with a nonzero $x\in I$ and its two levels and leading coefficients. The successor relation supplies $s\in X_{a+1}$, $s'\in X'_{a'+1}$ with $\alpha e_{a+1}-\alpha'e'_{a'+1}=s+s'$. If both successors are isotropic prefix vectors, the vector
$$
y=\alpha e_{a+1}-s=\alpha'e'_{a'+1}+s'
$$
lies in $I$. Its levels are $a+1,a'+1$ and the coefficients are still $\alpha,\alpha'$. They are nonzero by `HasLevel` and remain unchanged because the corrections have lower level. In particular $y\ne0$. If just one successor is terminal, the relation places that terminal vector in $S$ after dividing by its nonzero coefficient, which is impossible. Thus by induction on $r-a-1$, the successors reach the two terminal vectors simultaneously. This forces $a=a'$, yields $z'-(\alpha/\alpha')z\in S$, and gives common vectors with the same coefficients at every intermediate level from $a$ through $r-1$. This is exactly the output of `hasLevel_index_eq_of_mem_II`.

Choose $x_0$ with least left level $j$ among nonzero common vectors and set $c=\alpha_0/\alpha'_0$ from its coefficients. The terminal relation and uniqueness identify every ratio $\alpha/\alpha'$ with $c$. The recurrence from $x_0$ realizes all levels from $j$ through $r-1$. Any nonzero vector in $I\cap X_j$ would have level below $j$, and the common-level statement gives the same contradiction on the right. For each $a\ge j$ choose its common vector and solve its level equation for $e_a$ modulo $X_a$ using the inverse of its coefficient. Induction starting at $X_j$ then gives $X=X_j+I$. The identical argument with the primed coefficients gives $X'=X'_j+I$. Since $\dim X=r$ and $\dim X_j=j$, directness gives $\dim I=r-j$. This proves every shape clause. In Lean, the minimum is `Nat.find`, the spanning step is `X_eq_of_levels`, and the dimension step is `finrank_compl`. $\square$ [Pinned production body](../sources/SOURCES.md#chapter-9-the-common-direction-normal-form-branch)

**Common-line reduction and lifting [Expository].** Choose a common vector at level $r-1$ in both flags, supplied by the theorem, and put $L=Kx$. Since $x$ is orthogonal to both frames, $X+Kz$ and $X'+Kz'$ lie in $L^\perp$. The form on $L^\perp/L$ is well-defined, with radical zero because $(L^\perp)^\perp=L$. The functional $B(-,x)$ has rank one by nondegeneracy, so the ambient dimension drops by two. Both isotropic spans lose one dimension, and their image intersection is $I/L$, by the subspace correspondence for a quotient whose kernel is contained in both spans. With $\pi:L^\perp\to L^\perp/L$, the images of $e_0,\ldots,e_{r-2}$ are a basis of $\pi X$ because $L\cap X_{r-1}=0$ and $X=X_{r-1}+L$. The primed basis works for the same reason.

The norm of $\pi z$ is $-T$ so it is nonzero and is outside $\pi X$, and similarly for $\pi z'$. A vector in the reduced full-frame perpendicular lifts to a vector perpendicular to the original full frame, because that frame is spanned by the displayed representatives and $L$. Also the original full-frame perpendicular lies in $L^\perp$. Norms are unchanged and a lift belongs to $X$ exactly when its class belongs to $\pi X$. Thus the anisotropy predicate is equivalent before and after reduction, on each side. The same argument applies to strict positivity at a chosen embedding.

For $a<r-1$, the map on each one-dimensional successive factor $X_{a+1}/X_a$ is an isomorphism to the corresponding reduced factor and sends the basis class of $e_a$ to the basis class of $\pi e_a$. Leading coefficients are therefore unchanged. A class in $I/L$ has a unique common lift in $I\cap X_{r-1}$, which equals $I\cap X'_{r-1}$ by equality of levels. This recovers the two lower leading coefficients using the same lift. The removed top level keeps the coefficients of the chosen generator of $L$ in the original flags. Changing that generator multiplies both coefficients by the same nonzero number. Finally,
$$
\pi z'-c\pi z\in \pi S\quad\Longleftrightarrow\quad z'-cz\in S,
$$
since $L\subset S$. Both terminal classes are outside $\pi S$ by `lastVectorNotMemSup`, so the proportionality coefficient is unique and nonzero. The removed top-level ratio supplies precisely that coefficient. The production proof uses the decreasing integer $r-a-1$ and constructs its successor vector in $V$. The Hermitian reduction here applies to the output of that recurrence. The quotient in the production proof of `normalFormStep` is $V/U$, used for linear separation.

**Deleting relevance at the exact flag signature [Expository].** Take $K=\mathbb Q(i,\zeta_3)$ with complex conjugation and use seven orthogonal hyperbolic pairs $(e_a,f_a)$, $0\le a<7$, plus the orthogonal block with norms $-1,1$ on $(z,w)$. Take the same ordered prefix $(e_a)$ for both flags and the two terminal vectors $z$ and $z'=(5z+4w)/3$. The ambient form is nonsingular, the prefix is totally isotropic and independent, and the two last norms are both $-1$. Thus $T=T'=1$, $\mu=1$ has nonzero trace, and $I=X=X'\ne0$. In addition, the indicated complex embedding respects conjugation. Each frame perpendicular modulo $X$ is positive, with respective generators $w$ and $(4z+5w)/3$, each of norm $1$. The leading $7$- and $8$-minors both vanish because the isotropic rows are zero, so the Gram defect vanishes. The $w$ coefficient of $z'-cz$ is $4/3$ for every $c$, whereas vectors of $S=X$ have zero $w$ coefficient. This violates `NFShape` and `NFFull`. The failed premise is visible directly. Take $Y=Y_{e_6,w}$. It kills the common prefix, sends $X^\perp$ into $Ke_6$, and is skew-adjoint. Its subdiagonal sums are $0$ and $4/3$, with unequal traces.

This retains all other premises of the displayed `NFCaseA` and of `NormalForm` restricted to $I\ne0$. The field also meets the `IsCMUnram` test. At residue characteristic other than $2$, take $\theta=i$, whose conjugate difference is $2i$. In residue characteristic $2$, take $\theta=\zeta_3$, whose conjugate difference has square $-3$. Both choices are integral, and the indicated differences are nonzero in the respective residue fields. Every complex embedding sends $i$ and $\zeta_3$ to roots commuting with conjugation, and there are no real embeddings. The full arithmetic `tj_tie` additionally quantifies over the `D7` and `TermTie` data and requires a comparison isometry. [Pinned signatures and arithmetic interface](../sources/SOURCES.md#chapter-9-the-common-direction-normal-form-branch)

**Conditional route back to Chapter 9.** At the `existsNormalForm` entrance, positivity yields both anisotropy predicates. The trace witness in the source is $\mu=T$, since $\operatorname{Re}\sigma(T+\bar T)=2\operatorname{Re}\sigma(T)>0$. The A branch takes relevance and $I\ne0$ alongside that witness to obtain $j<r$, $c$ and `NFShape`. The recurrence uses just these branch premises and the ambient flag axioms. The assembler `nf_full` takes this shape and the two anisotropy predicates to obtain `NFFull` through the named minor, norm, radical and complement inputs. Its output includes the original shape, $c\bar c T=T'$, $D_j\ne0$, the radical and dimension of $V_0=X+X'+Kz+Kz'$, and the two-sided orthogonality and projection clauses. [Pinned call sites](../sources/SOURCES.md#chapter-9-the-common-direction-normal-form-branch)

| Condition | Conditional route |
|---|---|
| $I\ne0$ | Relevance and the trace witness give `normalFormStep` and `normalFormMeetNeBot`, hence `NFShape` at $j<r$. With both anisotropy predicates, `nf_full` gives `NFFull`. |
| $I=0$ | The zero-minor exclusion in §9.4.38 and the named Case B inputs give the shape at $j=r$, then `nf_full` gives `NFFull`. |
| Arithmetic consumer | `Final.S6.normalForm` forwards to `existsNormalForm` in its first exact arm. The slot-flipped `nf_core` consumes `NFFull`, supplying `tj_tie` with the alignment input of §9.4.37. |

The new [Lean, read] coverage is the A-branch production and its direct supporting linear algebra. The conditional route inherits §9.4.38 for Case C and §9.4.37 for the outer alignment. The Case B and full-assembly producers, the separate `NFJZero` diagonal result and `IdScal`/`IdUnit`, and the upstream supply of `AmpOK` retain their existing status. Independent review of this subsection and fixed-version Lean replay for the newly covered bodies are [Open]. [Source and review record](../sources/SOURCES.md#chapter-9-the-common-direction-normal-form-branch)

### 9.4.40 Normal forms for disjoint flags with a nonzero leading minor

**Motivation.** Two isotropic spans may meet trivially while pairing degenerately with one another. The zero-intersection branch of `existsNormalForm` first obtains a nonzero leading mixed minor. This minor lets us subtract one vector from each isotropic span to move both terminal vectors into the same orthogonal space. The zero Gram defect then says that these two corrected vectors have a singular two-by-two Gram matrix. The positivity hypothesis tells us when that singularity makes them proportional. This is a form of the reverse Cauchy–Schwarz equality argument, with the scalar computed over the original field. The mixed matrix calculation is scalar Schur elimination. The Bessel flag setting is described by Gan, Gross and Prasad. [Gallier, §1, pp. 1–2](https://www.cis.upenn.edu/~jean/schur-comp.pdf) · [Gan–Gross–Prasad, §12, pp. 43–44](https://www.numdam.org/item/AST_2012__346__1_0.pdf)

**Two Gaussian-rational examples [Expository].** Work over $K=\mathbb Q(i)$ with its standard embedding in $\mathbb C$, and take $B$ linear in the first slot. In the ordered basis $(p_1,p_2,q_1,q_2,n,s_1,\ldots,s_m)$ use the ambient Hermitian matrix
$$
J=\begin{pmatrix}
0&A&0&0\\
\overline A^{\,t}&0&0&0\\
0&0&-t&0\\
0&0&0&P
\end{pmatrix}.
$$
With column coordinates, $B(v,w)=v^tJ\overline w$. In both examples set $F=(p_1,p_2,n+x)$ and $F'=(q_1,q_2,cn+x')$, where $x$ and $x'$ lie in the two prefix spans $X=\langle p_1,p_2\rangle$ and $X'=\langle q_1,q_2\rangle$. Thus $I=X\cap X'=0$. Write $z=n+x$, $z'=cn+x'$ and $S=X+X'$. The self-pairings on each prefix vanish and its terminal vector is orthogonal to it, so $T=t$ and $T'=t|c|^2$.

1. Take $A=\left(\begin{smallmatrix}1&1+i\\0&2\end{smallmatrix}\right)$, $t=1$, $P=(1)$, $x=p_1$, $x'=q_2$ and $c=1+i$. The mixed frame matrix is
   $$
   \widehat Z=\begin{pmatrix}1&1+i&1+i\\0&2&2\\1&1+i&2i\end{pmatrix}.
   $$
   Its leading minors are $1,1,2,-2+2i$. Subtract the first row from the last to get last entry $-1+i$. This is $B(n,cn)=-\overline c$. The corrected vectors are $n$ and $(1+i)n$, of norms $-1$ and $-2$. The Gram defect is $8-1\cdot2\cdot4=0$. The quotient coefficient is $B(cn,n)/B(n,n)=1+i$, and $z'-cz=q_2-(1+i)p_1$. The signature of $S^\perp$, written (positive, negative), is $(1,1)$. Its $n$-perpendicular has norm $|b|^2$ on $bs_1$.

2. Take $A=\left(\begin{smallmatrix}2-i&1\\0&1+i\end{smallmatrix}\right)$, $t=2$, $P=\operatorname{diag}(2,3)$, $x=(1+i)p_2$, $x'=(1-i)q_1+q_2$ and $c=(2-i)/2$. The mixed matrix is
   $$
   \widehat Z=\begin{pmatrix}2-i&1&4+i\\0&1+i&1+i\\0&2i&-2+i\end{pmatrix}.
   $$
   Its leading minors are $1,2-i,3+i,-5-5i$. Subtract $(1+i)$ times the second row from the last to get last entry $-2-i=B(n,cn)$. The corrected vectors are $n$ and $\frac{2-i}{2}n$, of norms $-2$ and $-5/2$. The defect is $50-2\cdot(5/2)\cdot10=0$. The quotient coefficient is $(-2+i)/(-2)=(2-i)/2$, and $z'-cz=(1-i)q_1+q_2-\frac{3+i}{2}p_2$. Here $S^\perp$ has signature $(2,1)$ and the $n$-perpendicular has norm $2|b_1|^2+3|b_2|^2$.

For both examples, $J$ is nondegenerate. Invertibility of $A$ gives a dual basis in $X'$. Sums and differences of paired vectors then give two positive and two negative directions in $S$. Thus $V$ has signature $(2+m,3)$ and $V_0=S+Kz+Kz'=S\oplus Kn$ has signature $(2,3)$, dimension $5$ and zero radical. Both flags' quotients perpendicular to their full frames have the positive matrix $P$. Indeed, orthogonality to the left prefix forces the $X'$-component to vanish, and the terminal condition then forces the $n$-component to vanish. This gives $X\oplus\langle s_1,\ldots,s_m\rangle$. The right frame gives $X'\oplus\langle s_1,\ldots,s_m\rangle$ by the reverse calculation. Hence both flags satisfy positivity and anisotropy. In each perpendicular space, subtracting the indicated $X$- or $X'$-component gives precisely the required lift into $V_0^\perp$. The kernels of the two prefix pairings against $V_0$ are zero by invertibility of $A$.

Both examples also satisfy the outer relevance premise. For a common infinitesimal operator $Y$ of the two flags, its restrictions in the two prefix bases have strictly upper triangular matrices $L,L'$ in column coordinates. The skew condition on $X\times X'$ gives $L^t A+A\overline{L'}=0$. Since $A$ is upper triangular and invertible, $L^t=-A\overline{L'}A^{-1}$ is strictly upper triangular as well as strictly lower triangular. Thus $L=L'=0$. The two image conditions on the isotropic perpendiculars give $Y(n)\in X\cap X'=0$, so $Y$ also kills both terminal vectors. Independence of each prefix now makes every coefficient entering `DPsi` zero. The two coefficient traces agree.

In each case $j=2$ and the computed $c$ is nonzero, $\dim I=0=2-j$, there are no nonzero common vectors or levels at least $j$, and both intersections with the length-$j$ prefixes vanish. Both decompositions are the whole prefix plus $I=0$. Together with the displayed terminal difference these are all fields of `NFShape`. The norm identities are $1\cdot|1+i|^2=2$ and $2\cdot|(2-i)/2|^2=5/2$. The computed nonzero minors, joint radical, dimension and two prefix tests and lifts supply the remaining fields of `NFFull`.

**Definitions and signatures [Lean, read].** Let $B$ be a nondegenerate Hermitian form over an involutive field $K$. A flag `FlagD` is a frame $(e_0,\ldots,e_{r-1},z)$ with independent isotropic prefix spanning a totally isotropic subspace $X$, orthogonal to its terminal vector $z$ of norm $-T$ with $T\ne0$. The primed flag defines $X',z',T'$. Put
$$
I=X\cap X',\qquad S=X+X',\qquad U=S^\perp,\qquad V_0=S+Kz+Kz'.
$$
We use $W^\perp=\{v:B(w,v)=0\ \text{for all }w\in W\}$. Let $X_j$ be the span of the first $j$ left prefix vectors, and $X'_j$ the analogous span. A vector has level $a<r$ and leading coefficient $\lambda\ne0$ if its difference from $\lambda e_a$ lies in $X_a$. Write $D_\ell$ for the leading principal minor of size $\ell$ of the mixed matrix $\widehat Z=(B(F.e_a,F'.e_b))$, with $D_0=1$. Set $G=D_{r+1}\overline{D_{r+1}}-TT'D_r\overline{D_r}$. The term *leading principal minor* refers to index sets in this mixed matrix.

For a field embedding $\sigma:K\to\mathbb C$ write $q_\sigma(v)=\operatorname{Re}\sigma(B(v,v))$. The predicate `F.PosDefAt σ` requires $q_\sigma(w)>0$ on $(X+Kz)^\perp\setminus X$. The predicate `F.Aniso` requires that a zero-norm vector in $(X+Kz)^\perp$ belong to $X$. Positivity implies this directly. The predicate `SigPerp F F' σ` asks for $z_0\in U$ with $q_\sigma(z_0)<0$ and strict positivity for every nonzero $w\in U$ perpendicular to $z_0$. This is a statement over $K$ using the chosen embedding to measure signs. [Pinned signatures and proof bodies](../sources/SOURCES.md#chapter-9-the-nonzero-minor-normal-form-branch)

**Lemma 1 (the two terminal corrections) [Lean, read].** The hypothesis of `NFCaseB` is $D_r\ne0$. It yields $x\in X$, $x'\in X'$ with $u=z-x$ and $u'=z'-x'$ in $U$, of norms $-T,-T'$, and with
$$
D_{r+1}=D_r B(u,u'),\qquad
G=D_r\overline{D_r}\big(B(u,u')\overline{B(u,u')}-TT'\big).
$$

*Proof.* Let $A=(B(e_a,e'_b))_{a,b<r}$. To match a row of prescribed pairings against the primed prefix, multiply it on the right by $A^{-1}$. The resulting coefficients yield $x$ with $B(x,e'_b)=B(z,e'_b)$. For $x'$ use $\overline A^{\,t}$ and the row with entries $B(z',e_a)$. The pairings of $u$ against $X'$ thus vanish, while those against $X$ vanish by the flag axioms. Apply the same argument to $u'$. The corrections are unique in their respective prefixes since their pairings with the opposite prefix are injective. Each correction preserves the terminal norm because the subtracted vector is isotropic and perpendicular to its original terminal vector.

In `normalFormMinorNeZero`, change the last row of $\widehat Z$ from $(B(z,F'.e_b))_b$ to $(B(u,F'.e_b))_b$. Its determinant is unchanged. The row attached to $x$ is a linear combination of the prefix rows, so the determinant with just that replacement row vanishes by multilinearity and repeated rows. The new row vanishes in the first $r$ slots and the last entry is $B(u,z')=B(u,u')$, since $u\perp X'$. Expansion along the last row gives the asserted determinant identity, including the empty-prefix case. Substitute it into $G$. $\square$

The same invertible pairing shows $I=0$: an element of $I$ lies in $X$ and pairs to zero with $X'$ by isotropy in $X'$. It also shows $S\cap S^\perp=0$, by pairing the two components of an element of $S$ with the two prefixes. In `existsNormalForm` the split goes in the other direction. The branch starts with $I=0$ and obtains $D_r\ne0$ by applying the named `NFCaseC` if $D_r=0$. [§9.4.38](#9438-why-the-degenerate-flag-branch-is-impossible)

**Lemma 2 (signature of the common perpendicular) [Lean, read].** The hypotheses of `NFCaseBSig` are $\operatorname{Re}\sigma(T)>0$, `F.PosDefAt σ` and $D_r\ne0$. Its conclusion is `SigPerp F F' σ`.

*Proof.* In `signatureOneComplementOfMinorNeZero` take $z_0=u$ from Lemma 1. Its sign is negative by the first premise. Let $0\ne w\in U$ satisfy $B(w,u)=0$. Then $w$ is perpendicular to $X$ and to $z=u+x$. If $w\in X$, the pairings with $X'$ would give a zero row and hence $w=0$ by invertibility. Thus $w\in(X+Kz)^\perp\setminus X$, where the left flag's positivity applies. $\square$

**Lemma 3 (the equality case and the terminal scalar) [Lean, read].** The `ReverseCSK` signature takes a Hermitian form on a $K$-module, an embedding commuting with involution, a negative witness whose perpendicular is strictly positive away from zero, and two negative vectors. It gives
$$
q_\sigma(u)q_\sigma(u')\le |\sigma(B(u,u'))|^2
$$
and, if $B(u,u)B(u',u')=B(u,u')\overline{B(u,u')}$ in $K$, it gives $u'=cu$ with $c\in K$. The production proof uses `reverseCS_gen` directly. It allows an ambient submodule and an error submodule pairing to zero against it. It needs negativity only for the first of the two tested vectors. Here the ambient submodule is $U$ and the error submodule is zero.

*Proof of the specialization.* The positive-perpendicular property passes from the signature witness $z_0$ to any negative $u\in U$. Suppose $w\in U\setminus\{0\}$ is perpendicular to $u$ and has $q_\sigma(w)\le0$. The vector $u$ cannot be perpendicular to $z_0$ by the signature condition. Set
$$
v=B(w,z_0)u-B(u,z_0)w.
$$
This vector is perpendicular to $z_0$. If it vanished, pairing it with $u$ would first give $B(w,z_0)=0$ and then $w=0$, since $B(u,z_0)\ne0$. By orthogonality, $q_\sigma(v)$ is a sum of $q_\sigma(u)$ and $q_\sigma(w)$ weighted by squared absolute values of the embedded coefficients. The sum is nonpositive, in contradiction with strict positivity on the perpendicular of $z_0$. This is the argument of `negperp_gen` with zero error submodule.

Now put $\alpha=B(u,u)$, $\beta=B(u',u)$, $c=\beta/\alpha$, and $w=u'-cu$. Then $B(w,u)=0$ and
$$
\alpha B(w,w)=\alpha B(u',u')-\beta\overline\beta.
$$
Self-pairings embed as real numbers, and $q_\sigma(w)\ge0$ by the preceding argument. Taking real parts proves the inequality since $q_\sigma(u)<0$. Under the equality in $K$, $B(w,w)=0$ because $\alpha\ne0$. Strict positivity on $u^\perp\cap U$ away from zero then gives $w=0$. The formula for $c$ already lies in $K$. $\square$

For `NFCaseBConcl` the exact premises are compatibility of $\sigma$ with conjugation, positivity of the real parts of both $\sigma(T)$ and $\sigma(T')$, `SigPerp`, $D_r\ne0$ and $G=0$. In `existsScalarOfGramDefectZero`, Lemma 1 factors $G$, and cancellation of the nonzero $D_r\overline{D_r}$ gives $B(u,u')\overline{B(u,u')}=TT'=B(u,u)B(u',u')$. The proof uses the equality implication of `reverseCS_gen` and discards its inequality. The first sign premise makes $u$ negative. The second sign premise is retained in the signature and the outer call, although this generalized helper places $u'$ in $U$ without a sign test. The result is
$$
z'-cz=x'-cx\in S.
$$
This is the exact conclusion of `NFCaseBConcl`. The outer branch proves $c\ne0$ using `lastVectorNotMemSup` with the flags swapped. Indeed, if a terminal $z$ were $y+y'$ in $S$, orthogonality to $y\in X$ and isotropy of $y'\in X'$ would give $B(z,z)=B(y,y')$. Isotropy of both summands also gives $B(z,z)=B(y,y')+B(y',y)$, so Hermitian symmetry would force $B(z,z)=0$.

**From the shape to the full result [Lean, read].** The branch sets $j=r$. The following entries give all nine fields of `NFShape` in the order of the source.

| Field | Supply at $j=r$ |
|---|---|
| $c\ne0$ | Terminal exclusion just proved. |
| $\dim I=r-j$ | Both sides vanish by $I=0$ and $j=r$. |
| Every nonzero common vector has a common level at least $j$ with left coefficient equal to $c$ times the right | There is no nonzero vector of $I$. |
| Every level at least $j$ occurs in $I$ on both sides | All level indices satisfy $a<r$. |
| $I\cap X_j=0$ | $I=0$. |
| $I\cap X'_j=0$ | $I=0$. |
| $X=X_j+I$ | $X_r=X$ and $I=0$. |
| $X'=X'_j+I$ | $X'_r=X'$ and $I=0$. |
| $z'-cz\in S$ | Lemma 3 and the corrections. |

The shared `nf_full` then calls its own `leadingMinorNeZero` at index $j$, even though $D_r\ne0$ was already available in the caller. Here is the argument of that supplier. A singular $j$-minor would give a nonzero $y\in X_j$ perpendicular to $X'_j$ by a left kernel row and independence. It also pairs to zero with $I\subset X$ and hence with $X'=X'_j+I$. The terminal relation and $y\perp X+X'$ give $B(y,z')=0$. Right anisotropy then puts $y$ in $X'$, contrary to $I\cap X_j=0$. The next supplier, `normSqScalarMulEq`, writes $z'-cz=y+y'$ in the two spans. The vector $cz+y=z'-y'$ has norm both $-|c|^2T$ and $-T'$, where $|c|^2$ denotes $c\overline c$ over $K$. This supplies the norm field of `NFFull`.

The joint-span suppliers occur after these steps. Their roles in the present branch are as follows.

- **`jointSpanRadical`.** The terminal relation gives $V_0=S+Kz$. If $v=y+y'+b z$ is in its radical, pairing with $X$ kills $y'$ by the swapped minor, and pairing with $z$ kills $b$ by the nonzero terminal norm. The proof's prefix test says that $y\in X$ perpendicular to $V_0$ is in $I$, by applying right anisotropy to $y$ and using $B(y,y)=0$. Conversely, elements of $I$ are perpendicular to all joint generators. At general $j$, the proof splits $y'$ into an $X'_j$ part and an $I$ part and kills only the former before using the prefix test. Dimension follows from $\dim S=r+j$ by the two prefix ranks and $X\cap X'_j=0$, and one more direction because $z\notin S$. In this branch the radical is zero and $\dim V_0=2r+1$.
- **`jointSpanComplement`.** Given $w\in(X+Kz)^\perp$, solve for $a\in X_j$ matching $B(w,e'_b)$ for the first $j$ primed vectors using $D_j\ne0$. The difference $w-a$ is still perpendicular to $X+Kz$ by the flag axioms. It is perpendicular to $X'_j$ by the solve, and to $I$ because $I\subset X$. The terminal relation then makes it perpendicular to $z'$. Thus $w-a\in V_0^\perp$. At $j=r$ the available corrections range over the full prefix $X$.

The assembly swaps the flags, conjugates the nonzero minor and uses $c^{-1}$ for the reversed relation to get the other prefix test and lift. In particular, the flag anisotropy used in the minor and radical suppliers comes from the positivity-to-anisotropy bridge at the entrance of `existsNormalForm`. Strict positivity for the reverse Cauchy–Schwarz residual is the separate signature argument on $U$. The common perpendicular $U$ and the lift target $V_0^\perp$ occur at different stages.

**Deleting a premise [Expository].**

- **Delete $D_r\ne0$ in `NFCaseB`.** Take two orthogonal hyperbolic pairs $(p,f),(q,g)$ with cross-pairings $1$, and an orthogonal $n$ of norm $-1$. Set $F=(p,n+g)$ and $F'=(q,n)$. Both are flags of rank one and the ambient form is nondegenerate. $D_1=B(p,q)=0$ and $B(q,n+g-ap)=1$ for every $a\in K$. The required left correction does not exist.
- **Delete $G=0$ in `NFCaseBConcl`.** Keep Example 1 except take $z'=(1+i)n+s_1+q_2$. Its norm is $-1$, so $T'=1>0$. Conjugation compatibility, the signature on $U$ and $D_2=2$ persist. The corrected $u'=(1+i)n+s_1$ has pairing $B(n,u')=-1+i$, so $D_3=-2+2i$ and $G=8-4=4$. The $s_1$-component of $z'-cz$ is $1$ for every $c$, which rules out the conclusion.
- **Delete `SigPerp` in `NFCaseBConcl`.** In Example 1 adjoin an orthogonal $m_-$ of norm $-1$ and take $z'=(1+i)n+s_1+m_-+q_2$. The terminal norms, mixed matrix and zero defect of Example 1 persist. Conjugation compatibility and the positive parameters persist. The corrected second vector differs from $(1+i)n$ by the nonzero null vector $s_1+m_-$. The negative plane $\langle n,m_-\rangle$ meets the perpendicular of every proposed witness in a nonzero vector, so the signature premise fails. The difference $z'-cz$ always has nonzero component $s_1+m_-$ outside $S$. This also supplies a deletion of left `PosDefAt` from `NFCaseBSig`, since $m_-$ is a negative vector in the left full-frame perpendicular outside $X$, and that lemma's remaining premises $T>0$ and $D_2\ne0$ hold.

**Consumer and scope.** `existsNormalForm` has both flag positivities, conjugation compatibility, both positive terminal parameters, relevance and zero defect as inputs. Relevance is used in the nonzero-intersection branch, covered in §9.4.39. The zero-intersection branch uses the §9.4.38 input to dispatch the hypothetical zero minor and then runs the production proofs above. `Final.S6.normalForm` forwards the result to the slot-flipped `nf_core`, whose `NFFull` is the initial input to `tj_tie`. The examples and deletions instantiate the corresponding local linear-algebra signatures. The arithmetic data for the full `D7` and `TermTie` applications have their own hypotheses. The diagonal `nFJZero`, the identity-cell arithmetic and the upstream amplitude supplies retain their named boundaries. This section is a local reading of A2, with model calculations [Expository]. The preceding alignment review applies within its own scope. Independent review and fixed-version Lean replay of this section are [Open]. [§9.4.37](#9437-flag-normal-forms-isotropic-quotient-alignment-and-the-amplitude-covariance-interface) · [§9.4.39](#9439-normal-forms-when-the-isotropic-flags-meet) · [Source ledger](../sources/SOURCES.md#chapter-9-the-nonzero-minor-normal-form-branch)

### 9.4.41 The identity parameters of a repeated flag

**Motivation.** A zero normal-form index says that the isotropic prefixes coincide as a filtration. The ordered vectors can still differ by a common scalar and by additions from earlier levels. If the two inputs are literally the same flag record, the index is zero, the common scalar is one, and the terminal vector is unchanged. In the arithmetic application a term indexed by the same word on both sides can carry two different frames. There the zero-index lemma supplies the subspace equalities used to test whether the term belongs to the identity cell. For the classical setting of isotropic flags and adjacent Bessel character coordinates, see Gan–Gross–Prasad, §12, printed pp. 43–45. [Original 2012 publication](https://www.numdam.org/item/AST_2012__346__1_0.pdf)

**Examples [Expository].** Work over $K=\mathbb Q(i)$ with ordinary conjugation and its standard embedding. Use $B(v,w)=v^tJ\overline w$ on column vectors.

1. In the basis $(p,f,n,s)$ take $J=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\oplus(-1)\oplus(3)$. Repeat the frame $F=(p,z)$ with $z=(1+i)n+p$. Then $T=2$, $X=Kp$ and $X_0=0$. The mixed matrix is $\operatorname{diag}(0,-2)$, so $(D_0,D_1,D_2)=(1,0,0)$ and $G=0$. For $w=ap+bf+dn+hs$, the prefix and terminal equations are $\overline b=0$ and $\overline b-(1+i)\overline d=0$. Thus $V_0^\perp=Kp+Ks$ and its norm function is $3|h|^2$. In $V_0=Kp+Kn$, the radical is $Kp$ and the dimension is $2$.
2. In the basis $(p,f,q,g,n,s)$ take two orthogonal hyperbolic blocks $\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$ followed by $(-1)$ and $(2)$. Repeat $F=(p,q,z)$ with $z=(2+i)n+p+iq$. Then $T=5$, $X=Kp+Kq$, $X_1=Kp$ and $X_0=0$. The mixed matrix is $\operatorname{diag}(0,0,-5)$, so $(D_0,D_1,D_2,D_3)=(1,0,0,0)$ and $G=0$. For $w=ap+bf+dq+eg+kn+hs$, orthogonality to the frame reads $\overline b=\overline e=0$ and $\overline b+i\overline e-(2+i)\overline k=0$. Thus $V_0^\perp=Kp+Kq+Ks$, with norm $2|h|^2$. In $V_0=Kp+Kq+Kn$, the radical is $Kp+Kq$ and the dimension is $3$.

The ambient determinants are $3$ and $-2$, respectively, and both prefixes are independent and totally isotropic. The equations also prove both $z\perp X$ and the positive-quotient premise, since $h\ne0$ in the perpendicular outside $X$. Conjugation commutes with the embedding. For any common $Y$ as in relevance, the two expansions of each $Y(e_{a+1})$ modulo $X_a$ have the same coefficient by independence. This gives identical sums, and hence identical traces, for the two equal records.

Here is the field check for the two candidate witnesses $(j,c)=(0,1)$.

| Field | Rank one | Rank two |
|---|---|---|
| Shape 1–2 — nonzero scalar and intersection dimension | $1\ne0$ and $\dim I=1=1-0$. | $1\ne0$ and $\dim I=2=2-0$. |
| Shape 3 — common levels with the prescribed coefficient ratio | $ap$ with $a\ne0$ has level $0$ and coefficient $a$ twice. | $ap+dq$ has level $1$ and coefficient $d$ twice if $d\ne0$. Otherwise it has level $0$ and coefficient $a\ne0$ twice. |
| Shape 4 — every level at least $j$ occurs | Use $p$ with coefficients $(1,1)$. | Use $p,q$ with coefficients $(1,1)$ at levels $0,1$. |
| Shape 5–8 — disjointness from the two length-$j$ prefixes and both decompositions | Both prefixes at $j=0$ are zero, and $X=X'=I=Kp$. | Both prefixes at $j=0$ are zero, and $X=X'=I=Kp+Kq$. |
| Shape 9 — terminal difference | $z'-z=0$. | $z'-z=0$. |
| Full 1–3 — shape, norm identity, leading minor | The above shape, $1\cdot2=2$, $D_0=1$. | The above shape, $1\cdot5=5$, $D_0=1$. |
| Full 4–5 — joint radical and dimension | $Kp=I$ and $2=1+0+1$. | $Kp+Kq=I$ and $3=2+0+1$. |
| Full 6–7 — the two prefix pairing tests | Every vector of either prefix belongs to $I$ and pairs to zero with $V_0$. | Every vector of either prefix belongs to $I$ and pairs to zero with $V_0$. |
| Full 8–9 — the two lifts | The displayed perpendicular already equals $V_0^\perp$. Take correction $0$ on both sides. | The displayed perpendicular already equals $V_0^\perp$. Take correction $0$ on both sides. |

**Definitions [Lean, read].** A record $F$ of type `S6.FlagD H r` consists of $(e_0,\ldots,e_{r-1},z)$, a nonzero $T$ with $B(z,z)=-T$, and the prefix independence, isotropy and terminal orthogonality data. The form is linear in its first slot. Write $X_a$ for the span of the first $\min(a,r)$ prefix vectors, $X=X_r$, $I=X\cap X'$ and $V_0=X+X'+Kz+Kz'$. A level $a<r$ of $x$ has a coefficient $\lambda\ne0$ with $x-\lambda e_a\in X_a$. The mixed minor $D_\ell$ is the determinant on the first $\ell$ rows and columns of $(B(F.e_a,F'.e_b))$, with $D_0=1$. The defect is $G=D_{r+1}\overline{D_{r+1}}-TT'D_r\overline{D_r}$.

The statement type `NormalForm` assumes a finite-dimensional space, a complex embedding commuting with conjugation, positivity of the real parts of both terminal parameters, strict positivity for each full-frame perpendicular outside its isotropic prefix, relevance, and $G=0$. Relevance compares $s+\bar s$ and $s'+\bar s'$ for every common skew-adjoint $Y$ with $Y(e_a)\in X_a$ for $a<r$ and $Y(X^\perp)\subseteq X$, and with the analogous two conditions in the primed flag. Each $s$ is the sum of the coefficients of $e_a$ in $Y(e_{a+1})$ modulo $X_a$, including the step out of the terminal vector. The output is a witness $j\le r,c\in K$ of `NFFull`. Fields 1–9 of its `NFShape` component are the nine shape conditions in the example table. The full package adds the norm and minor, the joint radical and dimension, the two prefix pairing tests, and the two lifts from the full-frame perpendiculars. Each lift subtracts a vector of the corresponding isotropic prefix so that the remainder lies in $V_0^\perp$. Equality $F'=F$ below is equality in the original type `FlagD H r`, with $H$ and $r$ fixed. [Pinned definitions](../sources/SOURCES.md#chapter-9-the-zero-index-normal-form)

**Lemma (zero index, `NFJZero`) [Lean, read].** For two `FlagD H r` records over an involutive field, suppose `NFShape F F' 0 c`. Then
$$
X'_a=X_a\quad(a\in\mathbb N),\qquad
e'_a-ce_a\in X_a\quad(0\le a<r),\qquad
z'-cz\in X.
$$
The exact source signature is below. The shape is its only extra hypothesis beyond the field, space and flag data. [A2 statement and production body](../sources/SOURCES.md#chapter-9-the-zero-index-normal-form)

~~~lean
def NFJZero : Prop :=
  ∀ (K V : Type) [Field K] [StarRing K] [AddCommGroup V] [Module K V] (H : HermSpace K V) (r : ℕ)
    (F F' : FlagD H r) (c : K), NFShape F F' 0 c →
      (∀ a : ℕ, F'.Xa a = F.Xa a) ∧
      (∀ a : Fin r, F'.e a.castSucc - c • F.e a.castSucc ∈ F.Xa a.val) ∧
      F'.z - c • F.z ∈ F.X
~~~

*Proof.* The two decompositions in the shape and $X_0=X'_0=0$ give $X=X'=I$. To compare all truncations, induct on their lengths. At $0$ both are zero. Suppose $X'_a=X_a$ and $a<r$. The level-existence field gives $x\in I$ of level $a$ on both sides, with coefficients $\lambda,\lambda'\ne0$. The two expressions for $x$ put it in $X_{a+1}$ and $X'_{a+1}$. Subtract the right lower term $x-\lambda'e'_a\in X'_a=X_a$ from $x$. This puts $\lambda'e'_a$ and hence $e'_a$ in $X_{a+1}$. Since $X'_{a+1}=X'_a+Ke'_a$, the right truncation is contained in the left one. Subtracting the left lower term proves the reverse inclusion. When $a\ge r$, both successor truncations have already reached $X=X'$. This proves the first projection for every natural number.

For the second projection, take a level-$a$ witness again. No level witness can be zero. Indeed, if it belonged to $X_a$, then $\lambda e_a$ would belong to $X_a$, contrary to independence. Levels are unique because the lower of two distinct levels puts the vector in the earlier span of the higher one. At a fixed level the coefficient is unique because the difference of two candidate coefficients times $e_a$ lies in $X_a$. The all-common-vectors field applied to this witness supplies coefficients related by $\lambda=c\lambda'$, after using uniqueness on both sides to identify them with the original coefficients. Subtract the two lower terms in $X_a=X'_a$ to get $\lambda'(e'_a-ce_a)\in X_a$, then divide by $\lambda'$. The terminal relation in the shape lies in $X+X'=X$. This gives the third projection. $\square$

The wrapper `Final.S6.nFJZero` has a first arm `P.normalFormZero` and a second arm `P.S6e.normalFormZero`. In A2 the first is the matching production declaration. The proof extracts the two prefix decompositions, existence and leading-coefficient compatibility, and the terminal relation. Its first step also binds $c\ne0$, which the body never uses. The nonzero quantities divided out are the level coefficients. The dimension and two disjointness fields are unneeded here. [Wrapper and body, A2](../sources/SOURCES.md#chapter-9-the-zero-index-normal-form)

**Theorem (identity witness for equal records) [Expository].** Assume the hypotheses of `NormalForm` stated above and $F'=F$ as records. Every full witness has $j=0$ and $c=1$, each of the vector differences in the lemma is literally zero, $I=X$, and $V_0=X\oplus Kz$ has radical $X$ and dimension $r+1$. The witness with $(j,c)=(0,1)$ satisfies every field. In fact, the verification for repeated records needs only the flag axioms and the displayed field definitions.

*Proof.* Substitute the record equality throughout. Prefix independence gives $\dim I=\dim X=r$. The shape dimension equation $r=r-j$, with $j\le r$, forces $j=0$. The disjointness fields give the same restriction since now $X_j\subset I$ and $\dim X_j=j$. The minor field gives the same restriction because every positive-size leading minor with index at most $r$ has an all-zero pairing matrix. The sole surviving minor is $D_0=1$.

From the terminal field we obtain $(1-c)z\in X$. Pair with $z$ in the second slot. Because $B(X,z)=0$ and $B(z,z)=-T\ne0$, we have $(1-c)(-T)=0$, so $c=1$. If $r>0$, the level relation also forces $c=1$ by comparing the nonzero coefficient of $e_0$ in the identical flags. The norm field alone supplies $c\bar c=1$ by cancellation of $T$. The terminal argument works even for $r=0$, when both level clauses are vacuous. Both the ordered prefix and terminal vector agree by record equality, and the lemma's congruences therefore specialize to zero differences.

Conversely, take $j=0$ and $c=1$. The dimension and nonzero-scalar fields hold. For every nonzero vector of $I=X$, its highest nonzero prefix coordinate gives its common level and coefficient, and $e_a$ itself realizes each level. Both zero-prefix intersections are zero, and both decompositions are $X=0+I$. The terminal difference vanishes. This gives the shape, while $1\bar 1T=T$ and $D_0=1$ give the norm and minor. Since $-T\ne0$ and $X$ is isotropic, $z\notin X$. On $V_0=X\oplus Kz$, the pairing of $x+bz$ with $z$ is $-bT$, and $X$ pairs to zero with all generators. This proves the radical condition and the dimension $r+1$. In both prefix tests every candidate is already in $I$ and is orthogonal to all $V_0$. The full frame spans $V_0$, so in both lift statements $w$ is already perpendicular to $V_0$. Take zero corrections. $\square$

For $r>0$ the repeated frame's mixed matrix is $\operatorname{diag}(0,\ldots,0,-T)$, so $D_{r+1}=D_r=0$. At $r=0$, $D_1=-T$, $D_0=1$, and $\bar T=T$ follows from Hermitian symmetry. Thus $G=0$ in either case. Relevance is automatic by uniqueness of each next-vector coefficient. When invoking the archived general existence theorem, the embedding, terminal sign and perpendicular positivity still belong to its signature. The equal-record argument above verifies the witness directly rather than invoking a general branch. Interchanging the inputs of a two-flag proof only reverses their order. It supplies no record equality. [Normal-form statement](../sources/SOURCES.md#chapter-9-the-zero-index-normal-form)

**Removing record equality [Expository].** In the rank-two example keep $F$ and use
$$
F'=(ip,\, iq+p,\, iz+q).
$$
The two ordered frames differ, but $X'=X$, $X'_a=X_a$ for every $a$, and $X'+Kz'=X+Kz$. The new terminal vector has norm $-5$ by orthogonality to $X$ and isotropy of $X$, and it is perpendicular to the primed prefix. The two full-frame perpendiculars are therefore the same. The mixed matrix is $\operatorname{diag}(0,0,5i)$ and the primed self Gram matrix equals the original self Gram matrix. Thus the defect is zero and the same sign and positivity conditions hold.

Relevance still holds for all common $Y$. Denote the full list by $e_0=p,e_1=q,e_2=z$. Each $e'_a-ie_a$ is in the span of earlier vectors. For $a=0,1$, $e'_{a+1}-ie_{a+1}$ lies in $X_{a+1}$ and its image under a flag-lowering $Y$ lies in $X_a$. Hence $Y(e'_{a+1})\equiv iY(e_{a+1})\pmod{X_a}$ and $e'_a\equiv ie_a\pmod{X_a}$. The coefficients in the primed and unprimed sums coincide, giving relevance.

For $x=ap+dq$ with $d\ne0$, the level-one coefficients are $d$ and $d/i$. For $d=0$ and $a\ne0$, the level-zero coefficients are $a$ and $a/i$. Each level is realized, the $j=0$ intersections and decompositions are unchanged, and $z'-iz=q$. Thus the shape holds with $(0,i)$. The norm identity is $i\bar i\cdot5=5$ and the empty minor is $1$. The common joint span, radical, dimension, prefix tests and two zero corrections are exactly those of the rank-two example, so the full package holds. The lemma gives the actual prefix differences $0,p$ and terminal difference $q$ at $c=i$. For an arbitrary candidate $c$, $z'-cz=(i-c)z+q$ lies in $X$ only for $c=i$. The complete local normal-form hypotheses and the equality of both self Gram matrices are thus compatible with $c\ne1$ and $z'\ne z$.

Even the order of the filtration can fail under equality of total spans alone. Keeping the same rank-two $F$, take $F''=(q,p,z)$. Both flags still have the same total and full spans and both self Gram matrices agree. Any candidate shape must have $j=0$ by the dimension field, but level zero cannot occur on both sides since $Kp\cap Kq=0$. Here relevance fails. Use the common test $Y_0(v)=B(v,n)p-B(v,p)n$. In the skew-adjointness equation the two products in $B(Y_0v,w)$ cancel the corresponding two products in $B(v,Y_0w)$ by Hermitian symmetry. The operator kills $X$ and sends $X^\perp$ into $Kp$. It sends $z$ to $-(2+i)p$. The last-step coefficient is $0$ for $F$ and $-(2+i)$ for $F''$, with traces $0$ and $-4$. This explains why the permuted pair falls outside the general existence theorem. Both comparisons concern the stated linear-algebra signatures. A full `D7` example would require the lattice, arithmetic and term data below.

**How the archive uses the lemma [Lean, read].** The two consumers prove *positive* index for same-word terms that are relevant, have zero defect, and are outside the identity cell. The slot flip `nfH` and frame adapter `nfF` put the two term flags in the `S6` types. They preserve the prefix spans and terminal vectors. In each contradiction at $j=0$ the pattern `⟨k1, -, k3⟩` takes prefix equality and terminal congruence and discards the step congruences. The nonzero scalar comes from the original shape projection `hN.1.1`. Combining $X'=X$ with $c\ne0$ and $z'-cz\in X$ gives $X'+Kz'=X+Kz$. Solve first for $z'$ modulo $X$ and then for $z$ using $c^{-1}$. [Pinned adapters and consumers](../sources/SOURCES.md#chapter-9-the-zero-index-normal-form)

| Producer or projection | Actual use |
|---|---|
| `hN.1` and `nFJZero` projections 1 and 3 | `nf_j_pos` in `KappaEndpoints.lean:285–297` and `one_le_index_of_relevant` in `IsIdentityOfEqualFlags.lean:71–86` rewrite the same two geometric conclusions back to the term flags. Both use `nf_Xplus_eq` and `hN.1.1`. |
| Shape dimension `hN.1.2.1` | `index_eq_normalForm` identifies $j_T$ with $j$ before the second contradiction. `rank_index_bounds` makes the analogous identification for `jOf` and separately consumes the leading-minor nonvanishing via `nf_gen`. |
| All stage spans and full span, plus relevance | `nf_j_pos` invokes `cIdFlag_of_tie`. The representative-level consumer calls `isIdentity_of_equal_flags` on the fixed and representative frames with relevance supplied by `relRepC`. Each contradicts its non-identity premise. |
| The resulting $1\le j$ | `normal_form_of_identity_cell` puts it into the implication $u=u'\Rightarrow1\le j$ in `NF`. This theorem's input predicate is relevance, zero defect and **nonidentity**, regardless of the theorem's name. `rank_index_bounds` and `JPosC_holds` also pass the positive bound onward. |
| `NF X t` for a same-word term | `amplitude_scalar_on_diagonal` passes it to the last clause of `AmpOK` with the same nonidentity predicate. That clause makes $\delta x-x$ lie in the primed isotropic span on $V_0^\perp$. Along with the frame identifications, comparison isometry, covariance and irreducibility supplied by `AmpOK`, this lets `tj_Jt_diag` set the quotient twist to the identity and apply Schur's lemma to $J_t$. |

**Arithmetic boundary.** The proofs of the first three arithmetic producers below are given in [§9.4.42](#9442-how-the-same-flag-scalar-becomes-a-root-of-unity). In `cIdFlag_of_steps`, the two flags have the same parameter $T_u\ne0$. The `IdScal` input uses the stage and full-span equalities, relevance and the trace identity to obtain a scalar of norm one and lower-triangular differences, including the terminal one. This is a fresh existential scalar in the proof. The two consumers reach this step with stage and full-span equalities. The `IdUnit` input uses the conjugation compatibility, the right terminal vector in the lattice, and the fixed flag's integrality test on scalar multiples of its terminal vector in `Lsub Λ F`, the perpendicular lattice enlarged by the isotropic field span inside $X^\perp$. With the norm and terminal congruences and $X'=X$, it supplies an integral representative $o$ and $o^N=1$ for $N>0$. The congruence step uses unimodularity, lattice membership of the left terminal vector, admissibility at $g_0g_1$, and the integral terminal congruence. At each prime over $g_i$ the product lies in the prime ideal, whereas $T_u$ does not, by primality and $T_u\ne g_i$. Take primes above both distinct rational primes $g_0,g_1$. The two congruences $o\equiv1$ and the root-of-unity input give $o=1$. Finally, fixedness, lift and fixed-convolution data let `id_lift` use the unitriangular differences to supply a lattice unipotent matching the prefix frame. Its action changes the terminal vector by an element of $X$, so the remaining terminal discrepancy lies in $X$. The identity predicate is asserted with this unipotent witness, and in the representative-level test with the chosen representative as well. [Pinned arithmetic interfaces and call sites](../sources/SOURCES.md#chapter-9-the-zero-index-normal-form)

**Reading boundary.** The proof of `normalFormZero` and the two direct consumers are [Lean, read] at author-level local R3. The scalar, torsion and one-prime congruence proofs are read in [§9.4.42](#9442-how-the-same-flag-scalar-becomes-a-root-of-unity). The prime-existence and two-prime producers are read in [§9.4.43](#9443-how-two-residue-characteristics-force-a-root-of-unity-to-be-one). The lift producer enters at its interface, as do the entrance supplies `p_posX` and `tie_Tu_pos`. The existence dispatch and A/B/C production are covered by the preceding subsections within their recorded review scopes. Upstream supplies for `AmpOK`, `AmpF` and `ATie`, independent review of this new reading, and fixed-version Lean replay and fresh axiom output are [Open]. [Source ledger](../sources/SOURCES.md#chapter-9-the-zero-index-normal-form)

### 9.4.42 How the same-flag scalar becomes a root of unity

Two adapted frames can have identical flag subspaces while their vectors differ by a phase. The relevant trace character tests adjacent levels, so it can compare the ratios of successive diagonal coefficients. The terminal norm then controls the common coefficient at infinity. Lattice primitivity turns that coefficient into an algebraic integer, and a separate test on the last admissible column detects its residue at a specified prime. These steps explain the arithmetic handoff in [§9.4.41](#9441-the-identity-parameters-of-a-repeated-flag).

#### A Gaussian example

Use $E=\mathbb Q(i)$, $K=\mathbb Q$, $O=\mathbb Z[i]$, and complex conjugation as the involution. In the ordered basis $(p,d,q)$ take the Hermitian matrix
$$
J=\begin{pmatrix}0&1&0\\1&0&0\\0&0&-1\end{pmatrix},
\qquad H(u,v)=\bar u^{\,t}Jv .
$$
The two embeddings send $i$ to $\pm i$, so both respect conjugation. The matrix of multiplication by $a+bi$ in $(1,i)$ has trace $2a$, equal to $(a+bi)+(a-bi)$. The lattice $\Lambda=Op+Od+Oq$ is self-dual, since testing a vector $(x,y,w)$ against $p,d,q$ yields $y,x,-w$. Take the frames $(p,q)$ and $(-p,-q+2p)$ with $z=q$, $z'=-q+2p$ and $T=1$. Their prefix is $X=Ep$, their full span is $Ep+Eq$, their terminal norms are both $-1$, and both terminals are orthogonal to $p$.

Every common lowering operator has $Yp=0$ and $Yq=A p$. Thus $Yz'=-A p=A(-p)$ and the two adjacent coefficients are both $A$. The geometric scalar is $c=-1$, with differences $0$ and $2p$ on the prefix and terminal. One trace probe is $Y_{p,-q}$, defined below, which sends $q$ to $p$ and gives the ratio $(-1)/(-1)=1$ in the adjacent test.

Here $X^\perp=Ep\oplus Eq$, so the enlarged lattice used for primitivity is $Ep\oplus Oq$. Its intersection with $Eq$ is $Oq$, giving the required integrality test. The integer representative is $o=-1$, with $o^2=1$. Use $g=2$, the ideal $\mathfrak p=(1+i)$ with residue field $\mathbb F_2$, and $\xi=\begin{pmatrix}1&2\\0&1\end{pmatrix}$. The column differences are $-2p,-2q$, already in $2\Lambda$, so all local admissibility tests hold with multiplier $s=1$. The last difference pairs with $q$ to give $2=-(o-1)T$. Since $2=-i(1+i)^2$ and $T=1$, the congruence is $o-1=-2\in\mathfrak p$. This example has $o\ne1$ even with both the root-of-unity and one-prime conclusions.

#### Definitions and conditional statement

Let $E$ be a number field with involution $x\mapsto\bar x$, and let $K$ be a field over which $E$ is an algebra. In the geometry use a finite-dimensional $E$-space $V$ with nondegenerate Hermitian form $H$, conjugate linear in its first slot. This is the convention of A2's `HSpace.hT` and `FlagG`, after the slot conversion in §9.4.41. Put $X_j=\langle e_0,\ldots,e_{j-1}\rangle_E$ for $j\le r$, with $X_j=X_r$ thereafter, $X=X_r$, and $X^+=X+Ez$. Write $f_j=e_j$ for $j<r$ and $f_r=z$. A frame has an independent totally isotropic prefix and $z\perp X$ with $H(z,z)=-T$. Use primes to denote the corresponding objects of the second frame with the same $T$.

The lowering space $\mathfrak n_F$ consists of skew-adjoint $E$-linear operators $Y$ with $Y X_a\subset X_{a-1}$ for $1\le a\le r$, and $Y X^\perp\subset X$, where $X^\perp=\{v:H(X,v)=0\}$. For such $Y$, let $\ell_F(Y)$ be the sum, over $0\le i<r$, of the $e_i$-coordinate of $Y f_{i+1}$. In particular, the last summand uses $Yz$. The predicate `Relevant` requires
$$
\operatorname{Tr}_{E/K}\ell_F(Y)=\operatorname{Tr}_{E/K}\ell_{F'}(Y)
\quad\text{for every }Y\in\mathfrak n_F\cap\mathfrak n_{F'}.
$$

For the arithmetic let $O=\mathcal O_E$ and $\Lambda$ be an $O$-lattice. In A2 an `LFlag` wraps `FlagG` with a representative coordinate; the frame map uses the underlying `FlagG`, and `IsLift` supplies terminal membership in $\Lambda$ along with equality of the representative coordinate to the terminal. The module `Lsub` is
$$
L=\big((\Lambda\cap X^\perp)+X\big)\cap X^\perp ,
$$
where the field subspaces are viewed as $O$-modules. The fixed flag's terminal integrality test is $d z\in L\Rightarrow d\in O$ for every $d\in E$.

For a natural number $g$, admissibility means that one upper unitriangular matrix $\xi=(\xi_{ab})$ over $O$ works for all columns and all height-one primes $\mathfrak p$ of $O$ containing $g$. In each column $b$ there must exist an $s\in O\setminus\mathfrak p$, allowed to depend on $b$ and $\mathfrak p$, such that
$$
s\left(f'_b-\sum_{a=0}^r \xi_{ab} f_a\right)\in g\Lambda.
$$
This spells out `IsAdmissible`, `AdmWit` and `ModG`. The Hermitian dual is $\Lambda^\#=\{y:H(\Lambda,y)\subset O\}$.

**Conditional theorem (common scalar, torsion and reduction).** Suppose $T\ne0$, $X'_j=X_j$ for every $j$, $X^{\prime+}=X^+$, and the two frames are relevant. Assume
$$
\operatorname{Tr}_{E/K}(x)=x+\bar x\quad (x\in E),
$$
where the trace value is mapped back into $E$. Then there is a unique $c\in E$ with
$$
c\bar c=1,\qquad e'_i-ce_i\in X_i\ (0\le i<r),\qquad z'-cz\in X .
$$
If in addition every complex embedding respects the involution, $z'\in\Lambda$, and the terminal integrality test holds, then there is a unique $o\in O$ mapping to $c$ and there exists $N>0$ with $o^N=1$. Finally, if $T$ is the image of a natural number, $\Lambda^\#=\Lambda$, $z\in\Lambda$, and the frames are admissible at $g$, then for every height-one prime $\mathfrak p$ of $O$ with $g\in\mathfrak p$ and $T\notin\mathfrak p$, that same $o$ satisfies $o-1\in\mathfrak p$. The reduction assertion in isolation uses only the integral terminal congruence $z'-oz\in X$ and these last lattice and prime hypotheses.

#### From adjacent coefficients to the common scalar

**Lemma (one adjacent test).** For each $0\le j\le r$ choose $c_j$ with $f'_j-c_j f_j\in X_j$. Then $c_{i+1}=c_i$ for every $i<r$.

**Proof.** For $j<r$, the equality of stage $j+1$ gives $f'_j\in X_j+E e_j$. For $j=r$ use equality of the full spans to write $z'\in X+Ez$. These choices are possible because the earlier part and the next vector generate the indicated stage. Independence implies $c_i\ne0$ for $i<r$, as $e'_i$ is outside its own previous stage. The next vector $f_{i+1}$ lies outside $X_{i+1}$ by independence in a prefix step, and by $H(z,z)=-T\ne0$ in the terminal step.

Fix $i$ and choose $v$ with $H(v,X_{i+1})=0$. Define the linear operator
$$
Y_{e_i,v}(y)=H(v,y)e_i-H(e_i,y)v.
$$
Hermitian symmetry cancels the four terms of $H(Y_{e_i,v}x,y)+H(x,Y_{e_i,v}y)$ in pairs. On $X^\perp$ its second term vanishes and its image is in $Ee_i$. On $X_a$ for $a\le i+1$ it is zero. For $i+1<a\le r$ its image belongs to $Ee_i\subset X_{a-1}$. Thus it lies in both lowering spaces, which use the same stages and perpendicular.

Write $\kappa=H(v,f_{i+1})$. In $\ell_F(Y_{e_i,v})$, all summands earlier than $i$ vanish because their input vectors are in $X_{i+1}$. In each later summand, the image lies in $Ee_i$ and has zero coefficient on the later basis vector. The single surviving coordinate is $\kappa$. On the primed side, $e_i=c_i^{-1} e'_i$ modulo $X_i$, and $H(v,f'_{i+1})=c_{i+1}\kappa$ because the error term is in $X_{i+1}$. Earlier terms vanish by the common stages, and later terms have image in $X_{i+1}$ and therefore zero later coordinate. The two sums are $\kappa$ and $\rho\kappa$, where $\rho=c_{i+1}/c_i$.

The parameter $\kappa$ ranges over all of $E$. Indeed, the perpendicular to $X_{i+1}$ has larger dimension than the perpendicular to $X_{i+1}+E f_{i+1}$. This follows from nondegeneracy and $\dim U^\perp=\dim V-\dim U$. Take $v_0$ in the larger perpendicular but outside the smaller, and for prescribed $\kappa$ scale $v_0$ by $\overline{\kappa/H(v_0,f_{i+1})}$. Relevance and the trace identity now give
$$
\kappa+\bar\kappa=\rho\kappa+\overline{\rho\kappa}\quad\text{for all }\kappa\in E .
$$
With $\kappa=\overline{1-\rho}$ this says that $2(1-\rho)\overline{1-\rho}=0$. The field has characteristic zero and conjugation is an involution, so $\rho=1$. This proves the lemma. $\square$

**Proof of the geometric conclusion.** All $c_j$ equal the terminal coefficient $c_r$. At $r=0$ there are no adjacent tests and the only coefficient is already the terminal one. Write $z'=cz+x$ with $x\in X$. Both cross terms and $H(x,x)$ vanish by terminal orthogonality and total isotropy. Hence $-T=H(z',z')=-\bar c cT$ and $T\ne0$ gives $c\bar c=1$. The terminal congruence uniquely determines $c$: the difference of any two choices times $z$ lies in $X$. Pairing with $z$ forces the difference to vanish.

In A2, `scal_Xa_succ` uses span induction and `scal_e_notMem` uses the coefficient $1$ of $e_i$ on itself. `scal_xv_skew`, `scal_xv_val` and `scal_mem_LieN` construct the probe and put it in the common test space. `scal_ell` kills the early and late summands, and `scal_exists_v` uses the two opposite dimension bounds on perpendiculars. `scal_alg` performs the last trace calculation, `scal_step` obtains the adjacent equality, and `id_scal` uses finite induction and terminal norm cancellation. For the term consumers, `tie_trace` supplies the trace identity via the two automorphisms of the quadratic CM extension, the identity and star.

#### From the terminal line to a root of unity

**Proof of the integral and torsion conclusions.** Both terminals lie in $X^\perp$ by their frame orthogonality and the common prefix $X'=X$. The equation $cz=z'-(z'-cz)$ puts $cz$ in $(\Lambda\cap X^\perp)+X$ because $z'\in\Lambda$ and the terminal error lies in $X$. It also lies in $X^\perp$, so $cz\in L$. The terminal integrality test gives $o\in O$ mapping to $c$, unique by injectivity.

For every embedding $\sigma:E\hookrightarrow\mathbb C$,
$$
|\sigma(o)|^2=|\sigma(c)|^2
=\sigma(\bar c)\sigma(c)=\sigma(\bar c c)=1.
$$
The norm is nonnegative, hence $|\sigma(o)|=1$. Kronecker's theorem for an algebraic integer with all conjugates of modulus one gives a positive power of $c$ equal to $1$ in $E$. One can see the finiteness behind this theorem by considering $\prod_{\sigma}(U-\sigma(c)^m)$ for positive integers $m$. These polynomials are monic of fixed degree, with rational algebraic-integer coefficients and bounded elementary symmetric coefficients. They range over a finite set of integer polynomials. The powers $c^m$, viewed in one fixed complex embedding, lie among finitely many roots, so two powers agree. Since $c\bar c=1$, cancellation gives a positive power equal to $1$.

The actual library call is `NumberField.Embeddings.pow_eq_one_of_norm_eq_one`, applied to the image of this very $o$ with its integrality proof and the norm identities. Injectivity descends the equality to $o^N=1$ in $O$. In particular $o$ is a unit with inverse $o^{N-1}$ and $c^{-1}=\bar c$. The archive passes the integer $o$ and its positive exponent onward. The unit and the coefficient on every level refer to the same field scalar. $\square$

#### The last column at a specified prime

**Proof of the reduction conclusion.** Fix a height-one prime $\mathfrak p$ containing $g$. The last column of $\xi$ has terminal coefficient $1$, so its error vector is
$$
D=z'-z-\sum_{a<r}\xi_{ar} e_a .
$$
The primed terminal is $oz$ modulo $X$. Pairing in the second slot with $z$ fixed in the first slot kills the prefix and yields
$$
H(z,z')=-oT,\qquad H\left(z,z+\sum_{a<r}\xi_{ar}e_a\right)=-T,\qquad H(z,D)=-(o-1)T .
$$
Admissibility at $\mathfrak p$ gives $s\notin\mathfrak p$ and $sD=g\lambda$ with $\lambda\in\Lambda$. Self-duality and $z\in\Lambda$ give $a=H(z,\lambda)\in O$. Linearity in the second slot gives
$$
s(o-1)T=-g a\in\mathfrak p.
$$
This equality holds in $O$ by injectivity into $E$. Primality and $s,T\notin\mathfrak p$ imply $o-1\in\mathfrak p$. Equivalently $T$ is a unit in the local ring $O_{\mathfrak p}$, and its residue is cancellable. The proof uses the integral pairing consequence of self-duality and only the last admissible column. It applies even when the other arithmetic conclusion $o^N=1$ is unavailable. $\square$

#### An Eisenstein example and premise comparisons

Use $E=\mathbb Q(\omega)$ with $\omega^2+\omega+1=0$, $K=\mathbb Q$ and $O=\mathbb Z[\omega]$. Its two embeddings exchange $\omega$ and $\bar\omega=\omega^2$. Multiplication by $a+b\omega$ has matrix $\begin{pmatrix}a&-b\\b&a-b\end{pmatrix}$ in $(1,\omega)$ and trace $2a-b$. In the ordered basis $(p_0,d_0,p_1,d_1,q,h)$ take two hyperbolic blocks $\begin{pmatrix}0&1\\1&0\end{pmatrix}$ followed by diagonal entries $-1,1$. The full $O$-span $\Lambda$ is self-dual: basis pairings exchange the two coordinates in each hyperbolic block, negate the $q$-coordinate and preserve the $h$-coordinate.

Put $z=(1-\omega)q+h$ and use
$$
F=(p_0,p_1,z),\qquad F'=(p_0,p_1+\omega p_0,z+4p_0+2p_1).
$$
The common stages are $0,Ep_0,X=Ep_0+Ep_1$, and the common full span is $X+Ez$. The prefixes are independent and isotropic, the terminals perpendicular to $X$, and both norms are $-3+1=-2$. The three diagonal coefficients are $1,1,1$. To check relevance for every common lowering operator, write $Yp_0=0$, $Yp_1=A p_0$ and $Yz=B p_0+C p_1$. The primed adjacent coefficients are $A$ on $p_0$ and $C$ on $p_1+\omega p_0$, since $Y(z+4p_0+2p_1)=(B+2A)p_0+C p_1$. The two sums equal $A+C$. The adjacent probes can take $v=d_1$ for $i=0$ and $v=h$ for $i=1$, giving next-vector pairings $1,1$ and the required earlier zeros.

Here $X^\perp=X\oplus Eq\oplus Eh$ and $L=X\oplus Oq\oplus Oh$. If $d z\in L$ then its $h$-coordinate $d$ lies in $O$. Thus $o=1$ with $N=1$. Use $g=3$ and $\mathfrak p=(1-\omega)$ with residue field $\mathbb F_3$, where $\omega$ reduces to $1$ and $T=2$ has nonzero residue. The unitriangular matrix
$$
\xi=\begin{pmatrix}1&\omega&1\\0&1&2\\0&0&1\end{pmatrix}
$$
gives column differences $0,0,3p_0$. They lie in $3\Lambda$ with $s=1$ at every prime containing $3$. The terminal error is nonzero but pairs with $z$ to give $0=-(o-1)T$. In both examples one may take the auxiliary coordinates of the `LFlag`s equal to their respective terminals.

**With the terminal integrality test removed.** In the Gaussian space and self-dual lattice above, replace the two frames by $(5p,5q)$ and $((3+4i)p,(3+4i)q)$. Now $T=25$, the stages agree, and both flags are relevant because both columns scale by $c=(3+4i)/5$. More explicitly, common $Y$ gives $Y(5q)=A(5p)$, hence $Y((3+4i)q)=A((3+4i)p)$. Both terminal vectors are integral and $c\bar c=1$, but $cz=(3+4i)q\in L$ with $c\notin O$. Its rational trace is $6/5$, whereas an algebraic integer has integral rational trace. It cannot be a root of unity. At $g=2$ the identity matrix witnesses admissibility, as the differences $(-2+4i)p,(-2+4i)q$ lie in $2\Lambda$ and $T$ is outside $(1+i)$.

**With $T$ in the specified prime.** For the isolated reduction assertion, take Gaussian frames $(3p,3q)$ and $(3ip,3iq)$, $g=3$ and $\mathfrak p=(3)$. This is prime since $U^2+1$ is irreducible over $\mathbb F_3$. Common scaling gives relevance by the same adjacent calculation. The field scalar is $i$ and has integer representative $o=i$ with $o^4=1$. The terminals are in the self-dual lattice, the terminal error $z'-iz$ is zero, and the identity matrix gives admissible differences $3(i-1)p,3(i-1)q$. Now $T=9\in\mathfrak p$, and $s(o-1)T=9(i-1)\in\mathfrak p$ with $s=1$, whereas $i-1\notin\mathfrak p$. This comparison concerns `ScalarCongruentOne`, which takes $o$ as input. The separate terminal integrality test of `ScalarRootOfUnity` also fails for $z=3q$, since $(1/3)z=q$ lies in $L$. The two examples and comparisons are local frame and lattice models of the scalar statements.

#### The two consumers and the limits of the reading

The consumers from §9.4.41 pass equal stages and equal full spans with relevance. The normal-form coefficient served to pass from a terminal relation to full-span equality. In the actual calls a fresh existential witness from `id_scal` supplies $c$, and the equality $o\mapsto c$ from `id_unit` rewrites its terminal congruence for `id_cong`. The repeated-record parameters $(j,c)=(0,1)$ in §9.4.41 belong to the earlier specialization.

| Field | Origin in the two arithmetic calls |
|---|---|
| $T_u\ne0$, trace, stages, full span, relevance | `UnitriangularFrameLift.lean:63–66` uses `tie_Tu_pos`, `tie_trace` and `(X.rel_iff t).1`. `IsIdentityOfEqualFlags.lean:20–69` obtains the same inputs for the chosen representative. |
| $c$, $c\bar c=1$, all prefix differences and terminal difference | `IdScal.lean:208–266`, output of `EqualFlagsScalar`. The common prefix follows by taking stage $r$. |
| $o$ mapping to $c$, $N>0$, $o^N=1$ | `IdUnit.lean:9–39`, output of `ScalarRootOfUnity`. The term pair supplies conjugation compatibility via `p_starConj`, primed lattice membership via the first lift projection, and terminal integrality via the last fixed-convolution projection. |
| $o-1\in\mathfrak p$ for the same $o$ | `IdUnit.lean:41–93`, output of `ScalarCongruentOne`. The term pair supplies the fixed lattice's unimodularity and left lift membership, admissibility of that pair at $g_0g_1$, and the terminal difference rewritten with $o\mapsto c$. |

At a prime above $g_i$, the product $g_0g_1$ belongs to the ideal. The coprimality exclusion for $T_u$ is paid by the primality of $g_i,T_u$ and the hypothesis $T_u\ne g_i$, through `id_coprime_notMem`. The two-prime identity and the subsequent lattice unipotent are the named interfaces `IdRoot.lean:14,45` (`id_root`, `id_over`) and `IdLift.lean:249` (`id_lift`). The consumer still needs its original two distinct rational primes, primes above them, and the fixed, lift and fixed-convolution hypotheses. The scalar theorem here ends with torsion and the indicated residue conditions. The amplitude normalization still enters through the original `AmpOK` clause.

**Sources and reading level.** [Lean, read] Author-level local R3 on the full A2 bodies `IdScal.lean:13–266` and `IdUnit.lean:9–93`, with `UnitriangularFrameLift.lean:12–44,46–101` and direct support listed in the source ledger. The fixed archive by Levent Alpöge with Claude has joined SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc` and Mathlib pin `0df444a360eaa60ab8c11dca51a86af692955474`. The library torsion theorem is in `Mathlib/NumberTheory/NumberField/InfinitePlace/Embeddings.lean:138`. Gan, Gross and Prasad, *Astérisque* 346 (2012), §12, printed pp. 43–45, give the Bessel flag and character coordinates. Andrew V. Sutherland, MIT 18.785 (Fall 2019), Lecture 15, pp. 4 and 7, Lemma 15.7 and Proposition 15.11, gives the classical finiteness and archimedean unit-kernel argument. [Source ledger](../sources/SOURCES.md#chapter-9-the-same-flag-scalar) · [GGP](https://www.numdam.org/item/AST_2012__346__1_0.pdf) · [Sutherland](https://math.mit.edu/classes/18.785/2019fa/LectureNotes15.pdf)

The conditional synthesis, hand calculations and premise comparisons are [Expository]. The term data supplying the fixed hypotheses and the deeper host construction enter through their recorded interfaces. The `IdRoot` producers are read in [§9.4.43](#9443-how-two-residue-characteristics-force-a-root-of-unity-to-be-one). The `IdLift` producer enters at its named interface. The predecessor's five-point same-source preliminary verdict covers the stated geometric and consumer conclusions. Independent review of this section, fixed-toolchain kernel replay, fresh axiom output and compilation reachability remain [Open], along with the upstream `AmpOK`, `AmpF` and `ATie` supply.

### 9.4.43 How two residue characteristics force a root of unity to be one

**Motivation.** In §9.4.42, equality of the flag spans for the relevant pair leads to a common scalar $c$. The lattice supplies an integer $o$ with image $c$, and the archimedean argument gives $o^N=1$ for some $N>0$. Admissibility gives a congruence for this same $o$ at each eligible prime. When a nontrivial root of unity reduces to $1$, the residue characteristic divides its order. We can then isolate a power of prime order and test it in a second residue characteristic.

#### Two calculations in quadratic integer rings

**Gaussian integers.** In $O=\mathbb Z[i]$, conjugation gives the norm $a^2+b^2$ of $a+bi$. A root of unity has positive integral norm whose positive power is $1$, hence norm $1$. Solving $a^2+b^2=1$ gives exactly $1,-1,i,-i$. These elements have orders $1,2,4,4$ since $i^2=(-i)^2=-1$.

Take $P=(1+i)$ and $Q=(5,i-2)$. The map $a+bi\mapsto a+b\bmod 2$ is surjective and respects $i^2=-1$. Its kernel is $P$ because
$$
\frac{a+bi}{1+i}=\frac{(a+b)+(b-a)i}{2}
$$
is integral precisely when $a+b$ is even. The surjection $a+bi\mapsto a+2b\bmod 5$ respects $i^2=-1$ since $2^2\equiv-1\bmod 5$. The decomposition $a+bi=(a+2b)+b(i-2)$ identifies its kernel with $Q$. Thus the two nonzero ideals are maximal, lie over $2$ and $5$, and have residue fields $\mathbb F_2$ and $\mathbb F_5$.

All four roots reduce to $1$ at $P$. In particular, $i-1=i(1+i)$ even though $i$ has order $4$. In the order argument below this gives $M=4$, $p=2$, $k=2$, and $\eta=i^2=-1$ of order $2$. At $Q$, the reductions of $1,-1,i,-i$ are $1,4,2,3$. Only $1$ passes both congruences. For the prime-order power, $\eta-1=-2$ reduces to $3$ at $Q$, and $2$ is nonzero there.

**Eisenstein integers.** In $O=\mathbb Z[\omega]$, take $\omega^2+\omega+1=0$ and $\omega\ne1$. The norm of $a+b\omega$ is $a^2-ab+b^2$. Norm $1$ gives $(2a-b)^2+3b^2=4$, so $b=0,\pm1$. For $b=0$ one gets $a=\pm1$, for $b=1$ one gets $a=0,1$, and for $b=-1$ one gets $a=0,-1$. Using $1+\omega=-\omega^2$, the roots are exactly $1,\omega,\omega^2,-1,-\omega,-\omega^2$. Their orders are $1,3,3,2,6,6$. Indeed $\omega^3=1$, and for $j=1,2$ the cube of $-\omega^j$ is $-1$, its square is $\omega^{2j}\ne1$, and its sixth power is $1$.

Take $P=(1-\omega)$ and $Q=(7,\omega-2)$. Evaluation at $1$ modulo $3$ is a surjective ring map since $1^2+1+1=3$. Its kernel is $P$. The identity $(1-\omega)(1-\omega^2)=3$ puts $3$ in $P$, and $a+b\omega=(a+b)+b(\omega-1)$. Evaluation at $2$ modulo $7$ is a surjective ring map since $2^2+2+1=7$. The decomposition $a+b\omega=(a+2b)+b(\omega-2)$ shows that its kernel is $Q$. Both ideals are nonzero and maximal and the residue fields are $\mathbb F_3$ and $\mathbb F_7$.

At $P$, the first three roots reduce to $1$ and the last three reduce to $2$. The nontrivial $\omega$ has $\omega-1\in P$ and order $3$. In the proof below, $M=p=3$, so $k=1$ and $\eta=\omega$. At $Q$, the six reductions in the displayed order are $1,2,4,6,5,3$. In particular $\eta-1$ reduces to $1$, and only $1$ passes both congruences.

#### Definitions and conditional theorem

Write $\overline{x}$ for the image of $x$ in a quotient $R/I$. The equality $\overline{x}=1$ means $x-1\in I$. Integers in $R$ and $R/I$ are read via the unital maps from $\mathbb Z$. A root of unity is an element $\zeta$ with $\zeta^N=1$ for some positive integer $N$. It is nonzero in a domain and has inverse $\zeta^{N-1}$. Its order $M$ is the least positive exponent giving $1$. When $O=\mathcal O_E$ is the ring of integers of a number field $E$, a prime above a rational prime $p$ is a prime ideal $P$ with $P\cap\mathbb Z=(p)$. Equivalently here, it is a prime ideal containing $p$, since contraction is proper and $(p)$ is maximal. Such a $P$ is nonzero and maximal in $O$, and $O/P$ has characteristic $p$.

**Two-prime theorem.** Let $R$ be any commutative domain. For any $\zeta\in R$, any $N>0$, any distinct rational primes $p,q$, and any proper ideals $I,J$ of $R$, assume
$$
\zeta^N=1,\qquad p\in I,\qquad q\in J,\qquad \zeta-1\in I\cap J .
$$
Then $\zeta=1$. The theorem allows general proper ideals. In the flag application they are nonzero prime ideals of $O$.

**Conditional same-flag conclusion.** Let $E$ be a number field, $O=\mathcal O_E$, $T$ a rational prime, and $p,q$ distinct rational primes with $T\ne p$ and $T\ne q$. Suppose a pair of flags of parameter $T$ has a common scalar $c$ with $e'_a-ce_a\in X_a$ for every prefix index $a$ and $z'-cz\in X$. Suppose its integer representative $o$ maps to $c$ and satisfies $o^N=1$ for some $N>0$. Assume the one-prime conclusion of §9.4.42 for this $o$ with admissibility modulus $g=pq$. For every nonzero prime $P\subset O$ with $g\in P$ and $T\notin P$, we therefore have $o-1\in P$. Then $o=1$, $c=1$, and the differences $e'_a-e_a$ and $z'-z$ belong to $X_a$ and $X$, respectively. These differences are the inputs to the lattice lift.

#### The exponent enters the ideal

**Lemma.** Let $I$ be any ideal of a commutative domain $R$. If $x\ne1$, $x^m=1$ for a natural number $m$, and $x-1\in I$, then $m\in I$.

**Proof.** Telescoping gives
$$
(x-1)\sum_{j=0}^{m-1}x^j=x^m-1=0 .
$$
Because $x-1\ne0$ and $R$ is a domain, the sum vanishes in $R$. Apply $R\to R/I$. Each of the $m$ summands has image $1$, so the image of $m$ is zero. Thus $m\in I$. For $m=0$ the sum is empty and the conclusion holds. A positive exponent will matter when we take the order. In the Lean proof `iroot_mem` delegates to `Bl.general_b_fact_upper_version.goal1`. Its body cancels in $R$ using `geom_sum_mul`, converts membership to zero under `Ideal.Quotient.mk`, and maps the sum and powers. [Fixed source](../sources/SOURCES.md#chapter-9-the-two-prime-root-of-unity-test)

**Bézout exclusion.** If $a,b$ are coprime natural numbers and $a\in I$ for a proper ideal $I$, then $b\notin I$. Otherwise an integer Bézout combination of $a$ and $b$ would put $1$ in $I$. This works in positive characteristic too, because the integer identity is mapped into $R$. This is `id_coprime_notMem`.

#### The order and its prime-order power

**Proof of the two-prime theorem.** Suppose $\zeta\ne1$. Since $N>0$ and $\zeta^N=1$, there is a least positive order $M$ and $\zeta^M=1$. Apply the exponent lemma at $I$ to get $M\in I$. If $p$ did not divide $M$ in $\mathbb N$, then $\gcd(p,M)=1$, so Bézout would exclude $M$ from $I$. Thus $M=pk$ for a natural number $k$. Positivity of $M$ gives $k>0$, and $p\ge2$ gives $k<M$. Minimality implies $\eta=\zeta^k\ne1$, while $\eta^p=\zeta^{kp}=\zeta^M=1$. To see that $\eta$ has order exactly $p$, divide $p$ by the least positive order of $\eta$. A positive remainder would be a smaller positive exponent giving $1$, so the order divides $p$. Order $1$ would mean $\eta=1$.

At $J$, the congruence $\zeta\equiv1$ implies $\eta\equiv1$, since $\zeta^k-1$ is a multiple of $\zeta-1$. Apply the exponent lemma to $\eta$ at $J$ with exponent $p$ to get $p\in J$. But $q\in J$ and $\gcd(p,q)=1$, so properness of $J$ gives a contradiction by Bézout. Hence $\zeta=1$. This is the argument of `id_root`, whose second test uses $\eta^p=1$ directly. The passage to $\zeta^k$ isolates a power of order $p$ even when the original $M$ is divisible by both primes. [Fixed source](../sources/SOURCES.md#chapter-9-the-two-prime-root-of-unity-test)

#### Choosing the primes and applying the theorem

**Lemma on primes above $p$.** For every number field $E$ and rational prime $p$, the integral injective map $\mathbb Z\hookrightarrow O$ admits a maximal ideal $P$ of $O$ contracting to $(p)$. Indeed $(p)$ is maximal since $\mathbb Z/(p)$ is a field, and lying over for integral extensions gives a maximal ideal with that contraction. In this special case, $pO$ is proper because otherwise $1/p\in O$ would be a rational algebraic integer outside $\mathbb Z$. A maximal ideal containing $pO$ then contracts to $(p)$. The element $p$ is nonzero in $O$ by injectivity, so $P\ne(0)$. The ring $O$ is Dedekind, so this nonzero prime has height one. In `id_over`, Mathlib's maximal lying-over lemma gives $P$, contraction puts the cast of $p$ in $P$, and the same nonzero cast excludes the bottom ideal. [Fixed source](../sources/SOURCES.md#chapter-9-the-two-prime-root-of-unity-test) · [Sutherland, Lecture 5](https://math.mit.edu/classes/18.785/2019fa/LectureNotes5.pdf)

**Proof of the conditional same-flag conclusion.** Choose $P_0$ over $p$ and $P_1$ over $q$. Both contain $g=pq$, because each contains one factor. Neither contains $T$. Distinctness from the corresponding prime and primality of $T$ give coprimality, so the Bézout exclusion applies. The one-prime input gives $o-1\in P_0$ and $o-1\in P_1$ for the same $o$. The two-prime theorem gives $o=1$. Its image in $E$ is $c=1$, and substitution gives the plain differences.

#### Remarks and the production and consumption of the scalar identity

**Deleting a premise.** Repeating the same prime test leaves $i$ at $(1+i)$ and $\omega$ at $(1-\omega)$ undetected. Distinct residue characteristics let the second Bézout step work. Torsion is essential too. In the Gaussian example $11$ reduces to $1$ at both primes since $11-1=10\in P\cap Q$, and it has norm $121$, so it has infinite multiplicative order in the fraction field. In the Eisenstein example $22$ has $22-1=21\in P\cap Q$ and norm $484$. Properness matters even for a root of unity. With $R=\mathbb Z$, $\zeta=-1$, $p=2$, $q=3$, $I=(2)$, and $J=R$, all conditions other than properness of $J$ hold.

| Production or consumption | Handoff in fixed A2 |
| --- | --- |
| `goal1` → `iroot_mem` → `id_root` | The geometric sum gives ideal membership of the exponent. The least order and its prime-order power give the two tests, each using `id_coprime_notMem`. `IdRoot.lean:10–43` and `GeneralBFactUpperVersion/Imports.lean:5–20`. |
| Integral lying over → `id_over` | One height-one ideal for each host prime. `IdRoot.lean:45–59`. |
| `cIdFlag_of_lift` → `cIdFlag_of_steps` | The wrapper supplies `id_scal id_unit id_cong id_root id_over` in that order. The step lemma uses flags `X.fl t`, `X.fl' t`, and lattice `X.abelian₂ t`. The right terminal membership is `(X.lift' t).1`, and the left integrality test is `(X.fixed t).2.2.2.2`. The congruence uses `(X.fixed t).2.1`, `(X.fixed t).2.2.1.1`, and `X.adm t`. It rewrites `hz` by `ho`, the equality identifying the image of the chosen `o` with `c`. `IdentityCellAdmissibleOfLift.lean:23–25`, `UnitriangularFrameLift.lean:60–88`. |
| `isIdentity_of_equal_flags` | Here the lattice is `t.lam`, the left flag is `lf D (X.Fu u)`, and the right flag is `frq X t.rep`. The left `hfix` comes from `((Y.rowsOK u).1 t.lam t.mem).2.1`. The right `hlift`, `hadm`, `hconv` come from `t.rep.2.2.2.2 : TermDef.PD ...` via projections `.1`, `.2.1`, `.2.2.1`. The integral witness is obtained with `hlift.1` and `hfix.2.2.2.2`. Congruence uses `hfix.2.1`, `hfix.2.2.1.1`, `hadm`, and the same `hz` rewritten by `ho`. `IsIdentityOfEqualFlags.lean:20–55`. |

Both scalar calls use `tie_trace D.sp.cm`. The stage and total-span equalities are `hXa hXp`, with relevance `(X.rel_iff t).1 hrel` in the first call and `hrel` in the second. Both torsion calls use `p_starConj D`, `hcc`, `hz` and the prefix equality `hX`. In both calls, `tie_Tu_pos D u` comes from `(D.mem u).A.T_prime`, so the cast of $T_u$ into $E$ is nonzero. The equality of full isotropic prefixes follows from the stage equality at rank $r$ via `tie_X_eq_Xa`. The congruences have modulus input `gS D`, the product of the host primes, and the exclusions of $T_u$ use the two components of `hTg u`. Each root test takes the same `o N` from its call to the torsion producer, along with `hN hoN`, `D.host.g_prime 0`, `D.host.g_prime 1`, `D.host.g_ne`, both `isPrime.ne_top` proofs and prime memberships, and the two `hcong` instances on this `o`. The proof of $c=1$ uses `ho` and `ho1`, then simplifies scalar multiplication by one. [Fixed source](../sources/SOURCES.md#chapter-9-the-two-prime-root-of-unity-test)

The first consumer supplies the plain differences to `hL` with `X.fixed t`, `X.lift' t`, and `X.conv' t`. The second supplies them to `id_lift D` with `hfix hlift hconv`. Given the returned lattice element $n\in\mathrm{NLam}$, its prefix equations are part of the output. Its action on the perpendicular space gives $nz-z\in X$, hence $nz-z'=(nz-z)-(z'-z)\in X$. The first consumer uses `X.isId_iff t`. The second supplies the representative with `TermDef.rep_mk` and the same $n$ to the identity predicate. The lift producer enters at the named `IdLift.lean:249` interface. The upstream construction of `TermDef.PD` and the `AmpOK` normalization supply enter through their named interfaces. [Fixed source](../sources/SOURCES.md#chapter-9-the-two-prime-root-of-unity-test)

**Sources and reading level.** [Lean, read] for A2's complete `IdRoot.lean:1–63`, `Bl.general_b_fact_upper_version.goal1` and the stated consumer ranges. A2 is Levent Alpöge with Claude, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Its Mathlib pin is `0df444a360eaa60ab8c11dca51a86af692955474`. For prime ideals and contraction see Sutherland, MIT 18.785, Fall 2019, Lecture 5, pp. 7–8, Corollary 5.27 and Lemma 5.28 with its following discussion. Gan, Gross and Prasad, *Astérisque* 346 (2012), §12, printed pp. 43–45, supplies the Bessel flag context. [Expository] for the conditional presentation and the hand calculations. [Open] for independent review of this subsection, pinned Lean kernel replay, fresh axiom output and whole-archive compilation reachability. [Source ledger](../sources/SOURCES.md#chapter-9-the-two-prime-root-of-unity-test) · [Lecture 5](https://math.mit.edu/classes/18.785/2019fa/LectureNotes5.pdf) · [Gan–Gross–Prasad](https://www.numdam.org/item/AST_2012__346__1_0.pdf)

### 9.4.44 Lifting a unitriangular flag change in the same Hermitian lattice

**Motivation.** Section 9.4.43 supplies the plain differences $e'_a-e_a\in X_a$ and $z'-z\in X$ after the common scalar has become $1$. The first difference prescribes a change of basis along an isotropic flag. The identity test needs an automorphism of the very lattice in which both flags occur. The form determines the adjoint correction that must accompany the change on the isotropic span. The lattice hypotheses make both corrections and both inverse maps integral.

#### Hyperbolic calculations

Use $E=\mathbb Q(\eta)$ with $\eta=\exp(2\pi i/12)$, involution given by conjugation, and $O=\mathcal O_E$. Every embedding sends $\eta$ to a primitive twelfth root, so all are complex and commute with conjugation. Both $\eta$ and $\bar\eta=\eta^{-1}$ are integral. Their difference is $i=\eta^3$, a unit with inverse $-i$. This pair witnesses the last clause of the archive's CM-unramified predicate at every maximal ideal. The calculations use rational matrices, whose integral entries act over $O$. We use $O\cap\mathbb Q=\mathbb Z$, which follows by clearing denominators in a monic equation for a rational number in lowest terms.

Write $H=Eu\oplus Ev$ with $h(u,v)=h(v,u)=1$ and $h(u,u)=h(v,v)=0$, and take $Ou\oplus Ov$ as its lattice. The Gram matrix exchanges the coordinates, so pairing with the basis vectors tests whether both coordinates lie in $O$. This proves self-duality. Each standard lattice below is freely generated by the displayed ambient basis and spans its ambient space. For the ambient Hermitian space, use that basis, the standard self-dual lattice and the signature of its displayed Gram matrix. Take any positive modulus $g$.

**The hyperbolic plane.** Use the rank-zero flag, take $z=z'=u-v$, and set each specified lift equal to its terminal vector. Then $h(z,z)=-2$, so $T=2$. The isotropic span is $X=0$ and $X^\perp=H$. The local lattice on $X$ is zero at every prime. The enlarged lattice in the terminal test is the original lattice. If $dz\in Ou\oplus Ov$, its $u$-coordinate gives $d\in O$. This verifies both fixed-convolution conditions. The frame and terminal differences vanish. Taking $U_0=I$ and $P=P^\dagger=0$ gives $N_0=N_1=0$. Both geometric sums have only their constant term, and $n=n^{-1}=I$. Its perpendicular difference is zero and its prefix and basis conditions hold for the empty frame. A nonzero isotropic line in this plane equals its perpendicular. A rank-one flag would force $z\in X$ and fail the terminal test because every $dz$ would lie in the enlarged lattice.

**The four-dimensional hyperbolic lattice.** Take $H_1\perp H_2$ with basis $e_0,f_0,u,v$, the first pair hyperbolic and the second as above. Set $e'_0=e_0$, $X=Ee_0$, $z=u-v$, and $z'=u-v+e_0$. Each specified lift is the corresponding terminal vector. Both terminals pair to zero with $e_0$ and have norm $-2$. Here $X^\perp=Ee_0\oplus H_2$ and its intersection with the lattice is $Oe_0\oplus Ou\oplus Ov$. Adjoining $X$ gives $Ee_0\oplus Ou\oplus Ov$. For either terminal, the $u$-coordinate again forces its scalar into $O$. At every prime the local lattice on $X$ is generated by $e_0$ on both sides, with scale factor $1$. The frame change is zero and the terminal change is $e_0$. The maps $P,P^\dagger$ project onto $Ee_0,Ef_0$ in the displayed coordinates, so they are integral adjoints with isotropic images. Take $U_0=I$. Then $N_0=N_1=0$, the geometric sums are $I$, and $n=I$ has the required lattice, prefix and basis fields. Its terminal difference is $nz-z'=-e_0\in X$.

**A nonzero correction on a four-dimensional block.** Take hyperbolic pairs $e_0,f_0$ and $e_1,f_1$ and adjoin an orthogonal line $Ew$ with $h(w,w)=-1$. Use the standard $O$-lattice in the order $(e_0,e_1,f_0,f_1,w)$. The first four coordinates pair by the exchange matrix and the last is tested with a minus sign, so the lattice is self-dual. Take
$$
(e'_0,e'_1)=(e_0,e_1+b e_0),\qquad z=w,\qquad z'=w+e_0,
$$
with $b=1$ and the specified lifts equal to their respective terminals. The same computation works for every $b\in\mathbb Z$. Here $T=1$, $X=Ee_0+Ee_1$, and $X^\perp=X\oplus Ew$. The inverse change $e_1=e'_1-b e'_0$ shows that both frames generate $Oe_0+Oe_1$. The local scales can all be $1$, including at primes dividing $g$. The enlarged lattice is $X\oplus Ow$ and the $w$-coordinate gives terminal primitivity on both sides. The frame differences are $0,b e_0$ and the terminal difference is $e_0$. The extra line allows a rank-two isotropic flag with terminal primitivity. In the pure four-dimensional space a rank-two isotropic span equals its perpendicular.

The projections $P,P^\dagger$ onto the $e$- and $f$-blocks are integral and adjoint. Take $U_0$ to be the basis change on $X$ and the identity on the other coordinates. Then $N_0 e_1=b e_0$ and $N_1 f_0=b f_1$, with the other basis images zero for the respective map. Indeed the only possible nonzero entry of either $h(N_0 x,y)$ or $h(x,N_1 y)$ in these bases is at $(x,y)=(e_1,f_0)$, where both are $b$. The squares and both mixed products vanish. The matrix calculations are
$$
\begin{aligned}
n&=(I+N_0)(I-N_1)=I+N_0-N_1,\\
n^{-1}&=(I+N_1)(I-N_0)=I+N_1-N_0,\\
n e_1&=e_1+b e_0,\qquad n f_0=f_0-b f_1.
\end{aligned}
$$
The remaining basis vectors are fixed. The cross pairing of $e_1+b e_0$ with $f_0-b f_1$ is $-b+b=0$, the matched pairings stay $1$, same-block pairings stay zero, and the $w$-pairing stays $-1$. The two matrices have integral entries and are inverses, so $n\Lambda=\Lambda$. The difference on $X_1$ is zero and on $X$ and $X^\perp$ it lies in $Ee_0$. This verifies every $\mathrm{NLam}$ field and both frame equations. Again $nz-z'=-e_0$. For $g=2$ and $b=1$ the difference on $e_1$ is nonzero modulo $g\Lambda$ even though both fixed-convolution hypotheses hold.

In each self-dual model the adjoint supply is realized by $B^\dagger=J^{-1}\bar B^{\,t}J$ for the displayed Gram matrix $J$. This has integral entries whenever $B$ does. The projections realize the isotropic-retraction fields at the chosen $X$. The change on $X$ preserves its integral span, so every ambient extension realizes the frame-integrality conclusion there. These are instances at the generic entry of the archived proof, including both lift fields when using the geometric part of the specialized interface. A full $D$ also carries representation-theoretic data and rank restrictions.

#### Definitions and conditional lifting theorem

Let $E$ be a number field with involution, $O=\mathcal O_E$, and $h$ a nondegenerate Hermitian form on a finite-dimensional space $V$, conjugate-linear in its first variable. For a flag of rank $r$, the $e_a$ for $0\le a<r$ are independent and satisfy $h(e_a,e_b)=0$ for all $a,b$. Set $X_j=\operatorname{span}_E\{e_a:a<j\}$, $X=X_r$, and $X^\perp=\{x:h(w,x)=0\text{ for all }w\in X\}$. The terminal vector satisfies $z\in X^\perp$ and $h(z,z)=-T$, and the lattice flag carries another vector $z_t$. The right flag has the same rank and parameter. The right dual is $\Lambda^\vee=\{x:h(l,x)\in O\text{ for all }l\in\Lambda\}$. Unimodularity means $\Lambda^\vee=\Lambda$. An endomorphism is integral on $\Lambda$ if it sends $\Lambda$ into itself. Adjointness means $h(Bx,y)=h(x,B^\dagger y)$. [A2 definitions](../sources/SOURCES.md#chapter-9-the-integral-unitriangular-flag-lift)

`IsLift` requires $z\in\Lambda$ and $z_t=z$. The two clauses of `IsFixedConv` at modulus $g$ are as follows.

1. At each height-one prime $P$ of $O$, there are $c_a\in E^\times$ such that the localization of $\Lambda\cap X$ is generated over $O_P$ by the $c_a e_a$. All $c_a=1$ if $g\in P$. Localization allows denominators outside $P$ in the same ambient space.
2. If $d z$ belongs to $L_{\mathrm{sub}}=((\Lambda\cap X^\perp)+X)\cap X^\perp$, then $d$ is the image of an element of $O$. This is the terminal primitivity test.

`FixedHyp` packages the full lattice property, unimodularity, `IsLift` and `IsFixedConv` on the left. The `IsCMUnram` predicate says that $E$ is totally complex, each complex embedding intertwines the involution with complex conjugation, and for every maximal ideal $P$ there are $\theta,t\in O$ with $t=\bar\theta$ in $E$ and $\theta-t\notin P$. The construction uses three supplied propositions.

- `IntegralAdjointUnimodular` gives an integral adjoint of any integral endomorphism on a unimodular lattice.
- `IsotropicIntegralRetraction` uses `IsCMUnram`, the full lattice property, self-duality and total isotropy of $X$. It gives integral adjoints $P,P^\dagger$ with $P|_X=I|_X$, $P(V)\subset X$, and $h(P^\dagger v,P^\dagger w)=0$ for all $v,w$.
- `UnitriangularFrameIntegral` uses `IsFixedConv` on both flags and the triangular differences. It says every $E$-linear $U_0$ with $U_0e_a=e'_a$ sends $\Lambda\cap X$ into $\Lambda$.

**Conditional theorem (`lift_gen`).** Under these three supplied propositions and `IsCMUnram`, take a full unimodular lattice $\Lambda$, two flags satisfying `IsFixedConv` on this lattice at the same $g$, and $e'_a-e_a\in X_a$ for every $a$. There is one $E$-linear equivalence $n$ such that

- $h(nx,ny)=h(x,y)$ and $n\Lambda=\Lambda$,
- for every $j\ge 0$ and $x\in X_{j+1}$, $nx-x\in X_j$,
- for every $x\in X^\perp$, $nx-x\in X$,
- for every $a$, $ne_a=e'_a$.

The first three items give $n\in\mathrm{NLam}(\Lambda,F)$. In particular $n$ is unipotent, as the construction below shows on the whole space. [Fixed A2 proof](../sources/SOURCES.md#chapter-9-the-integral-unitriangular-flag-lift)

#### Constructing the corrections

**Lemma.** There are integral adjoints $N_0,N_1$ with $N_0(V)\subset X$, $N_0(X_{j+1})\subset X_j$, $N_1|_{X^\perp}=0$, $N_0N_1=0$, and $N_0^{r+1}=N_1^{r+1}=0$.

**Proof.** Extend the map defined by $U_0e_a=e'_a$ on $X$ to $V$. The independent family gives a basis of $X$, and extending that basis to $V$ allows the ambient extension. Lean uses the independent-family representation into finitely supported coefficients and `LinearMap.exists_extend`. Expanding in the $e_a$ shows that $h$ vanishes on $X\times X$. The difference $U_0-I$ takes $X_j$ into $X_{j-1}$, with natural subtraction truncated at zero: each generator $e_a$ with $a<j$ has difference in $X_a\subset X_{j-1}$. At $j=0$ this is the zero subspace.

Take the supplied $P,P^\dagger$ and set $N_0=(U_0-I)P$. It has image in $X$ and restricts there to $U_0-I$. If $l\in\Lambda$, then $Pl\in\Lambda\cap X$, and frame integrality gives $U_0Pl\in\Lambda$. Subtraction gives $N_0l\in\Lambda$. Integral adjointness gives $N_1$ with $h(N_0x,y)=h(x,N_1y)$ and $N_1\Lambda\subset\Lambda$. Hermitian symmetry gives $h(N_1x,y)=h(x,N_0y)$ and $h(P^\dagger x,y)=h(x,Py)$.

For $x\in X^\perp$, $h(w,N_1x)=h(N_0w,x)=0$ for all $w$. Nondegeneracy in the second variable gives $N_1x=0$. In particular $N_1$ kills $X$ and $N_1N_0=0$. The isotropic image of $P^\dagger$ gives $h(w,PP^\dagger y)=h(P^\dagger w,P^\dagger y)=0$ for all $w,y$, so $PP^\dagger=0$. Next
$$
h(w,PN_1 y)=h(P^\dagger w,N_1y)=h(N_0P^\dagger w,y)=0,
$$
because $N_0P^\dagger=(U_0-I)PP^\dagger=0$. Thus $PN_1=0$ and $N_0N_1=0$. Also $h(N_0x,N_0y)=0$ by isotropy of $X$, and $h(N_1x,N_1y)=h(N_0N_1x,y)=0$ by adjointness.

The first application of $N_0$ puts any vector in $X_r$. Each further application lowers the stage by one, so $N_0^{k+1}(V)\subset X_{r-k}$. At $k=r$ this gives $N_0^{r+1}=0$. Repeated adjointness gives $h(N_0^k x,y)=h(x,N_1^k y)$. At $k=r+1$ nondegeneracy gives $N_1^{r+1}=0$. The argument includes the empty frame, where the first image already lies in zero. [A2 `IdLift.lean:18–35,45–149`](../sources/SOURCES.md#chapter-9-the-integral-unitriangular-flag-lift)

#### The unitary map and its inverse

Put $S_i=\sum_{k=0}^r(-N_i)^k$ for $i=0,1$. Multiplying in either order by $I+N_i$ gives $I-(-N_i)^{r+1}=I$. The same formula with the labels exchanged defines the forward map and its inverse:
$$
n=(I+N_0)S_1,\qquad n^{-1}=(I+N_1)S_0.
$$
In the forward-inverse product the middle factors are $S_1(I+N_1)=I$, and in the inverse-forward product they are $S_0(I+N_0)=I$. This gives the linear equivalence. If $N_1x=0$, then $S_1x=x$ and $nx=x+N_0x$.

To prove unitarity put $s=S_1x$, $t=S_1y$. Then $x=(I+N_1)s$, $y=(I+N_1)t$, $nx=(I+N_0)s$, and $ny=(I+N_0)t$. Both $h((I+N_0)s,(I+N_0)t)$ and $h((I+N_1)s,(I+N_1)t)$ expand to
$$
h(s,t)+h(s,N_0t)+h(s,N_1t).
$$
The mixed linear terms exchange by adjointness, and the quadratic terms vanish by the two isotropy identities. This proves $h(nx,ny)=h(x,y)$. Integral endomorphisms are closed under sums, negatives and composition, so both $n$ and $n^{-1}$ send $\Lambda$ into itself. Each $l\in\Lambda$ is the image of $n^{-1}l\in\Lambda$, giving equality.

On $X_{j+1}$ we have $nx-x=N_0x=(U_0-I)x\in X_j$ since $N_1$ kills $X$. On $X^\perp$ the difference is $N_0x\in X$. In particular $ne_a=U_0e_a=e'_a$. These are the lattice isometry, prefix fall, perpendicular field and basis equations of the result. For unipotence write $n-I=N_0+(S_1-I)$ using $N_0N_1=0$. The second summand is a polynomial in $N_1$ with zero constant term. Both mixed products with $N_0$ vanish, and both summands have zero $(r+1)$-st power. Thus $(n-I)^{r+1}=0$. [A2 `IdLift.lean:151–238`](../sources/SOURCES.md#chapter-9-the-integral-unitriangular-flag-lift)

#### What the fixed convolution contributes

The direct supplier `l_frame` uses the local basis equalities in the first clauses of both `IsFixedConv` premises. The triangular differences give equality of each prefix by unitriangular inversion, hence the same intersection lattice on $X$. At a prime $P$, read the $e'_a$-coordinate of $c_a e_a$ in the right frame. Earlier vectors have coordinate zero and $e_a$ has coordinate one, so the coefficient in the scaled right basis is $c_a/c'_a\in O_P$. Thus $c_a e'_a$ lies in the common local lattice. Expand $x\in\Lambda\cap X$ in the scaled left frame locally. The same coefficients express $U_0x$ in the vectors $c_a e'_a$, so it belongs to the intersection lattice locally at every prime. If it missed the intersection lattice globally, the ideal of $d\in O$ with $dU_0x\in\Lambda\cap X$ would be proper. A maximal ideal containing it would contradict membership at that prime. Lean implements the coefficient comparison with an extended coordinate functional and denominators outside $P$.

The clauses $c_a=1$ at primes dividing $g$ and the terminal tests remain part of the two premises. This producer selects the local basis equalities for the integrality step. At primes dividing $g$, both unscaled frames are local bases, and the difference on each basis vector belongs to the earlier local span. A congruence $n\equiv I\bmod g\Lambda$ on the whole lattice is stronger, as the example with $g=2,b=1$ shows.

The isometry also preserves `IsFixedConv` for the transported flag $(ne_a,nz,nz_t)$. It carries the intersection lattice and the enlarged lattice to their counterparts, commutes with localization and carries the local bases with their original scalings. If $z'-z\in X$, then $nz-z'\in X$. The transported and prescribed right flags have the same prefix vectors and enlarged lattice. Their terminal scalar tests agree since that lattice contains all of $X$. The prescribed right lift is given separately in the interface. [A2 `LFrame.lean:13–103` and `IsPrimitiveSub.lean:86–103`](../sources/SOURCES.md#chapter-9-the-integral-unitriangular-flag-lift)

#### The interface and the two identity calls

`UnitriangularFrameLift` specializes to the ambient space, flag rank and product modulus of $D$. It takes `FixedHyp` on the left, `IsLift` and `IsFixedConv` on the right, $e'_a-e_a\in X_a$ and $z'-z\in X$. Its result is $\exists n\in\mathrm{NLam}(\Lambda,F),\ \forall a,\ ne_a=e'_a$. The proof `lift_of_steps` extracts the lattice, unimodularity and left `IsFixedConv` from `FixedHyp`. It passes these, the right `IsFixedConv`, the frame differences and `D.sp.cm.cmUnram` to `lift_gen`. Both `IsLift` inputs and $z'-z\in X$ are retained in the interface and unused in that body. The actual `id_lift` supplies `l_adj`, `l_iso l_adj l_retr l_theta`, and `l_frame` in order. For `l_adj`, the direct lattice check starts with the field adjoint $B^\dagger$ supplied by `ladjOp` and `ladj_adj`. For $l,y\in\Lambda$, the value $h(y,B^\dagger l)=h(By,l)$ lies in $O$ by integrality of $B$ and self-duality. Thus $B^\dagger l$ lies in the dual, which is $\Lambda$. For `l_iso`, take the integral retraction $P_0$ from `l_retr`, its integral adjoint $P_0^\dagger$ from `l_adj` and the integer $\theta$ with $\theta+\bar\theta=1$ from `l_theta`. With $Q=P_0P_0^\dagger$, the pair is $P=P_0-\theta Q$ and $P^\dagger=P_0^\dagger-\bar\theta Q$. Here $Q$ is self-adjoint with image in $X$, and $P_0^\dagger$ kills $X$ by isotropy and nondegeneracy. Thus $P$ still retracts onto $X$, and both maps are integral. For the adjoint image, each of $h(P_0^\dagger x,P_0^\dagger y)$, $h(P_0^\dagger x,Qy)$ and $h(Qx,P_0^\dagger y)$ equals $h(x,Qy)$, using $P_0|_X=I|_X$. The fourth term $h(Qx,Qy)$ is zero. Expansion after the correction multiplies $h(x,Qy)$ by $1-\bar\theta-\theta=0$. The quotient projection for the ordinary integral retraction is read in [§9.4.45](#9445-saturation-and-integral-projection-over-a-dedekind-domain). The Gram-matrix adjoint and trace element have the reading boundaries recorded in the source ledger. The direct local-basis proof of `l_frame` was given above. [A2 `UnitriangularFrameLift.lean:40–44` and `IdLift.lean:244–250`](../sources/SOURCES.md#chapter-9-the-integral-unitriangular-flag-lift)

After §9.4.43 gives $c=1$, `cIdFlag_of_steps` calls the lift on `X.abelian₂ t` with `X.fixed t`, `X.lift' t`, `X.conv' t` and the two plain differences. Extending the terminal orthogonality in the left flag from the basis to its span gives $z\in X^\perp$. The perpendicular field of that same returned $n$ gives $nz-z\in X$. Subtract $z'-z\in X$ to obtain $nz-z'\in X$. The basis equations and this terminal congruence pay the witness in `(X.isId_iff t).2`. The wrapper `cIdFlag_of_tie` sends `id_lift D` through `cIdFlag_of_lift` into this call. The other consumer, `isIdentity_of_equal_flags`, uses `t.lam`, with left fixed data from `Y.rowsOK` and right lift and convolution from `TermDef.PD`. Its call to `id_lift D` gives its own $n$. The same subtraction pays the terminal field, and `TermDef.rep_mk` supplies the representative field. Each existence claim is local to its own term. Within each call the integer $o$ is the earlier scalar witness and $n$ is the lattice automorphism. The identity predicate uses this very $n$ for the basis equations and for equality of the terminal classes modulo $X$. Exact equality $nz=z'$ is a separate condition. [A2 consumers](../sources/SOURCES.md#chapter-9-the-integral-unitriangular-flag-lift)

#### Failure after dropping unimodularity

Keep the rank-two example with $b=1$ and change its input lattice to
$$
\Lambda_b=Oe_0+Oe_1+Of_0+2Of_1+Ow.
$$
It is full, and its dual contains $f_1$ since pairing $f_1$ against the generators is integral. But $f_1\notin\Lambda_b$ because $1/2\notin O$. Keep the ambient standard self-dual lattice as before. For the new input lattice both intersection lattices on $X$, their local frames, the enlarged lattices, the terminal tests and both lifts have the same descriptions as above. The CM condition, both differences and the named conditional supplies still hold. The projections still preserve $\Lambda_b$. The map $N_0$ preserves $\Lambda_b$, while its unique adjoint sends $f_0$ to $f_1$.

Suppose an integral isometry on this lattice realizes the two frame equations. Then $y=nf_0\in\Lambda_b$. Since $ne_0=e_0$ and $ne_1=e_1+e_0$, preservation of the pairings with $f_0$ forces
$$
h(e_0,y)=1,\qquad h(e_1+e_0,y)=0.
$$
The $f_0$- and $f_1$-coordinates of $y$ must be $1$ and $-1$. The latter is excluded by $2O$. This rules out every integral isometry realizing the frame change. The rational matrix computed above is still unitary over $E$.

There is also a failure on the self-dual lattice if the right fixed-convolution condition is dropped. In the same block take $b=1/2$ and $g=2$, keeping the terminals, the original lattice and all other inputs. The triangular frame difference is still in $X_1$. At a prime $P$ over $2$, the right condition would require its unscaled frame to generate the local lattice, but $e_1+\tfrac12e_0$ does not even belong to it. Indeed $1/2\notin O_P$, since a denominator $s\notin P$ with $s/2\in O$ would imply $s\in 2O\subset P$. An automorphism of the original lattice cannot send its vector $e_1$ to $e_1+\tfrac12e_0$. The displayed formula continues to give an $E$-linear isometry at $b=1/2$. [Expository]

**References and reading level.** [Lean, read] The full lift production and final identity applications are read at author-level local R3 in A2, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The hand calculations, premise comparison and textbook derivation are [Expository]. Gan, Gross and Prasad, *Astérisque* 346 (2012), §12, printed pp. 43–45, supplies the Bessel flag context. The deeper supplies named above, upstream term and amplitude data, independent review, pinned Lean replay, fresh axiom output and compilation reachability remain [Open] at their stated boundaries. [Source ledger](../sources/SOURCES.md#chapter-9-the-integral-unitriangular-flag-lift) · [Gan–Gross–Prasad](https://www.numdam.org/item/AST_2012__346__1_0.pdf)

### 9.4.45 Saturation and integral projection over a Dedekind domain

**Motivation.** The flag lift in §9.4.44 starts with an ordinary retraction onto the flag span. If $V$ is the ambient space over a number field $E$ and $\Lambda$ is an $O=\mathcal O_E$-lattice, a retraction chosen over $E$ can have coefficients with denominators on $\Lambda$. The integral problem starts with $N=\Lambda\cap X$ for the $E$-subspace $X$. The right inverse we need is a single $O$-linear map back to $\Lambda$ from $\Lambda/N$. Its existence follows from the projectivity of that quotient.

#### Two integral calculations

**A non-coordinate sublattice over $\mathbb Z$.** Take $V=\mathbb Q^2$, $\Lambda=\mathbb Z^2$ and $X=\mathbb Q(2,3)$. If $(2q,3q)$ has integral coordinates then $q=3q-2q$ is integral. Thus $N=\mathbb Z(2,3)$. Identify $\Lambda/N$ with $\mathbb Z$ via $\pi(x,y)=-3x+2y$. Its kernel is $N$ since $2y=3x$ forces $x=2k$ and $y=3k$, and $\pi(1,2)=1$ gives surjectivity. Take
$$
\begin{aligned}
s(m)&=(m,2m), & \pi s(m)&=m,\\
\rho(x,y)&=(x,y)-s(-3x+2y)\\
&=(4x-2y,6x-3y)=(2x-y)(2,3).
\end{aligned}
$$
The coefficient $2x-y$ is $1$ on $(2,3)$ and $0$ on $(1,2)$. Hence $\rho$ fixes $N$, kills $s(\mathbb Z)$ and satisfies $\rho^2=\rho$. Every vector has the decomposition
$$
(x,y)=(2x-y)(2,3)+(-3x+2y)(1,2).
$$
Equivalently the two columns have determinant $2\cdot2-3\cdot1=1$. Extending this matrix formula to $\mathbb Q^2$ gives a field-linear projection that preserves the original lattice.

**A nonfree quotient over a ring of integers.** Take $t=\sqrt{-5}$, $E=\mathbb Q(t)$, $O=\mathbb Z[t]$, and $b=1+t$. To verify the ring of integers, let $a+ct$ be integral with $a,c\in\mathbb Q$. Its trace $2a$ and norm $a^2+5c^2$ are integers. If $2a=m$, then $5(2c)^2=4(a^2+5c^2)-m^2$ is integral. In lowest terms the squared denominator of $2c$ must divide $5$, so $2c=n\in\mathbb Z$. Now $m^2+5n^2\equiv0\bmod 4$ forces both $m$ and $n$ even. Conversely $t$ is integral, so every element of $\mathbb Z[t]$ is integral. In particular $O$ is a Dedekind domain.

The ideal $I=(2,b)$ is the kernel of the surjection $O\to\mathbb F_2$ sending $t$ to $1$. Indeed an element $a+ct$ is in this kernel exactly when $a-c$ is even, and $a+ct=(a-c)+cb$. The ideal has index $2$. If $I=(d)$ with $d=a+ct\ne0$, the multiplication matrix of $d$ on the $\mathbb Z$-basis $(1,t)$ would give
$$
[O:dO]=\left|\det\begin{pmatrix}a&-5c\\c&a\end{pmatrix}\right|
=a^2+5c^2=2.
$$
This equation has no integer solution. Since $I$ spans a one-dimensional space over $E$, any $O$-basis of $I$ would have one element and would generate a principal ideal. Thus the quotient below has no global $O$-basis.

Use $\Lambda=O^2$, the field-linear row $(2,b):E^2\to E$ and its kernel $X$. The restriction $\pi(x,y)=2x+by$ maps onto $I$ and has kernel $N=\Lambda\cap X$, so it is the quotient map in the identification $\Lambda/N\simeq I$. With $\alpha=(1-t)/2$, we have $2\alpha=1-t$, $b\alpha=3$, and $\alpha I\subset O$. Therefore
$$
s(z)=(-z,\alpha z),\qquad
\pi s(z)=(-2+b\alpha)z=z.
$$
In particular the denominators in the formula for $s$ act integrally on its entire domain $I$. Subtract to obtain
$$
\rho(x,y)=(3x+by,(t-1)x-2y),\qquad
[\rho]=\begin{pmatrix}3&1+t\\t-1&-2\end{pmatrix}.
$$
Here $b(t-1)=-6$, so multiplication by the row $(2,b)$ kills both columns of $[\rho]$. If $\pi(x,y)=0$ then $\rho(x,y)=(x,y)$. Squaring the matrix gives the same matrix because the diagonal entries of the square are $9-6=3$ and $4-6=-2$, and both off-diagonal entries acquire the factor $3-2=1$. More explicitly $\ker\pi$ consists of $(-by/2,y)$ with $y\in I$. In fact for $y=a+ct$, $by=(a-5c)+(a+c)t$ belongs to $2O$ exactly when $a\equiv c\bmod 2$. The same integral matrix for $\rho$ acts on $E^2$ as a projection onto $X$.

Each localization of $I$ at a maximal ideal is free of rank one, and its section can be seen in coordinates. If $\mathfrak p\ne I$, then $2\notin\mathfrak p$: any maximal ideal containing $2$ also contains $b$ because $b^2=2(t-2)$. Thus $I_{\mathfrak p}=O_{\mathfrak p}$ and $z\mapsto(z/2,0)$ is a local section. At $I$ the element $3$ is a unit of $O_I$, and $2=b(1-t)/3$ gives $I_I=bO_I$. There the map $z\mapsto(0,z/b)$ is a local section. The global $s$ above already gives a direct-summand realization of $I$ in $O^2$, with the complementary summand $N$. These local sections exhibit local freeness, and the index computation rules out a global basis for $I$. [Expository]

#### Definitions and conditional theorem

Let $R$ be a domain and $\pi:L\to L/N$ the quotient by a submodule $N$. We call $N$ **saturated in $L$** when $r\ell\in N$ with $r\in R\setminus\{0\}$ and $\ell\in L$ implies $\ell\in N$. To see the equivalence with torsion-freeness of $L/N$, note that the equation $r[\ell]=0$ is precisely $r\ell\in N$, and every quotient element is some $[\ell]$. A module is finitely presented if it is the quotient of a finite free module by a finitely generated relation submodule. Flatness means that tensoring with the module preserves injections and hence preserves exact sequences. A retraction onto $N$ can be written as an endomorphism of $L$ with image in $N$ and restriction $\operatorname{id}_N$. Such an endomorphism is a projection since applying it to its own image fixes it.

**Theorem (projection from a saturated quotient).** Let $R$ be a Dedekind domain, $L$ a finitely generated $R$-module and $N$ a saturated submodule. Then $Q=L/N$ is finitely presented and projective. The quotient map $\pi:L\to Q$ has an $R$-linear right inverse $s:Q\to L$. The map $\rho=\operatorname{id}_L-s\pi$ projects onto $N$ with kernel $s(Q)$, and $L=N\oplus s(Q)$. Conversely, if $L$ is torsion-free, the existence of a retraction onto $N$ implies saturation.

In the A2 application, $E$ is a number field, $R=O=\mathcal O_E$, $L=\Lambda$ is a finitely generated $O$-submodule of an $E$-vector space $V$ with the compatible scalar action, and $X$ is an $E$-linear subspace. Then $N=\Lambda\cap X$ is saturated and the projection satisfies
$$
\rho(\Lambda)\subseteq\Lambda\cap X,\qquad
\rho|_{\Lambda\cap X}=\operatorname{id}_{\Lambda\cap X}.
$$
When $\Lambda$ spans $V$ over $E$, the previously established §9.4.44 retraction supply extends this same $\rho$ to an $E$-linear retraction onto $X$ that preserves $\Lambda$. [A2 retraction and pinned Mathlib](../sources/SOURCES.md#chapter-9-saturation-and-integral-projection)

#### Proof of the theorem

**The intersection and finite presentation.** In A2, `lretr_rho` defines $N$ by taking the inverse image along the inclusion $\Lambda\hookrightarrow V$ of $X$ with scalars restricted to $O$. If $0\ne r\in O$ and $r\ell\in N$, its image in $V$ lies in $X$. Multiplication by the inverse of the image of $r$ in $E$ gives $\ell\in X$, and $\ell$ already belongs to $\Lambda$. In the quotient proof, Lean represents an element by $\ell$ using `N.mkQ_surjective`, moves $r$ through the quotient map, and uses `Submodule.Quotient.mk_eq_zero` before and after applying `lretr_mem`. The branch $r=0$ is the other disjunct in `Module.IsTorsionFree.of_smul_eq_zero`. This uses only the compatible scalar action and the subspace property of $X$. [A2 `LretrCancel.lean:25–45`](../sources/SOURCES.md#chapter-9-saturation-and-integral-projection)

At line 35, `Module.Finite.iff_fg` turns the hypothesis $\Lambda.\mathrm{FG}$ into finiteness of $\Lambda$ as an $O$-module. The quotient instance uses the images of a finite generating set, so $Q$ is finite. For a number field the integer-ring instance supplies `IsDedekindDomain O` by the integral-closure theorem for the finite separable extension $E/\mathbb Q$ with $\mathbb Q=\operatorname{Frac}(\mathbb Z)$. Its three ingredients are Noetherianity of the integral closure, dimension at most one by integrality, and integral closedness by transitivity of integrality. In particular $O$ is Noetherian. For any finite module $Q$ over a Noetherian ring, choose a finite generating set, let $F$ be free on it, and write $q:F\twoheadrightarrow Q$ for the generator map. The submodule $K=\ker q$ is finitely generated since $F$ is finite free over a Noetherian ring. This is the body of `Module.finitePresentation_of_finite` used at `LretrCancel.lean:46`. The body of `Module.FinitePresentation.exists_fin` reindexes these generators by a finite ordinal and identifies $Q$ with $F/K$ by the quotient-by-kernel isomorphism. The finite-presentation step uses Noetherianity and finiteness of $Q$ independently of its torsion-freeness. [Pinned finite presentation](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/FinitePresentation.lean#L63-L121) · [Sutherland, MIT 18.785, Fall 2019, Lecture 5, printed pp. 6–7](https://math.mit.edu/classes/18.785/2019fa/LectureNotes5.pdf)

**Lemma (the Dedekind Flat instance).** Every torsion-free module $M$ over a Dedekind domain $R$ is flat.

For each maximal ideal $\mathfrak m$, $R_{\mathfrak m}$ is a valuation domain. In the nonfield Dedekind case it is a discrete valuation ring. The field case has a valuation domain as well. For torsion-freeness after localization, suppose a nonzero fraction $a/u$ kills $m/v$. Then some $w\notin\mathfrak m$ has $wam=0$ in $M$. Since $wa\ne0$, we get $m=0$. Every finitely generated ideal $J$ of a valuation domain is principal, since two principal ideals are comparable and a finite sum of them is the largest one. If $J=(d)$ with $d\ne0$, under $R_{\mathfrak m}\simeq J$ the tensor multiplication map $J\otimes_{R_{\mathfrak m}}M_{\mathfrak m}\to M_{\mathfrak m}$ is multiplication by $d$. It is injective by torsion-freeness, and the zero ideal has zero source. This pays the finitely generated ideal criterion for flatness. Flatness descends here by [testing the same tensor map at all maximal ideals](09-maximal-localization-detection.md#ch09-maximal-localization-detection). For every injection $A\hookrightarrow B$, the kernel after tensoring with $M$ has zero localization at every maximal ideal, because localization is exact and commutes with tensor products. A nonzero kernel element would have a proper annihilator contained in some maximal ideal, at which it would survive. Thus the tensor map is injective.

This is the Flat instance inferred at `LretrCancel.lean:47`. The pinned proof uses `flat_iff_torsion_eq_bot_of_isBezout` for the principal ideal argument. Its local wrapper uses `flat_of_localized_maximal` and `flat_iff_of_isLocalization` to compare flatness over the two scalar rings. It then infers localized torsion-freeness, the valuation-ring instances and the resulting Bézout instances. The direct dependencies are the Dedekind localization supply in `DedekindDomain/Dvr.lean:80–137`, the local Dedekind principal ideal supply in `DiscreteValuationRing/TFAE.lean:260–262`, the localization comparison in `Flat/Localization.lean:37–78`, and `IsLocalizedModule.isTorsionFree` in `Algebra/Module/LocalizedModule/Basic.lean:1437–1459`. The source ledger names the tensor ideal criterion and localization exactness inputs. The Flat instance itself uses no finite-generation hypothesis. [Pinned `Flat/TorsionFree.lean:91–145`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/TorsionFree.lean#L91-L145) [Local Dedekind classification, including the field case](13-local-dedekind-dvr-classification.md#ch13-local-dedekind-dvr-classification)

**Lemma (factoring through a finite free module).** For a flat $R$-module $M$, a map $h:P\to M$ from a finitely presented module factors as $P\xrightarrow{i}G\xrightarrow{p}M$ with $G$ finite free. Here $R$ can be any commutative ring.

First consider $x:F\to M$ with $F$ finite free and one relation vector $f=\sum_j r_j e_j$ satisfying $x(f)=0$. The equational criterion gives a factorization $x=yb$ through a finite free module such that $b(f)=0$. To see the required direction of the criterion, let $u:F\to R$ send $e_j$ to $r_j$. By flatness the tuple $(x(e_j))_j$, viewed in $F\otimes_R M$, comes from $\ker u\otimes_R M$, because its image under $u\otimes 1$ is zero. Write a preimage as a finite sum $\sum_k v_k\otimes m_k$ where $v_k=\sum_j a_{jk}e_j\in\ker u$. Then
$$
x(e_j)=\sum_k a_{jk}m_k,\qquad
\sum_j r_j a_{jk}=0\quad\text{for each }k.
$$
On the auxiliary free module with basis $(g_k)_k$, put $b(e_j)=\sum_k a_{jk}g_k$ and $y(g_k)=m_k$. These are the equations $x=yb$ and $b(f)=0$. In the pin, the corresponding finite-coordinate statements lie in `tfae_equational_criterion`, `iff_forall_exists_factorization` and `exists_factorization_of_apply_eq_zero_of_free`. The tensor vanishing result used by Lean at `LinearAlgebra/TensorProduct/Vanishing.lean:249–257` is proved from the free presentation and the actual tensor quotient in [§9.4.46](#9446-how-a-tensor-zero-gives-finite-coefficient-relations). The tensor argument above gives the forward direction needed here. [Pinned equations and single-relation body](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L104-L227)

Now take the presentation $q:F\twoheadrightarrow P$ with finitely generated kernel $K$, and $x=hq$. Apply the one-relation factorization to $x$ and the first generator $f_1$ of $K$. If $x=y_1b_1$, then $y_1(b_1 f_2)=x(f_2)=0$, so one can apply it next to $y_1$ and $b_1 f_2$. The new composite of the two intermediate maps kills $f_2$ and still kills $f_1$. At each step the current image of the next relation is killed by the current map to $M$, and composing with the next intermediate map preserves the vanishing already obtained. With no relations the identity on $F$ suffices. After the finite list this yields $x=yb$ with $K\subseteq\ker b$. The pinned auxiliary proof uses induction on finitely generated submodules: kill a singleton, and for a sum first kill one submodule, then pass the other through the new map. Since $b$ vanishes on $K$, it descends to $i:P\to G$ with $iq=b$. Hence $yiq=x=hq$, and surjectivity of $q$ gives $yi=h$. This is the quotient descent by `K.liftQ` in the production body. [Pinned `EquationalCriterion.lean:229–281`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L229-L281)

**Producing projectivity.** Apply the lemma with $P=M=Q$ and $h=\operatorname{id}_Q$. This gives maps $i:Q\to G$ and $p:G\to Q$ with $pi=\operatorname{id}_Q$. These are exactly the inputs to `Projective.of_split` at the end of `Module.Flat.projective_of_finitePresentation`. The pinned definition of projective uses the free module $R^{(Q)}$ on the underlying set of $Q$ and the evaluation $\epsilon([v])=v$ on its free generators. Because $G$ is free, choose a linear lift $g:G\to R^{(Q)}$ of $p$ along $\epsilon$. In coordinates it sends each basis vector $e$ of $G$ to the free generator indexed by $p(e)$. The composite $\sigma=gi$ satisfies $\epsilon\sigma=pi=\operatorname{id}_Q$, giving the required projectivity witness. In the source, `Projective.of_free` obtains projectivity from the basis of $G$, and `Projective.of_split` uses the lifting property on $G$ to obtain this $g$. This argument proves that a finite torsion-free module over a Dedekind domain is projective by constructing the witness. [Pinned `EquationalCriterion.lean:286–289`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L286-L289) · [Pinned `Projective.lean:65–73,151–171`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/Projective.lean#L151-L171)

**Producing the section and the projection.** At `LretrCancel.lean:48`, `Module.projective_lifting_property` receives $\pi=\texttt{N.mkQ}$ as the surjection, $g=\operatorname{id}_Q$ as the prescribed map, and `N.mkQ_surjective` as the proof of surjectivity. The free-evaluation lifting construction of §13.4.6.1.2 specializes here as follows. Choose one representative $\ell_v\in L$ of each $v\in Q$, and let $\phi:R^{(Q)}\to L$ send the free generator indexed by $v$ to $\ell_v$. Lean uses `Function.surjInv` for these representatives and `Finsupp.linearCombination` for $\phi$. On every generator $\pi\phi=\epsilon$, hence on the entire free module. Composing with the projectivity witness gives one $R$-linear $s=\phi\sigma:Q\to L$ with $\pi s=\operatorname{id}_Q$. The linearity comes from the two linear maps in the composition, even though the individual representatives are chosen by a function. [§13.4.6.1.2](13-greens-theorem-and-the-literature-layer.md#134612-linear-extensions-right-inverses-and-hom-fibers) · [Pinned `Projective.lean:90–109`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/Projective.lean#L90-L109)

Lean defines $\rho=\operatorname{id}_L-s\pi$ at line 49. For each $\ell$,
$$
\pi(\rho\ell)=\pi(\ell)-(\pi s)(\pi\ell)=0.
$$
Thus $\rho\ell\in N$. For $\ell\in N$ the quotient value vanishes, so $\rho\ell=\ell$. These are the two returned fields of `lretr_rho`, and they imply $\rho^2=\rho$. The identity $\ell=\rho\ell+s(\pi\ell)$ and the equality $\pi s=\operatorname{id}_Q$ give the direct sum. If $s(v)\in N$ then $v=\pi s(v)=0$. Also $\rho s=0$ and $\rho\ell=0$ implies $\ell=s(\pi\ell)$. This proves the kernel claim. For the converse, if an $R$-linear retraction $\rho$ exists and $r\ell\in N$ with $r\ne0$, then $r(\ell-\rho\ell)=r\ell-\rho(r\ell)=0$. In torsion-free $L$ this gives $\ell=\rho\ell\in N$. [A2 `LretrCancel.lean:46–56`](../sources/SOURCES.md#chapter-9-saturation-and-integral-projection)

#### Boundary and the Hermitian consumer

**Deleting saturation.** Keep the Dedekind ring $\mathbb Z$ and the finite free ambient module $\mathbb Z$, and take $N=2\mathbb Z$. The quotient is finitely presented, with presentation given by multiplication by $2$, and the nonzero class of $1$ is killed by $2$. If $\pi:\mathbb Z\to\mathbb Z/2$ had a linear right inverse $s$, then $2s([1])=s(0)=0$, so $s([1])=0$ and $\pi s([1])\ne[1]$. Equivalently a linear retraction with image in $2\mathbb Z$ would have $\rho(1)=2k$ and $\rho(2)=4k$, whereas fixing $2$ requires $\rho(2)=2$. This deletes saturation in the module theorem. Inside $\mathbb Q$ the span of $2\mathbb Z$ is $\mathbb Q$ and the intersection with $\mathbb Z$ is all of $\mathbb Z$. The example therefore illustrates why the intersection with a field subspace supplies the saturation automatically. [Expository]

**The same integral retraction in A2.** In `LretrCancel.lean:60–67`, `l_retr` takes the $\rho$ just produced and constructs the ambient map $P$ on a field basis drawn from $\Lambda$. The already established denominator argument `lretr_den`, via `Bl.general_b_fact_right_alt_form.goal1`, and scalar cancellation show $P|_\Lambda=\rho$ at lines 94–100. Lines 101–116 return $P|_X=\operatorname{id}_X$, $P(V)\subseteq X$ and $P(\Lambda)\subseteq\Lambda$, precisely the three fields of `IntegralRetraction` in `IdLiftDef.lean:19–21`. The spanning condition is used in this extension. The construction of $\rho$ uses only finite generation of the original module and saturation of the intersection. [A2 retraction interface](../sources/SOURCES.md#chapter-9-saturation-and-integral-projection)

The input `h2` of `l_iso` is that same `IntegralRetraction`. The call `l_iso l_adj l_retr l_theta` in `IdLift.lean:249–250` turns it into the isotropic retraction supply alongside the adjoint and trace data. [§9.4.44](#9444-lifting-a-unitriangular-flag-change-in-the-same-hermitian-lattice) proves the ensuing flag lift and the two identity uses. The first call, `cIdFlag_of_steps`, uses `X.abelian₂ t`; the second, `isIdentity_of_equal_flags`, uses `t.lam`. Each consumes the output of its own flag lift for both the basis equations and terminal congruence. The two module calculations above instantiate `lretr_rho` at its module-level hypotheses. The Hermitian and term hypotheses enter through the existing consumer interfaces. [A2 consumer chain](../sources/SOURCES.md#chapter-9-saturation-and-integral-projection)

**Reading level.** [Lean, read] The local production reading covers the displayed Dedekind Flat instance, finite presentation, finite-relation factorization, projectivity and the lifting call, at A2 SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`, Lean `v4.33.1`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The proofs in module notation, computations and boundary example are [Expository]. The source ledger names the deeper localization, tensor and integral-closure inputs. Independent review of this new section, a fixed-toolchain kernel replay, fresh axioms and compiled reachability are [Open]. [Source ledger](../sources/SOURCES.md#chapter-9-saturation-and-integral-projection)

### 9.4.46 How a tensor zero gives finite coefficient relations

The finite-free factorization in [§9.4.45](#9445-saturation-and-integral-projection-over-a-dedekind-domain) starts with one module relation. It needs coefficients that satisfy the relation already over the scalar ring, so that a map into a free module can kill the relation. The pinned proof obtains those coefficients from a zero in a tensor product. The presentation to use is the free module on the **listed left factors**. Its relations provide the columns of the matrix. Throughout this section, all modules are over a commutative ring $R$ and all tensor products are over $R$. [Pinned entry point](../sources/SOURCES.md#chapter-9-tensor-zeros-and-finite-coefficient-relations)

#### Two calculations

**An integer relation.** Take both tensor factors to be $\mathbb Z$, with left tuple $(6,10,15)$ and right tuple $(-25,6,6)$. Multiplication identifies $\mathbb Z\otimes\mathbb Z$ with $\mathbb Z$, and $-150+60+90=0$. The left tuple generates $\mathbb Z$ since $6+10-15=1$. The free presentation sends $(a,b,c)$ to $6a+10b+15c$. In its kernel, reduction modulo $2$ gives $c=2t$ and reduction modulo $3$ gives $b=3s$. Substitution gives $a=-5s-5t$. Conversely all such triples are in the kernel. Thus its two basis columns and a right-hand vector are
$$
A=\begin{pmatrix}-5&-5\\3&0\\0&2\end{pmatrix},
\qquad y=\begin{pmatrix}2\\3\end{pmatrix},
\qquad Ay=\begin{pmatrix}-25\\6\\6\end{pmatrix},
\qquad (6,10,15)A=(-30+30,-30+30)=(0,0).
$$
In free coordinates, the lift of the tensor sum is the sum of the first kernel column tensored with $2$ and the second with $3$. The two integers $2,3$ also generate the right module. Their role in the construction is to express this particular tuple. [Expository]

**A tensor zero over $\mathbb Z/4$ with torsion.** Put $R=\mathbb Z/4$, $C=R/(2)$, and $M=N=R\oplus C$. Write bars for classes in $C$. Let
$$
m_1=(1,\bar0),\quad m_2=(1,\bar1),\quad m_3=(0,\bar1),\qquad
n_1=(-1,\bar1),\quad n_2=(1,\bar1),\quad n_3=(1,\bar1).
$$
The pair $m_1,m_3$ generates $M$. Since $m_2=m_1+m_3$, the tensor sum is
$$
m_1\otimes(n_1+n_2)+m_3\otimes(n_2+n_3)
=m_3\otimes(2,\bar0)=(2m_3)\otimes(1,\bar0)=0.
$$
The intermediate right factor $(2,\bar0)$ is nonzero. The presentation map is $(a,b,c)\mapsto(a+b,\overline{b+c})$. Its kernel consists of the triples $(-b,b,-b+2t)$ with $b,t\in R$. Indeed $a+b=0$ and $b+c\in 2R$ are exactly its two equations. Choose
$$
A=\begin{pmatrix}-1&0\\1&0\\-1&2\end{pmatrix},
\qquad y_1=(1,\bar1),\qquad y_2=(1,\bar0).
$$
The rows give $-y_1=(-1,\bar1)$, $y_1=(1,\bar1)$ and $-y_1+2y_2=(1,\bar1)$. The columns give $-m_1+m_2-m_3=0$ and $2m_3=0$. Thus the free-coordinate tensor lift is the image of $(-1,1,-1)\otimes y_1+(0,0,2)\otimes y_2$ from the presentation kernel. The second column is essential for this calculation: every multiple of the first column contributes opposite entries in positions $2,3$, while $n_2+n_3=(2,\bar0)$. Also $y_1-y_2=(0,\bar1)$, so these two chosen right factors generate $N$. For a proper generated submodule with the tensor-injectivity hypothesis, embed this $M$ as the first summand of $M\oplus R$ and use the same list there. The projection onto $M$ gives a left inverse after tensoring, and the calculation uses the same two columns. [Expository]

#### Definition and the vanishing theorem

Let $(m_i)_{i\in I}$ in $M$ and $(n_i)_{i\in I}$ in $N$ be indexed by a finite set $I$. Call the **expression** $\sum_i m_i\otimes n_i$ trivially vanishing if there exist a finite index set $J$, elements $y_j\in N$ and coefficients $a_{ij}\in R$ with
$$
 n_i=\sum_{j\in J}a_{ij}y_j\quad(i\in I),
 \qquad
 \sum_{i\in I}a_{ij}m_i=0\quad(j\in J).
$$
Mathlib's [Lean, read] $\texttt{VanishesTrivially}$ takes $J$ to be $\operatorname{Fin}(k)$ for some $k\ge 0$. A finite set of witness pairs can be enumerated to use that type. A common reindexing of both original tuples carries the same rows and preserves each column sum. This is a predicate on the given expression, with its ordered choice of left and right factors. The $y_j$ need only express the $n_i$. [Pinned `Vanishing.lean:69–97`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/TensorProduct/Vanishing.lean#L69-L97)

**Theorem (tensor vanishing).** A trivially vanishing expression gives zero in $M\otimes N$. Conversely, put $S=\sum_i Rm_i\subseteq M$. If $S\otimes N\to M\otimes N$ induced by inclusion is injective, then any zero expression with these left factors vanishes trivially. In particular, the equivalence holds when the $m_i$ generate $M$, for every $N$. Moreover, for fixed $M,N$, the following are equivalent.

1. For every finite pair of tuples in $M,N$, zero implies trivial vanishing.
2. For every submodule $U\subseteq M$, the inclusion induces an injection $U\otimes N\to M\otimes N$.
3. This injection holds for every finitely generated submodule $U\subseteq M$.

The pinned universal statements enumerate the tuples by $\operatorname{Fin}(\ell)$ for every $\ell\ge 0$. [Pinned `Vanishing.lean:107–279`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/TensorProduct/Vanishing.lean#L107-L279)

#### Proof from the free presentation

**From columns to zero.** Substitute the equations for the $n_i$, interchange the finite sums and move each scalar across its tensor:
$$
\sum_i m_i\otimes n_i=\sum_j\left(\sum_i a_{ij}m_i\right)\otimes y_j=0.
$$

**The quotient behind right exactness.** Let $G:F\twoheadrightarrow M$ be any surjective linear map, $K=\ker G$ and $u:K\hookrightarrow F$. Set $D=\operatorname{im}(u\otimes 1_N)\subseteq F\otimes N$. Then
$$
(F\otimes N)/D \ \simeq\ M\otimes N,\qquad
[f\otimes n]\longmapsto G(f)\otimes n.
$$
To construct the inverse choose a lift $\widetilde m$ in $F$ of each $m\in M$, and send $(m,n)$ to $[\widetilde m\otimes n]$. Changing the lift changes the representative by $u(k)\otimes n$ for $k\in K$, hence preserves its class. For additivity in $m$, the lift of $m+m'$ differs from $\widetilde m+\widetilde m'$ by an element of $K$. For scalar multiplication, the lift of $rm$ differs from $r\widetilde m$ by an element of $K$. Linearity in $n$ follows from the tensor rules in $F\otimes N$. This defines a map from $M\otimes N$ by the universal property. Both composites fix the classes of elementary tensors on their respective sides. In particular, the preimage of zero under $G\otimes 1_N$ consists exactly of tensors whose class modulo $D$ is zero, that is, the elements of $D$. The choice of representatives supplies this quotient inverse. Right exactness asserts equality of an image and a kernel here, with no injectivity required of $u\otimes 1_N$. In Lean, the call is the root `rTensor_exact`. Its proof interchanges the tensor factors and invokes `lTensor_exact`, whose quotient inverse is constructed on chosen lifts as above. The same orientation as the displayed quotient appears in `rTensor.equiv`. [Pinned `RightExactness.lean:172–177,200–300,308–403`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/TensorProduct/RightExactness.lean#L172-L403)

**From the quotient to coefficients.** First suppose the $m_i$ generate $M$. Set $F=R^{(I)}$ with coordinate vectors $e_i$ and let $G(e_i)=m_i$. The generation hypothesis gives $G(F)=M$. Its kernel is the submodule of all finitely supported tuples $(c_i)$ with $\sum_i c_i m_i=0$. It may have infinitely many relations and the theorem makes no finite-generation assumption on this kernel. In $F\otimes N$ put $\widehat z=\sum_i e_i\otimes n_i$. The given tensor zero is the image of $\widehat z$ under $G\otimes 1_N$. Hence $\widehat z\in D$ by the quotient argument.

Take a preimage in $K\otimes N$ and express it as $\sum_{j\in J} k_j\otimes y_j$ with $J$ finite. Every tensor admits such an expression, since the tensor product is generated by elementary tensors and a scalar multiplier on an elementary tensor can be absorbed into a factor. In the pin, `exists_finsupp_left` builds the expression by tensor induction, adding right coefficients when a left factor repeats, and `exists_finset` takes the graph on the finite support. This finiteness controls the number of columns. Each $k_j$ is itself a finitely supported basis expansion. Set $a_{ij}=k_j(i)$, the $i$-th coefficient of that expansion. The map $F\otimes N\to N^{(I)}$ takes $f\otimes n$ to $(f(i)n)_i$. Its inverse takes a finitely supported tuple $(v_i)$ to $\sum_i e_i\otimes v_i$, with the composites checked on elementary tensors and coordinate vectors. Applied to $\widehat z=\sum_j u(k_j)\otimes y_j$, the $i$-th coordinate gives $n_i=\sum_j a_{ij}y_j$. Membership $k_j\in K$ gives $\sum_i a_{ij}m_i=0$ for every column. This is how the Lean proof uses `finsuppScalarLeft` and then checks `mem_ker`. Both the list of columns and each column's coordinates have finite support. Empty sums give zero throughout. [Pinned `Vanishing.lean:120–182`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/TensorProduct/Vanishing.lean#L120-L182) · [`Finiteness.lean:67–98`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/TensorProduct/Finiteness.lean#L67-L98) · [`DirectSum/Finsupp.lean:138–163`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/DirectSum/Finsupp.lean#L138-L163)

**The generated submodule.** Regard the same $m_i$ as elements of $S$. They generate $S$ by construction. The tensor in $S\otimes N$ maps to the given zero, so injectivity of $S\otimes N\to M\otimes N$ makes it zero in $S\otimes N$. Apply the generating case with codomain $S$. The ordinary inclusion carries the column equations into $M$. Lean transports the column predicate by injectivity of the ordinary inclusion, which identifies its zero test with the one in $M$. In fact, for this fixed expression the existence of a matrix is equivalent, without further hypotheses, to vanishing in $S\otimes N$. Tensor injectivity is what lets the ambient zero imply that source zero. [Pinned `Vanishing.lean:191–221`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/TensorProduct/Vanishing.lean#L191-L221)

**The universal equivalences.** Assume condition 1. For any $U\subseteq M$, take an element $x\in U\otimes N$ that maps to zero. Write it as a finite sum $\sum_i u_i\otimes n_i$ and enumerate the pairs. Condition 1 gives a matrix for the ambient zero. Its column equations hold also in $U$, by injectivity of the ordinary inclusion $U\hookrightarrow M$. The first part of the proof now shows $x=0$ in $U\otimes N$. This proves condition 2. Condition 2 implies condition 3 by restriction. Under condition 3, any finite tuple spans a finitely generated $S$, so the preceding generated-submodule proof gives condition 1. This establishes all implications with $M,N$ fixed, including passage from the finitely generated submodule test to the unrestricted one. [Pinned `Vanishing.lean:227–279`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/TensorProduct/Vanishing.lean#L227-L279)

#### The scalar equation and its original consumer

Take the left module to be the regular module $R$ and the right module to be a module $P$. The linear isomorphism $\operatorname{lid}:R\otimes P\to P$ sends $f\otimes x$ to $fx$ and has inverse $x\mapsto 1\otimes x$. Thus the tensor zero is exactly $\sum_i f_i x_i=0$. The columns in `VanishesTrivially` satisfy $\sum_i a_{ij}f_i=0$, which by commutativity is $\sum_i f_i a_{ij}=0$. Together with $x_i=\sum_j a_{ij}y_j$, this is the original `Module.IsTrivialRelation`, with the same witnesses. Submodules of $R$ are ideals, so `forall_vanishesTrivially_iff_forall_rTensor_injective` at `EquationalCriterion.lean:127` identifies the universal tensor condition with injectivity on all ideal inclusions. Line 129 applies $\operatorname{lid}$ and the predicate comparison. Line 126 uses the ideal test for flatness. [Pinned `EquationalCriterion.lean:67–97,117–129`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L67-L129)

For completeness, the ideal test has an elementary proof independent of the equation criterion. Define flatness by preservation of injective linear maps under $-\otimes P$. Flatness gives the ideal test. Conversely assume it for every ideal. By induction on $d$, all inclusions $U\subseteq R^d$ stay injective. In the induction step project onto the last coordinate, with image ideal $J$ of $U$ and kernel $V=U\cap R^{d-1}$. An element of $U\otimes P$ dying in $R^d\otimes P$ has image zero in $J\otimes P$ by the ideal test. It therefore comes from $V\otimes P$ by the quotient argument. That preimage dies in $R^{d-1}\otimes P$ because $R^{d-1}\hookrightarrow R^d$ is split. By induction the preimage is zero. The base $d=0$ has zero source. In a free module $F$ of any rank, express a tensor in $U\otimes P$ as a finite sum and enclose its finitely supported left factors in a finite coordinate summand $F_0$. Its lifted expression in $(U\cap F_0)\otimes P$ dies in $F_0\otimes P$ by split injectivity, and the finite-rank result makes it zero. Finally for $U\subseteq M$ choose a free surjection $F\twoheadrightarrow M$ with kernel $K$ and inverse image $V$ of $U$. Lift a kernel element from $U\otimes P$ to $V\otimes P$ using surjectivity on elementary tensors. Its image in $F\otimes P$ comes from $K\otimes P$. Subtract that same contribution in $V\otimes P$, using $K\subseteq V$. The adjusted lift dies in $F\otimes P$, hence is zero by the free case. It still maps to the original element, which must be zero. An arbitrary injection identifies its source with a submodule by an isomorphism. This gives the ideal test. The pinned ideal-test call uses the [character-module proof in §9.4.47](#flatness-and-character-extension). [Pinned `Flat/Tensor.lean:41–70`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/Tensor.lean#L41-L70)

It follows that $P$ is flat exactly when **every** finite scalar relation in $P$ is trivial. The finite-free form used in §9.4.45 takes $x:R^{(I)}\to P$ and $f=\sum_i f_i e_i$ with $x(f)=0$. For the equation just proved use $x_i=x(e_i)$. On the auxiliary free module with basis $g_j$, send $e_i$ to $\sum_j a_{ij}g_j$ by $b$ and send $g_j$ to $y_j$ by $y$. The row equations give $yb=x$ on the basis and the column equations give $b(f)=0$. Conversely, the coordinates of $b(e_i)$ and the values $y(g_j)$ for any such factorization give the two sets of equations. The pinned proof packages these two constructions at lines 130–164 and uses that equivalence on a chosen finite basis at lines 221–227. [Pinned `EquationalCriterion.lean:130–227`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L130-L227)

In A2, the target $P$ at the downstream call is the same $\mathcal O_E$-module $Q=\Lambda/N_{\Lambda}$, where $N_{\Lambda}=\Lambda\cap X$ is the comap named `N` in `lretr_rho`. The finite presentation at `LretrCancel.lean:46` and the previously supplied Dedekind Flat instance allow `Module.Flat.projective_of_finitePresentation` at line 47. Inside that theorem, the single-relation factorization just explained feeds the already established finite-relation induction and quotient descent for the identity of $Q$. At line 48, the lift is along the same $\pi=\texttt{N.mkQ}$, with $\pi s=\operatorname{id}_Q$. The projection returned at lines 49–56 goes through `l_retr`, the call `l_iso l_adj l_retr l_theta`, and `id_lift`. The first downstream identity route takes the lift for `X.abelian₂ t` at `UnitriangularFrameLift.lean:89–101`. The second takes its own lift for `t.lam` at `IsIdentityOfEqualFlags.lean:56–69`. Each uses its lift for both the frame equations and the terminal congruence, as established in §9.4.44. [§9.4.45](#9445-saturation-and-integral-projection-over-a-dedekind-domain) · [§9.4.44](#9444-lifting-a-unitriangular-flag-change-in-the-same-hermitian-lattice) · [A2 calls](../sources/SOURCES.md#chapter-9-saturation-and-integral-projection)

#### What the injectivity hypothesis buys

Keep $R=M=\mathbb Z$ and take $N=\mathbb Z/2$, $m_1=2$, $n_1=\bar1$. The expression $2\otimes\bar1=1\otimes 2\bar1=0$ in $M\otimes N$. In the generated submodule $S=2\mathbb Z$, the same elementary tensor maps to $\bar1$ under the isomorphism $S\otimes N\to N$ induced by $2z\mapsto z$. Thus the inclusion $S\otimes N\to M\otimes N$ has a nonzero kernel. Any proposed matrix for the original expression has one row, and every column must satisfy $2a_{1j}=0$ in $\mathbb Z$. All its entries are zero, so the row cannot produce $\bar1$. Here $m_1$ generates $S$ and the tensor in $S\otimes N$ is nonzero. The fixed ambient $M$ supplies the zero, while $m_1$ spans only the proper submodule $S$ in that ambient. [Expository]

The pinned production bodies and their direct quotient and coordinate supplies are [Lean, read]. The proofs in module notation, the elementary ideal-test proof and the three calculations are [Expository]. The source ledger records the remaining named library inputs and the scope of the existing A2 reading. Independent review of this increment and fixed-toolchain replay are [Open]. [Source ledger and literature](../sources/SOURCES.md#chapter-9-tensor-zeros-and-finite-coefficient-relations)

### 9.4.47 Why tensor injections are character extension problems {#flatness-and-character-extension}

**Motivation.** In the flatness proof of §9.4.46, tensoring an ideal inclusion has to preserve injectivity. There is a way to read that same test as an extension problem. An additive character of the source tensor can be read as a linear map from the ideal into the characters of the fixed module. Under this correspondence, extending the linear map across the inclusion is exactly extending the additive character across the tensored map. The two properties of the rational circle established in Chapter 10 make this test work. It extends additive characters across injections, and its characters detect every nonzero element. [Tensor relation criterion](#9446-how-a-tensor-zero-gives-finite-coefficient-relations) · [Chapter 10, Lemmas 2 and 3](10-congruence-modules-to-sha.md#injective-target-for-selmer-relations)

**Example 1. The inclusion $n\mathbb Z\subseteq\mathbb Z$ [Expository].** Fix $n\ge2$ and let $i\colon n\mathbb Z\hookrightarrow\mathbb Z$ be inclusion. Write $D=\mathbb Q/\mathbb Z$ and $D[n]=\{t\in D:nt=0\}$. The two tensor products with a fixed abelian group $M$ have coordinates
$$
nk\otimes m\longmapsto km,\qquad k\otimes m\longmapsto km,
$$
with inverses $m\mapsto n\otimes m$ and $m\mapsto1\otimes m$. These are inverse by the balancing relation and the generators of the two copies of $\mathbb Z$. In these coordinates $i\otimes1_M$ is multiplication by $n$. For an additive character $g\colon M\to D$, the corresponding linear map on $n\mathbb Z$ sends $nk$ to $kg$. On $\mathbb Z$, $h\colon M\to D$ similarly specifies a linear map by its value at $1$. Restriction therefore sends $h$ to $nh$, in agreement with precomposing the tensor character by multiplication by $n$.

- For $M=\mathbb Z$, the tensor map is injective with image $n\mathbb Z$. Evaluation at $1$ identifies its character module with $D$. If the prescribed value at $n$ (evaluated at $1\in M$) is the class $q+\mathbb Z$ for $q\in\mathbb Q$, all extension values at $1$ are $(q+j)/n+\mathbb Z$ for $0\le j<n$. Indeed, the difference from $q/n+\mathbb Z$ must belong to $D[n]$, whose elements are exactly $j/n+\mathbb Z$.
- For $M=\mathbb Z/n\mathbb Z$, the tensor map is zero on the whole source, with nonzero kernel element $n\otimes\overline{1}$. Evaluation at $\overline{1}$ identifies the character module with $D[n]$. Restriction is the zero map $D[n]\to D[n]$. The character $g(\overline{k})=k/n+\mathbb Z$ detects that tensor element and specifies a linear map on $n\mathbb Z$ with value $g$ at $n$. An extension would have to satisfy $nh=g$, impossible since every character $h$ of $M$ is killed by $n$. The zero prescribed map has all $n$ possible extensions.

**Example 2. The ideal of dual numbers [Expository].** Let $p$ be prime, $k=\mathbb F_p$, $R=k[\varepsilon]/(\varepsilon^2)$ and $I=(\varepsilon)$. Write $r=a+b\varepsilon$. The formula $r\varepsilon=a\varepsilon$ identifies $I$ as an $R$-module with the residue field $k=R/I$. For the inclusion $i\colon I\hookrightarrow R$, use
$$
I\otimes_R M\simeq M/\varepsilon M,\quad
(a\varepsilon)\otimes m\longmapsto a[m],\qquad
R\otimes_R M\simeq M,\quad r\otimes m\longmapsto rm .
$$
The first map is balanced because $r$ acts on both $I$ and $M/\varepsilon M$ through $a$. Its inverse sends $[m]$ to $\varepsilon\otimes m$ and descends since $\varepsilon\otimes\varepsilon m=\varepsilon^2\otimes m=0$. The two composites are identities on classes and pure tensors. The second inverse is $m\mapsto1\otimes m$. Thus the tensored inclusion sends $[m]$ to $\varepsilon m$.

Identify $k$ with $D[p]$ additively by $\tau(c)=c/p+\mathbb Z$, using any integer representative of $c$. Write $M^\vee=\operatorname{Hom}_{\mathbb Z}(M,D)$ with $(rh)(m)=h(rm)$. Evaluation at $\varepsilon$ identifies $\operatorname{Hom}_R(I,M^\vee)$ with the characters $g$ satisfying $\varepsilon g=0$. Indeed $(a\varepsilon)\mapsto ag$ is linear precisely for such a value. Evaluation at $1$ identifies $\operatorname{Hom}_R(R,M^\vee)$ with $M^\vee$. Restriction sends $h$ to $\varepsilon h$.

- For the free module $M=R$, the tensor map is $k\to R$, $a\mapsto a\varepsilon$, injective with image $I$. Every additive character of $R$ has the form $h_{u,v}(a+b\varepsilon)=\tau(ua+vb)$ with unique $u,v\in k$, since the images of $1$ and $\varepsilon$ independently lie in $D[p]$. Then $(\varepsilon h_{u,v})(a+b\varepsilon)=\tau(va)=h_{v,0}(a+b\varepsilon)$. The allowed values at $\varepsilon$ are exactly $h_{t,0}$ for $t\in k$, and every one extends with value $h_{u,t}$ at $1$ for any $u\in k$. These are all its extensions.
- For $M=k$, the tensor map is zero from $k$ to $k$. The element $\varepsilon\otimes1$ represents $1$ in the source and is killed in the target. All characters are $h_t(a)=\tau(ta)$ for $t\in k$, and $\varepsilon h_t=0$ for all $t$. Thus restriction is zero while the prescribed value $h_1$ at $\varepsilon$ is nonzero. Its tensor character sends $\varepsilon\otimes1$ to $\tau(1)$. No linear extension exists, and the zero prescribed map has all $p$ possible extensions.

#### Characters and the tensor–Hom correspondence

**Definition.** Let $R$ be a commutative ring with identity, and take unital $R$-modules. For an abelian group $X$ put $X^\vee=\operatorname{Hom}_{\mathbb Z}(X,D)$. If $X$ is an $R$-module, define addition pointwise and $(r\chi)(x)=\chi(rx)$. Additivity of $\chi$ handles addition of scalars, and $(r(s\chi))(x)=\chi(srx)=\chi((rs)x)$ uses commutativity. Pointwise addition gives distributivity over characters, and the unit acts as the identity. An $R$-linear map $g:X\to Y$ gives $g^\vee:Y^\vee\to X^\vee$ by $g^\vee(\eta)=\eta\circ g$. This map is additive, and $(r\eta)(g(x))=\eta(rg(x))=\eta(g(rx))$ gives its scalar rule. Mathlib implements the rational circle as `AddCircle` with parameter $1:\mathbb Q$. Its characters are additive homomorphisms. [Pinned CharacterModule.lean:38–84](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/CharacterModule.lean#L38-L84)

**Lemma (currying).** For any $A,M$ there is an $R$-linear isomorphism
$$
U_A:\operatorname{Hom}_R(A,M^\vee)\longrightarrow (A\otimes_R M)^\vee,
\qquad U_A(F)(a\otimes m)=F(a)(m).
$$
Its inverse $C_A$ is given by $C_A(\chi)(a)(m)=\chi(a\otimes m)$.

**Proof.** For $F$ linear, $(a,m)\mapsto F(a)(m)$ is additive in $a$ by additivity of $F$ and in $m$ because $F(a)$ is a character. It is balanced since $F(ra)(m)=(rF(a))(m)=F(a)(rm)$. The additive tensor universal property gives a unique character $U_A(F)$ with the asserted values. In particular, on any finite sum it evaluates as $U_A(F)(\sum_j a_j\otimes m_j)=\sum_j F(a_j)(m_j)$. The zero, addition and balance relations of the tensor construction guarantee that the value is independent of the expression. [Pinned TensorProduct/Basic.lean:51–83](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L51-L83) · [Pinned CharacterModule.lean:117–126](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/CharacterModule.lean#L117-L126)

For $C_A$, additivity of $\chi$ and of the pure tensor in each variable gives a character in $m$ and additivity in $a$. The scalar rule in $a$ is
$$
C_A(\chi)(ra)(m)=\chi((ra)\otimes m)=\chi(a\otimes rm)=(rC_A(\chi)(a))(m).
$$
Give the Hom space its pointwise $R$-action, $(rF)(a)=rF(a)$. The correspondence itself is additive by evaluation and is compatible with the $R$-action. For instance,
$$
U_A(rF)(a\otimes m)
=F(a)(rm)
=U_A(F)\bigl(r(a\otimes m)\bigr)
=(rU_A(F))(a\otimes m).
$$
The pure tensors generate the additive group, so this proves the equality on the whole tensor product. Evaluating $C_AU_A(F)$ at $a,m$ returns $F(a)(m)$. Evaluating $U_AC_A(\chi)$ on $a\otimes m$ returns $\chi(a\otimes m)$, which proves the other identity by additivity. Thus $C_A$ is also linear. The pinned `homEquiv` points from Hom to tensor characters, with `uncurry` and `curry` as its two maps. [Pinned CharacterModule.lean:128–147](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/CharacterModule.lean#L128-L147)

**Lemma (the square for one map).** Given any linear $f:A\to B$, set $T=f\otimes 1_M$ and $P_f(H)=H\circ f$. Then
$$
\begin{array}{ccc}
\operatorname{Hom}_R(B,M^\vee) & \xrightarrow{\ P_f\ } & \operatorname{Hom}_R(A,M^\vee)\\
{\scriptstyle U_B}\downarrow && \downarrow{\scriptstyle U_A}\\
(B\otimes_R M)^\vee & \xrightarrow{\ T^\vee\ } & (A\otimes_R M)^\vee .
\end{array}
$$
Indeed, both $U_A(P_f H)$ and $T^\vee(U_B H)$ take $a\otimes m$ to $H(f(a))(m)$. Additivity extends the equality to all tensors. Consequently $P_f=C_A\circ T^\vee\circ U_B$. In the pin this is `dual_rTensor_conj_homEquiv`, with `f.rTensor M` for $T$ and `f.lcomp R (CharacterModule M)` for $P_f$. [Pinned CharacterModule.lean:145–150](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/CharacterModule.lean#L145-L150) · [Pinned TensorProduct/Map.lean:331–346](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/TensorProduct/Map.lean#L331-L346)

#### The extension criterion and Lambek's theorem

For any additive map $g:X\to Y$, precomposition on rational-circle characters is surjective exactly when $g$ is injective. In the forward direction, if $g(x)=0$ then each character $\chi$ of $X$ is $\eta\circ g$ for some character $\eta$ of $Y$, and hence $\chi(x)=\eta(0)=0$. Character separation gives $x=0$. Applying this to the difference of two elements with the same image gives injectivity. Conversely, when $g$ is injective, $\chi$ defines a character on $g(X)$ by $g(x)\mapsto\chi(x)$. This is well defined by injectivity and additive. The group $D$ is divisible, since dividing a rational representative by any nonzero integer gives a preimage in $D$. Its additive extension property gives a character of $Y$ that restricts to it. This is `dual_surjective_iff_injective` for the underlying additive groups of the linear maps in the pin. The two facts about $D$ are the additive extension and separation lemmas already proved in Chapter 10. [Chapter 10, Lemmas 2 and 3](10-congruence-modules-to-sha.md#injective-target-for-selmer-relations) · [Pinned CharacterModule.lean:220–234](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/CharacterModule.lean#L220-L234)

**Proposition (the test for a single map).** For every $f:A\to B$, $f\otimes 1_M$ is injective if and only if every linear $F:A\to M^\vee$ extends to a linear $H:B\to M^\vee$ with $H(f(a))=F(a)$ for all $a$. To see the lifts explicitly, if $T$ is injective, extend $U_A(F)$ along $T$ to a character $\eta$ of $B\otimes_R M$. Then $H=C_B(\eta)$ satisfies
$$
H(f(a))(m)=\eta(f(a)\otimes m)=U_A(F)(a\otimes m)=F(a)(m).
$$
In the other direction, let $T(x)=0$ and let $\chi$ be any character of $A\otimes_R M$. Extend $C_A(\chi)$ along $f$ to $H$ by hypothesis. The square gives $\chi=U_B(H)\circ T$ on the whole source, so $\chi(x)=0$. Separation implies $x=0$, hence $T$ is injective. Equivalently, the square transports surjectivity between $P_f$ and $T^\vee$. This is the statement of `rTensor_injective_iff_lcomp_surjective`. [Pinned CharacterModule.lean:230–238](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/CharacterModule.lean#L230-L238) · [Lambek (1964), printed pp. 241–242](https://doi.org/10.4153/CMB-1964-021-9)

**Theorem (Lambek, commutative-ring form).** An $R$-module $M$ is flat if and only if $M^\vee$ is injective as an $R$-module.

**Proof.** By right exactness of tensor products, flatness is equivalent to injectivity of $f\otimes 1_M$ for every injective linear $f:A\to B$. Indeed tensoring a short exact sequence already gives exactness at the middle and right terms, and every injection begins the short exact sequence with its cokernel. Injectivity of $M^\vee$ means that for every such $f$ and every linear $F:A\to M^\vee$ there exists a linear $H:B\to M^\vee$ with $H\circ f=F$. The proposition gives the two equivalent tests for each $f$, and quantifying over the same injections proves the theorem. [Right exactness in §9.4.46](#9446-how-a-tensor-zero-gives-finite-coefficient-relations) · [Pinned Flat/Tensor.lean:39–57](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/Tensor.lean#L39-L57) · [Lambek (1964), printed pp. 237–241](https://doi.org/10.4153/CMB-1964-021-9)

**Remark (ring and size in Lean).** The pin uses `CommRing` here. Lambek's original theorem uses an associative unital ring with right modules in the left tensor slot and the right action on the dual of the fixed left module. For the Lean comparison, write $R:\mathrm{Type}$, at level $u$, and $M:\mathrm{Type}$, at level $v$. Its `CharacterModule M` has level $v$. `Module.Injective` tests sources and targets both at the level of its target. Accordingly `injective_characterModule_iff_rTensor_preserves_injective_linearMap` compares precisely the tests at level $v$ and needs no `Small` premise. `Module.Flat` starts with finitely generated submodules of finite modules at level $u$. The direct bridge `iff_rTensor_preserves_injective_linearMap'` uses `Small` at level $v$ for $R$, meaning that $R$ fits in that universe. It uses `Finite.small` and `Shrink.linearEquiv` for the finite ambient modules. Hence `iff_characterModule_injective` carries that premise. The one-map correspondence works with the source and target at independently chosen levels. [Pinned Injective.lean:45–69](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/Injective.lean#L45-L69) · [Pinned Flat/Basic.lean:106–143](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/Basic.lean#L106-L143) · [Pinned Flat/Basic.lean:282–303](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/Basic.lean#L282-L303)

**Return to the ideal test and the same quotient [Lean, read].** Apply Baer's criterion from Chapter 10 to $M^\vee$. For each ideal $I$, the extension equation is $H(i_I(x))=F(x)$ for the actual inclusion $i_I:I\hookrightarrow R$ and all $x\in I$. Thus Baer's property is exactly surjectivity of $P_{i_I}$ for every ideal. The proposition identifies it with injectivity of $I\otimes_R M\to R\otimes_R M$ for every ideal. Together with Lambek's theorem this gives `Module.Flat.iff_rTensor_injective'`. The tensor map becomes $a\otimes m\mapsto am$ under $R\otimes_R M\simeq M$. [Baer's criterion in Chapter 10](10-congruence-modules-to-sha.md#injective-target-for-selmer-relations) · [Pinned Flat/Tensor.lean:59–70](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/Tensor.lean#L59-L70)

In Lean, `iff_characterModule_baer` removes the size premise by first replacing $M$ with `ULift` of $M$ to level $\max(u,v)$. The module equivalence $e:\widetilde M\simeq M$ is the down map on the lifted carrier, with inverse the up map. Flatness transfers along $e$. The ring fits in level $\max(u,v)$, so `iff_characterModule_injective` and `Baer.iff_injective` apply there. Finally `CharacterModule.congr` sends a character of $\widetilde M$ to its precomposition with $e^{-1}$ on $M$. By this equivalence `Baer.congr` transfers an ideal map and its extension together. The lift is on $M$. Each ideal test is still the inclusion into the original $R$. The prime on `iff_rTensor_injective'` marks the all-ideals version. The subsequent finitely generated test uses finite tensor support. [Pinned Flat/Tensor.lean:59–86](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/Tensor.lean#L59-L86) · [Pinned Injective.lean:397–413](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/Injective.lean#L397-L413) · [Pinned CharacterModule.lean:107–113](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/CharacterModule.lean#L107-L113) · [Pinned ULift.lean:141–145](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/ULift.lean#L141-L145)

Line 126 of `EquationalCriterion.lean` calls exactly `iff_rTensor_injective'` for entries 1 and 2 of `tfae_equational_criterion`. The next two edges use `forall_vanishesTrivially_iff_forall_rTensor_injective` on the regular module $R$ and the unitor $R\otimes_R M\simeq M$. The finite relation and factorization proofs of §§9.4.45–46 continue from there. The actual A2 consumer at `LretrCancel.lean:46–49` uses the finite presentation and Dedekind flatness of the same $Q=\Lambda/N$, with $N$ the comap of the flag subspace. It gets projectivity through `Module.Flat.projective_of_finitePresentation` and takes a section $s$ of that very `N.mkQ` by lifting $\operatorname{id}_Q$. The retraction $1-s\pi$ for $\pi$ the quotient map is the one used by `l_retr`, `l_iso` and the flag lift. The Dedekind localization and flag-lift inputs keep the scope of their earlier sections. The Chapter 10 construction of a fixed Selmer target remains a separate use of injectivity. [Pinned EquationalCriterion.lean:117–130](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L117-L130) · [Pinned projectivity call](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L270-L289) · [A2 quotient and projection](../sources/SOURCES.md#chapter-9-saturation-and-integral-projection) · [Flag lift](#9444-lifting-a-unitriangular-flag-change-in-the-same-hermitian-lattice)

**Remark (a test of the separation hypothesis) [Expository].** In the single-map proposition replace the character target $D$ by $\mathbb Q$, keeping the same commutative ring, map and module as in the torsion case of Example 1. The rational additive group is divisible, so it still has the additive extension property by Chapter 10. It fails separation on the source tensor group. Every additive map $\mathbb Z/n\mathbb Z\to\mathbb Q$ is zero, since the image of the generator is killed by $n$. The two Hom spaces into the resulting character module are both zero, so precomposition is surjective. The tensored map still kills the nonzero $n\otimes\overline{1}$. This shows exactly where the converse uses separation.

The correspondence and the ideal-test proof above are [Expository]. The cited Mathlib bodies are [Lean, read]. The original theorem and the one-inclusion proposition are due to Joachim Lambek. The source ledger gives the printed pages, contributors and local reading scope. [Declaration ledger](../sources/SOURCES.md#chapter-9-character-extension-and-flatness)

### 9.4.48 Testing flatness on finitely generated subideals {#finite-subideal-tensor-tests}

**Motivation.** The all-ideal test in §9.4.47 fixes an $R$-module $M$ and asks whether every inclusion $I\hookrightarrow R$ induces an injection after tensoring on the right by $M$. An ideal can require infinitely many generators, yet any one tensor in $I\otimes_R M$ comes from a finite list of left factors. This gives a finite subideal on which to test a proposed kernel element. When two expressions agree in $I\otimes_R M$, a separate argument finds an enlargement of their common subideal where the equality already holds. [All-ideal test](#flatness-and-character-extension)

#### Two calculations

**An infinitely generated ideal [Expository].** Let $k$ be a field, $R=k[x_1,x_2,\ldots]$, $I=(x_1,x_2,\ldots)$ and $M=R/(x_1)$. The polynomials in any finite list of proposed generators for $I$ involve only finitely many variables and have zero constant term. Set all those variables to zero and keep a variable $x_j$ outside the list. This sends the proposed generators to zero and sends $x_j\in I$ to a nonzero polynomial. Thus $I$ is infinitely generated and $R$ is non-Noetherian.

For any $R$-module $L$, identify $L\otimes_R M$ with $L/x_1L$ by $\ell\otimes\bar r\mapsto r\ell+x_1L$. Changing the representative of $\bar r$ changes the product by an element of $x_1L$. The inverse sends the class of $\ell$ to $\ell\otimes\bar 1$, since $x_1\ell\otimes\bar1=\ell\otimes\overline{x_1}=0$. Balancing checks the other composite on pure tensors.

Set $K=(x_1)$ and $J=(x_1,x_2)$. On $K$ take
$$
v=x_1\otimes\bar1,\qquad u=x_1(1+x_2)\otimes\bar1.
$$
Under $K\otimes_R M\simeq K/(x_1^2)$ their difference is the class of $x_1x_2$, which is nonzero since $x_1x_2$ is not divisible by $x_1^2$. Their images in $J\otimes_R M$ agree. In that tensor product $x_2$ is available as a left factor and
$$
(x_1x_2)\otimes\bar1=x_2\otimes\overline{x_1}=0 .
$$
This is a single balancing relation witnessing the equality. Their common image $z=x_1\otimes\bar1$ in $I\otimes_R M$ is nonzero. Its class in $I/x_1I$ has degree one, while $x_1I$ has no nonzero term of degree one. It maps to zero in $R\otimes_R M\simeq M$, as do both $u$ and $v$. In particular, $v$ on $K$ is already a finite representative of the nonzero kernel element $z$. The equality of these two chosen representatives fails over $K$ and holds over $J$.

**Dual numbers [Expository].** Let $R=k[\varepsilon]/(\varepsilon^2)$, $M=R/(\varepsilon)$ and $J=(\varepsilon)$. Here $J\otimes_R M\simeq J/\varepsilon J=J$ by the same balanced maps with $\varepsilon$ in place of $x_1$. Thus $w=\varepsilon\otimes\bar1$ corresponds to the basis element $\varepsilon$ of the one-dimensional $k$-vector space $J$. The inclusion after tensoring sends $w$ to $\varepsilon\bar1=0$ under $R\otimes_R M\simeq M$. The map is zero on the whole one-dimensional source, so this one finitely generated ideal detects nonflatness. [Character calculation for the dual numbers](#flatness-and-character-extension)

#### Definitions and finite representatives

Fix a commutative ring $R$ and an arbitrary $R$-module $M$. A finitely generated submodule is the span of a finite list, with the empty list spanning zero. An ideal is a submodule of the regular module $R$. All tensor products below are over $R$. For a linear map $f$ write $T(f)=f\otimes 1_M$. It sends $a\otimes m$ to $f(a)\otimes m$. On pure tensors, and hence on the whole tensor product, $T(gf)=T(g)T(f)$ and $T(1)=1$. For $A\subseteq B$, let $t_{AB}$ denote $T(A\hookrightarrow B)$. We use the universal property of the tensor product for $R$-bilinear maps. Flatness means that $T$ preserves injective linear maps, equivalently that it is exact by tensor right exactness. [Pinned Map.lean:329–346,459–487](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/TensorProduct/Map.lean#L329-L487) · [Right exactness](#9446-how-a-tensor-zero-gives-finite-coefficient-relations)

**Lemma 1 (finite representatives).** Let $A$ be a submodule of an $R$-module $P$. For every $x\in A\otimes M$ there exist a finitely generated submodule $J\subseteq A$ of $P$ and $y\in J\otimes M$ with $t_{JA}(y)=x$. A finite family of elements of $A\otimes M$ has representatives over one common $J$.

**Proof.** Write $x$ as a finite sum of pure tensors. In tensor induction, zero has the empty sum, a pure tensor is a one-term sum, and addition concatenates two sums. Span the left entries in $A$ and reuse the expression in the tensor product with that span. Its inclusion into $A$ sends the expression to $x$. For a finite family, take the sum of the finitely many spans and transport each representative to that sum. Finite generation follows by concatenating their generating lists. [Pinned Defs.lean:128–136](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/TensorProduct/Defs.lean#L128-L136)

**The pinned producer [Lean, read].** `Submodule.exists_fg_le_eq_rTensor_subtype` performs this induction directly on $x$. Its three branches use the zero submodule, the span of one left entry, and the sum of two finite submodules. In the sum branch it pushes the two representatives into the sum before adding, then uses `rTensor_comp_apply`. For `Submodule.exists_fg_le_eq_rTensor_inclusion` the first induction is inside the module $A$. If it produces $S\subseteq A$, the proof sets $J$ to the image of $S$ under $A\hookrightarrow P$, transports the representative by the right tensor of $S\to J$, and composes $S\to J\to A$. This composite is the original subtype $S\hookrightarrow A$. Thus the output really is an ambient submodule $J$ with $J\subseteq A$ and the tensor map is its inclusion into $A$. The finite-family versions take the finite sum of the chosen submodules. [Pinned RingTheory/TensorProduct/Finite.lean:33–73](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/TensorProduct/Finite.lean#L33-L73)

#### When equality has a finite witness

**Lemma 2 (equality after enlargement).** Let $P$ be an $R$-module and let $U,V\subseteq P$ be finitely generated submodules. For $u\in U\otimes M$ and $v\in V\otimes M$, the equality $t_{UP}(u)=t_{VP}(v)$ holds if and only if there is a finitely generated submodule $W\subseteq P$ containing $U+V$ with $t_{UW}(u)=t_{VW}(v)$. In particular one may take $P$ to be any ideal, in which case the submodules are subideals.

**Proof.** Form pairs $(J,b)$ with $J$ any finitely generated submodule of $P$ and $b\in J\otimes M$. Declare two pairs $(J,b)$ and $(K,c)$ equivalent when there is a finitely generated $L$ containing $J+K$ such that $t_{JL}(b)=t_{KL}(c)$. The relation is reflexive using $L=J$, and symmetric by reversing the equality. For transitivity take the sum of the two witnessing submodules. Transporting both equalities there gives the new equality by $t_{JL'}=t_{LL'}t_{JL}$ whenever $J\subseteq L\subseteq L'$.

Write $D$ for the set of equivalence classes $[J,b]$. Addition is computed by pushing the two entries into $J+K$ and adding. Multiplication by $r\in R$ is computed by $[J,b]\mapsto[J,rb]$. Zero is $[0,0]$ and negation uses $[J,-b]$. If representatives are changed, the sum of the old and new submodules and the witnessing submodules compares both computations. The linearity of the transition maps then gives equality there. Each module axiom can be checked after moving all its finitely many entries to one common submodule, where the axiom holds in its tensor product. This makes $D$ an $R$-module and $b\mapsto[J,b]$ a linear map for each $J$.

The map $\Phi:D\to P\otimes M$, $[J,b]\mapsto t_{JP}(b)$, is linear and well defined by the composition identity. For the inverse, assign $(p,m)\mapsto[J,p\otimes m]$ using any finitely generated $J$ containing $p$, for example $Rp$. The assignment is independent of $J$ by transport into the sum of two choices. To add left entries $p,p'$, use the submodule $Rp+Rp'$, where their sum and the two summands satisfy the tensor addition rule. Right addition and scalar multiplication in either variable can be checked in one submodule containing $p$. Thus the assignment is $R$-bilinear and gives a linear $\Psi:P\otimes M\to D$. The composite $\Phi\Psi$ is the identity on pure tensors. For fixed $J$, $\Psi t_{JP}$ and $b\mapsto[J,b]$ agree on pure tensors by taking $J$ in the assignment, so they agree on each $b\in J\otimes M$. This proves $\Psi\Phi=1_D$ on every class. Equality in $P\otimes M$ is consequently equality of the two classes, which by the defining equivalence relation gives the claimed $W$. The reverse implication also follows by composing with $t_{WP}$. [The Stacks Project, printed pp. 12, 24](https://stacks.math.columbia.edu/download/algebra.pdf)

**The pinned equality producer [Lean, read].** `Submodule.FG.exists_rTensor_fg_inclusion_eq` starts with two tensors over one finitely generated $U$, sufficient by taking $U+V$ as common source when the two initial sources differ. `Module.fgSystem.equiv` identifies $P$ with the direct limit of its finitely generated submodules. Its forward map is induced by the inclusions. It is surjective by the singleton span of each element of $P$, and injective by representing two classes in one common submodule and using that submodule's ordinary inclusion into $P$. The lemma applies the tensored inverse of this equivalence to the given equality, then `TensorProduct.directLimitLeft`. The latter equivalence uses the maps induced by $[p\otimes m]\mapsto [p]\otimes m$ and $[p]\otimes m\mapsto[p\otimes m]$, with the inverse identities checked on stage generators and pure tensors. The two original images now read as stage classes by `equiv_comp_of` and `directLimitLeft_rTensor_of`. `Module.DirectLimit.exists_eq_of_of_eq` takes the equality to the quotient of pairs via `linearEquiv` and extracts a common stage using `Quotient.exact`. The construction above spells out that pair relation and the inverse maps for this system of submodules. [Pinned Colimit/Finiteness.lean:30–60](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Colimit/Finiteness.lean#L30-L60) · [Pinned TensorProduct/DirectLimit.lean:43–92](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/TensorProduct/DirectLimit.lean#L43-L92) · [Pinned Colimit/Module.lean:241–268](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Colimit/Module.lean#L241-L268) · [Pinned Colimit/TensorProduct.lean:29–38](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Colimit/TensorProduct.lean#L29-L38)

#### The finite ideal test

**Theorem.** For every commutative ring $R$ and every $R$-module $M$, the following are equivalent.

1. $M$ is flat over $R$.
2. For every ideal $I\subseteq R$, $t_{IR}:I\otimes_R M\to R\otimes_R M$ is injective.
3. For every finitely generated ideal $J\subseteq R$, $t_{JR}:J\otimes_R M\to R\otimes_R M$ is injective.

**Proof.** The all-ideal criterion proved in §§9.4.46–47 gives (1) $\Longleftrightarrow$ (2). Then (2) implies (3) by restriction. For the converse assume (3), fix an arbitrary ideal $I$, and take $x\in I\otimes M$ with $t_{IR}(x)=0$. By Lemma 1 choose $J\subseteq I$ finitely generated and $y\in J\otimes M$ with $x=t_{JI}(y)$. On the original inclusions $J\hookrightarrow I\hookrightarrow R$ the composite is $J\hookrightarrow R$. For $a\in J$ both tensor composites send $a\otimes m$ to $a\otimes m$ in $R\otimes M$. Thus
$$
t_{JR}(y)=t_{IR}\bigl(t_{JI}(y)\bigr)=t_{IR}(x)=0 .
$$
By (3) applied to this $J$, $y=0$, so $x=t_{JI}(0)=0$. Applied to the difference of two tensors with the same image, this proves injectivity in (2). The only finiteness invoked is the finite list of generators of the representative subideal. The criterion assumes neither a Noetherian ring nor a finite presentation of any ideal. [All-ideal test](#flatness-and-character-extension) · [Pinned Flat/Tensor.lean:64–86](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/Tensor.lean#L64-L86) · [The Stacks Project, Lemma 39.5, printed pp. 87–88](https://stacks.math.columbia.edu/tag/00HD)

**Remark (two kernel representatives).** Given representatives $y\in J\otimes M$ and $y'\in J'\otimes M$ of the same $x\in\ker t_{IR}$, both are in the kernels of the maps into $R\otimes M$, by composition. Lemma 2 with $P=I$ compares these lifts in some finitely generated $W\subseteq I$ containing $J+J'$. In the main proof the only equality to be used is in the fixed target $R\otimes M$, so the single representative suffices. For the separate equality problem, the infinite-variable calculation shows that even a subideal containing every left entry of both expressions can be too small. The expressions in $K\otimes M$ agree after transport to $J\otimes M$. Their difference also gives a nonzero kernel element of $t_{K I}$. Tensoring an ordinary inclusion can therefore lose injectivity. If one tests only the smaller ideal $(x_2)\subset I$, its inclusion passes the injectivity test for this $M$. The generator gives $(x_2)\simeq R$, and the tensor map identifies with multiplication by $x_2$ on the domain $k[x_2,x_3,\ldots]$. This test misses $z$, since every element represented over $(x_2)$ has zero degree-one $x_1$ coefficient in $I/x_1I$. The quantifier in (3) permits choosing a finitely generated ideal from the given tensor's support.

**Remark (the two actual Flat consumers) [Lean, read].** In `Flat/Tensor.lean:84`, `obtain` supplies $J,y$ and substitutes the representative for $x$. Line 85 rewrites the ambient composite to the original $t_{JR}$ with `rTensor_comp_apply`. Line 86 uses injectivity on that map and sends zero back into $I\otimes M$. This is the unprimed `Module.Flat.iff_rTensor_injective`, composed with the primed all-ideal result. The other consumer, `LinearMap.rTensor_injective_of_fg` in `Flat/Basic.lean:85–96`, starts with $T(f)(x)=T(f)(y)$ for $f:P\to Q$. It takes representatives of both $x,y$ in a common finitely generated source $U$, then factors $f|_U$ through its finitely generated image $f(U)$. Lemma 2 provides a finitely generated $W\subseteq Q$ containing $f(U)$ where the equality of images already holds. The hypothesis gives injectivity of the tensor of the restricted map $U\to W$, so the two source representatives agree and their images in $P\otimes M$ agree. This argument supplies `Flat.rTensor_preserves_injective_linearMap`, which shrinks the finite target and uses the range inclusion to invoke the class's finite test. Here the equality witness is needed because the injectivity hypothesis applies at a finite target, whereas the given equality is in $Q\otimes M$. [Pinned Flat/Basic.lean:85–128](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/Basic.lean#L85-L128)

**Remark (the same quotient in A2).** Line 126 of `EquationalCriterion.lean` calls `iff_rTensor_injective'` for entries 1 and 2 of `tfae_equational_criterion`, whose second entry ranges over all ideals. Lines 127–129 then use the tensor-vanishing equivalence and the left unitor on the same regular module. The already published finite-relation factorization argument gives `Module.Flat.projective_of_finitePresentation`. In A2 the finite presentation and the supplied Dedekind flatness refer to the same quotient $Q=\Lambda/N$, with $N$ the comap of the flag subspace. `LretrCancel.lean:46–49` uses projectivity there and lifts $1_Q$ along the original $\pi=\texttt{N.mkQ}$, giving $\pi s=1_Q$. The projection $1-s\pi$ is the one that enters `l_retr`, `l_iso` and the flag lifts. The finite-ideal criterion gives another characterization of the flatness predicate. The equation criterion follows the primed call described above. [Pinned EquationalCriterion.lean:117–129,270–289](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L117-L289) · [Tensor relations](#9446-how-a-tensor-zero-gives-finite-coefficient-relations) · [Dedekind quotient](#9445-saturation-and-integral-projection-over-a-dedekind-domain) · [Fixed A2 and declaration register](../sources/SOURCES.md#chapter-9-finite-subideal-tensor-tests)

The proofs in module notation and the calculations are [Expository]. The indicated Mathlib bodies are [Lean, read] at the scope recorded in the declaration register. Independent mathematical review and fixed-toolchain replay of this increment are [Open].

### 9.4.49 Detecting the original map at maximal ideals

[§9.4.49](09-maximal-localization-detection.md#ch09-maximal-localization-detection) proves that zero modules, injectivity, surjectivity and middle exactness are detected at every maximal ideal. It traces the local injectivity test for the original tensor map in the Dedekind Flat instance.

### 9.4.50 Detecting the original maps on a principal-open cover

[§9.4.50](09-principal-cover-exactness-detection.md#ch09-principal-cover-detection) reflects injectivity, surjectivity, bijectivity and middle exactness on a unit-ideal principal-open cover. Finite power coefficients give a single preimage for an original target element.

### Lattice samples in the curvature pairing

The lattice bound in the curvature argument compares sampled values of the density `Nz` with the sum of the moduli of its Fourier coefficients plus the invariant-mean correction. In `PairingTriangular.lean:326` the lattice is written in integer coordinates, and the same bound reappears with its covolume factor. `PBCStep.lean:157,191` uses this bound for the germ and plain cases. [Proof of the coordinate bound and return to the lattice pairing](09-herglotz-lattice-samples.md)

## 9.5 Remarks, formalization notes, and Masullo's counterpart

### 9.5.1 A reusable Mathlib-grade gem inside the archive: `LatticeSlopes/` and `HarderNarasimhan/`

One striking discovery from computing import cones on **P9** is how cleanly modular the Arakelov
lattice library is [Lean, read]:

- `HarderNarasimhan/Statement.lean` has import cone **1** (`LatticeSlopes/Statement.lean`, which
  imports **only Mathlib**!);
- the entire proof of Harder–Narasimhan existence/uniqueness, duality, Bost's slope inequality
  `SlopeIneq`, the worked rank-$2$ example `polygon_worked_example`, and the number-field extension
  `src/Formalism/HarderNarasimhan/ShiftInvariance.lean` sits inside **68 modules**, zero of which touch automorphic forms, theta
  lifts, or literature `Prop`s!

In Kim Morrison's post-verification digestion roadmap (`CONTRIBUTIONS.md`), extracting standalone,
Mathlib-ready theorems from the archive is a central community goal [Community]: `LatticeSlopes/` and
`HarderNarasimhan/` are prime candidates, and we have verified their key proofs at `R3` [Lean, read].

### 9.5.2 Masullo's counterpart

Masullo's draft has **no counterpart** to Hermitian lattices, Harder–Narasimhan filtrations, Bost's
slope inequality, Chowla–Selberg CM periods, or Rallis inner products on unitary groups [Expository]:

- In **Chapters 10–12 (pp. 441–520)** [Paper; Masullo pp. 441–520], Masullo computes traces of
  convolution/projection operators on Hardy–Sobolev completions over the **abelian idele class group
  $C_F = \mathbb A_F^\times / F^\times$** ($\mathrm{GL}_1$), where characters of compact abelian pieces
  are strictly orthogonal by Pontryagin duality — except along the zeros of $L(s, \chi)$ themselves,
  where close vertical pairs of zeros destroy uniform biorthogonal bounds (`chapters/02-the-story-so-far.md`,
  p. 451 after (10.3.1.18)) [Community]!
- Notice the ironic role reversal: Masullo needs exact spectral biorthogonality of zero-eigenmodes
  (which fails when zeros cluster on $\Re s = 1/2$), whereas the Lean archive works on **compact
  definite unitary spaces** (whose automorphic eigenbases are genuinely orthogonal in $L^2$) and only
  needs **approximate** orthogonality $\exp(-x^{\varepsilon/8})$ of concrete chain-word period vectors
  (`LinkS`), paying for non-exactness cleanly via `FrameHerm`!

---

## 9.6 Lean counterpart for this chapter

The [seven-duty production and conversion](#9435-from-duty7-to-duty-on-the-same-family) precedes the four wrappers of §9.4.34.

In the local representation rows, the abbreviations for pinned archive paths are those of the [source ledger](../sources/SOURCES.md#chapter-9-analytic-orbits-and-compact-representation-theory).

| Declaration | File:line | Mathematical content / role in Sections 9.2–9.4 | Tag |
|---|---|---|---|
| `covol`, `rk`, `deg`, `slope`, `muMax`, `IsSaturated`, `quot`, `GramDetLe`, `SlopeInequality` | `src/Formalism/LatticeSlopes/Statement.lean:15,21,23,25,30,32,35,59,75` | Definition 9.1(1): Euclidean lattice covolume, Arakelov degree $-\log\operatorname{covol}$, slope $\widehat{\deg}/\operatorname{rk}$, and orthogonal quotients. | [Lean, read] |
| `normDet_le_pow_finrank`, `det_gram_eq_normDet_sq`, `gram_det_le` | `src/Formalism/LatticeSlopes/LatticeSlopesProofs/GramDetLe.lean:9,81,126` | Lemma 9.1(1): Haar unit-ball volume proof of $\lvert\det T\rvert \le K^r$ and full-rank covolume inequality. | [Lean, read] |
| `norm_sum_smul_le_of_int`, `slopeInequality_of` | `src/Formalism/LatticeSlopes/LatticeSlopesProofs/SlopeInequality.lean:73,111` | Rational-density proof of operator-norm extension and base slope inequality. | [Lean, read] |
| `IsLat`, `muMax`, `muMin`, `hnStep`, `slopeList`, `hnPoly`, `MuChar`, `HNStep`, `HNSlopes`, `SlopeIneq`, `Duality`, `Example` | `src/Formalism/HarderNarasimhan/Statement.lean:17,29,32,36,39,42,54,64,74,91,119,127` | Definition 9.1(2)–(3): Harder–Narasimhan filtration, $\mu_{\max}$, $\mu_{\min}$, duality, and `SlopeIneq` (import cone 1). | [Lean, read] |
| `muChar_of`, `slope_characterization` | `src/Formalism/HarderNarasimhan/HarderNarasimhanProofs/MuChar.lean:21,173` | Characterization of slopes via sublattices and quotients. | [Lean, read] |
| `norm_sum_smul_map_le_mul_of_bounded`, `rank_range_eq_and_degree_le`, `norm_starProjection_le`, `slopeIneq_of_lemma`, `slopeIneq_of`, `slope_inequality_general` | `src/Formalism/HarderNarasimhan/HarderNarasimhanProofs/SlopeIneq.lean:39,85,141,252,306,507` | Lemma 9.1(2) and Theorem 9.2: nearest-integer `round(k*c_i)` projection bound and complete proof of Bost's `SlopeIneq`. | [Lean, read] |
| `Lx`, `covol_Lx`, `example_of`, `polygon_worked_example` | `src/Formalism/HarderNarasimhan/HarderNarasimhanProofs/Example.lean:18,92,228,351` | Section 9.2.1: worked rank-$2$ lattice $\mathbb Z e_0 \oplus \mathbb Z(2e_1)$ with $\mu_{\max} = 0$, $\mu_{\min} = -\log 2$. | [Lean, read] |
| `slopeIneq`, `slopeIneqMean`; `imageStep`, `hnCor` | `src/Formalism/HarderNarasimhan/ShiftInvariance.lean:43,54`; `src/Formalism/HarderNarasimhan/FinalCor.lean:9,33` | Theorem 9.2: metric-shift invariance, mean-normalized number-field `SlopeIneqMean` (import cone 68), and image-slope corollary. | [Lean, read] |
| `ht`, `opNormAt`, `htMap`, `muDef`, `muMaxDef`, `muMinDef`, `Twist`, `SlopeIneqMean` | `src/Formalism/HarderNarasimhan/StatementPl.lean:29,55,60,64,67,70,133,148` | Definition 9.1(3): mean archimedean operator height `htMap` over `InfinitePlace K`, archimedean metric rescaling `Twist`, and `SlopeIneqMean`. | [Lean, read] |
| `FrameHerm`, `FrameHermSharp` | `src/Formalism/HarderNarasimhan/StatementFrame.lean:11,49` | Definition 9.3(1) and Proposition 9.4(1): almost-orthogonal block-frame bound on `muDef b' X' cc` with continuous slope gap `u > 0` and HN span `HH`. | [Lean, read] |
| `RecNums.divIneq`, `complex_height_cast`, `KerChain`, `ChainTie`, `ChainTie.chain_le`, `ChainTie.chain`, `DivClauses`, `shiftLat`, `CBData`, `exists_cu`, `height_chain`, `divClauses_of`, `division_height_bound_statement`, `toyCoreOne_divClauses`, `clauses_shift`, `height_three`, `not_tied_two` | `src/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean:131,209,248,321,344,358,553,555,565,585,641,752,991,1425,1589,1647,1816` | Definition 9.2, Section 9.2.2, and Theorem 9.3: tied $m$-step chains, fractional-ideal shift `shiftLat`, `height_chain`, `divClauses_of`, and sanity checks `height_three`, `not_tied_two` (import cone 763). | [Lean, read] |
| `recAux`, `constant_factor_le_sixty`, `divIneqRecord_of`, `divisor_inequality_explicit`, `good_twisted_lattice` | `src/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/GlobalBoundRefinements.lean:44,58,63,91,186` | Theorem 9.3(2): explicit constant simplification $(50 C_0 + 10)(c_e/C_0) \le 60 c_e$ and twisted-lattice divisor inequality (import cone 133). | [Lean, read] |
| `LinkV_at`, `LinkN_at`, `LinkN`, `DIVinN_at`, `DIVinN`, `BesselId`, `LinkDIV_at`, `LinkDIV`, `LinkDIVt`, `LinkG_at`, `LinkG`, `LinkS_at`, `LinkS`, `GlobalTheoremInputs`, `LinkGLOBAL` | `src/Formalism/SharpRestriction/GlobalTheoremInputs.lean:18,40,45,59,62,65,77,91,94,122,138,145,152,158,162` | Definition 9.3(2) and Proposition 9.4(2): inert-prime gain bound `LinkG`, period/dual-slope bound `LinkDIV` (`L.MAIN u`, `BesselId`), stretched-exponential near-orthogonality `LinkS`, and five-part `GlobalTheoremInputs` (import cone 306). | [Lean, read] |
| `ChainTied`, `ChainTied.core_of` | `src/Formalism/SharpRestriction/GlobalSchurBounds/TieGlobal.lean:97,116` | Proposition 9.4(2): defines `ChainTied` and combines `ChainTied` + `HostFacts` into `ChainCore` (`ChainTied.core_of`). | [Lean, read] |
| `GlobalTheory.Top.closed_linkG_of_duty`; `GlobalTheory.Top.link_alt_alt_bis`; `GlobalTheory.Top.link_gl`; `GlobalTheory.Top.link_alt_alt_alt` | `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LinkG.lean:13`; `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LinkAltAltBis.lean:16`; `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LinkGl.lean:14`; `src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/Link.lean:20` | Top wrapper proofs closing `LinkG` (`closed_linkG_of_duty`, cone 12,612), `LinkS` (`link_alt_alt_bis`, cone 15,578), `LinkGLOBAL` (`link_gl`), and `SmallLevelRankEq` (`link_alt_alt_alt`) ([§9.4.34](#9434-how-the-top-level-wrappers-close-linkg-and-links), `R3` for wrappers, deep cones `R2` / `[Open]`). | [Lean, read] |
| `GlobalTheory.EX.DQ.duty_seven_library`; `GlobalTheory.Fc.copies_frozen`; `GlobalTheory.T.workingFamClass_copies_eq_frozen` | Under `src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/`, `DutySevenLibrary.lean:15–23`, `WorkingFamClassCopiesEqFrozen.lean:9–16`, `WorkingFamClassCopiesEqFrozenStatement.lean:6–7`. | [§9.4.35](#9435-from-duty7-to-duty-on-the-same-family) transports the seven duties to the same selected family and exhibits the real wall cutoff. | [Lean, read] |
| `IsURepOn`, `IsFdeg`, `IsDS` | `src/Formalism/SharpRestriction/CuspSpanNormBounds/RelevantZeroGramTerms.lean:23–76` | Predicate interfaces underlying Gram-matrix bounds, read clause by clause in [§9.4.36](#9436-unitary-representations-formal-degrees-and-discrete-series-behind-the-gram-off-diagonal-bounds). | [Lean, read] |
| `schur_orthogonality_unitary`, `hilbert_schur`, `haar_map_inv`, `fdegOf_eq`, `conv_coef`, `integral_coef_eq_zero`, `off_relation_of_tie`, `off_kernel_sum_zero`, `tj_schur_off` | `HeightProofs/SchurOrthogonalityIndefiniteUnitaryGroup.lean:15–143`, `HilbertSchurUnitaryIrreducibleScalar.lean:8–98`, `InvolutionInvariants.lean:794–821`, `ModularCharacterEqOneOnExpHermitian.lean:42–123`, `RowDictPf.lean:402–436`, `RealBands/ConvCoef.lean:8–61`, `IntegralCoefEqZero.lean:14–63`, `KappaEndpoints.lean:497–511,758–777,819–850,870–875,886–893,908–920` (full paths in the [source ledger](../sources/SOURCES.md#chapter-9-gram-predicates)) | [§9.4.36](#9436-unitary-representations-formal-degrees-and-discrete-series-behind-the-gram-off-diagonal-bounds): formal degree and Haar inversion from the three predicates, uniqueness, reproducing convolution, cusp-integral glue, twisted Schur step, standalone `KOf` sum vanishing and `PointsLemma`/`Kpp` handoff. Deeper supplies remain `[Lean]`. | [Lean, read] |
| `perpS`, `FlagG`, `nfH`, `nfF`, `nf_core`, `normal_form_of_identity_cell`, `tj_mk`, `tj_side`, `tj_lift`, `tj_cov`, `tj_Q`, `tj_zm`, `tj_W_zm`, `tj_tie`, `tj_schur_diag`, `tj_Jt_diag`, `amplitude_scalar_on_diagonal`; `lifting_anisotropic`, `lifting_unitary`, `lifting_fixes_base_vector`, `lifting_isometry_weight`, `repr_aniso`; `IndW`, `AmpOK`, `TieOK`, `AmpF` | `CuspSpanNormBounds/BlockEnds.lean:14–87`, `KappaEndpoints.lean:31–309,326–479,513–531,539–739,779–801,877–885`, `LatticeIndexAndWeightTheory.lean:81–90,116–138,426`, `LatticeGluingRadicals.lean:336–344,408–410`, `BruhatCellsKronecker/CellFin.lean:16–85`, `FlagUnipotentLattices/MemOfOrthogonalAnisotropic.lean:11–128,228–301`, `LiftUnitaryFixesBase.lean:56–89`, `LiftFixesBaseVector.lean:6–8`, `MinkowskiFactorialBounds/LiftingDecomposition.lean:29–173`, `ExistsHasLeadingCoeffOfMemSpanBelow.lean:14,1597–1624` ([source ledger](../sources/SOURCES.md#chapter-9-flag-normal-forms-quotient-alignment-and-ampok)) | [§9.4.37](#9437-flag-normal-forms-isotropic-quotient-alignment-and-the-amplitude-covariance-interface): slot-flip normal-form bridge, definite-quotient surjectivity, common lift $W_t$, twisted alignment $\theta^{-1}h\theta$ in `tj_tie`, diagonal Schur step, and all clauses of `AmpOK`. The degenerate branch has a [local proof](#9438-why-the-degenerate-flag-branch-is-impossible); the zero-index production and the identity test are traced in [§9.4.41](#9441-the-identity-parameters-of-a-repeated-flag); the deeper arithmetic inputs stay `[Lean]`; upstream supplies of `AmpOK`, `AmpF`, `ATie` remain `[Open]`. | [Lean, read] / [Open] |
| `NFCaseC`, `normalFormDegenerateImpossible`, `Dl_zeroL`, `gram_zero`, `isAnisotropicOfPosDef` | `MemOfOrthogonalAnisotropic.lean:188–191`, `ExistsHasLeadingCoeffOfMemSpanBelow.lean:675–690,709–723,868–922,1336–1341,1431–1435` ([source ledger](../sources/SOURCES.md#chapter-9-the-degenerate-normal-form-branch)) | [§9.4.38](#9438-why-the-degenerate-flag-branch-is-impossible): exclusion of the singular mixed minor under trivial intersection and zero defect. | [Lean, read] |
| `normalFormStep`, `nFCaseA_of_lastVectorNotMemSup`, `normalFormMeetNeBot` | `ExistsHasLeadingCoeffOfMemSpanBelow.lean:215–289,295–370,441–639` ([source ledger](../sources/SOURCES.md#chapter-9-the-common-direction-normal-form-branch)) | [§9.4.39](#9439-normal-forms-when-the-isotropic-flags-meet): common levels, proportionality and direct-sum decompositions for nonzero intersection. | [Lean, read] |
| `NFJZero`, `Final.S6.nFJZero`, `normalFormZero`, `nf_j_pos`, `one_le_index_of_relevant` | `MemOfOrthogonalAnisotropic.lean:228–233`, `AutBoundOfMinkowskiBound.lean:15–18`, `ExistsHasLeadingCoeffOfMemSpanBelow.lean:1118–1182`, `KappaEndpoints.lean:285–308`, `IsIdentityOfEqualFlags.lean:20–86` ([source ledger](../sources/SOURCES.md#chapter-9-the-zero-index-normal-form)) | [§9.4.41](#9441-the-identity-parameters-of-a-repeated-flag): all-stage equality, common scalar on each successive quotient, terminal congruence and the same-word nonidentity index bound. | [Lean, read] |
| `EqualFlagsScalar`, `ScalarRootOfUnity`, `ScalarCongruentOne`, `id_scal`, `id_unit`, `id_cong` | `BruhatCellsKronecker/UnitriangularFrameLift.lean:12–31`, `IdScal.lean:13–266`, `IdUnit.lean:9–93` in the same directory | [§9.4.42](#9442-how-the-same-flag-scalar-becomes-a-root-of-unity) gives one common scalar, its integral torsion representative, and its reduction at each eligible prime. | [Lean, read] |
| `iroot_mem`, `id_root`, `id_over` | `BruhatCellsKronecker/IdRoot.lean:10–59` and `src/Lemmata/GeneralBFactUpperVersion/Imports.lean:5–20` | [§9.4.43](#9443-how-two-residue-characteristics-force-a-root-of-unity-to-be-one) puts the exponent in the ideal, isolates a prime-order power and uses a second residue characteristic on the same scalar. | [Lean, read] |
| `lift_gen`, `lift_of_steps`, `id_lift` and the two identity calls | `BruhatCellsKronecker/IdLift.lean:18–250`, `BruhatCellsKronecker/UnitriangularFrameLift.lean:40–44,89–101` and `IsIdentityOfEqualFlags.lean:56–69` | [§9.4.44](#9444-lifting-a-unitriangular-flag-change-in-the-same-hermitian-lattice) realizes the triangular basis change by an integral isometry and uses the same witness for the terminal congruence. | [Lean, read] |
| `lretr_rho`, `Module.Flat.projective_of_finitePresentation` and `Module.projective_lifting_property` | `BruhatCellsKronecker/LretrCancel.lean:31–56`, Mathlib `RingTheory/Flat/EquationalCriterion.lean:267–289` and `Algebra/Module/Projective.lean:90–109` | [§9.4.45](#9445-saturation-and-integral-projection-over-a-dedekind-domain) constructs the section of the saturated quotient used by `l_retr`. | [Lean, read] |
| `VanishesTrivially`, `forall_vanishesTrivially_iff_forall_rTensor_injective` and the FG version, `Module.IsTrivialRelation` | Mathlib `LinearAlgebra/TensorProduct/Vanishing.lean:69–279` and `RingTheory/Flat/EquationalCriterion.lean:67–85,117–164` | [§9.4.46](#9446-how-a-tensor-zero-gives-finite-coefficient-relations) extracts finite kernel columns from tensor zeros and supplies the scalar relation used in the same quotient factorization. | [Lean, read] |
| `orbit_hasSum_taylor`, `closure_genSub_stable` | `DS/AnalyticVectors/Taylor.lean:37–117`, `Growth.lean:17–115`, `Analytic.lean:21–67`, `Closure.lean:61–133`, `ClosureK.lean:77–100`, `DS/RigidityTheorems/MultOneA.lean:92–137` and `ClosGenStable.lean:13–21` | [§9.4.8, analytic orbits](#948-analytic-orbits-and-conditional-schur-formal-degree) | [Lean, read] |
| `fdeg_of_DS`, `schurH` | `SC/BridgeCSchur.lean:18–137,146–385,549–629`, `SC/ExpansionFromLemmaB.lean:20–94`, `SC/CayleyDegreeNondegeneracy/DegIsFdegCayley.lean:16–58,74–133`, `SC/UnimodularSchurMeasures/SchurRelationAddSecond.lean:22–164` and `src/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomSchur.lean:46–173` | [§9.4.8, conditional Schur](#conditional-schur-orthogonality-and-formal-degree) | [Lean, read] |
| `dτ_irred` | `DS/HighestWeights/SingleMulJmComm.lean:67–157`, `OneParam.lean:13–142`, `OpEqExp.lean:14–29`, `REAL/RealPlaceTaylor/CompactExponentialSurjective.lean:10–123`, `DS/DiscreteSeriesExistence/Compact.lean:148–170` and `DatumIrr.lean:13–77` | [§9.4.9](#949-derived-irreducibility-of-a-compact-k-type) | [Lean, read] |
| `KLow`, `kHiUniq_of`, `hw_unique` | `REAL/RealPlaceTaylor/CompactCasimirHighestWeight.lean:36–262`, `IsCompactInvariantCompactSpan.lean:58–67`, `DS/HighestWeights/Weight.lean:15–104` and `DS/LaplaceOperators/LaplaceFoundations/EqSmulHighestWeightOfIsWeight.lean:17–86` | [§9.4.10](#9410-the-highest-weight-line-of-a-compact-k-type) | [Lean, read] |
| `independent_genEigenspace` | Mathlib `LinearAlgebra/Eigenspace/Basic.lean:631–722` and the exponent-one height call at `REAL/RealPlaceTaylor/CompactCasimirHighestWeight.lean:219–222` | [§9.4.11](#9411-independence-of-generalized-eigenspaces) | [Lean, read] |
| `torep_dτ_of_wt` | `DS/HighestWeights/ContinuousTorepK.lean:329–405`, `DS/DiscreteSeriesExistence/Compact.lean:277–295` and `DS/LaplaceOperators/LaplaceFoundations/RootSumApply.lean:56–66` | [§9.4.12](#9412-from-torus-characters-to-diagonal-eigenvalues) | [Lean, read] |
| `iSup_maxGenEigenspace_eq_top`, `hfs_iSup_maxGen_of_splits` | Mathlib `LinearAlgebra/Eigenspace/Triangularizable.lean:75–137,145–244`, A2 `src/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSLin.lean:19–76`, `HFSSplit.lean:123–161` and `DS/TensorRepresentations/DecompA.lean:173–212` | [§9.4.13](#9413-primary-decomposition-for-a-split-characteristic-polynomial) | [Lean, read] |
| `kType_exists_of_dom`, `kType_exists` | `DS/HighestWeights/Exists.lean:15–43`, `HcParamGapGeIndex.lean:85–154` | [§9.4.14](#9414-constructing-a-compact-k-type-from-an-integral-dominant-label) | [Lean, read] |
| `uq_bij`, `uq_exists_isometry`, `kType_unique`, `psiM_iso` | `DS/HighestWeights/UniqueA.lean:72–344`, `DS/HighestWeights/Unique.lean:14–81`, `DS/LaplaceOperators/Transport.lean:75–116,404–411` | [§9.4.15](#9415-the-unitary-identification-of-two-compact-k-types) | [Lean, read] for existence and transport |

**Summary of the chapter.** Generalizing Liouville's rank-$1$ product-formula inequality to higher
rank requires Bost's Arakelov slope inequality $\mu_{\min}(L_1) - \log K \le \mu_{\min}(T(L_1)) \le \mu_{\max}(L_2)$
`[Bost1996]`, which the archive proves cleanly from Haar volume and nearest-integer orthogonal-projection
rounding in just 68 Mathlib-based modules (`SlopeIneq`, Theorem 9.2) [Lean, read]. Iterating across a
tied $m$-step chain (`height_chain`, `divClauses_of`, `divisor_inequality_explicit`, Theorem 9.3) and
controlling nearly orthogonal period blocks via `FrameHerm`/`FrameHermSharp` and stretched-exponential
Gram decay `LinkS` ($\le \exp(-x^{\varepsilon/8})$, Proposition 9.4) alongside `LinkG` and `LinkDIV`
turns Chapter 8's inert-prime divisibility into the global `ASK - MAIN` chain inequality — *except*
for one crucial algebraic loss at every lift: the **Hecke congruence denominator**, to which we turn
in Chapter 10!
